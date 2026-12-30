// 2027 Predictions & Personal Resolutions — SINGLE-FILE deploy variant (server.js + package.json only).
// HTML/CSS/JS are embedded below in PAGE; no public/ folder needed.
// Standalone, zero dependencies, Node 18+
// Timed-reveal predictions + personal resolutions walls for a New Year party:
//  - One entry form, separate prediction + resolution fields, one submit
//    (empty-field "are you sure?" warning; both empty blocked).
//  - Two separate pages/walls: Predictions and Resolutions. Same rules both.
//  - Wall is sealed for everyone until 00:01 on 1 Jan 2027, UAE time
//    (Asia/Dubai, UTC+4) = 2026-12-31T20:01:00Z. Server-enforced.
//  - Owner (OWNER_KEY) sees all entries live, incl. phone numbers.
//  - Phone number required, normalised; max 3 predictions AND 3 resolutions per phone.
//  - Unique people counted by phone number (overall + per wall).
//  - Similar predictions are grouped; popular ones are bolded with
//    "x N people said this".
//  - Owner can erase the board and override reveal (testing).
//  - Entries after reveal are allowed and join the wall instantly.
// Persistence: Upstash Redis REST if UPSTASH_REDIS_REST_URL/TOKEN set,
// otherwise local JSON file (data/db.json).
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const PORT = process.env.PORT || 3000;
const OWNER_KEY = process.env.OWNER_KEY || '';
const UP_URL = (process.env.UPSTASH_REDIS_REST_URL || '').replace(/\/$/, '');
const UP_TOKEN = process.env.UPSTASH_REDIS_REST_TOKEN || '';
const DB_KEY = process.env.PREDICTIONS_DB_KEY || 'predictions-2027:db:v1';
const DATA_DIR = process.env.DATA_DIR || path.join(__dirname, 'data');
const DB_FILE = path.join(DATA_DIR, 'db.json');
const useUpstash = !!(UP_URL && UP_TOKEN);
const misconfigured = !!(UP_URL ^ UP_TOKEN);

// 00:01, 1 January 2027 in the UAE (Asia/Dubai = UTC+4, no DST).
const DEFAULT_REVEAL_AT = Date.parse('2027-01-01T00:01:00+04:00');
const REVEAL_AT = process.env.PREDICTIONS_REVEAL_AT
  ? Date.parse(process.env.PREDICTIONS_REVEAL_AT)
  : DEFAULT_REVEAL_AT;
const MAX_PER_PHONE = 3;

let db = { predictions: [], revealOverride: null };
let ready = false;
let storageError = misconfigured ? 'Only one Upstash env var set — set both UPSTASH_REDIS_REST_URL and UPSTASH_REDIS_REST_TOKEN.' : null;
let saveChain = Promise.resolve();

const CATEGORIES = ['Love', 'Money', 'Travel', 'Health', 'Career', 'World', 'Wild card'];
const RESOLUTION_CATEGORIES = ['Health & fitness', 'Money', 'Travel', 'Family & friends', 'Career', 'Mind & calm', 'Wild card'];
const ENTRY_TYPES = ['prediction', 'resolution'];
const categoriesFor = type => type === 'resolution' ? RESOLUTION_CATEGORIES : CATEGORIES;
const typeOf = e => e.type === 'resolution' ? 'resolution' : 'prediction';
const REACTIONS = ['heart', 'laugh', 'crystal'];

// ---------- reveal logic (server time decides) ----------
function isRevealed(now) {
  if (db.revealOverride === 'revealed') return true;
  if (db.revealOverride === 'hidden') return false;
  return (now || Date.now()) >= REVEAL_AT;
}

// ---------- phone normalisation ----------
// Canonical key: digits only, international format.
// UAE-friendly: 05x xxx xxxx -> 9715xxxxxxxx, 5xxxxxxxx -> 9715xxxxxxxx,
// +971 / 00971 / 971... all collapse to the same key.
function normalisePhone(raw) {
  let s = String(raw || '').trim();
  if (!s) return null;
  let digits = s.replace(/[^\d]/g, '');
  if (s.startsWith('+')) {
    // already international
  } else if (digits.startsWith('00')) {
    digits = digits.slice(2);
  } else if (digits.startsWith('0')) {
    digits = '971' + digits.slice(1); // UAE local format
  } else if (/^5\d{8}$/.test(digits)) {
    digits = '971' + digits; // UAE mobile without leading 0
  }
  if (digits.length < 7 || digits.length > 15) return null;
  return { key: digits, display: '+' + digits };
}

// ---------- moderation (offensive ones blocked out) ----------
const HARD_BLOCK = [
  /\b(suicide|kill myself|self[- ]?harm)\b/i,
  /\b(rape|raping|molest|paedophile|pedophile)\b/i,
  /\b(murder|kill|killing|homicide|assassinate)\b.*\b(him|her|them|you|president|minister|king|queen)\b/i,
  /\b(gun|guns|shoot|shooting|bomb|terrorist|terrorism)\b/i,
  /\b(fuck|fucking|shit|bitch|bastard|dick|pussy|cunt|whore|slut|nigger|nigga|faggot|retard)\b/i,
  /\b(sex|sexual|porn|pornography|naked|nude|blowjob|handjob)\b/i,
];
function moderate(text) {
  // Also check a de-leeted copy so f*ck / sh1t style spellings are caught.
  const deleet = String(text).toLowerCase()
    .replace(/[*@]/g, 'u').replace(/0/g, 'o').replace(/1/g, 'i').replace(/3/g, 'e').replace(/5/g, 's');
  for (const re of HARD_BLOCK) if (re.test(text) || re.test(deleet)) return false;
  return true;
}

// ---------- grouping similar predictions ----------
const STOPWORDS = new Set(('in on at the a an and or of to for with will would shall be is are was were ' +
  'i we you he she they it this that my our your his her their me us him them ' +
  '2027 year next get gets got go goes going become becomes make makes made ' +
  'someone somebody everyone everybody one all more very really just finally').split(' '));
function stem(w) {
  if (w.length > 5 && w.endsWith('ing')) w = w.slice(0, -3);
  else if (w.length > 4 && w.endsWith('ed')) w = w.slice(0, -2);
  if (w.length > 3 && w.endsWith('ies')) w = w.slice(0, -3) + 'y';
  else if (w.length > 3 && w.endsWith('es')) w = w.slice(0, -2);
  else if (w.length > 3 && w.endsWith('s')) w = w.slice(0, -1);
  return w;
}
const SYNONYMS = {
  trip: 'travel', journey: 'travel', holiday: 'travel', vacation: 'travel',
  visit: 'travel', fly: 'travel', flight: 'travel', travelling: 'travel', traveling: 'travel',
  wed: 'marry', wedding: 'marry', married: 'marry', engaged: 'marry', engagement: 'marry',
  pregnant: 'baby', house: 'home', apartment: 'home', villa: 'home',
  promotion: 'career', promoted: 'career', job: 'career',
  rich: 'money', millionaire: 'money', lottery: 'money',
  happen: '', happens: '',
  workout: 'exercise', fitness: 'exercise', gym: 'exercise', exercising: 'exercise',
  jogging: 'run', running: 'run', weight: 'weight', losing: 'lose', quit: 'quit', quitting: 'quit',
  smoking: 'smoke', saving: 'save', reading: 'read', learning: 'learn', meditate: 'meditation',
  meditating: 'meditation', weekly: 'week', daily: 'day', monthly: 'month', yearly: 'year', resolution: '', resolve: '', promise: '', try: '', trying: '',
};
function tokensOf(text) {
  return new Set(String(text).toLowerCase().replace(/[^a-z0-9\s]/g, ' ')
    .split(/\s+/).filter(w => w && !STOPWORDS.has(w))
    .map(w => SYNONYMS[w] !== undefined ? SYNONYMS[w] : stem(w))
    .filter(w => w && !STOPWORDS.has(w)));
}
function similarity(a, b) {
  if (!a.size || !b.size) return 0;
  let inter = 0;
  for (const t of a) if (b.has(t)) inter++;
  const union = a.size + b.size - inter;
  const jaccard = inter / union;
  const containment = inter / Math.min(a.size, b.size);
  return Math.max(jaccard, containment >= 0.99 && inter >= 2 ? 0.8 : 0);
}
// Greedy clustering: each prediction joins the first group whose
// representative it resembles (similarity >= 0.5), else starts a group.
function groupEntries(preds) {
  const groups = [];
  for (const p of preds) {
    const toks = tokensOf(p.prediction);
    let g = null;
    for (const cand of groups) {
      if (similarity(toks, cand.tokens) >= 0.5) { g = cand; break; }
    }
    if (!g) {
      g = { tokens: toks, members: [], label: p.prediction };
      groups.push(g);
    }
    g.members.push(p);
    // Representative label: the shortest member reads cleanest as a theme.
    if (p.prediction.length < g.label.length) g.label = p.prediction;
  }
  for (const g of groups) {
    g.people = new Set(g.members.map(m => m.phoneKey || m.deviceToken || m.name.toLowerCase())).size;
    g.count = g.members.length;
    g.popular = g.people >= 2;
  }
  return groups;
}
const groupPredictions = groupEntries;

// ---------- persistence ----------
async function upstash(cmd) {
  const r = await fetch(UP_URL, {
    method: 'POST',
    headers: { Authorization: `Bearer ${UP_TOKEN}`, 'Content-Type': 'application/json' },
    body: JSON.stringify(cmd),
  });
  if (!r.ok) throw new Error(`Upstash ${r.status}`);
  const j = await r.json();
  if (j.error) throw new Error(j.error);
  return j.result;
}
function migrate() {
  if (!db || !Array.isArray(db.predictions)) db = { predictions: [], revealOverride: null };
  if (!('revealOverride' in db)) db.revealOverride = null;
  for (const p of db.predictions) {
    if (p.type !== 'resolution') p.type = 'prediction'; // legacy entries are predictions
    if (!p.reactions) p.reactions = { heart: 0, laugh: 0, crystal: 0 };
    if (!p.reactedBy) p.reactedBy = {};
    if (!p.phoneKey && p.phone) {
      const n = normalisePhone(p.phone);
      if (n) { p.phoneKey = n.key; p.phone = n.display; }
    }
  }
}
async function load() {
  if (misconfigured) return;
  try {
    if (useUpstash) {
      const raw = await upstash(['GET', DB_KEY]);
      if (raw) db = JSON.parse(raw);
    } else if (fs.existsSync(DB_FILE)) {
      db = JSON.parse(fs.readFileSync(DB_FILE, 'utf8'));
    }
    migrate();
    ready = true; storageError = null;
  } catch (e) {
    storageError = String(e.message || e);
    console.error('load failed', e);
    setTimeout(load, 5000);
  }
}
function save() {
  const snapshot = JSON.stringify(db);
  saveChain = saveChain.then(async () => {
    if (useUpstash) await upstash(['SET', DB_KEY, snapshot]);
    else { fs.mkdirSync(DATA_DIR, { recursive: true }); fs.writeFileSync(DB_FILE, snapshot); }
  }).catch(e => { storageError = String(e.message || e); console.error('save failed', e); });
  return saveChain;
}

// ---------- helpers ----------
const uid = () => crypto.randomBytes(8).toString('hex');
const clean = (s, max) => String(s || '').trim().replace(/\s+/g, ' ').slice(0, max);
function isOwner(key) { return !!OWNER_KEY && !!key && key === OWNER_KEY; }
function uniqueUsers(type) {
  const list = type ? db.predictions.filter(p => typeOf(p) === type) : db.predictions;
  return new Set(list.map(p => p.phoneKey || p.deviceToken || p.name.toLowerCase())).size;
}
function entriesForPhone(phoneKey, type) {
  return db.predictions.filter(p => p.phoneKey === phoneKey && (!type || typeOf(p) === type)).length;
}
const entriesOfType = type => db.predictions.filter(p => typeOf(p) === type);
function publicPrediction(p, token, group) {
  return {
    id: p.id, type: typeOf(p), name: p.name, prediction: p.prediction, text: p.prediction, category: p.category,
    confidence: p.confidence, reactions: p.reactions, createdAt: p.createdAt,
    mine: !!token && p.deviceToken === token,
    myReaction: (token && p.reactedBy && p.reactedBy[token]) || null,
    groupPeople: group ? group.people : 1,
    groupCount: group ? group.count : 1,
    popular: group ? group.popular : false,
  };
}
function wallFor(type, token) {
  const list = entriesOfType(type);
  const groups = groupEntries(list);
  const groupOf = new Map();
  for (const g of groups) for (const m of g.members) groupOf.set(m.id, g);
  const entries = [...list]
    .sort((a, b) => {
      const ga = groupOf.get(a.id), gb = groupOf.get(b.id);
      if (gb.people !== ga.people) return gb.people - ga.people; // most common first
      return b.createdAt - a.createdAt;
    })
    .map(p => publicPrediction(p, token, groupOf.get(p.id)));
  const themes = groups.filter(g => g.popular)
    .sort((a, b) => b.people - a.people || b.count - a.count)
    .slice(0, 5)
    .map(g => ({ label: g.label, people: g.people, count: g.count }));
  return { entries, themes };
}
function ownerEntry(p) {
  return { id: p.id, type: typeOf(p), name: p.name, phone: p.phone || '', prediction: p.prediction, text: p.prediction, category: p.category, confidence: p.confidence, reactions: p.reactions, createdAt: p.createdAt };
}
function stateFor(token, ownerKey) {
  const owner = isOwner(ownerKey);
  const now = Date.now();
  const revealed = isRevealed(now);
  const canSee = owner || revealed;
  const mine = token ? db.predictions.filter(p => p.deviceToken === token) : [];
  const myPreds = mine.filter(p => typeOf(p) === 'prediction');
  const myRes = mine.filter(p => typeOf(p) === 'resolution');
  const predCount = entriesOfType('prediction').length;
  const resCount = entriesOfType('resolution').length;
  const mineMap = p => ({ id: p.id, type: typeOf(p), prediction: p.prediction, text: p.prediction, category: p.category, confidence: p.confidence, createdAt: p.createdAt });
  const out = {
    ok: true, ready, owner, revealed,
    revealAt: REVEAL_AT, serverNow: now,
    count: predCount,
    predictionCount: predCount,
    resolutionCount: resCount,
    totalCount: db.predictions.length,
    uniqueUsers: uniqueUsers(),
    uniquePredictors: uniqueUsers('prediction'),
    uniqueResolvers: uniqueUsers('resolution'),
    peopleCount: uniqueUsers(),
    maxPerPhone: MAX_PER_PHONE,
    maxPerPhonePerType: MAX_PER_PHONE,
    myCount: mine.length,
    myPredictionCount: myPreds.length,
    myResolutionCount: myRes.length,
    contributed: mine.length > 0,
    categories: CATEGORIES,
    resolutionCategories: RESOLUTION_CATEGORIES,
    // Own sealed entries are visible only to their own device.
    myPredictions: myPreds.map(mineMap),
    myResolutions: myRes.map(mineMap),
    predictions: [],
    resolutions: [],
    themes: [],
    resolutionThemes: [],
  };
  if (canSee) {
    const pw = wallFor('prediction', token);
    out.predictions = pw.entries; out.themes = pw.themes;
    const rw = wallFor('resolution', token);
    out.resolutions = rw.entries; out.resolutionThemes = rw.themes;
  }
  if (owner) {
    out.revealOverride = db.revealOverride;
    const sorted = [...db.predictions].sort((a, b) => b.createdAt - a.createdAt);
    out.ownerPredictions = sorted.filter(p => typeOf(p) === 'prediction').map(ownerEntry);
    out.ownerResolutions = sorted.filter(p => typeOf(p) === 'resolution').map(ownerEntry);
    out.ownerEntries = sorted.map(ownerEntry);
  }
  return out;
}
function send(res, code, obj) {
  const body = JSON.stringify(obj);
  res.writeHead(code, { 'Content-Type': 'application/json', 'Cache-Control': 'no-store' });
  res.end(body);
}
function readBody(req) {
  return new Promise(resolve => {
    let data = '';
    req.on('data', c => { data += c; if (data.length > 20000) req.destroy(); });
    req.on('end', () => { try { resolve(JSON.parse(data || '{}')); } catch { resolve({}); } });
  });
}

// ---------- embedded page (HTML + CSS + JS, single-file deploy) ----------
const PAGE = `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<title>2027 Predictions & Resolutions — New Year's Eve</title>
<meta name="theme-color" content="#0b1026">
<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 100 100'%3E%3Ctext y='.9em' font-size='90'%3E%F0%9F%94%AE%3C/text%3E%3C/svg%3E">
<style>
*{box-sizing:border-box}
:root{--gold:#f5c451;--gold2:#ffdf8e;--pink:#ff6ec7;--teal:#3ee6c4;--ink:#0b1026;--card:rgba(255,255,255,.07);--line:rgba(245,196,81,.35);--text:#f7f3e8;--muted:#c9c4d8}
html,body{margin:0;padding:0}
body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,sans-serif;color:var(--text);min-height:100dvh;overflow-x:hidden;
 background:radial-gradient(900px 500px at 50% -10%,#3b2a6d 0%,transparent 60%),radial-gradient(700px 400px at 90% 110%,#6d2a4d 0%,transparent 55%),radial-gradient(600px 400px at 5% 70%,#123a4d 0%,transparent 55%),linear-gradient(180deg,#0b1026,#141038 55%,#1d0f33)}
#fx{position:fixed;inset:0;pointer-events:none;z-index:1}
.stars{position:fixed;inset:0;pointer-events:none;opacity:.8;
 background-image:radial-gradient(2px 2px at 12% 22%,#fff,transparent),radial-gradient(1.5px 1.5px at 78% 14%,#ffe9a8,transparent),radial-gradient(2px 2px at 88% 44%,#fff,transparent),radial-gradient(1.5px 1.5px at 30% 64%,#fff,transparent),radial-gradient(2px 2px at 58% 82%,#ffe9a8,transparent),radial-gradient(1.5px 1.5px at 8% 88%,#fff,transparent),radial-gradient(1.5px 1.5px at 44% 36%,#fff,transparent),radial-gradient(2px 2px at 66% 58%,#fff,transparent);
 animation:twinkle 2.6s ease-in-out infinite alternate}
@keyframes twinkle{from{opacity:.45}to{opacity:.95}}
.wrap{position:relative;z-index:2;max-width:640px;margin:0 auto;padding:20px 16px 48px}
.hero{text-align:center;padding:14px 0 8px}
.ball{font-size:76px;line-height:1;display:inline-block;filter:drop-shadow(0 0 26px rgba(255,110,199,.55));animation:float 3.2s ease-in-out infinite}
@keyframes float{0%,100%{transform:translateY(0) rotate(-3deg)}50%{transform:translateY(-12px) rotate(3deg)}}
.sparks{font-size:22px;letter-spacing:8px}
h1{font-size:clamp(40px,11vw,60px);margin:6px 0 4px;line-height:1.05}
h1 span{background:linear-gradient(90deg,var(--gold),var(--pink),var(--teal),var(--gold2));background-size:220% 100%;-webkit-background-clip:text;background-clip:text;color:transparent;animation:shine 5s linear infinite}
@keyframes shine{to{background-position:220% 0}}
.tagline{color:var(--muted);font-size:17px;line-height:1.45;margin:6px 0}
.count{display:inline-block;margin:10px 4px 4px;padding:8px 16px;border:1px solid var(--line);border-radius:999px;background:rgba(245,196,81,.12);font-weight:800;color:var(--gold2);font-size:16px}
.count.people{background:rgba(62,230,196,.12);border-color:rgba(62,230,196,.45);color:#b8fff0}
.countdown{display:flex;justify-content:center;gap:10px;margin:18px 0 6px}
.cd{min-width:70px;padding:12px 6px 9px;border-radius:16px;background:linear-gradient(180deg,rgba(255,255,255,.14),rgba(255,255,255,.04));border:1px solid var(--line);box-shadow:0 8px 24px rgba(0,0,0,.35)}
.cd b{display:block;font-size:34px;line-height:1;color:var(--gold2);font-variant-numeric:tabular-nums}
.cd small{display:block;margin-top:5px;color:var(--muted);font-size:11px;letter-spacing:2px;text-transform:uppercase}
.reveal-note{color:var(--gold2);font-weight:700;font-size:16px;margin:8px 0 0}
.card{background:var(--card);border:1px solid var(--line);border-radius:20px;padding:20px;margin:18px 0;backdrop-filter:blur(6px)}
.card h2,.wall-head h2{margin:0 0 14px;font-size:25px}
label{display:block;font-weight:600;margin:14px 0 6px}
.opt{font-weight:400;color:var(--muted);font-size:13px}
input,textarea{width:100%;margin-top:6px;padding:14px;border-radius:12px;border:1px solid rgba(255,255,255,.25);background:rgba(0,0,0,.35);color:var(--text);font-size:17px;font-family:inherit}
input:focus,textarea:focus{outline:2px solid var(--gold);border-color:transparent}
.charcount{text-align:right;color:var(--muted);font-size:12px;margin-top:4px}
.chips{display:flex;flex-wrap:wrap;gap:8px;margin:14px 0 4px}
.chip{padding:9px 14px;border-radius:999px;border:1px solid var(--line);background:transparent;color:var(--text);font-size:15px;cursor:pointer;touch-action:manipulation}
.chip.on{background:linear-gradient(90deg,var(--gold),#ff9d5c);color:#241a00;font-weight:800;border-color:transparent}
.conf input{padding:0;accent-color:var(--gold)}
.primary{width:100%;margin-top:18px;padding:16px;border:0;border-radius:14px;font-size:18px;font-weight:800;cursor:pointer;color:#241a00;background:linear-gradient(90deg,var(--gold),#ff9d5c);touch-action:manipulation}
.primary:active{transform:scale(.99)}
.primary:disabled{opacity:.55}
.ghost{padding:11px 16px;border-radius:12px;border:1px solid var(--line);background:transparent;color:var(--gold2);font-size:15px;font-weight:700;cursor:pointer;touch-action:manipulation}
.ghost.small{font-size:13px;padding:8px 12px}
.ghost.danger{border-color:#ff7a7a;color:#ffb3b3}
.hint{color:var(--muted);font-size:14px;line-height:1.45}
.hidden{display:none!important}
.sealed{text-align:center}
.sealed .env{font-size:56px;display:inline-block;animation:float 3.6s ease-in-out infinite}
.mine-list{text-align:left;margin-top:14px}
.mine-item{border-top:1px dashed rgba(255,255,255,.25);padding:10px 2px;font-size:16px;line-height:1.45}
.wall-head{text-align:center;margin:22px 0 6px}
.themes{background:linear-gradient(135deg,rgba(245,196,81,.18),rgba(255,110,199,.14));border:1px solid var(--line);border-radius:18px;padding:16px 18px;margin:14px 0}
.themes h3{margin:0 0 10px;font-size:19px;color:var(--gold2)}
.themes li{margin:7px 0;font-size:16px;line-height:1.4}
.pred{background:var(--card);border:1px solid rgba(255,255,255,.16);border-radius:18px;padding:16px;margin:12px 0}
.pred.mine{border-color:var(--gold);background:rgba(245,196,81,.13);box-shadow:0 0 0 1px var(--gold)}
.pred.popular{border-color:rgba(255,110,199,.65);background:linear-gradient(135deg,rgba(245,196,81,.16),rgba(255,110,199,.12));box-shadow:0 0 18px rgba(255,110,199,.18)}
.pred .meta{display:flex;flex-wrap:wrap;gap:8px;align-items:center;color:var(--muted);font-size:13px}
.pred .who{font-weight:800;color:var(--text);font-size:16px}
.badge{padding:3px 10px;border-radius:999px;background:rgba(255,255,255,.12);font-size:12px;font-weight:700}
.badge.you{background:var(--gold);color:#241a00}
.badge.said{background:linear-gradient(90deg,var(--pink),#ff9d5c);color:#2b0a1c;font-weight:900}
.pred p{font-size:19px;line-height:1.45;margin:10px 0}
.pred.popular p{font-weight:800;font-size:21px}
.reacts{display:flex;gap:8px}
.react{padding:8px 13px;border-radius:999px;border:1px solid rgba(255,255,255,.25);background:transparent;color:var(--text);font-size:16px;cursor:pointer;touch-action:manipulation}
.react.on{border-color:var(--gold);background:rgba(245,196,81,.2)}
.owner{margin-top:28px}
.row{display:flex;flex-wrap:wrap;gap:8px;margin:12px 0}
.owner-item{border-top:1px solid rgba(255,255,255,.15);padding:12px 0;font-size:15px;line-height:1.45}
.owner-item .del{float:right;padding:6px 10px;border-radius:8px;border:1px solid #ff7a7a;background:transparent;color:#ffb3b3;cursor:pointer}
.yolox-link{display:block;text-align:center;margin:26px 0 4px;padding:16px 18px;border-radius:16px;border:1px solid var(--line);background:linear-gradient(90deg,rgba(245,196,81,.16),rgba(255,157,92,.16));color:var(--gold2);font-size:17px;font-weight:800;line-height:1.4;text-decoration:none;touch-action:manipulation}
.yolox-link:active{transform:scale(.99)}
.yolox-link span{display:block;font-size:14px;font-weight:600;color:var(--muted);margin-top:2px}
footer{text-align:center;color:var(--muted);font-size:13px;line-height:1.6;margin-top:26px}
.toast{position:fixed;left:50%;transform:translateX(-50%);bottom:calc(18px + env(safe-area-inset-bottom));z-index:60;max-width:92vw;padding:13px 18px;border-radius:14px;background:#fff;color:#141038;font-weight:700;box-shadow:0 10px 30px rgba(0,0,0,.45);text-align:center}
.hero-sub{font-size:clamp(24px,7vw,34px);font-weight:800;margin:0;color:var(--gold2)}
.tabs{display:flex;gap:8px;margin:18px 0 4px;background:rgba(0,0,0,.35);border:1px solid var(--line);border-radius:16px;padding:6px}
.tabs button{flex:1;padding:12px 6px;border:0;border-radius:11px;background:transparent;color:var(--muted);font-size:15px;font-weight:800;cursor:pointer;touch-action:manipulation;line-height:1.25}
.tabs button.on{background:linear-gradient(90deg,var(--gold),#ff9d5c);color:#241a00}
.field-block{border:1px solid rgba(255,255,255,.18);border-radius:16px;padding:14px 14px 6px;margin:16px 0;background:rgba(0,0,0,.22)}
.field-block.pred-block{border-color:rgba(255,110,199,.45)}
.field-block.res-block{border-color:rgba(62,230,196,.45)}
.field-block h3{margin:0;font-size:19px}
.field-block .chips{margin:8px 0 2px}
.modal{position:fixed;inset:0;z-index:70;display:flex;align-items:center;justify-content:center;padding:20px;background:rgba(5,5,20,.72)}
.modal-box{max-width:420px;width:100%;background:linear-gradient(180deg,#241a4d,#171036);border:1px solid var(--line);border-radius:20px;padding:24px 20px;text-align:center;box-shadow:0 20px 60px rgba(0,0,0,.6)}
.modal-box .env{font-size:44px}
.modal-box h3{margin:8px 0;font-size:22px}
.modal-box p{color:var(--muted);line-height:1.5;margin:0 0 8px}
.modal-actions{display:flex;flex-direction:column;gap:10px;margin-top:16px}
.modal-actions .primary{margin-top:0}
.sealed-page{text-align:center;padding:34px 18px}
.sealed-page .env{font-size:54px;display:inline-block;animation:float 3.6s ease-in-out infinite}
.owner h3{color:var(--gold2);margin:20px 0 4px;font-size:19px}
@media (prefers-reduced-motion:reduce){*{transition:none!important;animation:none!important}}
</style>
</head>
<body>
<div class="stars" aria-hidden="true"></div>
<canvas id="fx" aria-hidden="true"></canvas>
<main class="wrap">
  <header class="hero">
    <div class="ball" aria-hidden="true">🔮</div>
    <div class="sparks" aria-hidden="true">✨ 🎆 🥂 🎇 ✨</div>
    <h1>2027 <span>Predictions</span></h1>
    <p class="hero-sub">✨ & Personal Resolutions ✨</p>
    <p class="tagline">Predict 2027 and promise yourself something tonight.<br>Both walls stay sealed until <b>00:01 on 1 January</b>, UAE time. 🎉</p>
    <div>
      <p class="count people" id="peoplePill">👥 … people</p>
      <p class="count" id="countPill">🔮 … predictions</p>
      <p class="count" id="resPill">✨ … resolutions</p>
    </div>
    <div id="countdownBox">
      <div class="countdown" aria-label="Countdown to reveal">
        <div class="cd"><b id="cdH">--</b><small>Hours</small></div>
        <div class="cd"><b id="cdM">--</b><small>Mins</small></div>
        <div class="cd"><b id="cdS">--</b><small>Secs</small></div>
      </div>
      <p class="reveal-note">🤫 Sealed until 00:01 UAE time · 1 Jan 2027</p>
    </div>
    <p class="reveal-note hidden" id="revealedNote">🎉 Both walls are open — Happy 2027!</p>
  </header>

  <nav class="tabs" aria-label="Pages">
    <button type="button" id="tabAdd" data-view="add">✍️ Add yours</button>
    <button type="button" id="tabPredictions" data-view="predictions">🔮 Predictions</button>
    <button type="button" id="tabResolutions" data-view="resolutions">✨ Resolutions</button>
  </nav>

  <!-- Step 1: contribute -->
  <section id="formCard" class="card">
    <h2 id="formTitle">✍️ Add yours</h2>
    <p class="hint" style="margin-top:0">One form, two fields — fill in both, or just one. We'll double-check before sealing if either is empty.</p>
    <label>Your name *
      <input id="name" maxlength="40" placeholder="e.g. Chips" autocomplete="name">
    </label>
    <label>Phone number * <span class="opt">(never shown on the walls — only the host sees it. Max 3 predictions + 3 resolutions per phone.)</span>
      <input id="phone" maxlength="25" placeholder="+971 5x xxx xxxx" autocomplete="tel" inputmode="tel">
    </label>
    <div class="field-block pred-block">
      <h3>🔮 Your 2027 prediction</h3>
      <label><span class="opt">What will happen in 2027?</span>
        <textarea id="prediction" maxlength="280" rows="3" placeholder="In 2027, …"></textarea>
      </label>
      <div class="charcount"><span id="predCharCount">0</span>/280</div>
      <div class="chips" id="predChips" role="group" aria-label="Prediction category"></div>
      <label class="conf">How sure are you? <b id="predConfVal">70%</b>
        <input id="predConfidence" type="range" min="1" max="100" value="70">
      </label>
    </div>
    <div class="field-block res-block">
      <h3>✨ Your personal resolution</h3>
      <label><span class="opt">What do you promise yourself for 2027?</span>
        <textarea id="resolution" maxlength="280" rows="3" placeholder="In 2027, I will …"></textarea>
      </label>
      <div class="charcount"><span id="resCharCount">0</span>/280</div>
      <div class="chips" id="resChips" role="group" aria-label="Resolution category"></div>
      <label class="conf">How committed are you? <b id="resConfVal">70%</b>
        <input id="resConfidence" type="range" min="1" max="100" value="70">
      </label>
    </div>
    <button id="submitBtn" class="primary">🔮✨ Seal both</button>
    <p class="hint" id="formHint">Nobody sees either wall until 00:01 — not even you. Up to 3 predictions + 3 resolutions per phone.</p>
  </section>

  <!-- Empty-field warning -->
  <div id="emptyModal" class="modal hidden" role="dialog" aria-modal="true" aria-labelledby="emptyTitle">
    <div class="modal-box">
      <div class="env" aria-hidden="true">🤔</div>
      <h3 id="emptyTitle">Are you sure?</h3>
      <p id="emptyText">One field is empty — submit anyway?</p>
      <div class="modal-actions">
        <button id="emptySubmitBtn" class="primary">Submit anyway</button>
        <button id="emptyBackBtn" class="ghost">Go back and fill it in</button>
      </div>
    </div>
  </div>

  <!-- Sealed confirmation (pre-reveal) -->
  <section id="sealedCard" class="card sealed hidden">
    <div class="env" aria-hidden="true">💌</div>
    <h2>Sealed! 🤫</h2>
    <p class="hint" id="sealedText">Your entry is in the envelope. Both walls open for everyone at 00:01 UAE time.</p>
    <div class="mine-list" id="mineList"></div>
    <div class="row" style="justify-content:center">
      <button id="anotherBtn" class="ghost">➕ Add more</button>
    </div>
  </section>

  <!-- Predictions page (post-reveal, or owner preview; sealed placeholder before) -->
  <section id="wallPredictions" class="hidden">
    <div class="wall-head">
      <h2>🔮 The 2027 Predictions Wall</h2>
      <p id="wallCount" class="hint"></p>
      <button id="anotherBtn2" class="ghost">➕ Add yours</button>
    </div>
    <div id="themesBox"></div>
    <div id="wallList"></div>
  </section>

  <!-- Resolutions page -->
  <section id="wallResolutions" class="hidden">
    <div class="wall-head">
      <h2>✨ The 2027 Resolutions Wall</h2>
      <p id="resWallCount" class="hint"></p>
      <button id="anotherResBtn2" class="ghost">➕ Add yours</button>
    </div>
    <div id="resThemesBox"></div>
    <div id="resWallList"></div>
  </section>

  <!-- Sealed placeholder for wall pages pre-reveal -->
  <section id="sealedPage" class="card sealed-page hidden">
    <div class="env" aria-hidden="true">💌</div>
    <h2 id="sealedPageTitle">Sealed until 00:01 🤫</h2>
    <p class="hint" id="sealedPageText"></p>
    <button id="sealedPageAdd" class="ghost">✍️ Add yours meanwhile</button>
  </section>

  <!-- Owner -->
  <section class="card owner">
    <button id="ownerToggle" class="ghost small">👑 Host? Owner view</button>
    <div id="ownerPanel" class="hidden">
      <label>Owner key
        <input id="ownerKey" type="password" placeholder="Owner key">
      </label>
      <button id="ownerBtn" class="primary">Unlock owner view</button>
      <div id="ownerTools" class="hidden">
        <p class="hint">You see every prediction and resolution as it lands, even before the reveal. Phone numbers are owner-only.</p>
        <div class="row">
          <button id="exportCsv" class="ghost">⬇️ Download CSV</button>
          <button id="exportJson" class="ghost">⬇️ Download JSON</button>
          <button id="copyList" class="ghost">📋 Copy list</button>
        </div>
        <div class="row">
          <button id="revealNowBtn" class="ghost">🎉 Reveal now (test)</button>
          <button id="hideAgainBtn" class="ghost">🤫 Hide again</button>
          <button id="autoRevealBtn" class="ghost">🕛 Back to 00:01 schedule</button>
        </div>
        <div class="row">
          <button id="eraseBtn" class="ghost danger">🧹 Erase both boards</button>
        </div>
        <p class="hint" id="ownerStatus"></p>
        <div id="ownerList"></div>
      </div>
    </div>
  </section>

  <a class="yolox-link" href="https://yolo-x.onrender.com" target="_blank" rel="noopener noreferrer">🌋 Play Yolo-X<span>Get together. Do the unforgettable.</span></a>

  <footer>2027 Predictions & Resolutions · Made for New Year's Eve 🎆<br>We'll check back in a year: who was right, and who kept their promise?</footer>
</main>
<div id="toast" class="toast hidden" role="status"></div>
<script>
var $ = function(id){ return document.getElementById(id); };
var esc = function(s){ return String(s == null ? '' : s).replace(/[&<>"']/g, function(c){ return {'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]; }); };
var CAT_ICON = {Love:'❤️',Money:'💰',Travel:'✈️',Health:'🌿',Career:'🚀',World:'🌍','Wild card':'🃏',
  'Health & fitness':'💪','Family & friends':'❤️','Mind & calm':'🧘'};
var REACT_ICON = {heart:'❤️',laugh:'😂',crystal:'🔮'};

var token = localStorage.getItem('pred2027-token');
if (!token) { token = (crypto.randomUUID ? crypto.randomUUID() : 't' + Date.now() + Math.random().toString(36).slice(2)); localStorage.setItem('pred2027-token', token); }
var ownerKey = sessionStorage.getItem('pred2027-owner') || '';
var predCategory = 'Wild card';
var resCategory = 'Wild card';
var view = 'add';               // 'add' | 'predictions' | 'resolutions'
var S = null;
var serverOffset = 0;
var wasRevealed = false;
var showForm = true;

function toast(msg) {
  var t = $('toast'); t.textContent = msg; t.classList.remove('hidden');
  clearTimeout(t._h); t._h = setTimeout(function(){ t.classList.add('hidden'); }, 3800);
}
function api(path, body) {
  body = body || {}; body.token = token; body.ownerKey = ownerKey;
  return fetch(path, {method:'POST', headers:{'Content-Type':'application/json'}, body: JSON.stringify(body)})
    .then(function(r){ return r.json().catch(function(){ return {}; }).then(function(j){
      if (!r.ok) throw new Error(j.error || 'Something went wrong — try again.');
      return j;
    }); });
}
function renderChips() {
  var predCats = S ? S.categories : ['Wild card'];
  var resCats = S ? (S.resolutionCategories || ['Wild card']) : ['Wild card'];
  if (predCats.indexOf(predCategory) === -1) predCategory = 'Wild card';
  if (resCats.indexOf(resCategory) === -1) resCategory = 'Wild card';
  $('predChips').innerHTML = predCats.map(function(c){
    return '<button type="button" class="chip ' + (c===predCategory?'on':'') + '" data-cat="' + esc(c) + '">' + (CAT_ICON[c]||'') + ' ' + esc(c) + '</button>';
  }).join('');
  $('resChips').innerHTML = resCats.map(function(c){
    return '<button type="button" class="chip ' + (c===resCategory?'on':'') + '" data-cat="' + esc(c) + '">' + (CAT_ICON[c]||'') + ' ' + esc(c) + '</button>';
  }).join('');
  Array.prototype.forEach.call(document.querySelectorAll('#predChips .chip'), function(b){
    b.onclick = function(){ predCategory = b.dataset.cat; renderChips(); };
  });
  Array.prototype.forEach.call(document.querySelectorAll('#resChips .chip'), function(b){
    b.onclick = function(){ resCategory = b.dataset.cat; renderChips(); };
  });
}
function updateSubmitLabel() {
  $('submitBtn').textContent = S && S.revealed ? '🔮✨ Add to the walls' : '🔮✨ Seal both';
  $('formHint').textContent = S && S.revealed
    ? 'Both walls are open — new entries appear instantly. Fill in both fields, or just one. Up to 3 predictions + 3 resolutions per phone.'
    : 'Nobody sees either wall until 00:01 UAE time — not even you. Fill in both fields, or just one. Up to 3 predictions + 3 resolutions per phone.';
}
function setView(v) {
  view = v;
  $('tabAdd').classList.toggle('on', v === 'add');
  $('tabPredictions').classList.toggle('on', v === 'predictions');
  $('tabResolutions').classList.toggle('on', v === 'resolutions');
  render();
}
function entryCard(p, type) {
  var said = p.popular ? '<span class="badge said">× ' + p.groupPeople + ' people said this</span>' : '';
  var reacts = S.revealed
    ? '<div class="reacts">' + Object.keys(REACT_ICON).map(function(r){
        return '<button class="react ' + (p.myReaction===r?'on':'') + '" data-id="' + p.id + '" data-r="' + r + '">' + REACT_ICON[r] + ' ' + (p.reactions[r]||0) + '</button>';
      }).join('') + '</div>'
    : '';
  var conf = type === 'resolution' ? p.confidence + '% committed' : p.confidence + '% sure';
  return '<article class="pred ' + (p.mine?'mine ':'') + (p.popular?'popular':'') + '">' +
    '<div class="meta"><span class="who">' + esc(p.name) + '</span>' +
    (p.mine ? '<span class="badge you">You</span>' : '') + said +
    '<span class="badge">' + (CAT_ICON[p.category]||'') + ' ' + esc(p.category) + '</span>' +
    '<span>' + conf + '</span></div>' +
    '<p>' + esc(p.prediction) + '</p>' + reacts + '</article>';
}
function renderWall(type) {
  var isRes = type === 'resolution';
  var list = isRes ? S.resolutions : S.predictions;
  var themes = isRes ? S.resolutionThemes : S.themes;
  var count = isRes ? S.resolutionCount : S.predictionCount;
  var people = isRes ? S.uniqueResolvers : S.uniquePredictors;
  var noun = isRes ? 'resolutions' : 'predictions';
  $(isRes ? 'resWallCount' : 'wallCount').textContent =
    (S.owner && !S.revealed ? '👑 Owner preview — guests still see a sealed wall. ' : '') +
    count + ' ' + noun + ' from ' + people + ' people. Most-said ones are bold, up top.';
  $(isRes ? 'resThemesBox' : 'themesBox').innerHTML = (themes && themes.length)
    ? '<div class="themes"><h3>' + (isRes ? '🏆 Most promised' : '🏆 Most predicted') + '</h3><ul>' + themes.map(function(t){
        return '<li><b>' + esc(t.label) + '</b> <span class="badge said">× ' + t.people + ' people said this</span></li>';
      }).join('') + '</ul></div>'
    : '';
  $(isRes ? 'resWallList' : 'wallList').innerHTML =
    list.map(function(p){ return entryCard(p, type); }).join('') ||
    '<p class="hint">No ' + noun + ' yet — be the first.</p>';
}
function ownerItem(p) {
  var conf = p.type === 'resolution' ? p.confidence + '% committed' : p.confidence + '% sure';
  return '<div class="owner-item"><button class="del" data-id="' + p.id + '">Delete</button>' +
    '<b>' + esc(p.name) + '</b>' + (p.phone ? ' · 📱 ' + esc(p.phone) : ' · no phone') + '<br>' +
    esc(p.prediction) + '<br><span class="hint">' + esc(p.category) + ' · ' + conf + ' · ' + new Date(p.createdAt).toLocaleString() + '</span></div>';
}
function render() {
  if (!S) return;
  serverOffset = S.serverNow - Date.now();
  $('peoplePill').textContent = '👥 ' + S.uniqueUsers + ' unique ' + (S.uniqueUsers===1?'person':'people');
  $('countPill').textContent = '🔮 ' + S.predictionCount + ' prediction' + (S.predictionCount===1?'':'s') + (S.revealed?'':' sealed');
  $('resPill').textContent = '✨ ' + S.resolutionCount + ' resolution' + (S.resolutionCount===1?'':'s') + (S.revealed?'':' sealed');
  renderChips();
  $('countdownBox').classList.toggle('hidden', S.revealed);
  $('revealedNote').classList.toggle('hidden', !S.revealed);
  if (S.revealed && !wasRevealed && S.totalCount > 0) celebrate(160);
  wasRevealed = S.revealed;
  updateSubmitLabel();

  var canSee = S.revealed || S.owner;
  var onAdd = view === 'add';
  var sealed = onAdd && !S.revealed && !S.owner && S.myCount > 0 && !showForm;
  $('formCard').classList.toggle('hidden', !onAdd || sealed);
  $('sealedCard').classList.toggle('hidden', !sealed);
  $('wallPredictions').classList.toggle('hidden', !(view === 'predictions' && canSee));
  $('wallResolutions').classList.toggle('hidden', !(view === 'resolutions' && canSee));
  var sealedPage = (view === 'predictions' || view === 'resolutions') && !canSee;
  $('sealedPage').classList.toggle('hidden', !sealedPage);
  if (sealedPage) {
    var isRes = view === 'resolutions';
    $('sealedPageTitle').textContent = (isRes ? '✨ Resolutions' : '🔮 Predictions') + ' sealed until 00:01 🤫';
    $('sealedPageText').textContent = (isRes ? S.resolutionCount + ' resolutions from ' + S.uniqueResolvers + ' people' : S.predictionCount + ' predictions from ' + S.uniquePredictors + ' people') +
      ' are in the envelope. This wall opens for everyone at 00:01 UAE time, 1 Jan 2027.';
  }

  if (sealed) {
    var mineHtml = '';
    if (S.myPredictions.length) mineHtml += '<p class="hint">🔮 Your sealed predictions (' + S.myPredictionCount + '/3):</p>' +
      S.myPredictions.map(function(p){ return '<div class="mine-item">' + (CAT_ICON[p.category]||'') + ' ' + esc(p.prediction) + ' <span class="hint">· ' + p.confidence + '% sure</span></div>'; }).join('');
    if (S.myResolutions.length) mineHtml += '<p class="hint">✨ Your sealed resolutions (' + S.myResolutionCount + '/3):</p>' +
      S.myResolutions.map(function(p){ return '<div class="mine-item">' + (CAT_ICON[p.category]||'') + ' ' + esc(p.prediction) + ' <span class="hint">· ' + p.confidence + '% committed</span></div>'; }).join('');
    $('mineList').innerHTML = mineHtml;
  }

  if (canSee && view === 'predictions') renderWall('prediction');
  if (canSee && view === 'resolutions') renderWall('resolution');
  Array.prototype.forEach.call(document.querySelectorAll('.react'), function(b){
    b.onclick = function(){
      api('/api/react', {id:b.dataset.id, reaction:b.dataset.r})
        .then(function(j){ S = j; render(); })
        .catch(function(e){ toast(e.message); });
    };
  });

  if (S.owner && S.ownerPredictions) {
    $('ownerTools').classList.remove('hidden');
    $('ownerStatus').textContent = '👥 ' + S.uniqueUsers + ' unique people (by phone) · 🔮 ' + S.predictionCount + ' predictions (' + S.uniquePredictors + ' people) · ✨ ' + S.resolutionCount + ' resolutions (' + S.uniqueResolvers + ' people) · ' +
      (S.revealed ? 'walls OPEN' : 'walls sealed') +
      (S.revealOverride ? ' (owner override: ' + S.revealOverride + ')' : ' (on 00:01 schedule)');
    $('ownerList').innerHTML =
      '<h3>🔮 Predictions (' + S.predictionCount + ')</h3>' +
      (S.ownerPredictions.map(ownerItem).join('') || '<p class="hint">No predictions yet.</p>') +
      '<h3>✨ Resolutions (' + S.resolutionCount + ')</h3>' +
      (S.ownerResolutions.map(ownerItem).join('') || '<p class="hint">No resolutions yet.</p>');
    Array.prototype.forEach.call(document.querySelectorAll('.del'), function(b){
      b.onclick = function(){
        if (!confirm('Delete this entry?')) return;
        api('/api/delete', {id:b.dataset.id})
          .then(function(j){ S = j; render(); toast('Deleted.'); })
          .catch(function(e){ toast(e.message); });
      };
    });
  }
}
function refresh() {
  return api('/api/state', {}).then(function(j){ S = j; render(); })
    .catch(function(e){ $('countPill').textContent = '🔮 ' + e.message; });
}
function tickCountdown() {
  if (!S || S.revealed) return;
  var left = Math.max(0, S.revealAt - (Date.now() + serverOffset));
  var h = Math.floor(left / 3600000), m = Math.floor(left % 3600000 / 60000), s = Math.floor(left % 60000 / 1000);
  var pad = function(n){ return (n < 10 ? '0' : '') + n; };
  $('cdH').textContent = pad(h); $('cdM').textContent = pad(m); $('cdS').textContent = pad(s);
  if (left === 0) refresh();
}
setInterval(tickCountdown, 500);
setInterval(refresh, 20000);

$('prediction').addEventListener('input', function(e){ $('predCharCount').textContent = e.target.value.length; });
$('resolution').addEventListener('input', function(e){ $('resCharCount').textContent = e.target.value.length; });
$('predConfidence').addEventListener('input', function(e){ $('predConfVal').textContent = e.target.value + '%'; });
$('resConfidence').addEventListener('input', function(e){ $('resConfVal').textContent = e.target.value + '%'; });
$('tabAdd').onclick = function(){ setView('add'); };
$('tabPredictions').onclick = function(){ setView('predictions'); };
$('tabResolutions').onclick = function(){ setView('resolutions'); };

var pendingSubmit = null;
function askEmpty(emptyLabel, proceed) {
  $('emptyText').textContent = 'Your ' + emptyLabel + ' is empty — submit anyway?';
  $('emptyModal').classList.remove('hidden');
  pendingSubmit = proceed;
  $('emptySubmitBtn').focus();
}
$('emptySubmitBtn').onclick = function(){
  $('emptyModal').classList.add('hidden');
  var fn = pendingSubmit; pendingSubmit = null;
  if (fn) fn();
};
$('emptyBackBtn').onclick = function(){
  $('emptyModal').classList.add('hidden');
  pendingSubmit = null;
  var emptyId = $('prediction').value.trim() ? 'resolution' : 'prediction';
  $(emptyId).focus();
  $(emptyId).scrollIntoView({behavior:'smooth', block:'center'});
};

function doSubmit() {
  var btn = $('submitBtn'); btn.disabled = true;
  api('/api/submit', {
    name: $('name').value, phone: $('phone').value,
    predictionText: $('prediction').value, resolutionText: $('resolution').value,
    predictionCategory: predCategory, resolutionCategory: resCategory,
    predictionConfidence: $('predConfidence').value, resolutionConfidence: $('resConfidence').value
  }).then(function(j){
    S = j;
    var sub = j.submission || {accepted:[], skipped:[]};
    localStorage.setItem('pred2027-name', $('name').value.trim());
    localStorage.setItem('pred2027-phone', $('phone').value.trim());
    // Clear accepted fields; keep any skipped (at-limit) text so it is not lost.
    if (sub.accepted.indexOf('prediction') !== -1) { $('prediction').value = ''; $('predCharCount').textContent = '0'; }
    if (sub.accepted.indexOf('resolution') !== -1) { $('resolution').value = ''; $('resCharCount').textContent = '0'; }
    view = 'add';
    $('tabAdd').classList.add('on'); $('tabPredictions').classList.remove('on'); $('tabResolutions').classList.remove('on');
    if (sub.skipped && sub.skipped.length) {
      showForm = true; render(); celebrate(60);
      toast('⚠️ ' + sub.skipped.map(function(x){ return x.reason; }).join(' '));
      $('formCard').scrollIntoView({behavior:'smooth'});
    } else {
      showForm = false; render(); celebrate(90);
      var what = sub.accepted.length === 2 ? 'prediction + resolution' : (sub.accepted[0] === 'resolution' ? 'resolution' : 'prediction');
      toast(S.revealed ? '🎉 Your ' + what + ' is on the wall!' : '💌 Sealed! Your ' + what + ' — see you at 00:01.');
      window.scrollTo({top:0, behavior:'smooth'});
    }
  }).catch(function(e){ toast(e.message); })
  .then(function(){ btn.disabled = false; });
}
$('submitBtn').onclick = function(){
  var pred = $('prediction').value.trim();
  var res = $('resolution').value.trim();
  if (!pred && !res) {
    toast('✍️ Add a prediction, a resolution, or both — both fields are empty.');
    $('prediction').focus();
    return;
  }
  if (pred && pred.length < 3) { toast('🔮 Your prediction needs a few words at least.'); $('prediction').focus(); return; }
  if (res && res.length < 3) { toast('✨ Your resolution needs a few words at least.'); $('resolution').focus(); return; }
  if (!pred) { askEmpty('prediction', doSubmit); return; }
  if (!res) { askEmpty('resolution', doSubmit); return; }
  doSubmit();
};
function openForm(focusType) {
  view = 'add'; showForm = true;
  $('tabAdd').classList.add('on'); $('tabPredictions').classList.remove('on'); $('tabResolutions').classList.remove('on');
  render();
  $('name').value = localStorage.getItem('pred2027-name') || $('name').value;
  $('phone').value = localStorage.getItem('pred2027-phone') || $('phone').value;
  $('formCard').scrollIntoView({behavior:'smooth'});
  $(focusType === 'resolution' ? 'resolution' : 'prediction').focus();
}
$('anotherBtn').onclick = function(){ openForm(); };
$('anotherBtn2').onclick = function(){ openForm('prediction'); };
$('anotherResBtn2').onclick = function(){ openForm('resolution'); };
$('sealedPageAdd').onclick = function(){ openForm(view === 'resolutions' ? 'resolution' : 'prediction'); };
$('ownerToggle').onclick = function(){ $('ownerPanel').classList.toggle('hidden'); };
$('ownerBtn').onclick = function(){
  ownerKey = $('ownerKey').value.trim();
  api('/api/state', {}).then(function(j){
    S = j;
    if (!S.owner) { ownerKey = ''; toast('That owner key was not accepted.'); return; }
    sessionStorage.setItem('pred2027-owner', ownerKey);
    render(); toast('👑 Owner view unlocked — you see everything live.');
  }).catch(function(e){ toast(e.message); });
};
function ownerAction(path, body, msg) {
  api(path, body).then(function(j){ S = j; render(); toast(msg); })
    .catch(function(e){ toast(e.message); });
}
$('revealNowBtn').onclick = function(){ ownerAction('/api/reveal', {action:'reveal'}, '🎉 Both walls revealed to everyone.'); };
$('hideAgainBtn').onclick = function(){ ownerAction('/api/reveal', {action:'hide'}, '🤫 Both walls sealed again.'); };
$('autoRevealBtn').onclick = function(){ ownerAction('/api/reveal', {action:'auto'}, '🕛 Back on the 00:01 schedule.'); };
$('eraseBtn').onclick = function(){
  if (!confirm('Erase BOTH boards? All predictions, resolutions, phones and reactions go. This cannot be undone.')) return;
  var typed = prompt('Type ERASE to confirm wiping both boards:');
  if (typed !== 'ERASE') { toast('Erase cancelled.'); return; }
  ownerAction('/api/erase', {confirm:'ERASE'}, '🧹 Both boards erased. Fresh start!');
};
function download(name, text, type) {
  var a = document.createElement('a');
  a.href = URL.createObjectURL(new Blob([text], {type:type})); a.download = name; a.click();
  URL.revokeObjectURL(a.href);
}
var csvCell = function(v){ return '"' + String(v == null ? '' : v).replace(/"/g, '""') + '"'; };
$('exportCsv').onclick = function(){
  if (!S || !S.ownerEntries) return;
  var rows = [['type','name','phone','text','category','confidence','hearts','laughs','crystals','created']].concat(
    S.ownerEntries.map(function(p){ return [p.type,p.name,p.phone,p.prediction,p.category,p.confidence,p.reactions.heart,p.reactions.laugh,p.reactions.crystal,new Date(p.createdAt).toISOString()]; }));
  download('2027-predictions-resolutions.csv', rows.map(function(r){ return r.map(csvCell).join(','); }).join('\\n'), 'text/csv');
};
$('exportJson').onclick = function(){ if (S && S.ownerEntries) download('2027-predictions-resolutions.json', JSON.stringify({predictions:S.ownerPredictions, resolutions:S.ownerResolutions}, null, 2), 'application/json'); };
$('copyList').onclick = function(){
  if (!S || !S.ownerEntries) return;
  var fmt = function(p){ return p.name + (p.phone ? ' (' + p.phone + ')' : '') + ': ' + p.prediction + ' [' + p.category + ', ' + p.confidence + '%]'; };
  var text = 'PREDICTIONS\\n' + S.ownerPredictions.map(fmt).join('\\n') + '\\n\\nRESOLUTIONS\\n' + S.ownerResolutions.map(fmt).join('\\n');
  if (navigator.clipboard) navigator.clipboard.writeText(text).then(function(){ toast('📋 Copied.'); }, function(){ toast('Copy blocked — use Download CSV instead.'); });
  else toast('Copy blocked — use Download CSV instead.');
};

// ---- confetti / fireworks (canvas, no external images) ----
var fx = $('fx'), fctx = fx.getContext('2d'), parts = [], fxRunning = false;
function sizeFx(){ fx.width = innerWidth; fx.height = innerHeight; }
addEventListener('resize', sizeFx); sizeFx();
var FX_COLOURS = ['#f5c451','#ffdf8e','#ff6ec7','#3ee6c4','#ff9d5c','#ffffff'];
function celebrate(n) {
  if (matchMedia('(prefers-reduced-motion: reduce)').matches) return;
  for (var i = 0; i < n; i++) {
    parts.push({
      x: Math.random() * fx.width, y: -20 - Math.random() * fx.height * 0.3,
      vx: (Math.random() - 0.5) * 2.4, vy: 2 + Math.random() * 3.4,
      w: 5 + Math.random() * 7, h: 8 + Math.random() * 8,
      rot: Math.random() * Math.PI, vr: (Math.random() - 0.5) * 0.25,
      colour: FX_COLOURS[i % FX_COLOURS.length], life: 220 + Math.random() * 120
    });
  }
  if (!fxRunning) { fxRunning = true; requestAnimationFrame(fxStep); }
}
function fxStep() {
  fctx.clearRect(0, 0, fx.width, fx.height);
  parts = parts.filter(function(p){ return p.life > 0 && p.y < fx.height + 30; });
  parts.forEach(function(p){
    p.x += p.vx + Math.sin(p.life / 9) * 0.8; p.y += p.vy; p.rot += p.vr; p.life--;
    fctx.save(); fctx.translate(p.x, p.y); fctx.rotate(p.rot);
    fctx.fillStyle = p.colour; fctx.globalAlpha = Math.min(1, p.life / 60);
    fctx.fillRect(-p.w / 2, -p.h / 2, p.w, p.h); fctx.restore();
  });
  if (parts.length) requestAnimationFrame(fxStep);
  else { fxRunning = false; fctx.clearRect(0, 0, fx.width, fx.height); }
}

if (ownerKey) $('ownerPanel').classList.remove('hidden');
$('name').value = localStorage.getItem('pred2027-name') || '';
$('phone').value = localStorage.getItem('pred2027-phone') || '';
renderChips();
$('tabAdd').classList.add('on');
refresh().then(tickCountdown);
</script>
</body>
</html>
`;

const server = http.createServer(async (req, res) => {
  const url = new URL(req.url, 'http://x');
  const p = url.pathname;
  try {
    if (p === '/api/health') {
      return send(res, ready ? 200 : 503, {
        ok: ready, ready, storage: useUpstash ? 'upstash' : 'file',
        predictions: entriesOfType('prediction').length,
        resolutions: entriesOfType('resolution').length,
        totalEntries: db.predictions.length,
        uniqueUsers: uniqueUsers(), uniquePredictors: uniqueUsers('prediction'), uniqueResolvers: uniqueUsers('resolution'),
        revealed: isRevealed(), revealAt: REVEAL_AT, error: storageError,
      });
    }
    if (p.startsWith('/api/')) {
      if (!ready) return send(res, 503, { error: 'Warming up — try again in a few seconds.' });
      const body = req.method === 'POST' ? await readBody(req) : {};
      const token = clean(body.token, 80);

      if (p === '/api/state') return send(res, 200, stateFor(token, body.ownerKey));

      if (p === '/api/predict' || p === '/api/resolution' || p === '/api/submit') {
        // One form, separate fields: {predictionText, resolutionText} (also
        // {prediction, resolution}). Legacy single-entry bodies
        // {type, prediction|text} still work via /api/predict, /api/resolution.
        let predText = '', resText = '';
        if ('predictionText' in body || 'resolutionText' in body) {
          predText = String(body.predictionText || '').trim().slice(0, 280);
          resText = String(body.resolutionText || '').trim().slice(0, 280);
        } else if ('prediction' in body && 'resolution' in body) {
          predText = String(body.prediction || '').trim().slice(0, 280);
          resText = String(body.resolution || '').trim().slice(0, 280);
        } else {
          const type = (p === '/api/resolution' || body.type === 'resolution') ? 'resolution' : 'prediction';
          const text = String(body.prediction || body.resolution || body.text || '').trim().slice(0, 280);
          if (type === 'resolution') resText = text; else predText = text;
        }
        const name = clean(body.name, 40);
        const phone = normalisePhone(body.phone);
        if (!token) return send(res, 400, { error: 'Missing device token — refresh and try again.' });
        if (name.length < 1) return send(res, 400, { error: 'Please enter your name.' });
        if (!phone) return send(res, 400, { error: 'Please enter a valid phone number — it is how we count unique people (never shown on the wall).' });
        if (!predText && !resText) {
          return send(res, 400, { error: '✍️ Add a prediction, a resolution, or both — both fields are empty.' });
        }
        const wanted = [];
        if (predText) wanted.push({ type: 'prediction', noun: 'prediction', text: predText,
          category: body.predictionCategory || body.category, confidence: body.predictionConfidence != null ? body.predictionConfidence : body.confidence });
        if (resText) wanted.push({ type: 'resolution', noun: 'resolution', text: resText,
          category: body.resolutionCategory || body.category, confidence: body.resolutionConfidence != null ? body.resolutionConfidence : body.confidence });
        // Validate everything before inserting anything (no partial offensive/short saves).
        if (!moderate(name)) {
          return send(res, 400, { error: '🚫 That name is blocked — keep it party-friendly.' });
        }
        for (const w of wanted) {
          if (w.text.length < 3) return send(res, 400, { error: `Please write your ${w.noun} (a few words at least).` });
          if (!moderate(w.text)) {
            return send(res, 400, { error: `🚫 That ${w.noun} is blocked — keep it party-friendly and try another ${w.noun}.` });
          }
          const cats = categoriesFor(w.type);
          w.category = cats.includes(w.category) ? w.category : 'Wild card';
          let conf = parseInt(w.confidence, 10);
          if (isNaN(conf)) conf = 70;
          w.confidence = Math.max(1, Math.min(100, conf));
        }
        // Limits are per type: a type at its limit is skipped (reported back),
        // the other filled type still goes in.
        const accepted = [], skipped = [];
        const now = Date.now();
        for (const w of wanted) {
          if (entriesForPhone(phone.key, w.type) >= MAX_PER_PHONE) {
            skipped.push({ type: w.type, reason: `That phone already has ${MAX_PER_PHONE} ${w.noun}s — the limit per phone, so this ${w.noun} was not added.` });
            continue;
          }
          db.predictions.push({
            id: uid(), type: w.type, name, phone: phone.display, phoneKey: phone.key,
            prediction: w.text, category: w.category, confidence: w.confidence,
            reactions: { heart: 0, laugh: 0, crystal: 0 }, reactedBy: {},
            deviceToken: token, createdAt: now,
          });
          accepted.push(w.type);
        }
        if (!accepted.length) {
          return send(res, 429, { error: skipped.map(x => x.reason).join(' ') + ' 🎉' });
        }
        await save();
        const out = stateFor(token, body.ownerKey);
        out.submission = { accepted, skipped };
        return send(res, 200, out);
      }

      if (p === '/api/react') {
        if (!isRevealed()) return send(res, 403, { error: '🤫 The wall is sealed until 00:01 UAE time — reactions open at the reveal.' });
        const pred = db.predictions.find(x => x.id === body.id);
        if (!pred) return send(res, 404, { error: 'Entry not found.' });
        const reaction = REACTIONS.includes(body.reaction) ? body.reaction : null;
        if (!reaction) return send(res, 400, { error: 'Unknown reaction.' });
        pred.reactedBy = pred.reactedBy || {};
        const prev = pred.reactedBy[token];
        if (prev === reaction) { pred.reactions[reaction]--; delete pred.reactedBy[token]; }
        else {
          if (prev) pred.reactions[prev]--;
          pred.reactions[reaction]++; pred.reactedBy[token] = reaction;
        }
        await save();
        return send(res, 200, stateFor(token, body.ownerKey));
      }

      if (p === '/api/delete') {
        if (!isOwner(body.ownerKey)) return send(res, 403, { error: 'Owner key required.' });
        const before = db.predictions.length;
        db.predictions = db.predictions.filter(x => x.id !== body.id);
        if (db.predictions.length === before) return send(res, 404, { error: 'Entry not found.' });
        await save();
        return send(res, 200, stateFor(token, body.ownerKey));
      }

      // Owner reveal override for testing: reveal now / hide again / auto schedule.
      if (p === '/api/reveal') {
        if (!isOwner(body.ownerKey)) return send(res, 403, { error: 'Owner key required.' });
        if (body.action === 'reveal') db.revealOverride = 'revealed';
        else if (body.action === 'hide') db.revealOverride = 'hidden';
        else if (body.action === 'auto') db.revealOverride = null;
        else return send(res, 400, { error: 'Unknown reveal action.' });
        await save();
        return send(res, 200, stateFor(token, body.ownerKey));
      }

      // Owner erase: wipe BOTH boards (predictions + resolutions) after test tries.
      if (p === '/api/erase') {
        if (!isOwner(body.ownerKey)) return send(res, 403, { error: 'Owner key required.' });
        if (body.confirm !== 'ERASE') return send(res, 400, { error: 'Type ERASE to confirm wiping the board.' });
        db.predictions = [];
        db.revealOverride = null;
        await save();
        return send(res, 200, stateFor(token, body.ownerKey));
      }
      return send(res, 404, { error: 'Not found.' });
    }

    // embedded page (single-file: no public/ folder)
    if (p === '/' || p === '/index.html') {
      res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-cache, must-revalidate' });
      return res.end(PAGE);
    }
    res.writeHead(404, { 'Content-Type': 'text/plain' }); return res.end('Not found');
  } catch (e) {
    console.error(e);
    send(res, 500, { error: 'Something went wrong — try again.' });
  }
});

load().then(() => server.listen(PORT, () => console.log(
  `2027 Predictions & Resolutions on :${PORT} storage=${useUpstash ? 'upstash' : 'file'} reveal=${new Date(REVEAL_AT).toISOString()}`)));
process.on('SIGTERM', async () => { await saveChain; process.exit(0); });
process.on('SIGINT', async () => { await saveChain; process.exit(0); });
