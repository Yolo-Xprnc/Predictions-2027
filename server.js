// 2027 Predictions — SINGLE-FILE deploy variant (server.js + package.json only).
// HTML/CSS/JS are embedded below in PAGE; no public/ folder needed.
// Standalone, zero dependencies, Node 18+
// Contribute-to-see predictions wall for a New Year party.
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

let db = { predictions: [] };
let ready = false;
let storageError = misconfigured ? 'Only one Upstash env var set — set both UPSTASH_REDIS_REST_URL and UPSTASH_REDIS_REST_TOKEN.' : null;
let saveChain = Promise.resolve();

const CATEGORIES = ['Love', 'Money', 'Travel', 'Health', 'Career', 'World', 'Wild card'];
const REACTIONS = ['heart', 'laugh', 'crystal'];

// ---------- moderation (basic hard-block) ----------
const HARD_BLOCK = [
  /\b(suicide|kill myself|self[- ]?harm)\b/i,
  /\b(rape|raping|molest)\b/i,
  /\b(murder|kill|killing|homicide|assassinate)\b.*\b(him|her|them|you|president|minister|king|queen)\b/i,
  /\b(gun|guns|shoot|shooting|bomb|terrorist)\b/i,
  /\b(fuck|shit|bitch|bastard|dick|pussy|cunt)\b/i,
  /\b(sex|sexual|porn|naked|nude)\b/i,
];
function moderate(text) {
  for (const re of HARD_BLOCK) if (re.test(text)) return false;
  return true;
}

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
async function load() {
  if (misconfigured) return;
  try {
    if (useUpstash) {
      const raw = await upstash(['GET', DB_KEY]);
      if (raw) db = JSON.parse(raw);
    } else if (fs.existsSync(DB_FILE)) {
      db = JSON.parse(fs.readFileSync(DB_FILE, 'utf8'));
    }
    if (!db || !Array.isArray(db.predictions)) db = { predictions: [] };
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
function contributed(token) {
  return !!token && db.predictions.some(p => p.deviceToken === token);
}
function publicPrediction(p, token) {
  return {
    id: p.id, name: p.name, prediction: p.prediction, category: p.category,
    confidence: p.confidence, reactions: p.reactions, createdAt: p.createdAt,
    mine: !!token && p.deviceToken === token,
    myReaction: (token && p.reactedBy && p.reactedBy[token]) || null,
  };
}
function stateFor(token, ownerKey) {
  const owner = isOwner(ownerKey);
  const canSee = owner || contributed(token);
  const people = new Set(db.predictions.map(p => p.deviceToken || p.name.toLowerCase()));
  const out = {
    ok: true, ready, contributed: contributed(token), owner,
    count: db.predictions.length, peopleCount: people.size,
    categories: CATEGORIES,
    predictions: canSee
      ? [...db.predictions].sort((a, b) => b.createdAt - a.createdAt).map(p => publicPrediction(p, token))
      : [],
  };
  if (owner) {
    out.ownerPredictions = [...db.predictions].sort((a, b) => b.createdAt - a.createdAt)
      .map(p => ({ id: p.id, name: p.name, phone: p.phone || '', prediction: p.prediction, category: p.category, confidence: p.confidence, reactions: p.reactions, createdAt: p.createdAt }));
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

// rate limit: max 10 predictions per device token (party-friendly)
function rateOk(token) {
  return db.predictions.filter(p => p.deviceToken === token).length < 10;
}

// ---------- embedded page (HTML + CSS + JS, single-file deploy) ----------
const PAGE = `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<title>2027 Predictions — New Year's Eve</title>
<meta name="theme-color" content="#0b1026">
<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 100 100'%3E%3Ctext y='.9em' font-size='90'%3E%F0%9F%94%AE%3C/text%3E%3C/svg%3E">
<style>
*{box-sizing:border-box}
:root{--gold:#f5c451;--gold2:#ffdf8e;--ink:#0b1026;--card:rgba(255,255,255,.07);--line:rgba(245,196,81,.35);--text:#f7f3e8;--muted:#c9c4d8}
html,body{margin:0;padding:0}
body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,sans-serif;color:var(--text);min-height:100dvh;
 background:radial-gradient(900px 500px at 50% -10%,#3b2a6d 0%,transparent 60%),radial-gradient(700px 400px at 90% 110%,#6d2a4d 0%,transparent 55%),linear-gradient(180deg,#0b1026,#141038 55%,#1d0f33)}
.stars{position:fixed;inset:0;pointer-events:none;opacity:.7;
 background-image:radial-gradient(2px 2px at 12% 22%,#fff,transparent),radial-gradient(1.5px 1.5px at 78% 14%,#ffe9a8,transparent),radial-gradient(2px 2px at 88% 44%,#fff,transparent),radial-gradient(1.5px 1.5px at 30% 64%,#fff,transparent),radial-gradient(2px 2px at 58% 82%,#ffe9a8,transparent),radial-gradient(1.5px 1.5px at 8% 88%,#fff,transparent),radial-gradient(1.5px 1.5px at 44% 36%,#fff,transparent),radial-gradient(2px 2px at 66% 58%,#fff,transparent)}
.wrap{position:relative;max-width:640px;margin:0 auto;padding:20px 16px 48px}
.hero{text-align:center;padding:18px 0 8px}
.sparks{font-size:22px;letter-spacing:8px}
h1{font-size:clamp(38px,10vw,58px);margin:8px 0 4px;line-height:1.05}
h1 span{background:linear-gradient(90deg,var(--gold),#ff9d5c,var(--gold2));-webkit-background-clip:text;background-clip:text;color:transparent}
.tagline{color:var(--muted);font-size:17px;line-height:1.45;margin:6px 0}
.count{display:inline-block;margin:10px 0 4px;padding:7px 16px;border:1px solid var(--line);border-radius:999px;background:rgba(245,196,81,.12);font-weight:700;color:var(--gold2)}
.card{background:var(--card);border:1px solid var(--line);border-radius:20px;padding:20px;margin:18px 0;backdrop-filter:blur(6px)}
.card h2,.wall-head h2{margin:0 0 14px;font-size:24px}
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
.ghost{padding:11px 16px;border-radius:12px;border:1px solid var(--line);background:transparent;color:var(--gold2);font-size:15px;font-weight:700;cursor:pointer;touch-action:manipulation}
.ghost.small{font-size:13px;padding:8px 12px}
.hint{color:var(--muted);font-size:14px;line-height:1.45}
.hidden{display:none!important}
.wall-head{text-align:center;margin:22px 0 6px}
.pred{background:var(--card);border:1px solid rgba(255,255,255,.16);border-radius:18px;padding:16px;margin:12px 0}
.pred.mine{border-color:var(--gold);background:rgba(245,196,81,.13);box-shadow:0 0 0 1px var(--gold)}
.pred .meta{display:flex;flex-wrap:wrap;gap:8px;align-items:center;color:var(--muted);font-size:13px}
.pred .who{font-weight:800;color:var(--text);font-size:16px}
.badge{padding:3px 10px;border-radius:999px;background:rgba(255,255,255,.12);font-size:12px;font-weight:700}
.badge.you{background:var(--gold);color:#241a00}
.pred p{font-size:19px;line-height:1.45;margin:10px 0}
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
@media (prefers-reduced-motion:reduce){*{transition:none!important;animation:none!important}}
</style>
</head>
<body>
<div class="stars" aria-hidden="true"></div>
<main class="wrap">
  <header class="hero">
    <div class="sparks" aria-hidden="true">✨ 🎆 🥂 🎇 ✨</div>
    <h1>2027 <span>Predictions</span></h1>
    <p class="tagline">One prediction each. Then the wall opens.<br>See what everyone here thinks 2027 holds… 🔮</p>
    <p class="count" id="countPill">🔮 Loading…</p>
  </header>

  <!-- Step 1: contribute -->
  <section id="formCard" class="card">
    <h2>Make your prediction</h2>
    <label>Your name *
      <input id="name" maxlength="40" placeholder="e.g. Chips" autocomplete="name">
    </label>
    <label>Phone <span class="opt">(optional — only the host sees it, never shown on the wall)</span>
      <input id="phone" maxlength="25" placeholder="+971 …" autocomplete="tel" inputmode="tel">
    </label>
    <label>Your 2027 prediction *
      <textarea id="prediction" maxlength="280" rows="3" placeholder="In 2027, …"></textarea>
    </label>
    <div class="charcount"><span id="charCount">0</span>/280</div>
    <div class="chips" id="chips" role="group" aria-label="Category"></div>
    <label class="conf">How sure are you? <b id="confVal">70%</b>
      <input id="confidence" type="range" min="1" max="100" value="70">
    </label>
    <button id="submitBtn" class="primary">🔮 Add mine &amp; see the wall</button>
    <p class="hint">You only see everyone else's predictions after you add yours. Fair's fair.</p>
  </section>

  <!-- Step 2: wall -->
  <section id="wall" class="hidden">
    <div class="wall-head">
      <h2>🎉 The 2027 Wall</h2>
      <p id="wallCount" class="hint"></p>
      <button id="anotherBtn" class="ghost">➕ Add another prediction</button>
    </div>
    <div id="wallList"></div>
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
        <p class="hint">Phone numbers below are owner-only. Export before the party ends.</p>
        <div class="row">
          <button id="exportCsv" class="ghost">⬇️ Download CSV</button>
          <button id="exportJson" class="ghost">⬇️ Download JSON</button>
          <button id="copyList" class="ghost">📋 Copy list</button>
        </div>
        <div id="ownerList"></div>
      </div>
    </div>
  </section>

  <a class="yolox-link" href="https://yolo-x.onrender.com" target="_blank" rel="noopener noreferrer">🌋 Play Yolo-X<span>Get together. Do the unforgettable.</span></a>

  <footer>2027 Predictions · Made for New Year's Eve 🎆<br>We'll check back in a year and see who was right.</footer>
</main>
<div id="toast" class="toast hidden" role="status"></div>
<script>
const $ = id => document.getElementById(id);
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const CAT_ICON = {Love:'❤️',Money:'💰',Travel:'✈️',Health:'🌿',Career:'🚀',World:'🌍','Wild card':'🃏'};
const REACT_ICON = {heart:'❤️',laugh:'😂',crystal:'🔮'};

let token = localStorage.getItem('pred2027-token');
if (!token) { token = (crypto.randomUUID ? crypto.randomUUID() : 't' + Date.now() + Math.random().toString(36).slice(2)); localStorage.setItem('pred2027-token', token); }
let ownerKey = sessionStorage.getItem('pred2027-owner') || '';
let category = 'Wild card';
let S = null;

function toast(msg) {
  const t = $('toast'); t.textContent = msg; t.classList.remove('hidden');
  clearTimeout(t._h); t._h = setTimeout(() => t.classList.add('hidden'), 3400);
}
async function api(path, body) {
  const r = await fetch(path, {method:'POST', headers:{'Content-Type':'application/json'}, body: JSON.stringify({...body, token, ownerKey})});
  const j = await r.json().catch(() => ({}));
  if (!r.ok) throw new Error(j.error || 'Something went wrong — try again.');
  return j;
}
function renderChips(cats) {
  $('chips').innerHTML = cats.map(c =>
    \`<button type="button" class="chip \${c===category?'on':''}" data-cat="\${esc(c)}">\${CAT_ICON[c]||''} \${esc(c)}</button>\`).join('');
  document.querySelectorAll('.chip').forEach(b => b.onclick = () => { category = b.dataset.cat; renderChips(cats); });
}
function render() {
  if (!S) return;
  $('countPill').textContent = \`🔮 \${S.count} prediction\${S.count===1?'':'s'} · \${S.peopleCount} \${S.peopleCount===1?'person':'people'} so far\`;
  renderChips(S.categories);
  const showWall = S.contributed || S.owner;
  $('wall').classList.toggle('hidden', !showWall);
  $('formCard').classList.toggle('hidden', showWall && !$('formCard').dataset.again);
  if (showWall) {
    $('wallCount').textContent = \`\${S.count} predictions from \${S.peopleCount} people — yours is highlighted in gold.\`;
    $('wallList').innerHTML = S.predictions.map(p => \`
      <article class="pred \${p.mine?'mine':''}">
        <div class="meta"><span class="who">\${esc(p.name)}</span>
          \${p.mine?'<span class="badge you">You</span>':''}
          <span class="badge">\${CAT_ICON[p.category]||''} \${esc(p.category)}</span>
          <span>\${p.confidence}% sure</span></div>
        <p>\${esc(p.prediction)}</p>
        <div class="reacts">\${Object.keys(REACT_ICON).map(r =>
          \`<button class="react \${p.myReaction===r?'on':''}" data-id="\${p.id}" data-r="\${r}" aria-label="React \${r}">\${REACT_ICON[r]} \${p.reactions[r]||0}</button>\`).join('')}
        </div>
      </article>\`).join('') || '<p class="hint">No predictions yet — be the first.</p>';
    document.querySelectorAll('.react').forEach(b => b.onclick = async () => {
      try { S = await api('/api/react', {id:b.dataset.id, reaction:b.dataset.r}); render(); }
      catch (e) { toast(e.message); }
    });
  }
  if (S.owner && S.ownerPredictions) {
    $('ownerTools').classList.remove('hidden');
    $('ownerList').innerHTML = S.ownerPredictions.map(p => \`
      <div class="owner-item"><button class="del" data-id="\${p.id}">Delete</button>
        <b>\${esc(p.name)}</b> \${p.phone ? '· 📱 ' + esc(p.phone) : '· no phone'}<br>
        \${esc(p.prediction)}<br><span class="hint">\${esc(p.category)} · \${p.confidence}% · \${new Date(p.createdAt).toLocaleString()}</span>
      </div>\`).join('') || '<p class="hint">No predictions yet.</p>';
    document.querySelectorAll('.del').forEach(b => b.onclick = async () => {
      if (!confirm('Delete this prediction?')) return;
      try { S = await api('/api/delete', {id:b.dataset.id}); render(); toast('Deleted.'); }
      catch (e) { toast(e.message); }
    });
  }
}
async function refresh() {
  try { S = await api('/api/state', {}); render(); }
  catch (e) { $('countPill').textContent = '🔮 ' + e.message; }
}
$('prediction').addEventListener('input', e => $('charCount').textContent = e.target.value.length);
$('confidence').addEventListener('input', e => $('confVal').textContent = e.target.value + '%');
$('submitBtn').onclick = async () => {
  const btn = $('submitBtn'); btn.disabled = true;
  try {
    S = await api('/api/predict', {
      name: $('name').value, phone: $('phone').value, prediction: $('prediction').value,
      category, confidence: $('confidence').value,
    });
    localStorage.setItem('pred2027-name', $('name').value.trim());
    delete $('formCard').dataset.again;
    $('prediction').value = ''; $('charCount').textContent = '0';
    render();
    toast('🎉 You are on the wall!');
    $('wall').scrollIntoView({behavior:'smooth'});
  } catch (e) { toast(e.message); }
  btn.disabled = false;
};
$('anotherBtn').onclick = () => {
  $('formCard').dataset.again = '1'; render();
  $('name').value = localStorage.getItem('pred2027-name') || $('name').value;
  $('formCard').scrollIntoView({behavior:'smooth'}); $('prediction').focus();
};
$('ownerToggle').onclick = () => $('ownerPanel').classList.toggle('hidden');
$('ownerBtn').onclick = async () => {
  ownerKey = $('ownerKey').value.trim();
  try {
    S = await api('/api/state', {});
    if (!S.owner) { ownerKey = ''; toast('That owner key was not accepted.'); return; }
    sessionStorage.setItem('pred2027-owner', ownerKey);
    render(); toast('👑 Owner view unlocked.');
  } catch (e) { toast(e.message); }
};
function download(name, text, type) {
  const a = document.createElement('a');
  a.href = URL.createObjectURL(new Blob([text], {type})); a.download = name; a.click();
  URL.revokeObjectURL(a.href);
}
const csvCell = v => '"' + String(v ?? '').replace(/"/g, '""') + '"';
$('exportCsv').onclick = () => {
  if (!S?.ownerPredictions) return;
  const rows = [['name','phone','prediction','category','confidence','hearts','laughs','crystals','created'],
    ...S.ownerPredictions.map(p => [p.name,p.phone,p.prediction,p.category,p.confidence,p.reactions.heart,p.reactions.laugh,p.reactions.crystal,new Date(p.createdAt).toISOString()])];
  download('2027-predictions.csv', rows.map(r => r.map(csvCell).join(',')).join('\\n'), 'text/csv');
};
$('exportJson').onclick = () => { if (S?.ownerPredictions) download('2027-predictions.json', JSON.stringify(S.ownerPredictions, null, 2), 'application/json'); };
$('copyList').onclick = async () => {
  if (!S?.ownerPredictions) return;
  const text = S.ownerPredictions.map(p => \`\${p.name}\${p.phone?' ('+p.phone+')':''}: \${p.prediction} [\${p.category}, \${p.confidence}%]\`).join('\\n');
  try { await navigator.clipboard.writeText(text); toast('📋 Copied.'); }
  catch { toast('Copy blocked — use Download CSV instead.'); }
};
if (ownerKey) $('ownerPanel').classList.remove('hidden');
$('name').value = localStorage.getItem('pred2027-name') || '';
refresh();
</script>
</body>
</html>
`;

const server = http.createServer(async (req, res) => {
  const url = new URL(req.url, 'http://x');
  const p = url.pathname;
  try {
    if (p === '/api/health') {
      return send(res, ready ? 200 : 503, { ok: ready, ready, storage: useUpstash ? 'upstash' : 'file', predictions: db.predictions.length, error: storageError });
    }
    if (p.startsWith('/api/')) {
      if (!ready) return send(res, 503, { error: 'Warming up — try again in a few seconds.' });
      const body = req.method === 'POST' ? await readBody(req) : {};
      const token = clean(body.token, 80);

      if (p === '/api/state') return send(res, 200, stateFor(token, body.ownerKey));

      if (p === '/api/predict') {
        const name = clean(body.name, 40);
        const phone = clean(body.phone, 25);
        const prediction = String(body.prediction || '').trim().slice(0, 280);
        const category = CATEGORIES.includes(body.category) ? body.category : 'Wild card';
        let confidence = parseInt(body.confidence, 10);
        if (isNaN(confidence)) confidence = 70;
        confidence = Math.max(1, Math.min(100, confidence));
        if (!token) return send(res, 400, { error: 'Missing device token — refresh and try again.' });
        if (name.length < 1) return send(res, 400, { error: 'Please enter your name.' });
        if (prediction.length < 3) return send(res, 400, { error: 'Please write your prediction (a few words at least).' });
        if (phone && !/^[+()\-.\s\d]{6,25}$/.test(phone)) return send(res, 400, { error: 'That phone number looks odd — check it or leave it blank.' });
        if (!moderate(name + ' ' + prediction)) return send(res, 400, { error: 'That one does not fit the party guidelines — try another prediction.' });
        if (!rateOk(token)) return send(res, 429, { error: 'That is plenty of predictions from this phone — enjoy the party! 🎉' });
        const pred = {
          id: uid(), name, phone, prediction, category, confidence,
          reactions: { heart: 0, laugh: 0, crystal: 0 }, reactedBy: {},
          deviceToken: token, createdAt: Date.now(),
        };
        db.predictions.push(pred);
        await save();
        return send(res, 200, stateFor(token, body.ownerKey));
      }

      if (p === '/api/react') {
        if (!contributed(token)) return send(res, 403, { error: 'Make your prediction first to join the wall.' });
        const pred = db.predictions.find(x => x.id === body.id);
        if (!pred) return send(res, 404, { error: 'Prediction not found.' });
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
        if (db.predictions.length === before) return send(res, 404, { error: 'Prediction not found.' });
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

load().then(() => server.listen(PORT, () => console.log(`2027 Predictions on :${PORT} storage=${useUpstash ? 'upstash' : 'file'}`)));
process.on('SIGTERM', async () => { await saveChain; process.exit(0); });
process.on('SIGINT', async () => { await saveChain; process.exit(0); });
