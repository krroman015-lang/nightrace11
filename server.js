'use strict';
// Night Race — сервер обмена между игроками. Без зависимостей, нужен только Node.js 16+.
const http = require('http'), fs = require('fs'), path = require('path'), crypto = require('crypto');
const PORT = process.env.PORT || 3000;
const DATA = process.env.DATA_FILE || path.join(__dirname, 'data.json');
const ADMIN_KEY = process.env.ADMIN_KEY || 'dan123'; // секрет админа (лучше задать в переменных Render)
const FEE = 0.05; // комиссия 5% с продаж за монеты R

let db = { players: {}, offers: {}, nextId: 1, nicks: {} };
try { db = JSON.parse(fs.readFileSync(DATA, 'utf8')); } catch (e) {}
db.nicks = db.nicks || {};
const rooms = {}; // комнаты заездов живут только в памяти
let dirty = false;
const save = () => { dirty = true; };
function flush() { if (!dirty) return; dirty = false; try { fs.writeFileSync(DATA + '.tmp', JSON.stringify(db)); fs.renameSync(DATA + '.tmp', DATA); } catch (e) { console.error('save error', e.message); } }
setInterval(flush, 2000);
for (const sig of ['SIGTERM', 'SIGINT']) process.on(sig, () => { dirty = true; flush(); process.exit(0); });

// чистка старых закрытых лотов
setInterval(() => { const lim = Date.now() - 864e5; for (const id in db.offers) { const o = db.offers[id]; if (!o.open && o.done < lim) delete db.offers[id]; } save(); }, 36e5);

const hits = new Map();
function limited(ip) { const t = Date.now(), h = hits.get(ip) || { n: 0, t }; if (t - h.t > 6e4) { h.n = 0; h.t = t; } h.n++; hits.set(ip, h); return h.n > RATE; }
setInterval(() => hits.clear(), 6e5);
const RATE = 400; // запросов в минуту с одного адреса (во время заезда игра опрашивает сервер ~1.5 раза в секунду)

const CORS = { 'Access-Control-Allow-Origin': '*', 'Access-Control-Allow-Methods': 'GET,POST,OPTIONS', 'Access-Control-Allow-Headers': 'Content-Type', 'Access-Control-Max-Age': '86400' };
function send(res, code, obj) { res.writeHead(code, Object.assign({ 'Content-Type': 'application/json; charset=utf-8' }, CORS)); res.end(JSON.stringify(obj)); }
function body(req) { return new Promise((ok, no) => { let s = ''; req.on('data', c => { s += c; if (s.length > 4096) { no(new Error('big')); req.destroy(); } }); req.on('end', () => { try { ok(JSON.parse(s || '{}')); } catch (e) { no(e); } }); }); }

const cleanName0 = n => String(n || '').replace(/[^\p{L}\p{N} _.-]/gu, '').trim().slice(0, 12) || 'Гонщик';
const cleanName = n => cleanName0(n);
const isSkin = n => Number.isInteger(n) && n >= 1 && n <= 500;
const isR = n => Number.isInteger(n) && n >= 10 && n <= 1e6;
const eq = (a, b) => { const x = Buffer.from(String(a)), y = Buffer.from(String(b)); return x.length === y.length && crypto.timingSafeEqual(x, y); };
const auth = b => { const p = db.players[b.id]; return p && typeof b.key === 'string' && eq(p.key, b.key) ? p : null; };

function uniqueNick(base) {
  const n = cleanName(base);
  if (!db.nicks[n.toLowerCase()]) return n;
  for (let i = 0; i < 80; i++) { const c = n.slice(0, 12) + '#' + (100 + Math.floor(Math.random() * 9000)); if (!db.nicks[c.toLowerCase()]) return c; }
  return n + '#' + Date.now() % 100000;
}
function initPlayer(id, p) {
  p.friends = p.friends || []; p.inc = p.inc || []; p.out = p.out || []; p.invites = p.invites || [];
  if (!p.nick) { p.nick = uniqueNick(p.name); db.nicks[p.nick.toLowerCase()] = id; }
  p.seen = p.seen || 0;
}
for (const id in db.players) initPlayer(id, db.players[id]);
const byNick = n => { const id = db.nicks[String(n || '').trim().toLowerCase()]; return id && db.players[id] ? { id, p: db.players[id] } : null; };
const online = p => Date.now() - (p.seen || 0) < 45000;
const rm = (arr, v) => { const i = arr.indexOf(v); if (i >= 0) arr.splice(i, 1); };
const openCount = id => Object.values(db.offers).filter(o => o.open && o.seller === id).length;
function give(p, k, v) { p.seq++; p.inbox.push({ seq: p.seq, k, v }); if (p.inbox.length > 500) p.inbox.shift(); }
const pub = o => ({ id: o.id, seller: o.seller, name: (db.players[o.seller] || {}).nick || o.name, give: o.give, wantSkin: o.wantSkin || 0, wantR: o.wantR || 0, t: o.t, to: o.to && db.players[o.to] ? db.players[o.to].nick : '' });

function once(p, b, fn) { // идемпотентность: повтор с тем же rid возвращает прежний результат
  const rid = typeof b.rid === 'string' ? b.rid.slice(0, 40) : '';
  if (rid && p.done[rid]) return p.done[rid];
  const r = fn();
  if (rid && r.ok) { p.done[rid] = r; p.rids.push(rid); while (p.rids.length > 200) delete p.done[p.rids.shift()]; }
  return r;
}


const CODE_CH = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
const newRP = () => ({ dist: 0, px: 0, alive: true, seen: Date.now() });
function myRoom(b, p) { const r = rooms[String(b.code || p.room || '').toUpperCase()]; return r && r.players[p.id0] ? r : null; }
function leaveRoom(p) { const r = rooms[p.room]; p.room = ''; if (!r || !r.players[p.id0]) return; delete r.players[p.id0];
  const ids = Object.keys(r.players); if (!ids.length) { delete rooms[r.code]; return; } if (r.host === p.id0) r.host = ids[0]; tickRoom(r); }
function tickRoom(r) { const now = Date.now();
  for (const id in r.players) { const pl = r.players[id];
    if (r.status === 'lobby' && now - pl.seen > 30000) { delete r.players[id]; if (db.players[id]) db.players[id].room = ''; }
    else if (r.status === 'racing' && pl.alive && now > r.startAt + 3000 && now - pl.seen > 10000) pl.alive = false; }
  const ids = Object.keys(r.players); if (!ids.length) { delete rooms[r.code]; return; }
  if (!r.players[r.host]) r.host = ids[0];
  if (r.status === 'racing' && now > r.startAt && ids.every(id => !r.players[id].alive)) r.status = 'done'; }
function view(r) { const now = Date.now(); return { code: r.code, host: (db.players[r.host] || {}).nick || '', status: r.status, seed: r.seed, map: r.map, startAt: r.startAt, now,
  players: Object.keys(r.players).map(id => { const pl = r.players[id], p = db.players[id] || {}; return { nick: p.nick || '?', dist: pl.dist, px: pl.px, alive: pl.alive, online: now - pl.seen < 15000, host: id === r.host, v: p.adm ? 1 : 0, wx: pl.wx, wz: pl.wz, wh: pl.wh }; }), max: r.max || 5, ow: r.ow ? 1 : 0 }; }
setInterval(() => { const lim = Date.now() - 36e5; for (const c in rooms) { tickRoom(rooms[c]); if (rooms[c] && rooms[c].created < lim) delete rooms[c]; } }, 6e4);

const routes = {
  register(b) { if (Object.keys(db.players).length > 200000) return [503, { err: 'Сервер переполнен' }];
    const id = crypto.randomBytes(6).toString('hex'), key = crypto.randomBytes(16).toString('hex');
    const p = { key, name: cleanName(b.name), seq: 0, inbox: [], done: {}, rids: [] }; db.players[id] = p; initPlayer(id, p); save(); return [200, { ok: 1, id, key, nick: p.nick }]; },
  offer(b, p) { return [200, once(p, b, () => {
      const g = b.give, ws = b.wantSkin, wr = b.wantR;
      if (!isSkin(g)) return { err: 'Неверный предмет' };
      if (!(isSkin(ws) !== isR(wr))) return { err: 'Укажи цвет или цену в R' };
      if (ws === g) return { err: 'Нельзя менять цвет на такой же' };
      if (openCount(p.id0) >= 5) return { err: 'Максимум 5 открытых лотов' };
      let to = '';
      if (b.to) { const t = byNick(b.to); if (!t) return { err: 'Игрок с таким ником не найден' }; if (t.id === p.id0) return { err: 'Нельзя выставить лот самому себе' }; to = t.id; }
      const id = String(db.nextId++);
      db.offers[id] = { id, seller: p.id0, name: p.nick, give: g, wantSkin: isSkin(ws) ? ws : 0, wantR: isR(wr) ? wr : 0, t: Date.now(), open: true, to };
      save(); return { ok: 1, offerId: id }; })]; },
  accept(b, p) { return [200, once(p, b, () => {
      const o = db.offers[String(b.offerId)];
      if (!o || !o.open) return { err: 'Лот уже недоступен' };
      if (o.seller === p.id0) return { err: 'Нельзя обменяться с самим собой' };
      if (o.to && o.to !== p.id0) return { err: 'Это личный лот другого игрока' };
      const okPay = o.wantR ? b.payR === o.wantR : b.payS === o.wantSkin;
      if (!okPay) return { err: 'Неверная оплата' };
      o.open = false; o.done = Date.now();
      give(p, 'skin', o.give);
      const s = db.players[o.seller];
      if (s) { if (o.wantR) give(s, 'R', Math.floor(o.wantR * (1 - FEE))); else give(s, 'skin', o.wantSkin); }
      save(); return { ok: 1 }; })]; },
  cancel(b, p) { return [200, once(p, b, () => {
      const o = db.offers[String(b.offerId)];
      if (!o || !o.open || o.seller !== p.id0) return { err: 'Лот не найден' };
      o.open = false; o.done = Date.now(); give(p, 'skin', o.give); save(); return { ok: 1 }; })]; },

  offers(b, p) { const me = p.id0; return [200, { ok: 1, offers: Object.values(db.offers).filter(o => o.open && (!o.to || o.to === me || o.seller === me)).sort((a, b) => b.t - a.t).slice(0, 100).map(pub) }]; },
  nick(b, p) { const nn = cleanName(b.nick); const low = nn.toLowerCase(), old = p.nick.toLowerCase();
    if (low !== old && db.nicks[low]) return [409, { err: 'Этот ник уже занят' }];
    delete db.nicks[old]; p.nick = nn; db.nicks[low] = p.id0; save(); return [200, { ok: 1, nick: nn }]; },
  friends(b, p) { const now = Date.now();
    p.invites = p.invites.filter(i => now - i.t < 3e5 && rooms[i.code] && rooms[i.code].status === 'lobby');
    const name = id => db.players[id] ? db.players[id].nick : '?';
    return [200, { ok: 1, me: p.nick, friends: p.friends.filter(id => db.players[id]).map(id => ({ nick: name(id), online: online(db.players[id]), v: db.players[id].adm ? 1 : 0 })).sort((a, b) => b.online - a.online),
      inc: p.inc.filter(id => db.players[id]).map(name), out: p.out.filter(id => db.players[id]).map(name), invites: p.invites.map(i => ({ code: i.code, from: i.from })) }]; },
  'friend/add'(b, p) { const t = byNick(b.nick); if (!t) return [409, { err: 'Игрок с таким ником не найден' }]; if (t.id === p.id0) return [409, { err: 'Это ты сам :)' }];
    if (p.friends.includes(t.id)) return [409, { err: 'Вы уже друзья' }];
    if (p.inc.includes(t.id)) { rm(p.inc, t.id); rm(t.p.out, p.id0); p.friends.push(t.id); t.p.friends.push(p.id0); save(); return [200, { ok: 1, state: 'friends' }]; }
    if (p.out.includes(t.id)) return [409, { err: 'Заявка уже отправлена' }];
    if (p.out.length >= 50 || t.p.inc.length >= 100) return [409, { err: 'Слишком много заявок' }];
    p.out.push(t.id); t.p.inc.push(p.id0); save(); return [200, { ok: 1, state: 'sent' }]; },
  'friend/accept'(b, p) { const t = byNick(b.nick); if (!t || !p.inc.includes(t.id)) return [409, { err: 'Заявка не найдена' }];
    rm(p.inc, t.id); rm(t.p.out, p.id0); if (!p.friends.includes(t.id)) p.friends.push(t.id); if (!t.p.friends.includes(p.id0)) t.p.friends.push(p.id0); save(); return [200, { ok: 1 }]; },
  'friend/decline'(b, p) { const t = byNick(b.nick); if (t) { rm(p.inc, t.id); rm(t.p.out, p.id0); } save(); return [200, { ok: 1 }]; },
  'friend/remove'(b, p) { const t = byNick(b.nick); if (t) { rm(p.friends, t.id); rm(t.p.friends, p.id0); } save(); return [200, { ok: 1 }]; },
  'room/create'(b, p) { leaveRoom(p); if (Object.keys(rooms).length > 3000) return [503, { err: 'Сервер занят, попробуй позже' }];
    let code; do { code = Array.from({ length: 4 }, () => CODE_CH[Math.floor(Math.random() * CODE_CH.length)]).join(''); } while (rooms[code]);
    const m = Number.isInteger(b.map) && b.map >= 0 && b.map < 20 ? b.map : 0;
    const mx = Number.isInteger(b.max) ? Math.max(2, Math.min(5, b.max)) : 5;
    const r = rooms[code] = { code, host: p.id0, seed: crypto.randomInt(1, 2 ** 31 - 1), map: m, max: mx, ow: b.ow ? 1 : 0, status: 'lobby', startAt: 0, created: Date.now(), players: {} };
    r.players[p.id0] = newRP(); p.room = code; return [200, { ok: 1, room: view(r) }]; },
  'room/join'(b, p) { const code = String(b.code || '').trim().toUpperCase(), r = rooms[code]; if (!r) return [409, { err: 'Заезд с таким кодом не найден' }];
    if (r.players[p.id0]) { return [200, { ok: 1, room: view(r) }]; }
    if (r.status !== 'lobby') return [409, { err: 'Заезд уже идёт' }];
    if (Object.keys(r.players).length >= (r.max || 5)) return [409, { err: 'В заезде максимум ' + (r.max || 5) + ' игроков' }];
    leaveRoom(p); r.players[p.id0] = newRP(); p.room = code; return [200, { ok: 1, room: view(r) }]; },
  'room/leave'(b, p) { leaveRoom(p); return [200, { ok: 1 }]; },
  'room/state'(b, p) { const r = myRoom(b, p); if (!r) return [409, { err: 'Комната закрыта' }]; r.players[p.id0].seen = Date.now(); tickRoom(r); return [200, { ok: 1, room: view(r) }]; },
  'room/progress'(b, p) { const r = myRoom(b, p); if (!r) return [409, { err: 'Комната закрыта' }]; const now = Date.now(), pl = r.players[p.id0]; pl.seen = now;
    if (r.status === 'racing' && now >= r.startAt && pl.alive) { const d = Number(b.dist); if (Number.isFinite(d)) pl.dist = Math.max(pl.dist, Math.min(1e6, Math.floor(d))); pl.px = Math.max(-6, Math.min(6, Number(b.px) || 0)); if (!b.alive) pl.alive = false;
      const wx = Number(b.wx), wz = Number(b.wz), wh = Number(b.wh); if (Number.isFinite(wx) && Number.isFinite(wz)) { pl.wx = Math.max(-1e5, Math.min(1e5, wx)); pl.wz = Math.max(-1e5, Math.min(1e5, wz)); pl.wh = Number.isFinite(wh) ? wh : 0; } }
    tickRoom(r); return [200, { ok: 1, room: view(r) }]; },
  'room/start'(b, p) { const r = myRoom(b, p); if (!r) return [409, { err: 'Комната закрыта' }]; if (r.host !== p.id0) return [409, { err: 'Стартовать может только хозяин заезда' }];
    if (r.status !== 'lobby') return [409, { err: 'Заезд уже идёт' }];
    tickRoom(r); if (Object.keys(r.players).length < 2) return [409, { err: 'Нужно минимум 2 игрока' }];
    if (Number.isInteger(b.map) && b.map >= 0 && b.map < 20) r.map = b.map;
    if (b.ow != null) r.ow = b.ow ? 1 : 0;
    r.status = 'racing'; r.startAt = Date.now() + 5000; for (const id in r.players) Object.assign(r.players[id], { dist: 0, px: 0, alive: true, seen: Date.now() });
    return [200, { ok: 1, room: view(r) }]; },
  'room/again'(b, p) { const r = myRoom(b, p); if (!r) return [409, { err: 'Комната закрыта' }]; if (r.host !== p.id0) return [409, { err: 'Только хозяин заезда' }];
    if (r.status === 'done') { r.status = 'lobby'; r.seed = crypto.randomInt(1, 2 ** 31 - 1); for (const id in r.players) Object.assign(r.players[id], { dist: 0, px: 0, alive: true }); }
    return [200, { ok: 1, room: view(r) }]; },
  'room/invite'(b, p) { const r = myRoom(b, p); if (!r) return [409, { err: 'Сначала создай заезд' }]; if (r.status !== 'lobby') return [409, { err: 'Заезд уже идёт' }];
    const t = byNick(b.nick); if (!t || !p.friends.includes(t.id)) return [409, { err: 'Приглашать можно только друзей' }];
    t.p.invites = t.p.invites.filter(i => i.code !== r.code); t.p.invites.push({ code: r.code, from: p.nick, t: Date.now() }); return [200, { ok: 1 }]; },
  stats(b, p) { const td = Number(b.td), best = Number(b.best);
    if (Number.isFinite(td) && td >= 0) p.td = Math.min(1e9, Math.floor(td));
    if (Number.isFinite(best) && best >= 0) p.best = Math.min(1e7, Math.floor(best));
    if (Array.isArray(b.own)) p.own = b.own.filter(isSkin).slice(0, 200);
    if (Number.isInteger(b.eq) && b.eq >= 0 && b.eq <= 500) p.eq = b.eq;
    if (b.adm === 1) p.adm = 1;
    save(); return [200, { ok: 1 }]; },
  profile(b, p) { const t = byNick(b.nick);
    if (!t) return [409, { err: 'Игрок не найден' }];
    if (t.id !== p.id0 && !p.friends.includes(t.id)) return [409, { err: 'Не друг' }];
    return [200, { ok: 1, profile: { td: t.p.td || 0, best: t.p.best || 0, own: t.p.own || [], eq: t.p.eq || 0, v: t.p.adm ? 1 : 0 } }]; },
  online(b, p) { let n = 0; for (const id in db.players) if (online(db.players[id])) n++; return [200, { ok: 1, count: n }]; },
  'admin/give'(b, p) { if (typeof b.adm !== 'string' || !eq(b.adm, ADMIN_KEY)) return [409, { err: 'Не админ' }];
    return [200, once(p, b, () => { const t = byNick(b.nick); if (!t) return { err: 'Игрок не найден' };
      const a = Number(b.amount); if (!Number.isInteger(a) || a < 1 || a > 1e8) return { err: 'Сумма от 1 до 100 000 000' };
      give(t.p, 'R', a); p.adm = 1; save(); return { ok: 1, nick: t.p.nick }; })]; },
  claim(b, p) { return [200, { ok: 1, inbox: p.inbox }]; },
  ack(b, p) { const n = Number(b.seq) || 0; p.inbox = p.inbox.filter(e => e.seq > n); save(); return [200, { ok: 1 }]; }
};

http.createServer(async (req, res) => {
  const ip = (req.headers['x-forwarded-for'] || req.socket.remoteAddress || '').split(',')[0].trim();
  if (req.method === 'OPTIONS') { res.writeHead(204, CORS); return res.end(); }
  if (limited(ip)) return send(res, 429, { err: 'Слишком часто, подожди минуту' });
  const url = (req.url || '/').split('?')[0];
  try {
    if (req.method === 'GET') {
      if (url === '/offers') return send(res, 200, { ok: 1, offers: Object.values(db.offers).filter(o => o.open && !o.to).sort((a, b) => b.t - a.t).slice(0, 100).map(pub) });
      return send(res, 200, { ok: 1, msg: 'Night Race trade server' });
    }
    if (req.method !== 'POST') return send(res, 405, { err: 'method' });
    const name = url.slice(1), fn = Object.prototype.hasOwnProperty.call(routes, name) ? routes[name] : null;
    if (!fn) return send(res, 404, { err: 'not found' });
    const b = await body(req);
    if (name === 'register') { const [c, r] = fn(b); return send(res, c, r); }
    const p = auth(b);
    if (!p) return send(res, 401, { err: 'auth' });
    p.id0 = b.id; p.seen = Date.now();
    const [c, r] = fn(b, p);
    if (r.err) return send(res, r.err === 'auth' ? 401 : 409, r);
    return send(res, c, r);
  } catch (e) { return send(res, 400, { err: 'Неверный запрос' }); }
}).listen(PORT, () => console.log('Night Race trade server on :' + PORT));
