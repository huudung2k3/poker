const express = require('express');
const http = require('http');
const crypto = require('crypto');
const { WebSocketServer } = require('ws');

const app = express();
app.use(express.static(__dirname + '/public'));
const server = http.createServer(app);
const wss = new WebSocketServer({ server, maxPayload: 2048 });
const rooms = new Map();
const TURN_MS = 30000, STACK = 1500, LEVEL_MS = 5 * 60000;
const BLINDS = [[10,20],[15,30],[25,50],[50,100],[75,150],[100,200],[150,300],[200,400],[300,600],[500,1000],[1000,2000]];

// ---------- Chấm bài ----------
// Lá bài: [giá trị 2..14, chất 0..3]
function score5(c) {
  const v = c.map(x => x[0]).sort((a, b) => b - a);
  const flush = c.every(x => x[1] === c[0][1]);
  const n = {};
  v.forEach(x => (n[x] = (n[x] || 0) + 1));
  const g = Object.keys(n).map(Number).sort((a, b) => n[b] - n[a] || b - a);
  let high = 0;
  if (g.length === 5) {
    if (v[0] - v[4] === 4) high = v[0];
    else if (v[0] === 14 && v[1] === 5) high = 5; // A-2-3-4-5
  }
  const a = n[g[0]], b = n[g[1]];
  const rank = high && flush ? 8 : a === 4 ? 7 : a === 3 && b === 2 ? 6 : flush ? 5
    : high ? 4 : a === 3 ? 3 : a === 2 && b === 2 ? 2 : a === 2 ? 1 : 0;
  const kick = high ? [high] : g;
  return [0, 1, 2, 3, 4].reduce((s, i) => s * 15 + (kick[i] || 0), rank);
}
function best(cards) { // tốt nhất trong 7 lá: bỏ đi 2 lá
  let top = 0;
  for (let i = 0; i < 7; i++)
    for (let j = i + 1; j < 7; j++)
      top = Math.max(top, score5(cards.filter((_, k) => k !== i && k !== j)));
  return top;
}

// Tỉ lệ thắng khi all-in (chỉ dùng các lá đã lật, không dùng bài đã bỏ)
const rank = c => c.length === 7 ? best(c) : c.length === 5 ? score5(c)
  : Math.max(...c.map((_, i) => score5(c.filter((_, k) => k !== i))));
// Gom các lá cứu: thùng -> chỉ ghi chất, còn lại -> ghi theo số
function describe(p, board, outs, rest) {
  const isFlush = c => [5, 8].includes(Math.floor(rank([...p.cards, ...board, c]) / 15 ** 5));
  const suits = [], used = new Set();
  for (let s = 0; s < 4; s++) {
    const flush = outs.filter(c => c[1] === s && isFlush(c));
    if (flush.length < 3) continue;
    const mine = outs.filter(c => c[1] === s);
    mine.forEach(c => used.add(c));
    // lá cùng chất nhưng vẫn thua (vd: đối thủ thành cù lũ)
    suits.push({ s, except: rest.filter(c => c[1] === s && !mine.includes(c)).map(c => c[0]) });
  }
  const ranks = [];
  for (let v = 14; v >= 2; v--) {
    const left = outs.filter(c => c[0] === v && !used.has(c));
    if (!left.length) continue;
    const all = rest.filter(c => c[0] === v && !suits.some(x => x.s === c[1]));
    ranks.push({ v, suits: left.length === all.length ? null : left.map(c => c[1]) });
  }
  // đang có 3 lá cùng chất ở flop: cần 2 lá nữa
  const runner = board.length === 3 ? [0, 1, 2, 3].filter(s => [...p.cards, ...board].filter(c => c[1] === s).length === 3) : [];
  return { cards: outs, runner };
}
function odds(r) {
  const ps = r.players.filter(p => p.inHand && !p.folded);
  const seen = new Set([...r.board, ...ps.flatMap(p => p.cards)].map(String));
  const rest = [];
  for (let v = 2; v <= 14; v++) for (let s = 0; s < 4; s++) if (!seen.has(String([v, s]))) rest.push([v, s]);
  const winners = board => {
    const sc = ps.map(p => rank([...p.cards, ...board]));
    const top = Math.max(...sc);
    return ps.filter((_, i) => sc[i] === top);
  };
  const share = new Map(ps.map(p => [p, 0]));
  let total = 0;
  const count = extra => {
    const w = winners([...r.board, ...extra]);
    w.forEach(p => share.set(p, share.get(p) + 1 / w.length));
    total++;
  };
  const need = 5 - r.board.length;
  if (need === 0) count([]);
  else if (need === 1) rest.forEach(c => count([c]));
  else if (need === 2) rest.forEach((c, i) => rest.slice(i + 1).forEach(d => count([c, d])));
  else for (let t = 0; t < 3000; t++) { // trước flop: mô phỏng
    const pool = rest.slice();
    count(Array.from({ length: need }, () => pool.splice(crypto.randomInt(pool.length), 1)[0]));
  }
  const lead = need === 1 || need === 2 ? winners(r.board) : null;
  return new Map(ps.map(p => [p, {
    win: Math.round(share.get(p) * 100 / total),
    outs: lead && !lead.includes(p) ? describe(p, r.board, rest.filter(c => winners([...r.board, c]).includes(p)), rest) : null,
  }]));
}

const NAMES = ['Mậu thầu', 'Một đôi', 'Hai đôi', 'Sám cô', 'Sảnh', 'Thùng', 'Cù lũ', 'Tứ quý', 'Thùng phá sảnh'];
function handName(p, board) {
  if (!p.cards || p.cards.length < 2 || board.length < 3) return '';
  return NAMES[Math.floor(rank([...p.cards, ...board]) / 15 ** 5)];
}

// ---------- Ván bài ----------
function newDeck() {
  const d = [];
  for (let r = 2; r <= 14; r++) for (let s = 0; s < 4; s++) d.push([r, s]);
  for (let i = d.length - 1; i > 0; i--) {
    const j = crypto.randomInt(i + 1);
    [d[i], d[j]] = [d[j], d[i]];
  }
  return d;
}
const live = r => r.players.filter(p => p.inHand && !p.folded);
function nextIdx(r, from, ok) {
  for (let k = 1; k <= r.players.length; k++) {
    const i = (from + k) % r.players.length;
    if (ok(r.players[i])) return i;
  }
  return -1;
}
const canAct = p => p.inHand && !p.folded && p.chips > 0;
function pay(p, amt) {
  amt = Math.min(amt, p.chips);
  p.chips -= amt; p.bet += amt; p.total += amt;
}

function startHand(r) {
  if (!r.started) { // giải mới
    r.players = r.players.filter(p => p.ws);
    if (r.players.length < 2) return;
    r.players.forEach(p => { p.chips = STACK; p.place = 0; });
    Object.assign(r, { started: true, startAt: Date.now(), dealer: -1 });
  }
  clearTimeout(r.timer);
  const gone = r.players.filter(p => p.chips > 0 && (p.left || (!p.ws && Date.now() - p.offAt > AWAY_MS)));
  const stay = r.players.filter(p => p.chips > 0 && !gone.includes(p));
  gone.forEach(p => { p.chips = 0; p.inHand = false; p.cards = []; p.place = stay.length + 1; });
  if (stay.length < 2) {
    if (stay[0]) { stay[0].place = 1; r.result = `${stay[0].name} vô địch!`; }
    Object.assign(r, { started: false, stage: 'waiting', turn: -1 });
    admit(r);
    return broadcast(r);
  }
  r.level = Math.min(BLINDS.length - 1, Math.floor((Date.now() - r.startAt) / LEVEL_MS));
  const [SB, BB] = BLINDS[r.level];
  r.players.forEach(p => Object.assign(p, { inHand: p.chips > 0, folded: false, bet: 0, total: 0, acted: false, show: false, outcome: '', action: '', cards: [] }));
  const seated = r.players.filter(p => p.inHand);
  if (seated.length < 2) return;
  r.deck = newDeck();
  Object.assign(r, { board: [], stage: 'preflop', current: BB, minRaise: BB, result: '' });
  r.dealer = nextIdx(r, r.dealer, p => p.inHand);
  const sb = seated.length === 2 ? r.dealer : nextIdx(r, r.dealer, p => p.inHand);
  const bb = nextIdx(r, sb, p => p.inHand);
  seated.forEach(p => (p.cards = [r.deck.pop(), r.deck.pop()]));
  pay(r.players[sb], SB);
  pay(r.players[bb], BB);
  r.players[sb].action = r.players[bb].action = 'Blind';
  advance(r, bb);
}

// Tìm người đi tiếp theo, hoặc sang vòng mới
function advance(r, from) {
  clearTimeout(r.timer);
  if (live(r).length === 1) return finish(r);
  const actors = live(r).filter(canAct);
  const need = p => canAct(p) && (p.bet < r.current || (!p.acted && actors.length > 1));
  const i = nextIdx(r, from, need);
  if (i >= 0) {
    r.turn = i;
    const p = r.players[i];
    const ms = p.ws ? TURN_MS : 3000;
    r.deadline = Date.now() + ms;
    r.timer = setTimeout(() => act(r, p, p.bet === r.current ? 'call' : 'fold'), ms); // hết giờ: xem, không thì bỏ
    return broadcast(r);
  }
  if (live(r).filter(canAct).length <= 1) return runout(r); // hết người còn cược được
  r.turn = -1;
  broadcast(r); // dừng một nhịp để mọi người thấy cược cuối
  r.timer = setTimeout(() => {
    if (r.stage === 'river') return finish(r);
    deal(r);
    r.players.forEach(p => { p.bet = 0; p.acted = false; if (!p.folded && p.chips) p.action = ''; });
    r.current = 0; r.minRaise = BLINDS[r.level][1];
    advance(r, r.dealer);
  }, 2000);
}

function deal(r) {
  const n = r.stage === 'preflop' ? 3 : 1;
  for (let k = 0; k < n; k++) r.board.push(r.deck.pop());
  r.stage = { preflop: 'flop', flop: 'turn', turn: 'river' }[r.stage];
}
// All-in: lật bài trước, rồi mở flop, turn, river từng bước
function runout(r) {
  r.runout = true; r.turn = -1;
  r.players.forEach(p => (p.bet = 0));
  r.odds = odds(r);
  broadcast(r);
  r.timer = setTimeout(() => {
    if (r.stage === 'river') return finish(r);
    deal(r);
    runout(r);
  }, 4500);
}

function act(r, p, type, amount) {
  if (r.players[r.turn] !== p || r.stage === 'waiting') return;
  const was = r.current, had = p.bet;
  if (type === 'fold') p.folded = true;
  else if (type === 'call') pay(p, r.current - p.bet); // gồm cả "check"
  else if (type === 'raise') {
    if (p.acted) return; // all-in thiếu không mở lại quyền tố
    const max = p.bet + p.chips;
    const to = Math.min(Math.floor(Number(amount)), max);
    if (!(to > r.current) || (to < r.current + r.minRaise && to < max)) return;
    if (to - r.current >= r.minRaise) {
      r.minRaise = to - r.current;
      r.players.forEach(o => (o.acted = false));
    }
    r.current = to;
    pay(p, to - p.bet);
  } else return;
  p.action = type === 'fold' ? 'Bỏ bài' : !p.chips ? 'All-in'
    : type === 'raise' ? (was ? 'Tố' : 'Cược') : was > had ? 'Theo' : 'Xem';
  p.acted = true;
  advance(r, r.turn);
}

// Chia pot, có xử lý side pot
function finish(r) {
  clearTimeout(r.timer);
  r.runout = false;
  r.odds = null;
  const alive = live(r);
  const show = alive.length > 1;
  const scores = new Map(alive.map(p => [p, show ? best([...p.cards, ...r.board]) : 0]));
  const won = new Map();
  let prev = 0;
  const levels = [...new Set(alive.map(p => p.total))].sort((a, b) => a - b);
  levels.forEach((lv, idx) => {
    const cap = idx === levels.length - 1 ? Infinity : lv;
    const pot = r.players.reduce((s, p) => s + Math.max(0, Math.min(p.total || 0, cap) - prev), 0);
    const elig = alive.filter(p => p.total >= lv);
    const top = Math.max(...elig.map(p => scores.get(p)));
    const winners = elig.filter(p => scores.get(p) === top);
    winners.forEach((w, i) => {
      const share = Math.floor(pot / winners.length) + (i < pot % winners.length ? 1 : 0);
      w.chips += share;
      won.set(w, (won.get(w) || 0) + share);
    });
    prev = lv;
  });
  r.result = [...won].map(([p, a]) => `${p.name} nhận ${a}`).join(', ');
  r.players.forEach(p => {
    const net = (won.get(p) || 0) - (p.total || 0); // lời hay lỗ trong ván này
    p.outcome = !p.total ? '' : net > 0 ? 'win' : net < 0 ? 'lose' : 'draw';
    p.show = show && alive.includes(p); p.bet = 0; p.total = 0;
  });
  r.stage = 'waiting'; r.turn = -1;
  const left = r.players.filter(p => p.chips > 0);
  r.players.forEach(p => { if (p.inHand && !p.chips) p.place = left.length + 1; });
  if (left.length === 1) {
    left[0].place = 1; r.started = false;
    r.result += `. ${left[0].name} vô địch!`;
  } else r.timer = setTimeout(() => startHand(r), 9000);
  admit(r);
  broadcast(r);
}

// ---------- Mạng ----------
function broadcast(r) {
  const pot = r.players.reduce((s, p) => s + (p.total || 0), 0);
  [...r.players, ...r.queue].forEach(me => {
    if (!me.ws) return;
    const mi = r.players.indexOf(me);
    me.ws.send(JSON.stringify({
      room: r.id, stage: r.stage, board: r.board, pot, result: r.result,
      turn: r.turn, dealer: r.dealer, you: mi, hand: handName(me, r.board), leftMs: r.turn >= 0 ? Math.max(0, r.deadline - Date.now()) : 0, waiting: r.queue.length, host: r.players.findIndex(p => p.ws), current: r.current, started: !!r.started,
      blinds: BLINDS[r.level || 0], level: (r.level || 0) + 1,
      nextMs: r.started ? Math.max(0, r.startAt + (r.level + 1) * LEVEL_MS - Date.now()) : 0,
      minTo: r.current + r.minRaise,
      players: r.players.map(p => ({
        name: p.name, av: p.av, chips: p.chips, bet: p.bet || 0, folded: p.folded,
        online: !!p.ws, acted: p.acted, action: p.action || '', outcome: p.outcome || '', odds: (r.odds && r.odds.get(p)) || null, place: p.place || 0,
        // chỉ gửi bài của chính mình, hoặc khi lật bài
        cards: p === me || (r.stage === 'waiting' && p.show) || (r.runout && p.inHand && !p.folded) ? p.cards : (p.inHand ? [null, null] : []),
      })),
    }));
  });
}

const AWAY_MS = 60000; // vắng quá lâu thì bị loại
// Ngoài giải: bỏ người đã rời, đưa người trong hàng chờ vào bàn
function admit(r) {
  if (r.started) return;
  r.players = r.players.filter(p => p.ws && !p.left);
  while (r.queue.length && r.players.length < 8) r.players.push(r.queue.shift());
}
function leave(r, p) {
  r.queue = r.queue.filter(q => q !== p);
  if (!r.players.includes(p)) return broadcast(r);
  p.left = true; p.ws = null;
  if (r.stage !== 'waiting' && !r.runout && p.inHand && !p.folded) {
    if (r.players[r.turn] === p) return act(r, p, 'fold');
    p.folded = true;
    if (live(r).length === 1) return finish(r);
  }
  admit(r);
  broadcast(r);
}

wss.on('connection', ws => {
  let room, me;
  ws.alive = true;
  ws.on('pong', () => (ws.alive = true));
  ws.on('message', raw => {
    let m;
    try { m = JSON.parse(raw); } catch { return; }
    if (!m) return;
    if (m.type === 'join' && !me) {
      const id = String(m.room || '').toUpperCase().slice(0, 8);
      const token = String(m.token || '');
      if (!id || !token) return;
      if (!rooms.has(id)) rooms.set(id, { id, players: [], queue: [], stage: 'waiting', board: [], dealer: -1, turn: -1 });
      room = rooms.get(id);
      me = [...room.players, ...room.queue].find(p => p.token === token && !p.left);
      if (me) { if (me.ws) me.ws.close(); me.ws = ws; me.offAt = 0; }
      else {
        me = { token, name: String(m.name || 'Khách').slice(0, 16), chips: STACK, cards: [], ws, av: (m.av >>> 0) % 8 };
        if (!room.started && room.players.length < 8) room.players.push(me);
        else if (room.queue.length < 20) room.queue.push(me);
        else return ws.close(4000, 'full');
      }
      return broadcast(room);
    }
    if (!me || me.ws !== ws) return;
    if (m.type === 'leave') { leave(room, me); ws.close(); }
    else if (m.type === 'start') {
      if (!room.started && room.players.find(p => p.ws) === me) { startHand(room); broadcast(room); }
    } else act(room, me, m.type, m.amount);
  });
  ws.on('close', () => {
    if (!me || me.ws !== ws) return;
    me.ws = null; me.offAt = Date.now();
    room.queue = room.queue.filter(q => q !== me);
    if (![...room.players, ...room.queue].some(p => p.ws)) { clearTimeout(room.timer); rooms.delete(room.id); return; }
    if (room.players[room.turn] === me) act(room, me, me.bet === room.current ? 'call' : 'fold');
    admit(room);
    broadcast(room);
  });
});

// phát hiện điện thoại mất mạng, tắt màn hình...
setInterval(() => wss.clients.forEach(ws => {
  if (!ws.alive) return ws.terminate();
  ws.alive = false;
  ws.ping();
}), 15000);

server.listen(process.env.PORT || 3000, () => console.log('http://localhost:' + (process.env.PORT || 3000)));
