// node check.js: runs each detector on the bare machine and checks the moments the proofs name.
global.PL = require('./core.js'); const X = require('./lenses.js');
function first(tm, det, mask, limit, k) {
  const s = new PL.Sim(tm), out = [];
  while (out.length < (k || 1)) { const e = s.run(limit, det, mask); if (!e) break; out.push(e); PL.stepOne(s); }
  return out;
}
const t0 = Date.now();
// SOBC157: core enters X 6 [1] (lemma `one 6`, entry by 1000 steps); TM348 enters X 7 [1] (fromD0, 1500 steps).
for (const [tm, st, dir] of [['1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD', 2, 1], ['1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---', 0, -1], ['1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---', 4, -1]]) {
  const e = first(tm, (s) => { const v = X.sobc157(st, dir)(s); return v && v.fit.ok && (v.isX || v.carries > 100000n) ? v : null; }, 1 << st, 2e6)[0];
  console.log('157', tm, e && JSON.stringify(['step', e.n, 'a', e.a, 'carries', String(e.carries), 'b', e.b.join(''), 'height', String(e.fit.height), 'bound', String(e.fit.bound)]));
}
console.log('blockChain [1]', JSON.stringify(X.blockChain([1])), 'height', X.height([1]));
// FT7: TM22 reaches the proof's start word [B 3407 10702]; TM21 the proof's [B 4077 12696; B 14721 69982].
for (const [tm, st, dir] of [['1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB', 2, 1], ['1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC', 3, -1]]) {
  const ev = first(tm, X.ft7(st, dir), 1 << st, 6e8, 3);
  for (const e of ev) console.log('158', tm.slice(0, 6), e.n, JSON.stringify(e.W), JSON.stringify(X.clA(e.W)));
}
// Return436: the seed word M d^3 x 1 d x 1 x d 1 1 at a return.
{ const ev = first('1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF', X.ret436, 1, 1e6, 20);
  ev.slice(0, 14).forEach((e, i) => console.log('159', i, e.n, X.word436(e.r))); }
// 137: walls.
{ const ev = first('1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE', X.wall137, 1 << 4, 2e6, 40);
  ev.slice(0, 40).forEach((e) => console.log('137', e.n, e.k, X.word137(e.r).slice(0, 100))); }
console.log('iCall', JSON.stringify(X.iCall(92, ['B', 3407, 10702])), JSON.stringify(X.iCall(100, ['B', 55, 646])));
console.log('ms', Date.now() - t0);
