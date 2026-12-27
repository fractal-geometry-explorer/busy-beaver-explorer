// Detectors and calculators for the four proofs. Each detector is called with the simulator at a step whose
// state is in its mask, and returns an event object when the machine is in the configuration the proof uses.
var PLX = (function () {
  // ---- busycoq SOBC157.v: X 0inf a b = C> tapeR((10)^a 11 I(b)), and Fit b a. ----
  // SOBC157.v `half b r` and `height b` = 2 * half b 0, in BigInt (b can have thousands of bits).
  function half(b, i, r) {
    if (i >= b.length) return 3n;
    if (b[i]) { var v = 2n * half(b, i + 1, 0n) - r; return v < 0n ? 0n : v; }
    return 2n * half(b, i + 1, r + 1n);
  }
  function height(b) { return 2n * half(b, 0, 0n); }
  // The Block chain: groups 0^r 1 read from the right end; h starts at 6 and each group maps h to 2^(r+1)(h - r).
  function blockChain(b) {
    var groups = [], cur = 0, steps = [], h = 6, ok = b.length > 0 && b[b.length - 1] === 1;
    for (var i = 0; i < b.length; i++) { if (b[i]) { groups.push(cur); cur = 0; } else cur++; }
    for (var g = groups.length - 1; g >= 0; g--) {
      var r = groups[g];
      if (!(r < h)) { steps.push({ r: r, h: h, bad: true }); ok = false; break; }
      var h2 = Math.pow(2, r + 1) * (h - r);
      steps.push({ r: r, h: h, h2: h2 }); h = h2;
    }
    return { ok: ok, steps: steps, h: h };
  }
  function fit(b, a) { // a: BigInt
    var last1 = b.length > 0 && b[b.length - 1] === 1, ht = height(b), bound = a + 4n * (1n << BigInt(b.length));
    return { last1: last1, height: ht, bound: bound, ok: last1 && ht < bound && a > 0n };
  }
  // SOBC157.v `num u n b`: after n carries the right word u becomes I(b). Returns [n, b] (n as a BigInt).
  function num(u) {
    var eps = function (j) { return j ? 0n : 1n; };
    if (u.length === 1) return [eps(u[0]), []];
    if (u.length === 2) return u[1] ? [12n + eps(u[0]), [1, 1]] : [4n + eps(u[0]), [1]];
    var r = num(u.slice(2));
    return [r[0] * 2n + eps(u[0]), [u[1] === u[2] ? 1 : 0].concat(r[1])];
  }
  // The cells from the head forward, read as tapeR(w) = b1 1 1 b2 1 1 ... 1: w = (10)^a 11 u. Returns {a, u} or null.
  function decodeW(s) {
    var w = [], i = 0;
    while (i + 2 < s.length && s[i + 1] === '1' && s[i + 2] === '1' && !(s[i] === '1' && i + 3 >= s.length)) { w.push(+s[i]); i += 3; }
    if (!(i === s.length - 1 && s[i] === '1')) return null;
    var a = 0; while (w[2 * a] === 1 && w[2 * a + 1] === 0) a++;
    var u = w.slice(2 * a);
    if (u[0] !== 1 || u[1] !== 1 || u.length < 3) return null;
    return { a: a, u: u.slice(2), w: w };
  }
  // A moment C> (10)^a 11 u with the left side blank. finish_num takes it to X (a + n) b; it is X a b itself when n = 0.
  function sobc157(state, dir) {
    return function (sim) {
      if (sim.q !== state || !sim.blank(-dir, 1)) return null;
      var x = decodeW(sim.side(dir, 0));
      if (!x) return null;
      var nb = num(x.u), n = nb[0], b = nb[1], target = BigInt(x.a) + n;
      var f = fit(b, target);
      return { n: sim.n, a: x.a, u: x.u, carries: n, b: b, target: target, fit: f, isX: n === 0n };
    };
  }

  // ---- busycoq FT7Pair.v: C> P0 encI(W), items B z H = 0^z 11 00 1^(H+1) and J l = 00 1^(l+1). ----
  var P0 = '0' + '1'.repeat(20) + '00' + '1'.repeat(93);
  function items(s) {
    var out = [], i = 0;
    while (i < s.length) {
      var z = 0; while (s[i + z] === '0') z++;
      if (z === 2) { // J l
        var o = 0; while (s[i + 2 + o] === '1') o++;
        if (o < 1) return null; out.push(['J', o - 1]); i += 2 + o; continue;
      }
      if (z < 3 || s.substr(i + z, 4) !== '1100') return null;
      var k = 0; while (s[i + z + 4 + k] === '1') k++;
      if (k < 1) return null;
      out.push(['B', z, k - 1]); i += z + 4 + k;
    }
    return out;
  }
  function ft7(state, dir) {
    return function (sim) {
      if (sim.q !== state || sim.tape[sim.p] !== 0) return null;
      var s = sim.side(dir, 0);
      if (s.substr(0, P0.length) !== P0) return null;
      var W = items(s.substr(P0.length));
      return W ? { n: sim.n, W: W } : null;
    };
  }
  function phi(z, H) { return (H % 3 === 0 ? 8 : 0) + (z % 3 === 1 ? 8 : 0); }
  // FT7Pair.v `ClA M W`: returns the largest M it allows (ClA needs M >= 500), or the first condition that fails.
  function clA(W) {
    var Mmax = Infinity, fail = null;
    function need(c, why) { if (!c && !fail) fail = why; }
    function cap(v, why) { if (v < Mmax) { Mmax = v; capWhy = why; } }
    var capWhy = '';
    function isRst(r) { return r.length > 0 && (r[0][0] === 'J' || r[0][1] === 3); }
    function rstOk(G, r, at) {
      if (isRst(r)) need(G % 2 === 0 && G >= 162, at + ': reset value ' + G + ' must be even and at least 162');
      else { need(G >= 92 && G % 8 === 2, at + ': ' + G + ' must be 2 mod 8'); cap(G - 159, at); }
    }
    function tailB(g, z, H, r, at) {
      if (isRst(r)) { need(H % 2 === 0 && H >= 14, at + ': H = ' + H + ' must be even'); cap(3 * H - 3 * g - 2 * z, at); }
      else { need(H >= 92 && H % 8 === 2, at + ': H = ' + H + ' must be 2 mod 8'); cap(H + phi(z, H) - 3 * g - 2 * z, at); }
    }
    function tail(g, W, i) {
      if (i >= W.length || fail) return;
      var it = W[i], at = 'item ' + (i + 1), rest = W.slice(i + 1);
      if (it[0] === 'J') {
        var l = it[1];
        if (l === 4) {
          var nx = W[i + 1];
          need(nx && nx[0] === 'B', at + ': J 4 must be followed by a block');
          if (fail) return;
          need(nx[1] % 8 === 2, 'item ' + (i + 2) + ': z = ' + nx[1] + ' must be 2 mod 8'); cap(nx[1] - 159, 'item ' + (i + 2));
          tailB(92, nx[1] - 159, nx[2], W.slice(i + 2), 'item ' + (i + 2)); tail(nx[2], W, i + 2);
        } else { rstOk(l - 1, rest, at); tail(l - 1, W, i + 1); }
      } else {
        var z = it[1], H = it[2];
        if (z === 3) { rstOk(H, rest, at); tail(H, W, i + 1); }
        else { need(z % 8 === 3 && z >= 7, at + ': z = ' + z + ' must be 3 mod 8'); tailB(g, z, H, rest, at); tail(H, W, i + 1); }
      }
    }
    need(W.length > 0 && W[0][0] === 'B', 'the first item must be a block');
    if (!fail) { cap(W[0][1], 'item 1 (M <= z)'); tail(92, W, 0); }
    return { fail: fail, Mmax: Mmax, capWhy: capWhy, ok: !fail && Mmax >= 500 };
  }
  // FT7Pair.v `iCall G it`: a call with value G meeting one item. Returns a description, or null (no rule).
  function iCall(G, it) {
    if (!(G >= 14 && G % 2 === 0)) return { rule: '-', text: 'G must be even and at least 14 (g_okb).' };
    var okb = function (H) { return H >= 14 && H % 2 === 0; };
    if (it[0] === 'J') {
      var l = it[1];
      if (l >= 163 && l % 2 === 1) return { rule: 'Reset-J', text: 'opens a reset at ' + (l - 1) + '.' };
      return null;
    }
    var z = it[1], H = it[2];
    if (z === 3) return H >= 162 && H % 2 === 0 ? { rule: 'Reset-B3', text: 'opens a reset at ' + H + '.' } : null;
    if (z >= 3 * G + 13) return { rule: 'E1', text: 'returns ' + (3 * G + 4) + ' = 3G + 4 and leaves B ' + (z - 3 * G - 10) + ' ' + H + '.' };
    if (z === 3 * G + 5) return okb(H) ? { rule: 'x5', text: 'opens a call with value ' + H + ' inside; on its return g\u2032 it resumes at ' + (3 * G - 2) + ' = 3G \u2212 2 with [J 4, B ' + H + ' g\u2032].' } : null;
    if (z >= 7 && z < 3 * G + 10 && z % 3 === 1) {
      var m = (z - 7) / 3, rr = G + 1 - m;
      return rr <= H ? { rule: 'E5', text: 'returns ' + (G + 2 * m + 4) + ' = G + 2m + 4 (m = ' + m + ') and leaves J ' + (H - rr) + '.' } : null;
    }
    function e2(go, name) {
      var res = z + H >= go + 3 ? 'resumes at ' + go + ' with B ' + (z + H - go) + ' g\u2032' : 'overflows (z + H < ' + (go + 3) + ')';
      return { rule: name, text: 'opens a call with value ' + H + ' inside; on its return g\u2032 it ' + res + '.' };
    }
    if (z >= 9 && z <= 3 * G - 3 && z % 6 === 3) return okb(H) ? e2(3 * G - 4, 'E20') : null;
    if (z >= 11 && z <= 3 * G - 13 && z % 6 === 5) return okb(H) ? e2(3 * G - 12, 'E22') : null;
    return null;
  }

  // ---- busycoq Return436.v: returns to the blank left side, 01010 A> r. ----
  function ret436(sim) {
    var t = sim.tape, p = sim.p;
    if (sim.q !== 0 || t[p - 1] !== 0 || t[p - 2] !== 1 || t[p - 3] !== 0 || t[p - 4] !== 1 || t[p - 5] !== 0) return null;
    if (!sim.blank(-1, 6)) return null;
    return { n: sim.n, r: sim.side(1, 0) };
  }
  function word436(r) {
    var pre = r.startsWith('01001001') ? 'M ' : '';
    var rl = PL.runs(pre ? r.substr(8) : r, [['d', '0111'], ['x', '01']]);
    return pre + PL.show(rl);
  }

  // ---- busycoq M_1RB0LC_...: the pure wall 0 1 (001)^(k+1) left of the head in state E. ----
  function wall137(sim) {
    var t = sim.tape, p = sim.p;
    if (sim.q !== 4 || t[p - 1] !== 0 || t[p - 2] !== 1 || t[p] !== 0 || t[p + 1] !== 1 || t[p + 2] !== 1) return null;
    var i = p - 3, g = 0;
    while (t[i] === 0 && t[i - 1] === 0 && t[i - 2] === 1) { g++; i -= 3; }
    if (!g) return null;
    for (var j = i; j >= sim.lo; j--) if (t[j]) return null;
    return { n: sim.n, k: g - 1, r: sim.side(1, 0) };
  }
  function word137(r) { return PL.show(PL.runs(r, [['T', '011'], ['Z', '001']])); }

  return { half: half, height: height, blockChain: blockChain, fit: fit, num: num, decodeW: decodeW, sobc157: sobc157,
    P0: P0, items: items, ft7: ft7, phi: phi, clA: clA, iCall: iCall, ret436: ret436, word436: word436,
    wall137: wall137, word137: word137 };
})();
if (typeof module !== 'undefined') module.exports = PLX;
