// Long49's price (busycoq verify/Long49.v, Module Layout, Inductive Fit), as a memoised parser.
// fitGood(r) -> null if r is not t t x with a Fit parse, else {a, toks:[{w,label,a}]} with the least price.
const L49 = (() => {
  const T = "1010", U0 = "100101", BP = "10";
  const capCache = ["100101"];
  function cap(j) { while (capCache.length <= j) capCache.push(BP + "01010" + "01010" + capCache[capCache.length - 1]); return capCache[j]; }
  const afterT = u => u === "T1" || u === "T2";
  const pushT = u => afterT(u) ? "T2" : "T1";
  const bump = bit => bit === "0" ? 0 : 7;
  const extra = b => b ? 0 : 5 / 4;
  function capIndex(s) { // j with s == cap(j), or -1
    for (let j = 0; ; j++) { const c = cap(j); if (c.length > s.length) return -1; if (c.length === s.length) return c === s ? j : -1; }
  }
  function isLast3(s) { return s === "1" || (s.startsWith("11010") && capIndex(s.slice(5)) >= 0); }
  function lastPre(s, pre) { return s.startsWith(pre) && capIndex(s.slice(pre.length)) >= 0; }
  function make(x) {
    const memoN = new Map(), memoF = new Map();
    function num(pos) { // array of [i,n]
      if (memoN.has(pos)) return memoN.get(pos);
      const res = [], rest = x.slice(pos);
      if (rest === "1") res.push([0, 3]);
      if (rest === "0101") res.push([0, 4]);
      if (rest === "1101") res.push([0, 5]);
      const j = capIndex(rest); if (j >= 0) res.push([j + 1, 1]);
      const w = x.slice(pos, pos + 5);
      if (w === "01010") for (const [i, m] of num(pos + 5)) res.push([i, 2 * m]);
      if (w === "11010") for (const [i, m] of num(pos + 5)) res.push([i, 2 * m + 1]);
      memoN.set(pos, res); return res;
    }
    function fit(s, u, h, pos) {
      const key = s + u + h + "," + pos;
      if (memoF.has(key)) return memoF.get(key);
      const best = {};
      const put = (b, a, tok, next) => { if (!(b in best) || a < best[b].a) best[b] = { a, tok, next }; };
      const rest = x.slice(pos);
      if (rest.startsWith(T) && (!s || (h >= 1 && (!afterT(u) || h >= 3)))) {
        const r = fit(s, pushT(u), h + 1, pos + 4);
        for (const b in r) put(b === "true", r[b].a / 2, ["t", T], r[b]);
      }
      if (rest.length >= 5 && rest.slice(1, 5) === "1010") {
        const bit = rest[0];
        if (!(afterT(u) && bit === "0")) { const r = fit(s, "PD", h - 1, pos + 5); for (const b in r) put(b === "true", 4 + bump(bit) + 2 * r[b].a, ["d" + bit, rest.slice(0, 5)], r[b]); }
      }
      if (rest.length >= 8 && rest.slice(1, 8) === "1001010") {
        const bit = rest[0];
        if (!(afterT(u) && bit === "0") && (!s || h >= 1)) { const r = fit(true, "PN", h, pos + 8); for (const b in r) put(true, 21 / 2 + bump(bit) + r[b].a + extra(b === "true"), ["a" + bit, rest.slice(0, 8)], r[b]); }
      }
      const end = (a, label) => put(false, a, [label, rest], null);
      if (rest === U0) end(3, "end u0");
      if (isLast3(rest)) end(3, "end x3");
      if (rest === "0101" || (lastPre(rest, "0101001010") && !afterT(u))) end(3, "end x4");
      if (rest === "1101") end(3, "end x5"); else if (lastPre(rest, "1101001010")) end(6, "end x5");
      if (u === "PD" && h >= 0 && rest.startsWith(BP) && (rest.slice(2) === "1101" || lastPre(rest.slice(2), "1101001010"))) end(3, "end 10 x5");
      if (u === "PD" && h >= 1 && rest.startsWith(BP + "01010") && isLast3(rest.slice(7))) end(3, "end 10 d0 x3");
      if (h >= 2 && rest === "11") end(3, "end o1");
      if (u === "PD" && h >= 2 && rest === "01001") end(3, "end o2");
      if (h >= 2 && rest === "11001") end(3, "end o3");
      if (h >= 1 && rest.startsWith("11001010") && capIndex(rest.slice(8)) >= 0) put(true, 59 / 4, ["end a1 cap", rest], null);
      if (afterT(u)) for (const [i, n] of num(pos)) if (n >= 6 && n % 2 === 0) {
        const k = (n - 6) / 2;
        if ((i === 0 || u === "T2") && !(s && h === 2 && k !== 0)) put(false, 7 * (2 + 2 * k), ["end number " + n, rest], null);
      }
      memoF.set(key, best); return best;
    }
    return fit;
  }
  function fitGood(r) {
    if (!r.startsWith(T + T)) return null;
    const res = make(r.slice(8))(false, "T2", 2, 0);
    let bestN = null;
    for (const b in res) if (!bestN || res[b].a < bestN.a) bestN = res[b];
    if (!bestN) return null;
    const toks = [{ w: T, label: "t", a: null }, { w: T, label: "t", a: null }];
    for (let n = bestN; n; n = n.next) toks.push({ label: n.tok[0], w: n.tok[1], a: n.a });
    return { a: bestN.a, toks };
  }
  return { fitGood, cap };
})();
if (typeof module !== "undefined") module.exports = L49;
