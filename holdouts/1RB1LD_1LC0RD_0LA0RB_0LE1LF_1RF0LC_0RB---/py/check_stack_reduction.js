// Checks pages/holdouts/<M>/stack-reduction.js, the transcription of DeepMind's stack reduction of
// 1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---, and counts how the run uses the rules.
//   node check_stack_reduction.js check [macroSteps]   compare with a bare simulator after every rule
//                                                      and check the token-loop measure (default 500,000 rules)
//   node check_stack_reduction.js long T               run the rules alone to machine step T; print JSON counts
const path = require("path");
require(path.join(__dirname, "../../../pages/holdouts/1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/stack-reduction.js"));
const SR = globalThis.SR;
const mode = process.argv[2] || "check";
if (mode === "check") {
  const N = +(process.argv[3] || 500000);
  const raw = new SR.Raw(); for (let i = 0; i < 51; i++) raw.step();
  let c = SR.start();
  if (!SR.sameRaw(raw.view(), SR.rawOf(c))) throw new Error("start does not match step 51");
  let dbStart = null, dec = 0;
  for (let i = 0; i < N; i++) {
    const prev = c.m, id = SR.step(c);
    if (c.m === "HALT") { console.log("HALT by", id); process.exit(1); }
    if (prev === "BRt" && c.m === "DBt") dbStart = SR.measure(c);
    if (prev === "DBt" && c.m === "BRt" && dbStart) {
      if (!SR.measureLt(SR.measure(c), dbStart)) throw new Error("measure did not decrease at rule " + i);
      dec++; dbStart = null;
    }
    for (let k = 0; k < SR.RULES[id][2]; k++) raw.step();
    c.t += SR.RULES[id][2];
    if (!SR.sameRaw(raw.view(), SR.rawOf(c))) throw new Error("tape mismatch after rule " + i + " (" + id + ")");
  }
  console.log("ok: " + N + " rules, machine step " + c.t + ", every tape equal; " + dec + " left walks, each with a smaller measure");
} else {
  const T = +process.argv[3];
  let c = SR.start(); const cnt = {}, near = { DB_0s_1: 0, DB_3_3: 0, BR_es_1: 0 };
  let maxL = 0, maxU = 0, n = 0, outer = 0;
  while (c.t < T) {
    const L = c.L, top = L[L.length - 1];
    if (c.m === "DB" && L.length >= 2 && top === 0 && L[L.length - 2] === 1) near.DB_0s_1++;
    if (c.m === "DB" && top === 3) near.DB_3_3++;
    if (c.m === "BR" && !c.R.length && top === 1) near.BR_es_1++;
    const id = SR.step(c); c.t += SR.RULES[id][2]; cnt[id] = (cnt[id] || 0) + 1; n++;
    if (c.m === "HALT") { console.log(JSON.stringify({ halt: id, t: c.t })); process.exit(0); }
    if (c.m !== "BRt" && c.m !== "DBt") { outer++; for (const x of c.L) if (x > maxL) maxL = x; }
    if (c.U.length && c.U[c.U.length - 1] > maxU) maxU = c.U[c.U.length - 1];
  }
  const g = (k) => cnt[k] || 0;
  near.DL = g("DL_e") + g("DL_0") + g("DL_H");
  near.Dt_01 = g("Dt_01x") + g("Dt_01Z") + g("Dt_01D"); near.Dt_3 = g("Dt_3"); near.Bt_e1 = g("Bt_e1");
  console.log(JSON.stringify({ T: T, t: c.t, rules: n, outerModeVisits: outer, maxL: maxL, maxU: maxU, near: near, counts: cnt }));
}
