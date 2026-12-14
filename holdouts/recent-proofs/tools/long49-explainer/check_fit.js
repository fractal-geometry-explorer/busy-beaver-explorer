// node check_fit.js results/rounds.txt
// Re-runs Long49 in JavaScript (as the page does), prices each ready configuration with fit.js,
// and compares step and price with the Python file written by check_rounds.py.
const L49 = require("./fit.js"), fs = require("fs");
const want = fs.readFileSync(process.argv[2], "utf8").trim().split("\n").map(l => l.split(" "));
const T = []; "1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---".split("_").forEach((g, q) => { for (let b = 0; b < 2; b++) { const c = g.slice(3 * b, 3 * b + 3); T[2 * q + b] = c[2] === "-" ? null : [+c[0], c[1] === "R" ? 1 : -1, c.charCodeAt(2) - 65]; } });
const N = 1 << 16, tape = new Uint8Array(N); let p = N >> 1, q = 0, lo = p, hi = p, k = 0, bad = 0;
const last = +want[want.length - 1][0];
for (let n = 0; n <= last; n++) {
  if (q === 2 && tape[p + 1] === 1 && tape[p + 2] === 0 && n >= 894) {
    let clean = true; for (let i = lo; i <= p; i++) if (tape[i]) { clean = false; break; }
    if (clean) {
      let e = hi; while (e > p + 2 && !tape[e]) e--; let r = ""; for (let i = p + 3; i <= e; i++) r += tape[i];
      const g = L49.fitGood(r), w = want[k++];
      const same = w && +w[0] === n && g && Math.abs(g.a - +w[3]) < 1e-6;
      if (!same) bad++;
      console.log(n, g ? g.a : null, same ? "same" : "DIFFERS from " + (w || []).join(" "));
    }
  }
  const t = T[2 * q + tape[p]]; tape[p] = t[0]; p += t[1]; q = t[2]; if (p < lo) lo = p; if (p > hi) hi = p;
}
console.log(k === want.length && !bad ? "all " + k + " rounds agree" : bad + " differ, " + k + " of " + want.length + " compared");
process.exit(bad ? 1 : 0);
