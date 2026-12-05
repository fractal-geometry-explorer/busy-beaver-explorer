// Tests the engine of pages/holdouts/R04-pair/layers.js in Node: the closed language it recomputes has the sizes of
// lean/Cert.lean and is closed with A reading 1 as its only stop; X, Y and J run side by side with cfgX and cfgY
// checked after every step (whole tapes every 1,000 steps), every configuration in the language; the step counts match
// py/joint.py.     usage: node holdouts/R04-pair/py/check_layers.js [STEPS]     (default 3,000,000)
const R = require("../../../pages/holdouts/R04-pair/layers.js");
const N = +(process.argv[2] || 3000000);
const C = R.solve(), z = C.sizes;
const want = { lStates: 11, lEdges: 15, rStates: 11, rEdges: 20, S: 134 };
for (const k in want) if (z[k] !== want[k]) throw new Error("language size " + k + ": " + z[k] + ", Cert.lean has " + want[k]);
if (!C.closed) throw new Error("the language is not closed");
if (!C.stops.length || !C.stops.every(s => s[0] === 0 && s[1] === 1)) throw new Error("a stop other than A reading 1");
const run = new R.Run(C);
for (let n = 0; n < N; n += 100000) run.extend(Math.min(100000, N - n));
if (run.outside) throw new Error(run.outside + " steps outside the language");
const at = run.at(300000);
if (at.x.n !== 300001 || at.y.n !== 394936) throw new Error("step counts at 300,000 differ from joint.py: " + at.x.n + ", " + at.y.n);
console.log("language: left " + z.lStates + "/" + z.lEdges + ", right " + z.rStates + "/" + z.rEdges + ", " + z.S + " configurations, closed, " + C.stops.length + " stops all A reading 1");
console.log("ok: " + run.N + " steps of J = " + run.w.x.n + " of X = " + run.w.y.n + " of Y; marks made " + run.ev.made.length + ", used directly " + run.ev.eat.length +
  ", by detour " + run.ev.det.length + "; " + Object.keys(run.visits).length + " configurations visited; D at the left end " + run.ev.left.length + " times, no marks left " + run.leftClean);
