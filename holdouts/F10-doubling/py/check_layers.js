// Checks the engine of pages/holdouts/F10-doubling/layers.js (the widget on both explainers of the F10 pair):
// both machines, run from blank tape, pass through the first N frames of the map in order, cell for cell, and the
// map's records agree with py/listmap.py.     node holdouts/F10-doubling/py/check_layers.js [N]
"use strict";
const path = require("path");
const { execFileSync } = require("child_process");
const F = require(path.join(__dirname, "../../../pages/holdouts/F10-doubling/layers.js"));
const N = +(process.argv[2] || 1000);
const P = new F.Pair();
P.extend(N);
const last = P.frames.length - 1;
console.log(`frames 0..${last} found on both tapes; Y at step ${P.ty.snaps[last].steps}, X at step ${P.tx.snaps[last].steps}`);
const recs = P.frames.filter((f) => f.k === "rd").map((f) => f.l);
const py = execFileSync("python3", ["-c", `
import sys; sys.path.insert(0, ${JSON.stringify(__dirname)})
from listmap import next_record
l = [3, 1]
for _ in range(${recs.length}):
    print(l); l = next_record(l)
`]).toString().trim().split("\n");
recs.forEach((l, i) => { if (JSON.stringify(l).replace(/,/g, ", ") !== py[i]) throw new Error(`record ${i}: ${l} vs ${py[i]}`); });
console.log(`${recs.length} records agree with listmap.py`);
const L = F.longRun(20000);
if (L.halted || L.sums[L.sums.length - 1] !== 40004) throw new Error("long run differs from the README");
for (const c of L.chains) for (let k = 1; k < c.w.length; k++) if (c.w[k] * 2 !== c.w[k - 1]) throw new Error("wall chain does not halve");
console.log(`map: 20,000 records, ${L.chains.length} wall chains, total 40,004 as in the README; ok`);
