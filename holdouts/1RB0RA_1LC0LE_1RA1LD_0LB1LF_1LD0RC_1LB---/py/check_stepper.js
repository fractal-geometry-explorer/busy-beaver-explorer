// Tests of the engine of pages/holdouts/<machine>/stepper.js (node py/check_stepper.js [carries], about 30 s):
//  1. the run with the Lean jumps (sweeps, copy rounds) against the plain cell-by-cell run to 3e7 steps: every
//     moment the jumping run records is a moment of the plain run, at the same step, with the same tape;
//  2. the moments the proof names: blank tape reaches cfg 2 (lv 0 72 R) at step 58,429 (Start.lean `start`) and
//     cfg 10 (lv 0 226 R) at step 399,523 (`clean_chain`), both in Fam;
//  3. every moment from step 58,429 until the tape has 3e6 cells is in Fam, and every prediction of the next moment
//     (nres with the carry, stepOne, copy rounds) agrees with the run;
//  4. if a file of reference tapes is given (py/check_stepper.py writes it from carry.py), the carry counter alone.
"use strict";
var path = require("path"), fs = require("fs");
var M = path.basename(path.resolve(__dirname, ".."));
var B = require(path.resolve(__dirname, "../../../pages/holdouts", M, "stepper.js"));
var fail = 0;
function ok(c, msg) { if (!c) { fail++; console.log("FAIL " + msg); } }
function key(ev) { return ev.step + " " + ev.f.kind + " " + JSON.stringify(ev.f) + " " + (ev.lv ? B.encBits(ev.lv.Ls, ev.lv.tail) : ""); }

// 1
var LIM = 3e7, ex = new B.Explorer({ noJump: true }), jp = new B.Explorer(), ev, plain = {}, nplain = 0, njump = 0;
while ((ev = ex.next(LIM))) { plain[key(ev)] = 1; nplain++; }
while ((ev = jp.next(LIM)) && ev.step <= LIM) { njump++; ok(plain[key(ev)], "jump-mode moment not in the plain run: " + key(ev).slice(0, 200)); }
ok(ex.r.steps === LIM && !ex.r.halted, "plain run stopped early");
console.log("1. plain run to " + LIM + " steps: " + nplain + " left-end moments; the run with Lean jumps records " + njump +
  ", all found in the plain run (" + jp.r.exact + " steps simulated, " + jp.jumped + " by lemmas)");

// 2, 3
var x = new B.Explorer(), fams = [], first = null;
while ((ev = x.next(1e300))) { if (x.firstFam >= 0) { if (!first) first = ev; if (ev.fam) fams.push(ev); } if (ev.len > 3e6) break; }
ok(first.step === 58429 && first.f.kind === "cfg" && first.f.p === 2 && first.f.y === 72 && B.fmtLs(first.lv) === "(12,27) (10,4) | end 0", "start: " + key(first));
var cc = fams.filter(function (e) { return e.step === 399523; })[0];
ok(cc && cc.f.p === 10 && cc.f.y === 226 && B.fmtLs(cc.lv) === "(20,19) (10,4) | end 0", "clean_chain");
var notfam = 0, s0 = x.events.indexOf(first);
x.events.slice(s0).forEach(function (e) { if (!e.fam) notfam++; });
var good = 0, none = 0;
for (var i = 0; i + 1 < fams.length; i++) {
  var nx = fams[i + 1], pr = B.predict(fams[i], nx.jump && nx.jump.copies);
  if (!pr) { none++; continue; }
  ok(B.sameAs(pr, nx), "prediction " + key(fams[i]).slice(0, 120) + " -> " + key(nx).slice(0, 120)); good++;
}
console.log("2. step 58,429: " + B.fmtLs(first.lv) + ", N(2, 72), in Fam; step 399,523: N(10, 226), in Fam");
console.log("3. " + fams.length + " moments in Fam to step " + fams[fams.length - 1].step.toExponential(3) + " (tape " + fams[fams.length - 1].len +
  " cells); " + good + " next moments predicted from the Lean statements and equal to the run, " + none +
  " copy stages ending in a block front (not predicted); " + notfam + " other left-end visits in between (transients inside a step)");

// 4
var ref = process.argv[2];
if (ref) {
  var lines = fs.readFileSync(ref, "utf8").trim().split("\n"), D = [[10, 4]], tail = 0, ends = 0;
  for (var k = 0; k < lines.length; k++) {
    if (B.encBits(D, tail) !== lines[k]) { ok(false, "carry " + k + ": " + JSON.stringify(D) + " end " + tail); break; }
    if (k + 1 < lines.length) { var r = B.carry(D, tail); if (!r) { ok(false, "carry " + k + " outside the rules"); break; } if (r.how.end) ends++; D = r.E; tail = r.tail; }
  }
  console.log("4. carry counter: " + (lines.length - 1) + " carries equal to carry.py (which runs the machine at the tape end), " + ends + " tape-end runs");
}
console.log(fail ? fail + " FAILED" : "ALL OK");
process.exit(fail ? 1 : 0);
