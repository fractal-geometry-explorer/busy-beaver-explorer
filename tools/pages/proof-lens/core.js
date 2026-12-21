// Proof lens: runs the bare machine in the browser and stops at the moments a proof talks about.
// Shared by the "How the proof works" sections of build.py; tested in Node by check.js.
var PL = (function () {
  function table(tm) {
    var T = [];
    tm.split('_').forEach(function (g, i) {
      for (var b = 0; b < 2; b++) {
        var t = g.substr(3 * b, 3);
        T[i * 2 + b] = t[2] === '-' ? null : [+t[0], t[1] === 'R' ? 1 : -1, t.charCodeAt(2) - 65];
      }
    });
    return T;
  }
  function Sim(tm) {
    this.T = table(tm); this.N = 1 << 16; this.tape = new Uint8Array(2 * this.N);
    this.p = this.N; this.lo = this.p; this.hi = this.p; this.q = 0; this.n = 0; this.halted = false;
  }
  Sim.prototype.grow = function () {
    var N = this.tape.length, t = new Uint8Array(2 * N); t.set(this.tape, N / 2);
    this.tape = t; this.p += N / 2; this.lo += N / 2; this.hi += N / 2;
  };
  // Run until `limit` steps have been made or `detect(sim)` returns an event (checked before each step).
  Sim.prototype.run = function (limit, detect, stateMask) {
    var T = this.T, tape = this.tape, p = this.p, q = this.q, n = this.n, lo = this.lo, hi = this.hi;
    var ev = null;
    while (n < limit) {
      if ((stateMask >> q) & 1) {
        this.p = p; this.q = q; this.n = n; this.lo = lo; this.hi = hi;
        ev = detect(this);
        if (ev) break;
      }
      var t = T[q * 2 + tape[p]];
      if (!t) { this.halted = true; break; }
      tape[p] = t[0]; p += t[1]; q = t[2]; n++;
      if (p < lo) { lo = p; if (p < 8) { this.p = p; this.lo = lo; this.hi = hi; this.grow(); tape = this.tape; p = this.p; lo = this.lo; hi = this.hi; } }
      else if (p > hi) { hi = p; if (p > tape.length - 8) { this.p = p; this.lo = lo; this.hi = hi; this.grow(); tape = this.tape; p = this.p; lo = this.lo; hi = this.hi; } }
    }
    this.p = p; this.q = q; this.n = n; this.lo = lo; this.hi = hi;
    return ev;
  };
  // Cells from the head outward in direction d (+1 right, -1 left), starting `off` cells from the head,
  // up to the last written cell on that side, as a string of 0s and 1s with trailing zeros removed.
  Sim.prototype.side = function (d, off) {
    var s = [], i = this.p + d * off, end = d > 0 ? this.hi : this.lo;
    for (; d > 0 ? i <= end : i >= end; i += d) s.push(this.tape[i]);
    var k = s.length; while (k > 0 && s[k - 1] === 0) k--;
    return s.slice(0, k).join('');
  };
  // True when every cell from `off` cells away from the head outward in direction d is blank.
  Sim.prototype.blank = function (d, off) {
    var end = d > 0 ? this.hi : this.lo;
    for (var i = this.p + d * off; d > 0 ? i <= end : i >= end; i += d) if (this.tape[i]) return false;
    return true;
  };
  function runs(s, words) {
    // Greedy parse of s into the given words [name, bits]; anything else stays a literal bit.
    var out = [], i = 0;
    while (i < s.length) {
      var hit = null;
      for (var k = 0; k < words.length; k++) if (s.startsWith(words[k][1], i)) { hit = words[k]; break; }
      var name = hit ? hit[0] : s[i];
      if (out.length && out[out.length - 1][0] === name && hit) out[out.length - 1][1]++;
      else out.push([name, 1]);
      i += hit ? hit[1].length : 1;
    }
    return out;
  }
  function show(rl) {
    return rl.map(function (r) { return r[1] > 1 ? r[0] + '<sup>' + r[1].toLocaleString('en-US') + '</sup>' : r[0]; }).join(' ');
  }
  function fmt(n) { return n.toLocaleString('en-US'); }
  // Run in slices so the page stays responsive. onEvent(ev) returns true to stop; onDone() at the end.
  function drive(sim, limit, detect, mask, onEvent, onTick, onDone, stopFlag) {
    var slice = 4e6;
    (function go() {
      if (stopFlag && stopFlag.stop) { onDone(); return; }
      var t0 = Date.now();
      while (Date.now() - t0 < 60) {
        var ev = sim.run(Math.min(limit, sim.n + slice), detect, mask);
        if (ev) { stepOne(sim); if (onEvent(ev)) { onDone(); return; } continue; }
        if (sim.halted || sim.n >= limit) { onDone(); return; }
      }
      if (onTick) onTick();
      setTimeout(go, 0);
    })();
  }
  function stepOne(sim) {
    // Make one step without detection, so the same moment is not reported twice.
    var t = sim.T[sim.q * 2 + sim.tape[sim.p]];
    if (!t) { sim.halted = true; return; }
    sim.tape[sim.p] = t[0]; sim.p += t[1]; sim.q = t[2]; sim.n++;
    if (sim.p < sim.lo) sim.lo = sim.p; if (sim.p > sim.hi) sim.hi = sim.p;
    if (sim.p < 8 || sim.p > sim.tape.length - 8) sim.grow();
  }
  return { Sim: Sim, runs: runs, show: show, fmt: fmt, drive: drive, stepOne: stepOne };
})();
if (typeof module !== 'undefined') module.exports = PL;
