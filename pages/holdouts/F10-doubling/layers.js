/* The F10 doubled pair, layer by layer: a widget shared by the explainers of
 *   X = 1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA  and  Y = 1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA.
 *
 * It follows holdouts/F10-doubling/lean/Doubling.lean: the frames `rd l` and `hv l a m q ys`, the map `nxt`, and the
 * tape that each frame stands for on each machine. Both machines are run from blank tape in the browser, and every
 * frame the map predicts is looked for, cell for cell, on both tapes (a frame not found stops the widget with a
 * message). The page loads this file with <script src>; a <div class="f10w" data-me="X" or "Y"> is the mount.
 * In Node, `require` gives the engine without the interface; holdouts/F10-doubling/py/check_layers.js tests it.
 */
(function (root) {
  "use strict";
  var MX = "1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA";
  var MY = "1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA";

  // ---------- the machines ----------
  function parse(s) {
    var t = [];
    s.split("_").forEach(function (g, i) {
      for (var b = 0; b < 2; b++) {
        var x = g.substr(3 * b, 3);
        t[2 * i + b] = x[0] === "-" ? null : { w: +x[0], d: x[1] === "R" ? 1 : -1, s: x.charCodeAt(2) - 65 };
      }
    });
    return t;
  }
  function Run(text) {
    this.t = parse(text); this.cells = new Uint8Array(4096); this.off = 2048;
    this.head = 0; this.state = 0; this.steps = 0; this.lo = 0; this.hi = 0; this.halted = false;
  }
  Run.prototype.get = function (p) { var i = p + this.off; return i < 0 || i >= this.cells.length ? 0 : this.cells[i]; };
  Run.prototype.grow = function () {
    var n = new Uint8Array(this.cells.length * 2), sh = this.cells.length / 2;
    n.set(this.cells, sh); this.cells = n; this.off += sh;
  };
  Run.prototype.step = function () {
    var i = this.head + this.off, tr = this.t[2 * this.state + this.cells[i]];
    if (!tr) { this.halted = true; return false; }
    this.cells[i] = tr.w; this.head += tr.d; this.state = tr.s; this.steps++;
    if (this.head < this.lo) this.lo = this.head;
    if (this.head > this.hi) this.hi = this.head;
    if (this.head + this.off < 2 || this.head + this.off > this.cells.length - 3) this.grow();
    return true;
  };
  Run.prototype.snap = function () {
    var c = [];
    for (var p = this.lo; p <= this.hi; p++) c.push(this.get(p));
    return { lo: this.lo, head: this.head, state: this.state, steps: this.steps, cells: c };
  };

  // ---------- the map (F10.nxt) ----------
  function rep(n, v) { var a = []; for (var i = 0; i < n; i++) a.push(v); return a; }
  function lead1(l) { var k = 0; while (k < l.length && l[k] === 1) k++; return [k, l.slice(k)]; }
  function bump(l) { return l.length ? [l[0] + 1].concat(l.slice(1)) : [1]; }
  // {f, rule}; f is null where nxt is undefined (both machines halt). Rules: R1 start halving, R2 one round,
  // R3 sweep to a new record, R4 the halving moves one block left, H1/H2 the two ways to stop.
  function nxt(f) {
    if (f.k === "rd") {
      var s = lead1(f.l), rest = s[1];
      if (!rest.length || rest[0] < 2) return { f: null, rule: "H1" };
      var l2 = rest.slice(1);
      return { f: { k: "hv", l: l2.slice(1), a: l2.length ? l2[0] : 0, m: rest[0] - 2, q: 0, ys: rep(s[0], 1) }, rule: "R1" };
    }
    if (f.m >= 2) return { f: { k: "hv", l: f.l, a: f.a + 1, m: f.m - 2, q: f.q + 1, ys: f.ys }, rule: "R2" };
    if (f.m === 0) return { f: { k: "rd", l: f.ys.slice().reverse().concat([f.q + 1, f.a + 2], bump(f.l)) }, rule: "R3" };
    if (f.a === 0) return { f: null, rule: "H2" };
    return { f: { k: "hv", l: f.l.slice(1), a: f.l.length ? f.l[0] : 0, m: f.a - 1, q: 0, ys: [f.q + 2].concat(f.ys) }, rule: "R4" };
  }
  // All the halving rounds of one block at once (R2 repeated), then one more step of nxt.
  function fast(f) {
    if (f.k === "hv" && f.m >= 2) {
      var k = f.m >> 1;
      f = { k: "hv", l: f.l, a: f.a + k, m: f.m - 2 * k, q: f.q + k, ys: f.ys };
    }
    return nxt(f);
  }

  // ---------- what a frame looks like on each tape ----------
  // Segments left to right: {role, sym, y, x} = what the segment is, its symbol, its length on Y and on X.
  // Roles: blk (a finished block), sep (a single 0), end (the last 1), head (the cell under the head),
  // a (the block that receives), m (the block being halved), gap (the 0 0), q (the block past the gap), ys (blocks
  // already halved, waiting on the right).
  function segments(f) {
    var o = [], i;
    for (i = f.l.length - 1; i >= 0; i--) { o.push({ role: "sep", sym: 0, y: 1, x: 1 }); o.push({ role: "blk", sym: 1, y: f.l[i], x: 2 * f.l[i] }); }
    o.push({ role: "sep", sym: 0, y: 1, x: 1 });
    if (f.k === "rd") {
      o.push({ role: "end", sym: 1, y: 1, x: 2 });
      o.push({ role: "head", sym: 0, y: 1, x: 1 });
      return o;
    }
    o.push({ role: "a", sym: 1, y: f.a, x: 2 * f.a });
    o.push({ role: "head", sym: 0, y: 1, x: 1 });
    o.push({ role: "m", sym: 1, y: f.m, x: 2 * f.m + 6 });
    o.push({ role: "gap", sym: 0, y: 2, x: 2 });
    o.push({ role: "q", sym: 1, y: f.q + 1, x: 2 * f.q + 1 });
    o.push({ role: "sep", sym: 0, y: 1, x: 1 });
    for (i = 0; i < f.ys.length; i++) { o.push({ role: "ys", sym: 1, y: f.ys[i], x: 2 * f.ys[i] }); o.push({ role: "sep", sym: 0, y: 1, x: 1 }); }
    o.push({ role: "end", sym: 1, y: 1, x: 1 });
    return o;
  }
  // The state of each machine at a frame (0 = A): Y waits in D at a record and in A while halving; X in A and E.
  function frameState(f, dbl) { return f.k === "rd" ? (dbl ? 0 : 3) : (dbl ? 4 : 0); }
  // The cells of a frame, left to right, and the index of the head among them.
  function frameCells(f, dbl) {
    var segs = segments(f), c = [], h = -1;
    segs.forEach(function (s) {
      if (s.role === "head") h = c.length;
      for (var i = 0, n = dbl ? s.x : s.y; i < n; i++) c.push(s.sym);
    });
    return { cells: c, head: h };
  }
  function matches(r, want, st) {
    if (r.state !== st) return false;
    var lo = Math.min(r.lo, r.head - want.head), hi = Math.max(r.hi, r.head - want.head + want.cells.length - 1);
    for (var p = lo; p <= hi; p++) {
      var j = p - r.head + want.head, w = j >= 0 && j < want.cells.length ? want.cells[j] : 0;
      if (r.get(p) !== w) return false;
    }
    return true;
  }

  // Runs one machine from blank tape through the frames `frames` (computed by the map from rd [3, 1]); returns a
  // snapshot of the tape at each frame. Throws if a frame does not turn up within `cap` steps of the one before.
  function Tracker(dbl) {
    this.dbl = dbl; this.r = new Run(dbl ? MX : MY); this.snaps = [];
  }
  Tracker.prototype.reach = function (f, cap) {
    var want = frameCells(f, this.dbl), st = frameState(f, this.dbl), r = this.r, stop = r.steps + cap;
    while (!matches(r, want, st)) {
      if (!r.step()) throw new Error((this.dbl ? "X" : "Y") + " halted at step " + r.steps);
      if (r.steps > stop) throw new Error((this.dbl ? "X" : "Y") + ": frame " + this.snaps.length + " not reached");
    }
    this.snaps.push(r.snap());
  };

  function Pair() {
    this.frames = [{ k: "rd", l: [3, 1] }]; this.rules = [null]; this.ty = new Tracker(false); this.tx = new Tracker(true);
    this.ty.reach(this.frames[0], 1e6); this.tx.reach(this.frames[0], 1e6);
  }
  Pair.prototype.extend = function (n) {
    for (var i = 0; i < n; i++) {
      var last = this.frames[this.frames.length - 1], s = nxt(last);
      if (!s.f) return false;
      this.ty.reach(s.f, 5e6); this.tx.reach(s.f, 5e7);
      this.frames.push(s.f); this.rules.push(s.rule);
    }
    return true;
  };

  // The map alone, halving rounds in one step, for N records. Collects the wall chains: a frame hv [] 0 m q ys
  // (no block left of the halving) is the wall; there the number w = m + 3 is halved while it is even, and the map
  // stops when w = 4 (m = 1, rule H2), so a chain halts exactly when it starts at a power of two.
  function longRun(N) {
    var f = { k: "rd", l: [3, 1] }, rec = 0, chains = [], cur = null, sums = [], lens = [], halted = null;
    while (rec < N) {
      if (f.k === "hv" && f.a === 0 && f.l.length === 0) {
        if (!cur) { cur = { rec: rec, w: [] }; chains.push(cur); }
        cur.w.push(f.m + 3);
      } else if (f.k === "hv") cur = null;
      var s = fast(f);
      if (!s.f) { halted = { rec: rec, rule: s.rule }; break; }
      if (s.f.k === "rd") {
        rec++; cur = null;
        var sm = 0; for (var i = 0; i < s.f.l.length; i++) sm += s.f.l[i];
        sums.push(sm); lens.push(s.f.l.length);
      }
      f = s.f;
    }
    return { records: rec, chains: chains, sums: sums, lens: lens, last: f, halted: halted };
  }

  var api = { MX: MX, MY: MY, Run: Run, nxt: nxt, fast: fast, segments: segments, frameCells: frameCells,
              frameState: frameState, Pair: Pair, longRun: longRun };
  if (typeof module !== "undefined" && module.exports) { module.exports = api; return; }
  root.F10 = api;

  // =================================================================== interface
  var doc = root.document;
  var ROLE = {
    blk: ["finished block", "--ink"], sep: ["separator 0", null], end: ["end mark", "--muted"], head: ["head", null],
    a: ["receiving block (a)", "--accent"], m: ["block being halved (m)", "--computed"], gap: ["gap 0 0", null],
    q: ["block past the gap (q)", "--kernel"], ys: ["halved blocks waiting (ys)", "--heur"]
  };
  var SN = "ABCDEF";
  function css(v) { return getComputedStyle(doc.documentElement).getPropertyValue(v).trim() || "#888"; }
  function el(tag, attrs, html) {
    var e = doc.createElement(tag);
    for (var k in attrs) e.setAttribute(k, attrs[k]);
    if (html != null) e.innerHTML = html;
    return e;
  }
  function fmt(n) { return n.toLocaleString("en-US"); }
  function pw(b, n) { return n === 1 ? b : b + "<sup>" + n + "</sup>"; }
  function listTxt(l) { return "[" + l.join(", ") + "]"; }
  function canvas(parent, h, label) {
    var c = el("canvas", { "aria-label": label, role: "img" });
    c.style.width = "100%"; c.style.height = h + "px"; c.style.display = "block";
    parent.appendChild(c); return c;
  }
  function ctx2d(c) {
    var dpr = root.devicePixelRatio || 1, w = c.clientWidth || 600, h = c.clientHeight;
    c.width = Math.round(w * dpr); c.height = Math.round(h * dpr);
    var g = c.getContext("2d"); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.font = "11px " + css("--mono");
    return { g: g, w: w, h: h };
  }

  var STYLE = [
    ".f10w h3{display:flex;gap:.6em;align-items:baseline;flex-wrap:wrap}",
    ".f10w h3 .lv{font:600 .7rem/1 var(--body);letter-spacing:.1em;text-transform:uppercase;color:var(--muted)}",
    ".f10w .nav{position:sticky;top:0;z-index:2;background:var(--surface);padding:8px 0;border-bottom:1px solid var(--line)}",
    ".f10w input[type=range]{flex:1 1 220px;min-width:160px}",
    ".f10w .lay{border-top:1px dashed var(--line);margin-top:18px;padding-top:4px}",
    ".f10w .form{font:13px/1.9 var(--mono);overflow-x:auto;white-space:nowrap;padding:6px 0}",
    ".f10w .form span{padding:1px 3px;border-radius:4px}",
    ".f10w .legend{display:flex;flex-wrap:wrap;gap:4px 14px;font-size:.8rem;color:var(--fg2);margin:6px 0}",
    ".f10w .legend i{display:inline-block;width:.9em;height:.9em;border-radius:2px;margin-right:4px;vertical-align:-1px}",
    ".f10w table.rules{border-collapse:collapse;font-size:.85rem;width:100%}",
    ".f10w table.rules td{border-top:1px solid var(--line);padding:5px 8px;vertical-align:top}",
    ".f10w table.rules td:first-child{font:600 .85rem var(--mono);white-space:nowrap}",
    ".f10w table.rules tr.on td{background:var(--accent-soft)}",
    ".f10w table.rules tr.next td:first-child{color:var(--head)}",
    ".f10w .two{display:grid;grid-template-columns:1fr 1fr;gap:14px}",
    "@media (max-width:640px){.f10w .two{grid-template-columns:1fr}}",
    ".f10w .tag{font:600 .78rem var(--mono);color:var(--fg2)}",
    ".f10w .err{color:var(--open);font-weight:600}"
  ].join("\n");

  function Widget(mount) {
    this.mount = mount; this.me = mount.getAttribute("data-me") || "Y";
    this.pair = new Pair(); this.pair.extend(399);
    this.i = 0; this.timer = null; this.long = null;
    this.build(); this.show();
  }
  Widget.prototype.build = function () {
    var self = this, m = this.mount;
    if (!doc.getElementById("f10-style")) { var st = el("style", { id: "f10-style" }); st.textContent = STYLE; doc.head.appendChild(st); }
    // navigator
    var nav = el("div", { "class": "nav" });
    nav.innerHTML = '<div class="controls">' +
      '<button type="button" data-a="prev">&larr; Frame</button>' +
      '<button type="button" data-a="next" class="primary">Frame &rarr;</button>' +
      '<button type="button" data-a="rec">Next record</button>' +
      '<button type="button" data-a="play">Play</button>' +
      '<input type="range" min="0" value="0" aria-label="Frame number">' +
      '<button type="button" data-a="more">+400 frames</button></div>' +
      '<div class="readout"><span>frame <b data-r="i"></b></span><span>kind <b data-r="k"></b></span>' +
      '<span>reached by <b data-r="rule"></b></span><span>Y at step <b data-r="sy"></b></span>' +
      '<span>X at step <b data-r="sx"></b></span><span>records so far <b data-r="nr"></b></span></div>';
    m.appendChild(nav);
    this.range = nav.querySelector("input");
    this.range.addEventListener("input", function () { self.go(+self.range.value); });
    nav.addEventListener("click", function (e) {
      var a = e.target.getAttribute && e.target.getAttribute("data-a");
      if (a === "prev") self.go(self.i - 1);
      else if (a === "next") self.go(self.i + 1);
      else if (a === "rec") { var j = self.i + 1; while (j < self.pair.frames.length - 1 && self.pair.frames[j].k !== "rd") j++; self.go(j); }
      else if (a === "play") self.play(e.target);
      else if (a === "more") { e.target.disabled = true; setTimeout(function () { self.pair.extend(400); e.target.disabled = false; self.show(); }, 20); }
    });
    this.nav = nav;

    // layer 1
    var l1 = this.layer("1", "The raw tapes", "Both machines, cell for cell, at the selected frame. Dark cells are 1s, the orange cell is under the head, with the state on it. Y is on top, X below.");
    this.c1y = canvas(l1, 46, "Y's tape at this frame"); this.cap1y = l1.appendChild(el("div", { "class": "cap" }));
    this.c1x = canvas(l1, 46, "X's tape at this frame"); this.cap1x = l1.appendChild(el("div", { "class": "cap" }));
    l1.appendChild(el("p", { "class": "small" }, "<b>From this frame to the next</b>, step by step: time runs down, one row per step (X's rows are squeezed to the same height). The head's path is orange; the visited cells are drawn as in the strip above."));
    var two = l1.appendChild(el("div", { "class": "two" }));
    var dy = two.appendChild(el("div")), dx = two.appendChild(el("div"));
    dy.appendChild(el("div", { "class": "tag" }, "Y"));
    this.st1y = canvas(dy, 220, "Y's run from this frame to the next"); this.cap1sy = dy.appendChild(el("div", { "class": "cap" }));
    dx.appendChild(el("div", { "class": "tag" }, "X"));
    this.st1x = canvas(dx, 220, "X's run from this frame to the next"); this.cap1sx = dx.appendChild(el("div", { "class": "cap" }));

    // layer 2
    var l2 = this.layer("2", "Blocks and frames", "The same tapes read as blocks of 1s. Every frame of the map is one of two shapes, a record <code>rd</code> or a halving <code>hv</code>, and the colours give each block its part in that shape.");
    this.leg2 = l2.appendChild(el("div", { "class": "legend" }));
    l2.appendChild(el("div", { "class": "tag" }, "Y"));
    this.f2y = l2.appendChild(el("div", { "class": "form" }));
    this.c2y = canvas(l2, 30, "Y's tape coloured by block role");
    l2.appendChild(el("div", { "class": "tag", style: "margin-top:10px" }, "X"));
    this.f2x = l2.appendChild(el("div", { "class": "form" }));
    this.c2x = canvas(l2, 30, "X's tape coloured by block role");
    this.cap2 = l2.appendChild(el("p", { "class": "small" }));

    // layer 3
    var l3 = this.layer("3", "The map on lists", "Forget the tape: a frame is a few numbers and two lists, and one rule of the map takes it to the next frame. This is <code>F10.nxt</code> in <code>Doubling.lean</code>, run in the browser.");
    this.f3 = l3.appendChild(el("div", { "class": "form" }));
    this.c3 = canvas(l3, 120, "The frame as bars: one bar per block, coloured by role");
    var tw = l3.appendChild(el("div", { style: "overflow-x:auto;margin-top:10px" }));
    this.rt = tw.appendChild(el("table", { "class": "rules" }));
    var RULES = [
      ["R1", "rd l", "Skip the trailing blocks of one 1. The next block, of b+2 ones, is halved: <code>hv l'' a b 0 [1,&hellip;,1]</code>, where a is the block left of it and l'' the rest."],
      ["R2", "hv l a (m+2) q ys", "One halving round: one 1 goes to the block on the left, one past the gap. <code>hv l (a+1) m (q+1) ys</code>"],
      ["R3", "hv l a 0 q ys", "Nothing left: the head sweeps right to a new record <code>rd (reverse ys ++ [q+1, a+2] ++ bump l)</code>."],
      ["R4", "hv l (a+1) 1 q ys", "One 1 left: it joins the block past the gap, and the block on the left is halved next: <code>hv (tail l) (head l) a 0 ((q+2) :: ys)</code>."],
      ["H1", "rd l, all 1s", "No block of two or more: the head runs off the left end. <b>Both machines halt.</b>"],
      ["H2", "hv l 0 1 q ys", "One 1 left and no block on the left: <b>both machines halt.</b>"]
    ];
    this.rt.innerHTML = "<tbody>" + RULES.map(function (r) { return '<tr data-rule="' + r[0] + '"><td>' + r[0] + "</td><td><code>" + r[1] + "</code></td><td>" + r[2] + "</td></tr>"; }).join("") + "</tbody>";
    this.cap3 = l3.appendChild(el("p", { "class": "small" }));
    l3.appendChild(el("p", { "class": "small" }, "<b>The long run of the map.</b> Where can it stop? H2 needs a halving with no block to its left, at the wall. There the map halves one number again and again: write <i>w</i> = m + 3 for the block at the wall; R2 and R4 take <i>w</i> to <i>w</i>/2 while <i>w</i> is even, R3 ends the chain when <i>w</i> is odd, and H2 is <i>w</i> = 4. So the map (and with it both machines) stops at the wall exactly when a wall chain starts at a power of two. Each dot below is the start of a wall chain; the red lines are the powers of two."));
    var c3c = l3.appendChild(el("div", { "class": "controls" }));
    c3c.innerHTML = '<label class="small">Records</label><select><option>1000</option><option selected>5000</option><option>20000</option><option>50000</option></select><button type="button" class="primary">Run the map</button>';
    c3c.querySelector("button").addEventListener("click", function () { self.runLong(+c3c.querySelector("select").value); });
    this.c3l = canvas(l3, 240, "Starts of the wall chains against the record number, log scale");
    this.cap3l = l3.appendChild(el("p", { "class": "small" }));

    // layer 4
    var l4 = this.layer("4", "One map, two machines", "Why X is Y with every 1 doubled. Each segment of Y's tape (top) is drawn as wide as its image on X's tape (bottom), and the band joins the two. Plain bands double (<code>1<sup>b</sup> &#8614; 1<sup>2b</sup></code>, <code>0 &#8614; 0</code>); the hatched ones are the only places where the dictionary is not plain doubling.");
    this.c4 = canvas(l4, 120, "Y's tape mapped onto X's tape segment by segment");
    this.cap4 = l4.appendChild(el("p", { "class": "small" }));
    l4.appendChild(el("p", { "class": "small" }, "<b>No step-for-step simulation.</b> Between two frames X takes about six times as many steps as Y, but the ratio is not fixed: X makes short trips that Y does not (compare the two diagrams in layer 1). So the proof does not pair steps; it pairs frames. Each dot is one transition of the map, at Y's step count across and X's up."));
    this.c4s = canvas(l4, 220, "Steps per transition, Y against X");
    this.cap4s = l4.appendChild(el("p", { "class": "small" }));
    this.err = m.appendChild(el("p", { "class": "err" }));

    var leg = "";
    ["blk", "a", "m", "q", "ys", "end"].forEach(function (k) { leg += '<span><i style="background:' + css(ROLE[k][1]) + '"></i>' + ROLE[k][0] + "</span>"; });
    leg += '<span><i style="background:' + css("--head") + '"></i>head</span><span><i style="background:var(--cell0);border:1px solid var(--line-strong)"></i>0</span>';
    this.leg2.innerHTML = leg;
    var redraw; root.addEventListener("resize", function () { clearTimeout(redraw); redraw = setTimeout(function () { self.show(); if (self.long) self.drawLong(); }, 150); });
    this.runLong(5000);
  };
  Widget.prototype.layer = function (n, title, intro) {
    var d = this.mount.appendChild(el("div", { "class": "lay" }));
    d.appendChild(el("h3", {}, '<span class="lv">Layer ' + n + "</span>" + title));
    d.appendChild(el("p", { "class": "small" }, intro));
    return d;
  };
  Widget.prototype.go = function (i) {
    this.i = Math.max(0, Math.min(this.pair.frames.length - 1, i)); this.show();
  };
  Widget.prototype.play = function (b) {
    var self = this;
    if (this.timer) { clearInterval(this.timer); this.timer = null; b.textContent = "Play"; return; }
    b.textContent = "Pause";
    this.timer = setInterval(function () {
      if (self.i >= self.pair.frames.length - 1) { clearInterval(self.timer); self.timer = null; b.textContent = "Play"; return; }
      self.go(self.i + 1);
    }, 700);
  };
  Widget.prototype.show = function () {
    var P = this.pair, i = this.i, f = P.frames[i], sy = P.ty.snaps[i], sx = P.tx.snaps[i], self = this;
    this.range.max = P.frames.length - 1; this.range.value = i;
    var nr = 0; for (var j = 1; j <= i; j++) if (P.frames[j].k === "rd") nr++;
    var r = function (k, v) { self.nav.querySelector('[data-r="' + k + '"]').innerHTML = v; };
    r("i", fmt(i) + " / " + fmt(P.frames.length - 1)); r("k", f.k); r("rule", P.rules[i] || "start (blank tape)");
    r("sy", fmt(sy.steps)); r("sx", fmt(sx.steps)); r("nr", fmt(nr));
    try {
      this.drawRaw(this.c1y, sy); this.drawRaw(this.c1x, sx);
      var here = " <b>(this page)</b>";
      this.cap1y.innerHTML = "Y = <code>" + MY + "</code>" + (this.me === "Y" ? here : "") + ", " + fmt(sy.cells.length) + " cells visited, state " + SN[sy.state] + ".";
      this.cap1x.innerHTML = "X = <code>" + MX + "</code>" + (this.me === "X" ? here : "") + ", " + fmt(sx.cells.length) + " cells visited, state " + SN[sx.state] + ".";
      this.drawTrip();
      this.drawRoles();
      this.drawMap();
      this.drawDict();
      this.drawRatio();
    } catch (e) { this.err.textContent = "The widget stopped: " + e.message; }
  };
  // a strip of cells; `seg` (optional) colours the 1s by role
  Widget.prototype.strip = function (c, cells, head, state, colorAt, lo, hi) {
    var D = ctx2d(c), g = D.g, n = hi - lo + 1, cw = Math.min(14, (D.w - 2) / n), y = 4, h = Math.min(D.h - 18, Math.max(cw * 1.6, 12));
    var zero = css("--cell0"), line = css("--line"), headc = css("--head");
    g.clearRect(0, 0, D.w, D.h);
    for (var p = lo; p <= hi; p++) {
      var x = 1 + (p - lo) * cw, v = cells(p);
      g.fillStyle = v ? colorAt(p) : zero; g.fillRect(x, y, Math.max(cw - (cw > 4 ? 1 : 0), 0.6), h);
      if (!v && cw > 4) { g.strokeStyle = line; g.strokeRect(x + 0.5, y + 0.5, cw - 2, h - 1); }
    }
    var hx = 1 + (head - lo) * cw;
    g.strokeStyle = headc; g.lineWidth = 2; g.strokeRect(hx - 1, y - 2, Math.max(cw + 1, 3), h + 4); g.lineWidth = 1;
    g.fillStyle = headc; g.textAlign = "center"; g.fillText(SN[state], hx + cw / 2, y + h + 12);
  };
  Widget.prototype.drawRaw = function (c, s) {
    var ink = css("--ink");
    this.strip(c, function (p) { var i = p - s.lo; return i >= 0 && i < s.cells.length ? s.cells[i] : 0; }, s.head, s.state,
      function () { return ink; }, s.lo - 1, s.lo + s.cells.length);
  };
  // re-run each machine from this frame's snapshot to the next frame
  Widget.prototype.drawTrip = function () {
    var P = this.pair, i = this.i;
    if (i >= P.frames.length - 1) { this.cap1sy.textContent = this.cap1sx.textContent = "This is the last frame loaded."; return; }
    var self = this;
    [[P.ty, this.st1y, this.cap1sy, MY], [P.tx, this.st1x, this.cap1sx, MX]].forEach(function (t) {
      var a = t[0].snaps[i], b = t[0].snaps[i + 1], r = new Run(t[3]);
      for (var k = 0; k < a.cells.length; k++) { var pp = a.lo + k; while (pp + r.off < 2 || pp + r.off > r.cells.length - 3) r.grow(); r.cells[pp + r.off] = a.cells[k]; }
      r.lo = a.lo; r.hi = a.lo + a.cells.length - 1; r.head = a.head; r.state = a.state;
      var n = b.steps - a.steps, lo = Math.min(a.lo, b.lo) - 1, hi = Math.max(a.lo + a.cells.length, b.lo + b.cells.length);
      var D = ctx2d(t[1]), g = D.g, cw = (D.w - 2) / (hi - lo + 1), rh = (D.h - 4) / Math.max(n, 1);
      g.clearRect(0, 0, D.w, D.h);
      var ink = css("--ink"), headc = css("--head"), every = Math.max(1, Math.floor(n / 160));
      for (var s = 0; s <= n; s++) {
        var y = 2 + s * rh;
        if (s % every === 0 || s === n) {
          g.globalAlpha = 0.28; g.fillStyle = ink;
          for (var p = r.lo; p <= r.hi; p++) if (r.get(p)) g.fillRect(1 + (p - lo) * cw, y, Math.max(cw - 0.5, 0.5), Math.max(rh * every, 1));
          g.globalAlpha = 1;
        }
        g.fillStyle = headc; g.fillRect(1 + (r.head - lo) * cw, y, Math.max(cw, 1.5), Math.max(rh, 1.2));
        if (s < n) r.step();
      }
      t[2].innerHTML = fmt(n) + " steps, from " + SN[a.state] + " to " + SN[b.state] + (t[3] === MX ? " (" + (n / Math.max(1, P.ty.snaps[i + 1].steps - P.ty.snaps[i].steps)).toFixed(2) + " times Y's)" : "") + ".";
    });
  };
  Widget.prototype.drawRoles = function () {
    var f = this.pair.frames[this.i], segs = segments(f), self = this;
    [[false, this.c2y, this.f2y], [true, this.c2x, this.f2x]].forEach(function (t) {
      var dbl = t[0], fc = frameCells(f, dbl), role = [], txt = '<span style="color:var(--muted)">0<sup>&infin;</sup></span> ';
      segs.forEach(function (s) {
        var n = dbl ? s.x : s.y;
        for (var k = 0; k < n; k++) role.push(s.role);
        if (s.role === "head") { txt += '<span style="background:' + css("--head") + ';color:var(--surface)">' + SN[frameState(f, dbl)] + "&gt;</span>"; }
        if (s.sym === 0) { if (n) txt += (s.role === "head" ? "0 " : rep(n, "0").join(" ") + " "); return; }
        var col = css(ROLE[s.role][1]);
        txt += '<span style="color:' + col + ';outline:1px solid ' + col + '">' + pw("1", n) + (n === 0 ? "<sup>0</sup>" : "") + "</span> ";
      });
      t[2].innerHTML = txt + '<span style="color:var(--muted)">0<sup>&infin;</sup></span>';
      self.strip(t[1], function (j) { return j >= 0 && j < fc.cells.length ? fc.cells[j] : 0; }, fc.head, frameState(f, dbl),
        function (j) { return css(ROLE[role[j]][1] || "--ink"); }, -1, fc.cells.length);
    });
    this.cap2.innerHTML = f.k === "rd"
      ? "A <b>record</b>: the head has just reached a new cell on the right. Left of it, the blocks of the list <code>l = " + listTxt(f.l) + "</code> (nearest first), then the end mark. On X every block is twice as long and the end mark is <code>1 1</code>."
      : "A <b>halving</b>: the head stands between the receiving block (a = " + f.a + ") and the block being halved (m = " + f.m + " on Y, " + (2 * f.m + 6) + " ones on X). Past the gap <code>0 0</code> is the block that collects the other half (q + 1 = " + (f.q + 1) + " on Y, " + (2 * f.q + 1) + " on X), then the blocks already done.";
  };
  Widget.prototype.drawMap = function () {
    var P = this.pair, f = P.frames[this.i], nx = nxt(f), self = this;
    this.f3.innerHTML = f.k === "rd" ? "rd l = " + listTxt(f.l)
      : "hv &nbsp;l = " + listTxt(f.l) + " &nbsp;a = " + f.a + " &nbsp;m = " + f.m + " &nbsp;q = " + f.q + " &nbsp;ys = " + listTxt(f.ys);
    Array.prototype.forEach.call(this.rt.querySelectorAll("tr"), function (tr) {
      var k = tr.getAttribute("data-rule");
      tr.className = (k === nx.rule ? "next " : "") + (k === P.rules[self.i] ? "on" : "");
    });
    this.cap3.innerHTML = "Shaded: the rule that led to this frame (" + (P.rules[this.i] || "none, this is the start") + "). Orange name: the rule that fires next (" + nx.rule + ")" +
      (nx.f ? ", giving <code>" + (nx.f.k === "rd" ? "rd " + listTxt(nx.f.l) : "hv " + listTxt(nx.f.l) + " " + nx.f.a + " " + nx.f.m + " " + nx.f.q + " " + listTxt(nx.f.ys)) + "</code>." : ".");
    // bars: blocks in tape order
    var segs = segments(f).filter(function (s) { return s.sym === 1 || s.role === "head"; });
    var D = ctx2d(this.c3), g = D.g, mx = 1; segs.forEach(function (s) { mx = Math.max(mx, s.y); });
    g.clearRect(0, 0, D.w, D.h);
    var bw = Math.min(36, (D.w - 4) / segs.length), base = D.h - 16;
    segs.forEach(function (s, k) {
      var x = 2 + k * bw;
      if (s.role === "head") { g.fillStyle = css("--head"); g.fillRect(x + bw / 2 - 1, 4, 2, base - 4); return; }
      var h = (base - 6) * s.y / mx;
      g.fillStyle = css(ROLE[s.role][1]); g.fillRect(x + 1, base - h, Math.max(bw - 2, 1), Math.max(h, s.y ? 1 : 0));
      if (bw > 14) { g.fillStyle = css("--fg2"); g.textAlign = "center"; g.fillText(String(s.y), x + bw / 2, D.h - 3); }
    });
  };
  Widget.prototype.runLong = function (N) {
    var self = this;
    this.cap3l.textContent = "Running the map for " + fmt(N) + " records…";
    setTimeout(function () { self.long = longRun(N); self.drawLong(); }, 20);
  };
  Widget.prototype.drawLong = function () {
    var L = this.long, D = ctx2d(this.c3l), g = D.g, pad = 40;
    g.clearRect(0, 0, D.w, D.h);
    var maxw = 8; L.chains.forEach(function (c) { maxw = Math.max(maxw, c.w[0]); });
    var top = Math.ceil(Math.log2(maxw)) + 0.3, X = function (r) { return pad + (D.w - pad - 8) * r / Math.max(1, L.records); };
    var Y = function (w) { return D.h - 20 - (D.h - 30) * Math.log2(w) / top; };
    g.strokeStyle = css("--open"); g.fillStyle = css("--muted"); g.textAlign = "right";
    for (var j = 2; j <= top; j++) {
      g.globalAlpha = 0.5; g.beginPath(); g.moveTo(pad, Y(Math.pow(2, j))); g.lineTo(D.w - 8, Y(Math.pow(2, j))); g.stroke(); g.globalAlpha = 1;
      if (top < 11 || j % 2 === 0) g.fillText("2^" + j, pad - 4, Y(Math.pow(2, j)) + 4);
    }
    g.textAlign = "left"; g.fillText("record " + fmt(L.records), D.w - 110, D.h - 4); g.fillText("0", pad, D.h - 4);
    var hits = 0, hist = {};
    L.chains.forEach(function (c) {
      var v = c.w.length - 1; hist[v] = (hist[v] || 0) + 1;
      var w0 = c.w[0]; if ((w0 & (w0 - 1)) === 0) hits++;
      g.fillStyle = v === 0 ? css("--muted") : v === 1 ? css("--accent") : css("--computed");
      g.beginPath(); g.arc(X(c.rec), Y(w0), v >= 2 ? 2.6 : 1.8, 0, 7); g.fill();
    });
    var nb = L.lens[L.lens.length - 1], sm = L.sums[L.sums.length - 1];
    var hs = Object.keys(hist).map(Number).sort(function (a, b) { return a - b; }).map(function (k) { return k + ": " + fmt(hist[k]); }).join(", ");
    this.cap3l.innerHTML = (L.halted ? "<b>The map stopped</b> (" + L.halted.rule + ") after " + fmt(L.halted.rec) + " records. " : "No stop in " + fmt(L.records) + " records. ") +
      fmt(L.chains.length) + " wall chains, " + hits + " of them starting at a power of two. Halvings per chain (grey 0, blue 1, amber 2 or more): " + hs +
      ". After the last record the list has " + fmt(nb) + " blocks holding " + fmt(sm) + " ones; the total grows by exactly 2 per record in every run tried (observed, not proved).";
  };
  // layer 4: Y's segments drawn as wide as their X images
  Widget.prototype.drawDict = function () {
    var f = this.pair.frames[this.i], segs = segments(f), D = ctx2d(this.c4), g = D.g;
    var tot = 2; segs.forEach(function (s) { tot += s.x; });
    var cw = Math.min(14, (D.w - 4) / tot), yT = 6, yB = D.h - 30, hh = 22, x = 2 + cw;
    g.clearRect(0, 0, D.w, D.h);
    var zero = css("--cell0"), line = css("--line-strong"), headc = css("--head"), defects = [];
    segs.forEach(function (s) {
      var w = s.x * cw, col = s.sym ? css(ROLE[s.role][1] || "--ink") : zero, plain = s.x === (s.sym ? 2 * s.y : s.y);
      if (s.role === "end") plain = f.k === "rd";
      // top: Y's segment, cells spread over the width of the image
      for (var k = 0; k < s.y; k++) { g.fillStyle = col; g.fillRect(x + k * w / s.y + 0.5, yT, Math.max(w / s.y - 1, 0.6), hh); if (!s.sym) { g.strokeStyle = line; g.strokeRect(x + k * w / s.y + 0.5, yT + 0.5, w / s.y - 1, hh - 1); } }
      if (s.y === 0 && w > 0) { g.strokeStyle = col; g.setLineDash([2, 2]); g.strokeRect(x + 0.5, yT + 0.5, w - 1, hh - 1); g.setLineDash([]); }
      // bottom: X's cells
      for (k = 0; k < s.x; k++) { g.fillStyle = col; g.fillRect(x + k * cw + 0.5, yB, Math.max(cw - 1, 0.6), hh); if (!s.sym && cw > 4) { g.strokeStyle = line; g.strokeRect(x + k * cw + 0.5, yB + 0.5, cw - 1, hh - 1); } }
      // band
      g.globalAlpha = 0.18; g.fillStyle = s.sym ? col : css("--muted");
      g.beginPath(); g.moveTo(x, yT + hh); g.lineTo(x + w, yT + hh); g.lineTo(x + w, yB); g.lineTo(x, yB); g.closePath(); g.fill(); g.globalAlpha = 1;
      if (!plain) {
        g.save(); g.beginPath(); g.rect(x, yT + hh, w, yB - yT - hh); g.clip(); g.strokeStyle = css("--open"); g.globalAlpha = 0.6;
        for (var z = -60; z < w + 60; z += 6) { g.beginPath(); g.moveTo(x + z, yT + hh); g.lineTo(x + z + 30, yB); g.stroke(); }
        g.restore(); defects.push(s);
      }
      if (s.role === "head") {
        g.strokeStyle = headc; g.lineWidth = 2; g.strokeRect(x - 1, yT - 2, w + 2, hh + 4); g.strokeRect(x - 1, yB - 2, w + 2, hh + 4); g.lineWidth = 1;
        g.fillStyle = headc; g.textAlign = "center";
        g.fillText("Y " + SN[frameState(f, false)], x + w / 2, yT + hh + 12); g.fillText("X " + SN[frameState(f, true)], x + w / 2, yB + hh + 12);
      }
      x += w;
    });
    var d = defects.map(function (s) {
      return s.role === "m" ? "the block being halved, <code>1<sup>" + s.y + "</sup> &#8614; 1<sup>" + s.x + "</sup></code> (2m + 6)"
        : s.role === "q" ? "the block past the gap, <code>1<sup>" + s.y + "</sup> &#8614; 1<sup>" + s.x + "</sup></code> (2(q+1) &minus; 1)"
          : "the end mark, <code>1 &#8614; 1</code>";
    });
    this.cap4.innerHTML = (f.k === "rd"
      ? "At a record the dictionary is plain doubling, end mark included: Y's <code>&hellip; 0 1 D&gt;0</code> is X's <code>&hellip; 0 1 1 A&gt;0</code>, Y in state D and X in state A."
      : "While halving, Y is in state A and X in state E, and three segments are not doubled: " + d.join("; ") + ". The six extra ones on X are the halving's working space; they are gone by the next record.");
  };
  Widget.prototype.drawRatio = function () {
    var P = this.pair, n = P.frames.length, D = ctx2d(this.c4s), g = D.g, pad = 36, pts = [], mx = 1, my = 1;
    for (var i = 1; i < n; i++) {
      var a = P.ty.snaps[i].steps - P.ty.snaps[i - 1].steps, b = P.tx.snaps[i].steps - P.tx.snaps[i - 1].steps;
      pts.push([a, b, P.rules[i], i]); mx = Math.max(mx, a); my = Math.max(my, b);
    }
    g.clearRect(0, 0, D.w, D.h);
    var X = function (v) { return pad + (D.w - pad - 10) * v / mx; }, Y = function (v) { return D.h - 18 - (D.h - 28) * v / my; };
    g.strokeStyle = css("--line-strong"); g.beginPath(); g.moveTo(pad, 8); g.lineTo(pad, D.h - 18); g.lineTo(D.w - 10, D.h - 18); g.stroke();
    g.setLineDash([4, 3]); g.beginPath(); g.moveTo(X(0), Y(0)); g.lineTo(X(Math.min(mx, my / 6)), Y(6 * Math.min(mx, my / 6))); g.stroke(); g.setLineDash([]);
    var col = { R1: "--accent", R2: "--computed", R3: "--kernel", R4: "--heur" };
    pts.forEach(function (p) {
      g.fillStyle = css(col[p[2]]); g.globalAlpha = 0.75;
      g.beginPath(); g.arc(X(p[0]), Y(p[1]), 2.2, 0, 7); g.fill(); g.globalAlpha = 1;
    });
    var cur = this.i > 0 ? pts[this.i - 1] : null;
    if (cur) { g.strokeStyle = css("--head"); g.lineWidth = 2; g.beginPath(); g.arc(X(cur[0]), Y(cur[1]), 6, 0, 7); g.stroke(); g.lineWidth = 1; }
    g.fillStyle = css("--muted"); g.textAlign = "left"; g.fillText("Y steps → " + fmt(mx), D.w - 120, D.h - 4); g.fillText("X " + fmt(my), 2, 12);
    var tot = P.tx.snaps[n - 1].steps / P.ty.snaps[n - 1].steps;
    this.cap4s.innerHTML = "Colour by rule: <span style=\"color:" + css("--accent") + "\">R1</span>, <span style=\"color:" + css("--computed") + "\">R2</span>, <span style=\"color:" + css("--kernel") + "\">R3</span>, <span style=\"color:" + css("--heur") + "\">R4</span>; the dashed line is X = 6 Y, the orange ring the transition into the selected frame. Over the " + fmt(n - 1) + " transitions loaded, X took " + tot.toFixed(2) + " times as many steps as Y (" + fmt(P.tx.snaps[n - 1].steps) + " against " + fmt(P.ty.snaps[n - 1].steps) + "), and single transitions range from " +
      Math.min.apply(null, pts.map(function (p) { return p[1] / p[0]; })).toFixed(1) + " to " + Math.max.apply(null, pts.map(function (p) { return p[1] / p[0]; })).toFixed(1) + " times.";
  };

  function init() {
    Array.prototype.forEach.call(doc.querySelectorAll(".f10w"), function (m) {
      try { new Widget(m); } catch (e) { m.innerHTML = '<p class="err">The widget could not start: ' + e.message + "</p>"; }
    });
  }
  if (doc.readyState === "loading") doc.addEventListener("DOMContentLoaded", init); else init();
})(typeof window !== "undefined" ? window : this);
