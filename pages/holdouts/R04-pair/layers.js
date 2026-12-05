/* The R04 pair, layer by layer: a widget shared by the explainers of
 *   X = 1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD  and  Y = 1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---.
 *
 * It follows holdouts/R04-pair/lean/Pair.lean: the joint machine J on the symbols 0, 1 and a mark M (a cell where X
 * has 1 and Y has 0), its eight states (X's A-F, then 6 = "X in F, Y in D" and 7 = "X in D, Y in the middle of its
 * detour"), the readings cfgX and cfgY, and the closed tape language of Cert.lean (3-cell windows, 134 abstract
 * configurations), which is recomputed here from J's table. X, Y and J all run from blank tape in the browser, and
 * after every step of J the widget checks that X and Y are J read through cfgX and cfgY (a mismatch stops it with a
 * message). The page loads this file with <script src>; a <div class="r04w" data-me="X" or "Y"> is the mount.
 * In Node, `require` gives the engine without the interface; holdouts/R04-pair/py/check_layers.js tests it.
 */
(function (root) {
  "use strict";
  var MX = "1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD";
  var MY = "1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---";
  // Y's states renamed F, A, B, C, D, E -> A..F: renamed letter of Y's state i
  var YREN = "BCDEFA";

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
  var TX = parse(MX), TY = parse(MY);

  // J's table (Joint.lean, cert.py): [state, read, write, move, next]; missing entries stop J
  var JROWS = [[0, 0, 1, 1, 1], [1, 0, 1, 1, 2], [1, 1, 1, 1, 5], [2, 0, 1, -1, 3], [2, 1, 2, 1, 0], [3, 0, 1, -1, 1],
    [3, 1, 0, -1, 4], [4, 0, 1, -1, 5], [4, 1, 1, -1, 6], [4, 2, 1, -1, 5], [5, 0, 0, 1, 1], [5, 1, 0, -1, 3],
    [6, 2, 0, -1, 7], [7, 1, 0, -1, 4]];
  var JT = [];
  JROWS.forEach(function (r) { JT[3 * r[0] + r[1]] = { w: r[2], d: r[3], s: r[4] }; });
  var STX = [0, 1, 2, 3, 4, 5, 5, 3];   // J state -> X state
  var STY = [5, 0, 1, 2, 3, 4, 2, 0];   // J state -> Y state (Y's own letters)
  var JN = "ABCDEF67";

  // ---------- tapes and runs ----------
  function Tape() { this.c = new Uint8Array(512); this.o = 256; }
  Tape.prototype.get = function (p) { var i = p + this.o; return i < 0 || i >= this.c.length ? 0 : this.c[i]; };
  Tape.prototype.set = function (p, v) {
    var i = p + this.o;
    while (i < 0 || i >= this.c.length) {
      var n = new Uint8Array(this.c.length * 2), sh = this.c.length / 2;
      n.set(this.c, sh); this.c = n; this.o += sh; i = p + this.o;
    }
    this.c[i] = v;
  };
  Tape.prototype.clone = function () { var t = new Tape(); t.c = this.c.slice(); t.o = this.o; return t; };

  function Mach(t) { this.t = t; this.tape = new Tape(); this.s = 0; this.p = 0; this.n = 0; }
  Mach.prototype.step = function () {
    var r = this.tape.get(this.p), u = this.t[2 * this.s + r];
    if (!u) return null;
    this.tape.set(this.p, u.w); this.p += u.d; this.s = u.s; this.n++;
    return u;
  };
  Mach.prototype.clone = function () {
    var m = new Mach(this.t); m.tape = this.tape.clone(); m.s = this.s; m.p = this.p; m.n = this.n; return m;
  };

  // X, Y and J together. J starts at X's step 1 (X wrote 1 at -1 and is in B at 0) and at Y's start; J's tape has a
  // mark at -1, where X has its 1 and Y its 0.
  function World() {
    this.j = new Tape(); this.j.set(-1, 2); this.js = 1; this.jp = 0; this.n = 0;
    this.lo = -1; this.hi = 0; this.marks = 1; this.stopped = false;
    this.x = new Mach(TX); this.x.p = -1; this.x.step();
    this.y = new Mach(TY);
  }
  World.prototype.clone = function () {
    var w = Object.create(World.prototype);
    w.j = this.j.clone(); w.js = this.js; w.jp = this.jp; w.n = this.n; w.lo = this.lo; w.hi = this.hi;
    w.marks = this.marks; w.stopped = this.stopped; w.x = this.x.clone(); w.y = this.y.clone();
    return w;
  };
  // one step of J, one of X, one or three of Y; hook(who, machine) is called before each step of X or Y
  World.prototype.step = function (hook) {
    var r = this.j.get(this.jp), u = JT[3 * this.js + r];
    if (!u) {
      if (this.js !== 0 || r !== 1) throw new Error("J has no move in state " + JN[this.js] + " reading " + "01M"[r]);
      if (this.x.step() || this.y.step()) throw new Error("J stopped but X or Y did not halt");
      this.stopped = true; return null;
    }
    if (r === 2) this.marks--;
    if (u.w === 2) this.marks++;
    this.j.set(this.jp, u.w); this.jp += u.d; this.js = u.s; this.n++;
    if (this.jp < this.lo) this.lo = this.jp;
    if (this.jp > this.hi) this.hi = this.jp;
    if (hook) hook("x", this.x);
    if (!this.x.step()) throw new Error("X halted inside a step of J");
    var k = 0;
    do {
      if (hook) hook("y", this.y);
      if (!this.y.step()) throw new Error("Y halted inside a step of J");
      if (++k > 3) throw new Error("Y needed more than three steps for one step of J at step " + this.n);
    } while (this.y.s !== STY[this.js] || this.y.p !== this.jp);
    if (k === 2) throw new Error("Y took two steps for one step of J");
    this.check(this.jp - 4, this.jp + 4);
    return { r: r, u: u, ky: k };
  };
  // cfgX and cfgY: X reads a mark as 1, Y as 0, and in state 7 Y has a 1 right of the head
  World.prototype.check = function (a, b) {
    if (this.x.s !== STX[this.js] || this.x.p !== this.jp) throw new Error("X is not where J says at step " + this.n);
    if (this.y.s !== STY[this.js] || this.y.p !== this.jp) throw new Error("Y is not where J says at step " + this.n);
    for (var i = a; i <= b; i++) {
      var c = this.j.get(i), wy = this.js === 7 && i === this.jp + 1 ? 1 : +(c === 1);
      if (this.x.tape.get(i) !== +(c !== 0)) throw new Error("X's tape differs from J's at step " + this.n + ", cell " + i);
      if (this.y.tape.get(i) !== wy) throw new Error("Y's tape differs from J's at step " + this.n + ", cell " + i);
    }
  };
  World.prototype.checkAll = function () { this.check(this.lo - 3, this.hi + 3); };
  World.prototype.cells = function (a, b, who) {
    var t = who === "x" ? this.x.tape : who === "y" ? this.y.tape : this.j, o = [];
    for (var i = a; i <= b; i++) o.push(t.get(i));
    return o;
  };

  // ---------- the closed tape language (cert.py `solve`, 3-cell windows) ----------
  var NW = 3, Z = "000";
  function solve() {
    var Lg = { "0000": 1, "2000": 1 }, Rg = { "0000": 1 }, S = { "1|200|000": 1 };
    function pops(u, G) {
      var r = [];
      for (var g in G) if (g.slice(0, NW) === u) r.push([+g[0], g.slice(1)]);
      if (u === Z) r.push([0, Z]);
      return r;
    }
    function size(o) { return Object.keys(o).length; }
    for (;;) {
      var before = size(Lg) + "," + size(Rg), todo = Object.keys(S), seen = {};
      todo.forEach(function (k) { seen[k] = 1; });
      while (todo.length) {
        var c = todo.pop().split("|"), s = +c[0], ql = c[1], qr = c[2];
        pops(qr, Rg).forEach(function (xr) {
          var t = JT[3 * s + xr[0]];
          if (!t) return;
          var nw = [];
          if (t.d === 1) { var g = t.w + ql; Lg[g] = 1; nw.push(t.s + "|" + g.slice(0, NW) + "|" + xr[1]); }
          else pops(ql, Lg).forEach(function (yl) {
            var g1 = t.w + xr[1], g0 = yl[0] + g1.slice(0, NW);
            Rg[g1] = 1; Rg[g0] = 1; nw.push(t.s + "|" + yl[1] + "|" + g0.slice(0, NW));
          });
          nw.forEach(function (k) { if (!seen[k]) { seen[k] = 1; todo.push(k); } });
        });
      }
      S = seen;
      if (size(Lg) + "," + size(Rg) === before) break;
    }
    // one more pass: every step from S lands in S, and the only place J stops is A reading 1
    var stops = [], closed = true;
    Object.keys(S).forEach(function (k) {
      var c = k.split("|"), s = +c[0];
      pops(c[2], Rg).forEach(function (xr) {
        var t = JT[3 * s + xr[0]];
        if (!t) { stops.push([s, xr[0], k]); return; }
        if (t.d === 1) { if (!Lg[t.w + c[1]] || !S[t.s + "|" + (t.w + c[1]).slice(0, NW) + "|" + xr[1]]) closed = false; }
        else pops(c[1], Lg).forEach(function (yl) {
          var g1 = t.w + xr[1], g0 = yl[0] + g1.slice(0, NW);
          if (!Rg[g1] || !Rg[g0] || !S[t.s + "|" + yl[1] + "|" + g0.slice(0, NW)]) closed = false;
        });
      });
    });
    function states(G) { var q = { "000": 1 }; for (var g in G) { q[g.slice(0, NW)] = 1; q[g.slice(1)] = 1; } return size(q); }
    return { Lg: Lg, Rg: Rg, S: S, closed: closed, stops: stops,
             sizes: { lStates: states(Lg), lEdges: size(Lg), rStates: states(Rg), rEdges: size(Rg), S: size(S) } };
  }
  function absKey(w) {
    var l = "", r = "";
    for (var i = 1; i <= NW; i++) l += w.j.get(w.jp - i);
    for (i = 0; i < NW; i++) r += w.j.get(w.jp + i);
    return w.js + "|" + l + "|" + r;
  }
  // the whole tape in the language: every 4-cell gram read outward from the head is in the automata
  function inLanguage(w, C) {
    if (!C.S[absKey(w)]) return false;
    for (var i = w.jp - 1; i >= w.lo - 4; i--) {
      if (!C.Lg["" + w.j.get(i) + w.j.get(i - 1) + w.j.get(i - 2) + w.j.get(i - 3)]) return false;
    }
    for (i = w.jp; i <= w.hi + 4; i++) {
      if (!C.Rg["" + w.j.get(i) + w.j.get(i + 1) + w.j.get(i + 2) + w.j.get(i + 3)]) return false;
    }
    return true;
  }

  // ---------- the run, with checkpoints and events ----------
  var CK = 1000;
  function Run(C) { this.C = C; this.w = new World(); this.cks = []; this.N = 0; this.ev = { det: [], eat: [], made: [], left: [] };
    this.visits = {}; this.leftClean = 0; this.outside = 0; this.full = 0; this.ysteps = [0]; }
  Run.prototype.extend = function (n) {
    var w = this.w, C = this.C, ev = this.ev;
    for (var k = 0; k < n && !w.stopped; k++) {
      if (w.n % CK === 0) {
        this.cks.push(w.clone()); w.checkAll();
        if (!inLanguage(w, C)) throw new Error("the tape at step " + w.n + " is outside the closed language");
        this.full++;
      }
      var key = absKey(w);
      if (!C.S[key]) this.outside++;
      this.visits[key] = (this.visits[key] || 0) + 1;
      var r = w.j.get(w.jp), s = w.js;
      if (s === 4 && r === 1) ev.det.push(w.n);
      else if (s === 4 && r === 2) ev.eat.push(w.n);
      else if (s === 2 && r === 1) ev.made.push(w.n);
      if (s === 3 && w.jp === w.lo) { ev.left.push(w.n); if (w.marks === 0) this.leftClean++; }
      w.step();
      this.ysteps.push(w.y.n);
    }
    this.N = w.n;
  };
  Run.prototype.at = function (n) {
    var c = this.cks[Math.min(this.cks.length - 1, Math.floor(n / CK))].clone();
    while (c.n < n && !c.stopped) c.step();
    return c;
  };

  var api = { MX: MX, MY: MY, JT: JT, STX: STX, STY: STY, World: World, solve: solve, absKey: absKey,
              inLanguage: inLanguage, Run: Run };
  if (typeof module !== "undefined" && module.exports) { module.exports = api; return; }
  root.R04 = api;

  // =================================================================== interface
  var doc = root.document;
  function css(v) { return getComputedStyle(doc.documentElement).getPropertyValue(v).trim() || "#888"; }
  function el(tag, attrs, html) {
    var e = doc.createElement(tag);
    for (var k in attrs) e.setAttribute(k, attrs[k]);
    if (html != null) e.innerHTML = html;
    return e;
  }
  function fmt(n) { return n.toLocaleString("en-US"); }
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
  var SYM = ["0", "1", "M"];
  function trTxt(u) { return u ? "" + SYM[u.w] + (u.d > 0 ? "R" : "L") + JN[u.s] : "&mdash;"; }
  function mTxt(u, names) { return u ? "" + u.w + (u.d > 0 ? "R" : "L") + names[u.s] : "&mdash;"; }

  var STYLE = [
    ".r04w h3{display:flex;gap:.6em;align-items:baseline;flex-wrap:wrap}",
    ".r04w h3 .lv{font:600 .7rem/1 var(--body);letter-spacing:.1em;text-transform:uppercase;color:var(--muted)}",
    ".r04w .nav{position:sticky;top:0;z-index:2;background:var(--surface);padding:8px 0;border-bottom:1px solid var(--line)}",
    ".r04w input[type=range]{flex:1 1 220px;min-width:160px}",
    ".r04w .lay{border-top:1px dashed var(--line);margin-top:18px;padding-top:4px}",
    ".r04w .legend{display:flex;flex-wrap:wrap;gap:4px 14px;font-size:.8rem;color:var(--fg2);margin:6px 0}",
    ".r04w .legend i{display:inline-block;width:.9em;height:.9em;border-radius:2px;margin-right:4px;vertical-align:-1px}",
    ".r04w table.tt{border-collapse:collapse;font:.82rem var(--mono);margin:6px 0}",
    ".r04w table.tt th,.r04w table.tt td{border:1px solid var(--line);padding:3px 8px;text-align:center}",
    ".r04w table.tt th{font-weight:600;color:var(--fg2)}",
    ".r04w table.tt td.diff{background:var(--computed-bg);color:var(--computed);font-weight:700}",
    ".r04w table.tt td.on{outline:2px solid var(--head);outline-offset:-2px}",
    ".r04w table.tt td.none{color:var(--muted)}",
    ".r04w .two{display:grid;grid-template-columns:1fr 1fr;gap:14px}",
    "@media (max-width:640px){.r04w .two{grid-template-columns:1fr}}",
    ".r04w .tag{font:600 .78rem var(--mono);color:var(--fg2)}",
    ".r04w .err{color:var(--open);font-weight:600}",
    ".r04w table.sb{border-collapse:collapse;width:100%;font-size:.82rem}",
    ".r04w table.sb td,.r04w table.sb th{border-top:1px solid var(--line);padding:5px 6px;vertical-align:top;text-align:left}",
    ".r04w .strip{font:13px/1.7 var(--mono);white-space:nowrap}",
    ".r04w .strip span{display:inline-block;min-width:1.25em;text-align:center}",
    ".r04w .strip .m{color:var(--computed);font-weight:700}",
    ".r04w .strip .h{background:var(--head);color:var(--surface);border-radius:3px}",
    ".r04w .chips{display:flex;flex-wrap:wrap;gap:4px;margin:4px 0 10px}",
    ".r04w .chips span{font:12px var(--mono);border:1px solid var(--line);border-radius:4px;padding:1px 5px;white-space:nowrap}",
    ".r04w .chips span.on{outline:2px solid var(--head)}",
    ".r04w .chips span.stop{border-color:var(--open);color:var(--open)}",
    ".r04w .chips b{color:var(--head)}"
  ].join("\n");

  function Widget(mount) {
    this.mount = mount; this.me = mount.getAttribute("data-me") || "X";
    this.C = solve(); this.run = new Run(this.C); this.run.extend(300000);
    this.n = 0; this.timer = null;
    this.build(); this.go(0);
  }
  Widget.prototype.layer = function (n, title, intro) {
    var d = this.mount.appendChild(el("div", { "class": "lay" }));
    d.appendChild(el("h3", {}, '<span class="lv">Layer ' + n + "</span>" + title));
    d.appendChild(el("p", { "class": "small" }, intro));
    return d;
  };
  Widget.prototype.build = function () {
    var self = this, m = this.mount;
    if (!doc.getElementById("r04-style")) { var st = el("style", { id: "r04-style" }); st.textContent = STYLE; doc.head.appendChild(st); }
    var nav = el("div", { "class": "nav" });
    nav.innerHTML = '<div class="controls">' +
      '<button type="button" data-a="prev">&larr; Step</button>' +
      '<button type="button" data-a="next" class="primary">Step &rarr;</button>' +
      '<button type="button" data-a="play">Play</button>' +
      '<button type="button" data-a="det">Next detour</button>' +
      '<button type="button" data-a="eat">Next direct use</button>' +
      '<button type="button" data-a="left">Next left end</button>' +
      '<input type="range" min="0" value="0" aria-label="Step of the joint machine">' +
      '<button type="button" data-a="more">+300,000 steps</button></div>' +
      '<div class="readout"><span>J at step <b data-r="n"></b></span><span>state <b data-r="s"></b></span>' +
      '<span>X at step <b data-r="nx"></b></span><span>Y at step <b data-r="ny"></b></span>' +
      '<span>marks on the tape <b data-r="mk"></b></span><span>detours so far <b data-r="nd"></b></span></div>';
    m.appendChild(nav);
    this.nav = nav; this.range = nav.querySelector("input");
    this.range.addEventListener("input", function () { self.go(+self.range.value); });
    nav.addEventListener("click", function (e) {
      var a = e.target.getAttribute && e.target.getAttribute("data-a");
      if (a === "prev") self.go(self.n - 1);
      else if (a === "next") self.go(self.n + 1);
      else if (a === "play") self.play(e.target);
      else if (a === "det" || a === "eat" || a === "left") self.go(self.nextEvent(a));
      else if (a === "more") {
        e.target.disabled = true;
        setTimeout(function () {
          try { self.run.extend(300000); } catch (er) { self.err.textContent = er.message; }
          e.target.disabled = false; self.go(self.n); self.drawLang();
        }, 20);
      }
    });

    // layer 1
    var l1 = this.layer("1", "The raw tapes", "X and Y, each run on its own from blank tape, at the same moment. Dark cells are 1s; the orange bar is under the head, with the machine's state on it (Y's own letter, and in brackets its renamed letter). An amber ring marks a cell where the two tapes differ.");
    this.c1 = canvas(l1, 84, "X's and Y's tapes around the head");
    this.cap1 = l1.appendChild(el("p", { "class": "small" }));
    l1.appendChild(el("p", { "class": "small" }, "<b>The whole tape.</b> Top row X, middle row Y, bottom row the cells where they differ. Every difference is the same kind: X has a 1 where Y has a 0."));
    this.c1w = canvas(l1, 46, "X's and Y's whole tapes and where they differ");

    // layer 2
    var l2 = this.layer("2", "Marks and the joint machine", "Rename Y's states F, A, B, C, D, E to A, B, C, D, E, F. Then the two tables differ in two entries only (amber). Write <b>M</b> (a mark) for a cell where X has 1 and Y has 0, and both tapes fit on one tape with three symbols. The joint machine J runs on it: it is X's table, with a mark read as X reads it, plus two states 6 and 7 for the place where Y needs extra steps.");
    var two = l2.appendChild(el("div", { "class": "two" }));
    var t1 = two.appendChild(el("div")), t2 = two.appendChild(el("div"));
    t1.appendChild(el("div", { "class": "tag" }, "X and Y (renamed), side by side"));
    var rows = "";
    for (var s = 0; s < 6; s++) {
      var ys = YREN.indexOf("ABCDEF"[s]);   // Y's own state with renamed letter s
      rows += "<tr><th>" + "ABCDEF"[s] + " <span class=\"small\">(Y's " + "ABCDEF"[ys] + ")</span></th>";
      for (var r = 0; r < 2; r++) {
        var ux = TX[2 * s + r], uy = TY[2 * ys + r];
        var tx = mTxt(ux, "ABCDEF"), ty = uy ? "" + uy.w + (uy.d > 0 ? "R" : "L") + YREN[uy.s] : "&mdash;";
        var dif = tx !== ty ? ' class="diff"' : "";
        rows += "<td" + dif + ">" + tx + "</td><td" + dif + ">" + ty + "</td>";
      }
      rows += "</tr>";
    }
    t1.appendChild(el("table", { "class": "tt" }, "<thead><tr><th></th><th>X, 0</th><th>Y, 0</th><th>X, 1</th><th>Y, 1</th></tr></thead><tbody>" + rows + "</tbody>"));
    t1.appendChild(el("p", { "class": "small" }, "C reading 1: X keeps the 1, Y writes 0, so a mark is made. E reading 1: X goes to F, Y to D; that is where Y takes a detour."));
    t2.appendChild(el("div", { "class": "tag" }, "J, the joint machine"));
    this.jt = t2.appendChild(el("table", { "class": "tt" }));
    t2.appendChild(el("p", { "class": "small" }, "A dash is a place where J has no move. A reading 1 is the halt of both machines; every other dash would be a place where X and Y part ways, and layer 4 shows that J never gets there."));
    l2.appendChild(el("div", { "class": "tag" }, "J's tape around the head"));
    this.c2 = canvas(l2, 40, "J's tape around the head");
    this.cap2 = l2.appendChild(el("p", { "class": "small" }));
    l2.appendChild(el("p", { "class": "small" }, "<b>J's run up to this step</b>, one row per step, time running down, the whole tape across. Marks are amber: each pass to the right lays a row of them, and the pass back to the left uses them up."));
    this.c2s = canvas(l2, 260, "J's run, the last 260 steps up to the selected one");
    var lg = l2.appendChild(el("div", { "class": "legend" }));
    lg.innerHTML = '<span><i style="background:' + css("--cell0") + ';border:1px solid ' + css("--line-strong") + '"></i>0</span><span><i style="background:' + css("--ink") + '"></i>1 (both machines)</span><span><i style="background:' + css("--computed") + '"></i>mark: 1 on X, 0 on Y</span><span><i style="background:' + css("--head") + '"></i>head</span>';

    // layer 3
    var l3 = this.layer("3", "The three-step detour", "Every step of J is one step of X and one step of Y, except at one place, where Y needs three. The table follows the next three steps of J from the selected moment. Press <b>Next detour</b> to go to a moment where E reads a plain 1 with a mark on its left; <b>Next direct use</b> goes to E reading a mark, where one step of each is enough.");
    this.sb = l3.appendChild(el("div", { style: "overflow-x:auto" }));
    this.cap3 = l3.appendChild(el("p", { "class": "small" }));

    // layer 4
    var l4 = this.layer("4", "The closed language", "J would break down if it read a mark in B, C, D or F, in A, or in state 6 or 7 without the right cell behind. A finite certificate shows that never happens: a set of tapes that contains J's start, is closed under J's step, and contains no configuration where J breaks down. A tape is in the set if every four cells in a row, read outward from the head, are among the grams below, and the state with the three cells on each side of the head is one of the abstract configurations. This page recomputes the set from J's table.");
    this.cert = l4.appendChild(el("p", { "class": "small" }));
    this.cur4 = l4.appendChild(el("div", { "class": "strip" }));
    l4.appendChild(el("div", { "class": "tag" }, "Left grams (read leftward from the head)"));
    this.lg = l4.appendChild(el("div", { "class": "chips" }));
    l4.appendChild(el("div", { "class": "tag" }, "Right grams (read rightward from the head cell)"));
    this.rg = l4.appendChild(el("div", { "class": "chips" }));
    l4.appendChild(el("div", { "class": "tag" }, "Abstract configurations: state, three cells left | head cell and two right"));
    this.sc = l4.appendChild(el("div", { "class": "chips", style: "max-height:16em;overflow:auto" }));
    this.cap4 = l4.appendChild(el("p", { "class": "small" }));
    this.err = m.appendChild(el("p", { "class": "err" }));

    var redraw; root.addEventListener("resize", function () { clearTimeout(redraw); redraw = setTimeout(function () { self.show(); }, 150); });
    this.drawLang();
  };
  Widget.prototype.nextEvent = function (k) {
    var a = this.run.ev[k];
    for (var i = 0; i < a.length; i++) if (a[i] > this.n) return a[i];
    return this.n;
  };
  Widget.prototype.go = function (n) {
    this.n = Math.max(0, Math.min(this.run.N, n));
    try { this.w = this.run.at(this.n); this.show(); } catch (e) { this.err.textContent = e.message; }
  };
  Widget.prototype.play = function (b) {
    var self = this;
    if (this.timer) { clearInterval(this.timer); this.timer = null; b.textContent = "Play"; return; }
    b.textContent = "Pause";
    this.timer = setInterval(function () {
      if (self.n >= self.run.N) { clearInterval(self.timer); self.timer = null; b.textContent = "Play"; return; }
      self.go(self.n + 1);
    }, 120);
  };
  function count(a, n) { var lo = 0, hi = a.length; while (lo < hi) { var mid = (lo + hi) >> 1; if (a[mid] < n) lo = mid + 1; else hi = mid; } return lo; }

  Widget.prototype.show = function () {
    var w = this.w, R = this.run, self = this;
    this.range.max = R.N; this.range.value = this.n;
    var rd = function (k, v) { self.nav.querySelector('[data-r="' + k + '"]').innerHTML = v; };
    rd("n", fmt(w.n)); rd("s", JN[w.js]); rd("nx", fmt(w.x.n)); rd("ny", fmt(w.y.n)); rd("mk", fmt(w.marks));
    rd("nd", fmt(count(R.ev.det, this.n)));
    this.draw1(); this.draw2(); this.draw3(); this.draw4();
  };

  // ---- layer 1
  Widget.prototype.draw1 = function () {
    var w = this.w, D = ctx2d(this.c1), g = D.g, cw = 16, k = Math.floor((D.w - 30) / cw), a = w.jp - (k >> 1);
    var rows = [["X", w.cells(a, a + k - 1, "x"), "ABCDEF"[w.x.s]], ["Y", w.cells(a, a + k - 1, "y"), "ABCDEF"[w.y.s] + "(" + YREN[w.y.s] + ")"]];
    var ink = css("--ink"), zero = css("--cell0"), line = css("--line-strong"), headc = css("--head"), amb = css("--computed");
    g.textAlign = "center";
    rows.forEach(function (row, ri) {
      var y0 = 8 + ri * 38;
      g.fillStyle = css("--fg2"); g.textAlign = "left"; g.fillText(row[0], 0, y0 + 16); g.textAlign = "center";
      for (var i = 0; i < k; i++) {
        var x = 22 + i * cw, v = row[1][i];
        g.fillStyle = v ? ink : zero; g.fillRect(x, y0, cw - 2, 24);
        g.strokeStyle = line; g.strokeRect(x + .5, y0 + .5, cw - 3, 23);
        if (rows[0][1][i] !== rows[1][1][i]) { g.strokeStyle = amb; g.lineWidth = 2; g.strokeRect(x - .5, y0 - .5, cw - 1, 25); g.lineWidth = 1; }
        if (a + i === w.jp) { g.fillStyle = headc; g.fillRect(x, y0 + 25, cw - 2, 4); }
      }
      var hx = 22 + (w.jp - a) * cw;
      g.fillStyle = headc; g.font = "bold 11px " + css("--mono");
      g.fillText(row[2], hx + cw / 2 - 1, y0 + 37 > D.h ? y0 + 16 : y0 + 37);
      g.font = "11px " + css("--mono");
    });
    var dif = 0;
    for (var i = w.lo - 2; i <= w.hi + 2; i++) if (w.x.tape.get(i) !== w.y.tape.get(i)) dif++;
    this.cap1.innerHTML = "X = <code>" + MX + "</code>" + (this.me === "X" ? " (this page)" : "") + ", step " + fmt(w.x.n) + ", state " + "ABCDEF"[w.x.s] +
      ". Y = <code>" + MY + "</code>" + (this.me === "Y" ? " (this page)" : "") + ", step " + fmt(w.y.n) + ", state " + "ABCDEF"[w.y.s] + " (renamed " + YREN[w.y.s] + "). " +
      "Both heads are on the same cell. The tapes differ in " + fmt(dif) + " cell" + (dif === 1 ? "" : "s") + ", all of them 1 on X and 0 on Y. X has made one step more than J (it started one step ahead), Y two more than J for each detour finished so far.";
    // whole tape
    var E = ctx2d(this.c1w), h = E.g, lo = w.lo - 2, hi = w.hi + 2, n = hi - lo + 1, cwid = (E.w - 22) / n;
    h.clearRect(0, 0, E.w, E.h);
    h.fillStyle = css("--fg2"); h.textAlign = "left"; h.fillText("X", 0, 11); h.fillText("Y", 0, 26); h.fillText("≠", 0, 41);
    for (i = lo; i <= hi; i++) {
      var xx = 22 + (i - lo) * cwid, cx = w.x.tape.get(i), cy = w.y.tape.get(i);
      if (cx) { h.fillStyle = ink; h.fillRect(xx, 2, Math.max(cwid, 1), 11); }
      if (cy) { h.fillStyle = ink; h.fillRect(xx, 17, Math.max(cwid, 1), 11); }
      if (cx !== cy) { h.fillStyle = amb; h.fillRect(xx, 32, Math.max(cwid, 1), 11); }
    }
    h.fillStyle = headc; h.fillRect(22 + (w.jp - lo) * cwid, 0, Math.max(cwid, 2), 46);
  };

  // ---- layer 2
  Widget.prototype.draw2 = function () {
    var w = this.w, r = w.j.get(w.jp), html = "<thead><tr><th></th><th>0</th><th>1</th><th>M</th></tr></thead><tbody>";
    for (var s = 0; s < 8; s++) {
      html += "<tr><th>" + JN[s] + "</th>";
      for (var x = 0; x < 3; x++) {
        var u = JT[3 * s + x], cls = [];
        if (!u) cls.push("none");
        if (s === w.js && x === r) cls.push("on");
        html += '<td class="' + cls.join(" ") + '">' + (u ? trTxt(u) : (s === 0 && x === 1 ? "halt" : "&mdash;")) + "</td>";
      }
      html += "</tr>";
    }
    this.jt.innerHTML = html + "</tbody>";
    var D = ctx2d(this.c2), g = D.g, cw = 16, k = Math.floor((D.w - 22) / cw), a = w.jp - (k >> 1), c = w.cells(a, a + k - 1, "j");
    var ink = css("--ink"), zero = css("--cell0"), line = css("--line-strong"), headc = css("--head"), amb = css("--computed");
    g.textAlign = "center"; g.fillStyle = css("--fg2"); g.textAlign = "left"; g.fillText("J", 0, 16); g.textAlign = "center";
    for (var i = 0; i < k; i++) {
      var xx = 22 + i * cw;
      g.fillStyle = c[i] === 2 ? amb : c[i] ? ink : zero; g.fillRect(xx, 4, cw - 2, 22);
      g.strokeStyle = line; g.strokeRect(xx + .5, 4.5, cw - 3, 21);
      if (c[i] === 2) { g.fillStyle = css("--surface"); g.fillText("M", xx + cw / 2 - 1, 19); }
      if (a + i === w.jp) { g.fillStyle = headc; g.fillRect(xx, 28, cw - 2, 4); g.fillText(JN[w.js], xx + cw / 2 - 1, D.h - 1); }
    }
    var u = JT[3 * w.js + r];
    this.cap2.innerHTML = "J is in state " + JN[w.js] + " (X in " + "ABCDEF"[STX[w.js]] + ", Y in " + YREN[STY[w.js]] + " renamed) reading " + SYM[r] +
      (u ? "; its next move is " + trTxt(u) + " (outlined in the table)." : "; J stops here, and so do X and Y.") +
      " Read the marks as 1 and you have X's tape; read them as 0 and you have Y's" + (w.js === 7 ? ", except the cell right of the head, which Y has already set to 1 halfway through its detour" : "") + ".";
    // spacetime
    var S = ctx2d(this.c2s), h = S.g, H = S.h, n0 = Math.max(0, this.n - H + 1), v = this.run.at(n0);
    var lo = w.lo - 1, hi = w.hi + 1, cwid = S.w / (hi - lo + 1);
    h.fillStyle = zero; h.fillRect(0, 0, S.w, S.h);
    for (var y = 0; v.n <= this.n; y++) {
      for (i = Math.max(lo, v.lo - 1); i <= Math.min(hi, v.hi + 1); i++) {
        var cc = v.j.get(i);
        if (cc) { h.fillStyle = cc === 2 ? amb : ink; h.fillRect((i - lo) * cwid, y, Math.max(cwid, 1), 1); }
      }
      h.fillStyle = headc; h.fillRect((v.jp - lo) * cwid, y, Math.max(cwid, 1.5), 1);
      if (v.n === this.n || v.stopped) break;
      v.step();
    }
  };

  // ---- layer 3: the next three steps of J, with X's and Y's own steps
  function strip(t, p, s, names, a, b, markFrom) {
    var o = "";
    for (var i = a; i <= b; i++) {
      var c = t.get(i), cls = [];
      if (markFrom && markFrom.get(i) === 2) cls.push("m");
      if (i === p) cls.push("h");
      o += '<span class="' + cls.join(" ") + '">' + (i === p ? names[s] + "<sub>" + SYM[c] + "</sub>" : SYM[c]) + "</span>";
    }
    return o;
  }
  Widget.prototype.draw3 = function () {
    var v = this.w.clone(), rows = "", a = v.jp - 6, b = v.jp + 4, kinds = [];
    for (var k = 0; k < 3 && !v.stopped; k++) {
      var jbefore = strip(v.j, v.jp, v.js, JN, a, b, v.j), jr = v.j.get(v.jp), js = v.js, xs = [], ys = [], jt = v.j.clone();
      var res = v.step(function (who, mach) {
        var line = strip(mach.tape, mach.p, mach.s, who === "x" ? "ABCDEF" : YREN, a, b, jt);
        var u = mach.t[2 * mach.s + mach.tape.get(mach.p)];
        line += ' <span class="small">' + (who === "x" ? mTxt(u, "ABCDEF") : mTxt(u, YREN)) + "</span>";
        (who === "x" ? xs : ys).push(line);
      });
      if (!res) { rows += "<tr><td colspan=4>J stops: A reads 1, and X and Y both halt.</td></tr>"; break; }
      kinds.push(res.ky);
      rows += "<tr><td><b>" + JN[js] + " reads " + SYM[jr] + "</b><br>" + trTxt(res.u) + "</td><td class=\"strip\">" + jbefore +
        "</td><td class=\"strip\">" + xs.join("<br>") + "</td><td class=\"strip\">" + ys.join("<br>") + "</td></tr>";
    }
    this.sb.innerHTML = '<table class="sb"><thead><tr><th>step of J</th><th>J before</th><th>X (1 step)</th><th>Y (renamed letters)</th></tr></thead><tbody>' + rows + "</tbody></table>";
    var R = this.run, d = count(R.ev.det, this.n), e = count(R.ev.eat, this.n), mk = count(R.ev.made, this.n);
    this.cap3.innerHTML = "Steps of Y for these three steps of J: " + kinds.join(", ") + ". In each strip the head's cell shows the state and the symbol read; amber cells are marks on J's tape at that moment. " +
      "Up to here J has made " + fmt(mk) + " marks (C reading 1), used " + fmt(e) + " directly (E reading a mark: X reads 1, Y reads 0, and both write 1 and go to F) and " + fmt(d) + " by a detour (E reading a plain 1 with a mark to its left: X goes F, clears the mark, goes D; Y goes D, sets the mark's cell to 1, steps left in B onto a 1, comes back in F, clears the cell and goes D, then both go on in E). " +
      "Over the " + fmt(R.N) + " steps loaded, Y made " + fmt(R.ysteps[R.N]) + " steps, " + (R.ysteps[R.N] / Math.max(1, R.N + 1)).toFixed(3) + " per step of X.";
  };

  // ---- layer 4
  Widget.prototype.drawLang = function () {
    var C = this.C, z = C.sizes, R = this.run;
    function chip(g) { return g.replace(/2/g, "M"); }
    this.lg.innerHTML = Object.keys(C.Lg).sort().map(function (g) { return "<span>" + chip(g) + "</span>"; }).join("");
    this.rg.innerHTML = Object.keys(C.Rg).sort().map(function (g) { return "<span>" + chip(g) + "</span>"; }).join("");
    var stops = {}; C.stops.forEach(function (s) { stops[s[2]] = 1; });
    var keys = Object.keys(C.S).sort(function (p, q) { return p < q ? -1 : 1; }), mx = 1;
    keys.forEach(function (k) { mx = Math.max(mx, R.visits[k] || 0); });
    this.sc.innerHTML = keys.map(function (k) {
      var c = k.split("|"), l = c[1].split("").reverse().join(""), vis = R.visits[k] || 0;
      var op = vis ? (0.15 + 0.85 * Math.log(1 + vis) / Math.log(1 + mx)).toFixed(2) : 0;
      return '<span data-k="' + k + '"' + (stops[k] ? ' class="stop"' : "") + ' title="visited ' + fmt(vis) + ' times in the run loaded"' +
        ' style="background:color-mix(in srgb, var(--computed-bg) ' + Math.round(op * 100) + '%, transparent)">' + JN[+c[0]] + " " + chip(l) + "|<b>" + chip(c[2][0]) + "</b>" + chip(c[2].slice(1)) + "</span>";
    }).join("");
    var allStopA1 = C.stops.every(function (s) { return s[0] === 0 && s[1] === 1; }), seen = 0;
    keys.forEach(function (k) { if (R.visits[k]) seen++; });
    this.cert.innerHTML = "<b>Recomputed in your browser:</b> left automaton " + z.lStates + " states and " + z.lEdges + " grams, right automaton " + z.rStates + " states and " + z.rEdges +
      " grams, " + z.S + " abstract configurations (Lean's <code>Cert.lean</code>: 11 and 15, 11 and 20, 134). One more pass over all of them " + (C.closed ? "adds nothing: the set is <b>closed</b>" : "<b>adds something</b>: not closed") +
      ". J has no move in " + C.stops.length + " of them, " + (allStopA1 ? "every one A reading a plain 1, where X and Y both halt (red outline)" : "<b>not all of them A reading 1</b>") + ". " +
      "In the " + fmt(R.N) + " steps loaded, J visited " + seen + " of the " + z.S + " configurations (shading: how often), every step was among them" + (R.outside ? " <b>except " + R.outside + "</b>" : "") +
      ", and the whole tape was in the language at each of the " + fmt(R.full) + " checks (every 1,000 steps).";
  };
  Widget.prototype.draw4 = function () {
    var w = this.w, k = absKey(w), ok = inLanguage(w, this.C), a = w.jp - 3, b = w.jp + 2;
    this.cur4.innerHTML = "This moment: " + strip(w.j, w.jp, w.js, JN, a, b, w.j) + " &rarr; " + (ok ? "in the language" : "<b>not in the language</b>");
    var on = this.sc.querySelector("span.on"); if (on) on.classList.remove("on");
    var cur = this.sc.querySelector('span[data-k="' + k + '"]');
    if (cur) { cur.classList.add("on"); }
    var hasM = 0; Object.keys(this.C.Lg).concat(Object.keys(this.C.Rg)).forEach(function (g) { if (g.indexOf("2") >= 0) hasM++; });
    this.cap4.innerHTML = "The selected configuration is outlined in orange. " + hasM + " of the " + (this.C.sizes.lEdges + this.C.sizes.rEdges) +
      " grams contain a mark, and none has two marks side by side: the language says only where marks can sit near the head, and nothing about the counter, which is why it is so small. " +
      "At the " + fmt(this.run.ev.left.length) + " moments in the loaded run when J is in D at the left end of the tape, there were no marks left " + fmt(this.run.leftClean) + " times, so X's and Y's tapes were equal there (observed; the proof does not need it).";
  };

  function init() {
    var ms = doc.querySelectorAll(".r04w");
    for (var i = 0; i < ms.length; i++) {
      (function (m) {
        try { new Widget(m); } catch (e) { m.innerHTML = '<p class="err">The widget could not start: ' + e.message + "</p>"; }
      })(ms[i]);
    }
  }
  if (doc.readyState === "loading") doc.addEventListener("DOMContentLoaded", init); else init();
})(typeof window !== "undefined" ? window : this);
