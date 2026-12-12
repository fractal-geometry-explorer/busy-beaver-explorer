// The stack reduction of 1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB--- as an executable rule system.
// Transcribed from DeepMind's Lean file M_1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RBHHH.lean
// (google-deepmind/cryptids). Stacks are arrays with the top (the block next to the head) at the END.
//   L: left stack, entries a >= 0, block 1^(a+1) 0 read outward from the head.
//   R: right stack, entries [d, g], block 1^(d+1) 0^(g+1), g in {0,1,2}.
//   U: tokens of the inner transducer, on top of L: Z (written -1) is the cell 0, D a is 1^(a+1) 0.
// A configuration is {m, L, R, U}; m is one of FB CL DB DL BR (stack modes) or BRt DBt (token loop).
(function (root) {
  "use strict";
  const Z = -1;
  // rule id -> [mode, case, raw TM steps, halts?, lean lemma]
  const RULES = {
    FB:      ["FB", "any", 1, 0, "mode_FB_n_n_closed"],
    CL_e:    ["CL", "L empty", 3, 0, "mode_CL_n_n_closed"],
    CL_0:    ["CL", "top 0", 1, 0, "step_CL_zero_to_br0"],
    CL_s:    ["CL", "top a+1", 1, 0, "mode_CL_n_n_closed"],
    DB_e:    ["DB", "L empty", 2, 0, "mode_DB_n_n_closed"],
    DB_0b:   ["DB", "top 0, nothing below", 5, 0, "mode_DB_n_n_closed"],
    DB_00:   ["DB", "top 0, then 0", 4, 0, "mode_DB_n_n_closed"],
    DB_0s:   ["DB", "top 0, then a+1", 4, 0, "mode_DB_n_n_closed"],
    DB_1:    ["DB", "top 1", 7, 0, "mode_DB_n_n_closed"],
    DB_2:    ["DB", "top 2", 6, 0, "mode_DB_n_n_closed"],
    DB_3:    ["DB", "top a+3", 6, 0, "mode_DB_n_n_closed"],
    DL_e:    ["DL", "L empty", 2, 0, "mode_DL_n_n_closed"],
    DL_0:    ["DL", "top 0", 1, 0, "mode_DL_n_n_closed"],
    DL_H:    ["DL", "top a+1: HALT", 1, 1, "mode_DL_n_n_closed"],
    BR_ee:   ["BR", "R empty, L empty", 4, 0, "mode_BR_0_n_closed"],
    BR_e0:   ["BR", "R empty, L top 0", 3, 0, "mode_BR_0_n_closed"],
    BR_es:   ["BR", "R empty, L top a+1", 3, 0, "mode_BR_0_n_closed"],
    BR_10:   ["BR", "R top 1 0", 3, 0, "mode_BR_0_n_closed"],
    BR_100:  ["BR", "R top 1 00", 7, 0, "mode_BR_0_n_closed"],
    BR_1000: ["BR", "R top 1 000", 7, 0, "mode_BR_0_n_closed"],
    BR_1s:   ["BR", "R top 1^(d+2)…", 3, 0, "br0_step_R_succ"],
    Bt_eat:  ["BRt", "R top 1^(d+2)…: eat a 1", 3, 0, "br0_step_R_succ"],
    Bt_10:   ["BRt", "R top 1 0", 4, 0, "br0_step_R_0_0"],
    Bt_100:  ["BRt", "R top 1 00", 7, 0, "br0_step_R_0_1"],
    Bt_1000: ["BRt", "R top 1 000", 7, 0, "br0_step_R_0_2"],
    Bt_eZ:   ["BRt", "R empty, U top Z", 15, 0, "br0_step_nil_Z"],
    Bt_e0:   ["BRt", "R empty, U top D0", 3, 0, "br0_step_nil_D0"],
    Bt_e1:   ["BRt", "R empty, U top D1", 32, 0, "br0_step_nil_D1"],
    Bt_H:    ["BRt", "R empty, U top D(a+2): HALT", 4, 1, "br0_step_nil_Da2"],
    Dt_Zx:   ["DBt", "U = Z alone: exit", 2, 0, "db_exit_Z"],
    Dt_ZZ:   ["DBt", "Z, Z", 3, 0, "db_step_Z_Z"],
    Dt_ZD:   ["DBt", "Z, D a", 3, 0, "db_step_Z_Da"],
    Dt_0Z:   ["DBt", "D0, Z", 13, 0, "db_step_D0_Z"],
    Dt_00:   ["DBt", "D0, D0", 4, 0, "db_step_D0_D0"],
    Dt_01x:  ["DBt", "D0, D1 (end of U)", 18, 0, "db_step_D0_D1_nil"],
    Dt_01Z:  ["DBt", "D0, D1, Z", 19, 0, "db_step_D0_D1_Z"],
    Dt_01D:  ["DBt", "D0, D1, D a", 19, 0, "db_step_D0_D1_Da"],
    Dt_0H:   ["DBt", "D0, D(a+2): HALT", 5, 1, "db_step_D0_Da2"],
    Dt_1:    ["DBt", "D1", 15, 0, "db_step_D1"],
    Dt_2:    ["DBt", "D2", 6, 0, "db_step_D2"],
    Dt_3:    ["DBt", "D3", 19, 0, "db_step_D3"],
    Dt_H:    ["DBt", "D(a+4): HALT", 7, 1, "db_step_Da4"],
  };
  const top = (S) => S[S.length - 1];
  function bump(S) { if (S.length === 0) S.push(0); else S[S.length - 1]++; }      // left stack bump
  function bumpR(R) { if (R.length === 0) R.push([0, 0]); else top(R)[0]++; }
  // Normalise: a token configuration whose U holds no Z is a stack configuration.
  function norm(c) {
    if ((c.m === "BRt" || c.m === "DBt") && c.U.indexOf(Z) < 0) {
      for (let i = 0; i < c.U.length; i++) c.L.push(c.U[i]);
      c.U = [];
      c.m = c.m === "BRt" ? "BR" : "DB";
    }
    return c;
  }
  // One rule. Mutates c and returns the rule id (c.m === "HALT" after a halting rule).
  function step(c) {
    const L = c.L, R = c.R, U = c.U;
    let id;
    switch (c.m) {
      case "FB": c.m = "BR"; id = "FB"; break;
      case "CL":
        if (!L.length) { L.push(0); bumpR(R); id = "CL_e"; break; }
        if (top(L) === 0) { L.pop(); c.U = [Z]; c.m = "BRt"; id = "CL_0"; break; }
        L[L.length - 1]--; c.m = "BR"; id = "CL_s"; break;
      case "DB": {
        if (!L.length) { L.push(0); c.m = "FB"; id = "DB_e"; break; }
        const a = top(L);
        if (a === 0) {
          if (L.length === 1) { L[0] = 0; R.push([0, 1]); c.m = "CL"; id = "DB_0b"; break; }
          const a2 = L[L.length - 2];
          L.pop(); L.pop(); R.push([0, 2]);
          if (a2 === 0) { c.m = "DB"; id = "DB_00"; }
          else { L.push(a2 - 1); c.m = "DL"; id = "DB_0s"; }
          break;
        }
        L.pop();
        if (a === 1) { bump(L); R.push([1, 0]); c.m = "CL"; id = "DB_1"; break; }
        R.push([0, 0], [0, 0]);
        if (a === 2) { c.m = "DB"; id = "DB_2"; break; }
        L.push(a - 3); c.m = "DL"; id = "DB_3"; break;
      }
      case "DL":
        if (!L.length) { L.push(0); c.m = "FB"; id = "DL_e"; break; }
        if (top(L) === 0) { L.pop(); bumpR(R); c.m = "FB"; id = "DL_0"; break; }
        c.m = "HALT"; id = "DL_H"; break;
      case "BR": {
        if (!R.length) {
          if (!L.length) { L.push(0); R.push([1, 0]); c.m = "CL"; id = "BR_ee"; break; }
          const a = L.pop();
          R.push([0, 0], [0, 0]);
          if (a === 0) { c.m = "DB"; id = "BR_e0"; } else { L.push(a - 1); c.m = "DL"; id = "BR_es"; }
          break;
        }
        const [d, g] = top(R);
        if (d === 0) {
          R.pop();
          if (g === 0) { L.push(0); c.m = "FB"; id = "BR_10"; }
          else if (g === 1) { bumpR(R); R.push([0, 0]); c.m = "DB"; id = "BR_100"; }
          else { R.push([0, 0], [0, 0]); c.m = "DB"; id = "BR_1000"; }
          break;
        }
        top(R)[0]--; c.U = [Z]; c.m = "BRt"; id = "BR_1s"; break;
      }
      case "BRt": {
        if (R.length) {
          const [d, g] = top(R);
          if (d > 0) { top(R)[0]--; U.push(Z); id = "Bt_eat"; break; }
          R.pop();
          if (g === 0) { U.push(0); id = "Bt_10"; break; }
          if (g === 1) { bumpR(R); R.push([0, 0]); c.m = "DBt"; id = "Bt_100"; break; }
          R.push([0, 0], [0, 0]); c.m = "DBt"; id = "Bt_1000"; break;
        }
        const t = top(U);
        if (t === Z) { R.push([0, 0], [0, 0]); c.m = "DBt"; id = "Bt_eZ"; break; }
        if (t === 0) { U.pop(); R.push([0, 0], [0, 0]); c.m = "DBt"; id = "Bt_e0"; break; }
        if (t === 1) { U.pop(); R.push([0, 0], [1, 0], [0, 0]); c.m = "DBt"; id = "Bt_e1"; break; }
        c.m = "HALT"; id = "Bt_H"; break;
      }
      case "DBt": {
        const t1 = U.pop();
        if (t1 === Z) {
          if (!U.length) { bump(L); c.m = "FB"; id = "Dt_Zx"; break; }
          const t2 = U.pop();
          U.push(t2 === Z ? 0 : t2 + 1); c.m = "BRt"; id = t2 === Z ? "Dt_ZZ" : "Dt_ZD"; break;
        }
        if (t1 === 0) {
          const t2 = U.pop();
          if (t2 === Z) { bumpR(R); R.push([0, 0]); id = "Dt_0Z"; break; }
          if (t2 === 0) { R.push([0, 2]); id = "Dt_00"; break; }
          if (t2 === 1) {
            R.push([0, 0], [0, 0]);
            if (!U.length) { bump(L); c.m = "FB"; id = "Dt_01x"; break; }
            const t3 = U.pop();
            U.push(t3 === Z ? 0 : t3 + 1); c.m = "BRt"; id = t3 === Z ? "Dt_01Z" : "Dt_01D"; break;
          }
          U.push(t2, t1); c.m = "HALT"; id = "Dt_0H"; break;
        }
        if (t1 === 1) { U.push(Z, 0); c.m = "BRt"; id = "Dt_1"; break; }
        if (t1 === 2) { R.push([0, 0], [0, 0]); id = "Dt_2"; break; }
        if (t1 === 3) { U.push(Z, 0, 0); c.m = "BRt"; id = "Dt_3"; break; }
        U.push(t1); c.m = "HALT"; id = "Dt_H"; break;
      }
      default: throw new Error("no rule from " + c.m);
    }
    if (c.m !== "HALT") norm(c);
    return id;
  }
  // The configuration the Lean proof reaches from blank tape after 51 steps (init_reaches_stack_system).
  function start() { return { m: "DB", L: [], R: [[0, 0], [0, 0], [0, 0], [1, 0], [0, 0]], U: [], t: 51 }; }
  function clone(c) { return { m: c.m, L: c.L.slice(), R: c.R.map((x) => x.slice()), U: c.U.slice(), t: c.t }; }
  // Bits of each side, read outward from the head (index 0 = next to the head).
  function leftBits(c) {
    const out = [];
    const push = (a) => { for (let i = 0; i <= a; i++) out.push(1); out.push(0); };
    for (let i = c.U.length - 1; i >= 0; i--) { if (c.U[i] === Z) out.push(0); else push(c.U[i]); }
    for (let i = c.L.length - 1; i >= 0; i--) push(c.L[i]);
    return out;
  }
  function rightBits(c) {
    const out = [];
    for (let i = c.R.length - 1; i >= 0; i--) {
      const [d, g] = c.R[i];
      for (let k = 0; k <= d; k++) out.push(1);
      for (let k = 0; k <= g; k++) out.push(0);
    }
    return out;
  }
  // The raw TM configuration a stack configuration stands for: state, head bit, left/right bits outward.
  const STATE = { FB: "F", CL: "C", DB: "D", DL: "D", BR: "B", BRt: "B", DBt: "D" };
  function rawOf(c) {
    let l = leftBits(c), r = rightBits(c), h = 0;
    if (c.m === "CL" || c.m === "DL") { h = l.length ? l[0] : 0; l = l.slice(1); }      // head on top of L
    else if (c.m === "BR" || c.m === "BRt") { h = r.length ? r[0] : 0; r = r.slice(1); l = [0].concat(l); }
    const trim = (x) => { let n = x.length; while (n && !x[n - 1]) n--; return x.slice(0, n); };
    return { q: STATE[c.m], h: h, l: trim(l), r: trim(r) };
  }
  // The termination measure of the token loop (zTotal, countW1, chargesU), as in the Lean file.
  function measure(c) {
    let zU = 0, numD = 0;
    const charges = [];
    // U is stored top-at-end; the Lean list has the top first. chargesU (t :: U) = chargesU U ++ ...
    for (let i = 0; i < c.U.length; i++) {
      const t = c.U[i];
      if (t === Z) { zU += 1; charges.push(2 * numD); }
      else { zU += t; for (let k = 0; k < t; k++) charges.push(2 * numD + 1); numD++; }
    }
    let zR = 0, w1 = 0;
    for (const [d, g] of c.R) { zR += d + (g === 1 ? 1 : 0); w1 += g === 1 ? 1 : 0; }
    return { z: zU + zR, w: w1, ch: charges };
  }
  // ChargeLt s1 s2 (prefix decrement, or s2 is a proper prefix of s1)
  function chargeLt(s1, s2) {
    for (let i = 0; ; i++) {
      if (i >= s2.length) return i < s1.length;
      if (i >= s1.length) return false;
      if (s1[i] !== s2[i]) return s1[i] < s2[i];
    }
  }
  function measureLt(a, b) {
    if (a.z !== b.z) return a.z < b.z;
    if (a.w !== b.w) return a.w < b.w;
    return chargeLt(a.ch, b.ch);
  }
  // A bare simulator of the machine, for checking.
  const TM = { A: [[1, 1, "B"], [1, -1, "D"]], B: [[1, -1, "C"], [0, 1, "D"]], C: [[0, -1, "A"], [0, 1, "B"]],
    D: [[0, -1, "E"], [1, -1, "F"]], E: [[1, 1, "F"], [0, -1, "C"]], F: [[0, 1, "B"], null] };
  function Raw() { this.tape = new Map(); this.h = 0; this.q = "A"; this.t = 0; this.lo = 0; this.hi = 0; }
  Raw.prototype.step = function () {
    const s = this.tape.get(this.h) || 0, tr = TM[this.q][s];
    if (!tr) return false;
    this.tape.set(this.h, tr[0]); this.h += tr[1]; this.q = tr[2]; this.t++;
    if (this.h < this.lo) this.lo = this.h; if (this.h > this.hi) this.hi = this.h;
    return true;
  };
  Raw.prototype.view = function () {
    const l = [], r = [];
    for (let i = this.h - 1; i >= this.lo; i--) l.push(this.tape.get(i) || 0);
    for (let i = this.h + 1; i <= this.hi; i++) r.push(this.tape.get(i) || 0);
    const trim = (x) => { let n = x.length; while (n && !x[n - 1]) n--; return x.slice(0, n); };
    return { q: this.q, h: this.tape.get(this.h) || 0, l: trim(l), r: trim(r) };
  };
  function sameRaw(a, b) {
    return a.q === b.q && a.h === b.h && a.l.join("") === b.l.join("") && a.r.join("") === b.r.join("");
  }
  root.SR = { Z, RULES, step, start, clone, norm, rawOf, leftBits, rightBits, measure, measureLt, chargeLt, Raw, sameRaw };
})(typeof window !== "undefined" ? window : globalThis);
