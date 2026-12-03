"""Lean proofs of the rules that `rleaccel_rec.py` proves.

`RecSim(..., record=True)` keeps the symbolic replay of every rule it proves.  This module turns each replay into two
Lean theorems about the machine (the definition written by `bbtools.leangen`; lemmas in `tools/lean/TM/MacroRules.lean`):

* `r<i>_cycle`: one cycle.  The rule's window (the W runs of blocks on each side of the head, the head's state, its
  direction and, on the back-symbol machine, the w blocks it carries behind it) is a configuration `r<i>_win x0 .. L R` whose
  varying run lengths are the arguments `x_v` and whose tape beyond the window is any `L`, `R`.  For all `n_v`, from
  `x_v = n_v + min_v` the machine reaches `x_v = n_v + min_v + delta_v` in `t` steps, with `D * t + N- = N+`
  (`N+`, `N-` the polynomial step count of the rule times `D`, split by the signs of its coefficients).  The proof is
  the replay itself: runs of macro steps are `rfl` segments, a chain step (a run crossed in one macro step) is
  `TM.cross_r`/`TM.cross_ml` with the one-block run proved by `rfl`, and an earlier rule used inside the cycle (a
  level-2+ rule) is that rule's `_iter` theorem.
* `r<i>_iter`: the cycle `k` times, for every `k`, by induction on `k`, with the step count summed in closed form
  (`grind` checks the algebra).  A shrinking length `x_v` (delta_v < 0) starts at `n_v + min_v + delta_v + |delta_v| k`
  and ends at `n_v + min_v + delta_v`, the others move by `k delta_v`.

* An affine (multiplying) rule (`rleaccel_rec`'s x_v -> sum_u M[v][u] x_u + b_v): `r<i>_cycle` as above, with the end
  lengths that linear combination; for `k` cycles, `r<i>_pow` and `r<i>_time` (the lengths above the minimums and the
  steps after `k` cycles, defined by recursion on `k`) and `r<i>_iter` (proved by induction on `k`; a counter
  x -> x - c needs c * k <= n).  A later rule whose proof uses an affine rule is not written yet.

The back window may be wider than one block (`K` like 6b2): the carried blocks are written behind the head, nearest
first.  So a rule, and every application of it to any lengths, is a theorem: Lean is the judge, the Python only writes the
proof.  What is not covered: the concrete run that finds the rules (which configuration the run is in when it applies
one) stays trusted computation.

usage: python3 -m bbtools.rleaccel_lean MACHINE K MACRO_STEPS OUTDIR [NS]
       writes OUTDIR/Machine.lean and OUTDIR/Rules.lean (K as for rleaccel_rec, e.g. 2b; NS the namespace)
"""
import math
import os
import sys
from fractions import Fraction
from math import lcm

try:
    from .rleaccel import INF, Lin
    from .rleaccel_rec import RecSim, Poly, sum_over_cycles
except ImportError:
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from rleaccel import INF, Lin  # noqa: E402
    from rleaccel_rec import RecSim, Poly, sum_over_cycles  # noqa: E402

STATES = "ABCDEFGHIJ"
MAX_SEG = 60            # machine steps per `rfl` segment
B = {0: "false", 1: "true"}


class LeanFail(Exception):
    pass


def word(cells):
    return "[" + ", ".join(B[c] for c in cells) + "]"


def poly_split(P, D=None):
    """(D, pos, neg): D * P = pos - neg, pos and neg Lean texts of polynomials with nonnegative integer coefficients
    (variable id v is n<v>, id -2 is k)."""
    if D is None:
        D = 1
        for c in P.t.values():
            D = lcm(D, Fraction(c).denominator)
    pos, neg = [], []
    for key, c in sorted(P.t.items(), key=lambda kc: (-len(kc[0]), kc[0])):
        c = c * D
        assert c.denominator == 1
        c = int(c)
        if c == 0:
            continue
        mono = " * ".join(("k" if v == -2 else f"n{v}") for v in key)
        a = abs(c)
        term = (f"{a} * {mono}" if a != 1 else mono) if mono else str(a)
        (pos if c > 0 else neg).append(term)
    return D, " + ".join(pos) or "0", " + ".join(neg) or "0"


def count_eq(D, pos, neg, t):
    lhs = t if D == 1 else f"{D} * {t}"
    if neg != "0":
        lhs = f"{lhs} + ({neg})"
    return f"{lhs} = {pos}"


class Writer:
    """Lean text for the rules of a recorded `RecSim` run."""

    def __init__(self, sim):
        if not sim.record:
            raise ValueError("run RecSim with record=True")
        self.sim = sim
        self.k = sim.k
        self.back = sim.back
        self.W = sim.W
        self.index = {}         # id(rule) -> its number, for rules whose Lean proof was written
        self.failed = {}        # number -> reason
        self.blocks = {}        # one-block lemmas already written: key -> name
        self.out = []

    # ---------------------------------------------------------------- terms
    def bits(self, sym):
        k = self.k
        return [(sym >> (k - 1 - i)) & 1 for i in range(k)]

    def split(self, qc):
        """(state, carried blocks nearest the head first), or (state, None) without a back window."""
        if self.back:
            k, w = self.k, self.back
            return qc >> (w * k), tuple((qc >> (i * k)) & ((1 << k) - 1) for i in range(w))
        return qc, None

    def carried(self, b, d):
        """The carried blocks as cells, nearest the head first: behind the head, on the left when it moves right."""
        cells = [c for blk in b for c in (self.bits(blk)[::-1] if d == 1 else self.bits(blk))]
        return word(cells)

    def cnt(self, c, mins):
        """A run length: int, or rleaccel Lin over the cycle's x_v, written in the n_v (x_v = n_v + mins[v])."""
        if isinstance(c, int):
            if c < 0:
                raise LeanFail("negative count")
            return str(c)
        const = c.c
        parts = []
        for v in sorted(c.a):
            a = c.a[v]
            if a < 0:
                raise LeanFail("negative coefficient")
            const += a * mins[v]
            parts.append(f"n{v}" if a == 1 else f"{a} * n{v}")
        if const < 0:
            raise LeanFail("negative constant")
        if const or not parts:
            parts.append(str(const))
        return " + ".join(parts)

    def side(self, runs, right, ctx, mins, zero_top=False):
        """The tape of one side, nearest cell first: runs bottom..top as in the simulator."""
        if runs and runs[0][1] == INF:
            acc, runs = "blank", runs[1:]
            if zero_top and not runs:
                acc = f"app {word([0] * self.k)} blank"
        else:
            acc = ctx
        for s, c in runs:
            if c == INF:
                raise LeanFail("INF above the bottom")
            b = self.bits(s)
            acc = f"rep ({self.cnt(c, mins)}) {word(b if right else b[::-1])} ({acc})"
        return acc

    def cfg(self, snap, mins, Lc="L", Rc="R", zero=None):
        q, d, L, R = snap
        q, b = self.split(q)
        Lt = self.side(L, False, Lc, mins, zero == 0)
        Rt = self.side(R, True, Rc, mins, zero == 1)
        if b is not None:
            if d == 1:
                Lt = f"app {self.carried(b, d)} ({Lt})"
            else:
                Rt = f"app {self.carried(b, d)} ({Rt})"
        if d == 1:
            return f"(⟨{Lt}, {Rt}, St.{STATES[q]}⟩ : Config)"
        return f"(lcfg ({Lt}) ({Rt}) St.{STATES[q]} : Config)"

    # ---------------------------------------------------------------- one rule
    def win_def(self, i, start):
        q, d, L, R = start
        nv = 0
        Lw, Rw = [], []
        for src, dst in ((L, Lw), (R, Rw)):
            for s, c in src:
                if isinstance(c, Lin):
                    dst.append([s, f"x{nv}"])
                    nv += 1
                else:
                    dst.append([s, c])
        # write with the counts as names: reuse `side` through a tiny shim
        def side(runs, right, ctx):
            if runs and runs[0][1] == INF:
                acc, runs = "blank", runs[1:]
            else:
                acc = ctx
            for s, c in runs:
                b = self.bits(s)
                acc = f"rep {c} {word(b if right else b[::-1])} ({acc})"
            return acc
        qq, b = self.split(q)
        Lt, Rt = side(Lw, False, "L"), side(Rw, True, "R")
        if b is not None:
            if d == 1:
                Lt = f"app {self.carried(b, d)} ({Lt})"
            else:
                Rt = f"app {self.carried(b, d)} ({Rt})"
        body = f"⟨{Lt}, {Rt}, St.{STATES[qq]}⟩" if d == 1 else f"lcfg ({Lt}) ({Rt}) St.{STATES[qq]}"
        args = " ".join(f"x{v}" for v in range(nv))
        return nv, (f"/-- The window of rule {i}. -/\n"
                    f"def r{i}_win{(' (' + args + ' : Nat)') if nv else ''} (L R : Tape) : Config :=\n  {body}\n")

    def win(self, i, counts, Lc="L", Rc="R"):
        return f"r{i}_win {' '.join('(' + c + ')' for c in counts)} ({Lc}) ({Rc})".replace("  ", " ")

    def block_lemma(self, q, b, sym, d, ns, st):
        """name of `∀ L R, steps st (one block crossed) = some ...` (a chain step's one copy), written once."""
        key = (q, b, sym, d, ns)
        if key in self.blocks:
            return self.blocks[key]
        name = f"blk{len(self.blocks)}"
        self.blocks[key] = name
        S = STATES[q]
        if d == 1:
            u = self.carried(b, d) if b is not None else "[]"
            w, v = word(self.bits(sym)), word(self.bits(ns)[::-1])
            txt = (f"theorem {name} : ∀ L R : Tape, steps {st} (⟨app {u} L, app {w} R, St.{S}⟩ : Config) =\n"
                   f"    some ⟨app {u} (app {v} L), R, St.{S}⟩ := fun _ _ => rfl\n")
        else:
            u = self.carried(b, d) if b is not None else "[]"
            w, v = word(self.bits(sym)[::-1]), word(self.bits(ns))
            txt = (f"theorem {name} : ∀ L R : Tape, steps {st} (lcfg (app {w} L) (app {u} R) St.{S} : Config) =\n"
                   f"    some (lcfg L (app {u} (app {v} R)) St.{S}) := fun _ _ => rfl\n")
        self.out.append(txt)
        return name

    def rule(self, i, proof):
        rule, start, events, end = proof
        spec, consts, mins, deltas, P, home, level = rule[:7]
        aff = rule[8] if len(rule) > 8 else None
        nv = len(mins)
        rows = aff[0] if aff is not None else [{v: 1} for v in range(nv)]
        for v in range(nv):
            if sum(a * mins[u] for u, a in rows[v].items()) + deltas[v] < 0:
                raise LeanFail("a length below 0")
        nvw, wdef = self.win_def(i, start)
        assert nvw == nv
        n = [f"n{v}" for v in range(nv)]
        lines = []
        hs, counts = [], []
        gs = []                 # the steps facts of earlier rules' `_iter` theorems
        uses_iter = False

        def snap_after(j):
            return events[j + 1][1] if j + 1 < len(events) else end

        seg = None      # (start snap, steps, side whose blank tape is read first: written as a blank block)
        zw = word([0] * self.k)

        def close_seg(endsnap, zero=None):
            nonlocal seg
            a, s, z0 = seg
            h = f"h{len(hs)}"
            A = self.cfg(a, mins)
            Bt = self.cfg(endsnap, mins)
            if zero is None and z0 is None:
                lines.append(f"  have {h} : steps {s} {A} = some {Bt} := rfl")
            else:
                Az = self.cfg(a, mins, zero=z0)
                Bz = self.cfg(endsnap, mins, zero=zero)
                fa = f"(by rw [app_zeros_blank {zw} (by decide)])" if z0 is not None else "rfl"
                fb = f"(by rw [app_zeros_blank {zw} (by decide)])" if zero is not None else "rfl"
                lines.append(f"  have {h} : steps {s} {A} = some {Bt} :=")
                lines.append(f"    steps_bridge trans (show steps {s} {Az} = some {Bz} from rfl) rfl")
                lines.append(f"      {fa} {fb}")
            hs.append(h)
            counts.append(str(s))
            seg = None

        for j, ev in enumerate(events):
            kind, before = ev[0], ev[1]
            q, d, L, R = before
            if kind == "basic":
                _, _, ns, nq, nd, st = ev
                rd = R if d == 1 else L
                reads_blank = rd[-1][1] == INF
                if seg is not None and (seg[1] + st > MAX_SEG or reads_blank):
                    close_seg(before)
                if seg is None:
                    seg = (before, 0, (1 if d == 1 else 0) if reads_blank else None)
                seg = (seg[0], seg[1] + st, seg[2])
                # pushing a blank block onto blank tape: the tape is still `blank`, but not by `rfl`
                tgt_side = (0 if d == 1 else 1) if nd == d else (1 if d == 1 else 0)
                tgt = L if tgt_side == 0 else R
                if tgt is rd and isinstance(rd[-1][1], int) and rd[-1][1] == 1:
                    tgt = tgt[:-1]          # the run read is used up first
                if ns == 0 and len(tgt) == 1 and tgt[0][1] == INF:
                    close_seg(snap_after(j), zero=tgt_side)
                continue
            if seg is not None:
                close_seg(before)
            h = f"h{len(hs)}"
            after = snap_after(j)
            if kind == "chain":
                _, _, ns, st = ev
                qq, b = self.split(q)
                stack, other = (R, L) if d == 1 else (L, R)
                sym, c = stack[-1]
                blk = self.block_lemma(qq, b, sym, d, ns, st)
                cs = self.cnt(c, mins)
                if d == 1:
                    Lrest, Rrest = self.side(L, False, "L", mins), self.side(R[:-1], True, "R", mins)
                    lem = f"cross_r trans {blk} ({cs}) ({Lrest}) ({Rrest})"
                else:
                    Lrest, Rrest = self.side(L[:-1], False, "L", mins), self.side(R, True, "R", mins)
                    lem = f"cross_ml trans {blk} ({cs}) ({Lrest}) ({Rrest})"
                v = self.bits(ns)
                vw = word(v[::-1] if d == 1 else v)
                o = other[-1] if other else None
                if o is not None and o[0] == ns and o[1] == INF:
                    fix = f"(by rw [rep_allzero_blank ({cs}) {vw} (by decide)] <;> rfl)"
                elif o is not None and o[0] == ns:
                    side_o = other[:-1]
                    rest = self.side(side_o, d != 1, "R" if d != 1 else "L", mins)
                    after_o = (after[2] if d == 1 else after[3])[len(other) - 1][1]
                    fix = (f"(by rw [← rep_add ({cs}) ({self.cnt(o[1], mins)}) {vw} ({rest}), "
                           f"show {cs} + ({self.cnt(o[1], mins)}) = {self.cnt(after_o, mins)} by omega] <;> rfl)")
                else:
                    fix = "rfl"
                lines.append(f"  have {h} : steps (({cs}) * {st}) {self.cfg(before, mins)} = some {self.cfg(after, mins)} :=")
                lines.append(f"    steps_bridge trans ({lem}) rfl rfl {fix}")
                hs.append(h)
                counts.append(f"({cs}) * {st}")
                continue
            # an earlier rule, k times
            _, _, r, xs, kk = ev
            ri = self.index.get(id(r))
            if ri is None:
                raise LeanFail("uses a rule without a Lean proof")
            if len(r) > 8 and r[8] is not None:
                raise LeanFail("uses an affine rule")
            uses_iter = True
            rspec, rconsts, rmins, rdeltas = r[0], r[1], r[2], r[3]
            W = self.W
            Lw, Rw = L[-W:], R[-W:]
            Lrest = self.side(L[:-W], False, "L", mins) if len(L) > W else "L"
            Rrest = self.side(R[:-W], True, "R", mins) if len(R) > W else "R"
            if isinstance(kk, int):
                K = str(kk)
                nargs = []
                for v, x in enumerate(xs):
                    dl = rdeltas[v]
                    nn = x - rmins[v] + (-dl if dl < 0 else 0) - (-dl * kk if dl < 0 else 0)
                    if nn < 0:
                        raise LeanFail("negative argument")
                    nargs.append(str(nn))
            else:
                K = self.cnt(kk, mins)
                nargs = []
                for v, x in enumerate(xs):
                    if rdeltas[v] < 0:
                        nargs.append("0")
                    else:
                        nargs.append(self.cnt(x.add(-rmins[v]) if isinstance(x, Lin) else x - rmins[v], mins))
            # the inner window's counts before and after, as the replay has them
            def wcounts(snap):
                _, _, Ls, Rs = snap
                out = []
                for side_runs, sp in ((Ls[-W:], rspec[0]), (Rs[-W:], rspec[1])):
                    for (s, c), v in zip(side_runs, sp):
                        if v is not None:
                            out.append(self.cnt(c, mins))
                return out
            t = f"t{len(hs)}"
            gs.append(f"g{len(hs)}")
            lines.append(f"  obtain ⟨{t}, e{len(hs)}, g{len(hs)}⟩ := r{ri}_iter ({K}) {' '.join('(' + a + ')' for a in nargs)} ({Lrest}) ({Rrest})")
            lines.append(f"  have {h} : steps {t} {self.cfg(before, mins)} = some {self.cfg(after, mins)} :=")
            lines.append(f"    steps_bridge trans g{len(hs)} rfl")
            lines.append(f"      (by show _ = {self.win(ri, wcounts(before), Lrest, Rrest)}; congr 1 <;> omega)")
            lines.append(f"      (by show _ = {self.win(ri, wcounts(after), Lrest, Rrest)}; congr 1 <;> omega)")
            hs.append(h)
            counts.append(t)
        if seg is not None:
            close_seg(end)
        if not hs:
            raise LeanFail("empty cycle")
        # the step count
        sub = {v: Poly({(v,): Fraction(1)}) + Poly({(): Fraction(mins[v])}) for v in range(nv)}
        Pn = P.subst(sub)
        D, pos, neg = poly_split(Pn)
        total = counts[-1]
        for c in reversed(counts[:-1]):
            total = f"{c} + ({total})"
        chain = hs[-1]
        for h in reversed(hs[:-1]):
            chain = f"steps_seq trans {h} ({chain})"
        startc = [f"n{v} + {mins[v]}" for v in range(nv)]
        endc = [self.cnt(Lin(deltas[v], dict(rows[v])), mins) for v in range(nv)]
        binders = f" ({' '.join(n)} : Nat)" if nv else ""
        out = [wdef]
        out.append(f"/-- Rule {i} (level {level}), one cycle: deltas {deltas}, minimums {mins}. -/")
        out.append(f"theorem r{i}_cycle{binders} (L R : Tape) :")
        out.append(f"    ∃ t, {count_eq(D, pos, neg, 't')} ∧")
        out.append(f"      steps t ({self.win(i, startc)}) = some ({self.win(i, endc)}) := by")
        out += lines
        arith = "grind" if uses_iter or D != 1 or Pn.deg() > 1 else "omega"
        # the step facts are cleared first: omega and grind scan every hypothesis, and whnf of the long `steps`
        # equations of a wide window took minutes (K = 6, two blocks behind)
        clr = " ".join(hs + gs)
        out.append(f"  exact ⟨{total}, by clear {clr}; {arith}, {chain}⟩")
        out.append("")
        if aff is None:
            out.append(self.iter_thm(i, nv, mins, deltas, P, level))
        else:
            out.append(self.aff_iter_thm(i, nv, mins, rows, deltas, D, pos, neg, level))
        return "\n".join(out) + "\n"

    def aff_iter_thm(self, i, nv, mins, rows, b, D, pos, neg, level):
        """`k` cycles of an affine rule: the lengths after k cycles and the steps are Lean functions defined by
        recursion on k (`r<i>_pow`, `r<i>_time`), and the theorem is proved by induction on k.  A counter
        (x -> x - c) needs c * k <= n, so that every cycle starts at or above the minimum."""
        n = [f"n{v}" for v in range(nv)]
        nb = " ".join(n)
        nxt = []                # one cycle on the n_v (x_v = n_v + min_v)
        counters = []
        for v in range(nv):
            const = sum(a * mins[u] for u, a in rows[v].items()) + b[v] - mins[v]
            parts = [(f"n{u}" if a == 1 else f"{a} * n{u}") for u, a in sorted(rows[v].items())]
            if const < 0:
                if rows[v] != {v: 1}:
                    raise LeanFail("affine row below its minimum")
                counters.append((v, -const))
                nxt.append(f"n{v} - {-const}")
            else:
                if const:
                    parts.append(str(const))
                nxt.append(" + ".join(parts) or "0")
        tup = "Nat" if nv == 1 else " × ".join(["Nat"] * nv)

        def proj(e, v):
            if nv == 1:
                return e
            return f"({e})" + ".2" * v + (".1" if v < nv - 1 else "")
        args = " ".join(f"({e})" for e in nxt)
        val = n[0] if nv == 1 else "(" + ", ".join(n) + ")"
        under = ", ".join("_" for _ in range(nv))
        nbc = ", ".join(n)
        steps1 = f"({pos} - ({neg})) / {D}" if neg != "0" else (f"({pos}) / {D}" if D != 1 else f"({pos})")
        L = [f"/-- Rule {i} (affine): the lengths (above the minimums) after `k` cycles. -/",
             f"def r{i}_pow : Nat → {' → '.join(['Nat'] * nv)} → {tup}",
             f"  | 0, {nbc} => {val}",
             f"  | k + 1, {nbc} => r{i}_pow k {args}",
             "",
             f"/-- Rule {i} (affine): the steps of `k` cycles. -/",
             f"def r{i}_time : Nat → {' → '.join(['Nat'] * nv)} → Nat",
             f"  | 0, {under} => 0",
             f"  | k + 1, {nbc} => {steps1} + r{i}_time k {args}",
             ""]
        hyps = "".join(f" (hc{v} : {c} * k ≤ n{v})" for v, c in counters)
        startw = self.win(i, [f"n{v} + {mins[v]}" for v in range(nv)])
        endw = self.win(i, [f"{proj(f'r{i}_pow k {nb}', v)} + {mins[v]}" for v in range(nv)])
        L.append(f"/-- Rule {i} (level {level}, affine), `k` cycles. -/")
        L.append(f"theorem r{i}_iter (k {nb} : Nat){hyps} (L R : Tape) :")
        L.append(f"    ∃ t, t = r{i}_time k {nb} ∧ steps t ({startw}) = some ({endw}) := by")
        L.append(f"  induction k generalizing {nb} with")
        L.append(f"  | zero => exact ⟨0, rfl, steps_bridge trans (steps_zero trans ({startw})) rfl rfl rfl⟩")
        L.append(f"  | succ k ih =>")
        L.append(f"    obtain ⟨t1, e1, h1⟩ := r{i}_cycle {nb} L R")
        ihh = " ".join(f"(by omega)" for _ in counters)
        L.append(f"    obtain ⟨t2, e2, h2⟩ := ih {args}{(' ' + ihh) if ihh else ''}")
        midw = self.win(i, [f"{e} + {mins[v]}" for v, e in enumerate(nxt)])
        L.append(f"    have h1' : steps t1 ({startw}) = some ({midw}) :=")
        L.append(f"      steps_bridge trans h1 rfl rfl (by congr 1 <;> omega)")
        L.append(f"    exact ⟨t1 + t2, by clear h1 h1' h2 ih; simp only [r{i}_time]; omega,")
        L.append(f"      steps_bridge trans (steps_seq trans h1' h2) rfl rfl rfl⟩")
        return "\n".join(L) + "\n"

    def iter_thm(self, i, nv, mins, deltas, P, level):
        KV = -2
        kp = Poly({(KV,): Fraction(1)})
        start = {}
        for v in range(nv):
            nvp = Poly({(v,): Fraction(1)})
            if deltas[v] < 0:
                start[v] = nvp + Poly({(): Fraction(mins[v] + deltas[v])}) + kp * (-deltas[v])
            else:
                start[v] = nvp + Poly({(): Fraction(mins[v])})
        S = sum_over_cycles(P, start, deltas, kp)
        D, pos, neg = poly_split(S)
        n = [f"n{v}" for v in range(nv)]

        def c_start(kexpr):
            out = []
            for v in range(nv):
                if deltas[v] < 0:
                    out.append(f"n{v} + {mins[v] + deltas[v]} + {-deltas[v]} * {kexpr}")
                else:
                    out.append(f"n{v} + {mins[v]}")
            return out

        def c_end(kexpr, nn=None):
            nn = nn or n
            out = []
            for v in range(nv):
                if deltas[v] < 0:
                    out.append(f"{nn[v]} + {mins[v] + deltas[v]}")
                elif deltas[v] > 0:
                    out.append(f"{nn[v]} + {mins[v]} + {deltas[v]} * {kexpr}")
                else:
                    out.append(f"{nn[v]} + {mins[v]}")
            return out
        cyc_args = [(f"n{v} + {-deltas[v]} * k" if deltas[v] < 0 else f"n{v}") for v in range(nv)]
        ih_args = [(f"n{v} + {deltas[v]}" if deltas[v] > 0 else f"n{v}") for v in range(nv)]
        ih_start = []
        for v in range(nv):
            if deltas[v] < 0:
                ih_start.append(f"n{v} + {mins[v] + deltas[v]} + {-deltas[v]} * k")
            else:
                ih_start.append(f"{ih_args[v]} + {mins[v]}")
        ih_end = c_end("k", ih_args)
        cyc_start = [f"{cyc_args[v]} + {mins[v]}" for v in range(nv)]
        binders = " ".join(n)
        gen = f" generalizing {binders}" if nv else ""
        nb = f" {binders}" if nv else ""
        L = []
        L.append(f"/-- Rule {i} (level {level}), `k` cycles. -/")
        L.append(f"theorem r{i}_iter (k{nb} : Nat) (L R : Tape) :")
        L.append(f"    ∃ t, {count_eq(D, pos, neg, 't')} ∧")
        L.append(f"      steps t ({self.win(i, c_start('k'))}) = some ({self.win(i, c_end('k'))}) := by")
        L.append(f"  induction k{gen} with")
        L.append(f"  | zero =>")
        L.append(f"    exact ⟨0, by grind, steps_bridge trans (steps_zero trans ({self.win(i, c_end('0'))})) rfl")
        L.append(f"      (by congr 1 <;> omega) rfl⟩")
        L.append(f"  | succ k ih =>")
        L.append(f"    obtain ⟨t1, e1, h1⟩ := r{i}_cycle {' '.join('(' + a + ')' for a in cyc_args)} L R")
        L.append(f"    obtain ⟨t2, e2, h2⟩ := ih {' '.join('(' + a + ')' for a in ih_args)}")
        L.append(f"    have h1' : steps t1 ({self.win(i, c_start('(k + 1)'))}) = some ({self.win(i, ih_start)}) :=")
        L.append(f"      steps_bridge trans h1 rfl (by congr 1 <;> omega) (by congr 1 <;> omega)")
        L.append(f"    exact ⟨t1 + t2, by clear h1 h1' h2 ih; grind, steps_bridge trans (steps_seq trans h1' h2) rfl rfl (by congr 1 <;> omega)⟩")
        return "\n".join(L) + "\n"

    # ---------------------------------------------------------------- all rules
    def all(self):
        texts = []
        for i, proof in enumerate(self.sim.proofs):
            try:
                txt = self.rule(i, proof)
            except LeanFail as e:
                self.failed[i] = str(e)
                continue
            self.index[id(proof[0])] = i
            texts.append(self.out + [txt])
            self.out = []
        return texts

    def file(self, machine_module, ns, doc):
        parts = self.all()
        body = "\n".join("\n".join(p) for p in parts)
        head = (f"import {machine_module}\nimport TM.MacroRules\n\n/-! {doc} -/\n\nnamespace {ns}\n\nopen TM\n\n"
                "set_option maxRecDepth 100000\nset_option linter.unusedVariables false\n\n")
        return head + body + f"\nend {ns}\n"


def main(argv):
    if len(argv) < 4:
        sys.exit(__doc__)
    m, ka, nmac, outdir = argv[0], argv[1], int(float(argv[2])), argv[3]
    ns = argv[4] if len(argv) > 4 else "M"
    from .leangen import machine_lean
    s = RecSim(m, int(ka.rstrip("b")), back=ka.endswith("b"), record=True)
    s.run(nmac)
    w = Writer(s)
    os.makedirs(outdir, exist_ok=True)
    with open(os.path.join(outdir, "Machine.lean"), "w") as f:
        f.write(machine_lean(m, ns))
    txt = w.file("Machine", ns, f"Rules of {m} proved by rleaccel_rec.py (K = {ka}, {nmac} macro steps); "
                 "generated by tools/py/bbtools/rleaccel_lean.py, do not edit by hand.")
    with open(os.path.join(outdir, "Rules.lean"), "w") as f:
        f.write(txt)
    print(f"{len(s.proofs)} rules, {len(s.proofs) - len(w.failed)} written, levels {s.levels}, "
          f"failed {w.failed}, log10 steps {math.log10(max(s.steps, 1)):.2f}")


if __name__ == "__main__":
    main(sys.argv[1:])
