"""The 16-sweep cycle of the low part of 1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA as one Lean theorem.

Everything here is about the mirror image (`lean/Mirror.lean`): left and right are exchanged.

usage: python3 py/cycle16.py        writes lean/Cycle16.lean and lean/Cycle16Glue.lean (checked by lean/check.sh)

The low part is the tape from the left end up to the walls before the third long stretch of alternating cells (the first two
levels of the README).  The tape beyond a cell a little way into that stretch is any tape R.  The script runs the low part
alone: whenever the ray arrives at R (going right, in D or E on R's first cell) it is sent back at once, as the leftward ray
(B on the last 0 of the pair before R, with 0 0 in front of the next tape R').  After 16 sweeps the low part is the same, the
first long stretch is 16 cells longer, the second 4, and 6 more pairs `10` stand before R.  Each piece of these sweeps, from
one end or arrival to the next, is found by `tools/py/bbtools/symtm.py` for all lengths (1010)^(a+..) and (1010)^(b+..) of the
two long stretches and written as a Lean theorem; the second file composes them (`cycle16`), with what the arrivals at R do as a
hypothesis (`Back`).
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
from bbtools.machine import Machine  # noqa: E402
from bbtools.symtm import (Blank, Config, Ctx, cfg_term, left_term, prove_trace, rules_file,  # noqa: E402
                           run)

M = "1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA"
TABLE = M.translate(str.maketrans("LR", "RL"))     # everything here is about the mirror image
NS = "H144929m"
FIRST, P = 1024, 16         # the sweep of the run from blank tape whose low part is taken, the period
NEAR = 2                    # pairs 10 of the third stretch that belong to the near part
LEFT, RIGHT = 1, (3, 4)     # states of the leftward ray, and of the rightward ray at the start of a pair
m = Machine.parse(TABLE)
T = {}
for _s, _row in enumerate(TABLE.split("_")):
    for _b in (0, 1):
        _t = _row[3 * _b:3 * _b + 3]
        T[(_s, _b)] = None if _t[2] == "-" else (int(_t[0]), 1 if _t[1] == "R" else -1, ord(_t[2]) - 65)


def stretches(s):
    """Maximal alternating stretches as (start, end)."""
    out, i = [], 0
    for j in range(1, len(s) + 1):
        if j == len(s) or s[j] == s[j - 1]:
            out.append((i, j))
            i = j
    return out


def snapshot(k):
    """The tape from the left end at the start of sweep k of the run from blank tape, and the step number."""
    t = bytearray(8 * k + 2000)
    x = lo = hi = 6 * k + 1000
    s = n = c = 0
    while c < k:
        w, d, s2 = T[(s, t[x])]
        t[x] = w
        x += d
        s = s2
        n += 1
        hi = max(hi, x)
        if x < lo:
            lo = x
            c += s == LEFT
    return "".join(map(str, t[lo:hi + 1])), n


def near_part():
    s, _ = snapshot(FIRST)
    st = stretches(s)
    long_ = [i for i, (a, b) in enumerate(st) if b - a >= 100]
    a = st[long_[2]][0]
    a += s[a] == "0"
    return s[:a] + "10" * NEAR


def low_tapes(low):
    """The near part at the start of each of the sweeps 0 .. P, and the state at each arrival, by sweep."""
    t = [0] * (4 * P) + list(map(int, low)) + [0, 0, 0, 0]
    x = lo = 4 * P
    X = x + len(low)
    s, tapes, arr = LEFT, [low], [[]]
    while len(tapes) <= P:
        if x == X:
            assert s in RIGHT and t[X - 2:X] == [0, 1]
            arr[-1].append(s)
            t[X - 1] = 0
            x, s = X - 2, LEFT
        w, d, s2 = T[(s, t[x])]
        t[x] = w
        x += d
        s = s2
        if x < lo:
            lo = x
            if s == LEFT:
                tapes.append("".join(map(str, t[lo:X])))
                arr.append([])
    return tapes, arr[:P]


def symbolic(tapes):
    """Token strings: the two long stretches as (1010)^(v + c), the same v in all sweeps."""
    cut = []
    for s in tapes:
        lg = [(a, b) for a, b in stretches(s) if b - a >= 100]
        assert len(lg) == 2
        cut.append([(a + (s[a] == "0"), (b - a - (s[a] == "0")) // 4) for a, b in lg])
    base = [min(c[i][1] for c in cut) - 3 for i in (0, 1)]
    out = []
    for s, c in zip(tapes, cut):
        parts, pos = [], 0
        for i, (a, q) in enumerate(c):
            parts += list(s[pos:a]) + ["(1010)^%s+%d" % ("ab"[i], q - base[i])]
            pos = a + 4 * q
        out.append(" ".join(parts + list(s[pos:])))
    return out, base


def pieces_of(j, start):
    at_end = lambda c: not c.steps.is_zero() and c.state == LEFT and c.left == [Blank()] and c.right[0] == 0
    at_exit = lambda c: not c.steps.is_zero() and c.state in RIGHT and c.right == [Ctx("R")]
    cfg, out, k = Config.parse("0^inf B> " + start + " R"), [], 0
    while True:
        name = f"sweep{j:02d}" + (f"_{k}" if k else "")
        trace = []
        fin = run(m, cfg.copy(), lambda c: at_end(c) or at_exit(c), trace=trace)
        what = f"the ray arrives at R in {'ABCDEF'[fin.state]}" if at_exit(fin) else "the sweep ends"
        src = f"Sweep {j} of the cycle" + (f", after arrival {k}" if k else "")
        out.append((name, cfg, fin, prove_trace(name, cfg, fin, trace, doc=f"{src}: {what}.", max_seg=20)))
        if at_end(fin):
            return out
        assert fin.left[-2:] == [0, 1], fin.left[-3:]
        cfg = Config(fin.left[:-2], LEFT, [0, 0, Ctx("R")])
        k += 1


NORM = "rep_succ, rep_zero, app_cons, app_nil, rot, rot1, pull"
PRE = '''/-- The last three pairs before the point where the ray arrives, nearest cell first, after the ray has crossed them. -/
def six : List Bool := [true, false, true, false, true, false]
/-- The machine gets from x to an arrival of the ray from which the head never comes back over the last three pairs:
from there on it halts further right or runs there for ever. -/
def Lost (x : Config) : Prop :=
  ∃ n L R s, steps n x = some ⟨app six L, R, s⟩ ∧ (s = .D ∨ s = .E) ∧ Stays six s R

/-- The machine gets from x to y, or is lost on the way. -/
def Reach (x y : Config) : Prop := (∃ n, steps n x = some y) ∨ Lost x
/-- The machine gets from x to y in at least one step, or is lost on the way. -/
def Go (x y : Config) : Prop := (∃ n, 0 < n ∧ steps n x = some y) ∨ Lost x

theorem Lost.back {n : Nat} {x y : Config} (h : steps n x = some y) : Lost y → Lost x
  | ⟨m, L, R, s, k, hs, hl⟩ => ⟨n + m, L, R, s, steps_seq H144929m.trans h k, hs, hl⟩
theorem Reach.eq {x y : Config} (h : x = y) : Reach x y := .inl ⟨0, by rw [h]; rfl⟩
theorem Reach.trans {x y z : Config} : Reach x y → Reach y z → Reach x z
  | .inr h, _ => .inr h
  | .inl ⟨_, h⟩, .inr k => .inr (k.back h)
  | .inl ⟨n, h⟩, .inl ⟨m, k⟩ => .inl ⟨n + m, steps_seq H144929m.trans h k⟩
theorem Reach.step {n : Nat} {x x' y z : Config} (h : steps n x = some y) (e : x' = x) (k : Reach y z) : Reach x' z :=
  Reach.trans (.inl ⟨n, by rw [e]; exact h⟩) k
theorem Reach.cast {x x' y z : Config} (e : x' = x) (h : Reach x y) (k : Reach y z) : Reach x' z :=
  Reach.trans (by rw [e]; exact h) k
theorem Go.of {n : Nat} {x x' y z : Config} (p : 0 < n) (h : steps n x = some y) (e : x' = x) : Reach y z → Go x' z
  | .inr k => .inr (k.back (by rw [e]; exact h))
  | .inl ⟨m, k⟩ => .inl ⟨n + m, by omega, by rw [e]; exact steps_seq H144929m.trans h k⟩
theorem Go.trans {x y z : Config} : Go x y → Go y z → Go x z
  | .inr h, _ => .inr h
  | .inl ⟨_, _, h⟩, .inr k => .inr (k.back h)
  | .inl ⟨n, p, h⟩, .inl ⟨m, _, k⟩ => .inl ⟨n + m, by omega, steps_seq H144929m.trans h k⟩

/-- A ray that arrives at X in state q comes back as the leftward ray and leaves X' behind it, or is lost; left of X only
the last pair is used. -/
def Back (q : St) (X X' : Tape) : Prop :=
  ∀ L : Tape, Reach ⟨cons true (cons false L), X, q⟩ ⟨L, cons false (cons false X'), .B⟩

theorem rot (n : Nat) (s : Tape) : rep n [false, true, false, true] (cons false s)
    = cons false (rep n [true, false, true, false] s) :=
  (rep_rotate n [false] [true, false, true, false] [false, true, false, true] rfl s).symm
theorem rot1 (n : Nat) (s : Tape) : cons true (rep n [false, true, false, true] s)
    = rep n [true, false, true, false] (cons true s) :=
  rep_rotate n [true] [false, true, false, true] [true, false, true, false] rfl s
theorem pull (n : Nat) (s : Tape) : rep n [true, false, true, false] (cons true (cons false s))
    = cons true (cons false (rep n [true, false, true, false] s)) :=
  (rep_rotate n [true, false] [true, false, true, false] [true, false, true, false] rfl s).symm
'''


def main():
    low = near_part()
    tapes, arr = low_tapes(low)
    toks, base = symbolic(tapes)
    grown = [[int(x.split("+")[1]) for x in tk.split() if "^" in x] for tk in (toks[0], toks[P])]
    da, db = grown[1][0] - grown[0][0], grown[1][1] - grown[0][1]
    gain = (len(tapes[P]) - len(tapes[0]) - 4 * (da + db)) // 2
    assert tapes[P].endswith("10" * gain) and toks[P].split("+")[2][2:] == toks[0].split("+")[2][2:] + " 1 0" * gain
    allp = [pieces_of(j, toks[j]) for j in range(P)]
    assert [[q for q in a] for a in arr] == [[f.state for _, _, f, _ in ps[:-1]] for ps in allp]
    letters = "".join("ABCDEF"[q] for a in arr for q in a)
    print(f"{sum(map(len, allp))} pieces, {len(letters)} arrivals {letters}, a + {da}, b + {db}, {gain} pairs gained")
    doc = f"""# The {P}-sweep cycle of the low part of {M} (mirror image), piece by piece

R is any tape.  A piece runs from the start of a sweep, or from the ray coming back from R, to the end of the sweep or to the
next arrival at R.  `Cycle16Glue.lean` composes them.

Generated by `py/cycle16.py` from symbolic runs (`tools/py/bbtools/symtm.py`)."""
    with open(os.path.join(HERE, "..", "lean", "Cycle16.lean"), "w") as f:
        f.write(rules_file("Mirror", NS, [p[3] for ps in allp for p in ps], doc))
    o = [PRE]
    for j in range(P):
        o.append(f"/-- The tape at the start of sweep {j} of the cycle. -/\ndef S{j:02d} (a b : Nat) (R : Tape) : Config :=\n"
                 f"  {cfg_term(allp[j][0][1])}\n")
    n, chain = 0, []
    for j, ps in enumerate(allp):
        k = len(ps) - 1
        for name, cfg, fin, _ in ps[:-1]:
            o.append(f"/-- Left of the last pair when the ray leaves at the end of `{name}`. -/\ndef L{name} (a b : Nat) : Tape :=\n"
                     f"  {left_term(fin.left[:-2])}\n")
        xs = " ".join(f"R{i}" for i in range(k + 1))
        hy = "".join(f" (h{i} : Back .{'ABCDEF'[ps[i][2].state]} R{i} R{i + 1})" for i in range(k))
        end = f"S{j + 1:02d} a b R{k}" if j < P - 1 else f"S00 (a + {da}) (b + {db}) (rep {gain} [true, false] R{k})"
        nx = f"S{(j + 1) % P:02d}"
        s = [f"theorem glue{j:02d} (a b : Nat) ({xs} : Tape){hy} :\n    Go (S{j:02d} a b R0) ({end}) := by",
             f"  refine Go.of (by omega) ({ps[0][0]} a b R0) rfl ?_"]
        for i in range(k):
            s.append(f"  refine Reach.trans (h{i} (L{ps[i][0]} a b)) ?_")
            s.append(f"  refine Reach.step ({ps[i + 1][0]} a b R{i + 1}) (by simp only [L{ps[i][0]}, {NORM}]) ?_")
        s.append(f"  exact Reach.eq (by simp only [{nx}, {NORM}])")
        o.append("\n".join(s) + "\n")
        chain.append(f"(glue{j:02d} a b " + " ".join([f"R{n + i}" for i in range(k + 1)] + [f"h{n + i}" for i in range(k)]) + ")")
        n += k
    xs = " ".join(f"R{i}" for i in range(n + 1))
    hy = "\n    ".join(f"(h{i} : Back .{q} R{i} R{i + 1})" for i, q in enumerate(letters))
    o.append(f"/-- The {P}-sweep cycle, for all lengths of the two long stretches: if each of the {n} arrivals at R is answered by the\n"
             f"leftward ray or not at all, the machine comes back to the start of the cycle with both stretches longer and {gain} more\n"
             f"pairs before R, or it is lost on the way. -/\n"
             f"theorem cycle16 (a b : Nat) ({xs} : Tape)\n    {hy} :\n"
             f"    Go (S00 a b R0) (S00 (a + {da}) (b + {db}) (rep {gain} [true, false] R{n})) := by\n"
             + "\n".join(f"  refine Go.trans {c} ?_" for c in chain[:-1]) + f"\n  exact {chain[-1]}\n")
    with open(os.path.join(HERE, "..", "lean", "Cycle16Glue.lean"), "w") as f:
        f.write("import Cycle16\nimport Return\n\n/-! # One Lean theorem for the 16-sweep cycle: glues the pieces of lean/Cycle16.lean\n\n"
                "Generated by `py/cycle16.py`. -/\n\nnamespace H144929m\n\nopen TM\n\nset_option linter.unusedSimpArgs false\n\n"
                + "\n".join(o) + "\nend H144929m\n")
    from_blank(toks[0])


START = 128                 # the sweep at which the run from blank tape is joined


def bools(s):
    cells = ["true" if c == "1" else "false" for c in s]
    return "[" + ",\n   ".join(", ".join(cells[i:i + 16]) for i in range(0, len(cells), 16)) + "]"


def from_blank(start):
    s, n = snapshot(START)
    parts, pos, val = [], 0, {}
    for tk in start.split():
        if "^" in tk:
            q = 0
            while s[pos + 4 * q:pos + 4 * q + 4] == "1010":
                q += 1
            val[tk[7]] = q - int(tk.split("+")[1])
            pos += 4 * q
            parts.append(q)
        else:
            assert s[pos] == tk
            pos += 1
            if parts and isinstance(parts[-1], str):
                parts[-1] += tk
            else:
                parts.append(tk)
    q = 0
    while s[pos + 2 * q:pos + 2 * q + 2] == "10":
        q += 1
    rest = s[pos + 2 * q:].rstrip("0")
    assert q >= 11 and min(val.values()) >= 0
    print(f"start at sweep {START}, step {n}: a = {val['a']}, b = {val['b']}, {q} pairs, {len(rest)} cells behind them")
    cells = " ++ (".join([bools(p) if isinstance(p, str) else f"reps {p} [true, false, true, false]" for p in parts]
                         + [f"reps {q} [true, false]", f"far{START}"]) + ")" * (len(parts) + 1)
    t = FROM_BLANK
    for k, v in (("@N", str(n)), ("@S", str(START)), ("@A", str(val["a"])), ("@B", str(val["b"])), ("@Q", str(q)),
                 ("@REST", bools(rest)), ("@CELLS", cells)):
        t = t.replace(k + "@", v)
    with open(os.path.join(HERE, "..", "lean", "FromBlank.lean"), "w") as f:
        f.write(t)


FROM_BLANK = '''import Forever

/-! # The machine's own run enters the 16-sweep cycle

From blank tape the machine reaches, after @N@ steps (the start of sweep @S@), a tape of the form `S00` with @Q@ pairs `10`
before the irregular part.  So `forever` applies to the run from blank tape.  Everything here is checked by Lean's kernel.

Generated by `py/cycle16.py`. -/

namespace H144929m

open TM

/-- n copies of the cells w. -/
def reps (n : Nat) (w : List Bool) : List Bool := (List.replicate n w).flatten

theorem app_reps (n : Nat) (w : List Bool) (T : Tape) : app (reps n w) T = rep n w T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [reps, List.replicate_succ, List.flatten_cons, ← app_app, rep_succ]
    exact congrArg (app w) ih

theorem app_blanks : ∀ {l : List Bool}, l.all (!·) = true → app l blank = blank
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [app_cons, app_blanks (l := l) h.2, h.1, cons_false_blank]

/-- What lies behind the pairs at the start of sweep @S@. -/
def far@S@ : List Bool :=
  @REST@

/-- The tape at the start of sweep @S@, as cells. -/
def cells@S@ : List Bool :=
  @CELLS@

set_option maxRecDepth 100000 in
theorem start_run : (match fsteps @N@ (FCfg.blank .A) with
    | some c => c.l.all (!·) && ((c.r.take cells@S@.length == cells@S@) && (c.r.drop cells@S@.length).all (!·)) && (c.st == .B)
    | none => false) = true := by decide +kernel

theorem cells@S@_eq : app cells@S@ blank = (S00 @A@ @B@ (rep @Q@ [true, false] (app far@S@ blank))).r := by
  simp only [cells@S@, ← app_app, app_reps, S00, Nat.reduceAdd, app_cons, app_nil]

/-- After @N@ steps from blank tape the machine is at the start of the cycle. -/
theorem start : steps @N@ init = some (S00 @A@ @B@ (rep @Q@ [true, false] (app far@S@ blank))) := by
  have h := start_run
  cases e : fsteps @N@ (FCfg.blank .A) with
  | none => rw [e] at h; cases h
  | some c =>
    rw [e] at h
    obtain ⟨l, r, q⟩ := c
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2, h3⟩, rfl⟩ := h
    have h4 : app r blank = app cells@S@ blank := by
      have : r = cells@S@ ++ r.drop cells@S@.length := by
        have := List.take_append_drop cells@S@.length r
        rw [h2] at this; exact this.symm
      rw [this, ← app_app, app_blanks h3]
    have := blank_reaches trans e
    show TM.steps trans _ _ = _
    rw [this]
    show some (⟨app l blank, app r blank, .B⟩ : Config) = _
    rw [app_blanks h1, h4, cells@S@_eq]
    rfl

/-- **The run from blank tape.**  Either the ray is lost beyond the third long stretch at some arrival (the machine halts
there or runs there for ever), or the low part goes round its cycle for ever: for every m there is a later time t at which
the tape is `S00` with the two long stretches 16 m and 4 m cells longer. -/
theorem run_from_blank : Lost init ∨ ∀ m, ∃ t n' Y', m ≤ t ∧
    steps t init = some (S00 (@A@ + 4 * m) (@B@ + m) (rep n' [true, false] Y')) := by
  rcases forever @A@ @B@ @Q@ (app far@S@ blank) (by omega) with h | h
  · exact .inl (h.back start)
  · refine .inr fun m => ?_
    obtain ⟨t, n', Y', h1, _, h2⟩ := h m
    exact ⟨@N@ + t, n', Y', by omega, steps_seq trans start h2⟩

/-- If the machine halts from blank tape, the ray has first been lost beyond the third long stretch. -/
theorem lost_of_haltsFromBlank (h : HaltsFromBlank) : Lost init := by
  refine run_from_blank.resolve_right fun hf => not_halts_of_forall trans (fun m => ?_) h
  obtain ⟨t, _, _, h1, h2⟩ := hf m
  obtain ⟨j, rfl⟩ : ∃ j, t = m + j := ⟨t - m, by omega⟩
  exact steps_le trans h2

/-- The same for 1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA itself: if it halts from blank tape, its mirror image has first lost the ray
beyond the third long stretch. -/
theorem lost_of_halts_original (h : H144929.HaltsFromBlank) : Lost init := lost_of_haltsFromBlank (halts_iff.mp h)

end H144929m
'''


if __name__ == "__main__":
    main()
