"""One Lean theorem for the 64-sweep cycle: glues the 83 pieces of lean/Cycle64.lean.

usage: python3 py/cycle64glue.py        writes lean/Cycle64Glue.lean (checked by lean/check.sh)

S<j> a b c X is the tape at the start of sweep j of the cycle: the low part with n0 and n2 given by a and b, then c
blocks 011 (the near part of n6), then any tape X.  `Back q X X'` says: a wall that arrives at X in state q comes
back as the left-going wave and leaves X' behind, or never comes back (`Lost`).  The theorem `cycle64` says that from
S00 the machine reaches S00 again, 64 sweeps later, or is lost on the way, provided each of the 19 arrivals at X is of
that kind.  `Forever.lean` shows that they all are, whatever the tape.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cycle64  # noqa: E402
from cycle64 import P, collect  # noqa: E402
from bbtools.symtm import Ctx, Rep, left_term, right_term, tokens  # noqa: E402
import walls  # noqa: E402

BL = "[false, true, true]"


def expand(tks):
    """Repeats with a constant count written out as cells."""
    out = []
    for t in tks:
        if isinstance(t, Rep) and t.n.is_const():
            out += list(t.word) * int(t.n.k)
        else:
            out.append(t)
    return out


def low_tokens(t):
    s = cycle64.start_string(t).split("D>")[1]
    assert s.endswith("011 011 011 011 R")
    return tokens(s[:-len("011 011 011 011 R")] + "R")


def plus(v, k):
    return f"({v} + {k})" if k else v


def main():
    data = collect()
    out, off = [], {"a": 0, "b": 0, "c": 0}
    steps_ab = []
    for j, (t, pieces, got) in enumerate(data):
        body = right_term(low_tokens(t)).replace("(R)", f"(rep c {BL} X)")
        out.append(f"/-- The tape at the start of sweep {j} of the cycle. -/\n"
                   f"def S{j:02d} (a b c : Nat) (X : Tape) : Config :=\n  ⟨blank, {body}, .D⟩\n")
    # change of (a, b, c) and the block count at each arrival, sweep by sweep
    for j, (t, pieces, got) in enumerate(data):
        nxt = data[(j + 1) % P][0]
        m, arr = -4, []           # R of the current piece is rep (c + m) 011 X
        for name, cfg, fin in pieces[:-1]:
            arr.append(m)         # the wall leaves the four blocks and crosses c + m more
            m -= 2                # the returning piece starts with two of them written out
        # tail of the sweep's last tape: S6, then blocks, then R
        tail = 0
        cells = cycle64.instantiate(pieces[-1][2].right, {"a": 3, "b": 4})
        while cells.endswith("011" * (tail + 1)):
            tail += 1
        d6 = nxt[11]
        tk = walls.tok(cells, walls.PR)
        tail = tk[12] if len(tk) > 12 else 0
        assert tk[11] == d6, (j, tk)
        dc = tail + m
        ha = (got[0] - (4 + nxt[0] % 2), got[4] - (4 + nxt[4] % 2))
        da, db = ha[0] // 2 - 3, ha[1] // 2 - 4
        assert ha[0] % 2 == 0 and ha[1] % 2 == 0
        steps_ab.append((da, db, dc, m, arr))
    lines = []
    for j, (t, pieces, got) in enumerate(data):
        da, db, dc, m, arr = steps_ab[j]
        ia, ib = max(0, -da), max(0, -db)
        ic = max(0, -m, -dc)
        k = len(arr)
        xs = " ".join("X%d" % i for i in range(k + 1))
        hyps = "".join(f"\n    (h{i} : Back (far {plus('c', ic + arr[i])} .{'ABCDEF'[pieces[i][2].state]}) X{i} X{i + 1})" for i in range(k))
        s = [f"/-- Sweep {j} of the cycle" + (f", with {k} arrival{'s' if k > 1 else ''} at X" if k else "") + ". -/",
             f"theorem glue{j:02d} (a b c : Nat) ({xs} : Tape){hyps} :",
             f"    Go (S{j:02d} {plus('a', ia)} {plus('b', ib)} {plus('c', ic)} X0) "
             f"(S{(j + 1) % P:02d} {plus('a', ia + da)} {plus('b', ib + db)} {plus('c', ic + dc)} X{k}) := by"]
        cur = f"S{j:02d}"
        A, Bv = plus('a', ia), plus('b', ib)
        for i, (name, cfg, fin) in enumerate(pieces):
            mi = ic - 4 - 2 * i
            R = f"(rep {plus('c', mi)} {BL} X{i})"
            s.append(f"  have p{i} := {name} {A} {Bv} {R}")
            if i < k:
                L = expand(fin.left)
                assert L[-1] == 0
                lt = left_term(L[:-1]).replace("(a", f"({A}").replace("(b", f"({Bv}") if False else None
                q = "ABCDEF"[fin.state]
                s.append(f"  have e{i} := excursion {plus('c', mi)} .{q} (by decide) (L{name} {A} {Bv}) X{i} X{i + 1} h{i}")
        # chain
        s.append(f"  refine Go.of (by omega) p0 (by simp only [S{j:02d}, " + NORM + "]) ?_" )
        for i in range(k):
            s.append(f"  refine Reach.cast (x := _) (by simp only [L{pieces[i][0]}, {NORM}]) e{i} ?_")
            s.append(f"  refine Reach.step p{i + 1} (by simp only [L{pieces[i][0]}, {NORM}]) ?_")
        s.append(f"  exact Reach.eq (by simp only [S{(j + 1) % P:02d}, {NORM}])")
        for name, cfg, fin in pieces[:-1]:
            L = expand(fin.left)
            out.append(f"/-- The tape left of the wall (without the nearest 0) when it leaves at the end of `{name}`. -/\n"
                       f"def L{name} (a b : Nat) : Tape :=\n  {left_term(L[:-1])}\n")
        lines.append("\n".join(s) + "\n")
    # the whole cycle
    ca, cb, cc = [0], [0], [0]
    for da, db, dc, m, arr in steps_ab:
        ca.append(ca[-1] + da); cb.append(cb[-1] + db); cc.append(cc[-1] + dc)
    need = lambda cum, inn: max(0, max(i - c for c, i in zip(cum, inn)))
    KA = need(ca, [max(0, -s[0]) for s in steps_ab])
    KB = need(cb, [max(0, -s[1]) for s in steps_ab])
    KC = need(cc, [max(0, -s[3], -s[2]) for s in steps_ab])
    hyps, nx, chain = [], 0, []
    for j, (da, db, dc, m, arr) in enumerate(steps_ab):
        ia, ib, ic = max(0, -da), max(0, -db), max(0, -m, -dc)
        A, Bv, C = KA + ca[j] - ia, KB + cb[j] - ib, KC + cc[j] - ic
        args = f"{plus('a', A)} {plus('b', Bv)} {plus('c', C)}"
        xs = " ".join("X%d" % (nx + i) for i in range(len(arr) + 1))
        hs = []
        for i, r in enumerate(arr):
            q = "ABCDEF"[data[j][1][i][2].state]
            hyps.append((nx + i, C + ic + r, q, j))
            hs.append(f"h{nx + i}")
        chain.append(f"  refine Go.trans (glue{j:02d} {args} {xs} {' '.join(hs)}) ?_" if j < P - 1 else
                     f"  exact glue{j:02d} {args} {xs} {' '.join(hs)}")
        nx += len(arr)
    xs = " ".join("X%d" % i for i in range(nx + 1))
    ht = "".join(f"\n    (h{i} : Back (far {plus('c', e)} .{q}) X{i} X{i + 1})" for i, e, q, _ in hyps)
    main_thm = (f"/-- The 64-sweep cycle.  From the start of sweep 0 the machine reaches the start of sweep 0 again, with n0 larger by\n"
                f"{2 * ca[-1]}, n2 by {2 * cb[-1]} and the near part of n6 changed by {cc[-1]} blocks, provided each of the {nx} arrivals of the wall at the tape X comes\n"
                f"back as the left-going wave or not at all (`Back`).  For all block lengths a, b, c. -/\n"
                f"theorem cycle64 (a b c : Nat) ({xs} : Tape){ht} :\n"
                f"    Go (S00 {plus('a', KA)} {plus('b', KB)} {plus('c', KC)} X0) (S00 {plus('a', KA + ca[-1])} {plus('b', KB + cb[-1])} "
                f"{plus('c', KC + cc[-1])} X{nx}) := by\n" + "\n".join(chain) + "\n")
    print("K", KA, KB, KC, "changes", ca[-1], cb[-1], cc[-1], "arrivals", nx)
    doc = __doc__.split("usage:")[0].strip() + "\n\n" + __doc__.split("`)\n")[-1].split("lean/check.sh)")[-1].strip()
    with open(os.path.join(HERE, "..", "lean", "Cycle64Glue.lean"), "w") as f:
        f.write("import Cycle64\nimport Return\n\n/-! # " + doc + "\n\nGenerated by `py/cycle64glue.py`. -/\n\nnamespace H26127\n\nopen TM\n\nset_option linter.unusedSimpArgs false\n\n" + PRE
                + "\n" + "\n".join(out) + "\n" + "\n".join(lines) + "\n" + main_thm + "\nend H26127\n")


NORM = "rep_succ, rep_zero, app_cons, app_nil, rot1, rot2, pull3, pull6"
PRE = '''/-- The last two blocks before the point where the wall arrives, nearest cell first, after the head has crossed them. -/
def six : List Bool := [false, false, true, false, false, true]
/-- The machine gets from x to an arrival of the wall from which the head never comes back over the last two blocks:
from there on it halts further right or runs there for ever. -/
def Lost (x : Config) : Prop :=
  ∃ n L R s, steps n x = some ⟨app six L, R, s⟩ ∧ (s = .A ∨ s = .D) ∧ Stays six s R

/-- The machine gets from x to y, or is lost on the way. -/
def Reach (x y : Config) : Prop := (∃ n, steps n x = some y) ∨ Lost x
/-- The machine gets from x to y in at least one step, or is lost on the way. -/
def Go (x y : Config) : Prop := (∃ n, 0 < n ∧ steps n x = some y) ∨ Lost x

theorem Lost.back {n : Nat} {x y : Config} (h : steps n x = some y) : Lost y → Lost x
  | ⟨m, L, R, s, k, hs, hl⟩ => ⟨n + m, L, R, s, steps_seq H26127.trans h k, hs, hl⟩
theorem Reach.eq {x y : Config} (h : x = y) : Reach x y := .inl ⟨0, by rw [h]; rfl⟩
theorem Reach.trans {x y z : Config} : Reach x y → Reach y z → Reach x z
  | .inr h, _ => .inr h
  | .inl ⟨_, h⟩, .inr k => .inr (k.back h)
  | .inl ⟨n, h⟩, .inl ⟨m, k⟩ => .inl ⟨n + m, steps_seq H26127.trans h k⟩
theorem Reach.step {n : Nat} {x x' y z : Config} (h : steps n x = some y) (e : x' = x) (k : Reach y z) : Reach x' z :=
  Reach.trans (.inl ⟨n, by rw [e]; exact h⟩) k
theorem Reach.cast {x x' y z : Config} (e : x' = x) (h : Reach x y) (k : Reach y z) : Reach x' z :=
  Reach.trans (by rw [e]; exact h) k
theorem Go.of {n : Nat} {x x' y z : Config} (p : 0 < n) (h : steps n x = some y) (e : x' = x) : Reach y z → Go x' z
  | .inr k => .inr (k.back (by rw [e]; exact h))
  | .inl ⟨m, k⟩ => .inl ⟨n + m, by omega, by rw [e]; exact steps_seq H26127.trans h k⟩
theorem Go.trans {x y z : Config} : Go x y → Go y z → Go x z
  | .inr h, _ => .inr h
  | .inl ⟨_, _, h⟩, .inr k => .inr (k.back h)
  | .inl ⟨n, p, h⟩, .inl ⟨m, _, k⟩ => .inl ⟨n + m, by omega, steps_seq H26127.trans h k⟩

/-- D and A take turns over n blocks. -/
def far : Nat → St → St
  | 0, q => q
  | n + 1, .A => far n .D
  | n + 1, _ => far n .A

/-- A wall that arrives at X in state q comes back as the left-going wave (D on the first of two 1s) and leaves X'
behind it, or is lost; left of the wall only the nearest cell, a 0, may be used. -/
def Back (q : St) (X X' : Tape) : Prop :=
  ∀ L : Tape, Reach ⟨cons false L, X, q⟩ ⟨cons false L, cons true (cons true X'), .D⟩

theorem cross_far (n : Nat) (q : St) (hq : q = .A ∨ q = .D) (L X : Tape) :
    Reach ⟨L, rep n [false, true, true] X, q⟩ ⟨rep n [false, false, true] L, X, far n q⟩ := by
  induction n generalizing q L with
  | zero => exact .inl ⟨0, rfl⟩
  | succ n ih =>
    rw [← rep_app_comm n [false, false, true] L]
    rcases hq with h | h <;> subst h
    · exact Reach.trans (.inl ⟨3, rfl⟩) (ih .D (.inr rfl) _)
    · exact Reach.trans (.inl ⟨3, rfl⟩) (ih .A (.inl rfl) _)

theorem wave (n : Nat) (L X : Tape) :
    Reach ⟨rep n [false, false, true] (cons false L), cons true (cons true X), .D⟩
      ⟨cons false L, cons true (cons true (rep n [false, true, true] X)), .D⟩ := by
  induction n generalizing X with
  | zero => exact .inl ⟨0, rfl⟩
  | succ n ih =>
    rw [← rep_app_comm n [false, true, true] X]
    have hd : ∃ T, rep n [false, false, true] (cons false L) = cons false T := by
      cases n with
      | zero => exact ⟨_, rfl⟩
      | succ n => exact ⟨_, rfl⟩
    refine Reach.trans ?_ (ih _)
    obtain ⟨T, hT⟩ := hd
    rw [rep_succ, hT]
    exact .inl ⟨7, rfl⟩

/-- Out over n blocks to X and back. -/
theorem excursion (n : Nat) (q : St) (hq : q = .A ∨ q = .D) (L X X' : Tape) (h : Back (far n q) X X') :
    Reach ⟨cons false L, rep n [false, true, true] X, q⟩
      ⟨cons false L, cons true (cons true (rep n [false, true, true] X')), .D⟩ := by
  refine Reach.trans (cross_far n q hq _ _) ?_
  have hd : ∃ T, rep n [false, false, true] (cons false L) = cons false T := by
    cases n with
    | zero => exact ⟨_, rfl⟩
    | succ n => exact ⟨_, rfl⟩
  refine Reach.trans ?_ (wave n L X')
  obtain ⟨T, hT⟩ := hd
  rw [hT]
  exact h T

/-! `Back` is met by the tapes the run has there: one long block, then a separator at which the wall turns. -/
/-- D turns back at `1`, which becomes `01`. -/
theorem back_D1 (s : Tape) :
    Back .D (app [false, true, true, false, true, true, true, false, true, true, false, true, true] s)
      (app [false, true, true, false, true, false, true, true, false, true, true] s) :=
  fun _ => .inl ⟨20, rfl⟩
/-- A turns back at `01`, which becomes `111`. -/
theorem back_A01 (s : Tape) :
    Back .A (app [false, true, true, false, true, true, false, true, false, true, true, false, true, true] s)
      (app [false, true, true, false, true, true, true, true, true, false, true, true] s) :=
  fun _ => .inl ⟨24, rfl⟩
/-- D turns back at `111`, which becomes `1`. -/
theorem back_D111 (s : Tape) :
    Back .D (app [false, true, true, false, true, true, true, true, true, false, true, true, false, true, true] s)
      (app [false, true, true, false, true, true, true, false, true, true, false, true, true] s) :=
  fun _ => .inl ⟨20, rfl⟩

theorem rot1 (n : Nat) (s : Tape) : rep n [true, false, true, true, false, true] (cons true s)
    = cons true (rep n [false, true, true, false, true, true] s) :=
  (rep_rotate n [true] [false, true, true, false, true, true] [true, false, true, true, false, true] rfl s).symm
theorem rot2 (n : Nat) (s : Tape) : rep n [true, true, false, true, true, false] (cons true (cons true s))
    = cons true (cons true (rep n [false, true, true, false, true, true] s)) :=
  (rep_rotate n [true, true] [false, true, true, false, true, true] [true, true, false, true, true, false] rfl s).symm
theorem pull3 (n : Nat) (s : Tape) : rep n [false, true, true] (cons false (cons true (cons true s)))
    = cons false (cons true (cons true (rep n [false, true, true] s))) :=
  (rep_rotate n [false, true, true] [false, true, true] [false, true, true] rfl s).symm
theorem pull6 (n : Nat) (s : Tape) : rep n [false, true, true, false, true, true] (cons false (cons true (cons true s)))
    = cons false (cons true (cons true (rep n [false, true, true, false, true, true] s))) :=
  (rep_rotate n [false, true, true] [false, true, true, false, true, true] [false, true, true, false, true, true] rfl s).symm
'''


if __name__ == "__main__":
    main()
