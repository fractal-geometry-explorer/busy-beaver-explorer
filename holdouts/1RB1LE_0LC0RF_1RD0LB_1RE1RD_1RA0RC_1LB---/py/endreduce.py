"""Generate lean/EndReduce.lean for 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB--- and the two machines that sweep the
same way in other states, 1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD--- (the same table started in another state) and
1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD--- (the same tapes, at another pace), and since 27 December 2026 also
1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE--- (the other table, states C, D, E): the reduction of halting to the
right-end statement `EndSafe` (README.md, "Halting reduced to the right end"), whose checkpoints `lean/EndRun.lean`
(py/endrun.py) uses.

usage (from the repository root):
  python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/endreduce.py            # print this machine's file
  python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/endreduce.py write      # write the four files
  python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/endreduce.py check [N]  # model vs. run, N round trips
  python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/endreduce.py walk [W] [N] [SEED]  # EndSafe's visits
                                                                 # on W walks of N round trips with random bits

Every number in the Lean file (step counts of the letter rules, the first checkpoint) is computed here by running the
machine; the Lean kernel checks each of them again (`rfl`, `decide`).  The state names come from `STATES` of
endrules.py (first slot, second slot, leftward sweep) and the visit's exit state, found by a run.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from endrules import STATES  # noqa: E402

HOLD = os.path.normpath(os.path.join(HERE, "..", ".."))
MACHINES = ["1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---", "1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---",
            "1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---", "1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---"]
SL, CL = [1, 1, 1, 0], [1, 1, 1, 1]


def table(m):
    t = {}
    for s, p in enumerate(m.split("_")):
        for r in range(2):
            x = p[3 * r:3 * r + 3]
            t[(s, r)] = None if x[2] == "-" else (int(x[0]), 1 if x[1] == "R" else -1, ord(x[2]) - 65)
    return t


def lrun(t, l, r, q, fuel=10 ** 7):
    """TM.MR.lrun: run on the window l (left, nearest first), r; ('exR', n, l', q'), ('exL', n, r', q') or ('halt', n)."""
    l, r, n = list(l), list(r), 0
    while fuel:
        fuel -= 1
        if not r:
            return ("exR", n, l, q)
        tr = t[(q, r[0])]
        if tr is None:
            return ("halt", n)
        w, d, s = tr
        n += 1
        if d == 1:
            l.insert(0, w)
            r.pop(0)
        elif not l:
            return ("exL", n, [w] + r[1:], s)
        else:
            r = [l.pop(0), w] + r[1:]
        q = s
    return ("fuel",)


def let_(z):
    return SL if z else CL


def img(z):
    return [1 - z, 0, 1, 0]


def facts(m, q0=0):
    """The step counts and states the Lean file needs, each found by a run (and checked again by Lean)."""
    t = table(m)
    first, second, left = [ord(c) - 65 for c in STATES[m]]
    st = lambda c: first if c else second  # noqa: E731
    f = {}
    for z in (1, 0):  # one letter of the leftward sweep: run until the head is in `left` on the cell before it
        res = lrun(t, let_(z), [0], left)
        assert res[0] == "exL" and res[2][:5] == [0] + img(z), (m, z, res)
        # lrun leaves one step after the configuration of `lsweep_letter` (the head moved left in `left`'s 0-move)
        f["LS%d" % z] = res[1] - 1
    for x1 in (1, 0):
        for x2 in (1, 0):
            res = lrun(t, [1, 1, 0, 0, 0], [0] + img(x1) + [1 - x2, 0], left)
            assert res[0] == "exR" and res[2] == SL + let_(1 - x1) + [1, 1, 0, 0] and res[3] == st((1 - x1) ^ x2), (m, res)
            f["S%d%d" % (x1, x2)] = res[1]
    for c in (1, 0):
        for x in (1, 0):
            res = lrun(t, SL, [1, 0, 1 - x, 0], st(c))
            assert res[0] == "exR" and res[2] == SL + let_(c) and res[3] == st(c ^ x), (m, res)
            f["M%d%d" % (c, x)] = res[1]
    f["SMIN"] = min(f["S11"], f["S10"], f["S01"], f["S00"])
    assert f["SMIN"] > max(f["LS0"], f["LS1"]) + 1
    f["D1"], f["D0"] = f["LS1"] + 1, f["LS0"] + 1
    f["F"], f["S"], f["L"] = "ABCDEF"[first], "ABCDEF"[second], "ABCDEF"[left]
    n0, fl, fr, w0, u0 = first_checkpoint(m, q0=q0)
    assert w0 == [1, 1]
    res = lrun(t, SL, [1, 0] + u0 + [0] * 40, first)
    f["X"] = "ABCDEF"[res[3]]
    f["N0"], f["FL"], f["FR"], f["U0"] = n0, lean_list(fl), lean_list(fr), lean_list(u0)
    return f


def lean_list(v):
    return "[" + ", ".join("true" if x else "false" for x in v) + "]"


def first_checkpoint(m, maxsteps=5000, q0=0):
    """The first configuration of the run (from blank tape in state q0, A by default), on the list simulator of
    tools/lean/TM/Fin.lean, of the form K [s, s] u: left end `11`, two letters `s`, the head in the leftward state on
    a 0."""
    t = table(m)
    left = ord(STATES[m][2]) - 65
    l, r, q = [], [], q0
    for i in range(maxsteps):
        if q == left and (r[0] if r else 0) == 0 and l == SL + SL + [1, 1]:
            u = list(r[1:])
            while u and u[-1] == 0:
                u.pop()
            return i, l, r, [1, 1], u
        w, d, s = t[(q, r[0] if r else 0)]
        if d == 1:
            l, r = [w] + l, r[1:]
        else:
            l, r = l[1:], [l[0] if l else 0, w] + r[1:]
        q = s
    raise ValueError("no checkpoint K [s, s] u in the first %d steps" % maxsteps)


def namespace(m):
    with open(os.path.join(HOLD, m, "lean", "Machine.lean")) as fh:
        for ln in fh:
            if ln.startswith("namespace "):
                return ln.split()[1]
    raise ValueError(m)


# The two mirrored machines (their lean/XorMirror.lean): this table, read in a mirror with the states renamed
# A..F -> D, E, F, B, C, A, is theirs, so their run from blank tape is the mirror image of the run of the twin's table
# started in F.  For each, P<id>/EndReduce.lean in their folder is this template for the twin's table (the copy in
# P<id>/) started in F.
MIRRORED = {"1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE": "1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---",
            "1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE": "1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---"}
MIRROR_START = 5  # F


def pdir(mm):
    """The folder (in mm's lean/) with the copy of the twin's Lean files."""
    return "P" + namespace(MIRRORED[mm])[1:]


def start_in(text, q, pd, define=True):
    """A file of this template (or of py/endrun.py's) for the table started in state q instead of A, as a module of
    the copy folder pd: `initF` for `init`."""
    import re
    out = []
    for ln in text.split("\n"):
        if "Reach" not in ln and "| init :" not in ln:
            ln = re.sub(r"\binit\b", "initF", ln)
        out.append(ln)
    text = "\n".join(out)
    text = text.replace("(q := St.A)", "(q := St.%s)" % q).replace("(blankCfg St.A)", "(blankCfg St.%s)" % q)
    text = text.replace("¬ HaltsFromBlank", "¬ TM.Halts trans initF")
    text = text.replace("import Bulk\n", "import %s.Bulk\n" % pd).replace("import EndReduce\n", "import %s.EndReduce\n" % pd)
    if define:
        text = text.replace("\nopen TM\n", "\nopen TM\n\n/-- The run of this table from blank tape started in %s (a mirrored machine's run, read in a mirror). -/\n"
                            "abbrev initF : Config := TM.blankCfg .%s\n" % (q, q), 1)
    return text


def gen_mirror(mm):
    m = MIRRORED[mm]
    f = facts(m, q0=MIRROR_START)
    f["NS"], f["MACHINE"] = namespace(m), m
    out = TEMPLATE
    for k, v in f.items():
        out = out.replace("@@%s@@" % k, str(v))
    assert "@@" not in out
    out = out.replace("Generated by `py/endreduce.py`",
                      "Here for the table started in state F (blank tape): read in a mirror, that run is the run of\n%s\n"
                      "(its `XorMirror.lean`), so the checkpoints here start from `initF`, the blank tape in state F.  Generated by `py/endreduce.py`" % mm, 1)
    return start_in(out, "ABCDEF"[MIRROR_START], pdir(mm))


def gen(m):
    f = facts(m)
    f["NS"], f["MACHINE"] = namespace(m), m
    out = TEMPLATE
    for k, v in f.items():
        out = out.replace("@@%s@@" % k, str(v))
    assert "@@" not in out
    return out


def check(m, rounds):
    """The checkpoints the Lean file uses, against the run: from the first one, follow the bulk and the right end
    for `rounds` round trips with the bit the run gives, and compare the tape just after each visit."""
    t = table(m)
    first, second, left = [ord(c) - 65 for c in STATES[m]]
    n0, fl, fr, w, u = first_checkpoint(m)
    # the run, recording every configuration with the head in `left` on a 0 near the left end
    want = []
    for _ in range(rounds):
        o, c = [], 1
        for x in w:
            c ^= x
            o.append(c)
        res = lrun(t, SL, [1, 0] + u + [0] * 200, first if o[-1] else second)
        assert res[0] == "exL" and res[2][:5] == [0] + img(o[-1]), res[:2]
        u = res[2][5:]
        while u and u[-1] == 0:
            u.pop()
        # on the run: left end, the bulk o without its last letter, the head in `left` on a 0, image of o[-1], u
        want.append((tuple(sum((let_(z) for z in reversed(o[:-1])), []) + [1, 1]), tuple([0] + img(o[-1]) + u)))
        w = o
    got, l, r, q, k = 0, [], [], 0, 0
    for i in range(10 ** 9):
        if k == len(want):
            break
        if q == left and (r[0] if r else 0) == 0:
            ll, rr = list(l), list(r)
            while ll and ll[-1] == 0:
                ll.pop()
            while rr and rr[-1] == 0:
                rr.pop()
            if (tuple(ll), tuple(rr) + (0,) * (len(want[k][1]) - len(rr))) == (want[k][0], want[k][1]) or \
                    (tuple(ll), tuple(rr)) == (want[k][0], tuple(want[k][1][:len(rr)])) and not any(want[k][1][len(rr):]):
                k += 1
        w_, d, s = t[(q, r[0] if r else 0)]
        if d == 1:
            l, r = [w_] + l, r[1:]
        else:
            l, r = l[1:], [l[0] if l else 0, w_] + r[1:]
        q = s
    return k


def walk(m, walks, rounds, seed=1):
    """`EndSafe` tested: from the first right end, follow `Visit` with a random bit every round trip; every visit
    must leave on the left in the exit state with the pending letter's image in front.  Returns (visits, failures,
    longest right end)."""
    import random
    rng = random.Random(seed)
    t = table(m)
    first, second, left = [ord(c) - 65 for c in STATES[m]]
    exit_ = ord(facts(m)["X"]) - 65
    u0 = first_checkpoint(m)[4]
    visits = bad = longest = 0
    for _ in range(walks):
        u = list(u0)
        for _ in range(rounds):
            c = rng.randint(0, 1)
            res = lrun(t, SL, [1, 0] + u + [0] * 200, first if c else second)
            visits += 1
            if not (res[0] == "exL" and res[3] == exit_ and res[2][:5] == [0] + img(c)):
                bad += 1
                break
            u = res[2][5:]
            while u and u[-1] == 0:
                u.pop()
            longest = max(longest, len(u))
    return visits, bad, longest


def main(argv):
    if argv[1:2] == ["write"]:
        for m in MACHINES:
            path = os.path.join(HOLD, m, "lean", "EndReduce.lean")
            with open(path, "w") as fh:
                fh.write(gen(m))
            print("wrote", path)
        for mm in MIRRORED:
            path = os.path.join(HOLD, mm, "lean", pdir(mm), "EndReduce.lean")
            with open(path, "w") as fh:
                fh.write(gen_mirror(mm))
            print("wrote", path)
    elif argv[1:2] == ["check"]:
        n = int(argv[2]) if len(argv) > 2 else 100
        for m in MACHINES:
            print(m, "round trips matched:", check(m, n), "of", n)
    elif argv[1:2] == ["walk"]:
        w = int(argv[2]) if len(argv) > 2 else 20
        n = int(argv[3]) if len(argv) > 3 else 200
        seed = int(argv[4]) if len(argv) > 4 else 1
        for m in MACHINES:
            print(m, "visits, failures, longest right end:", walk(m, w, n, seed))
    else:
        sys.stdout.write(gen(MACHINES[0]))


TEMPLATE = r'''import Bulk

/-!
# The machine halts only if its right-end layer does, whatever the bulk feeds it

A proved reduction of the halting problem of @@MACHINE@@ to a statement about the
right end of the tape alone (`EndSafe`), in which the rest of the tape is replaced by one free bit per round trip.

**Checkpoints.**  `K w u` is the configuration at the start of a leftward sweep: the left end `0^inf 1 1`, then the
*bulk*, a word `w` of 4-cell letters `s = 0111`, `c = 1111` (`true` = `s`), then the head in @@L@@ on a `0`, then the
cells `u`, then blank tape.  The bulk keeps its length for ever; everything that happens at the right end happens in
`u`.

**One round trip** (`round`), for a bulk of at least two letters:

* the leftward sweep turns each letter into its image `imgL` (`lsweep`, @@LS1@@ or @@LS0@@ steps a letter);
* at the left end the head turns (`start`) and the rightward sweep crosses the images one letter at a time
  (`mstep`, `msweep`) in @@F@@ or @@S@@: the state is the running XOR of the letters (`@@F@@` = `s`), and the letter just behind
  the head is always written as `s` and only fixed (to `c`) by the next letter if the state is @@S@@;
* the head arrives at `1 0 u` with the last letter of the bulk still pending (`0111` on its left), in @@F@@ or @@S@@;
* the *visit to the right end*: `TM.MR.lrun` (a bounded run that never looks left of the pending letter, nor at
  the blank tape past the padding) leaves on the left in @@X@@, the pending letter's image in front of what it wrote.

That is the leftward sweep of the next round trip one letter in (`back`), so the next checkpoint is `K o u'`, with
the new bulk `o` (the prefix XOR of `w` with carry `true`, which the proof does not need) and `u'` the cells the visit
left.  That checkpoint is not on the run itself, but the run passes through the configuration @@D1@@ or @@D0@@ steps after
it, which is enough (`never_of_meet`).

**The statement left open.**  `Reach` is the set of right ends reachable from the one of the run at step @@N0@@ when the
bit of every round trip (the state, @@F@@ or @@S@@, in which the head arrives) is free.  `EndSafe` says: from every right
end in `Reach`, in both states, the visit ends by leaving on the left in @@X@@ with the pending letter's image in front
(and not with a halt).  `endSafe_never_halts`: **if `EndSafe` holds, the machine never halts.**  The visit is the
machine itself on a finite window, so `EndSafe` is a statement about the right end only; it is what the end-layer
model of the README describes (that model is the same visit, written on tokens, with the leading pairs of odd groups
moved into the bulk).

Generated by `py/endreduce.py` in the folder of 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---; do not edit by hand.
Everything is proved from the machine table by the kernel (no `native_decide`).
-/

namespace @@NS@@

open TM

/-! ## Letters and their images -/

/-- A letter as a left tape word (nearest cell first): `s = 0111`, `c = 1111`. -/
def letL (z : Bool) : List Bool := if z then sL else cL

/-- What the leftward sweep makes of a letter, read left to right after the head's `0`: `s` gives `0 0 1 0`, `c`
gives `1 0 1 0`. -/
def imgL (z : Bool) : List Bool := [!z, false, true, false]

/-- The images of a word, in tape order. -/
def imgs : List Bool → List Bool
  | [] => []
  | x :: w => imgL x ++ imgs w

/-- The left end: `0^inf 1 1`. -/
def X0 : Tape := cons true (cons true blank)

/-- The state of the rightward sweep for a running XOR `c`: @@F@@ for `s` (`true`), @@S@@ for `c`. -/
def stOf (c : Bool) : St := if c then .@@F@@ else .@@S@@

/-- The checkpoint: left end, bulk `w`, the head in @@L@@ on a `0`, then the cells `u` and blank tape. -/
def K (w u : List Bool) : Config := ⟨lets w X0, cons false (app u blank), .@@L@@⟩

/-! ## Leftward sweep -/

theorem lsweep_letter (z : Bool) (L R : Tape) :
    steps (if z then @@LS1@@ else @@LS0@@) ⟨app (letL z) L, cons false R, .@@L@@⟩ = some ⟨L, cons false (app (imgL z) R), .@@L@@⟩ := by
  cases z <;> rfl

def lcostW : List Bool → Nat
  | [] => 0
  | z :: zs => lcostW zs + (if z then @@LS1@@ else @@LS0@@)

/-- The leftward sweep over any bulk: every letter becomes its image. -/
theorem lsweep (w : List Bool) :
    ∀ (X R : Tape), steps (lcostW w) ⟨lets w X, cons false R, .@@L@@⟩ = some ⟨X, cons false (app (imgs w) R), .@@L@@⟩ := by
  induction w with
  | nil => intro X R; rfl
  | cons z zs ih =>
    intro X R
    have h1 := ih (app (letL z) X) R
    have h2 := lsweep_letter z X (app (imgs zs) R)
    have e : lets (z :: zs) X = lets zs (app (letL z) X) := rfl
    rw [e]
    have := steps_seq trans h1 h2
    simpa [lcostW, imgs, app_app] using this

/-! ## The left end and the rightward sweep -/

theorem ones_blank : app [true, true, false, false, false] blank = X0 := by
  simp only [X0, app_cons, app_nil, cons_false_blank]

theorem ones_blank' : app [true, true, false, false] blank = X0 := by
  simp only [X0, app_cons, app_nil, cons_false_blank]

def startCost : Bool → Bool → Nat
  | true, true => @@S11@@
  | true, false => @@S10@@
  | false, true => @@S01@@
  | false, false => @@S00@@

/-- The turn at the left end and the first two letters: the head arrives at the third cell of the second image,
with the first letter written (its XOR with `true`) and the second pending. -/
theorem start (x1 x2 : Bool) (L R : Tape) :
    steps (startCost x1 x2) ⟨app [true, true, false, false, false] L, app (false :: (imgL x1 ++ [!x2, false])) R, .@@L@@⟩ =
      some ⟨app (sL ++ letL (!x1) ++ [true, true, false, false]) L, R, stOf (!x1 ^^ x2)⟩ := by
  cases x1 <;> cases x2 <;> rfl

def mCost : Bool → Bool → Nat
  | true, true => @@M11@@
  | true, false => @@M10@@
  | false, true => @@M01@@
  | false, false => @@M00@@

/-- One letter of the rightward sweep: the pending letter is fixed (`s` in @@F@@, `c` in @@S@@) and a new one is pending. -/
theorem mstep (c x : Bool) (L R : Tape) :
    steps (mCost c x) ⟨app sL L, app [true, false, !x, false] R, stOf c⟩ =
      some ⟨app sL (app (letL c) L), R, stOf (c ^^ x)⟩ := by
  cases c <;> cases x <;> rfl

/-- The letters the rightward sweep fixes, from carry `c`. -/
def outs : Bool → List Bool → List Bool
  | _, [] => []
  | c, x :: w => c :: outs (c ^^ x) w

/-- The running XOR at the end. -/
def fin : Bool → List Bool → Bool
  | c, [] => c
  | c, x :: w => fin (c ^^ x) w

def mCostW : Bool → List Bool → Nat
  | _, [] => 0
  | c, x :: w => mCost c x + mCostW (c ^^ x) w

theorem msweep (w : List Bool) :
    ∀ (c : Bool) (L U : Tape), steps (mCostW c w) ⟨app sL L, app (true :: false :: imgs w) U, stOf c⟩ =
      some ⟨app sL (lets (outs c w) L), app [true, false] U, stOf (fin c w)⟩ := by
  induction w with
  | nil => intro c L U; rfl
  | cons x w ih =>
    intro c L U
    have e : app (true :: false :: imgs (x :: w)) U = app [true, false, !x, false] (app (true :: false :: imgs w) U) := by
      simp [imgs, imgL]
    rw [e]
    have h1 := mstep c x L (app (true :: false :: imgs w) U)
    have h2 := ih (c ^^ x) (app (letL c) L) U
    have := steps_seq trans h1 h2
    simpa [mCostW, outs, fin, lets, letL] using this

/-- The leftward sweep, the turn and the rightward sweep: from `K w u` the head arrives at `1 0 u` with every letter
but the last fixed and the last pending, in the state of the running XOR. -/
theorem sweeps (x1 x2 : Bool) (w : List Bool) (U : Tape) :
    steps (lcostW (x1 :: x2 :: w) + (startCost x1 x2 + mCostW (!x1 ^^ x2) w))
      ⟨lets (x1 :: x2 :: w) X0, cons false U, .@@L@@⟩ =
      some ⟨app sL (lets ((!x1) :: outs (!x1 ^^ x2) w) X0), app [true, false] U, stOf (fin (!x1 ^^ x2) w)⟩ := by
  have h1 := lsweep (x1 :: x2 :: w) X0 U
  have e1 : (⟨X0, cons false (app (imgs (x1 :: x2 :: w)) U), .@@L@@⟩ : Config) =
      ⟨app [true, true, false, false, false] blank, app (false :: (imgL x1 ++ [!x2, false])) (app (true :: false :: imgs w) U), .@@L@@⟩ := by
    rw [ones_blank]; simp [imgs, imgL]
  rw [e1] at h1
  have h2 := start x1 x2 blank (app (true :: false :: imgs w) U)
  have e2 : app (sL ++ letL (!x1) ++ [true, true, false, false]) blank = app sL (app (letL (!x1)) X0) := by
    rw [← ones_blank']; simp only [app_app, List.append_assoc]
  rw [e2] at h2
  have h3 := msweep w (!x1 ^^ x2) (app (letL (!x1)) X0) U
  have := steps_seq trans h1 (steps_seq trans h2 h3)
  simpa [lets, letL] using this

/-! ## The visit to the right end -/

/-- The statement about the right end: from `u`, with the head arriving in the state of carry `c`, the visit leaves
on the left in @@X@@, with the image of the pending letter (`s` for @@F@@, `c` for @@S@@) in front of the cells `u'`. -/
def Visit (u : List Bool) (c : Bool) (u' : List Bool) : Prop :=
  ∃ fuel pad n, MR.lrun trans fuel 0 sL (true :: false :: (u ++ List.replicate pad false)) (stOf c) =
    some (.exL n (false :: (imgL c ++ u')) .@@X@@)

/-- The right end of the run at step @@N0@@ (bulk `s s`). -/
def u0 : List Bool := @@U0@@

/-- The right ends reachable from the run's, with a free bit every round trip. -/
inductive Reach : List Bool → Prop
  | init : Reach u0
  | next {u u' : List Bool} (c : Bool) : Reach u → Visit u c u' → Reach u'

/-- **The open statement**: every reachable right end, in both states, makes a visit of that form. -/
def EndSafe : Prop := ∀ u, Reach u → ∀ c : Bool, ∃ u', Visit u c u'

/-- The step after the visit, seen from the next checkpoint: `K o u'` with the last letter `f` of `o` swept
reaches, one step later, where the visit leaves. -/
theorem back (P : List Bool) (f : Bool) (u' : List Bool) :
    steps ((if f then @@LS1@@ else @@LS0@@) + 1) (K (P ++ [f]) u') =
      some (lcfg (lets P X0) (app (false :: (imgL f ++ u')) blank) .@@X@@) := by
  have e : lets (P ++ [f]) X0 = app (letL f) (lets P X0) := by
    rw [lets_append]; rfl
  have h1 := lsweep_letter f (lets P X0) (app u' blank)
  have h2 : steps 1 (⟨lets P X0, cons false (app (imgL f) (app u' blank)), .@@L@@⟩ : Config) =
      some (lcfg (lets P X0) (app (false :: (imgL f ++ u')) blank) .@@X@@) := by
    simp [app_app]; rfl
  unfold K; rw [e]
  exact steps_seq trans h1 h2

theorem app_pad (u : List Bool) (pad : Nat) : app (u ++ List.replicate pad false) blank = app u blank := by
  rw [← app_app, MR.app_replicate_false_blank]

/-- One round trip: from `K w u`, with a bulk of at least two letters and a right end whose visit is as `Visit`
says, the run meets the run from `K o u'`, a bulk of the same length. -/
theorem round (x1 x2 : Bool) (w u : List Bool) (h : ∀ c, ∃ u', Visit u c u') :
    ∃ o u' a d x, o.length = w.length + 2 ∧ Visit u (fin (!x1 ^^ x2) w) u' ∧ d < a ∧
      steps a (K (x1 :: x2 :: w) u) = some x ∧ steps d (K o u') = some x := by
  obtain ⟨u', fuel, pad, n, hv⟩ := h (fin (!x1 ^^ x2) w)
  have hs := MR.lrun_sound trans fuel 0 sL _ _ _ hv
  simp only [MR.LRSpec, Nat.sub_zero] at hs
  have h1 := sweeps x1 x2 w (app u blank)
  have h2 := hs (lets ((!x1) :: outs (!x1 ^^ x2) w) X0) blank
  have ep : app (true :: false :: (u ++ List.replicate pad false)) blank = app (true :: false :: u) blank := by
    simp only [app_cons, app_pad]
  rw [ep] at h2
  have e : app [true, false] (app u blank) = app (true :: false :: u) blank := by simp [app_app]
  rw [e] at h1
  refine ⟨((!x1) :: outs (!x1 ^^ x2) w) ++ [fin (!x1 ^^ x2) w], u', _, (if fin (!x1 ^^ x2) w then @@LS1@@ else @@LS0@@) + 1, _, ?_,
    ⟨fuel, pad, n, hv⟩, ?_, steps_seq trans h1 h2, back _ _ u'⟩
  · have : (outs (!x1 ^^ x2) w).length = w.length := by
      clear hv hs h1 h2 e; generalize (!x1 ^^ x2) = c; induction w generalizing c with
      | nil => rfl
      | cons x w ih => simp [outs, ih]
    simp only [List.length_append, List.length_cons, List.length_nil, this]
  · have : @@SMIN@@ ≤ startCost x1 x2 := by cases x1 <;> cases x2 <;> decide
    split <;> omega

/-! ## Never halting -/

/-- Two runs that meet: if from every configuration in `P` the run meets, at some point, a later point of the run
from another configuration in `P`, then no configuration in `P` halts. -/
theorem never_of_meet (P : Config → Prop)
    (h : ∀ c, P c → ∃ c' a d x, P c' ∧ d < a ∧ TM.steps trans a c = some x ∧ TM.steps trans d c' = some x) :
    ∀ n c, P c → ∃ c', TM.steps trans n c = some c' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hc
    obtain ⟨c', a, d, x, hc', hda, ha, hd⟩ := h c hc
    by_cases hn : n ≤ a
    · obtain ⟨y, hy⟩ := steps_le trans (a := n) (b := a - n) (by rw [Nat.add_sub_cancel' hn]; exact ha)
      exact ⟨y, hy⟩
    · obtain ⟨y, hy⟩ := ih (d + (n - a)) (by omega) c' hc'
      have e1 := Sync.steps_add trans d (n - a) c'
      rw [hd, hy] at e1
      have e2 := Sync.steps_add trans a (n - a) c
      rw [ha] at e2
      refine ⟨y, ?_⟩
      have : a + (n - a) = n := by omega
      rw [this] at e2
      rw [e2]; simpa using e1.symm

/-- The run reaches the first checkpoint. -/
theorem init_K : steps @@N0@@ init = some (K [true, true] u0) := by
  have h := blank_reaches trans (n := @@N0@@) (q := St.A)
    (c := ⟨@@FL@@,
            @@FR@@, .@@L@@⟩) (by decide)
  show TM.steps trans @@N0@@ (blankCfg St.A) = _
  rw [h]
  simp only [FCfg.toCfg, K, u0, lets, X0, sL, app_cons, app_nil, cons_false_blank, ite_true]

/-- **The reduction.**  If every right end that the end-layer can reach under any bits from the bulk makes a clean
visit (`EndSafe`), the machine never halts from blank tape. -/
theorem endSafe_never_halts (hE : EndSafe) : ¬ HaltsFromBlank := by
  let P : Config → Prop := fun c => ∃ w u, 2 ≤ w.length ∧ Reach u ∧ c = K w u
  have hP : ∀ c, P c → ∃ c' a d x, P c' ∧ d < a ∧ TM.steps trans a c = some x ∧ TM.steps trans d c' = some x := by
    rintro c ⟨w, u, hw, hu, rfl⟩
    match w, hw with
    | x1 :: x2 :: w', _ =>
      obtain ⟨o, u', a, d, x, hlen, hv, hda, ha, hd⟩ := round x1 x2 w' u (hE u hu)
      exact ⟨K o u', a, d, x, ⟨o, u', by omega, Reach.next _ hu hv, rfl⟩, hda, ha, hd⟩
  have hK : P (K [true, true] u0) := ⟨_, _, by decide, Reach.init, rfl⟩
  apply not_halts_of_forall
  intro n
  by_cases hn : n ≤ @@N0@@
  · exact steps_le trans (a := n) (b := @@N0@@ - n) (by rw [Nat.add_sub_cancel' hn]; exact init_K)
  · obtain ⟨y, hy⟩ := never_of_meet P hP (n - @@N0@@) _ hK
    have e := Sync.steps_add trans @@N0@@ (n - @@N0@@) init
    rw [Nat.add_sub_cancel' (by omega)] at e
    have i : TM.steps trans @@N0@@ init = some (K [true, true] u0) := init_K
    exact ⟨y, by rw [e, i]; simpa using hy⟩

end @@NS@@
'''

if __name__ == "__main__":
    main(sys.argv)
