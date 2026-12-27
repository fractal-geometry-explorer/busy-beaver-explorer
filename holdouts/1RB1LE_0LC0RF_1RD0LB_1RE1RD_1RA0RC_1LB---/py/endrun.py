"""Generate lean/EndRun.lean and lean/BoundRun.lean (with check_big.sh) for 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---,
1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---, 1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD--- and
1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---: a checked run of whole round trips on the checkpoints of
lean/EndReduce.lean (py/endreduce.py), the bulk kept as one number, the right end run cell by cell.

usage:
  python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/endrun.py write          # write the files
  python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/endrun.py proto [R]      # the same run in Python

The state names, the exit state of a visit and the step of the first checkpoint come from py/endreduce.py (`facts`).
The number of round trips and the step bound of BoundRun.lean are in `BOUNDS`; the bound is the checker's own sum
(`go`), found by running it once (`#eval go R 2 3 u0 0` with compiled code), rounded down.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import endreduce as E  # noqa: E402

HOLD = os.path.normpath(os.path.join(HERE, "..", ".."))
MACHINES = ["1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---", "1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---",
            "1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---", "1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---"]
# round trips, step bound (rounded down from the checker's sum)
BOUNDS = {MACHINES[0]: (1000000, 4900000000000), MACHINES[1]: (1000000, 4900000000000),
          MACHINES[2]: (1000000, 4900000000000), MACHINES[3]: (1000000, 4900000000000)}


# The two mirrored machines: EndRun.lean for the twin's table started in F, in the copy folder P<id>/, and BoundRun.lean
# in the machine's own lean/, which reads the run in the mirror (`mirror_steps` of its XorMirror.lean).
MBOUNDS = {mm: (1000000, 4900000000000) for mm in E.MIRRORED}


def fill(tmpl, m, q0=0, bounds=None, extra=None):
    f = E.facts(m, q0=q0)
    f.update(extra or {})
    f["NS"], f["MACHINE"] = E.namespace(m), m
    f["R"], f["B"] = (bounds or BOUNDS)[m]
    out = tmpl
    for k, v in f.items():
        out = out.replace("@@%s@@" % k, str(v))
    assert "@@" not in out, m
    return out


def proto(m, rounds):
    """The checker `go` in Python: bulk size, longest right end, and the step sum (plus N0)."""
    t = E.table(m)
    first, second, left = [ord(c) - 65 for c in E.STATES[m]]
    X = ord(E.facts(m)["X"]) - 65
    n0, _, _, w, u = E.first_checkpoint(m)
    tot, longest = n0, 0
    for _ in range(rounds):
        v, i = [], 0
        while len(u) >= i + 4 and u[i + 1:i + 4] == [0, 1, 0]:
            v.append(1 - u[i])
            i += 4
        r = u[i:]
        o, c = [], 1
        for x in w + v:
            c ^= x
            o.append(1 - c)
        res = E.lrun(t, E.SL, [1, 0] + r + [0] * 64, first if o[-1] else second)
        assert res[0] == "exL" and res[3] == X and res[2][:5] == [0] + E.img(o[-1]), res[:2]
        u = res[2][5:]
        while u and u[-1] == 0:
            u.pop()
        tot += max(10 * len(w) + res[1] - 2, 0)
        longest = max(longest, len(u))
        w = o
    return len(w), longest, tot


def main(argv):
    if argv[1:2] == ["write"]:
        for m in MACHINES:
            d = os.path.join(HOLD, m, "lean")
            for name, tmpl in (("EndRun.lean", RUN), ("BoundRun.lean", BOUND), ("check_big.sh", BIG)):
                with open(os.path.join(d, name), "w") as fh:
                    fh.write(fill(tmpl, m))
            os.chmod(os.path.join(d, "check_big.sh"), 0o755)
            print("wrote", d)
        for mm, m in E.MIRRORED.items():
            d, pd = os.path.join(HOLD, mm, "lean"), E.pdir(mm)
            b = {m: MBOUNDS[mm]}
            with open(os.path.join(d, pd, "EndRun.lean"), "w") as fh:
                fh.write(E.start_in(fill(RUN, m, E.MIRROR_START, b), "F", pd, define=False))
            out = fill(MBOUND, m, E.MIRROR_START, b, {"PD": pd, "MNS": E.namespace(mm), "MM": mm})
            with open(os.path.join(d, "BoundRun.lean"), "w") as fh:
                fh.write(out)
            with open(os.path.join(d, "check_big.sh"), "w") as fh:
                fh.write(fill(MBIG, m, E.MIRROR_START, b, {"PD": pd}))
            os.chmod(os.path.join(d, "check_big.sh"), 0o755)
            print("wrote", d)
    elif argv[1:2] == ["proto"]:
        n = int(argv[2]) if len(argv) > 2 else 1000
        for m in MACHINES:
            print(m, "bulk, longest right end, steps:", proto(m, n))
    else:
        print(__doc__)


RUN = r'''import EndReduce

/-!
# A checked run of whole round trips: the bulk as one number, the right end cell by cell

The checkpoints `K w u` of `EndReduce.lean` keep the bulk `w` at two letters and put everything else, including the
regular groups that the right end has already emitted, into the right end `u`; a visit then sweeps all of it cell by
cell.  Here the leading letters of `u` are moved into the bulk at every round trip (`round2`): when `u` starts with
the images `imgs v` of some letters (cells `b 0 1 0`), the rightward sweep crosses them by `msweep` just as it crosses
the bulk, so only the rest `r` of `u` needs a visit, and the next bulk is the running XOR of `w ++ v`.

The bulk is kept as a number whose bits are the letters (`toL`), so one round trip of the bulk is a few operations on
big numbers: the running XOR by doubling (`pxd`, `pxd_spec`: shifts by 1, 2, 4, ... and XOR), then a complement
(`nb_eq`).  The right end `r` (some tens of cells) is run by the bounded simulator `MR.lrun`.  `go` iterates and adds
up a lower bound on the steps of every round trip (`10 * N + n - 2` for a bulk of N letters and a visit of n steps;
the true count is about twice the first term), and `go_sound` turns a successful run into "the machine has not halted
after this many steps".

Generated by `py/endrun.py` in the folder of 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---; do not edit by hand.
-/

namespace @@NS@@

open TM

/-! ## The new bulk as a list -/

/-- The letters fixed by the rightward sweep from carry `c`, then the final carry. -/
def scan (c : Bool) (l : List Bool) : List Bool := outs c l ++ [fin c l]

theorem scan_cons (c x : Bool) (l : List Bool) : scan c (x :: l) = c :: scan (c ^^ x) l := by
  simp [scan, outs, fin]

theorem outs_append : ∀ (c : Bool) (a b : List Bool), outs c (a ++ b) = outs c a ++ outs (fin c a) b
  | c, [], b => rfl
  | c, x :: a, b => by simp [outs, fin, outs_append (c ^^ x) a b]

theorem fin_append : ∀ (c : Bool) (a b : List Bool), fin c (a ++ b) = fin (fin c a) b
  | c, [], b => rfl
  | c, x :: a, b => by simp [fin, fin_append (c ^^ x) a b]

/-- The first `n` values of `f` as a list. -/
def toL : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n + 1, f => f 0 :: toL n (fun i => f (i + 1))

theorem toL_length : ∀ n f, (toL n f).length = n
  | 0, _ => rfl
  | n + 1, f => by simp [toL, toL_length n]

theorem toL_congr : ∀ (n : Nat) (f g : Nat → Bool), (∀ i, i < n → f i = g i) → toL n f = toL n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [toL]
    rw [h 0 (by omega), toL_congr n _ _ (fun i hi => h (i + 1) (by omega))]

theorem toL_append : ∀ (n m : Nat) (f g : Nat → Bool),
    toL n f ++ toL m g = toL (n + m) (fun i => if i < n then f i else g (i - n))
  | 0, m, f, g => by simp [toL]
  | n + 1, m, f, g => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [toL, List.cons_append]
    rw [toL_append n m]
    congr 1
    apply toL_congr
    intro i _
    simp only [show (i + 1 < n + 1) = (i < n) by simp, show i + 1 - (n + 1) = i - n by omega]

/-- The XOR of the first `i` values of `f`. -/
def preX (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | i + 1 => preX f i ^^ f i

theorem preX_succ' (f : Nat → Bool) : ∀ i, preX f (i + 1) = (f 0 ^^ preX (fun j => f (j + 1)) i)
  | 0 => by simp [preX]
  | i + 1 => by
    rw [preX, preX_succ' f i]; simp [preX]

theorem scan_toL : ∀ (m : Nat) (c : Bool) (f : Nat → Bool), scan c (toL m f) = toL (m + 1) (fun i => c ^^ preX f i)
  | 0, c, f => by simp [scan, toL, outs, fin, preX]
  | m + 1, c, f => by
    rw [toL, scan_cons, scan_toL m]
    simp only [toL, preX, Bool.false_xor, Bool.xor_false]
    congr 1; congr 1
    apply toL_congr
    intro i _
    rw [show (preX f i ^^ f i) = preX f (i + 1) from rfl, preX_succ']
    simp only [Bool.xor_assoc]

/-- The bulk after a round trip, as a function of the bits `g` of `w ++ v`: the complement of the running XOR. -/
theorem nb_eq (N : Nat) (g : Nat → Bool) (hN : 1 ≤ N) :
    scan (!g 0) (toL (N - 1) (fun i => g (i + 1))) = toL N (fun i => !preX g (i + 1)) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [show M + 1 - 1 = M by omega, scan_toL]
  apply toL_congr
  intro i _
  rw [preX_succ']; cases g 0 <;> simp

/-! ## The running XOR of a number by doubling -/

/-- The XOR of `g` over the window `(i + 1 - m, i]`. -/
def win (g : Nat → Bool) (i m : Nat) : Bool := preX g (i + 1) ^^ preX g (i + 1 - m)

theorem win_dbl (g : Nat → Bool) (i s : Nat) :
    (win g i s ^^ (decide (i ≥ s) && win g (i - s) s)) = win g i (2 * s) := by
  unfold win
  by_cases h : s ≤ i
  · simp only [show i ≥ s from h, decide_true, Bool.true_and, show i - s + 1 = i + 1 - s by omega,
      show i + 1 - s - s = i + 1 - 2 * s by omega]
    cases preX g (i + 1) <;> cases preX g (i + 1 - s) <;> simp
  · simp only [show ¬ i ≥ s from h, decide_false, Bool.false_and, Bool.xor_false,
      show i + 1 - s = 0 by omega, show i + 1 - 2 * s = 0 by omega]

/-- Doubling: after the shifts `s, 2s, 4s, ...` the low `N` bits are running XORs (`M = 2 ^ N`). -/
def pxd (N M : Nat) : Nat → Nat → Nat → Nat
  | 0, _, X => X
  | k + 1, s, X => if N ≤ s then X else pxd N M k (2 * s) ((X ^^^ (X <<< s)) % M)

theorem pxd_spec (N : Nat) (g : Nat → Bool) :
    ∀ (k s X : Nat), (∀ i, i < N → X.testBit i = win g i s) → N ≤ s * 2 ^ k →
      ∀ i, i < N → (pxd N (2 ^ N) k s X).testBit i = preX g (i + 1)
  | 0, s, X, hX, hk, i, hi => by
    simp only [pxd]; rw [hX i hi]; simp [win, preX, show i + 1 - s = 0 by simp at hk; omega]
  | k + 1, s, X, hX, hk, i, hi => by
    simp only [pxd]
    split
    · rw [hX i hi]; simp [win, preX, show i + 1 - s = 0 by omega]
    · apply pxd_spec N g k (2 * s) _ _ (by
        rw [Nat.pow_succ] at hk
        have : s * (2 ^ k * 2) = 2 * s * 2 ^ k := by rw [Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm s 2]
        omega) i hi
      intro j hj
      rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_shiftLeft, hX j hj]
      simp only [show decide (j < N) = true by simp [hj], Bool.true_and]
      by_cases hjs : j ≥ s
      · rw [hX (j - s) (by omega)]; exact win_dbl g j s
      · rw [← win_dbl g j s]; simp [hjs]

/-- The letters of a list as a number. -/
def ofL : List Bool → Nat
  | [] => 0
  | b :: l => 2 * ofL l + (if b then 1 else 0)

theorem ofL_bit : ∀ (l : List Bool) (i : Nat), i < l.length → (ofL l).testBit i = l[i]!
  | [], i, h => by simp at h
  | b :: l, 0, _ => by cases b <;> simp [ofL, Nat.testBit_zero]
  | b :: l, i + 1, h => by
    rw [Nat.testBit_succ]
    have : (2 * ofL l + (if b then 1 else 0)) / 2 = ofL l := by cases b <;> simp <;> omega
    simp only [ofL, this]
    rw [ofL_bit l i (by simp at h; omega)]; simp

theorem toL_getElem : ∀ (l : List Bool) (f : Nat → Bool), (∀ i, i < l.length → f i = l[i]!) → toL l.length f = l
  | [], _, _ => rfl
  | b :: l, f, h => by
    simp only [List.length_cons, toL]
    rw [h 0 (by simp), toL_getElem l _ (fun i hi => by rw [h (i + 1) (by simp; omega)]; simp)]
    simp

/-- The bits of the bulk, then the absorbed letters. -/
theorem toL_absorb (N W : Nat) (v : List Bool) :
    toL N W.testBit ++ v = toL (N + v.length) ((W % 2 ^ N ||| ofL v <<< N).testBit) := by
  have hv : v = toL v.length (fun i => (ofL v).testBit i) := (toL_getElem v _ (fun i hi => ofL_bit v i hi)).symm
  conv => lhs; rw [hv]
  rw [toL_append]
  apply toL_congr
  intro i _
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases h : i < N
  · simp [h, show ¬ i ≥ N by omega]
  · simp [h, show i ≥ N by omega]

/-! ## Absorbing letters from the right end -/

/-- The leading letter images of a right end (with fuel), and the rest. -/
def split : Nat → List Bool → List Bool × List Bool
  | 0, u => ([], u)
  | k + 1, b :: false :: true :: false :: r => let p := split k r; ((!b) :: p.1, p.2)
  | _ + 1, u => ([], u)

theorem split_eq : ∀ (k : Nat) (u : List Bool), imgs (split k u).1 ++ (split k u).2 = u
  | 0, u => rfl
  | k + 1, u => by
    unfold split
    split
    all_goals first
      | rfl
      | (simp only [imgs, imgL, Bool.not_not, List.cons_append, List.nil_append]; rw [split_eq])

/-- Trailing blank cells dropped. -/
def trim : List Bool → List Bool
  | [] => []
  | b :: l => if trim l = [] ∧ b = false then [] else b :: trim l

theorem trim_app : ∀ l : List Bool, app (trim l) blank = app l blank
  | [] => rfl
  | b :: l => by
    simp only [trim]
    split
    · rename_i h; obtain ⟨h1, rfl⟩ := h
      rw [app_cons, ← trim_app l, h1]; simp [cons_false_blank]
    · rw [app_cons, app_cons, trim_app l]

/-! ## One round trip with the letters of the right end moved into the bulk -/

theorem lcostW_ge : ∀ w : List Bool, 6 * w.length ≤ lcostW w
  | [] => by simp [lcostW]
  | z :: zs => by have := lcostW_ge zs; simp only [lcostW, List.length_cons]; split <;> omega

theorem mCostW_ge : ∀ (c : Bool) (w : List Bool), 4 * w.length ≤ mCostW c w
  | _, [] => by simp [mCostW]
  | c, x :: w => by
    have := mCostW_ge (c ^^ x) w
    have : 4 ≤ mCost c x := by cases c <;> cases x <;> decide
    simp only [mCostW, List.length_cons]; omega

theorem round2 (x1 x2 : Bool) (w v r r' : List Bool) (fuel pad n : Nat)
    (hr : MR.lrun trans fuel 0 sL (true :: false :: (r ++ List.replicate pad false))
      (stOf (fin (fin (!x1 ^^ x2) w) v)) = some (.exL n (false :: (imgL (fin (fin (!x1 ^^ x2) w) v) ++ r')) .@@X@@)) :
    ∃ a d x, d + (10 * (w.length + 2) + n - 2) ≤ a ∧ steps a (K (x1 :: x2 :: w) (imgs v ++ r)) = some x ∧
      steps d (K (scan (!x1) (x2 :: (w ++ v))) r') = some x := by
  have h1 := sweeps x1 x2 w (app (imgs v ++ r) blank)
  have e1 : app [true, false] (app (imgs v ++ r) blank) = app (true :: false :: imgs v) (app r blank) := by
    simp [app_app]
  rw [e1] at h1
  have h2 := msweep v (fin (!x1 ^^ x2) w) (lets ((!x1) :: outs (!x1 ^^ x2) w) X0) (app r blank)
  have hs := MR.lrun_sound trans fuel 0 sL _ _ _ hr
  simp only [MR.LRSpec, Nat.sub_zero] at hs
  have h3 := hs (lets (outs (fin (!x1 ^^ x2) w) v) (lets ((!x1) :: outs (!x1 ^^ x2) w) X0)) blank
  have ep : app (true :: false :: (r ++ List.replicate pad false)) blank = app [true, false] (app r blank) := by
    simp only [app_cons, app_pad, app_nil]
  rw [ep] at h3
  have h4 := back ((!x1) :: outs (!x1 ^^ x2) w ++ outs (fin (!x1 ^^ x2) w) v) (fin (fin (!x1 ^^ x2) w) v) r'
  rw [lets_append] at h4
  have eK : (K (x1 :: x2 :: w) (imgs v ++ r)) = ⟨lets (x1 :: x2 :: w) X0, cons false (app (imgs v ++ r) blank), .@@L@@⟩ := rfl
  have eB : (!x1) :: outs (!x1 ^^ x2) w ++ outs (fin (!x1 ^^ x2) w) v ++ [fin (fin (!x1 ^^ x2) w) v] =
      scan (!x1) (x2 :: (w ++ v)) := by
    rw [scan_cons, scan, outs_append, fin_append]; simp
  rw [eB] at h4
  refine ⟨_, _, _, ?_, by rw [eK]; exact steps_seq trans h1 (steps_seq trans h2 h3), h4⟩
  have := lcostW_ge (x1 :: x2 :: w)
  have := mCostW_ge (!x1 ^^ x2) w
  have : 15 ≤ startCost x1 x2 := by cases x1 <;> cases x2 <;> decide
  simp only [List.length_cons] at *
  split <;> omega

/-! ## The checker -/

/-- The bulk after a round trip: `N` letters (the low bits of `W`) and the absorbed letters `v`. -/
def nbulk (N W : Nat) (v : List Bool) : Nat :=
  pxd (N + v.length) (2 ^ (N + v.length)) (N + v.length) 1 (W % 2 ^ N ||| ofL v <<< N) ^^^ (2 ^ (N + v.length) - 1)

theorem nbulk_bits (N W : Nat) (v : List Bool) : ∀ i, i < N + v.length →
    (nbulk N W v).testBit i = !preX (W % 2 ^ N ||| ofL v <<< N).testBit (i + 1) := by
  intro i hi
  rw [nbulk, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, pxd_spec (N + v.length) (W % 2 ^ N ||| ofL v <<< N).testBit (N + v.length) 1 _ ?_ ?_ i hi]
  · simp [hi]
  · intro j _
    simp only [win, preX, show j + 1 - 1 = j by omega]
    generalize (W % 2 ^ N ||| ofL v <<< N).testBit j = a
    generalize preX (W % 2 ^ N ||| ofL v <<< N).testBit j = b
    cases a <;> cases b <;> rfl
  · rw [Nat.one_mul]; exact Nat.le_of_lt Nat.lt_two_pow_self

/-- One round trip on a bulk of `N` letters (the low bits of `W`) and a right end `u`: the new bulk size, bulk,
right end, and a lower bound on the steps. -/
def rnd (N W : Nat) (u : List Bool) : Option (Nat × Nat × List Bool × Nat) :=
  match split u.length u with
  | (v, r) =>
    let B := nbulk N W v
    let c := B.testBit (N + v.length - 1)
    match MR.lrun trans 1000000 0 sL (true :: false :: (r ++ List.replicate 64 false)) (stOf c) with
    | some (.exL n R .@@X@@) =>
      if R.take 5 = false :: imgL c then some (N + v.length, B, trim (R.drop 5), 10 * N + n - 2) else none
    | _ => none

theorem toL_get? : ∀ (n : Nat) (f : Nat → Bool) (i : Nat), i < n → (toL n f)[i]? = some (f i)
  | 0, _, _, h => by omega
  | n + 1, f, 0, _ => rfl
  | n + 1, f, i + 1, h => by simp only [toL, List.getElem?_cons_succ]; exact toL_get? n _ i (by omega)

theorem rnd_sound (N W : Nat) (u : List Bool) (N' W' : Nat) (u' : List Bool) (g : Nat) (hN : 2 ≤ N)
    (h : rnd N W u = some (N', W', u', g)) :
    2 ≤ N' ∧ ∃ a d x, d + g ≤ a ∧ steps a (K (toL N W.testBit) u) = some x ∧
      steps d (K (toL N' W'.testBit) u') = some x := by
  unfold rnd at h
  rcases hp : split u.length u with ⟨v, r⟩
  rw [hp] at h
  dsimp only at h
  generalize hB : nbulk N W v = B at h
  generalize hZ : (W % 2 ^ N ||| ofL v <<< N) = Z at *
  have hbits : ∀ i, i < N + v.length → B.testBit i = !preX Z.testBit (i + 1) := by
    intro i hi; rw [← hB, nbulk_bits N W v i hi, hZ]
  have hwv : toL N W.testBit ++ v = toL (N + v.length) Z.testBit := by rw [← hZ]; exact toL_absorb N W v
  obtain ⟨M, hM⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have hw : toL N W.testBit = W.testBit 0 :: W.testBit 1 :: toL M (fun i => W.testBit (i + 2)) := by
    subst hM; rfl
  obtain ⟨K', hK'⟩ : ∃ K', N + v.length = K' + 1 := ⟨N + v.length - 1, by omega⟩
  have hz := hwv
  rw [hw, hK'] at hz
  simp only [toL, List.cons_append, List.cons.injEq] at hz
  obtain ⟨e0, hz⟩ := hz
  -- the new bulk as a list
  have hlist : scan (!W.testBit 0) (W.testBit 1 :: (toL M (fun i => W.testBit (i + 2)) ++ v)) =
      toL (N + v.length) B.testBit := by
    have e : toL (N + v.length - 1) (fun i => Z.testBit (i + 1)) = toL K' (fun i => Z.testBit (i + 1)) := by
      rw [hK']; rfl
    rw [hz, e0, ← e, nb_eq _ _ (by omega)]
    exact toL_congr _ _ _ (fun i hi => (hbits i hi).symm)
  -- its last letter is the carry of the visit
  have hc : fin (fin (!W.testBit 0 ^^ W.testBit 1) (toL M (fun i => W.testBit (i + 2)))) v =
      B.testBit (N + v.length - 1) := by
    have hl := congrArg List.getLast? hlist
    have gl : ∀ (a : Bool) (l : List Bool) (b : Bool), (a :: (l ++ [b])).getLast? = some b := by
      intro a l b; rw [← List.cons_append, List.getLast?_append]; simp
    rw [scan_cons, scan, gl] at hl
    rw [List.getLast?_eq_getElem?, toL_length, toL_get? _ _ _ (by omega)] at hl
    rw [← fin_append]; simpa using hl
  split at h
  next n R hres =>
    split at h
    next htake =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      have hR : R = false :: imgL (B.testBit (N + v.length - 1)) ++ R.drop 5 := by
        rw [← htake, List.take_append_drop]
      have hu : u = imgs v ++ r := by
        have := split_eq u.length u; rw [hp] at this; exact this.symm
      rw [← hc] at hR hres
      obtain ⟨a, d, x, hda, ha, hd⟩ := round2 (W.testBit 0) (W.testBit 1) (toL M (fun i => W.testBit (i + 2))) v r
        (R.drop 5) 1000000 64 n (by rw [hres]; congr 2)
      refine ⟨a, d, x, ?_, ?_, ?_⟩
      · rw [toL_length] at hda; omega
      · rw [hw, hu]; exact ha
      · have e : K (toL (N + v.length) B.testBit) (trim (R.drop 5)) = K (toL (N + v.length) B.testBit) (R.drop 5) := by
          simp only [K, trim_app]
        rw [e, ← hlist]; exact hd
    next => simp at h
  next => simp at h

/-- `k` round trips from bulk `W` (`N` letters) and right end `u`, adding up the steps. -/
def go : Nat → Nat → Nat → List Bool → Nat → Option Nat
  | 0, _, _, _, acc => some acc
  | k + 1, N, W, u, acc =>
    match rnd N W u with
    | some (N', W', u', g) => go k N' W' u' (acc + g)
    | none => none

theorem go_sound : ∀ (k N W : Nat) (u : List Bool) (acc T : Nat), go k N W u acc = some T → 2 ≤ N →
    ∀ t, t + acc ≤ T → ∃ c, steps t (K (toL N W.testBit) u) = some c
  | 0, N, W, u, acc, T, h, _, t, ht => by
    simp only [go, Option.some.injEq] at h
    exact ⟨_, by rw [show t = 0 by omega]; rfl⟩
  | k + 1, N, W, u, acc, T, h, hN, t, ht => by
    simp only [go] at h
    generalize hr : rnd N W u = res at h
    match res, h with
    | some (N', W', u', g), h =>
      obtain ⟨hN', a, d, x, hda, ha, hd⟩ := rnd_sound N W u N' W' u' g hN hr
      by_cases hta : t ≤ a
      · exact steps_le trans (a := t) (b := a - t) (by rw [Nat.add_sub_cancel' hta]; exact ha)
      · obtain ⟨y, hy⟩ := go_sound k N' W' u' (acc + g) T h hN' (d + (t - a)) (by omega)
        have hd' : TM.steps trans d (K (toL N' W'.testBit) u') = some x := hd
        have hy' : TM.steps trans (d + (t - a)) (K (toL N' W'.testBit) u') = some y := hy
        have ha' : TM.steps trans a (K (toL N W.testBit) u) = some x := ha
        have e1 := Sync.steps_add trans d (t - a) (K (toL N' W'.testBit) u')
        rw [hd', hy'] at e1
        have e2 := Sync.steps_add trans a (t - a) (K (toL N W.testBit) u)
        rw [ha', show a + (t - a) = t by omega] at e2
        exact ⟨y, show TM.steps trans t _ = _ by rw [e2]; exact e1.symm⟩
    | none, h => simp at h

/-- **No halt in `N0 + T` steps** when `k` round trips from the first checkpoint check out. -/
theorem no_halt_of_go (k T : Nat) (h : go k 2 3 u0 0 = some T) : ∀ t, t ≤ @@N0@@ + T → ∃ c, steps t init = some c := by
  intro t ht
  by_cases h1 : t ≤ @@N0@@
  · exact steps_le trans (a := t) (b := @@N0@@ - t) (by rw [Nat.add_sub_cancel' h1]; exact init_K)
  · have e3 : toL 2 (Nat.testBit 3) = [true, true] := by decide
    obtain ⟨y, hy⟩ := go_sound k 2 3 u0 0 T h (Nat.le_refl _) (t - @@N0@@) (by omega)
    rw [e3] at hy
    have e := Sync.steps_add trans @@N0@@ (t - @@N0@@) init
    rw [Nat.add_sub_cancel' (by omega)] at e
    have i : TM.steps trans @@N0@@ init = some (K [true, true] u0) := init_K
    exact ⟨y, show TM.steps trans t init = _ by rw [e, i]; simpa using hy⟩

end @@NS@@
'''

BOUND = r'''import EndRun

/-!
# No halt in the first @@B@@ steps (@@R@@ round trips of `EndRun.lean`)

`go` of `EndRun.lean` run for @@R@@ round trips from the first checkpoint, evaluated by `native_decide` with
compiled code loaded (`check_big.sh`).  Generated by `py/endrun.py` in the folder of
1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---; do not edit by hand.
-/

namespace @@NS@@

open TM

/-- The run of `k` round trips checks out and its step sum is at least `B`. -/
def okRun (k B : Nat) : Bool :=
  match go k 2 3 u0 0 with
  | some T => decide (B ≤ T)
  | none => false

theorem okRun_sound (k B : Nat) (h : okRun k B = true) : ∃ c, TM.steps trans (@@N0@@ + B) init = some c := by
  unfold okRun at h
  split at h
  · rename_i T hT
    exact no_halt_of_go k T hT _ (by simp at h; omega)
  · simp at h

theorem chk_run : okRun @@R@@ @@B@@ = true := by native_decide

/-- **No halt in the first @@N0@@ + @@B@@ steps.** -/
theorem run_long : ∃ c, TM.steps trans (@@N0@@ + @@B@@) init = some c := okRun_sound _ _ chk_run

end @@NS@@
'''

BIG = r'''#!/bin/bash
# The long run of EndRun.lean (BoundRun.lean, @@R@@ round trips), with compiled code loaded for native_decide
# (tools/lean/check_native.sh).  Written by py/endrun.py in the folder of 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Route.lean Sweep.lean Bulk.lean EndReduce.lean EndRun.lean" BoundRun.lean
'''

MBOUND = r'''import XorMirror
import @@PD@@.EndRun

/-!
# No halt in the first @@B@@ steps (@@R@@ round trips, read in the mirror)

The run of @@MM@@ from blank tape is the run of the table of @@MACHINE@@ (copied in `@@PD@@/`) started in F, read in a
mirror (`mirror_steps` of `XorMirror.lean`).  `@@PD@@/EndRun.lean` is the checked simulator of whole round trips of
1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB--- for that table and start; here it runs for @@R@@ round trips, evaluated by
`native_decide` with compiled code loaded (`check_big.sh`).  Generated by `py/endrun.py` in the folder of
1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---; do not edit by hand.
-/

namespace @@NS@@

open TM

/-- The run of `k` round trips from the first checkpoint (blank tape in F) checks out and its step sum is at least `B`. -/
def okRun (k B : Nat) : Bool :=
  match go k 2 3 u0 0 with
  | some T => decide (B ≤ T)
  | none => false

theorem okRun_sound (k B : Nat) (h : okRun k B = true) : ∃ c, TM.steps trans (@@N0@@ + B) initF = some c := by
  unfold okRun at h
  split at h
  · rename_i T hT
    exact no_halt_of_go k T hT _ (by simp at h; omega)
  · simp at h

theorem chk_run : okRun @@R@@ @@B@@ = true := by native_decide

end @@NS@@

namespace @@MNS@@

open TM

/-- **No halt in the first @@N0@@ + @@B@@ steps.** -/
theorem run_long : ∃ c, TM.steps trans (@@N0@@ + @@B@@) init = some c := by
  obtain ⟨c, h⟩ := @@NS@@.okRun_sound _ _ @@NS@@.chk_run
  have e := mirror_steps (@@N0@@ + @@B@@) (TM.blankCfg @@NS@@.St.F)
  have hm : mirrorCfg φx (TM.blankCfg @@NS@@.St.F) = init := TM.mirrorCfg_blank φx _
  have h' : @@NS@@.steps (@@N0@@ + @@B@@) (TM.blankCfg @@NS@@.St.F) = some c := h
  rw [hm, h'] at e
  -- stated with `TM.steps` so that nothing unfolds the run of @@B@@ steps
  have e' : TM.steps trans (@@N0@@ + @@B@@) init = Option.map (mirrorCfg φx) (some c) := e
  exact ⟨mirrorCfg φx c, by rw [e']; rfl⟩

end @@MNS@@
'''

MBIG = r'''#!/bin/bash
# The long run of @@PD@@/EndRun.lean read in the mirror (BoundRun.lean, @@R@@ round trips), with compiled code loaded
# for native_decide (tools/lean/check_native.sh).  Written by py/endrun.py in the folder of
# 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean @@PD@@/Machine.lean @@PD@@/Sweep.lean @@PD@@/Bulk.lean XorMirror.lean @@PD@@/EndReduce.lean @@PD@@/EndRun.lean" BoundRun.lean
'''

if __name__ == "__main__":
    main(sys.argv)
