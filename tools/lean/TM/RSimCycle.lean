import TM.RSim

/-!
# Shifted cycles on the checked accelerated simulator: non-halting proofs

`TM/RSim.lean` proves runs of rsim, including its *jumps*: a family `T` whose counts are linear forms, run for one
period symbolically to `shift T`, gives many periods at once.  A jump there always has a count that shrinks (the
variable `y`), so it ends.

This file handles the other case, the one busycoq pull requests 143 and 145 close their proofs with: a period after
which **no count is smaller**, and some count larger.  Then the counts are `a + b·x` only (`noY`), and one checked
symbolic period from `T` to `shift T` is `T` at `x` reaching `T` at `x + 1`, for every `x` (`den_shift0`).  If the
period takes at least one step, the run from `T` at `0` goes on forever (`forever_of_cycle`).

The search (`runC`) is rsim's run (`stepRun`) with one more check at each sample point: among the recent samples
with the same signature, a period whose count changes are all `≥ 0` and not all `0`, constant over two periods, is
checked symbolically (`tryCycle`, the same `symRun` as a jump uses).  Which periods are tried is unverified search;
only a checked period gives the result `cycle_ok`: the machine never halts from blank tape.

Large counts all behave alike: the symbolic run is valid for every `x`, so the period can only use the counts it
grows through `≥` tests on their constant parts.  Parts of the tape the period never reads stay as they are (their
runs are constants in `T`), which is the opaque deep part of PR 143's `hasRefFC`, here with no extra lemma.
-/

namespace TM
namespace RS

variable {Q : Type}

/-! ## One variable -/

/-- Every count of the side is `a + b·x` (no `y`). -/
def noYSide (s : Side) : Bool := s.all (fun it => it.2.c == 0)

def SCfg.noY (c : SCfg Q) : Bool := noYSide c.L && noYSide c.R

theorem Lin.ev_shift0 (x : Nat) (n : Lin) (h : n.c = 0) : n.shift.ev (x, 0) = n.ev (x + 1, 0) := by
  simp only [Lin.shift, Lin.ev, h]; rw [Nat.mul_succ]; omega

theorem den_shiftSide0 (x : Nat) : ∀ (s : Side), noYSide s = true → den (x, 0) (shiftSide s) = den (x + 1, 0) s
  | [], _ => rfl
  | (w, n) :: s, h => by
    simp only [noYSide, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [shiftSide, List.map_cons, den_cons] at *
    rw [Lin.ev_shift0 x n h.1]
    have := den_shiftSide0 x s (by simpa [noYSide] using h.2)
    simp only [shiftSide] at this
    rw [this]

theorem SCfg.den_shift0 (x : Nat) (c : SCfg Q) (h : c.noY = true) : c.shift.den (x, 0) = c.den (x + 1, 0) := by
  simp only [SCfg.noY, Bool.and_eq_true] at h
  simp only [SCfg.shift, SCfg.den, den_shiftSide0 x _ h.1, den_shiftSide0 x _ h.2]

section
variable (δ : Q → Bool → Option (Bool × Dir × Q))

/-- **Shifted cycle.** One period from `T` to `shift T`, at least one step long, with no count shrinking: the run
from `T` at any `x` is defined for every length. -/
theorem forever_of_cycle {T : SCfg Q} {s : Lin} (hT : OK δ T T.shift s) (hy : T.noY = true) (hs : 1 ≤ s.a) :
    ∀ (n x : Nat), ∃ c', steps δ n (T.den (x, 0)) = some c' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro x
    have h1 := hT (x, 0)
    rw [SCfg.den_shift0 x T hy] at h1
    have hpos : 1 ≤ s.ev (x, 0) := by simp only [Lin.ev]; omega
    by_cases hn : n ≤ s.ev (x, 0)
    · have e : s.ev (x, 0) = n + (s.ev (x, 0) - n) := by omega
      rw [e] at h1
      exact steps_le δ h1
    · obtain ⟨c', hc'⟩ := ih (n - s.ev (x, 0)) (by omega) (x + 1)
      have := steps_seq δ h1 hc'
      rw [show s.ev (x, 0) + (n - s.ev (x, 0)) = n by omega] at this
      exact ⟨c', this⟩

end

/-! ## The search -/

section Run
variable [DecidableEq Q] [Hashable Q] (δ : Q → Bool → Option (Bool × Dir × Q))

/-- Every length of the run from `start` is defined. -/
def Forever (start : Cfg Q) : Prop := ∀ n, ∃ c', steps δ n start = some c'

/-- Check the period `P` (in samples) with count changes `d ≥ 0`, `m` periods at a time. Returns the proof, or the
period of a crossing whose count was not divisible (`0` if none). -/
def tryCycleM {start : Cfg Q} (st : RunSt δ start) (P : Nat) (d : Array Int) (m : Nat) :
    Option (PLift (Forever δ start)) × Nat × Ctx δ :=
  let counts := (shape st.c).2
  let fs : Array Lin := (Array.range counts.size).map (fun k => ⟨counts.getD k 0, m * (d.getD k 0).toNat, 0⟩)
  let T := symCfg st.c fs
  if hc : T.inst (0, 0) = st.c then
    if hy : T.noY = true then
      let r := symRun δ T.shift T 4000000 (2 * m * P + 4) st.ctx T (Lin.k 0) (OK.refl δ T)
      match r.2.1 with
      | none => (none, r.2.2, r.1)
      | some ⟨s, hs⟩ =>
        if h1 : 1 ≤ s.a then
          let pf : Forever δ start := by
            intro n
            have e1 : st.c.den v0 = T.den (0, 0) := by rw [← hc, SCfg.den_inst]
            have hst := st.h
            rw [e1] at hst
            by_cases hn : n ≤ st.n
            · have e : st.n = n + (st.n - n) := by omega
              rw [e] at hst
              exact steps_le δ hst
            · obtain ⟨c', hc'⟩ := forever_of_cycle δ hs hy h1 (n - st.n) 0
              have := steps_seq δ hst hc'
              rw [show st.n + (n - st.n) = n by omega] at this
              exact ⟨c', this⟩
          (some ⟨pf⟩, 0, r.1)
        else (none, 0, r.1)
    else (none, 0, st.ctx)
  else (none, 0, st.ctx)

/-- Try `m = 1`, then multiples when a crossing needs the coefficients divisible by its period. -/
def tryCycle {start : Cfg Q} (st : RunSt δ start) (P : Nat) (d : Array Int) :
    Nat → Nat → Ctx δ → Option (PLift (Forever δ start)) × Ctx δ
  | 0, _, ctx => (none, ctx)
  | f + 1, m, ctx =>
    let r := tryCycleM δ { st with ctx := ctx } P d m
    match r.1 with
    | some p => (some p, r.2.2)
    | none =>
      let P' := r.2.1
      if P' = 0 then (none, r.2.2) else
      let m' := m * (P' / Nat.gcd m P')
      if m' = m || m' > 64 then (none, r.2.2) else tryCycle st P d f m' r.2.2

/-- At a sample point just recorded by `stepRun`: look for a period of the last samples with constant, non-negative,
not all zero count changes, and check it. -/
def findCycle {start : Cfg Q} (st : RunSt δ start) : Option (PLift (Forever δ start)) × RunSt δ start := Id.run do
  let idx := st.samples.size - 1
  let cur := st.samples[idx]!
  let prev := st.hist.getD cur.sig #[]
  let np := prev.size
  let mut st := st
  let mut tried := 0
  for qq in [0:min (np - 1) 200] do
    let i := prev[np - 2 - qq]!
    let P := idx - i
    if P = 0 || 2 * P > idx then continue
    let s2 := st.samples[idx - 2 * P]!
    let s1 := st.samples[idx - P]!
    let counts := cur.counts
    if s2.sig != cur.sig || s1.counts.size != counts.size || s2.counts.size != counts.size then continue
    let d : Array Int := (Array.range counts.size).map (fun k => Int.ofNat counts[k]! - Int.ofNat s1.counts[k]!)
    let d2 : Array Int := (Array.range counts.size).map (fun k => Int.ofNat s1.counts[k]! - Int.ofNat s2.counts[k]!)
    if d != d2 || d.all (· == 0) || d.any (· < 0) then continue
    if !((List.range P).all (fun t => st.samples[idx - t]!.sig == st.samples[idx - t - P]!.sig)) then continue
    tried := tried + 1
    if tried > 12 then break
    let r := tryCycle δ st P d 6 1 st.ctx
    st := { st with ctx := r.2, nsym := st.nsym + 1 }
    match r.1 with
    | some p => return (some p, st)
    | none => pure ()
  return (none, st)

/-- rsim's run, with a cycle check after each new sample. -/
def runC {start : Cfg Q} : Nat → RunSt δ start → Option (PLift (Forever δ start)) × RunSt δ start
  | 0, st => (none, st)
  | f + 1, st =>
    if st.halted || st.stuck then (none, st) else
    let k := st.samples.size
    let st := stepRun δ st
    if st.samples.size == k + 1 && st.samples.size ≥ 3 then
      match findCycle δ st with
      | (some p, st) => (some p, st)
      | (none, st) => runC f st
    else runC f st

/-- Diagnostics of a search: `(found, steps reached, samples, symbolic checks)`. -/
def runCInfo (q0 : Q) (fuel : Nat) : Bool × Nat × Nat × Nat :=
  let r := runC δ fuel (init δ q0)
  (r.1.isSome, r.2.n, r.2.samples.size, r.2.nsym)

/-- **Non-halting.** If the search finds and checks a shifted cycle, the machine never halts from blank tape. -/
theorem cycle_ok (q0 : Q) (fuel : Nat) (h : (runC δ fuel (init δ q0)).1.isSome = true) :
    ¬ Halts δ (blankCfg q0) :=
  not_halts_of_forall δ ((Option.get _ h).down)

end Run

end RS
end TM
