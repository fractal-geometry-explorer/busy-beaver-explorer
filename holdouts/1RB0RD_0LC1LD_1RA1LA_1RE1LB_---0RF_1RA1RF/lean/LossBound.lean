import RunMapProof

/-!
# A bound on all losses together would settle the machine

The machine can halt only when the block at the right end is used up.  `LossBound` says that a left part of `n` cells never takes
more than `3 n / 11 + 1000` cells from it, over all later visits together.  It is not proved; it agrees with every tape tried
(`c/total_loss.cpp`).  `LossBoundRun.lean` proves that if it is true, the machine never halts from blank tape.
-/

namespace H8646

open TM

/-- The number of cells of a list of runs, with the gaps. -/
def cells : Runs → Nat
  | .nil => 0
  | .run r L => r + 1 + cells L
  | .ones m L => 2 * m + 2 + cells L

/-- No empty run, so no `00` on the tape. -/
def full : Runs → Bool
  | .nil => true
  | .run r L => 0 < r && full L
  | .ones _ L => full L

/-- Not proved.  The tape is `L 0 1^N 0 1 0 1111 C> 1`, the end of a visit to the right end.  If the block is longer than 3/11 of
the left part and 1000 cells, the machine does not halt. -/
def LossBound : Prop :=
  ∀ (N : Nat) (L : Runs), full L = true → 3 * cells L + 11000 < 11 * N → ¬ Halts trans (cfg false 4 (.ones 0 (.run N L)) .nil)

/-- Does the bound apply? -/
def long (f : Bool) (x : Nat) (L R : Runs) : Bool :=
  match f, x, L, R with
  | false, 4, .ones 0 (.run N T), .nil => full T && 3 * cells T + 11000 < 11 * N
  | _, _, _, _ => false

/-- Does it apply after `k` moves? -/
def longAt : Nat → Bool → Nat → Runs → Runs → Bool
  | 0, f, x, L, R => long f x L R
  | k + 1, f, x, L, R => next false (fun f x L R _ => longAt k f x L R) f x L R

theorem long_spec (H : LossBound) (f : Bool) (x : Nat) (L R : Runs) (h : long f x L R = true) : ¬ Halts trans (cfg f x L R) := by
  unfold long at h
  split at h
  · next N T =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact H N T h.1 h.2
  · cases h

theorem halts_of_reach {a b : Config} {n : Nat} (h : ReachGe trans a b n) (ha : Halts trans a) : Halts trans b := by
  obtain ⟨m, _, hm⟩ := h
  exact (halts_iff_of_steps' trans hm).mp ha

theorem longAt_spec (H : LossBound) : ∀ (k : Nat) (f : Bool) (x : Nat) (L R : Runs),
    longAt k f x L R = true → ¬ Halts trans (cfg f x L R) := by
  intro k
  induction k with
  | zero => exact long_spec H
  | succ k ih =>
    intro f x L R h ha
    unfold longAt at h
    rcases next_spec false (fun f x L R _ => longAt k f x L R) f x L R with e | ⟨f', x', L', R', d, e, s⟩
    · rw [e] at h; cases h
    · rw [e] at h
      exact ih f' x' L' R' h (halts_of_reach s ha)

end H8646
