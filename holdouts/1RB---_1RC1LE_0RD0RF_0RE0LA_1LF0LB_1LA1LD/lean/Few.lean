import Early
import TM.PairWalk

/-!
# Few samples `K(x, 1, 0)` lead to a halt

A round of the map starts at `K(x, 1, 0)` or `K(x, 3, 0)`.  With `k = x + 1`, `n = m` and D for `s = 0`, the map on the samples with odd `m`, a
whole B phase and R at once, is the walk on pairs of `TM/PairWalk.lean` (`turn_adv`): C is a doubling, A a failed doubling, and A' and C
with `s = 1` end the epoch.  1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB makes the same walk.

`few`: of the `x` with `2x + 3 < 2^m`, fewer than `(3 (m + 3R) + 1)^(R + 1)` halt from `K(x, 1, 0)` within `R + 1` rounds, where a round is a
row of C steps with `s = 0` and the turn after it.  `runs`: from all others the machine makes at least `R` steps.
-/

namespace H26350.Few

open TM TM.History TM.PairWalk

/-- The sample of a state of the walk. -/
def tape (x : Pt) : Config := Kc (x.2.2 - 1) x.2.1 !x.1

theorem adv_reach {a b c : Config} (h : Adv a b) (h' : Adv b c) : Adv a c := by
  obtain ⟨n, p, e⟩ := h; obtain ⟨m, _, e'⟩ := h'; exact ⟨n + m, by omega, steps_seq trans e e'⟩

theorem step_adv {x m x' m' : Nat} {s s' : Bool} (h : mstep x m s = some (x', m', s')) : Adv (Kc x m s) (Kc x' m' s') := by
  have o := step_ok x m s; unfold Ok at o; rw [h] at o; exact o

/-- The B phase from an even `m`, and the R step after it. -/
theorem drain : ∀ (x n : Nat) (s : Bool), Adv (Kc x (2 * n) s) (Kc (n + 2 * x + 3) (if (x % 2 = 0) = (s = false) then 1 else 3) false)
  | 0, n, s => step_adv (by cases s <;> simp [mstep] <;> omega)
  | x + 1, n, s => by
    have a : Adv (Kc (x + 1) (2 * n) s) (Kc x (2 * (n + 2)) !s) := step_adv (by simp [mstep]; omega)
    have b := drain x (n + 2) !s
    rw [show n + 2 + 2 * x + 3 = n + 2 * (x + 1) + 3 by omega] at b
    have e : (if (x % 2 = 0) = ((!s) = false) then 1 else 3) = if ((x + 1) % 2 = 0) = (s = false) then 1 else 3 := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> cases s <;> simp [h, show (x + 1) % 2 = 1 - x % 2 by omega]
    rw [e] at b; exact adv_reach a b

/-- **A turn is what the machine does.** -/
theorem turn_adv {x y : Pt} (hx : Odd x) (h : turn x = some y) : Adv (tape x) (tape y) := by
  obtain ⟨d, n, k⟩ := x
  obtain ⟨h₁, h₂⟩ := hx
  simp only at h₁ h₂
  obtain ⟨x, rfl⟩ : ∃ x, k = x + 1 := ⟨k - 1, by omega⟩
  cases d with
  | true =>
    rw [turnD] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; refine step_adv ?_; simp only [Nat.add_sub_cancel, Bool.not_true, Bool.not_false]; mcalc)
  | false =>
    rw [turnA] at h
    split at h
    · cases h
    split at h
    · cases h; refine step_adv ?_; simp only [Nat.add_sub_cancel, Bool.not_true, Bool.not_false]; mcalc
    have key : Adv (Kc x n true) (Kc (2 * (x + 1) - 1) (if (x + 1 - (n + 5) / 2) % 2 = 0 then 1 else 3) false) := by
      by_cases h₅ : 2 * (x + 1) = n + 5
      · rw [ite_eq_left (by omega)]; refine step_adv ?_; mcalc
      · have a : Adv (Kc x n true) (Kc (x - (n + 5) / 2) (2 * (n + 3)) true) := step_adv (by mcalc)
        have b := drain (x - (n + 5) / 2) (n + 3) true
        rw [show n + 3 + 2 * (x - (n + 5) / 2) + 3 = 2 * (x + 1) - 1 by omega] at b
        have e : (if ((x - (n + 5) / 2) % 2 = 0) = (true = false) then 1 else 3) = if (x + 1 - (n + 5) / 2) % 2 = 0 then 1 else 3 := by
          rcases Nat.mod_two_eq_zero_or_one (x - (n + 5) / 2) with h | h
          · rw [ite_eq_right (by simp [h]), ite_eq_right (by omega)]
          · rw [ite_eq_left (by simp [h]), ite_eq_left (by omega)]
        rw [e] at b; exact adv_reach a b
    split at h
    next h₅ => cases h; rw [ite_eq_left h₅] at key; exact key
    next h₅ => cases h; rw [ite_eq_right h₅] at key; exact key

/-- **Few starts halt.**  Of the `x` with `2x + 3 < 2^m`, fewer than `(3 (m + 3R) + 1)^(R + 1)` halt from `K(x, 1, 0)` within `R + 1` rounds. -/
theorem few (R m : Nat) : ∃ L : List Nat, L.length < (3 * (m + 3 * R) + 1) ^ (R + 1) ∧
    ∀ x, 2 * x + 3 < 2 ^ m → Stops turn Dbl R (true, 1, x + 1) → x ∈ L := by
  obtain ⟨L, a, b⟩ := PairWalk.few (c := 1) rfl R m
  exact ⟨L.map (· - 1), by simpa using a, fun x h h' => List.mem_map.2 ⟨_, b (x + 1) (by omega) (by omega) h', rfl⟩⟩

/-- **All others run on.** -/
theorem runs (R x : Nat) (h : ¬ Stops turn Dbl R (true, 1, x + 1)) : ∃ n c, R ≤ n ∧ steps n (Kc x 1 false) = some c :=
  TM.History.runs (δ := trans) (enc := tape) (Good := Odd) (fun h e => ⟨turn_odd h e, turn_adv h e⟩)
    (fun x h => run_ex _ x h (Nat.le_refl _)) R (true, 1, x + 1) ⟨rfl, by simp⟩ h

#print axioms few
#print axioms runs

end H26350.Few
