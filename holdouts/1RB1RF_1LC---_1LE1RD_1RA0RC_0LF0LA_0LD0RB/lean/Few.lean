import Map
import TM.PairWalk

/-!
# Few solid blocks `1^N` lead to a halt

One turn at a time, an epoch is the walk on pairs `(n, k)` of `TM/PairWalk.lean`: a doubling `(2n + 7, k - (n+5)/2)`, a failed doubling
`(n + 6 - 2k, 2k)`, or the end of the epoch.  `turn_reach`: the machine makes these turns.  Two starts with the same history cannot both halt.

`few`: of the odd `N` with `N + 4 < 2^m`, fewer than `(3 (m + 3R) + 1)^(R + 1)` halt within `R` rounds from `A(N, 0)`, and the same from
`D(N, 0)`.  A round is a row of doublings and the turn after it.  `runs`: from all others the machine makes at least `R` steps.
-/

namespace H132148.Few

open TM TM.History TM.PairWalk

/-- The letter of the walk. -/
def sd : Bool → Sd
  | true => .D
  | false => .A

/-- The tape of a state of the walk. -/
def tape (x : Pt) : Config := enc (sd x.1, x.2)

theorem reach_map {x y : Sd × Nat × Nat} (h : emap x = some y) : Reach (enc x) (enc y) := (map_step x).1 y h

/-- The drain from an even `n`, and the conversion after it. -/
theorem drain : ∀ (k : Nat) (s : Sd) (n : Nat), n % 2 = 0 →
    Reach (enc (s, n, k + 1)) (enc (if (k + 1) % 2 = 0 then s else oth s, n + 4 * k + 7, 0))
  | 0, s, n, h => reach_map (by simp [emap, h])
  | k + 1, s, n, h => by
    have h₁ : Reach (enc (s, n, k + 2)) (enc (oth s, n + 4, k + 1)) := reach_map (by simp [emap, h])
    have h₂ := reach_trans h₁ (drain k (oth s) (n + 4) (by omega))
    rw [show n + 4 + 4 * k + 7 = n + 4 * (k + 1) + 7 by omega] at h₂
    rcases Nat.mod_two_eq_zero_or_one (k + 1) with e | e
    · rw [ite_eq_left e] at h₂; rw [ite_eq_right (by omega)]; exact h₂
    · rw [ite_eq_right (by omega)] at h₂; rw [ite_eq_left (by omega)]
      cases s <;> exact h₂

/-- The conversion of a solid block of odd length. -/
theorem convert (s : Sd) (n : Nat) (h : n % 2 = 1) : Reach (enc (s, n, 0)) (enc (.D, cc s, (n + 1) / 2)) :=
  reach_map (by simp [emap, h])

/-- **A turn is what the machine does.** -/
theorem turn_reach {x y : Pt} (hx : Odd x) (h : turn x = some y) : Reach (tape x) (tape y) ∧ Odd y := by
  obtain ⟨s, n, k⟩ := x
  obtain ⟨h₁, h₂⟩ := hx
  simp only at h₁ h₂
  have fail : k ≠ 1 → 2 * k < n + 5 → emap (sd s, n, k) = some (sd !s, n + 6 - 2 * k, 2 * k) := fun _ _ => by
    cases s <;> simp (disch := omega) only [emap, ite_f, sd, oth, Bool.not_true, Bool.not_false]
  cases s with
  | true =>
    rw [turnD] at h
    split at h
    · cases h
    split at h
    next h₃ h₄ =>
      cases h
      exact ⟨reach_map (fail h₃ h₄), by simp only; omega, by simp only; omega⟩
    split at h
    next h₅ =>
      cases h
      refine ⟨?_, rfl, by simp only; omega⟩
      have a : Reach (enc (.D, n, k)) (enc (.D, 2 * n + 10, 0)) := reach_map (by
        simp (disch := omega) only [emap, ite_f, ite_t, dc])
      have b : Reach (enc (.D, 2 * n + 10, 0)) (enc (.A, 2 * n + 13, 0)) := reach_map (by
        simp (disch := omega) only [emap, ite_f, ite_t, oth, ite_true])
      have c := convert .A (2 * n + 13) (by omega)
      rw [show (2 * n + 13 + 1) / 2 = 2 * k + 2 by omega] at c
      exact reach_trans a (reach_trans b c)
    next h₅ =>
      cases h
      refine ⟨reach_map ?_, by simp only; omega, by simp only; omega⟩
      simp (disch := omega) only [emap, ite_f, ite_t, dc, sd]
  | false =>
    rw [turnA] at h
    split at h
    · cases h
    split at h
    next h₃ h₄ =>
      cases h
      exact ⟨reach_map (fail h₃ h₄), by simp only; omega, by simp only; omega⟩
    have key : Reach (enc (.A, n, k)) (enc (if (k - (n + 5) / 2) % 2 = 0 then .A else .D, 4 * k - 1, 0)) := by
      by_cases h₅ : 2 * k = n + 5
      · rw [ite_eq_left (by omega)]
        refine reach_map ?_
        simp (disch := omega) only [emap, ite_f, ite_t, dc]
        rw [show 2 * n + 6 + 3 = 4 * k - 1 by omega]
      · obtain ⟨j, e⟩ : ∃ j, k - (n + 5) / 2 = j + 1 := ⟨k - (n + 5) / 2 - 1, by omega⟩
        have a : Reach (enc (.A, n, k)) (enc (.A, 2 * n + 6, j + 1)) := reach_map (by
          simp (disch := omega) only [emap, ite_f, ite_t, dc]; rw [e])
        have b := drain j .A (2 * n + 6) (by omega)
        rw [show 2 * n + 6 + 4 * j + 7 = 4 * k - 1 by omega] at b
        rw [e]; exact reach_trans a b
    split at h
    next h₅ =>
      cases h
      rw [ite_eq_left h₅] at key
      have c := convert .A (4 * k - 1) (by omega)
      rw [show (4 * k - 1 + 1) / 2 = 2 * k by omega] at c
      exact ⟨reach_trans key c, rfl, by simp only; omega⟩
    next h₅ =>
      cases h
      rw [ite_eq_right h₅] at key
      have c := convert .D (4 * k - 1) (by omega)
      rw [show (4 * k - 1 + 1) / 2 = 2 * k by omega] at c
      exact ⟨reach_trans key c, by simp, by simp only; omega⟩

/-! ## Solid blocks -/

/-- The walk from the solid block of length `N = 2 j + 1`, after its conversion. -/
def start (s : Sd) (j : Nat) : Pt := (true, cc s, j + 1)

/-- **Few solid blocks halt.**  Of the odd lengths `N` with `N + 4 < 2^m`, fewer than `(3 (m + 3R) + 1)^(R + 1)` halt within `R + 1` rounds. -/
theorem few (s : Sd) (R m : Nat) : ∃ L : List Nat, L.length < (3 * (m + 3 * R) + 1) ^ (R + 1) ∧
    ∀ N, N % 2 = 1 → N + 4 < 2 ^ m → Stops turn Dbl R (start s (N / 2)) → N ∈ L := by
  have hc : cc s = 1 ∨ cc s = 3 := by cases s <;> simp [cc]
  obtain ⟨L, a, b⟩ := PairWalk.few (c := cc s) (by omega) R m
  exact ⟨L.map fun k => 2 * k - 1, by simpa using a, fun N h h₁ h₂ =>
    List.mem_map.2 ⟨_, b (N / 2 + 1) (by omega) (by omega) h₂, by omega⟩⟩

/-- **All other solid blocks run on.** -/
theorem runs (s : Sd) (R N : Nat) (h : N % 2 = 1) (hs : ¬ Stops turn Dbl R (start s (N / 2))) : ∃ n c, R ≤ n ∧ steps n (enc (s, N, 0)) = some c := by
  obtain ⟨n₁, _, s₁⟩ := convert s N h
  rw [show (N + 1) / 2 = N / 2 + 1 by omega] at s₁
  have o : Odd (start s (N / 2)) := by cases s <;> exact ⟨by simp [start, cc], by simp [start]⟩
  obtain ⟨n, c, l, s₂⟩ := TM.History.runs (δ := trans) (enc := tape) (Good := Odd)
    (fun h e => ⟨(turn_reach h e).2, (turn_reach h e).1⟩) (fun x h => run_ex _ x h (Nat.le_refl _)) R _ o hs
  exact ⟨n₁ + n, c, by omega, steps_seq trans s₁ s₂⟩

#print axioms few
#print axioms runs

end H132148.Few
