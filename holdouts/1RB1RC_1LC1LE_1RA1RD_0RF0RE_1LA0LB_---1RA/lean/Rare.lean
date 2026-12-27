import Macro
import TM.WalkShare

/-!
# How rarely the counter `m` runs out

At the start of a round the machine is at `.r n m` or `.z n` (`next`, Macro.lean): `n` grows by 3/2, and the counter `m` goes up by 2 when `n` is
even and down by 1 when it is odd.  Below 0 it is at `.z n`, and halts if `n` is even.  So the height is `m + 2`, and 1 at `.z`.  The
best factor is 0.61803..., one over the golden ratio, as for Antihydra; here it is rounded up to 34/55 = 0.61818...

`rare`: of any `2^k` starting numbers in a row from `N` on, with the counter at `m`, at most a share `(34/55)^(m + 2)` halts within `k` steps, for
every `k`.  This counts starting numbers; it does not say which kind the real one is.
-/

namespace H174634.Rare

open TM TM.WalkShare

/-- The number added in a round, and the steps of the height (0 for one down). -/
def A (f r : Nat) : Nat := if f = 1 then 2 else if r = 0 then 2 else if f = 2 then 6 else 5
def s (f r : Nat) : Nat := if f = 1 then (if r = 0 then 0 else 3) else (if r = 0 then 3 else 0)

def W : TM.FairShare.Walk := walk 2 3 (by decide) A s

def C (f n : Nat) : Config := enc (if f = 1 then .z n else .r n (f - 2))

theorem rounds : Rounds trans W C (fun n => 0 ≤ n) := by
  intro f n f' n' hf hn h
  have h₁ : at' (f - 1 + s f (n % 2)) = .run f' := congrArg Prod.fst h
  have h₂ : 3 * (n / 2) + A f (n % 2) = n' := congrArg Prod.snd h
  have h₃ : f - 1 + s f (n % 2) = f' ∧ 1 ≤ f' := by
    unfold at' at h₁
    split at h₁
    · cases h₁
    · cases h₁; exact ⟨rfl, by omega⟩
  obtain ⟨h₃, h₄⟩ := h₃
  have hs : next (if f = 1 then .z n else .r n (f - 2)) = some (if f' = 1 then .z n' else .r n' (f' - 2)) := by
    unfold A at h₂
    unfold s at h₃
    by_cases h1 : f = 1
    · rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with r | r <;> simp [h1, r] at h₂ h₃
      · omega
      · subst h₃ h₂; simp [h1, next, r]
    · rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with r | r <;> simp [h1, r] at h₂ h₃
      · subst h₃ h₂; simp [h1, next, r, show f - 1 + 3 ≠ 1 by omega]; omega
      · by_cases h2 : f = 2
        · subst h2; simp at h₂ h₃; subst h₃ h₂; simp [next, r]
        · simp [h2] at h₂; subst h₃ h₂
          simp [h1, next, r, show f - 1 ≠ 1 by omega, show f - 2 ≠ 0 by omega]; omega
  obtain ⟨m, st⟩ := round hs
  exact ⟨by omega, m + 1, by omega, st⟩

theorem small (f : Nat) : TM.FairShare.S 2 (fun r => 34 ^ s f r * 55 ^ (3 - s f r)) * 55 ≤ 2 * (34 * 55 ^ 3) := by
  unfold s; split <;> decide

/-- **Halting is rare.** -/
theorem rare (k m N : Nat) (hN : 0 ≤ N) :
    TM.FairShare.S (2 ^ k) (fun t => if (steps k (enc (.r (t + N) m))).isNone then 1 else 0) * 55 ^ (m + 2) ≤ 2 ^ k * 34 ^ (m + 2) :=
  WalkShare.rare (C := C) rounds (TM.FairShare.fair_two rfl (by decide)) (by decide) (U := 3)
    (fun f r _ => by unfold s; repeat' split
                     all_goals omega) small k (m + 2) N (by omega) (fun _ => by omega)

#print axioms H174634.Rare.rare

end H174634.Rare
