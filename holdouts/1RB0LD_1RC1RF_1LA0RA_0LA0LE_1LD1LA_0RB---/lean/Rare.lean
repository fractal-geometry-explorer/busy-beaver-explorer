import Reduce
import TM.WalkShare

/-!
# How rarely the counter `y` runs out

Between rebuilds of the wall the machine is at `C z y` (`next`, Reduce.lean): `z` grows by 4/3, and its remainder mod 3 moves the counter `y`
by +4, +6 or -1.  While the counter is positive the machine cannot halt.

`rare`: of any `3^k` starting numbers in a row from `N` on, with the counter at `y`, at most a share `0.335^y` halts within `k` steps, for
every `k`.  This counts starting numbers; it does not say which kind the real one is.
-/

namespace H141950.Rare

open TM TM.WalkShare

/-- The number added in a round, and the steps of the height (0 for one down). -/
def A (_f r : Nat) : Nat := if r = 0 then 1 else if r = 1 then 5 else 8
def s (_f r : Nat) : Nat := if r = 0 then 5 else if r = 1 then 7 else 0

def W : TM.FairShare.Walk := walk 3 4 (by decide) A s

def C (f n : Nat) : Config := H141950.C n f

theorem rounds : Rounds trans W C (fun n => 0 ≤ n) := by
  intro f n f' n' hf hn h
  have h₁ : at' (f - 1 + s f (n % 3)) = .run f' := congrArg Prod.fst h
  have h₂ : 4 * (n / 3) + A f (n % 3) = n' := congrArg Prod.snd h
  have h₃ : f - 1 + s f (n % 3) = f' ∧ 1 ≤ f' := by
    unfold at' at h₁
    split at h₁
    · cases h₁
    · cases h₁; exact ⟨rfl, by omega⟩
  obtain ⟨h₃, h₄⟩ := h₃
  have hs : next n f = some (n', f') := by
    unfold next
    unfold A at h₂
    unfold s at h₃
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with r | r | r <;> simp [r, show f ≠ 0 by omega] at h₂ h₃ ⊢ <;> omega
  exact ⟨by omega, _, mcost_pos n f, next_sound hs⟩

theorem small (f : Nat) : TM.FairShare.S 3 (fun r => 67 ^ s f r * 200 ^ (7 - s f r)) * 200 ≤ 3 * (67 * 200 ^ 7) := by
  unfold s; exact by decide

/-- **Halting is rare.** -/
theorem rare (k y N : Nat) (hy : 1 ≤ y) (hN : 0 ≤ N) :
    TM.FairShare.S (3 ^ k) (fun t => if (steps k (H141950.C (t + N) y)).isNone then 1 else 0) * 200 ^ y ≤ 3 ^ k * 67 ^ y :=
  WalkShare.rare rounds (TM.FairShare.fair_three rfl (by decide)) (by decide) (U := 7)
    (fun f r _ => by unfold s; repeat' split
                     all_goals omega) small k y N (by omega) (fun _ => by omega)

#print axioms H141950.Rare.rare

end H141950.Rare
