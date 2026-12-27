import Macro
import TM.WalkShare

/-!
# How rarely the counter `p` runs out

This is Antihydra.  Between two sweeps the machine is at `Q p a 2` (`nxt`, Macro.lean): `a` grows by 3/2, and the counter `p` goes up by 2
when `a` is odd and down by 1 when it is even; it halts when `p = 0` and `a` is even.  The height is `p + 1`.  Its best factor is
0.61803..., the root of `1 + x^3 = 2x` (one over the golden ratio); here it is rounded up to 34/55 = 0.61818...

`rare`: of any `2^k` starting numbers in a row from `N` on, with the counter at `p`, at most a share `(34/55)^(p + 1)` halts within `k` steps, for
every `k`.  This counts starting numbers; it does not say which kind the real one is.
-/

namespace H9785.Rare

open TM TM.WalkShare

/-- The number added in a round, and the steps of the height (0 for one down). -/
def A (_f r : Nat) : Nat := if r = 1 then 4 else 2
def s (_f r : Nat) : Nat := if r = 1 then 3 else 0

def W : TM.FairShare.Walk := walk 2 3 (by decide) A s

def C (f n : Nat) : Config := Q (f - 1) n 2

theorem rounds : Rounds trans W C (fun n => 2 ≤ n) := by
  intro f n f' n' hf hn h
  have h₁ : at' (f - 1 + s f (n % 2)) = .run f' := congrArg Prod.fst h
  have h₂ : 3 * (n / 2) + A f (n % 2) = n' := congrArg Prod.snd h
  have h₃ : f - 1 + s f (n % 2) = f' ∧ 1 ≤ f' := by
    unfold at' at h₁
    split at h₁
    · cases h₁
    · cases h₁; exact ⟨rfl, by omega⟩
  obtain ⟨h₃, h₄⟩ := h₃
  have hs : nxt (f - 1, n) = some (f' - 1, n') := by
    unfold nxt
    unfold A at h₂
    unfold s at h₃
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with r | r
    · simp [r] at h₂ h₃ ⊢; exact ⟨by omega, by omega, by omega⟩
    · simp [r] at h₂ h₃ ⊢; exact ⟨by omega, by omega⟩
  obtain ⟨⟨m, hm, st⟩, h₅⟩ := nxt_sound _ _ _ _ hn hs
  exact ⟨h₅, m, hm, st⟩

theorem small (f : Nat) : TM.FairShare.S 2 (fun r => 34 ^ s f r * 55 ^ (3 - s f r)) * 55 ≤ 2 * (34 * 55 ^ 3) := by
  unfold s; exact by decide

/-- **Halting is rare for Antihydra.** -/
theorem rare (k p N : Nat) (hN : 2 ≤ N) :
    TM.FairShare.S (2 ^ k) (fun t => if (steps k (Q p (t + N) 2)).isNone then 1 else 0) * 55 ^ (p + 1) ≤ 2 ^ k * 34 ^ (p + 1) :=
  WalkShare.rare rounds (TM.FairShare.fair_two rfl (by decide)) (by decide) (U := 3)
    (fun f r _ => by unfold s; repeat' split
                     all_goals omega) small k (p + 1) N (by omega) (fun _ => by omega)

#print axioms H9785.Rare.rare

end H9785.Rare
