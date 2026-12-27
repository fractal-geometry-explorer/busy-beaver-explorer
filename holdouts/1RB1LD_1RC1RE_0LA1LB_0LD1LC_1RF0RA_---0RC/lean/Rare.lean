import Round
import TM.WalkShare

/-!
# How rarely the counter `k` runs out

At the end of a round the machine is at `E m k` (`next`, Round.lean): `m` grows by 4/3, and the counter `k` goes down by 1 when 3 divides `m`
and up by 1 otherwise.  While the counter is positive the machine cannot halt.  Here the best factor is exactly 1/2, the root of
`1 + 2 x^2 = 3 x`.

`rare`: of any `3^k` starting numbers in a row from `N` on, with the counter at `j`, at most a share `(1/2)^j` halts within `k` steps, for
every `k`.  This counts starting numbers; it does not say which kind the real one is.
-/

namespace H91443.Rare

open TM TM.WalkShare

/-- The number added in a round, and the steps of the height (0 for one down). -/
def A (_f r : Nat) : Nat := if r = 2 then 5 else 4
def s (_f r : Nat) : Nat := if r = 0 then 0 else 2

def W : TM.FairShare.Walk := walk 3 4 (by decide) A s

def C (f n : Nat) : Config := E n f

theorem rounds : Rounds trans W C (fun n => 1 ≤ n) := by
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
  exact ⟨by have := next_ge _ _ _ _ hs; omega, round_some _ _ _ _ hn hs⟩

theorem small (f : Nat) : TM.FairShare.S 3 (fun r => 1 ^ s f r * 2 ^ (2 - s f r)) * 2 ≤ 3 * (1 * 2 ^ 2) := by
  unfold s; exact by decide

/-- **Halting is rare.** -/
theorem rare (k j N : Nat) (hj : 1 ≤ j) (hN : 1 ≤ N) :
    TM.FairShare.S (3 ^ k) (fun t => if (steps k (E (t + N) j)).isNone then 1 else 0) * 2 ^ j ≤ 3 ^ k * 1 ^ j :=
  WalkShare.rare rounds (TM.FairShare.fair_three rfl (by decide)) (by decide) (U := 2)
    (fun f r _ => by unfold s; repeat' split
                     all_goals omega) small k j N (by omega) (fun _ => by omega)

#print axioms H91443.Rare.rare

end H91443.Rare
