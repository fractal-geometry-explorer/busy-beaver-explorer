import Map
import TM.WalkShare

/-!
# How rarely the counter of the gap runs out

At the end of a sweep the machine is at `Ecfg a m`: a counter `a` and a gap `m` (`emap`, Map.lean).  The gap grows by 4/3, and its remainder
mod 3 moves the counter by +6, -1 or +4.  While the counter is positive the machine cannot halt.

`rare`: of any `3^k` starting numbers in a row from `N` on, with the counter at `a`, at most a share `0.335^a` halts within `k` steps, for
every `k`.  This counts starting numbers; it does not say which kind the real one is.
-/

namespace H48788.Rare

open TM TM.WalkShare

/-- The number added in a round, and the steps of the height (0 for one down). -/
def A (_f r : Nat) : Nat := if r = 1 then 7 else 4
def s (_f r : Nat) : Nat := if r = 0 then 7 else if r = 1 then 0 else 5

def W : TM.FairShare.Walk := walk 3 4 (by decide) A s

def C (f n : Nat) : Config := Ecfg f n

theorem emap_pos (a m : Nat) : 0 < (emap a m).2.2 := by
  unfold emap
  split
  · simp only; omega
  · split <;> (simp only; omega)

theorem rounds : Rounds trans W C (fun n => 2 ≤ n) := by
  intro f n f' n' hf hn h
  have h₁ : at' (f - 1 + s f (n % 3)) = .run f' := congrArg Prod.fst h
  have h₂ : 4 * (n / 3) + A f (n % 3) = n' := congrArg Prod.snd h
  have h₃ : f - 1 + s f (n % 3) = f' ∧ 1 ≤ f' := by
    unfold at' at h₁
    split at h₁
    · cases h₁
    · cases h₁; exact ⟨rfl, by omega⟩
  obtain ⟨h₃, h₄⟩ := h₃
  have hs := emap_sound f n hf hn
  have e : (emap f n).1 = f' ∧ (emap f n).2.1 = n' := by
    unfold emap
    unfold A at h₂
    unfold s at h₃
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with r | r | r <;> simp [r] at h₂ h₃ ⊢ <;> omega
  rw [e.1, e.2] at hs
  refine ⟨?_, _, emap_pos f n, hs⟩
  have : 4 ≤ A f (n % 3) := by unfold A; split <;> omega
  show 2 ≤ n'
  omega

theorem small (f : Nat) : TM.FairShare.S 3 (fun r => 67 ^ s f r * 200 ^ (7 - s f r)) * 200 ≤ 3 * (67 * 200 ^ 7) := by
  unfold s; exact by decide

/-- **Halting is rare.** -/
theorem rare (k a N : Nat) (ha : 1 ≤ a) (hN : 2 ≤ N) :
    TM.FairShare.S (3 ^ k) (fun t => if (steps k (Ecfg a (t + N))).isNone then 1 else 0) * 200 ^ a ≤ 3 ^ k * 67 ^ a :=
  WalkShare.rare rounds (TM.FairShare.fair_three rfl (by decide)) (by decide) (U := 7)
    (fun f r _ => by unfold s; repeat' split
                     all_goals omega) small k a N (by omega) (fun _ => by omega)

#print axioms H48788.Rare.rare

end H48788.Rare
