import FrontChange
import StartForm

/-!
# 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---, the run from state D: any number of changes of the front

`farRun` puts the pieces together:

1. rounds (`RoundD.lean`), until the first gate has one word left.  `peel` gives what the operations make of the first two
   gates, and the operations for the part behind them;
2. the change of the front (`FrontChange.lean`), which takes these two gates into the front;
3. rounds with the longer front, and so on.

All operations on the part behind the gates are then one list, which `nestRun` works out at the end.
-/

namespace H104920

open TM

/-! ## The first gate behind the front, with its state at the end -/

/-- `gateRun` that also gives the gate afterwards. -/
def gateRunS : List Op → GState → List Op → Option (GState × List Op)
  | [], s, acc => some (s, acc)
  | o :: os, s, acc =>
    match gateStep o s acc with
    | none => none
    | some (s, acc) => gateRunS os s acc

theorem gateRunS_sound : ∀ (os : List Op) {s s' : GState} {acc acc' : List Op}, gateRunS os s acc = some (s', acc') →
    ∀ {Y₀ Y' : Tape}, ZZ Y₀ → ∀ {m : Nat}, RunR acc' Y₀ Y' m →
    ∃ Y m₁ m₂, RunR acc Y₀ Y m₁ ∧ Run os (s.tape Y) (s'.tape Y') m₂ ∧ m = m₁ + m₂
  | [], s, _, _, _, h, _, Y', _, m, hr => by
    simp only [gateRunS, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Y', m, 0, hr, ⟨rfl, rfl⟩, rfl⟩
  | o :: os, s, s', acc, acc', h, _, Y', h0, m, hr => by
    simp only [gateRunS] at h
    split at h
    · cases h
    · next s₁ acc₁ h₁ =>
      obtain ⟨Y, m₁, m₂, h2, h3, rfl⟩ := gateRunS_sound os h h0 hr
      obtain ⟨Y₁, p₁, p₂, h4, h5, rfl⟩ := gateStep_sound h₁ h0 h2
      exact ⟨Y₁, p₁, p₂ + m₂, h4, ⟨_, p₂, m₂, h5, h3, rfl⟩, by omega⟩

/-- The operations on an end of the tape that becomes a gate: this gate afterwards, the operations for the new end
`eT 1 0` behind it, and the bound so far. -/
def peel (os : List Op) (n i : Nat) : Option (GState × List Op × Nat) :=
  match endRun os n i 0 with
  | some (.split g os b) =>
    match gateRunS os ⟨g, true, .none⟩ [] with
    | some (s, acc) => some (s, acc.reverse, b)
    | none => none
  | _ => none

theorem peel_sound {os os' : List Op} {n i b : Nat} {s : GState} (hn : 1 ≤ n) (h : peel os n i = some (s, os', b))
    {Y' : Tape} {m : Nat} (hr : Run os' (eT 1 0) Y' m) : ∃ m', Run os (eT n i) (s.tape Y') m' ∧ m' = b + m := by
  unfold peel at h
  split at h
  · next g os₁ b₁ h₁ =>
    split at h
    · next s₁ acc h₂ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨Y, m₁, m₂, ⟨h4, h5⟩, h6, rfl⟩ := gateRunS_sound os₁ h₂ (eT_zz (by omega) 0) (run_of_reverse _ hr)
      subst h4; subst h5
      obtain ⟨m', h7, e⟩ := endRun_sound os n i 0 _ hn h₁ _ _ h6
      exact ⟨m', h7, by omega⟩
    · cases h
  · cases h

/-! ## All together -/

/-- From the start form with a front of `2 i + 8` words, behind which the operations `pre` have still to be done on the end
`eT n t`: as many rounds as the first number says, a change of the front, as many rounds as the next number says, and so
on.  The bound for the steps, if `b` steps are made before. -/
def farRun : List Nat → List Op → Nat → Nat → Nat → Nat → Option Nat
  | [], _, _, _, _, _ => none
  | [r], pre, i, n, t, b => nestRun 1000000 (pre ++ rounds i r) n t b
  | r :: rs, pre, i, n, t, b =>
    match peel (pre ++ rounds i r) n t with
    | some (⟨1, false, .none⟩, os₁, b₁) =>
      match peel os₁ 1 0 with
      | some (⟨m, f, .none⟩, os₂, b₂) =>
        match change (2 * (i + r) + 8) m f with
        | some (K, os) =>
          let i' := (K - 8) / 2
          if 16 ≤ i + r ∧ 10 ≤ m ∧ 2 * i' + 8 = K then farRun rs (os₂ ++ os) i' 1 0 (b + b₁ + b₂) else none
        | none => none
      | _ => none
    | _ => none

theorem farRun_sound : ∀ (rs : List Nat) {pre : List Op} {i n t b B : Nat}, 1 ≤ n → farRun rs pre i n t b = some B →
    ∃ Y m k c, Run pre (eT n t) Y m ∧ B ≤ b + m + k ∧ steps k (startD (2 * i + 8) Y) = some c
  | [], _, _, _, _, _, _, _, h => by simp [farRun] at h
  | [r], pre, i, n, t, b, B, hn, h => by
    obtain ⟨W', m, hr, rfl⟩ := nestRun_sound _ _ _ _ _ _ hn h
    obtain ⟨Y, m₁, m₂, r1, r2, rfl⟩ := run_split _ _ hr
    obtain ⟨k, hk, hs⟩ := rounds_sound r i r2
    exact ⟨Y, m₁, k, _, r1, by omega, hs⟩
  | r :: r' :: rs, pre, i, n, t, b, B, hn, h => by
    unfold farRun at h
    split at h
    · next os₁ b₁ h₁ =>
      split at h
      · next m f os₂ b₂ h₂ =>
        split at h
        · next K os h₃ =>
          dsimp only at h
          split at h
          · next hc =>
            obtain ⟨V, p, k₃, c, r1, hB, s3⟩ := farRun_sound (r' :: rs) (by omega) h
            obtain ⟨Z, p₁, p₂, r2, r3, rfl⟩ := run_split _ _ r1
            obtain ⟨k₂, hk2, s2⟩ := change_lead (by omega) hc.2.1 h₃ _ _ _ (r2.zz (eT_zz (by omega) 0)) r3
            obtain ⟨u₂, r4, rfl⟩ := peel_sound (by omega) h₂ r2
            obtain ⟨u₁, r5, rfl⟩ := peel_sound hn h₁ r4
            obtain ⟨Y, q₁, q₂, r6, r7, hq⟩ := run_split _ _ r5
            obtain ⟨k₁, hk1, s1⟩ := rounds_sound r i r7
            rw [hc.2.2] at s3
            exact ⟨Y, q₁, k₁ + (k₂ + k₃), c, r6, by omega, steps_seq trans s1 (steps_seq trans s2 s3)⟩
          · cases h
        · cases h
      · cases h
    · cases h

end H104920
