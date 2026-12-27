import Reduce
import TM.Insert

/-!
# The pass orbit decides 1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB too

`1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB` (bbchallenge id 148224) is this machine's table mirrored and renamed,
started in state E. Five steps from blank tape in E is the turn configuration `RT [true] []`; `mstep_sound` holds
for every turn configuration, so `halts_iff` carries over with the orbit started there.
-/

namespace H50378

open TM

/-- The orbit of turn configurations from `(o0, r0)`, with step counts from `t0`. -/
def orbFrom (o0 r0 : List Bool) (t0 : Nat) : Nat → Option (List Bool × List Bool × Nat)
  | 0 => some (o0, r0, t0)
  | k + 1 =>
    match orbFrom o0 r0 t0 k with
    | none => none
    | some (o, r, t) =>
      match mstep o r with
      | .go n o' r' => some (o', r', t + n)
      | .halt _ => none

section
variable {c : Config} {o0 r0 : List Bool} {t0 : Nat} (h0 : steps t0 c = some (RT o0 r0))
include h0

theorem orbFrom_sound : ∀ (k : Nat) (o r : List Bool) (t : Nat), orbFrom o0 r0 t0 k = some (o, r, t) →
    steps t c = some (RT o r) ∧ k ≤ t - t0 ∧ t0 ≤ t
  | 0, o, r, t, h => by
    simp only [orbFrom, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨h0, by omega, Nat.le_refl _⟩
  | k + 1, o, r, t, h => by
    simp only [orbFrom] at h
    cases hp : orbFrom o0 r0 t0 k with
    | none => rw [hp] at h; cases h
    | some p =>
      obtain ⟨o1, r1, t1⟩ := p
      rw [hp] at h
      simp only at h
      cases hm : mstep o1 r1 with
      | halt _ => rw [hm] at h; cases h
      | go n o2 r2 =>
        rw [hm] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨ht, hk, ht0⟩ := orbFrom_sound k o1 r1 t1 hp
        have hs := mstep_sound o1 r1
        rw [hm] at hs
        exact ⟨steps_seq trans ht hs, by have := mstep_pos hm; omega, by omega⟩

/-- **The reduction from any turn configuration.** -/
theorem halts_iff_from : Halts trans c ↔
    ∃ k o r t n, orbFrom o0 r0 t0 k = some (o, r, t) ∧ mstep o r = .halt n := by
  constructor
  · intro hH
    apply Classical.byContradiction
    intro hN
    have some_k : ∀ k, ∃ o r t, orbFrom o0 r0 t0 k = some (o, r, t) := by
      intro k
      induction k with
      | zero => exact ⟨o0, r0, t0, rfl⟩
      | succ k ih =>
        obtain ⟨o, r, t, h⟩ := ih
        cases hm : mstep o r with
        | halt n => exact absurd ⟨k, o, r, t, n, h, hm⟩ hN
        | go n o' r' => exact ⟨o', r', t + n, by simp only [orbFrom, h, hm]⟩
    refine not_halts_of_forall trans (forall_of_unbounded trans (fun m => ∃ c', steps m c = some c') ?_ ?_) hH
    · intro n
      obtain ⟨o, r, t, h⟩ := some_k n
      obtain ⟨ht, hk, _⟩ := orbFrom_sound h0 n o r t h
      exact ⟨t, by omega, _, ht⟩
    · intro m hm; exact hm
  · rintro ⟨k, o, r, t, n, h1, h2⟩
    have ht := (orbFrom_sound h0 k o r t h1).1
    have hs := mstep_sound o r
    rw [h2] at hs
    obtain ⟨c', h3, h4⟩ := hs
    exact ⟨t + n, c', steps_seq trans ht h3, h4⟩

end

/-- Started in state E, the table is at the turn configuration `RT [true] []` after five steps. -/
theorem fromE_RT : steps 5 (blankCfg .E) = some (RT [true] []) := rfl

end H50378

namespace H148224

open TM

inductive St where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- The transition table of 1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB. -/
def trans : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .R, .D)
  | .B, false => some (true, .L, .C)
  | .B, true => some (false, .L, .C)
  | .C, false => some (true, .R, .D)
  | .C, true => some (true, .L, .B)
  | .D, false => some (true, .R, .F)
  | .D, true => some (false, .R, .E)
  | .E, false => some (false, .R, .A)
  | .E, true => some (true, .R, .E)
  | .F, false => none
  | .F, true => some (true, .R, .B)

def text : String := "1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB"

abbrev HaltsFromBlank : Prop := TM.Halts trans (TM.blankCfg .A)

/-- This machine's states as states of 1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA (with the tape mirrored). -/
def f : St → H50378.St
  | .A => .E
  | .B => .A
  | .C => .B
  | .D => .C
  | .E => .D
  | .F => .F

theorem hδ : ∀ q b, H50378.trans (f q) b = (trans q b).map (fun t => (t.1, t.2.1.flip, f t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-- **halts_iff**: 1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB halts from blank tape iff the pass orbit of
1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA from `RT [true] []` reaches a halting macro step. Kernel only. -/
theorem halts_iff : HaltsFromBlank ↔
    ∃ k o r t n, H50378.orbFrom [true] [] 5 k = some (o, r, t) ∧ H50378.mstep o r = .halt n := by
  have h := halts_of_map trans H50378.trans (mirrorCfg f) (step_mirrorCfg trans H50378.trans f hδ) (blankCfg .A)
  rw [show mirrorCfg f (blankCfg .A) = blankCfg (f .A) from mirrorCfg_blank f .A] at h
  exact h.trans (H50378.halts_iff_from H50378.fromE_RT)

end H148224
