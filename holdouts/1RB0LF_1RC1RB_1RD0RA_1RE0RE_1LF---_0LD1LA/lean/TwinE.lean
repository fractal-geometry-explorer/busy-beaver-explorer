import Machine
import P58953.Machine

/-!
# 1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA simulates 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF, slowed down

This machine (bbchallenge id 139893, "M" below) against its partner (id 58953, "P", namespace `H58953`, its
`Machine.lean` copied into `P58953/`).  M is the slow Pascal twin table 1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF
and P the Pascal table 1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF, both with the states renamed A→C, B→D, C→E, D→F,
E→A, F→B: each is its table started in the table's state E.  So this file is that twin's `Twin.lean` with the
states renamed, and since both runs start in the same (renamed) state, every theorem there holds here from blank tape.

States A, B, C, D are the same in both, and M's F is P's E on a 1.  They differ in how a leftward run over 1s is made:

* P: E reads 0, writes 1, and F walks left over the 1s, one step a cell, to the first 0, which it makes a 1.
* M: F reads 0, leaves it, and D carries that 0 left: three steps (D, E, F) move the hole one cell.  At the first 0
  the hole is filled.  During the walk M's tape is P's tape with a 0 in the cell right of the head.

`Sim` is that relation (four shapes), and `sim_step` says: one step of P is matched by one or three steps of M, and
`Sim` holds again, unless P is in state D with something other than `0 0` in front of it (`Break`):

* P `D> 1` halts.  M does not: it writes 0 and goes on (`break_one`).
* P `D> 0 1` goes on.  M halts one step later, at `E> 1` (`break_zero_one`).
* On `D> 0 0` both make the same three steps.

Proved here, with no assumption: from blank tape, after `n` steps of P there is a number `m` of steps of M,
`n <= m <= 3n`, with the two configurations in `Sim`, up to the first break (`sim_or_break`).  If a break never
happens, neither machine halts (`not_halts_of_noBreak`); if either halts, there was a break (`break_of_halts`).
`NoBreakE.lean` shows that P's list hypothesis rules out every break; `JointE.lean` gives the converse.
-/

namespace H139893

open TM

/-! The partner, `H58953` (its `Machine.lean`, copied into `P58953/`). -/
namespace Twin
abbrev St := H58953.St
abbrev trans := H58953.trans
abbrev Config := H58953.Config
abbrev step := H58953.step
abbrev steps := H58953.steps
abbrev init := H58953.init
abbrev HaltsFromBlank := H58953.HaltsFromBlank
end Twin

/-- The pairs of states (this machine, partner) that stand on identical tapes. -/
def paired : St → Twin.St → Bool
  | .C, .C | .D, .D | .F, .E | .A, .A | .B, .B => true
  | _, _ => false

/-- The simulation relation between a configuration of this machine and one of the partner. -/
inductive Sim : Config → Twin.Config → Prop
  /-- Identical tapes and head position, paired states. -/
  | same (l r : Tape) (s : St) (t : Twin.St) : paired s t = true → Sim ⟨l, r, s⟩ ⟨l, r, t⟩
  /-- The walk left: the partner's F has a 1 behind it, this machine's D the hole. -/
  | walk (L R : Tape) (h : Bool) : Sim ⟨L, cons h (cons false R), .D⟩ ⟨L, cons h (cons true R), .F⟩
  /-- After `D> 0 0`, first step: the cell left behind is 1 here, 0 in the partner. -/
  | b1 (L R : Tape) : Sim ⟨cons true L, cons false R, .E⟩ ⟨cons false L, cons false R, .E⟩
  /-- After `D> 0 0`, second step: the same cell, now under the head. -/
  | b2 (L R : Tape) : Sim ⟨L, cons true R, .F⟩ ⟨L, cons false R, .F⟩

/-- The partner stands in D and the two cells ahead are not `0 0`. -/
def Break (d : Twin.Config) : Prop := d.st = .D ∧ (d.r 0 = true ∨ d.r 1 = true)

theorem cons_head_tail (s : Tape) : cons (s 0) (tail s) = s := by
  funext n; cases n <;> rfl

theorem sim_init : Sim init Twin.init := Sim.same _ _ _ _ rfl

/-- One step of the partner is one or three steps of this machine, unless the partner is at a break. -/
theorem sim_step {c : Config} {d : Twin.Config} (h : Sim c d) (hb : ¬ Break d) :
    ∃ d', Twin.step d = some d' ∧ ∃ c', (steps 1 c = some c' ∨ steps 3 c = some c') ∧ Sim c' d' := by
  cases h with
  | same l r s t hp =>
    cases s <;> cases t <;> simp [paired] at hp <;> cases hx : r 0
    -- A, A
    · exact ⟨⟨cons true l, tail r, .B⟩, by simp [Twin.step, H58953.step, TM.step, H58953.trans, hx], ⟨cons true l, tail r, .B⟩,
        .inl (by simp [steps, TM.steps, TM.step, trans, hx]), Sim.same _ _ _ _ rfl⟩
    · exact ⟨⟨tail l, cons (l 0) (cons false (tail r)), .E⟩, by simp [Twin.step, H58953.step, TM.step, H58953.trans, hx], ⟨tail l, cons (l 0) (cons false (tail r)), .F⟩,
        .inl (by simp [steps, TM.steps, TM.step, trans, hx]), Sim.same _ _ _ _ rfl⟩
    -- B, B
    · exact ⟨⟨cons true l, tail r, .C⟩, by simp [Twin.step, H58953.step, TM.step, H58953.trans, hx], ⟨cons true l, tail r, .C⟩,
        .inl (by simp [steps, TM.steps, TM.step, trans, hx]), Sim.same _ _ _ _ rfl⟩
    · exact ⟨⟨cons true l, tail r, .B⟩, by simp [Twin.step, H58953.step, TM.step, H58953.trans, hx], ⟨cons true l, tail r, .B⟩,
        .inl (by simp [steps, TM.steps, TM.step, trans, hx]), Sim.same _ _ _ _ rfl⟩
    -- C, C
    · exact ⟨⟨cons true l, tail r, .D⟩, by simp [Twin.step, H58953.step, TM.step, H58953.trans, hx], ⟨cons true l, tail r, .D⟩,
        .inl (by simp [steps, TM.steps, TM.step, trans, hx]), Sim.same _ _ _ _ rfl⟩
    · exact ⟨⟨cons false l, tail r, .A⟩, by simp [Twin.step, H58953.step, TM.step, H58953.trans, hx], ⟨cons false l, tail r, .A⟩,
        .inl (by simp [steps, TM.steps, TM.step, trans, hx]), Sim.same _ _ _ _ rfl⟩
    -- D, D
    · cases hy : r 1
      · have e : tail r = cons false (tail (tail r)) := by
          rw [← cons_head_tail (tail r)]; simp [tail, hy]
        refine ⟨⟨cons false l, cons false (tail (tail r)), .E⟩, ?_, ⟨cons true l, cons false (tail (tail r)), .E⟩,
          .inl ?_, Sim.b1 _ _⟩
        · simp [Twin.step, H58953.step, TM.step, H58953.trans, hx, ← e]
        · simp [steps, TM.steps, TM.step, trans, hx, ← e]
      · exact absurd ⟨rfl, .inr hy⟩ hb
    · exact absurd ⟨rfl, .inl hx⟩ hb
    -- F, E
    · exact ⟨⟨tail l, cons (l 0) (cons true (tail r)), .F⟩, by simp [Twin.step, H58953.step, TM.step, H58953.trans, hx], ⟨tail l, cons (l 0) (cons false (tail r)), .D⟩,
        .inl (by simp [steps, TM.steps, TM.step, trans, hx]), Sim.walk _ _ _⟩
    · exact ⟨⟨tail l, cons (l 0) (cons true (tail r)), .A⟩, by simp [Twin.step, H58953.step, TM.step, H58953.trans, hx], ⟨tail l, cons (l 0) (cons true (tail r)), .A⟩,
        .inl (by simp [steps, TM.steps, TM.step, trans, hx]), Sim.same _ _ _ _ rfl⟩
  | walk L R h =>
    cases h
    · exact ⟨⟨tail L, cons (L 0) (cons true (cons true R)), .A⟩, by simp [Twin.step, H58953.step, TM.step, H58953.trans], ⟨tail L, cons (L 0) (cons true (cons true R)), .A⟩,
        .inr (by simp [steps, TM.steps, TM.step, trans]), Sim.same _ _ _ _ rfl⟩
    · exact ⟨⟨tail L, cons (L 0) (cons true (cons true R)), .F⟩, by simp [Twin.step, H58953.step, TM.step, H58953.trans], ⟨tail L, cons (L 0) (cons false (cons true R)), .D⟩,
        .inr (by simp [steps, TM.steps, TM.step, trans]), Sim.walk _ _ _⟩
  | b1 L R =>
    exact ⟨⟨L, cons false (cons true R), .F⟩, by simp [Twin.step, H58953.step, TM.step, H58953.trans], ⟨L, cons true (cons true R), .F⟩,
        .inl (by simp [steps, TM.steps, TM.step, trans]), Sim.b2 _ _⟩
  | b2 L R =>
    exact ⟨⟨tail L, cons (L 0) (cons true R), .A⟩, by simp [Twin.step, H58953.step, TM.step, H58953.trans], ⟨tail L, cons (L 0) (cons true R), .A⟩,
        .inl (by simp [steps, TM.steps, TM.step, trans]), Sim.same _ _ _ _ rfl⟩

/-- At a break the two configurations are identical, both in D. -/
theorem sim_at_D {c : Config} {d : Twin.Config} (h : Sim c d) (hd : d.st = .D) : c = ⟨d.l, d.r, .D⟩ := by
  cases h with
  | same l r s t hp =>
    simp only at hd; subst hd
    cases s <;> simp [paired] at hp
    rfl
  | walk L R h => cases hd
  | b1 L R => cases hd
  | b2 L R => cases hd

/-- Break on `D> 1`: the partner halts, this machine does not. -/
theorem break_one {c : Config} {d : Twin.Config} (h : Sim c d) (hd : d.st = .D) (hx : d.r 0 = true) :
    Twin.step d = none ∧ ∃ c', step c = some c' := by
  rw [sim_at_D h hd]
  obtain ⟨l, r, t⟩ := d
  simp only at hd hx; subst hd
  simp [step, Twin.step, H58953.step, TM.step, trans, H58953.trans, hx]

/-- Break on `D> 0 1`: the partner goes on, this machine halts after one more step. -/
theorem break_zero_one {c : Config} {d : Twin.Config} (h : Sim c d) (hd : d.st = .D) (hx : d.r 0 = false)
    (hy : d.r 1 = true) :
    (∃ d', Twin.step d = some d') ∧ ∃ c', step c = some c' ∧ step c' = none := by
  rw [sim_at_D h hd]
  obtain ⟨l, r, t⟩ := d
  simp only at hd hx hy; subst hd
  have e : tail r 0 = true := hy
  simp [step, Twin.step, H58953.step, TM.step, trans, H58953.trans, hx, e]

/-- The two runs from blank tape: `n` steps of the partner, `m` of this machine, `n ≤ m ≤ 3n`. -/
def Run (n : Nat) (c : Config) (d : Twin.Config) : Prop :=
  Twin.steps n Twin.init = some d ∧ ∃ m, n ≤ m ∧ m ≤ 3 * n ∧ steps m init = some c

/-- **A slowed-down copy until the first break.** -/
theorem sim_or_break (n : Nat) :
    (∃ c d, Run n c d ∧ Sim c d) ∨ (∃ k, k < n ∧ ∃ c d, Run k c d ∧ Sim c d ∧ Break d) := by
  induction n with
  | zero => exact .inl ⟨_, _, ⟨rfl, 0, Nat.le_refl _, Nat.le_refl _, rfl⟩, sim_init⟩
  | succ n ih =>
    rcases ih with ⟨c, d, ⟨hd, m, h₁, h₂, hc⟩, hs⟩ | ⟨k, hk, h⟩
    · by_cases hb : Break d
      · exact .inr ⟨n, Nat.lt_succ_self n, c, d, ⟨hd, m, h₁, h₂, hc⟩, hs, hb⟩
      · obtain ⟨d', hd', c', hc', hs'⟩ := sim_step hs hb
        refine .inl ⟨c', d', ⟨?_, ?_⟩, hs'⟩
        · exact steps_seq Twin.trans hd (by simp [TM.steps, hd'] : TM.steps Twin.trans 1 d = some d')
        · rcases hc' with hc' | hc'
          · exact ⟨m + 1, by omega, by omega, steps_seq trans hc hc'⟩
          · exact ⟨m + 3, by omega, by omega, steps_seq trans hc hc'⟩
    · exact .inr ⟨k, Nat.lt_succ_of_lt hk, h⟩

/-- No break at any step of the partner's run. -/
def NoBreak : Prop := ∀ n c d, Run n c d → Sim c d → ¬ Break d

theorem sim_of_noBreak (h : NoBreak) (n : Nat) : ∃ c d, Run n c d ∧ Sim c d := by
  rcases sim_or_break n with h' | ⟨k, _, c, d, hr, hs, hb⟩
  · exact h'
  · exact absurd hb (h k c d hr hs)

/-- With no break, neither machine halts. -/
theorem not_halts_of_noBreak (h : NoBreak) : ¬ HaltsFromBlank ∧ ¬ Twin.HaltsFromBlank := by
  constructor
  · exact not_halts_of_forall trans fun n => by
      obtain ⟨c, _, ⟨_, m, h₁, _, hc⟩, _⟩ := sim_of_noBreak h n
      have e : m = n + (m - n) := by omega
      rw [e] at hc
      exact steps_le trans hc
  · exact not_halts_of_forall Twin.trans fun n => by
      obtain ⟨_, d, ⟨hd, _⟩, _⟩ := sim_of_noBreak h n
      exact ⟨d, hd⟩

/-- If either machine halts, the partner's run reached a break, with this machine simulating it up to there. -/
theorem break_of_halts (h : HaltsFromBlank ∨ Twin.HaltsFromBlank) :
    ∃ n c d, Run n c d ∧ Sim c d ∧ Break d := by
  apply Classical.byContradiction
  intro hn
  have nb : NoBreak := fun n c d hr hs hb => hn ⟨n, c, d, hr, hs, hb⟩
  obtain ⟨h₁, h₂⟩ := not_halts_of_noBreak nb
  rcases h with h | h
  · exact h₁ h
  · exact h₂ h

end H139893
