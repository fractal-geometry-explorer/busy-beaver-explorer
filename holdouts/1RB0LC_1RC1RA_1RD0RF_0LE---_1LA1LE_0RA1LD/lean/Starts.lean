import Blocks
import TM.SameTable

/-!
# One simulator for three open holdouts

Three open holdouts have the table of 1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD, up to the names of the states and an exchange of left and
right, started in another state.  The simulator of `Blocks.lean` runs from every state, so it serves all three.

| machine | start state here | long run |
|---|---|---|
| 1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD | A | `BlocksLong.lean` |
| 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC | B | `StartBLong.lean` |
| 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE | E | `StartELong.lean` |

Kernel only.
-/

namespace H126068

open TM

/-- If the simulator, started on blank tape in state `q`, reaches `goal` steps, the machine runs that long. -/
theorem blank_runs_from (q : St) {goal n : Nat} (h : goal ≤ run goal n ⟨q, [], false, []⟩ 0) :
    ∃ c, steps goal (blankCfg q) = some c := by
  obtain ⟨s, y, h₁, h₂⟩ := run_sound goal n ⟨q, [], false, []⟩ 0
  have e : X.cfg ⟨q, [], false, []⟩ = blankCfg q := by
    show (⟨blank, cons false blank, q⟩ : Config) = _
    rw [cons_false_blank]; rfl
  rw [e] at h₂
  exact TM.steps_le trans (b := s - goal) (by rw [show goal + (s - goal) = s by omega]; exact h₂)

/-- Machines that move in step run equally long. -/
theorem runs_map {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {f : Config → Cfg Q}
    (h : ∀ c, TM.step δ (f c) = (step c).map f) (n : Nat) : ∀ {c : Config}, (∃ d, steps n c = some d) → ∃ d, TM.steps δ n (f c) = some d := by
  induction n with
  | zero => intro c _; exact ⟨_, rfl⟩
  | succ n ih =>
    rintro c ⟨d, hd⟩
    simp only [steps, step, TM.steps] at hd h ⊢
    rw [h c]
    cases hs : TM.step trans c with
    | none => rw [hs] at hd; cases hd
    | some c' => rw [hs] at hd; exact ih ⟨d, hd⟩

/-- The table of 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC. -/
def startB : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (true, .R, .E)
  | .B, false => some (true, .R, .C) | .B, true => some (false, .R, .F)
  | .C, false => some (false, .L, .D) | .C, true => none
  | .D, false => some (true, .L, .E) | .D, true => some (true, .L, .D)
  | .E, false => some (true, .R, .A) | .E, true => some (false, .L, .B)
  | .F, false => some (false, .R, .E) | .F, true => some (true, .L, .C)

/-- The states here, as those of 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC. -/
def toStartB : St → St
  | .A => .E | .B => .A | .C => .B | .D => .C | .E => .D | .F => .F

theorem startB_table : ∀ q b, startB (toStartB q) b = (trans q b).map (fun t => (t.1, t.2.1, toStartB t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

theorem startB_runs {goal n : Nat} (h : goal ≤ run goal n ⟨.B, [], false, []⟩ 0) :
    ∃ c, TM.steps startB goal (blankCfg .A) = some c :=
  runs_map (step_renameCfg trans startB toStartB startB_table) goal (blank_runs_from .B h)

/-- The table of 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE. -/
def startE : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (true, .R, .A)
  | .B, false => some (true, .L, .C) | .B, true => some (false, .R, .D)
  | .C, false => some (true, .L, .D) | .C, true => some (true, .L, .B)
  | .D, false => some (true, .L, .E) | .D, true => some (false, .L, .F)
  | .E, false => some (false, .R, .A) | .E, true => none
  | .F, false => some (false, .L, .B) | .F, true => some (true, .R, .E)

/-- The states here, as those of 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE. -/
def toStartE : St → St
  | .A => .B | .B => .C | .C => .D | .D => .E | .E => .A | .F => .F

theorem startE_table : ∀ q b, startE (toStartE q) b = (trans q b).map (fun t => (t.1, t.2.1.flip, toStartE t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

theorem startE_runs {goal n : Nat} (h : goal ≤ run goal n ⟨.E, [], false, []⟩ 0) :
    ∃ c, TM.steps startE goal (blankCfg .A) = some c := by
  have r := runs_map (step_mirrorCfg trans startE toStartE startE_table) goal (blank_runs_from .E h)
  rwa [mirrorCfg_blank] at r

end H126068
