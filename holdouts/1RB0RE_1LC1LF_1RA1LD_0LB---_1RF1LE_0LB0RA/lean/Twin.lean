import Blank

/-!
# The same machine as 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---, started in another state

Rename the states A B C D E F of this machine to E C D F A B.  Then the two tables differ in one place only: D on a 0
moves left here (`0LB`) and right there (`0RB` in this machine's names).  State D is entered only from C on a 1, so
the cell on its right is a 1, and after the move to the right two more steps (`1LF`, `0LB`) lead to the very tape and
state that this machine reaches at once.  So from every configuration with this property the two halt together
(`halts_iff`).  From blank tape: this machine, started in A, halts if and only if the other table, started in E, does
(`halts_iff_blank`).
-/

namespace H129533

open TM

/-- The table of 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---. -/
def twin : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .L, .A)
  | .B, false => some (false, .L, .C)
  | .B, true => some (false, .R, .E)
  | .C, false => some (true, .L, .D)
  | .C, true => some (true, .L, .B)
  | .D, false => some (true, .R, .E)
  | .D, true => some (true, .L, .F)
  | .E, false => some (true, .R, .C)
  | .E, true => some (false, .R, .A)
  | .F, false => some (false, .R, .C)
  | .F, true => none

/-- The name of a state of this machine in the other table. -/
def nm : St → St
  | .A => .E
  | .B => .C
  | .C => .D
  | .D => .F
  | .E => .A
  | .F => .B

def tr (c : Config) : Config := ⟨c.l, c.r, nm c.st⟩

/-- In state D the cell to the right of the head is a 1. -/
def Ok (c : Config) : Prop := c.st = .D → c.r 1 = true

theorem tape_eta (s : Tape) : s = cons (s 0) (tail s) := by funext n; cases n <;> rfl

/-- One step here is one or three steps there. -/
theorem sim {c d : Config} (hc : Ok c) (h : step c = some d) :
    Ok d ∧ ∃ k, 0 < k ∧ TM.steps twin k (tr c) = some (tr d) := by
  obtain ⟨l, r, q⟩ := c
  have e := tape_eta r
  generalize r 0 = a at e
  generalize tail r = r' at e
  subst e
  cases q <;> cases a
  case D.false =>
    have h1 : r' 0 = true := hc rfl
    have e := tape_eta r'
    rw [h1] at e
    generalize tail r' = r'' at e
    subst e
    cases h
    exact ⟨fun h => (nomatch h), 3, by omega, rfl⟩
  case D.true => cases h
  all_goals
    cases h
    refine ⟨?_, 1, by omega, rfl⟩
    first
      | exact fun _ => rfl
      | (intro h; cases h)

theorem halt_iff_step {c : Config} : step c = none ↔ TM.step twin (tr c) = none := by
  obtain ⟨l, r, q⟩ := c
  have e := tape_eta r
  generalize r 0 = a at e
  generalize tail r = r' at e
  subst e
  cases q <;> cases a <;> simp [step, TM.step, trans, twin, tr, nm]

theorem steps_add (m k : Nat) (c : Config) : TM.steps twin (m + k) c = (TM.steps twin m c).bind (TM.steps twin k) := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + k = (m + k) + 1 by omega]
    cases hs : TM.step twin c with
    | none => simp [TM.steps, hs]
    | some d => rw [TM.steps_succ_of_step twin _ hs, TM.steps_succ_of_step twin _ hs, ih d]

/-- **The two halt together** from every configuration that has a 1 to the right of the head in state D. -/
theorem halts_iff {c : Config} (hc : Ok c) : TM.Halts trans c ↔ TM.Halts twin (tr c) := by
  constructor
  · rintro ⟨n, d, h, hd⟩
    induction n generalizing c with
    | zero => cases h; exact ⟨0, _, rfl, halt_iff_step.1 hd⟩
    | succ n ih =>
      cases hs : step c with
      | none => exact ⟨0, _, rfl, halt_iff_step.1 hs⟩
      | some e =>
        rw [TM.steps_succ_of_step trans n hs] at h
        obtain ⟨he, k, _, hk⟩ := sim hc hs
        obtain ⟨m, f, h1, h2⟩ := ih he h
        exact ⟨k + m, f, TM.steps_seq twin hk h1, h2⟩
  · rintro ⟨n, d, h, hd⟩
    induction n using Nat.strongRecOn generalizing c with
    | _ n ih =>
      cases hs : step c with
      | none => exact ⟨0, _, rfl, hs⟩
      | some e =>
        obtain ⟨he, k, hk0, hk⟩ := sim hc hs
        by_cases hkn : k ≤ n
        · obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
          have h' : TM.steps twin m (tr e) = some d := by
            rw [steps_add, hk] at h; exact h
          obtain ⟨m', f, h1, h2⟩ := ih m (by omega) he h'
          exact ⟨m' + 1, f, by rw [TM.steps_succ_of_step trans m' hs]; exact h1, h2⟩
        · obtain ⟨j, rfl⟩ : ∃ j, k = n + (j + 1) := ⟨k - n - 1, by omega⟩
          exact absurd (TM.steps_halt twin h hd j) (by rw [hk]; simp)

/-- **This machine halts from blank tape if and only if the other table halts from blank tape started in E.** -/
theorem halts_iff_blank : HaltsFromBlank ↔ TM.Halts twin (TM.blankCfg .E) :=
  halts_iff (c := init) fun h => (nomatch h)

end H129533
