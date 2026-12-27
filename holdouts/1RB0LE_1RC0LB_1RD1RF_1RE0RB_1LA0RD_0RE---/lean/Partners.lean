import HaltNeeds

/-!
# The two other machines with the table of 1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---

* `1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---` is this table with other names of the states, started in state C;
* `1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---` is this table mirrored, with other names of the states, started in state E.

`img_steps` turns a run of theirs into a run of this table, so the simulator of `Game.lean` and the condition of
`HaltNeeds.lean` hold for them too.
-/

namespace H3006

open TM

/-- The table of `1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---`. -/
def transC : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .R, .F)
  | .B, false => some (true, .R, .C)
  | .B, true => some (false, .R, .E)
  | .C, false => some (true, .L, .D)
  | .C, true => some (false, .R, .B)
  | .D, false => some (true, .R, .E)
  | .D, true => some (false, .L, .C)
  | .E, false => some (true, .R, .A)
  | .E, true => some (false, .L, .E)
  | .F, false => some (false, .R, .C)
  | .F, true => none

/-- The table of `1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---`. -/
def transE : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .E)
  | .B, false => some (true, .L, .C)
  | .B, true => some (false, .R, .A)
  | .C, false => some (true, .L, .D)
  | .C, true => some (false, .R, .C)
  | .D, false => some (true, .L, .E)
  | .D, true => some (true, .L, .F)
  | .E, false => some (true, .L, .A)
  | .E, true => some (false, .L, .C)
  | .F, false => some (false, .L, .A)
  | .F, true => none

/-- The names used here for the states of the first machine. -/
def nameC : St → St
  | .A => .C | .B => .D | .C => .E | .D => .A | .E => .B | .F => .F

/-- The names used here for the states of the second machine. -/
def nameE : St → St
  | .A => .E | .B => .A | .C => .B | .D => .C | .E => .D | .F => .F

def imgC (c : Config) : Config := ⟨c.l, c.r, nameC c.st⟩

/-- The mirror image: the head stands on the first cell of the right tape. -/
def imgE (c : Config) : Config := ⟨tail c.r, cons (c.r 0) c.l, nameE c.st⟩

theorem stepC (c : Config) : TM.step trans (imgC c) = (TM.step transC c).map imgC := by
  obtain ⟨l, r, q⟩ := c
  cases q <;> cases h : r 0 <;> simp [TM.step, imgC, nameC, trans, transC, h]

theorem stepE (c : Config) : TM.step trans (imgE c) = (TM.step transE c).map imgE := by
  obtain ⟨l, r, q⟩ := c
  have e := split l
  cases q <;> cases h : r 0 <;> simp [TM.step, imgE, nameE, trans, transE, h, ← e]

section
variable {δ : St → Bool → Option (Bool × Dir × St)} {img : Config → Config}

theorem img_steps (hs : ∀ c, TM.step trans (img c) = (TM.step δ c).map img) :
    ∀ n c, TM.steps trans n (img c) = (TM.steps δ n c).map img
  | 0, _ => rfl
  | n + 1, c => by
    simp only [TM.steps, hs c]
    cases TM.step δ c with
    | none => rfl
    | some c' => exact img_steps hs n c'

theorem img_run (hs : ∀ c, TM.step trans (img c) = (TM.step δ c).map img) {n : Nat} {c : Config}
    (h : ∃ x, steps n (img c) = some x) : ∃ x, TM.steps δ n c = some x := by
  obtain ⟨x, h⟩ := h
  rw [H3006.steps, img_steps hs] at h
  cases e : TM.steps δ n c with
  | none => rw [e] at h; cases h
  | some c' => exact ⟨c', rfl⟩

theorem img_halts (hs : ∀ c, TM.step trans (img c) = (TM.step δ c).map img) {c : Config} (h : Halts δ c) :
    Halts trans (img c) := by
  obtain ⟨n, c', h1, h2⟩ := h
  exact ⟨n, img c', by rw [img_steps hs, h1]; rfl, by rw [hs, h2]; rfl⟩
end

theorem imgC_blank : imgC (blankCfg .A) = blankCfg .C := rfl

theorem imgE_blank : imgE (blankCfg .A) = blankCfg .E := by
  show (⟨tail blank, cons false blank, .E⟩ : Config) = _
  rw [cons_false_blank]; rfl

/-! ## Where the simulator starts -/

def startC : Rec := .one 4 []

theorem reachC : steps 43 (blankCfg .C) = some (erec startC.tape) :=
  blank_reaches trans (show fsteps 43 (FCfg.blank .C) =
    some ⟨[true, false, true, false, true, false, true, false, true], [], .E⟩ by decide +kernel)

def startE : Rec := .one 0 [.c true, .c true]

theorem reachE : steps 7 (blankCfg .E) = some (erec startE.tape) := rfl

theorem runs_from {q : St} {k : Nat} {s : Rec} (h₀ : steps k (blankCfg q) = some (erec s.tape)) {f N : Nat}
    (h : go f N s = true) : ∃ x, steps N (blankCfg q) = some x := by
  obtain ⟨x, h1⟩ := go_ok h
  have h2 := steps_seq trans h₀ h1
  rw [Nat.add_comm] at h2
  exact steps_le trans h2

theorem runsC {f N : Nat} (h : go f N startC = true) : ∃ x, TM.steps transC N (blankCfg .A) = some x :=
  img_run stepC (by rw [imgC_blank]; exact runs_from reachC h)

theorem runsE {f N : Nat} (h : go f N startE = true) : ∃ x, TM.steps transE N (blankCfg .A) = some x :=
  img_run stepE (by rw [imgE_blank]; exact runs_from reachE h)

/-! ## What a halt needs -/

/-- If `1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---` halts from blank tape, its run has a `Bad` E-record. -/
theorem halt_needsC (h : Halts transC (blankCfg .A)) :
    ∃ n T, steps n (imgC (blankCfg .A)) = some (erec T) ∧ Bad T :=
  halt_needs_from (q := .C) reachC (img_halts stepC h)

/-- If `1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---` halts from blank tape, its mirrored run has a `Bad` E-record. -/
theorem halt_needsE (h : Halts transE (blankCfg .A)) :
    ∃ n T, steps n (imgE (blankCfg .A)) = some (erec T) ∧ Bad T := by
  have h := img_halts stepE h
  rw [imgE_blank] at h ⊢
  exact halt_needs_from (q := .E) reachE h

end H3006
