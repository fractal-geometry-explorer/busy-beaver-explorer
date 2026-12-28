import Trigger

/-!
# One map for the four holdouts with this table

Four holdouts have the table of 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---, started in another state (and three of
them, in the standard notation, with other state names, two in a mirror).  Each reaches a counter list within 28
steps, so by `halts_iff` (`Rebuild.lean`) whether it halts from blank tape is a question about the one map `visit`
started from one short list:

| machine | first list | theorem |
|---|---|---|
| 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD--- | 2, 2 (separator 0), step 28 | `twin_halts_iff` |
| 1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC--- | 1, step 3 | `solid_halts_iff` |
| 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA--- | 2, step 15 | `sweep_halts_iff` |
| 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB--- | 4, step 22 | `drain_halts_iff` |

Written by hand; kernel only.
-/

namespace H16609

open TM

section
variable {Q₁ : Type} {δ₁ : Q₁ → Bool → Option (Bool × Dir × Q₁)}

/-- Two machines that move in step halt together. -/
theorem halts_map (f : Config → Cfg Q₁) (h : ∀ c, TM.step δ₁ (f c) = (TM.step trans c).map f) (c : Config) :
    Halts δ₁ (f c) ↔ Halts trans c := by
  have hs : ∀ (n : Nat) (c : Config), TM.steps δ₁ n (f c) = (steps n c).map f := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih =>
      intro c
      have h1 := h c
      simp only [TM.steps]
      rw [h1]
      cases TM.step trans c with
      | none => rfl
      | some c' => exact ih c'
  constructor
  · rintro ⟨n, d, h1, h2⟩
    rw [hs n c] at h1
    cases hc : steps n c with
    | none => rw [hc] at h1; cases h1
    | some e =>
      rw [hc] at h1
      cases h1
      refine ⟨n, e, hc, ?_⟩
      rw [h e] at h2
      cases h3 : TM.step trans e with
      | none => rfl
      | some x => rw [h3] at h2; cases h2
  · rintro ⟨n, d, h1, h2⟩
    refine ⟨n, f d, ?_, ?_⟩
    · rw [hs n c, show steps n c = some d from h1]; rfl
    · rw [h d, show TM.step trans d = none from h2]; rfl

/-- Halting from blank tape, moved to a configuration of the run. -/
theorem halts_from {q : Q₁} {n : Nat} {c : Cfg Q₁} (h : TM.steps δ₁ n (blankCfg q) = some c) :
    Halts δ₁ (blankCfg q) ↔ Halts δ₁ c := by
  constructor
  · intro hb
    refine Classical.byContradiction fun hc => not_halts_of_forall δ₁ (fun m => ?_) hb
    cases hm : TM.steps δ₁ m c with
    | some d =>
      have h2 := steps_seq δ₁ h hm
      rw [Nat.add_comm] at h2
      exact steps_le δ₁ h2
    | none =>
      exfalso
      apply hc
      clear hc hb h
      induction m generalizing c with
      | zero => simp at hm
      | succ m ih =>
        cases hs : TM.step δ₁ c with
        | none => exact ⟨0, c, rfl, hs⟩
        | some d =>
          rw [steps_succ_of_step δ₁ m hs] at hm
          obtain ⟨k, e, h1, h2⟩ := ih hm
          exact ⟨k + 1, e, by rw [steps_succ_of_step δ₁ k hs]; exact h1, h2⟩
  · rintro ⟨m, d, h1, h2⟩
    exact ⟨n + m, d, steps_seq δ₁ h h1, h2⟩

end

/-! ## The three other tables -/

/-- 1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC--- -/
def solid : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (true, .R, .E)
  | .B, false => some (true, .L, .C) | .B, true => some (false, .L, .D)
  | .C, false => some (true, .R, .A) | .C, true => some (false, .L, .D)
  | .D, false => some (true, .L, .A) | .D, true => some (true, .L, .B)
  | .E, false => some (false, .R, .C) | .E, true => some (true, .R, .F)
  | .F, false => some (true, .R, .C) | .F, true => none

/-- 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA--- -/
def sweep : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (false, .L, .D)
  | .B, false => some (true, .R, .C) | .B, true => some (true, .R, .E)
  | .C, false => some (true, .L, .A) | .C, true => some (false, .L, .D)
  | .D, false => some (true, .L, .B) | .D, true => some (true, .L, .C)
  | .E, false => some (false, .R, .A) | .E, true => some (true, .R, .F)
  | .F, false => some (true, .R, .A) | .F, true => none

/-- 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB--- -/
def drain : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (false, .R, .E)
  | .B, false => some (true, .L, .C) | .B, true => some (false, .R, .E)
  | .C, false => some (true, .L, .A) | .C, true => some (true, .L, .D)
  | .D, false => some (false, .L, .B) | .D, true => some (true, .L, .F)
  | .E, false => some (true, .R, .C) | .E, true => some (true, .R, .A)
  | .F, false => some (true, .L, .B) | .F, true => none

def toSolid : St → St | .A => .D | .B => .A | .C => .B | .D => .C | .E => .E | .F => .F
def toSweep : St → St | .A => .D | .B => .B | .C => .C | .D => .A | .E => .E | .F => .F
def toDrain : St → St | .A => .E | .B => .C | .C => .A | .D => .B | .E => .D | .F => .F

theorem solid_mirror : ∀ q b, solid (toSolid q) b = (trans q b).map (fun t => (t.1, t.2.1.flip, toSolid t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

theorem sweep_mirror : ∀ q b, sweep (toSweep q) b = (trans q b).map (fun t => (t.1, t.2.1.flip, toSweep t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

theorem drain_rename : ∀ q b, drain (toDrain q) b = (trans q b).map (fun t => (t.1, t.2.1, toDrain t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-! ## The four theorems -/

theorem twin_start : TM.steps trans 28 (blankCfg .A) = some (V 2 [(false, 2)]) :=
  blank_reaches trans (q := St.A) (n := 28) (c := ⟨[false, true, false, true, false, false, true, false, true], [], .A⟩) (by decide +kernel)

theorem twin_halts_iff : HaltsFromBlank ↔ ∃ n, orbit n (.go 2 [(false, 2)]) = .halt := by
  exact (halts_from twin_start).trans (halts_iff 2 _ (by omega) ⟨fun _ h => (by cases h), trivial⟩)

theorem solid_start : TM.steps solid 3 (blankCfg .A) = some (mirrorCfg toSolid (V 1 [])) :=
  blank_reaches solid (q := St.A) (n := 3) (c := ⟨[], [false, false, true], .D⟩) (by decide +kernel)

theorem solid_halts_iff : TM.Halts solid (blankCfg .A) ↔ ∃ n, orbit n (.go 1 []) = .halt := by
  exact (halts_from solid_start).trans ((halts_map _ (step_mirrorCfg trans solid toSolid solid_mirror) _).trans
    (halts_iff 1 [] (by omega) trivial))

theorem sweep_start : TM.steps sweep 15 (blankCfg .A) = some (mirrorCfg toSweep (V 2 [])) := by
  have h := blank_reaches sweep (q := St.A) (n := 15) (c := ⟨[], [false, false, true, false, true, false], .D⟩)
    (by decide +kernel)
  rw [h]
  show some (⟨blank, cons false (cons false (cons true (cons false (cons true (cons false blank))))), .D⟩ : Cfg St) = _
  rw [cons_false_blank]; rfl

theorem sweep_halts_iff : TM.Halts sweep (blankCfg .A) ↔ ∃ n, orbit n (.go 2 []) = .halt := by
  exact (halts_from sweep_start).trans ((halts_map _ (step_mirrorCfg trans sweep toSweep sweep_mirror) _).trans
    (halts_iff 2 [] (by omega) trivial))

theorem drain_start : TM.steps drain 22 (blankCfg .A) = some (renameCfg toDrain (V 4 [])) :=
  blank_reaches drain (q := St.A) (n := 22) (c := ⟨[false, true, false, true, false, true, false, true], [], .E⟩) (by decide +kernel)

theorem drain_halts_iff : TM.Halts drain (blankCfg .A) ↔ ∃ n, orbit n (.go 4 []) = .halt := by
  exact (halts_from drain_start).trans ((halts_map _ (step_renameCfg trans drain toDrain drain_rename) _).trans
    (halts_iff 4 [] (by omega) trivial))

/-- 1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC--- never halts if its run never shows the trigger of `Trigger.lean`. -/
theorem solid_no_halt (ht : ∀ n k ps, orbit n (.go 1 []) = .go k ps → NoTrig ps) :
    ¬ TM.Halts solid (blankCfg .A) := by
  have h := no_halt_of_no_trigger 1 [] (by omega) trivial trivial ht
  rwa [solid_halts_iff, ← halts_iff 1 [] (by omega) trivial]

/-! ## What the map does at the start -/

/-- The first 1,000 visits of each run, computed in the kernel: no halt. -/
def running : Out → Bool | .go _ _ => true | _ => false

theorem first_visits : running (orbit 1000 (.go 1 [])) && running (orbit 1000 (.go 2 [(false, 2)])) &&
    running (orbit 1000 (.go 2 [])) && running (orbit 1000 (.go 4 [])) = true := by decide +kernel

/-- The map does reach the halt from other short lists: 1, 1, 3 with separators 1 and an empty counter between. -/
example : visit 3 [(true, 0), (true, 1)] = .halt := by decide +kernel

end H16609
