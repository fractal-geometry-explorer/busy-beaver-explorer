import Machine
import MStage

/-!
# The stage law for 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- itself

`MStage.lean` proves the chain law of the two-word sweeper family (`chain_event`, `chain_event_open`) for
1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC---, the table of this folder's machine read in a mirror with the states
renamed (C, A, B, E, D, F as A, B, C, D, E, F: `ren`, `is_mirror`). Here that law is carried back to the machine:
each event of the mirrored run is, cell for cell in the mirror, an event of this machine's run
(`chain_event_here`, `chain_event_open_here`). This machine starts in A, which is B of the mirrored table, so its
run from blank tape is the mirrored table's run from blank tape started in B (`halts_iff_mirror`); that run is the
run started in A, one cell over, its step 6 being step 1 there (`start_B_A`, `halts_iff_mirror_A`).

The run lemmas are those of `tools/lean/TM/Insert.lean` (`mirrorCfg`, `step_mirrorCfg`), extended to runs as in `Twin29537.lean`
of the folder of 1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA (bbchallenge 129771). Written by hand; kernel only.
-/

namespace H55410M

open TM

/-- The renaming: this folder's states C, A, B, E, D, F are A, B, C, D, E, F of the mirrored table. -/
def ren : H55410.St → St
  | .A => .B
  | .B => .C
  | .C => .A
  | .D => .E
  | .E => .D
  | .F => .F

theorem is_mirror : ∀ q b, trans (ren q) b = (H55410.trans q b).map (fun t => (t.1, t.2.1.flip, ren t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

theorem mirror_steps (n : Nat) (c : TM.Cfg H55410.St) :
    steps n (mirrorCfg ren c) = (H55410.steps n c).map (mirrorCfg ren) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [steps, H55410.steps, TM.steps, step_mirrorCfg H55410.trans trans ren is_mirror c]
    cases TM.step H55410.trans c with
    | none => rfl
    | some c' => exact ih c'

/-- A run of the mirrored table from a mirror image is the mirror image of a run of this machine. -/
theorem steps_back {n : Nat} {c : TM.Cfg H55410.St} {d : Config} (h : steps n (mirrorCfg ren c) = some d) :
    ∃ c', H55410.steps n c = some c' ∧ mirrorCfg ren c' = d := by
  rw [mirror_steps] at h
  cases hc : H55410.steps n c with
  | none => rw [hc] at h; cases h
  | some c' => rw [hc] at h; exact ⟨c', rfl, Option.some.inj h⟩

/-- This machine halts from blank tape exactly when the mirrored table halts from blank tape started in B. -/
theorem halts_iff_mirror : H55410.HaltsFromBlank ↔ TM.Halts trans (TM.blankCfg St.B) := by
  show TM.Halts H55410.trans (TM.blankCfg H55410.St.A) ↔ _
  rw [← show mirrorCfg ren (TM.blankCfg H55410.St.A) = TM.blankCfg St.B from mirrorCfg_blank ren _]
  constructor
  · rintro ⟨n, c', hn, hs⟩
    exact ⟨n, mirrorCfg ren c', (mirror_steps n _).trans
      (congrArg (Option.map (mirrorCfg ren)) (hn : H55410.steps n _ = some c')),
      by rw [step_mirrorCfg H55410.trans trans ren is_mirror, hs]; rfl⟩
  · rintro ⟨n, d, hn, hs⟩
    obtain ⟨c', hc, rfl⟩ := steps_back hn
    rw [step_mirrorCfg H55410.trans trans ren is_mirror] at hs
    refine ⟨n, c', hc, ?_⟩
    cases hs' : TM.step H55410.trans c' with
    | none => rfl
    | some x => rw [hs'] at hs; cases hs

/-- From blank tape, the mirrored table started in B is after 6 steps where it is after 1 step started in A (`B> 0`
with a 1 on its left). So the two runs are one run, and the stage follower may start the mirrored table in A. -/
theorem start_B_A : steps 6 (TM.blankCfg St.B) = some ⟨cons true blank, blank, .B⟩ ∧
    steps 1 (TM.blankCfg St.A) = some ⟨cons true blank, blank, .B⟩ := by
  constructor
  · simp [TM.steps, TM.step, trans, TM.blankCfg, blank, tail]
    constructor <;> (funext n; rcases n with _ | _ | n <;> rfl)
  · rfl

/-- **This machine halts from blank tape exactly when the mirrored table halts from blank tape (in A).** -/
theorem halts_iff_mirror_A : H55410.HaltsFromBlank ↔ TM.Halts trans init := by
  rw [halts_iff_mirror, halts_iff_of_steps' (δ := trans) start_B_A.1, halts_iff_of_steps' (δ := trans) start_B_A.2]

/-- **The stage law for this machine.** A configuration of this machine whose mirror image is an event (left words
`us`, Z, the chain `its`, `l`) runs to one whose mirror image is the next event, whenever `linc` and `evNext` are
defined. -/
theorem chain_event_here (BL B : Tape) {n : Nat} {us us' : List LU} {z : List Bool} {its : List Item} {l : Item}
    {r : List Bool × List Item × Item} (hl : linc n us = some us') (h : evNext z its l = some r)
    {c : TM.Cfg H55410.St}
    (hc : mirrorCfg ren c = ⟨cons false (lenc BL us), cons false (enc zd z (encT B its l)), .A⟩) :
    ∃ t c', H55410.steps t c = some c' ∧
      mirrorCfg ren c' = ⟨cons false (lenc BL us'), cons false (enc zd r.1 (encT B r.2.1 r.2.2)), .A⟩ := by
  obtain ⟨t, ht⟩ := chain_event (B := B) BL hl h
  rw [← hc] at ht
  obtain ⟨c', h1, h2⟩ := steps_back ht
  exact ⟨t, c', h1, h2⟩

/-- The same with an open last item (`chain_event_open`). -/
theorem chain_event_open_here (BL B : Tape) {n : Nat} {us us' : List LU} {z : List Bool} {its : List Item}
    {q : List Bool} {r : List Bool × List Item × List Bool} (hl : linc n us = some us') (h : evNextO z its q = some r)
    {c : TM.Cfg H55410.St}
    (hc : mirrorCfg ren c = ⟨cons false (lenc BL us), cons false (enc zd z (encO B its q)), .A⟩) :
    ∃ t c', H55410.steps t c = some c' ∧
      mirrorCfg ren c' = ⟨cons false (lenc BL us'), cons false (enc zd r.1 (encO B r.2.1 r.2.2)), .A⟩ := by
  obtain ⟨t, ht⟩ := chain_event_open (B := B) BL hl h
  rw [← hc] at ht
  obtain ⟨c', h1, h2⟩ := steps_back ht
  exact ⟨t, c', h1, h2⟩

end H55410M
