import Digits
import Starts

/-!
# Runs of the four holdouts with this table

`from_A`, `from_F`, `from_B`, `from_D` turn laps of the program of `TM/DigitWord.lean` into runs of the machines:

* A: 1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF;
* F: 1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD;
* B: 1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---;
* D: 1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---.

`kernel_A` and so on are short runs by the kernel alone.  Hand-written.
-/

namespace H98843B

open TM

section
variable {Q : Type} {f : H98843M.St → Q} {q : H98843M.St} {n : Nat} {δ : Q → Bool → Option (Bool × Dir × Q)}

/-- A run of a table is a run of the same table with other names of the states. -/
theorem runs_rename (hδ : ∀ q b, δ (f q) b = (H98843M.trans q b).map (fun t => (t.1, t.2.1, f t.2.2)))
    (h : ∃ c, H98843M.steps n (blankCfg q) = some c) : ∃ c, TM.steps δ n (blankCfg (f q)) = some c := by
  have hs : ∀ (n : Nat) (c : H98843M.Config), TM.steps δ n (renameCfg f c) = (H98843M.steps n c).map (renameCfg f) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih =>
      intro c
      simp only [TM.steps, step_renameCfg H98843M.trans δ f hδ c]
      cases TM.step H98843M.trans c with
      | none => rfl
      | some c' => exact ih c'
  obtain ⟨c, h⟩ := h
  exact ⟨renameCfg f c, by
    show TM.steps δ n (renameCfg f (blankCfg q)) = _
    rw [hs, h]; rfl⟩

/-- The same with left and right exchanged. -/
theorem runs_mirror (hδ : ∀ q b, δ (f q) b = (H98843M.trans q b).map (fun t => (t.1, t.2.1.flip, f t.2.2)))
    (h : ∃ c, H98843M.steps n (blankCfg q) = some c) : ∃ c, TM.steps δ n (blankCfg (f q)) = some c := by
  have hs : ∀ (n : Nat) (c : H98843M.Config), TM.steps δ n (mirrorCfg f c) = (H98843M.steps n c).map (mirrorCfg f) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih =>
      intro c
      simp only [TM.steps, step_mirrorCfg H98843M.trans δ f hδ c]
      cases TM.step H98843M.trans c with
      | none => rfl
      | some c' => exact ih c'
  have e : mirrorCfg f (blankCfg q) = blankCfg (f q) := by
    show (⟨tail blank, cons false blank, f q⟩ : Cfg Q) = ⟨blank, blank, f q⟩
    rw [cons_false_blank]; rfl
  obtain ⟨c, h⟩ := h
  exact ⟨mirrorCfg f c, by rw [← e, hs, h]; rfl⟩

end

/-- The names of the states of 1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF. -/
def toStd : H98843M.St → H98843.St
  | .A => .A | .B => .B | .C => .C | .D => .D | .E => .E | .F => .F

theorem std_table : ∀ q b, H98843.trans (toStd q) b = (H98843M.trans q b).map (fun t => (t.1, t.2.1.flip, toStd t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-! The first frames from blank tape. -/

theorem zeros_blank : ∀ n : Nat, rep n [false] blank = blank
  | 0 => rfl
  | n + 1 => by
    show cons false (rep n [false] blank) = _
    rw [zeros_blank n]; exact cons_false_blank

theorem first (a b : Nat) {q : H98843M.St} {n : Nat} {c : H98843M.Config}
    (h : H98843M.steps n ⟨rep a [false] blank, rep b [false] blank, q⟩ = some c) : H98843M.steps n (blankCfg q) = some c := by
  rwa [zeros_blank, zeros_blank] at h

theorem first_A : H98843M.steps 5 (blankCfg .A) = some (H98843M.cfg ((DW.RFr.a [(0, 2)] 0 []).on [])) := first 2 1 rfl
theorem first_F : H98843M.steps 7 (blankCfg .F) = some (H98843M.cfg ((DW.RFr.a [(0, 3)] 0 []).on [])) := first 3 1 rfl
theorem first_B : H98843M.steps 3 (blankCfg .B) = some (H98843M.cfg ((DW.RFr.a [(0, 1)] 0 []).on [])) := first 1 1 rfl
theorem first_D : H98843M.steps 7 (blankCfg .D) = some (H98843M.cfg ((DW.RFr.a [(0, 1)] 0 [(2, 1)]).on [])) := first 3 2 rfl

variable {k T : Nat}

theorem from_A (h : DW.reaches (.a [(0, 2)] 0 []) k T = true) : ∃ c, H98843.steps (2 ^ T) H98843.init = some c :=
  runs_mirror std_table (H98843M.runs_of_reaches first_A h)

theorem from_F (h : DW.reaches (.a [(0, 3)] 0 []) k T = true) : ∃ c, TM.steps startF (2 ^ T) (blankCfg .A) = some c :=
  runs_mirror startF_table (H98843M.runs_of_reaches first_F h)

theorem from_B (h : DW.reaches (.a [(0, 1)] 0 []) k T = true) : ∃ c, TM.steps startB (2 ^ T) (blankCfg .A) = some c :=
  runs_mirror startB_table (H98843M.runs_of_reaches first_B h)

theorem from_D (h : DW.reaches (.a [(0, 1)] 0 [(2, 1)]) k T = true) : ∃ c, TM.steps startD (2 ^ T) (blankCfg .A) = some c :=
  runs_rename startD_table (H98843M.runs_of_reaches first_D h)

theorem kernel_A : ∃ c, H98843.steps (2 ^ 65) H98843.init = some c := from_A (k := 12) (T := 65) (by decide +kernel)

theorem kernel_F : ∃ c, TM.steps startF (2 ^ 65) (blankCfg .A) = some c := from_F (k := 12) (T := 65) (by decide +kernel)

theorem kernel_B : ∃ c, TM.steps startB (2 ^ 65) (blankCfg .A) = some c := from_B (k := 13) (T := 65) (by decide +kernel)

theorem kernel_D : ∃ c, TM.steps startD (2 ^ 65) (blankCfg .A) = some c := from_D (k := 14) (T := 65) (by decide +kernel)

end H98843B
