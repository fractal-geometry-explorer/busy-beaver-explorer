import WallRows
import TM.CarryRun

/-!
# The run of `WallRows.lean`, for the three holdouts that share the table

`WallRows.runs_ok` is about one table and a start state.  The three holdouts are this table with the states renamed and
started in A, in F and, with left and right exchanged, in D.
-/

namespace TM.WallRows

/-- The machine `m`, started in state A on blank tape, makes `10^e` steps without halting. -/
def NoHalt (m : String) (e : Nat) : Prop := ∃ c, steps (CarryRun.ofText m) (10 ^ e) (blankCfg 0) = some c

theorem steps_map {Q Q' : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {δ' : Q' → Bool → Option (Bool × Dir × Q')}
    (f : Cfg Q → Cfg Q') (h : ∀ c, TM.step δ' (f c) = (TM.step δ c).map f) :
    ∀ (n : Nat) (c : Cfg Q), steps δ' n (f c) = (steps δ n c).map f
  | 0, _ => rfl
  | n + 1, c => by
    simp only [steps, h c]
    cases TM.step δ c with
    | none => rfl
    | some c' => exact steps_map f h n c'

theorem noHalt_rename {m : String} {e : Nat} (q : S) (f : S → Fin 6) (hq : f q = 0)
    (hδ : ∀ q b, CarryRun.ofText m (f q) b = (tr q b).map (fun t => (t.1, t.2.1, f t.2.2)))
    (h : ∃ c, steps tr (10 ^ e) (blankCfg q) = some c) : NoHalt m e := by
  obtain ⟨c, hc⟩ := h
  refine ⟨renameCfg f c, ?_⟩
  have := steps_map (renameCfg f) (step_renameCfg tr (CarryRun.ofText m) f hδ) (10 ^ e) (blankCfg q)
  rw [hc] at this
  rw [← hq]; exact this

theorem noHalt_mirror {m : String} {e : Nat} (q : S) (f : S → Fin 6) (hq : f q = 0)
    (hδ : ∀ q b, CarryRun.ofText m (f q) b = (tr q b).map (fun t => (t.1, t.2.1.flip, f t.2.2)))
    (h : ∃ c, steps tr (10 ^ e) (blankCfg q) = some c) : NoHalt m e := by
  obtain ⟨c, hc⟩ := h
  refine ⟨mirrorCfg f c, ?_⟩
  have := steps_map (mirrorCfg f) (step_mirrorCfg tr (CarryRun.ofText m) f hδ) (10 ^ e) (blankCfg q)
  rw [hc, mirrorCfg_blank] at this
  rw [← hq]; exact this

def nameA : S → Fin 6 | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5
def nameF : S → Fin 6 | .A => 2 | .B => 3 | .C => 1 | .D => 4 | .E => 5 | .F => 0
def nameD : S → Fin 6 | .A => 2 | .B => 5 | .C => 1 | .D => 0 | .E => 3 | .F => 4

theorem noHalt_A {e : Nat} (h : runs .A 30 (10 ^ e) = true) : NoHalt "1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE" e :=
  noHalt_rename .A nameA rfl (by intro q b; cases q <;> cases b <;> decide +kernel) (runs_ok h)

theorem noHalt_F {e : Nat} (h : runs .F 30 (10 ^ e) = true) : NoHalt "1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC" e :=
  noHalt_rename .F nameF rfl (by intro q b; cases q <;> cases b <;> decide +kernel) (runs_ok h)

theorem noHalt_D {e : Nat} (h : runs .D 30 (10 ^ e) = true) : NoHalt "1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---" e :=
  noHalt_mirror .D nameD rfl (by intro q b; cases q <;> cases b <;> decide +kernel) (runs_ok h)

end TM.WallRows
