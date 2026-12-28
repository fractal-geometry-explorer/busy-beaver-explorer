import Runs
import Starts

/-!
# Long runs of the three holdouts with this table

* `runs_A`: 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE;
* `runs_E`: 1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---;
* `runs_C`: 1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---.

None of them halts in its first `2^126976` steps (more than `10^38223`), by the compiled simulator (`native_decide`, see
`check_long.sh`).  `runs_kernel` is a short run by the kernel alone.  Hand-written.
-/

namespace H131953

open TM

/-- A run of the table from state `q` is a run of the mirrored table with other names of the states. -/
theorem runs_mirror {δ' : St → Bool → Option (Bool × Dir × St)} {f : St → St}
    (hδ : ∀ q b, δ' (f q) b = (trans q b).map (fun t => (t.1, t.2.1.flip, f t.2.2))) {q : St} {n : Nat}
    (h : ∃ c, steps n (blankCfg q) = some c) : ∃ c, TM.steps δ' n (blankCfg (f q)) = some c := by
  have hs : ∀ (n : Nat) (c : Config), TM.steps δ' n (mirrorCfg f c) = (steps n c).map (mirrorCfg f) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih =>
      intro c
      simp only [TM.steps, step_mirrorCfg trans δ' f hδ c]
      cases TM.step trans c with
      | none => rfl
      | some c' => exact ih c'
  have e : mirrorCfg f (blankCfg q) = blankCfg (f q) := by
    show (⟨tail blank, cons false blank, f q⟩ : Config) = ⟨blank, blank, f q⟩
    rw [cons_false_blank]; rfl
  obtain ⟨c, h⟩ := h
  exact ⟨mirrorCfg f c, by rw [← e, hs, h]; rfl⟩

theorem runs_kernel : ∃ c, steps (2 ^ 126) init = some c :=
  runs_of_reaches (k := 44) (.inl rfl) (by decide +kernel)

set_option exponentiation.threshold 130000 in
/-- **1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE** does not halt in its first `2^126976` steps. -/
theorem runs_A : ∃ c, steps (2 ^ 126976) init = some c :=
  runs_of_reaches (k := 140) (.inl rfl) (by native_decide)

set_option exponentiation.threshold 130000 in
/-- **1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---** does not halt in its first `2^126976` steps. -/
theorem runs_E : ∃ c, TM.steps startE (2 ^ 126976) (blankCfg .A) = some c :=
  runs_mirror startE_table (q := .E) (runs_of_reaches (k := 130) (.inr (.inr rfl)) (by native_decide))

set_option exponentiation.threshold 130000 in
/-- **1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---** does not halt in its first `2^126976` steps. -/
theorem runs_C : ∃ c, TM.steps startC (2 ^ 126976) (blankCfg .A) = some c :=
  runs_mirror startC_table (q := .C) (runs_of_reaches (k := 134) (.inr (.inl rfl)) (by native_decide))

end H131953
