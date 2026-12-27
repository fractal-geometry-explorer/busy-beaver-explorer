import Fast
import TM.SameTable

/-!
# The twin: the same fourteen rules from another start

1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC is this table with other names for the states and left and right exchanged,
started in this table's state D.  Two steps later its tape is the pair of lists `[1]`, `[1]` in state A.  So the rules of
`Lists.lean` and the fast run of `Fast.lean` hold for it as they are.
-/

namespace H39050.Twin

open TM Lists Fast

/-- The table of 1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC. -/
def trans' : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (true, .R, .D)
  | .B, false => some (true, .L, .C) | .B, true => some (false, .R, .F)
  | .C, false => some (true, .L, .D) | .C, true => some (false, .L, .B)
  | .D, false => some (true, .R, .E) | .D, true => some (false, .R, .B)
  | .E, false => none | .E, true => some (true, .R, .A)
  | .F, false => some (false, .L, .A) | .F, true => some (true, .R, .C)

/-- This table's states in the names of the twin. -/
def name : St → St
  | .A => .C | .B => .D | .C => .E | .D => .A | .E => .B | .F => .F

theorem same (q : St) (b : Bool) : trans' (name q) b = (trans q b).map fun t => (t.1, t.2.1.flip, name t.2.2) := by
  cases q <;> cases b <;> rfl

/-- The first two steps from blank tape in state D. -/
theorem start : steps 2 (blankCfg .D) = some (cfg (.A, [1], [1])) := by
  have h : steps 2 ⟨cons false blank, cons false blank, .D⟩ = some ⟨cons true blank, cons true blank, .A⟩ := rfl
  simp only [cfg, T, rep, app, cons_false_blank] at h ⊢; exact h

/-- The twin halts from blank tape exactly when the rules, started from `[1]`, `[1]` in A, come to state C with a left
list that is empty or starts with 0. -/
theorem halts_iff : Halts trans' (blankCfg .A) ↔ ∃ k l r, iter k (.A, [1], [1]) = some (.C, l, r) ∧ hd l = 0 := by
  rw [show blankCfg St.A = blankCfg (name .D) from rfl, halts_mirror trans trans' name same .D]
  constructor
  · rintro ⟨n, d, hd, hs⟩
    have ⟨k, hk⟩ : ∃ k, iter k (.A, [1], [1]) = none := by
      refine Classical.byContradiction fun hn => not_halts_of_forall trans (fun n => ?_) ⟨n, d, hd, hs⟩
      cases h : iter n (.A, [1], [1]) with
      | none => exact absurd ⟨n, h⟩ hn
      | some d =>
        have ⟨m, hm, h2⟩ := iter_steps n h
        exact steps_le trans (b := 2 + m - n) (by rw [show n + (2 + m - n) = 2 + m by omega]; exact steps_seq trans start h2)
    have ⟨j, ⟨q, l, r⟩, h1, h2⟩ := iter_none k _ hk
    obtain ⟨rfl, h0⟩ := (next_none ..).1 h2
    exact ⟨j, l, r, h1, h0⟩
  · rintro ⟨k, l, r, h, h0⟩
    have ⟨n, _, h2⟩ := iter_steps k h
    exact ⟨2 + n, _, steps_seq trans start h2, halt_of_none ((next_none ..).2 ⟨rfl, h0⟩)⟩

/-- Both runs come to the same kind of tape, the fixed front of the phases (`home` in `Phases.lean`) and a short list
behind it: the twin after 59 rules with `0 0 5` behind, this machine after 78 rules with `0 0 10`. -/
theorem twin_home : iter 59 (.A, [1], [1]) = some (.E, [1], [0, 0, 0, 6, 4, 5, 0, 0, 5]) := by decide +kernel
theorem this_home : iter 78 (.A, [], []) = some (.E, [1], [0, 0, 0, 6, 4, 5, 0, 0, 10]) := by decide +kernel

/-- The fast run from the twin's start: `f` rules or jumps, and the steps they make. -/
def fast (f : Nat) : Nat := (drive f 0 [] (.A, [(one, one)], [(one, one)]) 0 0).2

theorem runs_of_fast {f N : Nat} (h : N ≤ fast f) : ∃ c, TM.steps trans' N (blankCfg .A) = some c := by
  have h1 := drive_sound f 0 [] (.A, [(one, one)], [(one, one)]) 0 0 (Go.refl _)
  have h2 := steps_seq trans start h1
  have ⟨c, hc⟩ : ∃ c, steps N (blankCfg .D) = some c := steps_le trans (b := 2 + fast f - N) (by
    rw [show N + (2 + fast f - N) = 2 + fast f by omega]; exact h2)
  have hm : ∀ (n : Nat) (c d : Config), steps n c = some d → TM.steps trans' n (mirrorCfg name c) = some (mirrorCfg name d) := by
    intro n
    induction n with
    | zero => intro c d e; cases e; rfl
    | succ n ih =>
      intro c d e
      simp only [TM.steps, step_mirrorCfg trans trans' name same c] at e ⊢
      cases hc : TM.step trans c with
      | none => rw [hc] at e; cases e
      | some c' => rw [hc] at e; exact ih c' d e
  have := hm N _ _ hc
  rw [mirrorCfg_blank] at this
  exact ⟨_, this⟩

/-- No halt in the twin's first 10^6 steps, by the kernel alone. -/
theorem runs_kernel : ∃ c, TM.steps trans' (10 ^ 6) (blankCfg .A) = some c :=
  runs_of_fast (f := 12000) (by decide +kernel)

/-- No halt in the twin's first 10^120 steps. -/
theorem runs_native : ∃ c, TM.steps trans' (10 ^ 120) (blankCfg .A) = some c :=
  runs_of_fast (f := 1000000) (by native_decide)

end H39050.Twin
