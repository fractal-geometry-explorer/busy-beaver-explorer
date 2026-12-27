import Inv
import TM.Insert

/-!
# The stack model decides 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC too

`1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC` (bbchallenge id 73584) is this machine's table mirrored and renamed,
started in state B. Four steps from blank tape in B is the model state `CALL(3, ε)` on the empty stack, which
satisfies `Inv`; `inv_step` and `mrun_sound` hold for every state, so `halts_iff_model` carries over unchanged
from that start.
-/

namespace H129887

open TM

/-- The model halts from `s0`. -/
def ModelHaltsFrom (s0 : MS) (k0 : Nat) : Prop := ∃ n s K, mrun n s0 k0 = some (s, K) ∧ mstep s = .halt

/-- **`halts_iff_model` from any state of the model that satisfies `Inv`.** -/
theorem halts_iff_from {c : Config} {k0 : Nat} {s0 : MS} (h0 : steps k0 c = some (den s0)) (hi0 : Inv s0) :
    Halts trans c ↔ ModelHaltsFrom s0 k0 := by
  have total : ¬ ModelHaltsFrom s0 k0 → ∀ n, ∃ s K, mrun n s0 k0 = some (s, K) ∧ Inv s ∧ n ≤ K - k0 ∧ k0 ≤ K := by
    intro hn n
    induction n with
    | zero => exact ⟨s0, k0, rfl, hi0, by omega, Nat.le_refl _⟩
    | succ n ih =>
      obtain ⟨s, K, h, hi, hK, hK0⟩ := ih
      rcases inv_step s hi with hh | ⟨s', d, hs, hi', hd⟩
      · exact absurd ⟨n, s, K, h, hh⟩ hn
      · exact ⟨s', K + d, mrun_snoc n s0 k0 s K h s' d hs, hi', by omega, by omega⟩
  constructor
  · intro hh
    refine Classical.byContradiction fun hn => ?_
    apply not_halts_of_forall trans _ hh
    apply forall_of_unbounded trans (fun m => ∃ n s K, mrun n s0 k0 = some (s, K) ∧ m = K)
    · intro n
      obtain ⟨s, K, h, _, hK, _⟩ := total hn n
      exact ⟨K, by omega, n, s, K, h, rfl⟩
    · rintro m ⟨n, s, K, h, hm⟩
      obtain ⟨d, hK, hd⟩ := mrun_sound n s0 k0 s K h
      exact ⟨den s, by rw [hm, hK]; exact steps_seq trans h0 hd⟩
  · rintro ⟨n, s, K, h, hh⟩
    obtain ⟨d, hK, hd⟩ := mrun_sound n s0 k0 s K h
    obtain ⟨c', hc, hstop⟩ := mstep_halt s hh
    exact ⟨k0 + d + 3, c', steps_seq trans (steps_seq trans h0 hd) hc, hstop⟩

/-- Started in state B, the table is at `CALL(3, ε)` on the empty stack after four steps. -/
theorem fromB_start : steps 4 (blankCfg .B) = some (den ⟨[], .call 3 []⟩) := rfl

theorem halts_iff_fromB : Halts trans (blankCfg .B) ↔ ModelHaltsFrom ⟨[], .call 3 []⟩ 4 :=
  halts_iff_from fromB_start ⟨fok_nil, by omega⟩

end H129887

namespace H73584

open TM

inductive St where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- The transition table of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC. -/
def trans : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .R, .F)
  | .B, false => some (true, .L, .C)
  | .B, true => some (true, .R, .D)
  | .C, false => some (true, .L, .A)
  | .C, true => some (true, .L, .C)
  | .D, false => some (true, .R, .A)
  | .D, true => some (true, .R, .E)
  | .E, false => some (false, .R, .B)
  | .E, true => some (false, .L, .D)
  | .F, false => none
  | .F, true => some (false, .L, .C)

def text : String := "1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC"

abbrev HaltsFromBlank : Prop := TM.Halts trans (TM.blankCfg .A)

/-- This machine's states as states of 1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA (with the tape mirrored). -/
def f : St → H129887.St
  | .A => .B
  | .B => .C
  | .C => .A
  | .D => .D
  | .E => .E
  | .F => .F

theorem hδ : ∀ q b, H129887.trans (f q) b = (trans q b).map (fun t => (t.1, t.2.1.flip, f t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-- **halts_iff**: 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC halts from blank tape iff the stack model of
1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA halts from `CALL(3, ε)` on the empty stack. Kernel only. -/
theorem halts_iff : HaltsFromBlank ↔ H129887.ModelHaltsFrom ⟨[], .call 3 []⟩ 4 := by
  have h := halts_of_map trans H129887.trans (mirrorCfg f) (step_mirrorCfg trans H129887.trans f hδ) (blankCfg .A)
  rw [show mirrorCfg f (blankCfg .A) = blankCfg (f .A) from mirrorCfg_blank f .A] at h
  exact h.trans H129887.halts_iff_fromB

end H73584
