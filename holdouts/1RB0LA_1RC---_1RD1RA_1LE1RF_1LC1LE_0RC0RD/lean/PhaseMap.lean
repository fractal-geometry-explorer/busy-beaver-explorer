import MirrorBridge
import StdRules
import TM.ClockPhase

/-!
# The phase map of 1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD, and the halts-iff

The table of `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` with the states renamed, started in another state.  The clock
is at the right end; it is described on the mirror image `H44966M` (left and right swapped), where
`TM/ClockPhase.lean` applies with the sweep and the merge of `StdRules.lean`: `J(j) = 1^(6+4j) 0` read from the head
in state F, the P-step from `0^6 A> 0 W`, the sweep leaves `1 0 0 0` beyond the zeros (`spec`).  (`MirrorClock.lean`
writes the same clock with the block as a binary counter.)  `TM.CP.halts_iff` gives the halts-iff for the
mirror image, and `halts_mirror` carries it to the machine (the mirror of blank tape is blank tape).

    halts_iff : (∀ n, orb n ≠ fail) → (HaltsFromBlank ↔ ∃ n, orb n = halt)

A step of the orbit does all the ticks that the zeros on the left and the P-orbit allow, then runs cell by cell to
the next tick start: from the stack of a failed tick (a phase end), or from the point where the zeros ran out (the
second regime of the README, where the block has `1 0` beside it, is a run of such steps: its rounds are ordinary
ticks with the zeros a sweep left).  `fail` means that a checked run did not end within 10^100 steps.  The Python
model `holdouts/R02-clock-word/py/cwmodel.py` computes the same orbit.
-/

namespace H44966B

open TM

theorem zeros_cons' (n : Nat) (Y : Tape) : rep n [false] (cons false Y) = cons false (rep n [false] Y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih]; rfl

/-- The clock of the mirror image in the form of `TM/ClockPhase.lean`. -/
def spec : CP.Spec H44966M.St where
  δ := H44966M.trans
  Y := .F
  Z := .A
  g := 4
  jc := CP.jstd [] 6 4
  PL := [false, false, false, false, false, false]
  PR := [false]
  C := [true, false, false, false]
  sweep := by
    intro j L W
    have h := H44966M.std_sweep j L W
    refine plus_of h ?_ ?_
    · simp only [CP.app_jstd, app_nil]
      show (⟨cons false (cons false (cons false (cons false L))), _, _⟩ : Cfg H44966M.St) = _
      rw [show 6 + 4 * j = 4 * j + 1 + 1 + 1 + 1 + 1 + 1 by omega]
      rfl
    · simp only [CP.app_zs, app_cons, app_nil]
      simp only [zeros_cons']
  merge := by
    intro j L W
    have h := H44966M.std_merge L (rep (5 + 4 * j) [true] (cons false W))
    refine star_of h ?_ ?_
    · simp only [CP.app_jstd, app_nil, app_cons]
      rw [show 6 + 4 * j = 5 + 4 * j + 1 by omega]
      rfl
    · simp only [CP.app_jstd, app_nil, app_cons]
      rw [show 6 + 4 * (j + 1) = 5 + 4 * j + 1 + 1 + 1 + 1 + 1 by omega]
      rfl
  parse := CP.parseStd [] 6 4
  parse_ok := fun r j w h => CP.parseStd_ok [] 6 4 (by decide) r j w h
  FUEL := 10 ^ 100

/-- The machine halts from a configuration iff its mirror image halts from the mirrored one. -/
theorem halts_mirror (c : H44966M.Config) :
    Halts H44966M.trans c ↔ Halts H44966.trans (mir st c) := by
  constructor
  · rintro ⟨n, d, hn, hd⟩
    refine ⟨n, mir st d, ?_, ?_⟩
    · rw [steps_mir H44966M.trans H44966.trans st trans_mir n c, hn]; rfl
    · rw [step_mir H44966M.trans H44966.trans st trans_mir d, hd]; rfl
  · rintro ⟨n, d', hn, hd⟩
    rw [steps_mir H44966M.trans H44966.trans st trans_mir n c] at hn
    cases e : steps H44966M.trans n c with
    | none => rw [e] at hn; cases hn
    | some d =>
      rw [e] at hn
      cases hn
      refine ⟨n, d, e, ?_⟩
      rw [step_mir H44966M.trans H44966.trans st trans_mir d] at hd
      cases e2 : step H44966M.trans d with
      | none => rfl
      | some _ => rw [e2] at hd; cases hd

theorem mir_blank : mir st (blankCfg H44966M.St.A) = blankCfg H44966.St.A := by
  unfold mir blankCfg
  show (⟨tail blank, cons false blank, _⟩ : Cfg H44966.St) = _
  rw [tail_blank, cons_false_blank]
  rfl

/-- **Halts-iff**: the machine halts from blank tape if and only if the orbit of the phase map (of the mirror image)
reaches `halt`. -/
theorem halts_iff :
    H44966.HaltsFromBlank ↔ ∃ n, CP.orb spec .A n = .halt := by
  rw [← CP.halts_iff spec .A]
  show Halts H44966.trans (blankCfg H44966.St.A) ↔ Halts H44966M.trans (blankCfg H44966M.St.A)
  rw [halts_mirror, mir_blank]

end H44966B
