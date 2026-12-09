import TwinBounce

/-!
# A right turn at a frozen block of odd length followed by `0 1 1` halts this machine

The partner 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF halts at a right turn whose frozen tape is `1^(2k+1) 0 1`
(its `halts_of_odd`): `k` bounces eat the block two cells at a time (each a row of Pascal's triangle mod 2, Lucas'
closed form in its `Lucas.lean`), and the next right sweep ends in its D on the `1` after `0`.  For this machine that
last place is a break of `TwinE.lean` (`break_one`): its D writes 0 and goes on into E, which halts on a 1.  So here the
frozen tape needs one more 1: `1^(2k+1) 0 1 1` halts (`halts_of_odd`).  With `1^(2k+1) 0 1 0` it may run on (observed
on random zones: 1,031 of 1,457 such starts had not halted after three times the partner's halting time).

Proved in the slow twin table's own names first (`H121862.halt_turn`, `H121862.halts_of_odd`: right turn in E), then
carried over with the renaming of `TwinBounce.lean` (right turn in A).  Kernel only.
-/

namespace H121862

open TM
open H75625W (zl tmap sweepR par rsweepL pre npre titer)

/-- After the left sweep, the left end and the right sweep, F reads `0 0 1 1`: A, B, then C halts on the last 1. -/
theorem halt_turn (ws : List Bool) (p : Bool) (R : Tape) :
    ∃ n c, steps n ⟨zl ws (pre p), cons true (cons false (cons true (cons true R))), .E⟩ = some c ∧
      step c = none := by
  have h0 : steps 1 ⟨zl ws (pre p), cons true (cons false (cons true (cons true R))), .E⟩ =
      some (onL (zl ws (pre p)) (hole true (cons false (cons false (cons true (cons true R))))) (mst true)) := rfl
  have h1 := msweep ws (pre p) true (cons false (cons false (cons true (cons true R)))) (fun h => by cases h)
  have hh := sweepR_head ws true (cons false (cons false (cons true (cons true R)))) (fun h => by cases h)
  have h2 := mlend p (par true ws) (sweepR true ws (cons false (cons false (cons true (cons true R))))) hh
  have h3 := rsweep ws true (app [true, true] (pre (bne p (par true ws))))
    (cons false (cons false (cons true (cons true R))))
  have h4 : steps 3 ⟨rsweepL true ws (app [true, true] (pre (bne p (par true ws)))),
      cons false (cons false (cons true (cons true R))), .F⟩ =
      some ⟨cons false (cons true (cons true (rsweepL true ws (app [true, true] (pre (bne p (par true ws))))))),
        cons true R, .C⟩ := rfl
  exact ⟨_, _, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans h0 h1) h2) h3) h4, rfl⟩

/-- **Odd frozen block, then `0 1 1`: halt** (slow twin table, right turn in E). -/
theorem halts_of_odd (k : Nat) (ws : List Bool) (p : Bool) (R : Tape) :
    Halts trans ⟨zl ws (pre p), cons true (rep k [true, true] (cons false (cons true (cons true R)))), .E⟩ := by
  obtain ⟨n, p', h⟩ := bounces k ws p (cons false (cons true (cons true R)))
  obtain ⟨m, c, hm, hc⟩ := halt_turn (titer k ws) p' R
  exact ⟨n + m, c, steps_seq trans h hm, hc⟩

end H121862

namespace H139893

open TM
open H75625W (zl pre)

/-- **A right turn at a frozen block of odd length followed by `0 1 1` halts.**  Zone `ws` (any word, either prefix),
head in A on `1^(2k+1) 0 1 1 ...`: the machine halts. -/
theorem halts_of_odd (k : Nat) (ws : List Bool) (p : Bool) (R : Tape) :
    Halts trans ⟨zl ws (pre p), cons true (rep k [true, true] (cons false (cons true (cons true R)))), .A⟩ := by
  obtain ⟨n, c, h, hc⟩ := H121862.halts_of_odd k ws p R
  refine ⟨n, renameCfg φt c, ?_, ?_⟩
  · have := map_steps n ⟨zl ws (pre p), cons true (rep k [true, true] (cons false (cons true (cons true R)))), .E⟩
    simp only [H121862.steps] at this
    rw [h] at this
    exact this
  · show TM.step trans (renameCfg φt c) = none
    rw [TM.step_renameCfg H121862.trans trans φt is_map c, hc]
    rfl

end H139893
