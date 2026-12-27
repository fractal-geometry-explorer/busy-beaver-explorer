import Macro
import Events

/-!
# 1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---: sweeps with a rare event

`Macro.lean` proves the sweeps that follow the generic rules.  Here a *turn* is any run that takes the signal at the
defect, `T A>1 (10)^(y+2) 1 R`, to `T' D> R`, for every `R`; `Events.lean` lists eleven kinds (one of them the left end of the tape with no defect).  Each turn is
combined with each way the last block `z` can end:

* `sweep_two`: `z + 2`, the last block pays 2;
* `sweep_one`: `z = 1`, the last block and its separator merge into the block before, which grows by 2;
* `sweep_zero`: `z = 0`, the last block is replaced by the frozen defect `0 <0> 1 <0> 1`;
* `sweep_single`: the zone is one block, so `D` leaves the turn on blank tape.

`cluster_halts` is a halting family: an E-record that starts `<1> 0 <0> 1 <0> 1 <0> 1 <1> 0` at the left end of the
tape halts, whatever its zone is.  The run from blank tape has not been seen to form it.
-/

namespace H3006

open TM

/-- The signal, standing at a defect with left tape `T` and first right block `y + 2`, comes back as `D` with left
tape `T'` after `n` steps. -/
def Turn (n y : Nat) (T T' : Tape) : Prop :=
  ∀ R, steps n ⟨T, cons true (rep (y + 2) [true, false] (cons true R)), .A⟩ = some ⟨T', R, .D⟩

variable {n y : Nat} {T T' : Tape}

/-- Any turn, last block at least 2. -/
theorem sweep_two (h : Turn n y T T') (z : Nat) (ds : List Nat) :
    steps (1 + 2 * (z + 2) + acost ds + 2 * y + (n + (dcost ds + (2 * z + 5) + 1))) (erec (zone (z + 2) ds y T)) =
      some (erec (blk z (app sS (sl ds T')))) :=
  steps_seq trans (to_turn (z + 2) ds y T) (steps_seq trans (h _) (from_turn z ds T'))

/-- Any turn, last block 1: two units go to the block before it. -/
theorem sweep_one (h : Turn n y T T') (ds : List Nat) :
    steps (1 + 2 * 1 + acost ds + 2 * y + (n + (dcost ds + 19))) (erec (zone 1 ds y T)) =
      some (erec (blk 2 (sl ds T'))) :=
  steps_seq trans (to_turn 1 ds y T) (steps_seq trans (h _) (steps_seq trans (dpass ds T' _) (end_one _)))

/-- Any turn, last block 0: the frozen defect `0 <0> 1 <0> 1` appears at the right end. -/
theorem sweep_zero (h : Turn n y T T') (ds : List Nat) :
    steps (1 + 2 * 0 + acost ds + 2 * y + (n + (dcost ds + 4))) (erec (zone 0 ds y T)) =
      some (erec (cons true (cons true (cons false (sl ds T'))))) :=
  steps_seq trans (to_turn 0 ds y T) (steps_seq trans (h _) (steps_seq trans (dpass ds T' _) (end_zero _)))

/-- Any turn in a zone of one block of at least 2. -/
theorem sweep_single (h : Turn n y T T') :
    steps (1 + (2 * (y + 2) + (n + 1))) (erec (blk (y + 2) T)) = some (erec T') :=
  steps_seq trans (e_start _) (steps_seq trans (across (y + 2) T (cons true blank)) (steps_seq trans (h _) (d_end _)))

/-- The frozen defect `0 <0> 1 <0> 1` followed by `y` becomes `0` followed by `y + 4`.  The other lemmas `turn_*`
of `Events.lean` give a `Turn` in the same way, as `fun R => turn_S1_0 y L R`. -/
theorem Turn.frozen (y : Nat) (L : Tape) :
    Turn (2 * y + 8) y (app [true, true, false] L) (blk (y + 4) (cons false L)) := by
  intro R
  have e : cons false (cons true (rep (y + 2) [false, true] (cons false (cons true (cons false L))))) =
      blk (y + 4) (cons false L) := by
    show rep 1 [false, true] (rep (y + 2) [false, true] (rep 1 [false, true] (cons false L))) = _
    rw [← rep_add, ← rep_add, show 1 + (y + 2) + 1 = y + 4 by omega]
  rw [← e]
  exact turn_frozen y L R

/-- The defect vanishes: `<a> 0 <1> 0 <y>` becomes the single block `<a + y + 5>`. -/
theorem Turn.a010 (a y : Nat) (L : Tape) :
    Turn (2 * y + 20) y (app [false, false, true, false] (blk a L)) (blk (a + y + 5) L) := by
  intro R
  have e : cons false (cons true (rep (y + 2) [false, true] (cons false (cons true (cons false (cons true
      (rep a [false, true] L))))))) = blk (a + y + 5) L := by
    show rep 1 [false, true] (rep (y + 2) [false, true] (rep 2 [false, true] (rep a [false, true] L))) = _
    rw [← rep_add, ← rep_add, ← rep_add, show 1 + (y + 2) + 2 + a = a + y + 5 by omega]
  rw [← e]
  exact turn_a010 a y L R

/-- The left end `<1> 0 <0> 1 <0> 1 <0> 1 <1> 0` of an E-record, nearest cell first, on blank tape. -/
def cluster : Tape := app [false, false, true, true, true, true, false, false, true] blank

/-- **A halting family.**  The signal reaching the cluster at the left end of the tape halts in 100 steps. -/
theorem cluster_signal_halts (R : Tape) : TM.Halts trans ⟨cluster, cons true (cons true R), .A⟩ :=
  ⟨99, _, cluster_run R, rfl⟩

/-- Every E-record with the cluster as its left end halts, for every zone of at least two blocks. -/
theorem cluster_halts (z : Nat) (ds : List Nat) (y : Nat) : TM.Halts trans (erec (zone z ds y cluster)) :=
  ⟨_, _, steps_seq trans (to_turn z ds y cluster) (cluster_run _), rfl⟩

/-- The same for a zone of one block. -/
theorem cluster_halts_single : ∀ z : Nat, TM.Halts trans (erec (blk z cluster))
  | 0 => ⟨_, _, steps_seq trans (e_start _) (cluster_run blank), rfl⟩
  | z + 1 => ⟨_, _, steps_seq trans (e_start _) (steps_seq trans (across (z + 1) cluster (cons true blank))
      (cluster_run _)), rfl⟩

end H3006
