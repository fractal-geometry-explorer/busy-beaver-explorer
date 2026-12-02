import Machine

/-!
# 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---: the tape at bounce 348

The outside halting proof (shok-ing/bb6, 1 December 2026) starts from one configuration: after 768,762 steps from blank
tape the head is in state E on the leftmost cell visited so far, and the tape from the head on is

    0 b^3 a^2 (a b)^164 T0          a = 010, b = 011

with `T0` a 199-cell tail. From there the tape is `0 <E  b^w  (counter pairs)  tail`: the wall `b^w`, the counter of
pairs `bb, ba, ab, aa` (here one `aa` and 164 unused `ab`), and the tail. This file checks that configuration
here, on this repository's own list simulator (`tools/lean/TM/Fin.lean`, proved to agree with `steps`), by compiled
evaluation (`native_decide`). It is the same fact as their Rocq lemma `anchor_view`, checked independently.
-/

namespace H45361

open TM

/-- The counter blocks: `a = 010`, `b = 011`. -/
def wa : List Bool := [false, true, false]
def wb : List Bool := [false, true, true]

/-- A word written as a string of 0s and 1s. -/
def bits (s : String) : List Bool := s.toList.map (· == '1')

/-- The tail at bounce 348 (199 cells, ending in a 1). -/
def T0 : List Bool := bits "0101011010101010101011010010101010101010101101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010010101010101010101001001"

/-- The tape from the head on at bounce 348: `0 b^3 a^2 (a b)^164 T0`. -/
def anchorTape : List Bool :=
  [false] ++ (List.replicate 3 wb).flatten ++ wa ++ wa ++ (List.replicate 164 (wa ++ wb)).flatten ++ T0

/-- Drop trailing blank cells. -/
def trimR (w : List Bool) : List Bool := (w.reverse.dropWhile (· == false)).reverse

/-- After 768,762 steps from blank tape (no halt on the way): state E, nothing written left of the head, and the tape
from the head on is `anchorTape` followed by blank tape. -/
theorem anchor : (fsteps 768762 (FCfg.blank St.A)).map (fun c => (c.st, trimR c.l, trimR c.r))
    = some (St.E, [], anchorTape) := by native_decide

set_option maxRecDepth 20000 in
/-- The anchor's tape has the advertised length: 1 + 9 + 6 + 984 + 199 cells. -/
theorem anchorTape_length : anchorTape.length = 1199 := rfl

/-- The tape at the start of bounce 349, from the head on (1,208 cells; the outside proof's checker starts here, at
step 773,919). -/
def tape349 : List Bool := bits "00110110110110100100110110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110100110101011010101010101011010010101010101010101101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010010101010101010101000101010101"

/-- After 773,919 steps from blank tape: state E on the leftmost visited cell, the tape from the head on is
`tape349`. This is where the outside proof's main theorem starts (`773919 + acc + m` in `machine_halts_oracle`), and
the partner 1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA--- reaches this tape with `1010` inserted
(its `lean/Start.lean`). -/
theorem bounce349 : (fsteps 773919 (FCfg.blank St.A)).map (fun c => (c.st, trimR c.l, trimR c.r))
    = some (St.E, [], tape349) := by native_decide

end H45361
