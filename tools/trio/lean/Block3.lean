import Digits3

/-!
# The third layer of the right half of `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC`

`Digits3.lean` reduces the machine to the tape `Z` behind the first sixteen cells after the twelve: in width `k`, with
`N = 2^k`, `Z` has to answer the word `sched N` of looks in `C` and visits in `E`, each coming back in `B`. From width 7
on, `Z` starts with a block `zb v` of four base-3 digits `0011 0001 0111` showing `v < 81`, lowest first. This file
peels off that block, for every width and whatever tape `R` stands behind it. The block answers in the same way as it
is asked, so the tape behind has the same kind of task:

* `E` visits (`zinc`, `zinc80`): the block counts; at the overflow from 80 one visit in `E` goes on into `R`.
* `C` looks (`zwipe`, `zpassC`): from `zb u` the block is wiped to `zb 0` by `f3 u ≤ 8` looks, which send the visits
  `W3 u` (all in `E`, at most five) into `R`; from `zb 0` every look goes on into `R` unchanged.

In width `k` the block starts at `zb (vst N)` and `R` sees the word `sched3 N`: `W3 (vst N)`, then the remaining looks,
then one visit in `E` for every 81 that the block counted (`width3`). So the machine never halts if the tape `R` behind
the block answers `sched3 (2^k)` for every `k ≥ 7` (`machine3_of_sched3`). From blank tape it reaches width 7 after
48,182 steps (`start7`).

The visit lemmas and the tables `W3`, `f3` are written by `../block3.py` from the machine's table; each is a symbolic run
with `R` left open, checked by `rfl`.
-/

set_option maxRecDepth 20000

namespace Trio

open TM

def zd : Nat → List Bool
  | 0 => bits [0,0,1,1]
  | 1 => bits [0,0,0,1]
  | _ => bits [0,1,1,1]

/-- `m` digits `0011 0001 0111` showing `v`, lowest first. -/
def zblk : Nat → Nat → Tape → Tape
  | 0, _, X => X
  | m + 1, v, X => app (zd (v % 3)) (zblk m (v / 3) X)

/-- The block of the third layer. -/
def zb (v : Nat) (R : Tape) : Tape := zblk 4 v R

theorem zans_concat {l1 l2 : List St} {X Y W : Tape} (h1 : ZAns l1 X Y) (h2 : ZAns l2 Y W) : ZAns (l1 ++ l2) X W := by
  induction h1 with
  | nil => exact h2
  | cons h h' ih => exact .cons h (ih h2)

/-! ## The visit lemmas (generated) -/

theorem zinc0 {Z0 : Tape}  :
    AnsB .E (zb 0 Z0) (zb 1 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 0 Z0, .E⟩ = some (onL L (zb 1 Z0) .B) := rfl
  exact s0

theorem zinc1 {Z0 : Tape}  :
    AnsB .E (zb 1 Z0) (zb 2 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 1 Z0, .E⟩ = some (onL L (zb 2 Z0) .B) := rfl
  exact s0

theorem zinc2 {Z0 : Tape}  :
    AnsB .E (zb 2 Z0) (zb 3 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 2 Z0, .E⟩ = some (onL L (zb 3 Z0) .B) := rfl
  exact s0

theorem zinc3 {Z0 : Tape}  :
    AnsB .E (zb 3 Z0) (zb 4 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 3 Z0, .E⟩ = some (onL L (zb 4 Z0) .B) := rfl
  exact s0

theorem zinc4 {Z0 : Tape}  :
    AnsB .E (zb 4 Z0) (zb 5 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 4 Z0, .E⟩ = some (onL L (zb 5 Z0) .B) := rfl
  exact s0

theorem zinc5 {Z0 : Tape}  :
    AnsB .E (zb 5 Z0) (zb 6 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 5 Z0, .E⟩ = some (onL L (zb 6 Z0) .B) := rfl
  exact s0

theorem zinc6 {Z0 : Tape}  :
    AnsB .E (zb 6 Z0) (zb 7 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 6 Z0, .E⟩ = some (onL L (zb 7 Z0) .B) := rfl
  exact s0

theorem zinc7 {Z0 : Tape}  :
    AnsB .E (zb 7 Z0) (zb 8 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 7 Z0, .E⟩ = some (onL L (zb 8 Z0) .B) := rfl
  exact s0

theorem zinc8 {Z0 : Tape}  :
    AnsB .E (zb 8 Z0) (zb 9 Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, zb 8 Z0, .E⟩ = some (onL L (zb 9 Z0) .B) := rfl
  exact s0

theorem zinc9 {Z0 : Tape}  :
    AnsB .E (zb 9 Z0) (zb 10 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 9 Z0, .E⟩ = some (onL L (zb 10 Z0) .B) := rfl
  exact s0

theorem zinc10 {Z0 : Tape}  :
    AnsB .E (zb 10 Z0) (zb 11 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 10 Z0, .E⟩ = some (onL L (zb 11 Z0) .B) := rfl
  exact s0

theorem zinc11 {Z0 : Tape}  :
    AnsB .E (zb 11 Z0) (zb 12 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 11 Z0, .E⟩ = some (onL L (zb 12 Z0) .B) := rfl
  exact s0

theorem zinc12 {Z0 : Tape}  :
    AnsB .E (zb 12 Z0) (zb 13 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 12 Z0, .E⟩ = some (onL L (zb 13 Z0) .B) := rfl
  exact s0

theorem zinc13 {Z0 : Tape}  :
    AnsB .E (zb 13 Z0) (zb 14 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 13 Z0, .E⟩ = some (onL L (zb 14 Z0) .B) := rfl
  exact s0

theorem zinc14 {Z0 : Tape}  :
    AnsB .E (zb 14 Z0) (zb 15 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 14 Z0, .E⟩ = some (onL L (zb 15 Z0) .B) := rfl
  exact s0

theorem zinc15 {Z0 : Tape}  :
    AnsB .E (zb 15 Z0) (zb 16 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 15 Z0, .E⟩ = some (onL L (zb 16 Z0) .B) := rfl
  exact s0

theorem zinc16 {Z0 : Tape}  :
    AnsB .E (zb 16 Z0) (zb 17 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 16 Z0, .E⟩ = some (onL L (zb 17 Z0) .B) := rfl
  exact s0

theorem zinc17 {Z0 : Tape}  :
    AnsB .E (zb 17 Z0) (zb 18 Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, zb 17 Z0, .E⟩ = some (onL L (zb 18 Z0) .B) := rfl
  exact s0

theorem zinc18 {Z0 : Tape}  :
    AnsB .E (zb 18 Z0) (zb 19 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 18 Z0, .E⟩ = some (onL L (zb 19 Z0) .B) := rfl
  exact s0

theorem zinc19 {Z0 : Tape}  :
    AnsB .E (zb 19 Z0) (zb 20 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 19 Z0, .E⟩ = some (onL L (zb 20 Z0) .B) := rfl
  exact s0

theorem zinc20 {Z0 : Tape}  :
    AnsB .E (zb 20 Z0) (zb 21 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 20 Z0, .E⟩ = some (onL L (zb 21 Z0) .B) := rfl
  exact s0

theorem zinc21 {Z0 : Tape}  :
    AnsB .E (zb 21 Z0) (zb 22 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 21 Z0, .E⟩ = some (onL L (zb 22 Z0) .B) := rfl
  exact s0

theorem zinc22 {Z0 : Tape}  :
    AnsB .E (zb 22 Z0) (zb 23 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 22 Z0, .E⟩ = some (onL L (zb 23 Z0) .B) := rfl
  exact s0

theorem zinc23 {Z0 : Tape}  :
    AnsB .E (zb 23 Z0) (zb 24 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 23 Z0, .E⟩ = some (onL L (zb 24 Z0) .B) := rfl
  exact s0

theorem zinc24 {Z0 : Tape}  :
    AnsB .E (zb 24 Z0) (zb 25 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 24 Z0, .E⟩ = some (onL L (zb 25 Z0) .B) := rfl
  exact s0

theorem zinc25 {Z0 : Tape}  :
    AnsB .E (zb 25 Z0) (zb 26 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 25 Z0, .E⟩ = some (onL L (zb 26 Z0) .B) := rfl
  exact s0

theorem zinc26 {Z0 : Tape}  :
    AnsB .E (zb 26 Z0) (zb 27 Z0) (35) := by
  intro L
  have s0 : steps 35 ⟨L, zb 26 Z0, .E⟩ = some (onL L (zb 27 Z0) .B) := rfl
  exact s0

theorem zinc27 {Z0 : Tape}  :
    AnsB .E (zb 27 Z0) (zb 28 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 27 Z0, .E⟩ = some (onL L (zb 28 Z0) .B) := rfl
  exact s0

theorem zinc28 {Z0 : Tape}  :
    AnsB .E (zb 28 Z0) (zb 29 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 28 Z0, .E⟩ = some (onL L (zb 29 Z0) .B) := rfl
  exact s0

theorem zinc29 {Z0 : Tape}  :
    AnsB .E (zb 29 Z0) (zb 30 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 29 Z0, .E⟩ = some (onL L (zb 30 Z0) .B) := rfl
  exact s0

theorem zinc30 {Z0 : Tape}  :
    AnsB .E (zb 30 Z0) (zb 31 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 30 Z0, .E⟩ = some (onL L (zb 31 Z0) .B) := rfl
  exact s0

theorem zinc31 {Z0 : Tape}  :
    AnsB .E (zb 31 Z0) (zb 32 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 31 Z0, .E⟩ = some (onL L (zb 32 Z0) .B) := rfl
  exact s0

theorem zinc32 {Z0 : Tape}  :
    AnsB .E (zb 32 Z0) (zb 33 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 32 Z0, .E⟩ = some (onL L (zb 33 Z0) .B) := rfl
  exact s0

theorem zinc33 {Z0 : Tape}  :
    AnsB .E (zb 33 Z0) (zb 34 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 33 Z0, .E⟩ = some (onL L (zb 34 Z0) .B) := rfl
  exact s0

theorem zinc34 {Z0 : Tape}  :
    AnsB .E (zb 34 Z0) (zb 35 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 34 Z0, .E⟩ = some (onL L (zb 35 Z0) .B) := rfl
  exact s0

theorem zinc35 {Z0 : Tape}  :
    AnsB .E (zb 35 Z0) (zb 36 Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, zb 35 Z0, .E⟩ = some (onL L (zb 36 Z0) .B) := rfl
  exact s0

theorem zinc36 {Z0 : Tape}  :
    AnsB .E (zb 36 Z0) (zb 37 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 36 Z0, .E⟩ = some (onL L (zb 37 Z0) .B) := rfl
  exact s0

theorem zinc37 {Z0 : Tape}  :
    AnsB .E (zb 37 Z0) (zb 38 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 37 Z0, .E⟩ = some (onL L (zb 38 Z0) .B) := rfl
  exact s0

theorem zinc38 {Z0 : Tape}  :
    AnsB .E (zb 38 Z0) (zb 39 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 38 Z0, .E⟩ = some (onL L (zb 39 Z0) .B) := rfl
  exact s0

theorem zinc39 {Z0 : Tape}  :
    AnsB .E (zb 39 Z0) (zb 40 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 39 Z0, .E⟩ = some (onL L (zb 40 Z0) .B) := rfl
  exact s0

theorem zinc40 {Z0 : Tape}  :
    AnsB .E (zb 40 Z0) (zb 41 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 40 Z0, .E⟩ = some (onL L (zb 41 Z0) .B) := rfl
  exact s0

theorem zinc41 {Z0 : Tape}  :
    AnsB .E (zb 41 Z0) (zb 42 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 41 Z0, .E⟩ = some (onL L (zb 42 Z0) .B) := rfl
  exact s0

theorem zinc42 {Z0 : Tape}  :
    AnsB .E (zb 42 Z0) (zb 43 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 42 Z0, .E⟩ = some (onL L (zb 43 Z0) .B) := rfl
  exact s0

theorem zinc43 {Z0 : Tape}  :
    AnsB .E (zb 43 Z0) (zb 44 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 43 Z0, .E⟩ = some (onL L (zb 44 Z0) .B) := rfl
  exact s0

theorem zinc44 {Z0 : Tape}  :
    AnsB .E (zb 44 Z0) (zb 45 Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, zb 44 Z0, .E⟩ = some (onL L (zb 45 Z0) .B) := rfl
  exact s0

theorem zinc45 {Z0 : Tape}  :
    AnsB .E (zb 45 Z0) (zb 46 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 45 Z0, .E⟩ = some (onL L (zb 46 Z0) .B) := rfl
  exact s0

theorem zinc46 {Z0 : Tape}  :
    AnsB .E (zb 46 Z0) (zb 47 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 46 Z0, .E⟩ = some (onL L (zb 47 Z0) .B) := rfl
  exact s0

theorem zinc47 {Z0 : Tape}  :
    AnsB .E (zb 47 Z0) (zb 48 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 47 Z0, .E⟩ = some (onL L (zb 48 Z0) .B) := rfl
  exact s0

theorem zinc48 {Z0 : Tape}  :
    AnsB .E (zb 48 Z0) (zb 49 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 48 Z0, .E⟩ = some (onL L (zb 49 Z0) .B) := rfl
  exact s0

theorem zinc49 {Z0 : Tape}  :
    AnsB .E (zb 49 Z0) (zb 50 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 49 Z0, .E⟩ = some (onL L (zb 50 Z0) .B) := rfl
  exact s0

theorem zinc50 {Z0 : Tape}  :
    AnsB .E (zb 50 Z0) (zb 51 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 50 Z0, .E⟩ = some (onL L (zb 51 Z0) .B) := rfl
  exact s0

theorem zinc51 {Z0 : Tape}  :
    AnsB .E (zb 51 Z0) (zb 52 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 51 Z0, .E⟩ = some (onL L (zb 52 Z0) .B) := rfl
  exact s0

theorem zinc52 {Z0 : Tape}  :
    AnsB .E (zb 52 Z0) (zb 53 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 52 Z0, .E⟩ = some (onL L (zb 53 Z0) .B) := rfl
  exact s0

theorem zinc53 {Z0 : Tape}  :
    AnsB .E (zb 53 Z0) (zb 54 Z0) (35) := by
  intro L
  have s0 : steps 35 ⟨L, zb 53 Z0, .E⟩ = some (onL L (zb 54 Z0) .B) := rfl
  exact s0

theorem zinc54 {Z0 : Tape}  :
    AnsB .E (zb 54 Z0) (zb 55 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 54 Z0, .E⟩ = some (onL L (zb 55 Z0) .B) := rfl
  exact s0

theorem zinc55 {Z0 : Tape}  :
    AnsB .E (zb 55 Z0) (zb 56 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 55 Z0, .E⟩ = some (onL L (zb 56 Z0) .B) := rfl
  exact s0

theorem zinc56 {Z0 : Tape}  :
    AnsB .E (zb 56 Z0) (zb 57 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 56 Z0, .E⟩ = some (onL L (zb 57 Z0) .B) := rfl
  exact s0

theorem zinc57 {Z0 : Tape}  :
    AnsB .E (zb 57 Z0) (zb 58 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 57 Z0, .E⟩ = some (onL L (zb 58 Z0) .B) := rfl
  exact s0

theorem zinc58 {Z0 : Tape}  :
    AnsB .E (zb 58 Z0) (zb 59 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 58 Z0, .E⟩ = some (onL L (zb 59 Z0) .B) := rfl
  exact s0

theorem zinc59 {Z0 : Tape}  :
    AnsB .E (zb 59 Z0) (zb 60 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 59 Z0, .E⟩ = some (onL L (zb 60 Z0) .B) := rfl
  exact s0

theorem zinc60 {Z0 : Tape}  :
    AnsB .E (zb 60 Z0) (zb 61 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 60 Z0, .E⟩ = some (onL L (zb 61 Z0) .B) := rfl
  exact s0

theorem zinc61 {Z0 : Tape}  :
    AnsB .E (zb 61 Z0) (zb 62 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 61 Z0, .E⟩ = some (onL L (zb 62 Z0) .B) := rfl
  exact s0

theorem zinc62 {Z0 : Tape}  :
    AnsB .E (zb 62 Z0) (zb 63 Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, zb 62 Z0, .E⟩ = some (onL L (zb 63 Z0) .B) := rfl
  exact s0

theorem zinc63 {Z0 : Tape}  :
    AnsB .E (zb 63 Z0) (zb 64 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 63 Z0, .E⟩ = some (onL L (zb 64 Z0) .B) := rfl
  exact s0

theorem zinc64 {Z0 : Tape}  :
    AnsB .E (zb 64 Z0) (zb 65 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 64 Z0, .E⟩ = some (onL L (zb 65 Z0) .B) := rfl
  exact s0

theorem zinc65 {Z0 : Tape}  :
    AnsB .E (zb 65 Z0) (zb 66 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 65 Z0, .E⟩ = some (onL L (zb 66 Z0) .B) := rfl
  exact s0

theorem zinc66 {Z0 : Tape}  :
    AnsB .E (zb 66 Z0) (zb 67 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 66 Z0, .E⟩ = some (onL L (zb 67 Z0) .B) := rfl
  exact s0

theorem zinc67 {Z0 : Tape}  :
    AnsB .E (zb 67 Z0) (zb 68 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 67 Z0, .E⟩ = some (onL L (zb 68 Z0) .B) := rfl
  exact s0

theorem zinc68 {Z0 : Tape}  :
    AnsB .E (zb 68 Z0) (zb 69 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 68 Z0, .E⟩ = some (onL L (zb 69 Z0) .B) := rfl
  exact s0

theorem zinc69 {Z0 : Tape}  :
    AnsB .E (zb 69 Z0) (zb 70 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 69 Z0, .E⟩ = some (onL L (zb 70 Z0) .B) := rfl
  exact s0

theorem zinc70 {Z0 : Tape}  :
    AnsB .E (zb 70 Z0) (zb 71 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 70 Z0, .E⟩ = some (onL L (zb 71 Z0) .B) := rfl
  exact s0

theorem zinc71 {Z0 : Tape}  :
    AnsB .E (zb 71 Z0) (zb 72 Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, zb 71 Z0, .E⟩ = some (onL L (zb 72 Z0) .B) := rfl
  exact s0

theorem zinc72 {Z0 : Tape}  :
    AnsB .E (zb 72 Z0) (zb 73 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 72 Z0, .E⟩ = some (onL L (zb 73 Z0) .B) := rfl
  exact s0

theorem zinc73 {Z0 : Tape}  :
    AnsB .E (zb 73 Z0) (zb 74 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 73 Z0, .E⟩ = some (onL L (zb 74 Z0) .B) := rfl
  exact s0

theorem zinc74 {Z0 : Tape}  :
    AnsB .E (zb 74 Z0) (zb 75 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 74 Z0, .E⟩ = some (onL L (zb 75 Z0) .B) := rfl
  exact s0

theorem zinc75 {Z0 : Tape}  :
    AnsB .E (zb 75 Z0) (zb 76 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 75 Z0, .E⟩ = some (onL L (zb 76 Z0) .B) := rfl
  exact s0

theorem zinc76 {Z0 : Tape}  :
    AnsB .E (zb 76 Z0) (zb 77 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 76 Z0, .E⟩ = some (onL L (zb 77 Z0) .B) := rfl
  exact s0

theorem zinc77 {Z0 : Tape}  :
    AnsB .E (zb 77 Z0) (zb 78 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 77 Z0, .E⟩ = some (onL L (zb 78 Z0) .B) := rfl
  exact s0

theorem zinc78 {Z0 : Tape}  :
    AnsB .E (zb 78 Z0) (zb 79 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 78 Z0, .E⟩ = some (onL L (zb 79 Z0) .B) := rfl
  exact s0

theorem zinc79 {Z0 : Tape}  :
    AnsB .E (zb 79 Z0) (zb 80 Z0) (5) := by
  intro L
  have s0 : steps 5 ⟨L, zb 79 Z0, .E⟩ = some (onL L (zb 80 Z0) .B) := rfl
  exact s0

theorem zinc80 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .E Z0 Z1 j1) :
    AnsB .E (zb 80 Z0) (zb 0 Z1) (24 + j1 + 16) := by
  intro L
  have s0 : steps 24 ⟨L, zb 80 Z0, .E⟩ = some ⟨app (bits [0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1]) L, Z0, .E⟩ := rfl
  have s1 : steps 16 (onL (app (bits [0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1]) L) Z1 .B) = some (onL L (zb 0 Z1) .B) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem zpassC {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .C Z0 Z1 j1) :
    AnsB .C (zb 0 Z0) (zb 0 Z1) (16 + j1 + 16) := by
  intro L
  have s0 : steps 16 ⟨L, zb 0 Z0, .C⟩ = some ⟨app (bits [0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1]) L, Z0, .C⟩ := rfl
  have s1 : steps 16 (onL (app (bits [0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1]) L) Z1 .B) = some (onL L (zb 0 Z1) .B) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem zw0 {Z0 : Tape}  :
    AnsB .C (zb 1 Z0) (app (bits [0,0,0,0,0,0,1,1,0,0,1,1,0,0,1,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 1 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,0,1,1,0,0,1,1,0,0,1,1]) Z0) .B) := rfl
  exact s0

theorem zw1 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,0,1,1,0,0,1,1,0,0,1,1]) Z0) (zb 0 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,0,1,1,0,0,1,1,0,0,1,1]) Z0, .C⟩ = some (onL L (zb 0 Z0) .B) := rfl
  exact s0

theorem zw2 {Z0 : Tape}  :
    AnsB .C (zb 2 Z0) (zb 12 Z0) (49) := by
  intro L
  have s0 : steps 49 ⟨L, zb 2 Z0, .C⟩ = some (onL L (zb 12 Z0) .B) := rfl
  exact s0

theorem zw3 {Z0 : Tape}  :
    AnsB .C (zb 12 Z0) (app (bits [0,0,1,1,0,0,0,0,0,0,0,1,0,0,1,1]) Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 12 Z0, .C⟩ = some (onL L (app (bits [0,0,1,1,0,0,0,0,0,0,0,1,0,0,1,1]) Z0) .B) := rfl
  exact s0

theorem zw4 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,1,1,0,0,0,0,0,0,0,1,0,0,1,1]) Z0) (zb 9 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, app (bits [0,0,1,1,0,0,0,0,0,0,0,1,0,0,1,1]) Z0, .C⟩ = some (onL L (zb 9 Z0) .B) := rfl
  exact s0

theorem zw5 {Z0 : Tape}  :
    AnsB .C (zb 9 Z0) (app (bits [0,0,1,1,0,0,1,1,0,0,0,0,0,0,1,1]) Z0) (23) := by
  intro L
  have s0 : steps 23 ⟨L, zb 9 Z0, .C⟩ = some (onL L (app (bits [0,0,1,1,0,0,1,1,0,0,0,0,0,0,1,1]) Z0) .B) := rfl
  exact s0

theorem zw6 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,1,1,0,0,1,1,0,0,0,0,0,0,1,1]) Z0) (zb 0 Z0) (23) := by
  intro L
  have s0 : steps 23 ⟨L, app (bits [0,0,1,1,0,0,1,1,0,0,0,0,0,0,1,1]) Z0, .C⟩ = some (onL L (zb 0 Z0) .B) := rfl
  exact s0

theorem zw7 {Z0 : Tape}  :
    AnsB .C (zb 3 Z0) (app (bits [0,0,1,1,0,0,0,0,0,0,1,1,0,0,1,1]) Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 3 Z0, .C⟩ = some (onL L (app (bits [0,0,1,1,0,0,0,0,0,0,1,1,0,0,1,1]) Z0) .B) := rfl
  exact s0

theorem zw8 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,1,1,0,0,0,0,0,0,1,1,0,0,1,1]) Z0) (zb 0 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, app (bits [0,0,1,1,0,0,0,0,0,0,1,1,0,0,1,1]) Z0, .C⟩ = some (onL L (zb 0 Z0) .B) := rfl
  exact s0

theorem zw9 {Z0 : Tape}  :
    AnsB .C (zb 4 Z0) (app (bits [0,0,0,0,0,0,0,1,0,0,1,1,0,0,1,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 4 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,0,0,1,0,0,1,1,0,0,1,1]) Z0) .B) := rfl
  exact s0

theorem zw10 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,0,0,1,0,0,1,1,0,0,1,1]) Z0) (zb 3 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,0,0,1,0,0,1,1,0,0,1,1]) Z0, .C⟩ = some (onL L (zb 3 Z0) .B) := rfl
  exact s0

theorem zw11 {Z0 : Tape}  :
    AnsB .C (zb 5 Z0) (zb 15 Z0) (49) := by
  intro L
  have s0 : steps 49 ⟨L, zb 5 Z0, .C⟩ = some (onL L (zb 15 Z0) .B) := rfl
  exact s0

theorem zw12 {Z0 : Tape}  :
    AnsB .C (zb 15 Z0) (zb 45 Z0) (57) := by
  intro L
  have s0 : steps 57 ⟨L, zb 15 Z0, .C⟩ = some (onL L (zb 45 Z0) .B) := rfl
  exact s0

theorem zw13 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .E Z0 Z1 j1) :
    AnsB .C (zb 45 Z0) (zb 54 Z1) (26 + j1 + 34) := by
  intro L
  have s0 : steps 26 ⟨L, zb 45 Z0, .C⟩ = some ⟨app (bits [0,1,1,1,0,1,0,1,0,1,1,1,0,1,1,1]) L, Z0, .E⟩ := rfl
  have s1 : steps 34 (onL (app (bits [0,1,1,1,0,1,0,1,0,1,1,1,0,1,1,1]) L) Z1 .B) = some (onL L (zb 54 Z1) .B) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem zw14 {Z0 Z1 Z2 Z3 Z4 : Tape} {j1 j2 j3 j4 : Nat} (h1 : AnsB .E Z0 Z1 j1) (h2 : AnsB .E Z1 Z2 j2) (h3 : AnsB .E Z2 Z3 j3) (h4 : AnsB .E Z3 Z4 j4) :
    AnsB .C (zb 54 Z0) (zb 0 Z4) (16 + j1 + 3 + j2 + 5 + j3 + 3 + j4 + 16) := by
  intro L
  have s0 : steps 16 ⟨L, zb 54 Z0, .C⟩ = some ⟨app (bits [0,0,0,1,0,1,1,1,0,1,1,1,0,1,1,1]) L, Z0, .E⟩ := rfl
  have s1 : steps 3 (onL (app (bits [0,0,0,1,0,1,1,1,0,1,1,1,0,1,1,1]) L) Z1 .B) = some ⟨app (bits [0,1,0,1,0,1,1,1,0,1,1,1,0,1,1,1]) L, Z1, .E⟩ := rfl
  have s2 : steps 5 (onL (app (bits [0,1,0,1,0,1,1,1,0,1,1,1,0,1,1,1]) L) Z2 .B) = some ⟨app (bits [0,0,1,1,0,1,1,1,0,1,1,1,0,1,1,1]) L, Z2, .E⟩ := rfl
  have s3 : steps 3 (onL (app (bits [0,0,1,1,0,1,1,1,0,1,1,1,0,1,1,1]) L) Z3 .B) = some ⟨app (bits [0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1]) L, Z3, .E⟩ := rfl
  have s4 : steps 16 (onL (app (bits [0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1]) L) Z4 .B) = some (onL L (zb 0 Z4) .B) := rfl
  exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (s0) (h1 _)) s1) (h2 _)) s2) (h3 _)) s3) (h4 _)) s4

theorem zw15 {Z0 : Tape}  :
    AnsB .C (zb 6 Z0) (zb 36 Z0) (57) := by
  intro L
  have s0 : steps 57 ⟨L, zb 6 Z0, .C⟩ = some (onL L (zb 36 Z0) .B) := rfl
  exact s0

theorem zw16 {Z0 : Tape}  :
    AnsB .C (zb 36 Z0) (app (bits [0,0,1,1,0,0,1,1,0,0,0,0,0,0,0,1]) Z0) (23) := by
  intro L
  have s0 : steps 23 ⟨L, zb 36 Z0, .C⟩ = some (onL L (app (bits [0,0,1,1,0,0,1,1,0,0,0,0,0,0,0,1]) Z0) .B) := rfl
  exact s0

theorem zw17 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,1,1,0,0,1,1,0,0,0,0,0,0,0,1]) Z0) (zb 27 Z0) (23) := by
  intro L
  have s0 : steps 23 ⟨L, app (bits [0,0,1,1,0,0,1,1,0,0,0,0,0,0,0,1]) Z0, .C⟩ = some (onL L (zb 27 Z0) .B) := rfl
  exact s0

theorem zw18 {Z0 : Tape}  :
    AnsB .C (zb 27 Z0) (app (bits [0,0,1,1,0,0,1,1,0,0,1,1,0,0,0,0]) Z0) (31) := by
  intro L
  have s0 : steps 31 ⟨L, zb 27 Z0, .C⟩ = some (onL L (app (bits [0,0,1,1,0,0,1,1,0,0,1,1,0,0,0,0]) Z0) .B) := rfl
  exact s0

theorem zw19 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,1,1,0,0,1,1,0,0,1,1,0,0,0,0]) Z0) (zb 0 Z0) (31) := by
  intro L
  have s0 : steps 31 ⟨L, app (bits [0,0,1,1,0,0,1,1,0,0,1,1,0,0,0,0]) Z0, .C⟩ = some (onL L (zb 0 Z0) .B) := rfl
  exact s0

theorem zw20 {Z0 : Tape}  :
    AnsB .C (zb 7 Z0) (app (bits [0,0,0,0,0,1,1,1,0,0,1,1,0,0,1,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 7 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,1,1,1,0,0,1,1,0,0,1,1]) Z0) .B) := rfl
  exact s0

theorem zw21 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,1,1,1,0,0,1,1,0,0,1,1]) Z0) (zb 6 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,1,1,1,0,0,1,1,0,0,1,1]) Z0, .C⟩ = some (onL L (zb 6 Z0) .B) := rfl
  exact s0

theorem zw22 {Z0 : Tape}  :
    AnsB .C (zb 8 Z0) (zb 18 Z0) (59) := by
  intro L
  have s0 : steps 59 ⟨L, zb 8 Z0, .C⟩ = some (onL L (zb 18 Z0) .B) := rfl
  exact s0

theorem zw23 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .E Z0 Z1 j1) :
    AnsB .C (zb 18 Z0) (zb 27 Z1) (36 + j1 + 24) := by
  intro L
  have s0 : steps 36 ⟨L, zb 18 Z0, .C⟩ = some ⟨app (bits [0,1,1,1,0,0,1,1,0,1,1,1,0,1,1,1]) L, Z0, .E⟩ := rfl
  have s1 : steps 24 (onL (app (bits [0,1,1,1,0,0,1,1,0,1,1,1,0,1,1,1]) L) Z1 .B) = some (onL L (zb 27 Z1) .B) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem zw24 {Z0 : Tape}  :
    AnsB .C (zb 10 Z0) (app (bits [0,0,0,0,0,0,1,1,0,0,0,1,0,0,1,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 10 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,0,1,1,0,0,0,1,0,0,1,1]) Z0) .B) := rfl
  exact s0

theorem zw25 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,0,1,1,0,0,0,1,0,0,1,1]) Z0) (zb 9 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,0,1,1,0,0,0,1,0,0,1,1]) Z0, .C⟩ = some (onL L (zb 9 Z0) .B) := rfl
  exact s0

theorem zw26 {Z0 : Tape}  :
    AnsB .C (zb 11 Z0) (zb 21 Z0) (49) := by
  intro L
  have s0 : steps 49 ⟨L, zb 11 Z0, .C⟩ = some (onL L (zb 21 Z0) .B) := rfl
  exact s0

theorem zw27 {Z0 : Tape}  :
    AnsB .C (zb 21 Z0) (app (bits [0,0,1,1,0,0,0,0,0,1,1,1,0,0,1,1]) Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 21 Z0, .C⟩ = some (onL L (app (bits [0,0,1,1,0,0,0,0,0,1,1,1,0,0,1,1]) Z0) .B) := rfl
  exact s0

theorem zw28 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,1,1,0,0,0,0,0,1,1,1,0,0,1,1]) Z0) (zb 18 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, app (bits [0,0,1,1,0,0,0,0,0,1,1,1,0,0,1,1]) Z0, .C⟩ = some (onL L (zb 18 Z0) .B) := rfl
  exact s0

theorem zw29 {Z0 : Tape}  :
    AnsB .C (zb 13 Z0) (app (bits [0,0,0,0,0,0,0,1,0,0,0,1,0,0,1,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 13 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,0,0,1,0,0,0,1,0,0,1,1]) Z0) .B) := rfl
  exact s0

theorem zw30 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,0,0,1,0,0,0,1,0,0,1,1]) Z0) (zb 12 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,0,0,1,0,0,0,1,0,0,1,1]) Z0, .C⟩ = some (onL L (zb 12 Z0) .B) := rfl
  exact s0

theorem zw31 {Z0 : Tape}  :
    AnsB .C (zb 14 Z0) (zb 24 Z0) (49) := by
  intro L
  have s0 : steps 49 ⟨L, zb 14 Z0, .C⟩ = some (onL L (zb 24 Z0) .B) := rfl
  exact s0

theorem zw32 {Z0 : Tape}  :
    AnsB .C (zb 24 Z0) (zb 54 Z0) (67) := by
  intro L
  have s0 : steps 67 ⟨L, zb 24 Z0, .C⟩ = some (onL L (zb 54 Z0) .B) := rfl
  exact s0

theorem zw33 {Z0 : Tape}  :
    AnsB .C (zb 16 Z0) (app (bits [0,0,0,0,0,1,1,1,0,0,0,1,0,0,1,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 16 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,1,1,1,0,0,0,1,0,0,1,1]) Z0) .B) := rfl
  exact s0

theorem zw34 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,1,1,1,0,0,0,1,0,0,1,1]) Z0) (zb 15 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,1,1,1,0,0,0,1,0,0,1,1]) Z0, .C⟩ = some (onL L (zb 15 Z0) .B) := rfl
  exact s0

theorem zw35 {Z0 : Tape}  :
    AnsB .C (zb 17 Z0) (zb 27 Z0) (69) := by
  intro L
  have s0 : steps 69 ⟨L, zb 17 Z0, .C⟩ = some (onL L (zb 27 Z0) .B) := rfl
  exact s0

theorem zw36 {Z0 : Tape}  :
    AnsB .C (zb 19 Z0) (app (bits [0,0,0,0,0,0,1,1,0,1,1,1,0,0,1,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 19 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,0,1,1,0,1,1,1,0,0,1,1]) Z0) .B) := rfl
  exact s0

theorem zw37 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,0,1,1,0,1,1,1,0,0,1,1]) Z0) (zb 18 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,0,1,1,0,1,1,1,0,0,1,1]) Z0, .C⟩ = some (onL L (zb 18 Z0) .B) := rfl
  exact s0

theorem zw38 {Z0 : Tape}  :
    AnsB .C (zb 20 Z0) (zb 30 Z0) (59) := by
  intro L
  have s0 : steps 59 ⟨L, zb 20 Z0, .C⟩ = some (onL L (zb 30 Z0) .B) := rfl
  exact s0

theorem zw39 {Z0 : Tape}  :
    AnsB .C (zb 30 Z0) (app (bits [0,0,1,1,0,0,0,0,0,0,1,1,0,0,0,1]) Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 30 Z0, .C⟩ = some (onL L (app (bits [0,0,1,1,0,0,0,0,0,0,1,1,0,0,0,1]) Z0) .B) := rfl
  exact s0

theorem zw40 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,1,1,0,0,0,0,0,0,1,1,0,0,0,1]) Z0) (zb 27 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, app (bits [0,0,1,1,0,0,0,0,0,0,1,1,0,0,0,1]) Z0, .C⟩ = some (onL L (zb 27 Z0) .B) := rfl
  exact s0

theorem zw41 {Z0 : Tape}  :
    AnsB .C (zb 22 Z0) (app (bits [0,0,0,0,0,0,0,1,0,1,1,1,0,0,1,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 22 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,0,0,1,0,1,1,1,0,0,1,1]) Z0) .B) := rfl
  exact s0

theorem zw42 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,0,0,1,0,1,1,1,0,0,1,1]) Z0) (zb 21 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,0,0,1,0,1,1,1,0,0,1,1]) Z0, .C⟩ = some (onL L (zb 21 Z0) .B) := rfl
  exact s0

theorem zw43 {Z0 : Tape}  :
    AnsB .C (zb 23 Z0) (zb 33 Z0) (59) := by
  intro L
  have s0 : steps 59 ⟨L, zb 23 Z0, .C⟩ = some (onL L (zb 33 Z0) .B) := rfl
  exact s0

theorem zw44 {Z0 : Tape}  :
    AnsB .C (zb 33 Z0) (zb 63 Z0) (57) := by
  intro L
  have s0 : steps 57 ⟨L, zb 33 Z0, .C⟩ = some (onL L (zb 63 Z0) .B) := rfl
  exact s0

theorem zw45 {Z0 : Tape}  :
    AnsB .C (zb 63 Z0) (app (bits [0,0,1,1,0,0,1,1,0,0,0,0,0,1,1,1]) Z0) (23) := by
  intro L
  have s0 : steps 23 ⟨L, zb 63 Z0, .C⟩ = some (onL L (app (bits [0,0,1,1,0,0,1,1,0,0,0,0,0,1,1,1]) Z0) .B) := rfl
  exact s0

theorem zw46 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,1,1,0,0,1,1,0,0,0,0,0,1,1,1]) Z0) (zb 54 Z0) (23) := by
  intro L
  have s0 : steps 23 ⟨L, app (bits [0,0,1,1,0,0,1,1,0,0,0,0,0,1,1,1]) Z0, .C⟩ = some (onL L (zb 54 Z0) .B) := rfl
  exact s0

theorem zw47 {Z0 : Tape}  :
    AnsB .C (zb 25 Z0) (app (bits [0,0,0,0,0,1,1,1,0,1,1,1,0,0,1,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 25 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,1,1,1,0,1,1,1,0,0,1,1]) Z0) .B) := rfl
  exact s0

theorem zw48 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,1,1,1,0,1,1,1,0,0,1,1]) Z0) (zb 24 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,1,1,1,0,1,1,1,0,0,1,1]) Z0, .C⟩ = some (onL L (zb 24 Z0) .B) := rfl
  exact s0

theorem zw49 {Z0 : Tape}  :
    AnsB .C (zb 26 Z0) (zb 36 Z0) (69) := by
  intro L
  have s0 : steps 69 ⟨L, zb 26 Z0, .C⟩ = some (onL L (zb 36 Z0) .B) := rfl
  exact s0

theorem zw50 {Z0 : Tape}  :
    AnsB .C (zb 28 Z0) (app (bits [0,0,0,0,0,0,1,1,0,0,1,1,0,0,0,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 28 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,0,1,1,0,0,1,1,0,0,0,1]) Z0) .B) := rfl
  exact s0

theorem zw51 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,0,1,1,0,0,1,1,0,0,0,1]) Z0) (zb 27 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,0,1,1,0,0,1,1,0,0,0,1]) Z0, .C⟩ = some (onL L (zb 27 Z0) .B) := rfl
  exact s0

theorem zw52 {Z0 : Tape}  :
    AnsB .C (zb 29 Z0) (zb 39 Z0) (49) := by
  intro L
  have s0 : steps 49 ⟨L, zb 29 Z0, .C⟩ = some (onL L (zb 39 Z0) .B) := rfl
  exact s0

theorem zw53 {Z0 : Tape}  :
    AnsB .C (zb 39 Z0) (app (bits [0,0,1,1,0,0,0,0,0,0,0,1,0,0,0,1]) Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 39 Z0, .C⟩ = some (onL L (app (bits [0,0,1,1,0,0,0,0,0,0,0,1,0,0,0,1]) Z0) .B) := rfl
  exact s0

theorem zw54 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,1,1,0,0,0,0,0,0,0,1,0,0,0,1]) Z0) (zb 36 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, app (bits [0,0,1,1,0,0,0,0,0,0,0,1,0,0,0,1]) Z0, .C⟩ = some (onL L (zb 36 Z0) .B) := rfl
  exact s0

theorem zw55 {Z0 : Tape}  :
    AnsB .C (zb 31 Z0) (app (bits [0,0,0,0,0,0,0,1,0,0,1,1,0,0,0,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 31 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,0,0,1,0,0,1,1,0,0,0,1]) Z0) .B) := rfl
  exact s0

theorem zw56 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,0,0,1,0,0,1,1,0,0,0,1]) Z0) (zb 30 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,0,0,1,0,0,1,1,0,0,0,1]) Z0, .C⟩ = some (onL L (zb 30 Z0) .B) := rfl
  exact s0

theorem zw57 {Z0 : Tape}  :
    AnsB .C (zb 32 Z0) (zb 42 Z0) (49) := by
  intro L
  have s0 : steps 49 ⟨L, zb 32 Z0, .C⟩ = some (onL L (zb 42 Z0) .B) := rfl
  exact s0

theorem zw58 {Z0 : Tape}  :
    AnsB .C (zb 42 Z0) (zb 72 Z0) (57) := by
  intro L
  have s0 : steps 57 ⟨L, zb 42 Z0, .C⟩ = some (onL L (zb 72 Z0) .B) := rfl
  exact s0

theorem zw59 {Z0 Z1 Z2 : Tape} {j1 j2 : Nat} (h1 : AnsB .E Z0 Z1 j1) (h2 : AnsB .E Z1 Z2 j2) :
    AnsB .C (zb 72 Z0) (zb 0 Z2) (18 + j1 + 31 + j2 + 16) := by
  intro L
  have s0 : steps 18 ⟨L, zb 72 Z0, .C⟩ = some ⟨app (bits [0,1,1,1,0,0,0,1,0,1,1,1,0,1,1,1]) L, Z0, .E⟩ := rfl
  have s1 : steps 31 (onL (app (bits [0,1,1,1,0,0,0,1,0,1,1,1,0,1,1,1]) L) Z1 .B) = some ⟨app (bits [0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1]) L, Z1, .E⟩ := rfl
  have s2 : steps 16 (onL (app (bits [0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1]) L) Z2 .B) = some (onL L (zb 0 Z2) .B) := rfl
  exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (s0) (h1 _)) s1) (h2 _)) s2

theorem zw60 {Z0 : Tape}  :
    AnsB .C (zb 34 Z0) (app (bits [0,0,0,0,0,1,1,1,0,0,1,1,0,0,0,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 34 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,1,1,1,0,0,1,1,0,0,0,1]) Z0) .B) := rfl
  exact s0

theorem zw61 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,1,1,1,0,0,1,1,0,0,0,1]) Z0) (zb 33 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,1,1,1,0,0,1,1,0,0,0,1]) Z0, .C⟩ = some (onL L (zb 33 Z0) .B) := rfl
  exact s0

theorem zw62 {Z0 : Tape}  :
    AnsB .C (zb 35 Z0) (zb 45 Z0) (59) := by
  intro L
  have s0 : steps 59 ⟨L, zb 35 Z0, .C⟩ = some (onL L (zb 45 Z0) .B) := rfl
  exact s0

theorem zw63 {Z0 : Tape}  :
    AnsB .C (zb 37 Z0) (app (bits [0,0,0,0,0,0,1,1,0,0,0,1,0,0,0,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 37 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,0,1,1,0,0,0,1,0,0,0,1]) Z0) .B) := rfl
  exact s0

theorem zw64 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,0,1,1,0,0,0,1,0,0,0,1]) Z0) (zb 36 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,0,1,1,0,0,0,1,0,0,0,1]) Z0, .C⟩ = some (onL L (zb 36 Z0) .B) := rfl
  exact s0

theorem zw65 {Z0 : Tape}  :
    AnsB .C (zb 38 Z0) (zb 48 Z0) (49) := by
  intro L
  have s0 : steps 49 ⟨L, zb 38 Z0, .C⟩ = some (onL L (zb 48 Z0) .B) := rfl
  exact s0

theorem zw66 {Z0 : Tape}  :
    AnsB .C (zb 48 Z0) (app (bits [0,0,1,1,0,0,0,0,0,1,1,1,0,0,0,1]) Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 48 Z0, .C⟩ = some (onL L (app (bits [0,0,1,1,0,0,0,0,0,1,1,1,0,0,0,1]) Z0) .B) := rfl
  exact s0

theorem zw67 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,1,1,0,0,0,0,0,1,1,1,0,0,0,1]) Z0) (zb 45 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, app (bits [0,0,1,1,0,0,0,0,0,1,1,1,0,0,0,1]) Z0, .C⟩ = some (onL L (zb 45 Z0) .B) := rfl
  exact s0

theorem zw68 {Z0 : Tape}  :
    AnsB .C (zb 40 Z0) (app (bits [0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 40 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,1]) Z0) .B) := rfl
  exact s0

theorem zw69 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,1]) Z0) (zb 39 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,1]) Z0, .C⟩ = some (onL L (zb 39 Z0) .B) := rfl
  exact s0

theorem zw70 {Z0 : Tape}  :
    AnsB .C (zb 41 Z0) (zb 51 Z0) (49) := by
  intro L
  have s0 : steps 49 ⟨L, zb 41 Z0, .C⟩ = some (onL L (zb 51 Z0) .B) := rfl
  exact s0

theorem zw71 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .E Z0 Z1 j1) :
    AnsB .C (zb 51 Z0) (zb 0 Z1) (56 + j1 + 16) := by
  intro L
  have s0 : steps 56 ⟨L, zb 51 Z0, .C⟩ = some ⟨app (bits [0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1]) L, Z0, .E⟩ := rfl
  have s1 : steps 16 (onL (app (bits [0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1]) L) Z1 .B) = some (onL L (zb 0 Z1) .B) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem zw72 {Z0 : Tape}  :
    AnsB .C (zb 43 Z0) (app (bits [0,0,0,0,0,1,1,1,0,0,0,1,0,0,0,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 43 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,1,1,1,0,0,0,1,0,0,0,1]) Z0) .B) := rfl
  exact s0

theorem zw73 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,1,1,1,0,0,0,1,0,0,0,1]) Z0) (zb 42 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,1,1,1,0,0,0,1,0,0,0,1]) Z0, .C⟩ = some (onL L (zb 42 Z0) .B) := rfl
  exact s0

theorem zw74 {Z0 : Tape}  :
    AnsB .C (zb 44 Z0) (zb 54 Z0) (69) := by
  intro L
  have s0 : steps 69 ⟨L, zb 44 Z0, .C⟩ = some (onL L (zb 54 Z0) .B) := rfl
  exact s0

theorem zw75 {Z0 : Tape}  :
    AnsB .C (zb 46 Z0) (app (bits [0,0,0,0,0,0,1,1,0,1,1,1,0,0,0,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 46 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,0,1,1,0,1,1,1,0,0,0,1]) Z0) .B) := rfl
  exact s0

theorem zw76 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,0,1,1,0,1,1,1,0,0,0,1]) Z0) (zb 45 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,0,1,1,0,1,1,1,0,0,0,1]) Z0, .C⟩ = some (onL L (zb 45 Z0) .B) := rfl
  exact s0

theorem zw77 {Z0 : Tape}  :
    AnsB .C (zb 47 Z0) (zb 57 Z0) (59) := by
  intro L
  have s0 : steps 59 ⟨L, zb 47 Z0, .C⟩ = some (onL L (zb 57 Z0) .B) := rfl
  exact s0

theorem zw78 {Z0 : Tape}  :
    AnsB .C (zb 57 Z0) (app (bits [0,0,1,1,0,0,0,0,0,0,1,1,0,1,1,1]) Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 57 Z0, .C⟩ = some (onL L (app (bits [0,0,1,1,0,0,0,0,0,0,1,1,0,1,1,1]) Z0) .B) := rfl
  exact s0

theorem zw79 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,1,1,0,0,0,0,0,0,1,1,0,1,1,1]) Z0) (zb 54 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, app (bits [0,0,1,1,0,0,0,0,0,0,1,1,0,1,1,1]) Z0, .C⟩ = some (onL L (zb 54 Z0) .B) := rfl
  exact s0

theorem zw80 {Z0 : Tape}  :
    AnsB .C (zb 49 Z0) (app (bits [0,0,0,0,0,0,0,1,0,1,1,1,0,0,0,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 49 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,0,0,1,0,1,1,1,0,0,0,1]) Z0) .B) := rfl
  exact s0

theorem zw81 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,0,0,1,0,1,1,1,0,0,0,1]) Z0) (zb 48 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,0,0,1,0,1,1,1,0,0,0,1]) Z0, .C⟩ = some (onL L (zb 48 Z0) .B) := rfl
  exact s0

theorem zw82 {Z0 : Tape}  :
    AnsB .C (zb 50 Z0) (zb 60 Z0) (59) := by
  intro L
  have s0 : steps 59 ⟨L, zb 50 Z0, .C⟩ = some (onL L (zb 60 Z0) .B) := rfl
  exact s0

theorem zw83 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .E Z0 Z1 j1) :
    AnsB .C (zb 60 Z0) (zb 9 Z1) (38 + j1 + 24) := by
  intro L
  have s0 : steps 38 ⟨L, zb 60 Z0, .C⟩ = some ⟨app (bits [0,1,1,1,0,1,1,1,0,0,1,1,0,1,1,1]) L, Z0, .E⟩ := rfl
  have s1 : steps 24 (onL (app (bits [0,1,1,1,0,1,1,1,0,0,1,1,0,1,1,1]) L) Z1 .B) = some (onL L (zb 9 Z1) .B) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem zw84 {Z0 : Tape}  :
    AnsB .C (zb 52 Z0) (app (bits [0,0,0,0,0,1,1,1,0,1,1,1,0,0,0,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 52 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,1,1,1,0,1,1,1,0,0,0,1]) Z0) .B) := rfl
  exact s0

theorem zw85 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,1,1,1,0,1,1,1,0,0,0,1]) Z0) (zb 51 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,1,1,1,0,1,1,1,0,0,0,1]) Z0, .C⟩ = some (onL L (zb 51 Z0) .B) := rfl
  exact s0

theorem zw86 {Z0 : Tape}  :
    AnsB .C (zb 53 Z0) (zb 63 Z0) (69) := by
  intro L
  have s0 : steps 69 ⟨L, zb 53 Z0, .C⟩ = some (onL L (zb 63 Z0) .B) := rfl
  exact s0

theorem zw87 {Z0 : Tape}  :
    AnsB .C (zb 55 Z0) (app (bits [0,0,0,0,0,0,1,1,0,0,1,1,0,1,1,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 55 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,0,1,1,0,0,1,1,0,1,1,1]) Z0) .B) := rfl
  exact s0

theorem zw88 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,0,1,1,0,0,1,1,0,1,1,1]) Z0) (zb 54 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,0,1,1,0,0,1,1,0,1,1,1]) Z0, .C⟩ = some (onL L (zb 54 Z0) .B) := rfl
  exact s0

theorem zw89 {Z0 : Tape}  :
    AnsB .C (zb 56 Z0) (zb 66 Z0) (49) := by
  intro L
  have s0 : steps 49 ⟨L, zb 56 Z0, .C⟩ = some (onL L (zb 66 Z0) .B) := rfl
  exact s0

theorem zw90 {Z0 : Tape}  :
    AnsB .C (zb 66 Z0) (app (bits [0,0,1,1,0,0,0,0,0,0,0,1,0,1,1,1]) Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 66 Z0, .C⟩ = some (onL L (app (bits [0,0,1,1,0,0,0,0,0,0,0,1,0,1,1,1]) Z0) .B) := rfl
  exact s0

theorem zw91 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,1,1,0,0,0,0,0,0,0,1,0,1,1,1]) Z0) (zb 63 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, app (bits [0,0,1,1,0,0,0,0,0,0,0,1,0,1,1,1]) Z0, .C⟩ = some (onL L (zb 63 Z0) .B) := rfl
  exact s0

theorem zw92 {Z0 : Tape}  :
    AnsB .C (zb 58 Z0) (app (bits [0,0,0,0,0,0,0,1,0,0,1,1,0,1,1,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 58 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,0,0,1,0,0,1,1,0,1,1,1]) Z0) .B) := rfl
  exact s0

theorem zw93 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,0,0,1,0,0,1,1,0,1,1,1]) Z0) (zb 57 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,0,0,1,0,0,1,1,0,1,1,1]) Z0, .C⟩ = some (onL L (zb 57 Z0) .B) := rfl
  exact s0

theorem zw94 {Z0 : Tape}  :
    AnsB .C (zb 59 Z0) (zb 69 Z0) (49) := by
  intro L
  have s0 : steps 49 ⟨L, zb 59 Z0, .C⟩ = some (onL L (zb 69 Z0) .B) := rfl
  exact s0

theorem zw95 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .E Z0 Z1 j1) :
    AnsB .C (zb 69 Z0) (zb 18 Z1) (28 + j1 + 34) := by
  intro L
  have s0 : steps 28 ⟨L, zb 69 Z0, .C⟩ = some ⟨app (bits [0,1,1,1,0,1,1,1,0,1,0,1,0,1,1,1]) L, Z0, .E⟩ := rfl
  have s1 : steps 34 (onL (app (bits [0,1,1,1,0,1,1,1,0,1,0,1,0,1,1,1]) L) Z1 .B) = some (onL L (zb 18 Z1) .B) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem zw96 {Z0 : Tape}  :
    AnsB .C (zb 61 Z0) (app (bits [0,0,0,0,0,1,1,1,0,0,1,1,0,1,1,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 61 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,1,1,1,0,0,1,1,0,1,1,1]) Z0) .B) := rfl
  exact s0

theorem zw97 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,1,1,1,0,0,1,1,0,1,1,1]) Z0) (zb 60 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,1,1,1,0,0,1,1,0,1,1,1]) Z0, .C⟩ = some (onL L (zb 60 Z0) .B) := rfl
  exact s0

theorem zw98 {Z0 : Tape}  :
    AnsB .C (zb 62 Z0) (zb 72 Z0) (59) := by
  intro L
  have s0 : steps 59 ⟨L, zb 62 Z0, .C⟩ = some (onL L (zb 72 Z0) .B) := rfl
  exact s0

theorem zw99 {Z0 : Tape}  :
    AnsB .C (zb 64 Z0) (app (bits [0,0,0,0,0,0,1,1,0,0,0,1,0,1,1,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 64 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,0,1,1,0,0,0,1,0,1,1,1]) Z0) .B) := rfl
  exact s0

theorem zw100 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,0,1,1,0,0,0,1,0,1,1,1]) Z0) (zb 63 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,0,1,1,0,0,0,1,0,1,1,1]) Z0, .C⟩ = some (onL L (zb 63 Z0) .B) := rfl
  exact s0

theorem zw101 {Z0 : Tape}  :
    AnsB .C (zb 65 Z0) (zb 75 Z0) (49) := by
  intro L
  have s0 : steps 49 ⟨L, zb 65 Z0, .C⟩ = some (onL L (zb 75 Z0) .B) := rfl
  exact s0

theorem zw102 {Z0 : Tape}  :
    AnsB .C (zb 75 Z0) (app (bits [0,0,1,1,0,0,0,0,0,1,1,1,0,1,1,1]) Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, zb 75 Z0, .C⟩ = some (onL L (app (bits [0,0,1,1,0,0,0,0,0,1,1,1,0,1,1,1]) Z0) .B) := rfl
  exact s0

theorem zw103 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,1,1,0,0,0,0,0,1,1,1,0,1,1,1]) Z0) (zb 72 Z0) (15) := by
  intro L
  have s0 : steps 15 ⟨L, app (bits [0,0,1,1,0,0,0,0,0,1,1,1,0,1,1,1]) Z0, .C⟩ = some (onL L (zb 72 Z0) .B) := rfl
  exact s0

theorem zw104 {Z0 : Tape}  :
    AnsB .C (zb 67 Z0) (app (bits [0,0,0,0,0,0,0,1,0,0,0,1,0,1,1,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 67 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,0,0,1,0,0,0,1,0,1,1,1]) Z0) .B) := rfl
  exact s0

theorem zw105 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,0,0,1,0,0,0,1,0,1,1,1]) Z0) (zb 66 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,0,0,1,0,0,0,1,0,1,1,1]) Z0, .C⟩ = some (onL L (zb 66 Z0) .B) := rfl
  exact s0

theorem zw106 {Z0 : Tape}  :
    AnsB .C (zb 68 Z0) (zb 78 Z0) (49) := by
  intro L
  have s0 : steps 49 ⟨L, zb 68 Z0, .C⟩ = some (onL L (zb 78 Z0) .B) := rfl
  exact s0

theorem zw107 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .E Z0 Z1 j1) :
    AnsB .C (zb 78 Z0) (zb 27 Z1) (20 + j1 + 52) := by
  intro L
  have s0 : steps 20 ⟨L, zb 78 Z0, .C⟩ = some ⟨app (bits [0,1,1,1,0,1,1,1,0,0,0,1,0,1,1,1]) L, Z0, .E⟩ := rfl
  have s1 : steps 52 (onL (app (bits [0,1,1,1,0,1,1,1,0,0,0,1,0,1,1,1]) L) Z1 .B) = some (onL L (zb 27 Z1) .B) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem zw108 {Z0 : Tape}  :
    AnsB .C (zb 70 Z0) (app (bits [0,0,0,0,0,1,1,1,0,0,0,1,0,1,1,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 70 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,1,1,1,0,0,0,1,0,1,1,1]) Z0) .B) := rfl
  exact s0

theorem zw109 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,1,1,1,0,0,0,1,0,1,1,1]) Z0) (zb 69 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,1,1,1,0,0,0,1,0,1,1,1]) Z0, .C⟩ = some (onL L (zb 69 Z0) .B) := rfl
  exact s0

theorem zw110 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .E Z0 Z1 j1) :
    AnsB .C (zb 71 Z0) (zb 0 Z1) (58 + j1 + 16) := by
  intro L
  have s0 : steps 58 ⟨L, zb 71 Z0, .C⟩ = some ⟨app (bits [0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1]) L, Z0, .E⟩ := rfl
  have s1 : steps 16 (onL (app (bits [0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1]) L) Z1 .B) = some (onL L (zb 0 Z1) .B) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem zw111 {Z0 : Tape}  :
    AnsB .C (zb 73 Z0) (app (bits [0,0,0,0,0,0,1,1,0,1,1,1,0,1,1,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 73 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,0,1,1,0,1,1,1,0,1,1,1]) Z0) .B) := rfl
  exact s0

theorem zw112 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,0,1,1,0,1,1,1,0,1,1,1]) Z0) (zb 72 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,0,1,1,0,1,1,1,0,1,1,1]) Z0, .C⟩ = some (onL L (zb 72 Z0) .B) := rfl
  exact s0

theorem zw113 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .E Z0 Z1 j1) :
    AnsB .C (zb 74 Z0) (zb 3 Z1) (40 + j1 + 24) := by
  intro L
  have s0 : steps 40 ⟨L, zb 74 Z0, .C⟩ = some ⟨app (bits [0,1,1,1,0,1,1,1,0,1,1,1,0,0,1,1]) L, Z0, .E⟩ := rfl
  have s1 : steps 24 (onL (app (bits [0,1,1,1,0,1,1,1,0,1,1,1,0,0,1,1]) L) Z1 .B) = some (onL L (zb 3 Z1) .B) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem zw114 {Z0 : Tape}  :
    AnsB .C (zb 76 Z0) (app (bits [0,0,0,0,0,0,0,1,0,1,1,1,0,1,1,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 76 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,0,0,1,0,1,1,1,0,1,1,1]) Z0) .B) := rfl
  exact s0

theorem zw115 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,0,0,1,0,1,1,1,0,1,1,1]) Z0) (zb 75 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,0,0,1,0,1,1,1,0,1,1,1]) Z0, .C⟩ = some (onL L (zb 75 Z0) .B) := rfl
  exact s0

theorem zw116 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .E Z0 Z1 j1) :
    AnsB .C (zb 77 Z0) (zb 6 Z1) (30 + j1 + 34) := by
  intro L
  have s0 : steps 30 ⟨L, zb 77 Z0, .C⟩ = some ⟨app (bits [0,1,1,1,0,1,1,1,0,1,1,1,0,1,0,1]) L, Z0, .E⟩ := rfl
  have s1 : steps 34 (onL (app (bits [0,1,1,1,0,1,1,1,0,1,1,1,0,1,0,1]) L) Z1 .B) = some (onL L (zb 6 Z1) .B) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem zw117 {Z0 : Tape}  :
    AnsB .C (zb 79 Z0) (app (bits [0,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1]) Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, zb 79 Z0, .C⟩ = some (onL L (app (bits [0,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1]) Z0) .B) := rfl
  exact s0

theorem zw118 {Z0 : Tape}  :
    AnsB .C (app (bits [0,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1]) Z0) (zb 78 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (bits [0,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1]) Z0, .C⟩ = some (onL L (zb 78 Z0) .B) := rfl
  exact s0

theorem zw119 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .E Z0 Z1 j1) :
    AnsB .C (zb 80 Z0) (zb 9 Z1) (22 + j1 + 52) := by
  intro L
  have s0 : steps 22 ⟨L, zb 80 Z0, .C⟩ = some ⟨app (bits [0,1,1,1,0,1,1,1,0,1,1,1,0,0,0,1]) L, Z0, .E⟩ := rfl
  have s1 : steps 52 (onL (app (bits [0,1,1,1,0,1,1,1,0,1,1,1,0,0,0,1]) L) Z1 .B) = some (onL L (zb 9 Z1) .B) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1


def W3 : Nat → List St
  | 5 => [.E, .E, .E, .E, .E]
  | 8 => [.E]
  | 11 => [.E]
  | 14 => [.E, .E, .E, .E]
  | 15 => [.E, .E, .E, .E, .E]
  | 16 => [.E, .E, .E, .E, .E]
  | 18 => [.E]
  | 19 => [.E]
  | 21 => [.E]
  | 22 => [.E]
  | 23 => [.E, .E, .E, .E]
  | 24 => [.E, .E, .E, .E]
  | 25 => [.E, .E, .E, .E]
  | 32 => [.E, .E]
  | 33 => [.E, .E, .E, .E]
  | 34 => [.E, .E, .E, .E]
  | 35 => [.E, .E, .E, .E, .E]
  | 38 => [.E, .E, .E, .E, .E]
  | 41 => [.E]
  | 42 => [.E, .E]
  | 43 => [.E, .E]
  | 44 => [.E, .E, .E, .E]
  | 45 => [.E, .E, .E, .E, .E]
  | 46 => [.E, .E, .E, .E, .E]
  | 47 => [.E, .E, .E, .E]
  | 48 => [.E, .E, .E, .E, .E]
  | 49 => [.E, .E, .E, .E, .E]
  | 50 => [.E]
  | 51 => [.E]
  | 52 => [.E]
  | 53 => [.E, .E, .E, .E]
  | 54 => [.E, .E, .E, .E]
  | 55 => [.E, .E, .E, .E]
  | 56 => [.E, .E, .E, .E]
  | 57 => [.E, .E, .E, .E]
  | 58 => [.E, .E, .E, .E]
  | 59 => [.E, .E]
  | 60 => [.E]
  | 61 => [.E]
  | 62 => [.E, .E]
  | 63 => [.E, .E, .E, .E]
  | 64 => [.E, .E, .E, .E]
  | 65 => [.E, .E]
  | 66 => [.E, .E, .E, .E]
  | 67 => [.E, .E, .E, .E]
  | 68 => [.E]
  | 69 => [.E, .E]
  | 70 => [.E, .E]
  | 71 => [.E]
  | 72 => [.E, .E]
  | 73 => [.E, .E]
  | 74 => [.E]
  | 75 => [.E, .E]
  | 76 => [.E, .E]
  | 77 => [.E]
  | 78 => [.E]
  | 79 => [.E]
  | 80 => [.E]
  | _ => []

def f3 : Nat → Nat
  | 1 => 2
  | 2 => 5
  | 3 => 2
  | 4 => 4
  | 5 => 4
  | 6 => 5
  | 7 => 7
  | 8 => 4
  | 9 => 2
  | 10 => 4
  | 11 => 6
  | 12 => 4
  | 13 => 6
  | 14 => 3
  | 15 => 3
  | 16 => 5
  | 17 => 3
  | 18 => 3
  | 19 => 5
  | 20 => 5
  | 21 => 5
  | 22 => 7
  | 23 => 5
  | 24 => 2
  | 25 => 4
  | 26 => 5
  | 27 => 2
  | 28 => 4
  | 29 => 7
  | 30 => 4
  | 31 => 6
  | 32 => 3
  | 33 => 4
  | 34 => 6
  | 35 => 3
  | 36 => 4
  | 37 => 6
  | 38 => 5
  | 39 => 6
  | 40 => 8
  | 41 => 2
  | 42 => 2
  | 43 => 4
  | 44 => 2
  | 45 => 2
  | 46 => 4
  | 47 => 4
  | 48 => 4
  | 49 => 6
  | 50 => 4
  | 51 => 1
  | 52 => 3
  | 53 => 4
  | 54 => 1
  | 55 => 3
  | 56 => 6
  | 57 => 3
  | 58 => 5
  | 59 => 5
  | 60 => 3
  | 61 => 5
  | 62 => 2
  | 63 => 3
  | 64 => 5
  | 65 => 4
  | 66 => 5
  | 67 => 7
  | 68 => 4
  | 69 => 4
  | 70 => 6
  | 71 => 1
  | 72 => 1
  | 73 => 3
  | 74 => 3
  | 75 => 3
  | 76 => 5
  | 77 => 6
  | 78 => 3
  | 79 => 5
  | 80 => 3
  | _ => 0

theorem zwipeAll1 {Z Z' : Tape} (h : ZAns (W3 1) Z Z') :
    ZAns [.C, .C] (zb 1 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw0 ) (ZAns.cons (zw1 ) (ZAns.nil _))

theorem zwipeAll2 {Z Z' : Tape} (h : ZAns (W3 2) Z Z') :
    ZAns [.C, .C, .C, .C, .C] (zb 2 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw2 ) (ZAns.cons (zw3 ) (ZAns.cons (zw4 ) (ZAns.cons (zw5 ) (ZAns.cons (zw6 ) (ZAns.nil _)))))

theorem zwipeAll3 {Z Z' : Tape} (h : ZAns (W3 3) Z Z') :
    ZAns [.C, .C] (zb 3 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw7 ) (ZAns.cons (zw8 ) (ZAns.nil _))

theorem zwipeAll4 {Z Z' : Tape} (h : ZAns (W3 4) Z Z') :
    ZAns [.C, .C, .C, .C] (zb 4 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw9 ) (ZAns.cons (zw10 ) (ZAns.cons (zw7 ) (ZAns.cons (zw8 ) (ZAns.nil _))))

theorem zwipeAll5 {Z Z' : Tape} (h : ZAns (W3 5) Z Z') :
    ZAns [.C, .C, .C, .C] (zb 5 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  obtain ⟨_, _, h5, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw11 ) (ZAns.cons (zw12 ) (ZAns.cons (zw13 h1) (ZAns.cons (zw14 h2 h3 h4 h5) (ZAns.nil _))))

theorem zwipeAll6 {Z Z' : Tape} (h : ZAns (W3 6) Z Z') :
    ZAns [.C, .C, .C, .C, .C] (zb 6 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw15 ) (ZAns.cons (zw16 ) (ZAns.cons (zw17 ) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _)))))

theorem zwipeAll7 {Z Z' : Tape} (h : ZAns (W3 7) Z Z') :
    ZAns [.C, .C, .C, .C, .C, .C, .C] (zb 7 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw20 ) (ZAns.cons (zw21 ) (ZAns.cons (zw15 ) (ZAns.cons (zw16 ) (ZAns.cons (zw17 ) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _)))))))

theorem zwipeAll8 {Z Z' : Tape} (h : ZAns (W3 8) Z Z') :
    ZAns [.C, .C, .C, .C] (zb 8 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw22 ) (ZAns.cons (zw23 h1) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _))))

theorem zwipeAll9 {Z Z' : Tape} (h : ZAns (W3 9) Z Z') :
    ZAns [.C, .C] (zb 9 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw5 ) (ZAns.cons (zw6 ) (ZAns.nil _))

theorem zwipeAll10 {Z Z' : Tape} (h : ZAns (W3 10) Z Z') :
    ZAns [.C, .C, .C, .C] (zb 10 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw24 ) (ZAns.cons (zw25 ) (ZAns.cons (zw5 ) (ZAns.cons (zw6 ) (ZAns.nil _))))

theorem zwipeAll11 {Z Z' : Tape} (h : ZAns (W3 11) Z Z') :
    ZAns [.C, .C, .C, .C, .C, .C] (zb 11 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw26 ) (ZAns.cons (zw27 ) (ZAns.cons (zw28 ) (ZAns.cons (zw23 h1) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _))))))

theorem zwipeAll12 {Z Z' : Tape} (h : ZAns (W3 12) Z Z') :
    ZAns [.C, .C, .C, .C] (zb 12 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw3 ) (ZAns.cons (zw4 ) (ZAns.cons (zw5 ) (ZAns.cons (zw6 ) (ZAns.nil _))))

theorem zwipeAll13 {Z Z' : Tape} (h : ZAns (W3 13) Z Z') :
    ZAns [.C, .C, .C, .C, .C, .C] (zb 13 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw29 ) (ZAns.cons (zw30 ) (ZAns.cons (zw3 ) (ZAns.cons (zw4 ) (ZAns.cons (zw5 ) (ZAns.cons (zw6 ) (ZAns.nil _))))))

theorem zwipeAll14 {Z Z' : Tape} (h : ZAns (W3 14) Z Z') :
    ZAns [.C, .C, .C] (zb 14 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw31 ) (ZAns.cons (zw32 ) (ZAns.cons (zw14 h1 h2 h3 h4) (ZAns.nil _)))

theorem zwipeAll15 {Z Z' : Tape} (h : ZAns (W3 15) Z Z') :
    ZAns [.C, .C, .C] (zb 15 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  obtain ⟨_, _, h5, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw12 ) (ZAns.cons (zw13 h1) (ZAns.cons (zw14 h2 h3 h4 h5) (ZAns.nil _)))

theorem zwipeAll16 {Z Z' : Tape} (h : ZAns (W3 16) Z Z') :
    ZAns [.C, .C, .C, .C, .C] (zb 16 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  obtain ⟨_, _, h5, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw33 ) (ZAns.cons (zw34 ) (ZAns.cons (zw12 ) (ZAns.cons (zw13 h1) (ZAns.cons (zw14 h2 h3 h4 h5) (ZAns.nil _)))))

theorem zwipeAll17 {Z Z' : Tape} (h : ZAns (W3 17) Z Z') :
    ZAns [.C, .C, .C] (zb 17 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw35 ) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _)))

theorem zwipeAll18 {Z Z' : Tape} (h : ZAns (W3 18) Z Z') :
    ZAns [.C, .C, .C] (zb 18 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw23 h1) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _)))

theorem zwipeAll19 {Z Z' : Tape} (h : ZAns (W3 19) Z Z') :
    ZAns [.C, .C, .C, .C, .C] (zb 19 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw36 ) (ZAns.cons (zw37 ) (ZAns.cons (zw23 h1) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _)))))

theorem zwipeAll20 {Z Z' : Tape} (h : ZAns (W3 20) Z Z') :
    ZAns [.C, .C, .C, .C, .C] (zb 20 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw38 ) (ZAns.cons (zw39 ) (ZAns.cons (zw40 ) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _)))))

theorem zwipeAll21 {Z Z' : Tape} (h : ZAns (W3 21) Z Z') :
    ZAns [.C, .C, .C, .C, .C] (zb 21 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw27 ) (ZAns.cons (zw28 ) (ZAns.cons (zw23 h1) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _)))))

theorem zwipeAll22 {Z Z' : Tape} (h : ZAns (W3 22) Z Z') :
    ZAns [.C, .C, .C, .C, .C, .C, .C] (zb 22 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw41 ) (ZAns.cons (zw42 ) (ZAns.cons (zw27 ) (ZAns.cons (zw28 ) (ZAns.cons (zw23 h1) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _)))))))

theorem zwipeAll23 {Z Z' : Tape} (h : ZAns (W3 23) Z Z') :
    ZAns [.C, .C, .C, .C, .C] (zb 23 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw43 ) (ZAns.cons (zw44 ) (ZAns.cons (zw45 ) (ZAns.cons (zw46 ) (ZAns.cons (zw14 h1 h2 h3 h4) (ZAns.nil _)))))

theorem zwipeAll24 {Z Z' : Tape} (h : ZAns (W3 24) Z Z') :
    ZAns [.C, .C] (zb 24 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw32 ) (ZAns.cons (zw14 h1 h2 h3 h4) (ZAns.nil _))

theorem zwipeAll25 {Z Z' : Tape} (h : ZAns (W3 25) Z Z') :
    ZAns [.C, .C, .C, .C] (zb 25 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw47 ) (ZAns.cons (zw48 ) (ZAns.cons (zw32 ) (ZAns.cons (zw14 h1 h2 h3 h4) (ZAns.nil _))))

theorem zwipeAll26 {Z Z' : Tape} (h : ZAns (W3 26) Z Z') :
    ZAns [.C, .C, .C, .C, .C] (zb 26 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw49 ) (ZAns.cons (zw16 ) (ZAns.cons (zw17 ) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _)))))

theorem zwipeAll27 {Z Z' : Tape} (h : ZAns (W3 27) Z Z') :
    ZAns [.C, .C] (zb 27 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _))

theorem zwipeAll28 {Z Z' : Tape} (h : ZAns (W3 28) Z Z') :
    ZAns [.C, .C, .C, .C] (zb 28 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw50 ) (ZAns.cons (zw51 ) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _))))

theorem zwipeAll29 {Z Z' : Tape} (h : ZAns (W3 29) Z Z') :
    ZAns [.C, .C, .C, .C, .C, .C, .C] (zb 29 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw52 ) (ZAns.cons (zw53 ) (ZAns.cons (zw54 ) (ZAns.cons (zw16 ) (ZAns.cons (zw17 ) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _)))))))

theorem zwipeAll30 {Z Z' : Tape} (h : ZAns (W3 30) Z Z') :
    ZAns [.C, .C, .C, .C] (zb 30 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw39 ) (ZAns.cons (zw40 ) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _))))

theorem zwipeAll31 {Z Z' : Tape} (h : ZAns (W3 31) Z Z') :
    ZAns [.C, .C, .C, .C, .C, .C] (zb 31 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw55 ) (ZAns.cons (zw56 ) (ZAns.cons (zw39 ) (ZAns.cons (zw40 ) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _))))))

theorem zwipeAll32 {Z Z' : Tape} (h : ZAns (W3 32) Z Z') :
    ZAns [.C, .C, .C] (zb 32 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw57 ) (ZAns.cons (zw58 ) (ZAns.cons (zw59 h1 h2) (ZAns.nil _)))

theorem zwipeAll33 {Z Z' : Tape} (h : ZAns (W3 33) Z Z') :
    ZAns [.C, .C, .C, .C] (zb 33 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw44 ) (ZAns.cons (zw45 ) (ZAns.cons (zw46 ) (ZAns.cons (zw14 h1 h2 h3 h4) (ZAns.nil _))))

theorem zwipeAll34 {Z Z' : Tape} (h : ZAns (W3 34) Z Z') :
    ZAns [.C, .C, .C, .C, .C, .C] (zb 34 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw60 ) (ZAns.cons (zw61 ) (ZAns.cons (zw44 ) (ZAns.cons (zw45 ) (ZAns.cons (zw46 ) (ZAns.cons (zw14 h1 h2 h3 h4) (ZAns.nil _))))))

theorem zwipeAll35 {Z Z' : Tape} (h : ZAns (W3 35) Z Z') :
    ZAns [.C, .C, .C] (zb 35 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  obtain ⟨_, _, h5, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw62 ) (ZAns.cons (zw13 h1) (ZAns.cons (zw14 h2 h3 h4 h5) (ZAns.nil _)))

theorem zwipeAll36 {Z Z' : Tape} (h : ZAns (W3 36) Z Z') :
    ZAns [.C, .C, .C, .C] (zb 36 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw16 ) (ZAns.cons (zw17 ) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _))))

theorem zwipeAll37 {Z Z' : Tape} (h : ZAns (W3 37) Z Z') :
    ZAns [.C, .C, .C, .C, .C, .C] (zb 37 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw63 ) (ZAns.cons (zw64 ) (ZAns.cons (zw16 ) (ZAns.cons (zw17 ) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _))))))

theorem zwipeAll38 {Z Z' : Tape} (h : ZAns (W3 38) Z Z') :
    ZAns [.C, .C, .C, .C, .C] (zb 38 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  obtain ⟨_, _, h5, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw65 ) (ZAns.cons (zw66 ) (ZAns.cons (zw67 ) (ZAns.cons (zw13 h1) (ZAns.cons (zw14 h2 h3 h4 h5) (ZAns.nil _)))))

theorem zwipeAll39 {Z Z' : Tape} (h : ZAns (W3 39) Z Z') :
    ZAns [.C, .C, .C, .C, .C, .C] (zb 39 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw53 ) (ZAns.cons (zw54 ) (ZAns.cons (zw16 ) (ZAns.cons (zw17 ) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _))))))

theorem zwipeAll40 {Z Z' : Tape} (h : ZAns (W3 40) Z Z') :
    ZAns [.C, .C, .C, .C, .C, .C, .C, .C] (zb 40 Z) (zb 0 Z') := by
  cases zans_nil h
  exact ZAns.cons (zw68 ) (ZAns.cons (zw69 ) (ZAns.cons (zw53 ) (ZAns.cons (zw54 ) (ZAns.cons (zw16 ) (ZAns.cons (zw17 ) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _))))))))

theorem zwipeAll41 {Z Z' : Tape} (h : ZAns (W3 41) Z Z') :
    ZAns [.C, .C] (zb 41 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw70 ) (ZAns.cons (zw71 h1) (ZAns.nil _))

theorem zwipeAll42 {Z Z' : Tape} (h : ZAns (W3 42) Z Z') :
    ZAns [.C, .C] (zb 42 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw58 ) (ZAns.cons (zw59 h1 h2) (ZAns.nil _))

theorem zwipeAll43 {Z Z' : Tape} (h : ZAns (W3 43) Z Z') :
    ZAns [.C, .C, .C, .C] (zb 43 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw72 ) (ZAns.cons (zw73 ) (ZAns.cons (zw58 ) (ZAns.cons (zw59 h1 h2) (ZAns.nil _))))

theorem zwipeAll44 {Z Z' : Tape} (h : ZAns (W3 44) Z Z') :
    ZAns [.C, .C] (zb 44 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw74 ) (ZAns.cons (zw14 h1 h2 h3 h4) (ZAns.nil _))

theorem zwipeAll45 {Z Z' : Tape} (h : ZAns (W3 45) Z Z') :
    ZAns [.C, .C] (zb 45 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  obtain ⟨_, _, h5, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw13 h1) (ZAns.cons (zw14 h2 h3 h4 h5) (ZAns.nil _))

theorem zwipeAll46 {Z Z' : Tape} (h : ZAns (W3 46) Z Z') :
    ZAns [.C, .C, .C, .C] (zb 46 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  obtain ⟨_, _, h5, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw75 ) (ZAns.cons (zw76 ) (ZAns.cons (zw13 h1) (ZAns.cons (zw14 h2 h3 h4 h5) (ZAns.nil _))))

theorem zwipeAll47 {Z Z' : Tape} (h : ZAns (W3 47) Z Z') :
    ZAns [.C, .C, .C, .C] (zb 47 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw77 ) (ZAns.cons (zw78 ) (ZAns.cons (zw79 ) (ZAns.cons (zw14 h1 h2 h3 h4) (ZAns.nil _))))

theorem zwipeAll48 {Z Z' : Tape} (h : ZAns (W3 48) Z Z') :
    ZAns [.C, .C, .C, .C] (zb 48 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  obtain ⟨_, _, h5, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw66 ) (ZAns.cons (zw67 ) (ZAns.cons (zw13 h1) (ZAns.cons (zw14 h2 h3 h4 h5) (ZAns.nil _))))

theorem zwipeAll49 {Z Z' : Tape} (h : ZAns (W3 49) Z Z') :
    ZAns [.C, .C, .C, .C, .C, .C] (zb 49 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  obtain ⟨_, _, h5, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw80 ) (ZAns.cons (zw81 ) (ZAns.cons (zw66 ) (ZAns.cons (zw67 ) (ZAns.cons (zw13 h1) (ZAns.cons (zw14 h2 h3 h4 h5) (ZAns.nil _))))))

theorem zwipeAll50 {Z Z' : Tape} (h : ZAns (W3 50) Z Z') :
    ZAns [.C, .C, .C, .C] (zb 50 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw82 ) (ZAns.cons (zw83 h1) (ZAns.cons (zw5 ) (ZAns.cons (zw6 ) (ZAns.nil _))))

theorem zwipeAll51 {Z Z' : Tape} (h : ZAns (W3 51) Z Z') :
    ZAns [.C] (zb 51 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw71 h1) (ZAns.nil _)

theorem zwipeAll52 {Z Z' : Tape} (h : ZAns (W3 52) Z Z') :
    ZAns [.C, .C, .C] (zb 52 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw84 ) (ZAns.cons (zw85 ) (ZAns.cons (zw71 h1) (ZAns.nil _)))

theorem zwipeAll53 {Z Z' : Tape} (h : ZAns (W3 53) Z Z') :
    ZAns [.C, .C, .C, .C] (zb 53 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw86 ) (ZAns.cons (zw45 ) (ZAns.cons (zw46 ) (ZAns.cons (zw14 h1 h2 h3 h4) (ZAns.nil _))))

theorem zwipeAll54 {Z Z' : Tape} (h : ZAns (W3 54) Z Z') :
    ZAns [.C] (zb 54 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw14 h1 h2 h3 h4) (ZAns.nil _)

theorem zwipeAll55 {Z Z' : Tape} (h : ZAns (W3 55) Z Z') :
    ZAns [.C, .C, .C] (zb 55 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw87 ) (ZAns.cons (zw88 ) (ZAns.cons (zw14 h1 h2 h3 h4) (ZAns.nil _)))

theorem zwipeAll56 {Z Z' : Tape} (h : ZAns (W3 56) Z Z') :
    ZAns [.C, .C, .C, .C, .C, .C] (zb 56 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw89 ) (ZAns.cons (zw90 ) (ZAns.cons (zw91 ) (ZAns.cons (zw45 ) (ZAns.cons (zw46 ) (ZAns.cons (zw14 h1 h2 h3 h4) (ZAns.nil _))))))

theorem zwipeAll57 {Z Z' : Tape} (h : ZAns (W3 57) Z Z') :
    ZAns [.C, .C, .C] (zb 57 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw78 ) (ZAns.cons (zw79 ) (ZAns.cons (zw14 h1 h2 h3 h4) (ZAns.nil _)))

theorem zwipeAll58 {Z Z' : Tape} (h : ZAns (W3 58) Z Z') :
    ZAns [.C, .C, .C, .C, .C] (zb 58 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw92 ) (ZAns.cons (zw93 ) (ZAns.cons (zw78 ) (ZAns.cons (zw79 ) (ZAns.cons (zw14 h1 h2 h3 h4) (ZAns.nil _)))))

theorem zwipeAll59 {Z Z' : Tape} (h : ZAns (W3 59) Z Z') :
    ZAns [.C, .C, .C, .C, .C] (zb 59 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw94 ) (ZAns.cons (zw95 h1) (ZAns.cons (zw23 h2) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _)))))

theorem zwipeAll60 {Z Z' : Tape} (h : ZAns (W3 60) Z Z') :
    ZAns [.C, .C, .C] (zb 60 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw83 h1) (ZAns.cons (zw5 ) (ZAns.cons (zw6 ) (ZAns.nil _)))

theorem zwipeAll61 {Z Z' : Tape} (h : ZAns (W3 61) Z Z') :
    ZAns [.C, .C, .C, .C, .C] (zb 61 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw96 ) (ZAns.cons (zw97 ) (ZAns.cons (zw83 h1) (ZAns.cons (zw5 ) (ZAns.cons (zw6 ) (ZAns.nil _)))))

theorem zwipeAll62 {Z Z' : Tape} (h : ZAns (W3 62) Z Z') :
    ZAns [.C, .C] (zb 62 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw98 ) (ZAns.cons (zw59 h1 h2) (ZAns.nil _))

theorem zwipeAll63 {Z Z' : Tape} (h : ZAns (W3 63) Z Z') :
    ZAns [.C, .C, .C] (zb 63 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw45 ) (ZAns.cons (zw46 ) (ZAns.cons (zw14 h1 h2 h3 h4) (ZAns.nil _)))

theorem zwipeAll64 {Z Z' : Tape} (h : ZAns (W3 64) Z Z') :
    ZAns [.C, .C, .C, .C, .C] (zb 64 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw99 ) (ZAns.cons (zw100 ) (ZAns.cons (zw45 ) (ZAns.cons (zw46 ) (ZAns.cons (zw14 h1 h2 h3 h4) (ZAns.nil _)))))

theorem zwipeAll65 {Z Z' : Tape} (h : ZAns (W3 65) Z Z') :
    ZAns [.C, .C, .C, .C] (zb 65 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw101 ) (ZAns.cons (zw102 ) (ZAns.cons (zw103 ) (ZAns.cons (zw59 h1 h2) (ZAns.nil _))))

theorem zwipeAll66 {Z Z' : Tape} (h : ZAns (W3 66) Z Z') :
    ZAns [.C, .C, .C, .C, .C] (zb 66 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw90 ) (ZAns.cons (zw91 ) (ZAns.cons (zw45 ) (ZAns.cons (zw46 ) (ZAns.cons (zw14 h1 h2 h3 h4) (ZAns.nil _)))))

theorem zwipeAll67 {Z Z' : Tape} (h : ZAns (W3 67) Z Z') :
    ZAns [.C, .C, .C, .C, .C, .C, .C] (zb 67 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw104 ) (ZAns.cons (zw105 ) (ZAns.cons (zw90 ) (ZAns.cons (zw91 ) (ZAns.cons (zw45 ) (ZAns.cons (zw46 ) (ZAns.cons (zw14 h1 h2 h3 h4) (ZAns.nil _)))))))

theorem zwipeAll68 {Z Z' : Tape} (h : ZAns (W3 68) Z Z') :
    ZAns [.C, .C, .C, .C] (zb 68 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw106 ) (ZAns.cons (zw107 h1) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _))))

theorem zwipeAll69 {Z Z' : Tape} (h : ZAns (W3 69) Z Z') :
    ZAns [.C, .C, .C, .C] (zb 69 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw95 h1) (ZAns.cons (zw23 h2) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _))))

theorem zwipeAll70 {Z Z' : Tape} (h : ZAns (W3 70) Z Z') :
    ZAns [.C, .C, .C, .C, .C, .C] (zb 70 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw108 ) (ZAns.cons (zw109 ) (ZAns.cons (zw95 h1) (ZAns.cons (zw23 h2) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _))))))

theorem zwipeAll71 {Z Z' : Tape} (h : ZAns (W3 71) Z Z') :
    ZAns [.C] (zb 71 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw110 h1) (ZAns.nil _)

theorem zwipeAll72 {Z Z' : Tape} (h : ZAns (W3 72) Z Z') :
    ZAns [.C] (zb 72 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw59 h1 h2) (ZAns.nil _)

theorem zwipeAll73 {Z Z' : Tape} (h : ZAns (W3 73) Z Z') :
    ZAns [.C, .C, .C] (zb 73 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw111 ) (ZAns.cons (zw112 ) (ZAns.cons (zw59 h1 h2) (ZAns.nil _)))

theorem zwipeAll74 {Z Z' : Tape} (h : ZAns (W3 74) Z Z') :
    ZAns [.C, .C, .C] (zb 74 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw113 h1) (ZAns.cons (zw7 ) (ZAns.cons (zw8 ) (ZAns.nil _)))

theorem zwipeAll75 {Z Z' : Tape} (h : ZAns (W3 75) Z Z') :
    ZAns [.C, .C, .C] (zb 75 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw102 ) (ZAns.cons (zw103 ) (ZAns.cons (zw59 h1 h2) (ZAns.nil _)))

theorem zwipeAll76 {Z Z' : Tape} (h : ZAns (W3 76) Z Z') :
    ZAns [.C, .C, .C, .C, .C] (zb 76 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw114 ) (ZAns.cons (zw115 ) (ZAns.cons (zw102 ) (ZAns.cons (zw103 ) (ZAns.cons (zw59 h1 h2) (ZAns.nil _)))))

theorem zwipeAll77 {Z Z' : Tape} (h : ZAns (W3 77) Z Z') :
    ZAns [.C, .C, .C, .C, .C, .C] (zb 77 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw116 h1) (ZAns.cons (zw15 ) (ZAns.cons (zw16 ) (ZAns.cons (zw17 ) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _))))))

theorem zwipeAll78 {Z Z' : Tape} (h : ZAns (W3 78) Z Z') :
    ZAns [.C, .C, .C] (zb 78 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw107 h1) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _)))

theorem zwipeAll79 {Z Z' : Tape} (h : ZAns (W3 79) Z Z') :
    ZAns [.C, .C, .C, .C, .C] (zb 79 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw117 ) (ZAns.cons (zw118 ) (ZAns.cons (zw107 h1) (ZAns.cons (zw18 ) (ZAns.cons (zw19 ) (ZAns.nil _)))))

theorem zwipeAll80 {Z Z' : Tape} (h : ZAns (W3 80) Z Z') :
    ZAns [.C, .C, .C] (zb 80 Z) (zb 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact ZAns.cons (zw119 h1) (ZAns.cons (zw5 ) (ZAns.cons (zw6 ) (ZAns.nil _)))

theorem zwipe (u : Nat) (hu : u < 81) {Z Z' : Tape} (h : ZAns (W3 u) Z Z') :
    ZAns (List.replicate (f3 u) .C) (zb u Z) (zb 0 Z') :=
  match u, hu, h with
  | 0, _, h => by cases zans_nil h; exact ZAns.nil _
  | 1, _, h => zwipeAll1 h
  | 2, _, h => zwipeAll2 h
  | 3, _, h => zwipeAll3 h
  | 4, _, h => zwipeAll4 h
  | 5, _, h => zwipeAll5 h
  | 6, _, h => zwipeAll6 h
  | 7, _, h => zwipeAll7 h
  | 8, _, h => zwipeAll8 h
  | 9, _, h => zwipeAll9 h
  | 10, _, h => zwipeAll10 h
  | 11, _, h => zwipeAll11 h
  | 12, _, h => zwipeAll12 h
  | 13, _, h => zwipeAll13 h
  | 14, _, h => zwipeAll14 h
  | 15, _, h => zwipeAll15 h
  | 16, _, h => zwipeAll16 h
  | 17, _, h => zwipeAll17 h
  | 18, _, h => zwipeAll18 h
  | 19, _, h => zwipeAll19 h
  | 20, _, h => zwipeAll20 h
  | 21, _, h => zwipeAll21 h
  | 22, _, h => zwipeAll22 h
  | 23, _, h => zwipeAll23 h
  | 24, _, h => zwipeAll24 h
  | 25, _, h => zwipeAll25 h
  | 26, _, h => zwipeAll26 h
  | 27, _, h => zwipeAll27 h
  | 28, _, h => zwipeAll28 h
  | 29, _, h => zwipeAll29 h
  | 30, _, h => zwipeAll30 h
  | 31, _, h => zwipeAll31 h
  | 32, _, h => zwipeAll32 h
  | 33, _, h => zwipeAll33 h
  | 34, _, h => zwipeAll34 h
  | 35, _, h => zwipeAll35 h
  | 36, _, h => zwipeAll36 h
  | 37, _, h => zwipeAll37 h
  | 38, _, h => zwipeAll38 h
  | 39, _, h => zwipeAll39 h
  | 40, _, h => zwipeAll40 h
  | 41, _, h => zwipeAll41 h
  | 42, _, h => zwipeAll42 h
  | 43, _, h => zwipeAll43 h
  | 44, _, h => zwipeAll44 h
  | 45, _, h => zwipeAll45 h
  | 46, _, h => zwipeAll46 h
  | 47, _, h => zwipeAll47 h
  | 48, _, h => zwipeAll48 h
  | 49, _, h => zwipeAll49 h
  | 50, _, h => zwipeAll50 h
  | 51, _, h => zwipeAll51 h
  | 52, _, h => zwipeAll52 h
  | 53, _, h => zwipeAll53 h
  | 54, _, h => zwipeAll54 h
  | 55, _, h => zwipeAll55 h
  | 56, _, h => zwipeAll56 h
  | 57, _, h => zwipeAll57 h
  | 58, _, h => zwipeAll58 h
  | 59, _, h => zwipeAll59 h
  | 60, _, h => zwipeAll60 h
  | 61, _, h => zwipeAll61 h
  | 62, _, h => zwipeAll62 h
  | 63, _, h => zwipeAll63 h
  | 64, _, h => zwipeAll64 h
  | 65, _, h => zwipeAll65 h
  | 66, _, h => zwipeAll66 h
  | 67, _, h => zwipeAll67 h
  | 68, _, h => zwipeAll68 h
  | 69, _, h => zwipeAll69 h
  | 70, _, h => zwipeAll70 h
  | 71, _, h => zwipeAll71 h
  | 72, _, h => zwipeAll72 h
  | 73, _, h => zwipeAll73 h
  | 74, _, h => zwipeAll74 h
  | 75, _, h => zwipeAll75 h
  | 76, _, h => zwipeAll76 h
  | 77, _, h => zwipeAll77 h
  | 78, _, h => zwipeAll78 h
  | 79, _, h => zwipeAll79 h
  | 80, _, h => zwipeAll80 h
  | n + 81, hu, _ => absurd hu (by omega)

theorem zinc (v : Nat) (hv : v < 80) (Z : Tape) : ∃ j, AnsB .E (zb v Z) (zb (v + 1) Z) j :=
  match v, hv with
  | 0, _ => ⟨_, zinc0⟩
  | 1, _ => ⟨_, zinc1⟩
  | 2, _ => ⟨_, zinc2⟩
  | 3, _ => ⟨_, zinc3⟩
  | 4, _ => ⟨_, zinc4⟩
  | 5, _ => ⟨_, zinc5⟩
  | 6, _ => ⟨_, zinc6⟩
  | 7, _ => ⟨_, zinc7⟩
  | 8, _ => ⟨_, zinc8⟩
  | 9, _ => ⟨_, zinc9⟩
  | 10, _ => ⟨_, zinc10⟩
  | 11, _ => ⟨_, zinc11⟩
  | 12, _ => ⟨_, zinc12⟩
  | 13, _ => ⟨_, zinc13⟩
  | 14, _ => ⟨_, zinc14⟩
  | 15, _ => ⟨_, zinc15⟩
  | 16, _ => ⟨_, zinc16⟩
  | 17, _ => ⟨_, zinc17⟩
  | 18, _ => ⟨_, zinc18⟩
  | 19, _ => ⟨_, zinc19⟩
  | 20, _ => ⟨_, zinc20⟩
  | 21, _ => ⟨_, zinc21⟩
  | 22, _ => ⟨_, zinc22⟩
  | 23, _ => ⟨_, zinc23⟩
  | 24, _ => ⟨_, zinc24⟩
  | 25, _ => ⟨_, zinc25⟩
  | 26, _ => ⟨_, zinc26⟩
  | 27, _ => ⟨_, zinc27⟩
  | 28, _ => ⟨_, zinc28⟩
  | 29, _ => ⟨_, zinc29⟩
  | 30, _ => ⟨_, zinc30⟩
  | 31, _ => ⟨_, zinc31⟩
  | 32, _ => ⟨_, zinc32⟩
  | 33, _ => ⟨_, zinc33⟩
  | 34, _ => ⟨_, zinc34⟩
  | 35, _ => ⟨_, zinc35⟩
  | 36, _ => ⟨_, zinc36⟩
  | 37, _ => ⟨_, zinc37⟩
  | 38, _ => ⟨_, zinc38⟩
  | 39, _ => ⟨_, zinc39⟩
  | 40, _ => ⟨_, zinc40⟩
  | 41, _ => ⟨_, zinc41⟩
  | 42, _ => ⟨_, zinc42⟩
  | 43, _ => ⟨_, zinc43⟩
  | 44, _ => ⟨_, zinc44⟩
  | 45, _ => ⟨_, zinc45⟩
  | 46, _ => ⟨_, zinc46⟩
  | 47, _ => ⟨_, zinc47⟩
  | 48, _ => ⟨_, zinc48⟩
  | 49, _ => ⟨_, zinc49⟩
  | 50, _ => ⟨_, zinc50⟩
  | 51, _ => ⟨_, zinc51⟩
  | 52, _ => ⟨_, zinc52⟩
  | 53, _ => ⟨_, zinc53⟩
  | 54, _ => ⟨_, zinc54⟩
  | 55, _ => ⟨_, zinc55⟩
  | 56, _ => ⟨_, zinc56⟩
  | 57, _ => ⟨_, zinc57⟩
  | 58, _ => ⟨_, zinc58⟩
  | 59, _ => ⟨_, zinc59⟩
  | 60, _ => ⟨_, zinc60⟩
  | 61, _ => ⟨_, zinc61⟩
  | 62, _ => ⟨_, zinc62⟩
  | 63, _ => ⟨_, zinc63⟩
  | 64, _ => ⟨_, zinc64⟩
  | 65, _ => ⟨_, zinc65⟩
  | 66, _ => ⟨_, zinc66⟩
  | 67, _ => ⟨_, zinc67⟩
  | 68, _ => ⟨_, zinc68⟩
  | 69, _ => ⟨_, zinc69⟩
  | 70, _ => ⟨_, zinc70⟩
  | 71, _ => ⟨_, zinc71⟩
  | 72, _ => ⟨_, zinc72⟩
  | 73, _ => ⟨_, zinc73⟩
  | 74, _ => ⟨_, zinc74⟩
  | 75, _ => ⟨_, zinc75⟩
  | 76, _ => ⟨_, zinc76⟩
  | 77, _ => ⟨_, zinc77⟩
  | 78, _ => ⟨_, zinc78⟩
  | 79, _ => ⟨_, zinc79⟩
  | n + 80, hv => absurd hv (by omega)


/-! ## Phases -/

theorem zcount (n : Nat) : ∀ (v : Nat) {R R'' : Tape}, v < 81 → ZAns (List.replicate ((v + n) / 81) .E) R R'' →
    ZAns (List.replicate n .E) (zb v R) (zb ((v + n) % 81) R'') := by
  induction n with
  | zero =>
    intro v R R'' hv h
    rw [(by omega : (v + 0) / 81 = 0)] at h
    cases zans_nil h
    rw [(by omega : (v + 0) % 81 = v)]
    exact .nil _
  | succ n ih =>
    intro v R R'' hv h
    rw [List.replicate_succ]
    rcases (by omega : v < 80 ∨ v = 80) with hv' | rfl
    · obtain ⟨j, hj⟩ := zinc v hv' R
      rw [(by omega : (v + (n + 1)) / 81 = (v + 1 + n) / 81)] at h
      rw [(by omega : (v + (n + 1)) % 81 = (v + 1 + n) % 81)]
      exact .cons hj (ih (v + 1) (by omega) h)
    · rw [(by omega : (80 + (n + 1)) / 81 = (0 + n) / 81 + 1), List.replicate_succ] at h
      obtain ⟨_, _, h1, h⟩ := zans_cons h
      rw [(by omega : (80 + (n + 1)) % 81 = (0 + n) % 81)]
      exact .cons (zinc80 h1) (ih 0 (by omega) h)

theorem zpassAll (m : Nat) : ∀ {R R' : Tape}, ZAns (List.replicate m .C) R R' →
    ZAns (List.replicate m .C) (zb 0 R) (zb 0 R') := by
  induction m with
  | zero => intro R R' h; cases zans_nil h; exact .nil _
  | succ m ih =>
    intro R R' h
    rw [List.replicate_succ] at h ⊢
    obtain ⟨_, _, h1, h⟩ := zans_cons h
    exact .cons (zpassC h1) (ih h)

theorem f3_le : ∀ u, u < 81 → f3 u ≤ 8 := by decide

theorem W_allC : ∀ u, u < 27 → W u = List.replicate (W u).length .C := by decide

/-- The number of visits in `E` that the second layer sends in width `N`. -/
def bE (N : Nat) : Nat := 2 * (2 * N - f (2 * N % 27))

/-- The block at the start of width `N`: what the last width counted. -/
def vst (N : Nat) : Nat := bE (N / 2) % 81

/-- What the tape behind the block sees in width `N`. -/
def sched3 (N : Nat) : List St :=
  W3 (vst N) ++ List.replicate (2 * N / 27 - f3 (vst N) + (W (2 * N % 27)).length) .C ++ List.replicate (bE N / 81) .E

theorem width3 (N : Nat) (hN : 128 ≤ N) {R R' : Tape} (h : ZAns (sched3 N) R R') :
    ZAns (sched N) (zb (vst N) R) (zb (bE N % 81) R') := by
  have hv : vst N < 81 := Nat.mod_lt _ (by decide)
  have hf := f3_le _ hv
  have hu : 2 * N % 27 < 27 := Nat.mod_lt _ (by decide)
  obtain ⟨R2, h12, h3⟩ := zans_append _ h
  obtain ⟨R1, h1, h2⟩ := zans_append _ h12
  have hC : List.replicate (2 * N / 27) St.C ++ W (2 * N % 27) =
      List.replicate (f3 (vst N)) .C ++ List.replicate (2 * N / 27 - f3 (vst N) + (W (2 * N % 27)).length) .C := by
    rw [W_allC _ hu, List.length_replicate, List.replicate_append_replicate, List.replicate_append_replicate]
    congr 1
    omega
  have h3' : ZAns (List.replicate ((0 + bE N) / 81) .E) R2 R' := by rwa [Nat.zero_add]
  have hE := zcount (bE N) 0 (by decide) h3'
  rw [Nat.zero_add] at hE
  show ZAns (List.replicate (2 * N / 27) .C ++ W (2 * N % 27) ++ List.replicate (2 * (2 * N - f (2 * N % 27))) .E) _ _
  rw [hC]
  exact zans_concat (zans_concat (zwipe _ hv h1) (zpassAll _ h2)) hE

/-! ## The machine -/

theorem vst_next (j : Nat) : bE (2 ^ (7 + j)) % 81 = vst (2 ^ (7 + (j + 1))) := by
  simp only [vst, Nat.pow_succ, ← Nat.add_assoc]
  rw [Nat.mul_div_cancel _ (by decide)]

def r7 : List Bool := bits [0,1,1,0, 0,1,1,0, 0,0,0,0, 0,1,1,0, 1,1,0,0, 0,1,0,0, 1,1,0,0, 0,1]

theorem start7 : steps 48182 (blankCfg .A) =
    some ⟨counter 7 0, app P0 (blk 0 (zb (vst (2 ^ 7)) (app r7 blank))), .A⟩ := by
  have h : steps 48182 (blankCfg .A) = some ⟨counter 7 0, app (P0 ++ (bits [1,0,0,1, 1,0,0,1, 1,0,0,1] ++ T2 ++
      (bits [0,0,0,1, 0,1,1,1, 0,0,1,1, 0,0,1,1] ++ r7))) blank, .A⟩ :=
    blank_reaches trans (c := ⟨cells 7 0, P0 ++ (bits [1,0,0,1, 1,0,0,1, 1,0,0,1] ++ T2 ++
      (bits [0,0,0,1, 0,1,1,1, 0,0,1,1, 0,0,1,1] ++ r7)), .A⟩) (by decide +kernel)
  rw [h, ← app_app, ← app_app, ← app_app]
  rfl

/-- **The third layer.** `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` never halts if the tape `R 0` behind the block (at
width 7, after 48,182 steps) answers `sched3 (2^k)` for every width `k ≥ 7`, each visit back in `B`. -/
theorem machine3_of_sched3 (R : Nat → Tape) (h0 : R 0 = app r7 blank)
    (h : ∀ j, ZAns (sched3 (2 ^ (7 + j))) (R j) (R (j + 1))) :
    ¬ Halts trans (blankCfg .A) := by
  rw [halts_iff_of_steps trans start7, ← h0]
  have hN : ∀ j, 128 ≤ 2 ^ (7 + j) := fun j => by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right 7 j); simpa using this
  have hz : ∀ j, ZAns (sched (2 ^ (7 + j))) (zb (vst (2 ^ (7 + j))) (R j)) (zb (vst (2 ^ (7 + (j + 1)))) (R (j + 1))) :=
    fun j => by rw [← vst_next]; exact width3 _ (hN j) (h j)
  have hw : ∀ j, ∃ Y, Answers .E (2 * 2 ^ (7 + j)) (blk 0 (zb (vst (2 ^ (7 + j))) (R j))) Y ∧
      Answers .F (2 * 2 ^ (7 + j)) Y (blk 0 (zb (vst (2 ^ (7 + (j + 1)))) (R (j + 1)))) :=
    fun j => width _ (by have := hN j; omega) (hz j)
  exact never_halts_P0 7 (fun j => blk 0 (zb (vst (2 ^ (7 + j))) (R j))) (fun j => (hw j).choose)
    (fun j => (hw j).choose_spec.1) (fun j => (hw j).choose_spec.2)

end Trio
