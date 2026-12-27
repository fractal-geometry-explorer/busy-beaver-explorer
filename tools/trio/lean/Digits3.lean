import Prefix3

/-!
# The second layer of the right half of `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC`

`Prefix3.lean` reduces the machine to the tape `X` behind the first twelve cells: for every width `k`, `X` has to answer
`2 * 2^k` visits in `E` and then `2 * 2^k` visits in `F`, each coming back in `C`. From width 3 on, `X` starts with a
block of four words `blk v Z`: three base-3 digits `1001 1000 1011` (`nd` of `FullBlock.lean`) showing `v < 27`, lowest
first, and a top digit `1011`. This file peels off that block, for every width and whatever tape `Z` stands behind it.
Each visit into `Z` has to come back in `B` (`AnsB`).

* `E` visits (`incE`, `incE26`): the block counts; when the digits overflow, the top digit sends one look in `C` into `Z`.
* `F` visits from `blk u` (`wipe`): within `f u ≤ 6` visits the block is wiped to `blk 0`, sending the looks `W u` (at most
  five, all in `C`) into `Z`. From `blk 0` (`passF`) each `F` visit goes on as two visits in `E`.

Every width starts with `blk 0`, so in width `k`, with `N = 2^k`, `Z` is visited by the word `sched N`:
`2N / 27` looks in `C`, then `W (2N % 27)`, then `2 (2N - f (2N % 27))` visits in `E` (`width`). So the machine never halts if
the tape `Z` behind the block answers `sched (2^k)` for every `k ≥ 3` (`machine3_of_sched`). From blank tape it reaches
width 3 after 1,998 steps with `Z = 0011 0001 0001` (`start3''`).

The visit lemmas and the tables `W`, `f` are written by `../digits3.py` from the machine's table; each is a symbolic run with `Z`
left open, checked by `rfl`.
-/

set_option maxRecDepth 20000

namespace Trio

open TM

def T2 : List Bool := bits [1,0,1,1]

/-- The block: three digits showing `v`, a top digit `1011`, then `Z`. -/
def blk (v : Nat) (Z : Tape) : Tape := nblk 3 v (app T2 Z)

/-- A visit into `Z` in state `s` that comes back in `B` after `j` steps and leaves `Z'`. -/
def AnsB (s : St) (Z Z' : Tape) (j : Nat) : Prop := ∀ L, steps j ⟨L, Z, s⟩ = some (onL L Z' .B)

/-- `Z` answers the visits of the list, in order, each back in `B`. -/
inductive ZAns : List St → Tape → Tape → Prop where
  | nil (Z) : ZAns [] Z Z
  | cons {s l Z Z1 Z2 j} : AnsB s Z Z1 j → ZAns l Z1 Z2 → ZAns (s :: l) Z Z2

theorem zans_cons {s : St} {l : List St} {Z Z' : Tape} (h : ZAns (s :: l) Z Z') :
    ∃ Z1 j, AnsB s Z Z1 j ∧ ZAns l Z1 Z' := by
  cases h with
  | cons h1 h2 => exact ⟨_, _, h1, h2⟩

theorem zans_nil {Z Z' : Tape} (h : ZAns [] Z Z') : Z' = Z := by
  cases h; rfl

theorem zans_append (l1 : List St) : ∀ {l2 : List St} {Z Z'' : Tape}, ZAns (l1 ++ l2) Z Z'' →
    ∃ Z', ZAns l1 Z Z' ∧ ZAns l2 Z' Z'' := by
  induction l1 with
  | nil => intro l2 Z Z'' h; exact ⟨Z, .nil _, h⟩
  | cons s l ih =>
    intro l2 Z Z'' h
    obtain ⟨Z1, j, h1, h⟩ := zans_cons h
    obtain ⟨Z', h2, h3⟩ := ih h
    exact ⟨Z', .cons h1 h2, h3⟩

theorem answers_append {s : St} {a b : Nat} {X Y W : Tape} (h : Answers s a X Y) (h' : Answers s b Y W) :
    Answers s (a + b) X W := by
  induction h with
  | zero => simpa using h'
  | succ h1 _ ih => rw [Nat.add_right_comm]; exact .succ h1 (ih h')

/-! ## The visit lemmas (generated) -/

theorem incE0 {Z0 : Tape}  :
    Ans .E (blk 0 Z0) (blk 1 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, blk 0 Z0, .E⟩ = some (onL L (blk 1 Z0) .C) := rfl
  exact s0

theorem incE1 {Z0 : Tape}  :
    Ans .E (blk 1 Z0) (blk 2 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, blk 1 Z0, .E⟩ = some (onL L (blk 2 Z0) .C) := rfl
  exact s0

theorem incE2 {Z0 : Tape}  :
    Ans .E (blk 2 Z0) (blk 3 Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, blk 2 Z0, .E⟩ = some (onL L (blk 3 Z0) .C) := rfl
  exact s0

theorem incE3 {Z0 : Tape}  :
    Ans .E (blk 3 Z0) (blk 4 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, blk 3 Z0, .E⟩ = some (onL L (blk 4 Z0) .C) := rfl
  exact s0

theorem incE4 {Z0 : Tape}  :
    Ans .E (blk 4 Z0) (blk 5 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, blk 4 Z0, .E⟩ = some (onL L (blk 5 Z0) .C) := rfl
  exact s0

theorem incE5 {Z0 : Tape}  :
    Ans .E (blk 5 Z0) (blk 6 Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, blk 5 Z0, .E⟩ = some (onL L (blk 6 Z0) .C) := rfl
  exact s0

theorem incE6 {Z0 : Tape}  :
    Ans .E (blk 6 Z0) (blk 7 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, blk 6 Z0, .E⟩ = some (onL L (blk 7 Z0) .C) := rfl
  exact s0

theorem incE7 {Z0 : Tape}  :
    Ans .E (blk 7 Z0) (blk 8 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, blk 7 Z0, .E⟩ = some (onL L (blk 8 Z0) .C) := rfl
  exact s0

theorem incE8 {Z0 : Tape}  :
    Ans .E (blk 8 Z0) (blk 9 Z0) (27) := by
  intro L
  have s0 : steps 27 ⟨L, blk 8 Z0, .E⟩ = some (onL L (blk 9 Z0) .C) := rfl
  exact s0

theorem incE9 {Z0 : Tape}  :
    Ans .E (blk 9 Z0) (blk 10 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, blk 9 Z0, .E⟩ = some (onL L (blk 10 Z0) .C) := rfl
  exact s0

theorem incE10 {Z0 : Tape}  :
    Ans .E (blk 10 Z0) (blk 11 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, blk 10 Z0, .E⟩ = some (onL L (blk 11 Z0) .C) := rfl
  exact s0

theorem incE11 {Z0 : Tape}  :
    Ans .E (blk 11 Z0) (blk 12 Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, blk 11 Z0, .E⟩ = some (onL L (blk 12 Z0) .C) := rfl
  exact s0

theorem incE12 {Z0 : Tape}  :
    Ans .E (blk 12 Z0) (blk 13 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, blk 12 Z0, .E⟩ = some (onL L (blk 13 Z0) .C) := rfl
  exact s0

theorem incE13 {Z0 : Tape}  :
    Ans .E (blk 13 Z0) (blk 14 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, blk 13 Z0, .E⟩ = some (onL L (blk 14 Z0) .C) := rfl
  exact s0

theorem incE14 {Z0 : Tape}  :
    Ans .E (blk 14 Z0) (blk 15 Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, blk 14 Z0, .E⟩ = some (onL L (blk 15 Z0) .C) := rfl
  exact s0

theorem incE15 {Z0 : Tape}  :
    Ans .E (blk 15 Z0) (blk 16 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, blk 15 Z0, .E⟩ = some (onL L (blk 16 Z0) .C) := rfl
  exact s0

theorem incE16 {Z0 : Tape}  :
    Ans .E (blk 16 Z0) (blk 17 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, blk 16 Z0, .E⟩ = some (onL L (blk 17 Z0) .C) := rfl
  exact s0

theorem incE17 {Z0 : Tape}  :
    Ans .E (blk 17 Z0) (blk 18 Z0) (27) := by
  intro L
  have s0 : steps 27 ⟨L, blk 17 Z0, .E⟩ = some (onL L (blk 18 Z0) .C) := rfl
  exact s0

theorem incE18 {Z0 : Tape}  :
    Ans .E (blk 18 Z0) (blk 19 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, blk 18 Z0, .E⟩ = some (onL L (blk 19 Z0) .C) := rfl
  exact s0

theorem incE19 {Z0 : Tape}  :
    Ans .E (blk 19 Z0) (blk 20 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, blk 19 Z0, .E⟩ = some (onL L (blk 20 Z0) .C) := rfl
  exact s0

theorem incE20 {Z0 : Tape}  :
    Ans .E (blk 20 Z0) (blk 21 Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, blk 20 Z0, .E⟩ = some (onL L (blk 21 Z0) .C) := rfl
  exact s0

theorem incE21 {Z0 : Tape}  :
    Ans .E (blk 21 Z0) (blk 22 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, blk 21 Z0, .E⟩ = some (onL L (blk 22 Z0) .C) := rfl
  exact s0

theorem incE22 {Z0 : Tape}  :
    Ans .E (blk 22 Z0) (blk 23 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, blk 22 Z0, .E⟩ = some (onL L (blk 23 Z0) .C) := rfl
  exact s0

theorem incE23 {Z0 : Tape}  :
    Ans .E (blk 23 Z0) (blk 24 Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, blk 23 Z0, .E⟩ = some (onL L (blk 24 Z0) .C) := rfl
  exact s0

theorem incE24 {Z0 : Tape}  :
    Ans .E (blk 24 Z0) (blk 25 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, blk 24 Z0, .E⟩ = some (onL L (blk 25 Z0) .C) := rfl
  exact s0

theorem incE25 {Z0 : Tape}  :
    Ans .E (blk 25 Z0) (blk 26 Z0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, blk 25 Z0, .E⟩ = some (onL L (blk 26 Z0) .C) := rfl
  exact s0

theorem incE26 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .C Z0 Z1 j1) :
    Ans .E (blk 26 Z0) (blk 0 Z1) (22 + j1 + 16) := by
  intro L
  have s0 : steps 22 ⟨L, blk 26 Z0, .E⟩ = some ⟨app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 16 (onL (app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L) Z1 .B) = some (onL L (blk 0 Z1) .C) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem passF {Z0 Z1 Z2 : Tape} {j1 j2 : Nat} (h1 : AnsB .E Z0 Z1 j1) (h2 : AnsB .E Z1 Z2 j2) :
    Ans .F (blk 0 Z0) (blk 0 Z2) (16 + j1 + 3 + j2 + 16) := by
  intro L
  have s0 : steps 16 ⟨L, blk 0 Z0, .F⟩ = some ⟨app (bits [0,0,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L, Z0, .E⟩ := rfl
  have s1 : steps 3 (onL (app (bits [0,0,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L) Z1 .B) = some ⟨app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L, Z1, .E⟩ := rfl
  have s2 : steps 16 (onL (app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L) Z2 .B) = some (onL L (blk 0 Z2) .C) := rfl
  exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (s0) (h1 _)) s1) (h2 _)) s2

theorem wipe1_0 {Z0 : Tape}  :
    Ans .F (blk 1 Z0) (app (bits [1,0,0,0,0,0,0,1,1,0,0,1,1,0,1,1]) Z0) (9) := by
  intro L
  have s0 : steps 9 ⟨L, blk 1 Z0, .F⟩ = some (onL L (app (bits [1,0,0,0,0,0,0,1,1,0,0,1,1,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe1_1 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,0,0,0,0,1,1,0,0,1,1,0,1,1]) Z0) (blk 0 Z0) (9) := by
  intro L
  have s0 : steps 9 ⟨L, app (bits [1,0,0,0,0,0,0,1,1,0,0,1,1,0,1,1]) Z0, .F⟩ = some (onL L (blk 0 Z0) .C) := rfl
  exact s0

theorem wipe2_0 {Z0 : Tape}  :
    Ans .F (blk 2 Z0) (blk 12 Z0) (51) := by
  intro L
  have s0 : steps 51 ⟨L, blk 2 Z0, .F⟩ = some (onL L (blk 12 Z0) .C) := rfl
  exact s0

theorem wipe2_1 {Z0 : Tape}  :
    Ans .F (blk 12 Z0) (app (bits [1,0,0,1,1,0,0,0,0,0,0,0,1,0,1,1]) Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, blk 12 Z0, .F⟩ = some (onL L (app (bits [1,0,0,1,1,0,0,0,0,0,0,0,1,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe2_2 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,1,1,0,0,0,0,0,0,0,1,0,1,1]) Z0) (blk 9 Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, app (bits [1,0,0,1,1,0,0,0,0,0,0,0,1,0,1,1]) Z0, .F⟩ = some (onL L (blk 9 Z0) .C) := rfl
  exact s0

theorem wipe2_3 {Z0 : Tape}  :
    Ans .F (blk 9 Z0) (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, blk 9 Z0, .F⟩ = some (onL L (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe2_4 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) (blk 0 Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0, .F⟩ = some (onL L (blk 0 Z0) .C) := rfl
  exact s0

theorem wipe3_0 {Z0 : Tape}  :
    Ans .F (blk 3 Z0) (app (bits [1,0,0,1,1,0,0,0,0,0,0,1,1,0,1,1]) Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, blk 3 Z0, .F⟩ = some (onL L (app (bits [1,0,0,1,1,0,0,0,0,0,0,1,1,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe3_1 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,1,1,0,0,0,0,0,0,1,1,0,1,1]) Z0) (blk 0 Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, app (bits [1,0,0,1,1,0,0,0,0,0,0,1,1,0,1,1]) Z0, .F⟩ = some (onL L (blk 0 Z0) .C) := rfl
  exact s0

theorem wipe4_0 {Z0 : Tape}  :
    Ans .F (blk 4 Z0) (app (bits [1,0,0,0,0,0,0,0,1,0,0,1,1,0,1,1]) Z0) (9) := by
  intro L
  have s0 : steps 9 ⟨L, blk 4 Z0, .F⟩ = some (onL L (app (bits [1,0,0,0,0,0,0,0,1,0,0,1,1,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe4_1 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,0,0,0,0,0,1,0,0,1,1,0,1,1]) Z0) (blk 3 Z0) (9) := by
  intro L
  have s0 : steps 9 ⟨L, app (bits [1,0,0,0,0,0,0,0,1,0,0,1,1,0,1,1]) Z0, .F⟩ = some (onL L (blk 3 Z0) .C) := rfl
  exact s0

theorem wipe4_2 {Z0 : Tape}  :
    Ans .F (blk 3 Z0) (app (bits [1,0,0,1,1,0,0,0,0,0,0,1,1,0,1,1]) Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, blk 3 Z0, .F⟩ = some (onL L (app (bits [1,0,0,1,1,0,0,0,0,0,0,1,1,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe4_3 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,1,1,0,0,0,0,0,0,1,1,0,1,1]) Z0) (blk 0 Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, app (bits [1,0,0,1,1,0,0,0,0,0,0,1,1,0,1,1]) Z0, .F⟩ = some (onL L (blk 0 Z0) .C) := rfl
  exact s0

theorem wipe5_0 {Z0 : Tape}  :
    Ans .F (blk 5 Z0) (blk 15 Z0) (51) := by
  intro L
  have s0 : steps 51 ⟨L, blk 5 Z0, .F⟩ = some (onL L (blk 15 Z0) .C) := rfl
  exact s0

theorem wipe5_1 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .C Z0 Z1 j1) :
    Ans .F (blk 15 Z0) (blk 18 Z1) (26 + j1 + 34) := by
  intro L
  have s0 : steps 26 ⟨L, blk 15 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,1,1,1,0,1,0,1,0,1,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 34 (onL (app (bits [0,1,1,0,1,1,1,0,1,0,1,0,1,1,1,0]) L) Z1 .B) = some (onL L (blk 18 Z1) .C) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem wipe5_2 {Z0 Z1 Z2 Z3 Z4 : Tape} {j1 j2 j3 j4 : Nat} (h1 : AnsB .C Z0 Z1 j1) (h2 : AnsB .C Z1 Z2 j2) (h3 : AnsB .C Z2 Z3 j3) (h4 : AnsB .C Z3 Z4 j4) :
    Ans .F (blk 18 Z0) (blk 0 Z4) (16 + j1 + 9 + j2 + 11 + j3 + 9 + j4 + 16) := by
  intro L
  have s0 : steps 16 ⟨L, blk 18 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,0,0,1,0,1,1,1,0,1,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 9 (onL (app (bits [0,1,1,0,0,0,1,0,1,1,1,0,1,1,1,0]) L) Z1 .B) = some ⟨app (bits [0,1,1,0,1,0,1,0,1,1,1,0,1,1,1,0]) L, Z1, .C⟩ := rfl
  have s2 : steps 11 (onL (app (bits [0,1,1,0,1,0,1,0,1,1,1,0,1,1,1,0]) L) Z2 .B) = some ⟨app (bits [0,1,1,0,0,1,1,0,1,1,1,0,1,1,1,0]) L, Z2, .C⟩ := rfl
  have s3 : steps 9 (onL (app (bits [0,1,1,0,0,1,1,0,1,1,1,0,1,1,1,0]) L) Z3 .B) = some ⟨app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L, Z3, .C⟩ := rfl
  have s4 : steps 16 (onL (app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L) Z4 .B) = some (onL L (blk 0 Z4) .C) := rfl
  exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (s0) (h1 _)) s1) (h2 _)) s2) (h3 _)) s3) (h4 _)) s4

theorem wipe6_0 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .C Z0 Z1 j1) :
    Ans .F (blk 6 Z0) (blk 9 Z1) (36 + j1 + 24) := by
  intro L
  have s0 : steps 36 ⟨L, blk 6 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,1,1,1,0,0,1,1,0,1,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 24 (onL (app (bits [0,1,1,0,1,1,1,0,0,1,1,0,1,1,1,0]) L) Z1 .B) = some (onL L (blk 9 Z1) .C) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem wipe6_1 {Z0 : Tape}  :
    Ans .F (blk 9 Z0) (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, blk 9 Z0, .F⟩ = some (onL L (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe6_2 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) (blk 0 Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0, .F⟩ = some (onL L (blk 0 Z0) .C) := rfl
  exact s0

theorem wipe7_0 {Z0 : Tape}  :
    Ans .F (blk 7 Z0) (app (bits [1,0,0,0,0,0,1,1,1,0,0,1,1,0,1,1]) Z0) (9) := by
  intro L
  have s0 : steps 9 ⟨L, blk 7 Z0, .F⟩ = some (onL L (app (bits [1,0,0,0,0,0,1,1,1,0,0,1,1,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe7_1 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,0,0,0,1,1,1,0,0,1,1,0,1,1]) Z0) (blk 6 Z0) (9) := by
  intro L
  have s0 : steps 9 ⟨L, app (bits [1,0,0,0,0,0,1,1,1,0,0,1,1,0,1,1]) Z0, .F⟩ = some (onL L (blk 6 Z0) .C) := rfl
  exact s0

theorem wipe7_2 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .C Z0 Z1 j1) :
    Ans .F (blk 6 Z0) (blk 9 Z1) (36 + j1 + 24) := by
  intro L
  have s0 : steps 36 ⟨L, blk 6 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,1,1,1,0,0,1,1,0,1,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 24 (onL (app (bits [0,1,1,0,1,1,1,0,0,1,1,0,1,1,1,0]) L) Z1 .B) = some (onL L (blk 9 Z1) .C) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem wipe7_3 {Z0 : Tape}  :
    Ans .F (blk 9 Z0) (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, blk 9 Z0, .F⟩ = some (onL L (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe7_4 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) (blk 0 Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0, .F⟩ = some (onL L (blk 0 Z0) .C) := rfl
  exact s0

theorem wipe8_0 {Z0 : Tape}  :
    Ans .F (blk 8 Z0) (blk 18 Z0) (61) := by
  intro L
  have s0 : steps 61 ⟨L, blk 8 Z0, .F⟩ = some (onL L (blk 18 Z0) .C) := rfl
  exact s0

theorem wipe8_1 {Z0 Z1 Z2 Z3 Z4 : Tape} {j1 j2 j3 j4 : Nat} (h1 : AnsB .C Z0 Z1 j1) (h2 : AnsB .C Z1 Z2 j2) (h3 : AnsB .C Z2 Z3 j3) (h4 : AnsB .C Z3 Z4 j4) :
    Ans .F (blk 18 Z0) (blk 0 Z4) (16 + j1 + 9 + j2 + 11 + j3 + 9 + j4 + 16) := by
  intro L
  have s0 : steps 16 ⟨L, blk 18 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,0,0,1,0,1,1,1,0,1,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 9 (onL (app (bits [0,1,1,0,0,0,1,0,1,1,1,0,1,1,1,0]) L) Z1 .B) = some ⟨app (bits [0,1,1,0,1,0,1,0,1,1,1,0,1,1,1,0]) L, Z1, .C⟩ := rfl
  have s2 : steps 11 (onL (app (bits [0,1,1,0,1,0,1,0,1,1,1,0,1,1,1,0]) L) Z2 .B) = some ⟨app (bits [0,1,1,0,0,1,1,0,1,1,1,0,1,1,1,0]) L, Z2, .C⟩ := rfl
  have s3 : steps 9 (onL (app (bits [0,1,1,0,0,1,1,0,1,1,1,0,1,1,1,0]) L) Z3 .B) = some ⟨app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L, Z3, .C⟩ := rfl
  have s4 : steps 16 (onL (app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L) Z4 .B) = some (onL L (blk 0 Z4) .C) := rfl
  exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (s0) (h1 _)) s1) (h2 _)) s2) (h3 _)) s3) (h4 _)) s4

theorem wipe9_0 {Z0 : Tape}  :
    Ans .F (blk 9 Z0) (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, blk 9 Z0, .F⟩ = some (onL L (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe9_1 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) (blk 0 Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0, .F⟩ = some (onL L (blk 0 Z0) .C) := rfl
  exact s0

theorem wipe10_0 {Z0 : Tape}  :
    Ans .F (blk 10 Z0) (app (bits [1,0,0,0,0,0,0,1,1,0,0,0,1,0,1,1]) Z0) (9) := by
  intro L
  have s0 : steps 9 ⟨L, blk 10 Z0, .F⟩ = some (onL L (app (bits [1,0,0,0,0,0,0,1,1,0,0,0,1,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe10_1 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,0,0,0,0,1,1,0,0,0,1,0,1,1]) Z0) (blk 9 Z0) (9) := by
  intro L
  have s0 : steps 9 ⟨L, app (bits [1,0,0,0,0,0,0,1,1,0,0,0,1,0,1,1]) Z0, .F⟩ = some (onL L (blk 9 Z0) .C) := rfl
  exact s0

theorem wipe10_2 {Z0 : Tape}  :
    Ans .F (blk 9 Z0) (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, blk 9 Z0, .F⟩ = some (onL L (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe10_3 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) (blk 0 Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0, .F⟩ = some (onL L (blk 0 Z0) .C) := rfl
  exact s0

theorem wipe11_0 {Z0 : Tape}  :
    Ans .F (blk 11 Z0) (blk 21 Z0) (51) := by
  intro L
  have s0 : steps 51 ⟨L, blk 11 Z0, .F⟩ = some (onL L (blk 21 Z0) .C) := rfl
  exact s0

theorem wipe11_1 {Z0 : Tape}  :
    Ans .F (blk 21 Z0) (app (bits [1,0,0,1,1,0,0,0,0,0,1,1,1,0,1,1]) Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, blk 21 Z0, .F⟩ = some (onL L (app (bits [1,0,0,1,1,0,0,0,0,0,1,1,1,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe11_2 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,1,1,0,0,0,0,0,1,1,1,0,1,1]) Z0) (blk 18 Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, app (bits [1,0,0,1,1,0,0,0,0,0,1,1,1,0,1,1]) Z0, .F⟩ = some (onL L (blk 18 Z0) .C) := rfl
  exact s0

theorem wipe11_3 {Z0 Z1 Z2 Z3 Z4 : Tape} {j1 j2 j3 j4 : Nat} (h1 : AnsB .C Z0 Z1 j1) (h2 : AnsB .C Z1 Z2 j2) (h3 : AnsB .C Z2 Z3 j3) (h4 : AnsB .C Z3 Z4 j4) :
    Ans .F (blk 18 Z0) (blk 0 Z4) (16 + j1 + 9 + j2 + 11 + j3 + 9 + j4 + 16) := by
  intro L
  have s0 : steps 16 ⟨L, blk 18 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,0,0,1,0,1,1,1,0,1,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 9 (onL (app (bits [0,1,1,0,0,0,1,0,1,1,1,0,1,1,1,0]) L) Z1 .B) = some ⟨app (bits [0,1,1,0,1,0,1,0,1,1,1,0,1,1,1,0]) L, Z1, .C⟩ := rfl
  have s2 : steps 11 (onL (app (bits [0,1,1,0,1,0,1,0,1,1,1,0,1,1,1,0]) L) Z2 .B) = some ⟨app (bits [0,1,1,0,0,1,1,0,1,1,1,0,1,1,1,0]) L, Z2, .C⟩ := rfl
  have s3 : steps 9 (onL (app (bits [0,1,1,0,0,1,1,0,1,1,1,0,1,1,1,0]) L) Z3 .B) = some ⟨app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L, Z3, .C⟩ := rfl
  have s4 : steps 16 (onL (app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L) Z4 .B) = some (onL L (blk 0 Z4) .C) := rfl
  exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (s0) (h1 _)) s1) (h2 _)) s2) (h3 _)) s3) (h4 _)) s4

theorem wipe12_0 {Z0 : Tape}  :
    Ans .F (blk 12 Z0) (app (bits [1,0,0,1,1,0,0,0,0,0,0,0,1,0,1,1]) Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, blk 12 Z0, .F⟩ = some (onL L (app (bits [1,0,0,1,1,0,0,0,0,0,0,0,1,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe12_1 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,1,1,0,0,0,0,0,0,0,1,0,1,1]) Z0) (blk 9 Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, app (bits [1,0,0,1,1,0,0,0,0,0,0,0,1,0,1,1]) Z0, .F⟩ = some (onL L (blk 9 Z0) .C) := rfl
  exact s0

theorem wipe12_2 {Z0 : Tape}  :
    Ans .F (blk 9 Z0) (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, blk 9 Z0, .F⟩ = some (onL L (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe12_3 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) (blk 0 Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0, .F⟩ = some (onL L (blk 0 Z0) .C) := rfl
  exact s0

theorem wipe13_0 {Z0 : Tape}  :
    Ans .F (blk 13 Z0) (app (bits [1,0,0,0,0,0,0,0,1,0,0,0,1,0,1,1]) Z0) (9) := by
  intro L
  have s0 : steps 9 ⟨L, blk 13 Z0, .F⟩ = some (onL L (app (bits [1,0,0,0,0,0,0,0,1,0,0,0,1,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe13_1 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,0,0,0,0,0,1,0,0,0,1,0,1,1]) Z0) (blk 12 Z0) (9) := by
  intro L
  have s0 : steps 9 ⟨L, app (bits [1,0,0,0,0,0,0,0,1,0,0,0,1,0,1,1]) Z0, .F⟩ = some (onL L (blk 12 Z0) .C) := rfl
  exact s0

theorem wipe13_2 {Z0 : Tape}  :
    Ans .F (blk 12 Z0) (app (bits [1,0,0,1,1,0,0,0,0,0,0,0,1,0,1,1]) Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, blk 12 Z0, .F⟩ = some (onL L (app (bits [1,0,0,1,1,0,0,0,0,0,0,0,1,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe13_3 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,1,1,0,0,0,0,0,0,0,1,0,1,1]) Z0) (blk 9 Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, app (bits [1,0,0,1,1,0,0,0,0,0,0,0,1,0,1,1]) Z0, .F⟩ = some (onL L (blk 9 Z0) .C) := rfl
  exact s0

theorem wipe13_4 {Z0 : Tape}  :
    Ans .F (blk 9 Z0) (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, blk 9 Z0, .F⟩ = some (onL L (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe13_5 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) (blk 0 Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0, .F⟩ = some (onL L (blk 0 Z0) .C) := rfl
  exact s0

theorem wipe14_0 {Z0 : Tape}  :
    Ans .F (blk 14 Z0) (blk 24 Z0) (51) := by
  intro L
  have s0 : steps 51 ⟨L, blk 14 Z0, .F⟩ = some (onL L (blk 24 Z0) .C) := rfl
  exact s0

theorem wipe14_1 {Z0 Z1 Z2 : Tape} {j1 j2 : Nat} (h1 : AnsB .C Z0 Z1 j1) (h2 : AnsB .C Z1 Z2 j2) :
    Ans .F (blk 24 Z0) (blk 0 Z2) (18 + j1 + 37 + j2 + 16) := by
  intro L
  have s0 : steps 18 ⟨L, blk 24 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,1,1,1,0,0,0,1,0,1,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 37 (onL (app (bits [0,1,1,0,1,1,1,0,0,0,1,0,1,1,1,0]) L) Z1 .B) = some ⟨app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L, Z1, .C⟩ := rfl
  have s2 : steps 16 (onL (app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L) Z2 .B) = some (onL L (blk 0 Z2) .C) := rfl
  exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (s0) (h1 _)) s1) (h2 _)) s2

theorem wipe15_0 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .C Z0 Z1 j1) :
    Ans .F (blk 15 Z0) (blk 18 Z1) (26 + j1 + 34) := by
  intro L
  have s0 : steps 26 ⟨L, blk 15 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,1,1,1,0,1,0,1,0,1,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 34 (onL (app (bits [0,1,1,0,1,1,1,0,1,0,1,0,1,1,1,0]) L) Z1 .B) = some (onL L (blk 18 Z1) .C) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem wipe15_1 {Z0 Z1 Z2 Z3 Z4 : Tape} {j1 j2 j3 j4 : Nat} (h1 : AnsB .C Z0 Z1 j1) (h2 : AnsB .C Z1 Z2 j2) (h3 : AnsB .C Z2 Z3 j3) (h4 : AnsB .C Z3 Z4 j4) :
    Ans .F (blk 18 Z0) (blk 0 Z4) (16 + j1 + 9 + j2 + 11 + j3 + 9 + j4 + 16) := by
  intro L
  have s0 : steps 16 ⟨L, blk 18 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,0,0,1,0,1,1,1,0,1,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 9 (onL (app (bits [0,1,1,0,0,0,1,0,1,1,1,0,1,1,1,0]) L) Z1 .B) = some ⟨app (bits [0,1,1,0,1,0,1,0,1,1,1,0,1,1,1,0]) L, Z1, .C⟩ := rfl
  have s2 : steps 11 (onL (app (bits [0,1,1,0,1,0,1,0,1,1,1,0,1,1,1,0]) L) Z2 .B) = some ⟨app (bits [0,1,1,0,0,1,1,0,1,1,1,0,1,1,1,0]) L, Z2, .C⟩ := rfl
  have s3 : steps 9 (onL (app (bits [0,1,1,0,0,1,1,0,1,1,1,0,1,1,1,0]) L) Z3 .B) = some ⟨app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L, Z3, .C⟩ := rfl
  have s4 : steps 16 (onL (app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L) Z4 .B) = some (onL L (blk 0 Z4) .C) := rfl
  exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (s0) (h1 _)) s1) (h2 _)) s2) (h3 _)) s3) (h4 _)) s4

theorem wipe16_0 {Z0 : Tape}  :
    Ans .F (blk 16 Z0) (app (bits [1,0,0,0,0,0,1,1,1,0,0,0,1,0,1,1]) Z0) (9) := by
  intro L
  have s0 : steps 9 ⟨L, blk 16 Z0, .F⟩ = some (onL L (app (bits [1,0,0,0,0,0,1,1,1,0,0,0,1,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe16_1 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,0,0,0,1,1,1,0,0,0,1,0,1,1]) Z0) (blk 15 Z0) (9) := by
  intro L
  have s0 : steps 9 ⟨L, app (bits [1,0,0,0,0,0,1,1,1,0,0,0,1,0,1,1]) Z0, .F⟩ = some (onL L (blk 15 Z0) .C) := rfl
  exact s0

theorem wipe16_2 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .C Z0 Z1 j1) :
    Ans .F (blk 15 Z0) (blk 18 Z1) (26 + j1 + 34) := by
  intro L
  have s0 : steps 26 ⟨L, blk 15 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,1,1,1,0,1,0,1,0,1,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 34 (onL (app (bits [0,1,1,0,1,1,1,0,1,0,1,0,1,1,1,0]) L) Z1 .B) = some (onL L (blk 18 Z1) .C) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem wipe16_3 {Z0 Z1 Z2 Z3 Z4 : Tape} {j1 j2 j3 j4 : Nat} (h1 : AnsB .C Z0 Z1 j1) (h2 : AnsB .C Z1 Z2 j2) (h3 : AnsB .C Z2 Z3 j3) (h4 : AnsB .C Z3 Z4 j4) :
    Ans .F (blk 18 Z0) (blk 0 Z4) (16 + j1 + 9 + j2 + 11 + j3 + 9 + j4 + 16) := by
  intro L
  have s0 : steps 16 ⟨L, blk 18 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,0,0,1,0,1,1,1,0,1,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 9 (onL (app (bits [0,1,1,0,0,0,1,0,1,1,1,0,1,1,1,0]) L) Z1 .B) = some ⟨app (bits [0,1,1,0,1,0,1,0,1,1,1,0,1,1,1,0]) L, Z1, .C⟩ := rfl
  have s2 : steps 11 (onL (app (bits [0,1,1,0,1,0,1,0,1,1,1,0,1,1,1,0]) L) Z2 .B) = some ⟨app (bits [0,1,1,0,0,1,1,0,1,1,1,0,1,1,1,0]) L, Z2, .C⟩ := rfl
  have s3 : steps 9 (onL (app (bits [0,1,1,0,0,1,1,0,1,1,1,0,1,1,1,0]) L) Z3 .B) = some ⟨app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L, Z3, .C⟩ := rfl
  have s4 : steps 16 (onL (app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L) Z4 .B) = some (onL L (blk 0 Z4) .C) := rfl
  exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (s0) (h1 _)) s1) (h2 _)) s2) (h3 _)) s3) (h4 _)) s4

theorem wipe17_0 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .C Z0 Z1 j1) :
    Ans .F (blk 17 Z0) (blk 0 Z1) (56 + j1 + 16) := by
  intro L
  have s0 : steps 56 ⟨L, blk 17 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 16 (onL (app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L) Z1 .B) = some (onL L (blk 0 Z1) .C) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem wipe18_0 {Z0 Z1 Z2 Z3 Z4 : Tape} {j1 j2 j3 j4 : Nat} (h1 : AnsB .C Z0 Z1 j1) (h2 : AnsB .C Z1 Z2 j2) (h3 : AnsB .C Z2 Z3 j3) (h4 : AnsB .C Z3 Z4 j4) :
    Ans .F (blk 18 Z0) (blk 0 Z4) (16 + j1 + 9 + j2 + 11 + j3 + 9 + j4 + 16) := by
  intro L
  have s0 : steps 16 ⟨L, blk 18 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,0,0,1,0,1,1,1,0,1,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 9 (onL (app (bits [0,1,1,0,0,0,1,0,1,1,1,0,1,1,1,0]) L) Z1 .B) = some ⟨app (bits [0,1,1,0,1,0,1,0,1,1,1,0,1,1,1,0]) L, Z1, .C⟩ := rfl
  have s2 : steps 11 (onL (app (bits [0,1,1,0,1,0,1,0,1,1,1,0,1,1,1,0]) L) Z2 .B) = some ⟨app (bits [0,1,1,0,0,1,1,0,1,1,1,0,1,1,1,0]) L, Z2, .C⟩ := rfl
  have s3 : steps 9 (onL (app (bits [0,1,1,0,0,1,1,0,1,1,1,0,1,1,1,0]) L) Z3 .B) = some ⟨app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L, Z3, .C⟩ := rfl
  have s4 : steps 16 (onL (app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L) Z4 .B) = some (onL L (blk 0 Z4) .C) := rfl
  exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (s0) (h1 _)) s1) (h2 _)) s2) (h3 _)) s3) (h4 _)) s4

theorem wipe19_0 {Z0 : Tape}  :
    Ans .F (blk 19 Z0) (app (bits [1,0,0,0,0,0,0,1,1,0,1,1,1,0,1,1]) Z0) (9) := by
  intro L
  have s0 : steps 9 ⟨L, blk 19 Z0, .F⟩ = some (onL L (app (bits [1,0,0,0,0,0,0,1,1,0,1,1,1,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe19_1 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,0,0,0,0,1,1,0,1,1,1,0,1,1]) Z0) (blk 18 Z0) (9) := by
  intro L
  have s0 : steps 9 ⟨L, app (bits [1,0,0,0,0,0,0,1,1,0,1,1,1,0,1,1]) Z0, .F⟩ = some (onL L (blk 18 Z0) .C) := rfl
  exact s0

theorem wipe19_2 {Z0 Z1 Z2 Z3 Z4 : Tape} {j1 j2 j3 j4 : Nat} (h1 : AnsB .C Z0 Z1 j1) (h2 : AnsB .C Z1 Z2 j2) (h3 : AnsB .C Z2 Z3 j3) (h4 : AnsB .C Z3 Z4 j4) :
    Ans .F (blk 18 Z0) (blk 0 Z4) (16 + j1 + 9 + j2 + 11 + j3 + 9 + j4 + 16) := by
  intro L
  have s0 : steps 16 ⟨L, blk 18 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,0,0,1,0,1,1,1,0,1,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 9 (onL (app (bits [0,1,1,0,0,0,1,0,1,1,1,0,1,1,1,0]) L) Z1 .B) = some ⟨app (bits [0,1,1,0,1,0,1,0,1,1,1,0,1,1,1,0]) L, Z1, .C⟩ := rfl
  have s2 : steps 11 (onL (app (bits [0,1,1,0,1,0,1,0,1,1,1,0,1,1,1,0]) L) Z2 .B) = some ⟨app (bits [0,1,1,0,0,1,1,0,1,1,1,0,1,1,1,0]) L, Z2, .C⟩ := rfl
  have s3 : steps 9 (onL (app (bits [0,1,1,0,0,1,1,0,1,1,1,0,1,1,1,0]) L) Z3 .B) = some ⟨app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L, Z3, .C⟩ := rfl
  have s4 : steps 16 (onL (app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L) Z4 .B) = some (onL L (blk 0 Z4) .C) := rfl
  exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (s0) (h1 _)) s1) (h2 _)) s2) (h3 _)) s3) (h4 _)) s4

theorem wipe20_0 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .C Z0 Z1 j1) :
    Ans .F (blk 20 Z0) (blk 3 Z1) (38 + j1 + 24) := by
  intro L
  have s0 : steps 38 ⟨L, blk 20 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,1,1,1,0,1,1,1,0,0,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 24 (onL (app (bits [0,1,1,0,1,1,1,0,1,1,1,0,0,1,1,0]) L) Z1 .B) = some (onL L (blk 3 Z1) .C) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem wipe20_1 {Z0 : Tape}  :
    Ans .F (blk 3 Z0) (app (bits [1,0,0,1,1,0,0,0,0,0,0,1,1,0,1,1]) Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, blk 3 Z0, .F⟩ = some (onL L (app (bits [1,0,0,1,1,0,0,0,0,0,0,1,1,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe20_2 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,1,1,0,0,0,0,0,0,1,1,0,1,1]) Z0) (blk 0 Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, app (bits [1,0,0,1,1,0,0,0,0,0,0,1,1,0,1,1]) Z0, .F⟩ = some (onL L (blk 0 Z0) .C) := rfl
  exact s0

theorem wipe21_0 {Z0 : Tape}  :
    Ans .F (blk 21 Z0) (app (bits [1,0,0,1,1,0,0,0,0,0,1,1,1,0,1,1]) Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, blk 21 Z0, .F⟩ = some (onL L (app (bits [1,0,0,1,1,0,0,0,0,0,1,1,1,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe21_1 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,1,1,0,0,0,0,0,1,1,1,0,1,1]) Z0) (blk 18 Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, app (bits [1,0,0,1,1,0,0,0,0,0,1,1,1,0,1,1]) Z0, .F⟩ = some (onL L (blk 18 Z0) .C) := rfl
  exact s0

theorem wipe21_2 {Z0 Z1 Z2 Z3 Z4 : Tape} {j1 j2 j3 j4 : Nat} (h1 : AnsB .C Z0 Z1 j1) (h2 : AnsB .C Z1 Z2 j2) (h3 : AnsB .C Z2 Z3 j3) (h4 : AnsB .C Z3 Z4 j4) :
    Ans .F (blk 18 Z0) (blk 0 Z4) (16 + j1 + 9 + j2 + 11 + j3 + 9 + j4 + 16) := by
  intro L
  have s0 : steps 16 ⟨L, blk 18 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,0,0,1,0,1,1,1,0,1,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 9 (onL (app (bits [0,1,1,0,0,0,1,0,1,1,1,0,1,1,1,0]) L) Z1 .B) = some ⟨app (bits [0,1,1,0,1,0,1,0,1,1,1,0,1,1,1,0]) L, Z1, .C⟩ := rfl
  have s2 : steps 11 (onL (app (bits [0,1,1,0,1,0,1,0,1,1,1,0,1,1,1,0]) L) Z2 .B) = some ⟨app (bits [0,1,1,0,0,1,1,0,1,1,1,0,1,1,1,0]) L, Z2, .C⟩ := rfl
  have s3 : steps 9 (onL (app (bits [0,1,1,0,0,1,1,0,1,1,1,0,1,1,1,0]) L) Z3 .B) = some ⟨app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L, Z3, .C⟩ := rfl
  have s4 : steps 16 (onL (app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L) Z4 .B) = some (onL L (blk 0 Z4) .C) := rfl
  exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (s0) (h1 _)) s1) (h2 _)) s2) (h3 _)) s3) (h4 _)) s4

theorem wipe22_0 {Z0 : Tape}  :
    Ans .F (blk 22 Z0) (app (bits [1,0,0,0,0,0,0,0,1,0,1,1,1,0,1,1]) Z0) (9) := by
  intro L
  have s0 : steps 9 ⟨L, blk 22 Z0, .F⟩ = some (onL L (app (bits [1,0,0,0,0,0,0,0,1,0,1,1,1,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe22_1 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,0,0,0,0,0,1,0,1,1,1,0,1,1]) Z0) (blk 21 Z0) (9) := by
  intro L
  have s0 : steps 9 ⟨L, app (bits [1,0,0,0,0,0,0,0,1,0,1,1,1,0,1,1]) Z0, .F⟩ = some (onL L (blk 21 Z0) .C) := rfl
  exact s0

theorem wipe22_2 {Z0 : Tape}  :
    Ans .F (blk 21 Z0) (app (bits [1,0,0,1,1,0,0,0,0,0,1,1,1,0,1,1]) Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, blk 21 Z0, .F⟩ = some (onL L (app (bits [1,0,0,1,1,0,0,0,0,0,1,1,1,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe22_3 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,1,1,0,0,0,0,0,1,1,1,0,1,1]) Z0) (blk 18 Z0) (17) := by
  intro L
  have s0 : steps 17 ⟨L, app (bits [1,0,0,1,1,0,0,0,0,0,1,1,1,0,1,1]) Z0, .F⟩ = some (onL L (blk 18 Z0) .C) := rfl
  exact s0

theorem wipe22_4 {Z0 Z1 Z2 Z3 Z4 : Tape} {j1 j2 j3 j4 : Nat} (h1 : AnsB .C Z0 Z1 j1) (h2 : AnsB .C Z1 Z2 j2) (h3 : AnsB .C Z2 Z3 j3) (h4 : AnsB .C Z3 Z4 j4) :
    Ans .F (blk 18 Z0) (blk 0 Z4) (16 + j1 + 9 + j2 + 11 + j3 + 9 + j4 + 16) := by
  intro L
  have s0 : steps 16 ⟨L, blk 18 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,0,0,1,0,1,1,1,0,1,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 9 (onL (app (bits [0,1,1,0,0,0,1,0,1,1,1,0,1,1,1,0]) L) Z1 .B) = some ⟨app (bits [0,1,1,0,1,0,1,0,1,1,1,0,1,1,1,0]) L, Z1, .C⟩ := rfl
  have s2 : steps 11 (onL (app (bits [0,1,1,0,1,0,1,0,1,1,1,0,1,1,1,0]) L) Z2 .B) = some ⟨app (bits [0,1,1,0,0,1,1,0,1,1,1,0,1,1,1,0]) L, Z2, .C⟩ := rfl
  have s3 : steps 9 (onL (app (bits [0,1,1,0,0,1,1,0,1,1,1,0,1,1,1,0]) L) Z3 .B) = some ⟨app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L, Z3, .C⟩ := rfl
  have s4 : steps 16 (onL (app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L) Z4 .B) = some (onL L (blk 0 Z4) .C) := rfl
  exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (s0) (h1 _)) s1) (h2 _)) s2) (h3 _)) s3) (h4 _)) s4

theorem wipe23_0 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .C Z0 Z1 j1) :
    Ans .F (blk 23 Z0) (blk 6 Z1) (28 + j1 + 34) := by
  intro L
  have s0 : steps 28 ⟨L, blk 23 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,0,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 34 (onL (app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,0,1,0]) L) Z1 .B) = some (onL L (blk 6 Z1) .C) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem wipe23_1 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .C Z0 Z1 j1) :
    Ans .F (blk 6 Z0) (blk 9 Z1) (36 + j1 + 24) := by
  intro L
  have s0 : steps 36 ⟨L, blk 6 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,1,1,1,0,0,1,1,0,1,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 24 (onL (app (bits [0,1,1,0,1,1,1,0,0,1,1,0,1,1,1,0]) L) Z1 .B) = some (onL L (blk 9 Z1) .C) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem wipe23_2 {Z0 : Tape}  :
    Ans .F (blk 9 Z0) (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, blk 9 Z0, .F⟩ = some (onL L (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe23_3 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) (blk 0 Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0, .F⟩ = some (onL L (blk 0 Z0) .C) := rfl
  exact s0

theorem wipe24_0 {Z0 Z1 Z2 : Tape} {j1 j2 : Nat} (h1 : AnsB .C Z0 Z1 j1) (h2 : AnsB .C Z1 Z2 j2) :
    Ans .F (blk 24 Z0) (blk 0 Z2) (18 + j1 + 37 + j2 + 16) := by
  intro L
  have s0 : steps 18 ⟨L, blk 24 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,1,1,1,0,0,0,1,0,1,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 37 (onL (app (bits [0,1,1,0,1,1,1,0,0,0,1,0,1,1,1,0]) L) Z1 .B) = some ⟨app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L, Z1, .C⟩ := rfl
  have s2 : steps 16 (onL (app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L) Z2 .B) = some (onL L (blk 0 Z2) .C) := rfl
  exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (s0) (h1 _)) s1) (h2 _)) s2

theorem wipe25_0 {Z0 : Tape}  :
    Ans .F (blk 25 Z0) (app (bits [1,0,0,0,0,0,1,1,1,0,1,1,1,0,1,1]) Z0) (9) := by
  intro L
  have s0 : steps 9 ⟨L, blk 25 Z0, .F⟩ = some (onL L (app (bits [1,0,0,0,0,0,1,1,1,0,1,1,1,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe25_1 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,0,0,0,1,1,1,0,1,1,1,0,1,1]) Z0) (blk 24 Z0) (9) := by
  intro L
  have s0 : steps 9 ⟨L, app (bits [1,0,0,0,0,0,1,1,1,0,1,1,1,0,1,1]) Z0, .F⟩ = some (onL L (blk 24 Z0) .C) := rfl
  exact s0

theorem wipe25_2 {Z0 Z1 Z2 : Tape} {j1 j2 : Nat} (h1 : AnsB .C Z0 Z1 j1) (h2 : AnsB .C Z1 Z2 j2) :
    Ans .F (blk 24 Z0) (blk 0 Z2) (18 + j1 + 37 + j2 + 16) := by
  intro L
  have s0 : steps 18 ⟨L, blk 24 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,1,1,1,0,0,0,1,0,1,1,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 37 (onL (app (bits [0,1,1,0,1,1,1,0,0,0,1,0,1,1,1,0]) L) Z1 .B) = some ⟨app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L, Z1, .C⟩ := rfl
  have s2 : steps 16 (onL (app (bits [0,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0]) L) Z2 .B) = some (onL L (blk 0 Z2) .C) := rfl
  exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (s0) (h1 _)) s1) (h2 _)) s2

theorem wipe26_0 {Z0 Z1 : Tape} {j1 : Nat} (h1 : AnsB .C Z0 Z1 j1) :
    Ans .F (blk 26 Z0) (blk 9 Z1) (20 + j1 + 52) := by
  intro L
  have s0 : steps 20 ⟨L, blk 26 Z0, .F⟩ = some ⟨app (bits [0,1,1,0,1,1,1,0,1,1,1,0,0,0,1,0]) L, Z0, .C⟩ := rfl
  have s1 : steps 52 (onL (app (bits [0,1,1,0,1,1,1,0,1,1,1,0,0,0,1,0]) L) Z1 .B) = some (onL L (blk 9 Z1) .C) := rfl
  exact steps_seq trans (steps_seq trans (s0) (h1 _)) s1

theorem wipe26_1 {Z0 : Tape}  :
    Ans .F (blk 9 Z0) (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, blk 9 Z0, .F⟩ = some (onL L (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) .C) := rfl
  exact s0

theorem wipe26_2 {Z0 : Tape}  :
    Ans .F (app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0) (blk 0 Z0) (25) := by
  intro L
  have s0 : steps 25 ⟨L, app (bits [1,0,0,1,1,0,0,1,1,0,0,0,0,0,1,1]) Z0, .F⟩ = some (onL L (blk 0 Z0) .C) := rfl
  exact s0


def W : Nat → List St
  | 5 => [.C, .C, .C, .C, .C]
  | 6 => [.C]
  | 7 => [.C]
  | 8 => [.C, .C, .C, .C]
  | 11 => [.C, .C, .C, .C]
  | 14 => [.C, .C]
  | 15 => [.C, .C, .C, .C, .C]
  | 16 => [.C, .C, .C, .C, .C]
  | 17 => [.C]
  | 18 => [.C, .C, .C, .C]
  | 19 => [.C, .C, .C, .C]
  | 20 => [.C]
  | 21 => [.C, .C, .C, .C]
  | 22 => [.C, .C, .C, .C]
  | 23 => [.C, .C]
  | 24 => [.C, .C]
  | 25 => [.C, .C]
  | 26 => [.C]
  | _ => []

def f : Nat → Nat
  | 1 => 2
  | 2 => 5
  | 3 => 2
  | 4 => 4
  | 5 => 3
  | 6 => 3
  | 7 => 5
  | 8 => 2
  | 9 => 2
  | 10 => 4
  | 11 => 4
  | 12 => 4
  | 13 => 6
  | 14 => 2
  | 15 => 2
  | 16 => 4
  | 17 => 1
  | 18 => 1
  | 19 => 3
  | 20 => 3
  | 21 => 3
  | 22 => 5
  | 23 => 4
  | 24 => 1
  | 25 => 3
  | 26 => 3
  | _ => 0

theorem wipeAll1 {Z Z' : Tape} (h : ZAns (W 1) Z Z') : Answers .F (f 1) (blk 1 Z) (blk 0 Z') := by
  cases zans_nil h
  exact Answers.succ (wipe1_0 ) (Answers.succ (wipe1_1 ) (Answers.zero _))

theorem wipeAll2 {Z Z' : Tape} (h : ZAns (W 2) Z Z') : Answers .F (f 2) (blk 2 Z) (blk 0 Z') := by
  cases zans_nil h
  exact Answers.succ (wipe2_0 ) (Answers.succ (wipe2_1 ) (Answers.succ (wipe2_2 ) (Answers.succ (wipe2_3 ) (Answers.succ (wipe2_4 ) (Answers.zero _)))))

theorem wipeAll3 {Z Z' : Tape} (h : ZAns (W 3) Z Z') : Answers .F (f 3) (blk 3 Z) (blk 0 Z') := by
  cases zans_nil h
  exact Answers.succ (wipe3_0 ) (Answers.succ (wipe3_1 ) (Answers.zero _))

theorem wipeAll4 {Z Z' : Tape} (h : ZAns (W 4) Z Z') : Answers .F (f 4) (blk 4 Z) (blk 0 Z') := by
  cases zans_nil h
  exact Answers.succ (wipe4_0 ) (Answers.succ (wipe4_1 ) (Answers.succ (wipe4_2 ) (Answers.succ (wipe4_3 ) (Answers.zero _))))

theorem wipeAll5 {Z Z' : Tape} (h : ZAns (W 5) Z Z') : Answers .F (f 5) (blk 5 Z) (blk 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  obtain ⟨_, _, h5, h⟩ := zans_cons h
  cases zans_nil h
  exact Answers.succ (wipe5_0 ) (Answers.succ (wipe5_1 h1) (Answers.succ (wipe5_2 h2 h3 h4 h5) (Answers.zero _)))

theorem wipeAll6 {Z Z' : Tape} (h : ZAns (W 6) Z Z') : Answers .F (f 6) (blk 6 Z) (blk 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact Answers.succ (wipe6_0 h1) (Answers.succ (wipe6_1 ) (Answers.succ (wipe6_2 ) (Answers.zero _)))

theorem wipeAll7 {Z Z' : Tape} (h : ZAns (W 7) Z Z') : Answers .F (f 7) (blk 7 Z) (blk 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact Answers.succ (wipe7_0 ) (Answers.succ (wipe7_1 ) (Answers.succ (wipe7_2 h1) (Answers.succ (wipe7_3 ) (Answers.succ (wipe7_4 ) (Answers.zero _)))))

theorem wipeAll8 {Z Z' : Tape} (h : ZAns (W 8) Z Z') : Answers .F (f 8) (blk 8 Z) (blk 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact Answers.succ (wipe8_0 ) (Answers.succ (wipe8_1 h1 h2 h3 h4) (Answers.zero _))

theorem wipeAll9 {Z Z' : Tape} (h : ZAns (W 9) Z Z') : Answers .F (f 9) (blk 9 Z) (blk 0 Z') := by
  cases zans_nil h
  exact Answers.succ (wipe9_0 ) (Answers.succ (wipe9_1 ) (Answers.zero _))

theorem wipeAll10 {Z Z' : Tape} (h : ZAns (W 10) Z Z') : Answers .F (f 10) (blk 10 Z) (blk 0 Z') := by
  cases zans_nil h
  exact Answers.succ (wipe10_0 ) (Answers.succ (wipe10_1 ) (Answers.succ (wipe10_2 ) (Answers.succ (wipe10_3 ) (Answers.zero _))))

theorem wipeAll11 {Z Z' : Tape} (h : ZAns (W 11) Z Z') : Answers .F (f 11) (blk 11 Z) (blk 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact Answers.succ (wipe11_0 ) (Answers.succ (wipe11_1 ) (Answers.succ (wipe11_2 ) (Answers.succ (wipe11_3 h1 h2 h3 h4) (Answers.zero _))))

theorem wipeAll12 {Z Z' : Tape} (h : ZAns (W 12) Z Z') : Answers .F (f 12) (blk 12 Z) (blk 0 Z') := by
  cases zans_nil h
  exact Answers.succ (wipe12_0 ) (Answers.succ (wipe12_1 ) (Answers.succ (wipe12_2 ) (Answers.succ (wipe12_3 ) (Answers.zero _))))

theorem wipeAll13 {Z Z' : Tape} (h : ZAns (W 13) Z Z') : Answers .F (f 13) (blk 13 Z) (blk 0 Z') := by
  cases zans_nil h
  exact Answers.succ (wipe13_0 ) (Answers.succ (wipe13_1 ) (Answers.succ (wipe13_2 ) (Answers.succ (wipe13_3 ) (Answers.succ (wipe13_4 ) (Answers.succ (wipe13_5 ) (Answers.zero _))))))

theorem wipeAll14 {Z Z' : Tape} (h : ZAns (W 14) Z Z') : Answers .F (f 14) (blk 14 Z) (blk 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  cases zans_nil h
  exact Answers.succ (wipe14_0 ) (Answers.succ (wipe14_1 h1 h2) (Answers.zero _))

theorem wipeAll15 {Z Z' : Tape} (h : ZAns (W 15) Z Z') : Answers .F (f 15) (blk 15 Z) (blk 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  obtain ⟨_, _, h5, h⟩ := zans_cons h
  cases zans_nil h
  exact Answers.succ (wipe15_0 h1) (Answers.succ (wipe15_1 h2 h3 h4 h5) (Answers.zero _))

theorem wipeAll16 {Z Z' : Tape} (h : ZAns (W 16) Z Z') : Answers .F (f 16) (blk 16 Z) (blk 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  obtain ⟨_, _, h5, h⟩ := zans_cons h
  cases zans_nil h
  exact Answers.succ (wipe16_0 ) (Answers.succ (wipe16_1 ) (Answers.succ (wipe16_2 h1) (Answers.succ (wipe16_3 h2 h3 h4 h5) (Answers.zero _))))

theorem wipeAll17 {Z Z' : Tape} (h : ZAns (W 17) Z Z') : Answers .F (f 17) (blk 17 Z) (blk 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact Answers.succ (wipe17_0 h1) (Answers.zero _)

theorem wipeAll18 {Z Z' : Tape} (h : ZAns (W 18) Z Z') : Answers .F (f 18) (blk 18 Z) (blk 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact Answers.succ (wipe18_0 h1 h2 h3 h4) (Answers.zero _)

theorem wipeAll19 {Z Z' : Tape} (h : ZAns (W 19) Z Z') : Answers .F (f 19) (blk 19 Z) (blk 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact Answers.succ (wipe19_0 ) (Answers.succ (wipe19_1 ) (Answers.succ (wipe19_2 h1 h2 h3 h4) (Answers.zero _)))

theorem wipeAll20 {Z Z' : Tape} (h : ZAns (W 20) Z Z') : Answers .F (f 20) (blk 20 Z) (blk 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact Answers.succ (wipe20_0 h1) (Answers.succ (wipe20_1 ) (Answers.succ (wipe20_2 ) (Answers.zero _)))

theorem wipeAll21 {Z Z' : Tape} (h : ZAns (W 21) Z Z') : Answers .F (f 21) (blk 21 Z) (blk 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact Answers.succ (wipe21_0 ) (Answers.succ (wipe21_1 ) (Answers.succ (wipe21_2 h1 h2 h3 h4) (Answers.zero _)))

theorem wipeAll22 {Z Z' : Tape} (h : ZAns (W 22) Z Z') : Answers .F (f 22) (blk 22 Z) (blk 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  obtain ⟨_, _, h3, h⟩ := zans_cons h
  obtain ⟨_, _, h4, h⟩ := zans_cons h
  cases zans_nil h
  exact Answers.succ (wipe22_0 ) (Answers.succ (wipe22_1 ) (Answers.succ (wipe22_2 ) (Answers.succ (wipe22_3 ) (Answers.succ (wipe22_4 h1 h2 h3 h4) (Answers.zero _)))))

theorem wipeAll23 {Z Z' : Tape} (h : ZAns (W 23) Z Z') : Answers .F (f 23) (blk 23 Z) (blk 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  cases zans_nil h
  exact Answers.succ (wipe23_0 h1) (Answers.succ (wipe23_1 h2) (Answers.succ (wipe23_2 ) (Answers.succ (wipe23_3 ) (Answers.zero _))))

theorem wipeAll24 {Z Z' : Tape} (h : ZAns (W 24) Z Z') : Answers .F (f 24) (blk 24 Z) (blk 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  cases zans_nil h
  exact Answers.succ (wipe24_0 h1 h2) (Answers.zero _)

theorem wipeAll25 {Z Z' : Tape} (h : ZAns (W 25) Z Z') : Answers .F (f 25) (blk 25 Z) (blk 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  obtain ⟨_, _, h2, h⟩ := zans_cons h
  cases zans_nil h
  exact Answers.succ (wipe25_0 ) (Answers.succ (wipe25_1 ) (Answers.succ (wipe25_2 h1 h2) (Answers.zero _)))

theorem wipeAll26 {Z Z' : Tape} (h : ZAns (W 26) Z Z') : Answers .F (f 26) (blk 26 Z) (blk 0 Z') := by
  obtain ⟨_, _, h1, h⟩ := zans_cons h
  cases zans_nil h
  exact Answers.succ (wipe26_0 h1) (Answers.succ (wipe26_1 ) (Answers.succ (wipe26_2 ) (Answers.zero _)))

theorem wipe (u : Nat) (hu : u < 27) {Z Z' : Tape} (h : ZAns (W u) Z Z') : Answers .F (f u) (blk u Z) (blk 0 Z') :=
  match u, hu, h with
  | 0, _, h => by cases zans_nil h; exact Answers.zero _
  | 1, _, h => wipeAll1 h
  | 2, _, h => wipeAll2 h
  | 3, _, h => wipeAll3 h
  | 4, _, h => wipeAll4 h
  | 5, _, h => wipeAll5 h
  | 6, _, h => wipeAll6 h
  | 7, _, h => wipeAll7 h
  | 8, _, h => wipeAll8 h
  | 9, _, h => wipeAll9 h
  | 10, _, h => wipeAll10 h
  | 11, _, h => wipeAll11 h
  | 12, _, h => wipeAll12 h
  | 13, _, h => wipeAll13 h
  | 14, _, h => wipeAll14 h
  | 15, _, h => wipeAll15 h
  | 16, _, h => wipeAll16 h
  | 17, _, h => wipeAll17 h
  | 18, _, h => wipeAll18 h
  | 19, _, h => wipeAll19 h
  | 20, _, h => wipeAll20 h
  | 21, _, h => wipeAll21 h
  | 22, _, h => wipeAll22 h
  | 23, _, h => wipeAll23 h
  | 24, _, h => wipeAll24 h
  | 25, _, h => wipeAll25 h
  | 26, _, h => wipeAll26 h
  | n + 27, hu, _ => absurd hu (by omega)

theorem incE (v : Nat) (hv : v < 26) (Z : Tape) : ∃ j, Ans .E (blk v Z) (blk (v + 1) Z) j :=
  match v, hv with
  | 0, _ => ⟨_, incE0⟩
  | 1, _ => ⟨_, incE1⟩
  | 2, _ => ⟨_, incE2⟩
  | 3, _ => ⟨_, incE3⟩
  | 4, _ => ⟨_, incE4⟩
  | 5, _ => ⟨_, incE5⟩
  | 6, _ => ⟨_, incE6⟩
  | 7, _ => ⟨_, incE7⟩
  | 8, _ => ⟨_, incE8⟩
  | 9, _ => ⟨_, incE9⟩
  | 10, _ => ⟨_, incE10⟩
  | 11, _ => ⟨_, incE11⟩
  | 12, _ => ⟨_, incE12⟩
  | 13, _ => ⟨_, incE13⟩
  | 14, _ => ⟨_, incE14⟩
  | 15, _ => ⟨_, incE15⟩
  | 16, _ => ⟨_, incE16⟩
  | 17, _ => ⟨_, incE17⟩
  | 18, _ => ⟨_, incE18⟩
  | 19, _ => ⟨_, incE19⟩
  | 20, _ => ⟨_, incE20⟩
  | 21, _ => ⟨_, incE21⟩
  | 22, _ => ⟨_, incE22⟩
  | 23, _ => ⟨_, incE23⟩
  | 24, _ => ⟨_, incE24⟩
  | 25, _ => ⟨_, incE25⟩
  | n + 26, hv => absurd hv (by omega)

/-! ## Phases -/

theorem phaseAX (n : Nat) : ∀ (v : Nat) {Z Z'' : Tape}, v < 27 → ZAns (List.replicate ((v + n) / 27) .C) Z Z'' →
    Answers .E n (blk v Z) (blk ((v + n) % 27) Z'') := by
  induction n with
  | zero =>
    intro v Z Z'' hv h
    rw [(by omega : (v + 0) / 27 = 0)] at h
    cases zans_nil h
    rw [(by omega : (v + 0) % 27 = v)]
    exact .zero _
  | succ n ih =>
    intro v Z Z'' hv h
    rcases (by omega : v < 26 ∨ v = 26) with hv' | rfl
    · obtain ⟨j, hj⟩ := incE v hv' Z
      rw [(by omega : (v + (n + 1)) / 27 = (v + 1 + n) / 27)] at h
      rw [(by omega : (v + (n + 1)) % 27 = (v + 1 + n) % 27)]
      exact .succ hj (ih (v + 1) (by omega) h)
    · rw [(by omega : (26 + (n + 1)) / 27 = (0 + n) / 27 + 1), List.replicate_succ] at h
      obtain ⟨_, _, h1, h⟩ := zans_cons h
      rw [(by omega : (26 + (n + 1)) % 27 = (0 + n) % 27)]
      exact .succ (incE26 h1) (ih 0 (by omega) h)

theorem passAll (m : Nat) : ∀ {Z Z' : Tape}, ZAns (List.replicate (2 * m) .E) Z Z' →
    Answers .F m (blk 0 Z) (blk 0 Z') := by
  induction m with
  | zero => intro Z Z' h; cases zans_nil h; exact .zero _
  | succ m ih =>
    intro Z Z' h
    rw [(by omega : 2 * (m + 1) = 2 * m + 1 + 1), List.replicate_succ, List.replicate_succ] at h
    obtain ⟨_, _, h1, h⟩ := zans_cons h
    obtain ⟨_, _, h2, h⟩ := zans_cons h
    exact .succ (passF h1 h2) (ih h)

theorem f_le : ∀ u, u < 27 → f u ≤ 6 := by decide

/-- What `Z` sees in one width, `N = 2^k`. -/
def sched (N : Nat) : List St :=
  List.replicate (2 * N / 27) .C ++ W (2 * N % 27) ++ List.replicate (2 * (2 * N - f (2 * N % 27))) .E

theorem width (N : Nat) (hN : 3 ≤ N) {Z Z' : Tape} (h : ZAns (sched N) Z Z') :
    ∃ Y, Answers .E (2 * N) (blk 0 Z) Y ∧ Answers .F (2 * N) Y (blk 0 Z') := by
  obtain ⟨Z2, h12, h3⟩ := zans_append _ h
  obtain ⟨Z1, h1, h2⟩ := zans_append _ h12
  have hu : 2 * N % 27 < 27 := Nat.mod_lt _ (by decide)
  have hf := f_le _ hu
  refine ⟨blk (2 * N % 27) Z1, ?_, ?_⟩
  · have := phaseAX (2 * N) 0 (Z := Z) (Z'' := Z1) (by decide) (by rwa [Nat.zero_add])
    rwa [Nat.zero_add] at this
  · have := answers_append (wipe _ hu h2) (passAll _ h3)
    rwa [(by omega : f (2 * N % 27) + (2 * N - f (2 * N % 27)) = 2 * N)] at this

/-! ## The machine -/

theorem never_halts_P0 (k : Nat) (X Y : Nat → Tape)
    (hE : ∀ j, Answers .E (2 * 2 ^ (k + j)) (X j) (Y j))
    (hF : ∀ j, Answers .F (2 * 2 ^ (k + j)) (Y j) (X (j + 1))) :
    ¬ Halts trans ⟨counter k 0, app P0 (X 0), .A⟩ :=
  never_halts k (fun j => app P0 (X j)) (fun j => app P0 (Y j))
    (fun j => phaseA3 _ _ _ (hE j)) (fun j => phaseE3 _ _ _ (hF j))

def z3 : List Bool := bits [0,0,1,1, 0,0,0,1, 0,0,0,1]

theorem start3'' : steps 1998 (blankCfg .A) = some ⟨counter 3 0, app P0 (blk 0 (app z3 blank)), .A⟩ := by
  have h : steps 1998 (blankCfg .A) = some ⟨counter 3 0, app (P0 ++ (bits [1,0,0,1, 1,0,0,1, 1,0,0,1] ++ T2 ++ z3)) blank, .A⟩ :=
    blank_reaches trans (c := ⟨cells 3 0, P0 ++ (bits [1,0,0,1, 1,0,0,1, 1,0,0,1] ++ T2 ++ z3), .A⟩) (by decide +kernel)
  rw [h, ← app_app]
  rfl

/-- **The second layer.** `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` never halts if the tape `Z 0 = 0011 0001 0001` behind
the block answers `sched (2^k)` for every width `k ≥ 3`, each visit back in `B`. -/
theorem machine3_of_sched (Z : Nat → Tape) (h0 : Z 0 = app z3 blank)
    (h : ∀ j, ZAns (sched (2 ^ (3 + j))) (Z j) (Z (j + 1))) :
    ¬ Halts trans (blankCfg .A) := by
  rw [halts_iff_of_steps trans start3'', ← h0]
  have hw : ∀ j, ∃ Y, Answers .E (2 * 2 ^ (3 + j)) (blk 0 (Z j)) Y ∧ Answers .F (2 * 2 ^ (3 + j)) Y (blk 0 (Z (j + 1))) :=
    fun j => width _ (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right 3 j); simp at this; omega) (h j)
  exact never_halts_P0 3 (fun j => blk 0 (Z j)) (fun j => (hw j).choose)
    (fun j => (hw j).choose_spec.1) (fun j => (hw j).choose_spec.2)

end Trio
