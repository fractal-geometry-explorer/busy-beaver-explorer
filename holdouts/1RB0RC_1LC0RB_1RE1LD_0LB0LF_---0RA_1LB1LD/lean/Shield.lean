import Machine
import TM.DfaPairExit

/-! Two automata (76 states for the right half tape, 125 for the left one), the exits, and the test of the set they give.
Written by `python3 tools/py/shield_exit.py 1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD R 3 4 4 24 16 40 3e5 3e6 LEAN_DIR`; the theorem is in `ShieldProof.lean`. -/

namespace H120990.Shield

open TM TM.DfaPair

def num : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

def stOf : Nat → St
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F

def numbers (s : String) : Array Nat := ((s.splitOn " ").map String.toNat!).toArray

def cells (s : String) : List Bool := s.toList.map (· == '1')

def farAuto : Dfa := Dfa.ofString "0 1 2 51 8 3 4 15 5 3 10 6 7 51 9 3 10 38 10 11 0 1 12 51 13 3 10 14 16 51 17 52 18 3 19 45 10 20 10 21 22 51 23 51 24 3 25 3 10 26 10 27 28 51 29 51 30 3 31 3 35 32 10 33 34 75 36 51 30 37 0 1 39 3 40 15 41 51 10 42 43 49 44 3 46 51 10 6 10 47 4 15 48 3 50 51 10 53 54 80 55 3 17 52 56 68 57 51 58 3 10 59 19 45 60 3 66 61 62 51 10 32 63 51 64 3 9 65 10 67 69 72 82 85 70 51 56 68 5 3 71 3 10 73 74 52 34 51 76 45 77 52 10 21 79 78 54 80 10 21 81 52 83 91 0 1 90 84 86 51 87 51 88 3 89 3 10 27 10 38 0 1 92 15 94 93 95 98 10 6 96 3 97 100 120 121 99 52 101 105 102 51 10 21 9 103 104 109 5 3 106 15 108 107 110 15 10 6 111 52 112 3 114 113 115 116 4 15 10 21 0 1 117 51 118 119 10 11 4 15 0 1 122 51 123 3 10 38 124 124"

def nearAuto : Dfa := Dfa.ofString "0 1 2 59 75 3 48 4 5 47 75 6 7 62 75 8 9 65 75 10 11 46 75 12 75 13 14 75 75 15 16 71 75 17 75 18 19 75 75 20 75 21 22 75 75 23 75 24 25 75 75 26 75 27 28 75 75 29 75 30 31 75 75 32 75 33 34 75 75 35 75 36 37 75 75 38 41 39 40 43 75 38 75 42 41 39 44 45 75 38 75 75 68 70 75 75 75 49 54 50 51 53 75 52 75 75 75 75 75 55 75 56 57 75 75 58 75 75 60 61 75 75 75 75 63 64 75 75 75 75 66 67 75 75 75 75 75 69 75 75 75 75 72 74 75 73 75 75 75 75 75 75"

/-- Number of cells of a short right half tape, by state of its automaton; 38 stands for "not known to be short". -/
def rankTable : Array Nat := numbers "0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 38 38 38 38 38 38 38 11 5 4 5 6 7 8 7 6 7 8 9 10 2 3 3 7 8 8 9 10 10 12 13 12 16 17 18 17 38"

def rank (q : Nat) : Nat := rankTable.getD q 38

/-- The states of the automata at the turns, as one number each. -/
def goodKeys : Array Nat := numbers "111 117 227 813 1659 6349 7081 9736 9742 9860 9949 9997 10356 10599 10679 10836 11409 11534 11909 12284 12659 13034 13409 13784 14159 15595 15712 19104 19113 19119 19359 19366 19483 19569 19620 19732 19980 20223 20293 20459 20830 21032 21407 21782 22157 22532 22907 23282 23657 24840 25072 25121 25219 25332 25470 25835 26179 26479 26490 26851 27220 27910 28603 29190 29222 29346 29915 30037 34606 34730 34941 35058 35342 35466 36103 36112 36474 36843 37083 37206 37530 37534 37657 37659 38228 38237 38471 38606 39058 39905 40280 40655 41030 41405 41780 42155 42530 43790 43940 43972 44342 44593 44691 45299 45328 45728 45737 46099 46468 46833 47280 47614 47618 47736 47742 47826 47873 47978 47987 48233 48356 48476 48599 48713 48843 49083 49280 49424 49453 49655 50030 50405 50780 51155 51530 51905 53589 53690 53722 54441 57236 57242 57449 57497 57610 57856 58099 58336 58706 58909 59284 59659 60034 60409 60784 61159 61534 63212 63346 64058 64484 64491 64855 65223 67102 72342 72813 75415 75452 85609 85616 85850 85982 86072 86121 86436 86799 87282 87657 88032 88407 88782 89157 89532 89907 91334 91718 91835 91973 92705 92984 92991 93355 93723 94407 95725 101436 103591 104037 104075"

def key (s : St) (h : Bool) (qn qf : Nat) : Nat := ((num s * 2 + h.toNat) * nearAuto.n + qn) * farAuto.n + qf

def goodTable : ByteArray :=
  goodKeys.foldl (fun t k => t.set! k 1) (ByteArray.mk (Array.replicate (12 * nearAuto.n * farAuto.n) 0))

/-- Exits: the right half tape is short, and the situation is not a turn. -/
def exit (s : St) (h : Bool) (qf qn : Nat) : Bool := decide (rank qn < 38) && goodTable.get! (key s h qn qf) == 0

/-- Stretches of 19 cells of period 3, nearest cell first. -/
def stretches : Array (List Bool) := (("0010010010010010010 0100100100100100100 1001001001001001001".splitOn " ").map cells).toArray

/-- The fillers between the head and such a stretch at the turns, nearest cell first. -/
def fillers : Array (List Bool) := (("   0 0000101 000010101101 000101 00010101101 0001010110101101 0001101 001 001000101 00100010101101 001001010110101101 001001101 00101 0010101101 001010110101101 00101101 0010110101101 001101 00110100101 0011010010101101 00110101101 01 01000101 0100010101101 0100101 010010101101 01001010110101101 01001101 0101 010100101 01010010101101 010101101 01010110101101 0101101 010110101101 01101 0110100101 011010010101101 0110101101 1 1000101 100010101101 100101 10010101101 1001010110101101 1001101 101 10100101 1010010101101 101001010110101101 10101101 1010110101101 101101 1011010010101101 10110101101 1101 110100101 11010010101101 110101101".splitOn " ").map cells).toArray

/-- For each filler, the place of the stretch behind it. -/
def behind : Array Nat := numbers "0 1 2 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1"

/-- The right half tapes at the turns, nearest first. -/
def nears : Array (List Bool) := ((" 01 0101 010101 01010101101 010101101 0101101 0101101010101101 011 01101 0110101 011010101 01101010101101 011010101101 0110101101 0110101101010101101 01101101 01101101010101101 0110110101101010101101 0110110110101101010101101 0110110110110101101010101101 0110110110110110101101010101101 0110110110110110110101101010101101 0110110110110110110110101101010101101 1 101 10101 1010101 101010101101 1010101101 10101101 10101101010101101 101101 10110101 1011010101 101101010101101 1011010101101 10110101101010101101 101101101010101101 10110110101101010101101 10110110110101101010101101 10110110110110101101010101101 10110110110110110101101010101101 10110110110110110110101101010101101 11 1101 110101 11010101 1101010101101 11010101101 110101101 110101101010101101 1101101 1101101010101101 110110101101010101101 110110110101101010101101 110110110110101101010101101 110110110110110101101010101101 110110110110110110101101010101101 110110110110110110110101101010101101 111 11101 1110101 111010101101 1110101101 11101101 11101101010101101".splitOn " ").map cells).toArray

/-- The 194 turns: state, cell under the head, place in `fillers`, place in `nears`. -/
def turnNumbers : Array Nat := numbers "0 0 1 48 0 0 27 32 0 0 38 47 0 0 28 24 0 0 40 0 0 0 41 46 0 0 29 0 0 1 1 35 0 1 1 7 0 1 1 15 0 1 1 18 0 1 1 19 0 1 1 20 0 1 1 21 0 1 1 22 0 1 1 23 0 1 31 5 0 1 25 26 0 1 39 25 0 1 30 29 0 1 34 2 0 1 26 25 0 1 40 24 0 1 41 30 0 1 37 32 0 1 35 1 0 1 29 24 1 0 2 7 1 0 2 15 1 0 2 18 1 0 2 19 1 0 2 20 1 0 2 21 1 0 2 22 1 0 2 23 1 0 3 53 1 0 10 29 1 0 31 11 1 0 4 46 1 0 43 3 1 0 32 45 1 0 59 2 1 0 58 12 1 0 9 49 1 0 48 4 1 0 18 26 1 0 34 10 1 0 34 50 1 0 5 45 1 0 44 2 1 0 33 0 1 0 33 44 1 0 60 1 1 0 56 0 1 0 61 5 1 0 23 52 1 0 57 6 1 0 19 25 1 0 54 9 1 0 8 44 1 0 47 1 1 0 52 0 1 1 0 17 1 1 1 38 1 1 42 28 1 1 24 4 1 1 15 33 1 1 6 10 1 1 50 9 1 1 38 36 1 1 20 13 1 1 55 27 1 1 36 3 1 1 53 14 1 1 16 32 1 1 7 9 1 1 51 0 1 1 51 8 1 1 41 16 1 1 57 26 1 1 37 2 1 1 17 8 2 0 0 35 2 0 0 51 2 0 0 54 2 0 0 55 2 0 0 56 2 0 0 57 2 0 0 58 2 0 0 59 2 0 0 66 2 0 24 49 2 0 49 34 2 0 15 30 2 0 6 62 2 0 50 61 2 0 20 63 2 0 36 46 2 0 53 33 2 0 53 64 2 0 16 25 2 0 7 61 2 0 51 24 2 0 51 60 2 0 41 65 2 0 37 45 2 0 17 24 2 0 17 60 2 1 0 12 2 1 0 31 2 1 0 37 2 1 0 39 2 1 0 40 2 1 0 41 2 1 0 42 2 1 0 43 2 1 49 35 2 1 6 27 2 1 11 2 2 1 50 26 2 1 21 1 2 1 20 28 2 1 14 5 2 1 53 29 2 1 7 26 2 1 12 1 2 1 51 25 2 1 40 24 2 1 22 0 2 1 41 30 2 1 23 6 2 1 37 32 2 1 19 9 2 1 17 25 2 1 29 24 2 1 13 0 3 0 1 35 3 0 1 51 3 0 1 54 3 0 1 55 3 0 1 56 3 0 1 57 3 0 1 58 3 0 1 59 3 0 15 47 3 0 25 26 3 0 39 25 3 0 38 48 3 0 30 29 3 0 16 46 3 0 26 25 3 0 60 44 3 0 40 24 3 0 61 50 3 0 41 30 3 0 57 52 3 0 37 32 3 0 35 45 3 0 47 44 3 0 29 24 3 1 24 53 3 1 27 46 3 1 36 49 3 1 28 45 4 1 2 12 4 1 2 31 4 1 2 37 4 1 2 39 4 1 2 40 4 1 2 41 4 1 2 42 4 1 2 43 4 1 2 53 4 1 49 29 4 1 43 46 4 1 45 6 4 1 59 45 4 1 58 11 4 1 48 49 4 1 53 26 4 1 44 45 4 1 46 1 4 1 60 0 4 1 60 44 4 1 61 10 4 1 61 50 4 1 57 52 4 1 54 25 4 1 47 0 4 1 47 44 5 0 42 17 5 0 45 10 5 0 55 13 5 0 46 9"

/-- A turn near the right end: state, cell under the head, the nearest cells on its left, all cells on its right. -/
structure Turn where
  st : St
  h : Bool
  far : List Bool
  near : List Bool

def turn (i : Nat) : Turn :=
  ⟨stOf (turnNumbers.getD (4 * i) 0), turnNumbers.getD (4 * i + 1) 0 == 1, fillers.getD (turnNumbers.getD (4 * i + 2) 0) [] ++
    stretches.getD (behind.getD (turnNumbers.getD (4 * i + 2) 0) 0) [],
    nears.getD (turnNumbers.getD (4 * i + 3) 0) []⟩

def turnCount : Nat := 194

/-- The regular blocks of the right half tape: 24 cells of period 3, nearest first. -/
def blocks : List (List Bool) := ("011011011011011011011011 101101101101101101101101 110110110110110110110110".splitOn " ").map cells

/-- The states that `stretches[k]` leads to, whatever lies behind it (few: the cells are enough to know the state, but the automaton has a
dead state for tapes that the set does not need). -/
def goalsAt (k : Nat) : List Nat :=
  (List.range farAuto.n).foldl (fun l q => let x := farAuto.go q (stretches.getD k []); if l.contains x then l else x :: l) []

def goals : Array (List Nat) := ((List.range stretches.size).map goalsAt).toArray

/-- The words of short states are no longer than their rank; `goals` is right; no exit
of the set is a turn; and a right half tape with one of the `blocks` in it is not in a short state. -/
def also (mem : St → Bool → Nat → Nat → Bool) : Bool :=
  nearAuto.rankOk 38 rank &&
  allBelow (fun k => let w := stretches.getD k []; let g := goals.getD k []; allBelow (fun q => g.contains (farAuto.go q w)) farAuto.n) stretches.size &&
  allBelow (fun i => decide (behind.getD (turnNumbers.getD (4 * i + 2) 0) 0 < stretches.size) &&
    let e := turn i
    let qn := nearAuto.cls e.near
    (goals.getD (behind.getD (turnNumbers.getD (4 * i + 2) 0) 0) []).all fun g =>
      let qf := farAuto.go g (fillers.getD (turnNumbers.getD (4 * i + 2) 0) [])
      !(mem e.st e.h qf qn && exit e.st e.h qf qn)) turnCount &&
  (blocks.all fun v => allBelow (fun q => decide (38 ≤ rank (nearAuto.go q v))) nearAuto.n) &&
  allBelow (fun q => decide (rank q < 38) || [false, true].all fun b => decide (38 ≤ rank (nearAuto.next q b))) nearAuto.n

def table : ByteArray := tableX trans farAuto nearAuto [.A, .B, .C, .D, .E, .F] num stOf exit .A 300000

def cert : Bool := runX trans farAuto nearAuto [.A, .B, .C, .D, .E, .F] num exit .A 300000 also table

end H120990.Shield
