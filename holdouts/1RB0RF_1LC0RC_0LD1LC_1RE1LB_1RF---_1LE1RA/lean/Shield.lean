import Machine
import TM.DfaPairExit

/-! Two automata (37 states for the right half tape, 101 for the left one), the exits, and the test of the set they give.
Written by `python3 tools/py/shield_exit.py 1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA R 6 6 4 24 16 40 1e6 4e6 LEAN_DIR`; the theorem is in `ShieldProof.lean`. -/

namespace H49956.Shield

open TM TM.DfaPair

def num : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

def stOf : Nat → St
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F

def numbers (s : String) : Array Nat := ((s.splitOn " ").map String.toNat!).toArray

def cells (s : String) : List Bool := s.toList.map (· == '1')

def farAuto : Dfa := Dfa.ofString "0 1 55 2 73 3 4 54 40 5 6 18 28 7 23 8 19 9 16 10 14 11 13 12 13 12 31 15 100 100 17 18 40 38 28 20 21 24 100 100 23 22 100 100 19 30 42 25 26 10 23 27 40 29 19 34 100 100 32 18 33 10 100 100 28 35 40 36 37 10 23 39 41 18 40 43 44 18 19 48 100 100 28 45 100 100 46 18 28 47 23 49 28 50 23 51 52 10 19 57 23 53 19 58 40 56 19 61 14 11 100 100 59 18 60 10 62 10 28 63 40 64 65 10 40 66 23 67 68 18 40 69 70 18 19 75 28 71 72 18 28 74 23 76 28 77 100 100 23 78 79 10 19 82 23 80 19 83 40 81 19 86 84 18 85 10 85 87 28 88 98 89 90 10 14 11 23 91 92 93 40 94 95 83 99 96 21 24 92 18 100 100 97 91 42 25 100 100 100 100 100 100"

def nearAuto : Dfa := Dfa.ofString "0 1 36 2 36 3 36 4 36 5 6 35 36 7 36 8 36 9 36 10 36 11 12 34 36 13 36 14 36 15 36 16 36 17 18 33 36 19 36 20 36 21 36 22 36 23 24 32 36 25 29 26 31 27 24 28 24 28 36 30 29 26 36 25 36 36 36 36 36 36 36 36 36 36"

/-- Number of cells of a short right half tape, by state of its automaton; 25 stands for "not known to be short". -/
def rankTable : Array Nat := numbers "0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 25 25 25 25 25 25 25 25 24 18 12 6 25"

def rank (q : Nat) : Nat := rankTable.getD q 25

/-- The states of the automata at the turns, as one number each. -/
def goodKeys : Array Nat := numbers "83 3833 4028 4224 4439 4634 4830 5045 5240 5436 5651 5846 6042 7561 8264 8870 9476 15542 16148 16754 17360 18869 18978 19084 19181 19584 19690 19787 20190 20296 20393 20796 20902 20999 26850 27456 28062 30093 33224 33325 33426 33527 37467 37972 38578 39184 39790 41198 41300 41495 41703 41906 42101 42309 42512 42707 42915 43118 43313 43521"

def key (s : St) (h : Bool) (qn qf : Nat) : Nat := ((num s * 2 + h.toNat) * nearAuto.n + qn) * farAuto.n + qf

def goodTable : ByteArray :=
  goodKeys.foldl (fun t k => t.set! k 1) (ByteArray.mk (Array.replicate (12 * nearAuto.n * farAuto.n) 0))

/-- Exits: the right half tape is short, and the situation is not a turn. -/
def exit (s : St) (h : Bool) (qf qn : Nat) : Bool := decide (rank qn < 25) && goodTable.get! (key s h qn qf) == 0

/-- Stretches of 22 cells of period 6, nearest cell first. -/
def stretches : Array (List Bool) := (("0101110101110101110101 0111010111010111010111 1010111010111010111010 1011101011101011101011 1101011101011101011101 1110101110101110101110".splitOn " ").map cells).toArray

/-- The fillers between the head and such a stretch at the turns, nearest cell first. -/
def fillers : Array (List Bool) := (("      0 1".splitOn " ").map cells).toArray

/-- For each filler, the place of the stretch behind it. -/
def behind : Array Nat := numbers "0 1 2 3 4 5 2 5"

/-- The right half tapes at the turns, nearest first. -/
def nears : Array (List Bool) := ((" 011111 011111011111 011111011111011111 1 1011111 1011111011111 1011111011111011111 11 11011111 11011111011111 11011111011111011111 111 111011111 111011111011111 111011111011111011111 1111 1111011111 1111011111011111 1111011111011111011111 11111 11111011111 11111011111011111 11111011111011111011111 111111 111111011111 111111011111011111 111111011111011111011111".splitOn " ").map cells).toArray

/-- The 60 turns: state, cell under the head, place in `fillers`, place in `nears`. -/
def turnNumbers : Array Nat := numbers "0 0 5 0 0 1 2 0 0 1 3 8 0 1 5 16 0 1 2 1 0 1 3 9 0 1 5 17 0 1 2 2 0 1 3 10 0 1 5 18 0 1 2 3 0 1 3 11 0 1 5 19 1 0 5 5 1 0 5 6 1 0 5 7 1 0 7 0 2 0 3 20 2 0 3 21 2 0 3 22 2 0 3 23 2 1 5 4 2 1 4 8 2 1 2 12 2 1 0 16 2 1 4 9 2 1 2 13 2 1 0 17 2 1 4 10 2 1 2 14 2 1 0 18 2 1 4 11 2 1 2 15 2 1 0 19 3 1 1 1 3 1 1 2 3 1 1 3 4 0 2 4 4 0 2 27 4 0 2 26 4 0 2 25 4 0 2 24 5 0 6 0 5 0 6 20 5 0 6 21 5 0 6 22 5 0 6 23 5 1 4 0 5 1 0 4 5 1 1 12 5 1 4 20 5 1 0 5 5 1 1 13 5 1 4 21 5 1 0 6 5 1 1 14 5 1 4 22 5 1 0 7 5 1 1 15 5 1 4 23"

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

def turnCount : Nat := 60

/-- The regular blocks of the right half tape: 24 cells of period 6, nearest first. -/
def blocks : List (List Bool) := ("011111011111011111011111 101111101111101111101111 110111110111110111110111 111011111011111011111011 111101111101111101111101".splitOn " ").map cells

/-- The states that `stretches[k]` leads to, whatever lies behind it (few: the cells are enough to know the state, but the automaton has a
dead state for tapes that the set does not need). -/
def goalsAt (k : Nat) : List Nat :=
  (List.range farAuto.n).foldl (fun l q => let x := farAuto.go q (stretches.getD k []); if l.contains x then l else x :: l) []

def goals : Array (List Nat) := ((List.range stretches.size).map goalsAt).toArray

/-- The words of short states are no longer than their rank; `goals` is right; no exit
of the set is a turn; and a right half tape with one of the `blocks` in it is not in a short state. -/
def also (mem : St → Bool → Nat → Nat → Bool) : Bool :=
  nearAuto.rankOk 25 rank &&
  allBelow (fun k => let w := stretches.getD k []; let g := goals.getD k []; allBelow (fun q => g.contains (farAuto.go q w)) farAuto.n) stretches.size &&
  allBelow (fun i => decide (behind.getD (turnNumbers.getD (4 * i + 2) 0) 0 < stretches.size) &&
    let e := turn i
    let qn := nearAuto.cls e.near
    (goals.getD (behind.getD (turnNumbers.getD (4 * i + 2) 0) 0) []).all fun g =>
      let qf := farAuto.go g (fillers.getD (turnNumbers.getD (4 * i + 2) 0) [])
      !(mem e.st e.h qf qn && exit e.st e.h qf qn)) turnCount &&
  (blocks.all fun v => allBelow (fun q => decide (25 ≤ rank (nearAuto.go q v))) nearAuto.n) &&
  allBelow (fun q => decide (rank q < 25) || [false, true].all fun b => decide (25 ≤ rank (nearAuto.next q b))) nearAuto.n

def table : ByteArray := tableX trans farAuto nearAuto [.A, .B, .C, .D, .E, .F] num stOf exit .A 1000000

def cert : Bool := runX trans farAuto nearAuto [.A, .B, .C, .D, .E, .F] num exit .A 1000000 also table

end H49956.Shield
