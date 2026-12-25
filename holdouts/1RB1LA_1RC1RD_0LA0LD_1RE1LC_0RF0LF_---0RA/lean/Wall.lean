import Machine
import TM.DfaPairExit

/-! Two automata (70 states for the left half tape, 93 for the right one), the exits, and the test of the set they give.
Written by `py/exits.py`; the theorem is in `WallProof.lean`. -/

namespace H100124

open TM TM.DfaPair

def num : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

def stOf : Nat → St
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F

def leftAuto : Dfa := Dfa.ofString "0 1 2 62 64 3 4 13 5 12 69 6 69 7 41 8 9 23 25 10 11 20 5 12 4 13 14 21 15 42 69 16 69 17 41 18 19 23 61 10 14 21 22 23 43 10 24 33 34 10 69 26 69 27 49 28 29 54 39 30 31 47 48 32 4 13 24 33 69 35 69 36 41 37 38 23 39 10 69 40 69 27 15 42 11 20 69 44 69 45 41 46 29 23 53 52 69 6 69 50 69 51 14 21 22 23 15 42 56 55 60 58 57 59 69 35 24 33 11 20 34 10 69 40 41 63 65 23 69 6 66 10 69 67 69 68 41 28 69 69"

def rightAuto : Dfa := Dfa.ofString "0 1 3 2 92 92 33 4 5 92 92 6 30 7 9 8 92 92 29 10 11 92 92 12 18 13 15 14 63 62 26 16 17 76 23 12 22 19 20 68 59 21 35 34 67 60 89 24 25 92 88 87 75 27 28 92 74 73 92 92 92 31 32 92 92 92 92 92 48 37 56 36 35 34 47 38 40 39 40 39 43 41 42 52 56 36 51 44 45 92 53 46 35 34 43 41 50 49 42 52 51 44 92 57 92 92 55 54 45 92 92 57 55 54 58 92 92 92 55 54 61 92 53 46 82 81 66 64 65 72 56 36 71 70 92 69 80 79 58 92 45 92 92 57 92 92 35 34 55 54 92 77 92 92 78 92 92 92 47 38 50 49 86 85 84 83 42 52 51 44 40 39 43 41 35 34 55 54 92 90 91 92 92 92 92 92"

/-- Number of cells of a short right half tape, by state of the right automaton; 10 stands for "not known to be short". -/
def rankTable : Array Nat := #[0, 1, 2, 2, 3, 4, 5, 6, 7, 7, 8, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 8, 6, 7, 8, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]

def rank (q : Nat) : Nat := rankTable.getD q 10

/-- The states of the automata at the turns. -/
def good : List (Nat × Bool × Nat × Nat) :=
  [(0, false, 29, 2), (0, false, 29, 8), (0, false, 39, 0), (0, false, 39, 6), (0, false, 49, 3), (0, false, 49, 9), (0, true, 27, 5), (0, true, 27, 11), (0, true, 39, 1), (0, true, 39, 7), (0, true, 40, 0), (0, true, 40, 6), (1, false, 40, 0), (1, false, 50, 1), (1, false, 50, 7), (1, true, 30, 1), (1, true, 30, 7), (1, true, 40, 5), (1, true, 40, 11), (2, false, 27, 0), (2, false, 28, 4), (2, false, 28, 10), (2, true, 30, 1), (2, true, 30, 7), (2, true, 49, 1), (2, true, 49, 31), (2, true, 51, 0), (2, true, 51, 6), (3, false, 27, 3), (3, false, 27, 4), (3, false, 27, 10), (3, false, 27, 32), (3, true, 29, 3), (3, true, 29, 9), (3, true, 47, 0), (3, true, 47, 6), (3, true, 50, 0), (3, true, 50, 30), (4, false, 28, 1), (4, false, 28, 31), (4, true, 28, 3), (4, true, 28, 9), (5, true, 27, 29), (5, true, 27, 33), (5, true, 29, 0), (5, true, 29, 30)]

/-- Exits: the right half tape is short, and the situation is not a turn. -/
def exit (s : St) (h : Bool) (ql qr : Nat) : Bool := decide (rank qr < 10) && !good.contains (num s, h, ql, qr)

/-- A turn at the right end: state, cell under the head, the nearest cells left of it (nearest first), all cells right of it. -/
structure Turn where
  st : St
  h : Bool
  l : List Bool
  r : List Bool
  deriving DecidableEq

/-- The 46 turns at the end of a long regular stretch. -/
def turns : List Turn :=
   [⟨.A, false, [false, true, true, false, false, true, true, true, false, false, true], [false, true]⟩,
    ⟨.A, false, [false, true, true, false, false, true, true, true, false, false, true], [false, true, true, false, true, false, true]⟩,
    ⟨.A, false, [false, true, true, true, false, false, true, true, true, false], [true, true, true, false, true, false, true]⟩,
    ⟨.A, false, [false, true, true, true, false, false, true, true, true, false], [true, true]⟩,
    ⟨.A, false, [false, false, true, true, true, false, false, true, true, true], []⟩,
    ⟨.A, false, [false, false, true, true, true, false, false, true, true, true], [true, false, true, false, true]⟩,
    ⟨.A, true, [true, true, false, false, true, true, true, false, false, true], [false, true, false, true]⟩,
    ⟨.A, true, [true, true, false, false, true, true, true, false, false, true], [false, true, false, true, true, false, true, false, true]⟩,
    ⟨.A, true, [true, false, false, true, true, true, false, false, true, true], []⟩,
    ⟨.A, true, [true, false, false, true, true, true, false, false, true, true], [true, false, true, false, true]⟩,
    ⟨.A, true, [false, false, true, true, true, false, false, true, true, true], [true]⟩,
    ⟨.A, true, [false, false, true, true, true, false, false, true, true, true], [true, true, false, true, false, true]⟩,
    ⟨.B, false, [true, false, true, true, false, false, true, true, true, false, false, true], [true]⟩,
    ⟨.B, false, [true, false, true, true, false, false, true, true, true, false, false, true], [true, true, false, true, false, true]⟩,
    ⟨.B, false, [true, false, false, true, true, true, false, false, true, true], []⟩,
    ⟨.B, true, [true, false, false, true, true, true, false, false, true, true], [false, true, false, true]⟩,
    ⟨.B, true, [true, false, false, true, true, true, false, false, true, true], [false, true, false, true, true, false, true, false, true]⟩,
    ⟨.B, true, [true, false, true, true, true, false, false, true, true, true, false], [true]⟩,
    ⟨.B, true, [true, false, true, true, true, false, false, true, true, true, false], [true, true, false, true, false, true]⟩,
    ⟨.C, false, [true, true, true, false, false, true, true, true, false, false], [true, false, true]⟩,
    ⟨.C, false, [true, true, true, false, false, true, true, true, false, false], [true, false, true, true, false, true, false, true]⟩,
    ⟨.C, false, [true, true, false, false, true, true, true, false, false, true], []⟩,
    ⟨.C, true, [false, true, true, false, false, true, true, true, false, false, true], [true]⟩,
    ⟨.C, true, [false, true, true, false, false, true, true, true, false, false, true], [true, false, true, false, true, false, true]⟩,
    ⟨.C, true, [true, true, false, true, true, false, false, true, true, true, false, false, true], []⟩,
    ⟨.C, true, [true, true, false, true, true, false, false, true, true, true, false, false, true], [true, false, true, false, true]⟩,
    ⟨.C, true, [true, false, true, true, true, false, false, true, true, true, false], [true]⟩,
    ⟨.C, true, [true, false, true, true, true, false, false, true, true, true, false], [true, true, false, true, false, true]⟩,
    ⟨.D, false, [true, true, false, false, true, true, true, false, false, true], [false, true]⟩,
    ⟨.D, false, [true, true, false, false, true, true, true, false, false, true], [true, false, true]⟩,
    ⟨.D, false, [true, true, false, false, true, true, true, false, false, true], [false, true, false, true, false, true, false, true]⟩,
    ⟨.D, false, [true, true, false, false, true, true, true, false, false, true], [true, false, true, true, false, true, false, true]⟩,
    ⟨.D, true, [true, false, true, true, false, false, true, true, true, false, false, true], []⟩,
    ⟨.D, true, [true, false, true, true, false, false, true, true, true, false, false, true], [false, true, false, true, false, true]⟩,
    ⟨.D, true, [false, true, true, true, false, false, true, true, true, false], [false, true]⟩,
    ⟨.D, true, [false, true, true, true, false, false, true, true, true, false], [false, true, true, false, true, false, true]⟩,
    ⟨.D, true, [true, true, false, true, true, true, false, false, true, true, true, false], []⟩,
    ⟨.D, true, [true, true, false, true, true, true, false, false, true, true, true, false], [true, false, true, false, true]⟩,
    ⟨.E, false, [true, true, true, false, false, true, true, true, false, false], [true]⟩,
    ⟨.E, false, [true, true, true, false, false, true, true, true, false, false], [true, false, true, false, true, false, true]⟩,
    ⟨.E, true, [true, true, true, false, false, true, true, true, false, false], [false, true]⟩,
    ⟨.E, true, [true, true, true, false, false, true, true, true, false, false], [false, true, true, false, true, false, true]⟩,
    ⟨.F, true, [false, true, true, true, false, false, true, true, true, false], []⟩,
    ⟨.F, true, [false, true, true, true, false, false, true, true, true, false], [false, true, false, true, false, true]⟩,
    ⟨.F, true, [true, true, false, false, true, true, true, false, false, true], [false, false, true]⟩,
    ⟨.F, true, [true, true, false, false, true, true, true, false, false, true], [false, false, true, true, false, true, false, true]⟩]

/-- The right words of short states have at most 9 cells, and no exit of the set is a turn. -/
def also (mem : St → Bool → Nat → Nat → Bool) : Bool :=
  rightAuto.rankOk 10 rank && turns.all fun e => allBelow (fun q =>
    let ql := leftAuto.go q e.l
    let qr := rightAuto.cls e.r
    !(mem e.st e.h ql qr && exit e.st e.h ql qr)) leftAuto.n

def wallTable : ByteArray := tableX trans leftAuto rightAuto [.A, .B, .C, .D, .E, .F] num stOf exit .A 18334

def wallCert : Bool := runX trans leftAuto rightAuto [.A, .B, .C, .D, .E, .F] num exit .A 18334 also wallTable

end H100124
