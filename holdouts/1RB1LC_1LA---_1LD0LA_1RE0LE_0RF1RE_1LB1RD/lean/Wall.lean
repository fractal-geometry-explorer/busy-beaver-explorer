import Machine
import TM.DfaPairExit

/-! Two automata (85 states for the right half tape, 102 for the left one, which ends in a stretch of period 6), the
exits, and the test of the set they give. Written by `python3 tools/py/dfapair_exit.py 1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD L 6 6 5 6 4 3e5 2e6 LEAN_DIR`; the theorem is in `WallProof.lean`. -/

namespace H147121

open TM TM.DfaPair

def num : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

def stOf : Nat → St
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F

def farAuto : Dfa := Dfa.ofString "0 1 18 2 34 3 4 15 14 5 27 6 13 7 24 8 12 9 11 10 11 10 17 16 84 84 84 84 84 84 12 9 19 6 84 84 84 84 32 20 26 21 22 23 84 84 25 8 14 49 14 75 54 33 32 28 26 29 22 30 31 8 14 44 84 84 26 35 84 84 22 36 37 8 14 38 39 6 32 40 26 41 61 42 43 48 69 44 45 63 62 46 47 41 81 76 60 55 50 6 32 51 26 52 22 53 43 8 84 84 56 57 74 73 59 58 11 10 84 84 84 84 84 84 84 84 68 64 70 65 67 66 11 10 84 84 84 84 84 84 72 71 50 6 84 84 19 6 84 84 45 6 77 78 83 82 80 79 37 8 84 84 84 84 26 35 84 84 84 84"

def nearAuto : Dfa := Dfa.ofString "0 1 101 2 101 3 101 4 101 5 6 60 101 7 101 8 101 9 101 10 101 11 12 59 101 13 101 14 101 15 101 16 101 17 18 23 101 19 75 20 70 21 61 22 66 17 55 24 52 25 50 26 49 27 29 28 29 28 101 30 31 39 101 32 33 35 101 34 33 35 47 36 37 41 101 38 31 39 44 40 37 41 43 42 29 28 101 30 101 45 46 48 101 32 101 45 101 101 101 30 101 51 31 39 101 53 54 95 101 32 101 56 57 100 101 58 33 35 101 101 101 101 101 62 63 85 101 64 69 65 47 36 101 67 68 97 101 80 101 34 101 71 72 99 101 73 74 98 101 34 101 76 77 83 101 78 79 82 101 34 81 96 101 34 47 36 84 91 101 93 89 86 88 87 43 42 101 38 101 90 46 48 92 94 101 38 46 48 43 42 44 40 101 101 101 101 101 101 101 101 101 101 101 101"

/-- Number of cells of a short left half tape, by state of its automaton; 17 stands for "not known to be short". -/
def rankTable : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 12, 6, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17]

def rank (q : Nat) : Nat := rankTable.getD q 17

/-- The states of the automata at the turns: state, cell under the head, right half tape, left half tape. -/
def good : List (Nat × Bool × Nat × Nat) :=
  [(0, false, 47, 0), (0, false, 47, 5), (0, false, 47, 11), (0, true, 41, 0), (0, true, 41, 5), (0, true, 41, 11), (0, true, 43, 3), (0, true, 43, 9), (0, true, 43, 15), (0, true, 45, 1), (0, true, 45, 7), (0, true, 45, 13), (1, false, 46, 1), (1, false, 46, 59), (1, false, 46, 60), (2, false, 42, 0), (2, true, 42, 4), (2, true, 42, 10), (2, true, 42, 16), (2, true, 44, 2), (2, true, 44, 8), (2, true, 44, 14), (2, true, 46, 0), (2, true, 46, 6), (2, true, 46, 12), (3, false, 42, 7), (3, false, 42, 13), (3, false, 48, 0), (4, false, 44, 5), (4, false, 44, 11), (4, true, 41, 2), (4, true, 41, 8), (4, true, 41, 14), (4, true, 42, 1), (4, true, 45, 4), (4, true, 45, 10), (4, true, 45, 16), (4, true, 46, 3), (4, true, 46, 9), (4, true, 46, 15), (5, true, 43, 6), (5, true, 43, 12)]

/-- Exits: the left half tape is short, and the situation is not a turn. -/
def exitAt (s : St) (h : Bool) (qf qn : Nat) : Bool := decide (rank qn < 17) && !good.contains (num s, h, qf, qn)

def exit (s : St) (h : Bool) (ql qr : Nat) : Bool := exitAt s h qr ql

/-- A turn at the left end: state, cell under the head, the nearest cells right of it, all cells left of it (nearest first). -/
structure Turn where
  st : St
  h : Bool
  far : List Bool
  near : List Bool
  deriving DecidableEq

/-- The 42 turns at the end of a long regular stretch. -/
def turns : List Turn :=
   [⟨.A, false, [false, true, false, true, false, true, true, true, false, true, false, true, true], []⟩,
    ⟨.A, false, [false, true, false, true, false, true, true, true, false, true, false, true, true], [true, true, true, true, true]⟩,
    ⟨.A, false, [false, true, false, true, false, true, true, true, false, true, false, true, true], [true, true, true, true, true, false, true, true, true, true, true]⟩,
    ⟨.A, true, [true, true, false, true, false, true, true, true, false, true, false, true], []⟩,
    ⟨.A, true, [true, true, false, true, false, true, true, true, false, true, false, true], [true, true, true, true, true]⟩,
    ⟨.A, true, [true, true, false, true, false, true, true, true, false, true, false, true], [true, true, true, true, true, false, true, true, true, true, true]⟩,
    ⟨.A, true, [false, true, true, true, false, true, false, true, true, true, false, true], [true, true, true]⟩,
    ⟨.A, true, [false, true, true, true, false, true, false, true, true, true, false, true], [true, true, true, false, true, true, true, true, true]⟩,
    ⟨.A, true, [false, true, true, true, false, true, false, true, true, true, false, true], [true, true, true, false, true, true, true, true, true, false, true, true, true, true, true]⟩,
    ⟨.A, true, [false, true, false, true, true, true, false, true, false, true, true, true], [true]⟩,
    ⟨.A, true, [false, true, false, true, true, true, false, true, false, true, true, true], [true, false, true, true, true, true, true]⟩,
    ⟨.A, true, [false, true, false, true, true, true, false, true, false, true, true, true], [true, false, true, true, true, true, true, false, true, true, true, true, true]⟩,
    ⟨.B, false, [true, false, true, false, true, true, true, false, true, false, true, true], [true]⟩,
    ⟨.B, false, [true, false, true, false, true, true, true, false, true, false, true, true], [true, true, true, true, true, true, false, true, true, true, true, true]⟩,
    ⟨.B, false, [true, false, true, false, true, true, true, false, true, false, true, true], [true, true, true, true, true, true]⟩,
    ⟨.C, false, [true, true, true, false, true, false, true, true, true, false, true, false], []⟩,
    ⟨.C, true, [true, true, true, false, true, false, true, true, true, false, true, false], [true, true, true, true]⟩,
    ⟨.C, true, [true, true, true, false, true, false, true, true, true, false, true, false], [true, true, true, true, false, true, true, true, true, true]⟩,
    ⟨.C, true, [true, true, true, false, true, false, true, true, true, false, true, false], [true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true]⟩,
    ⟨.C, true, [true, false, true, true, true, false, true, false, true, true, true, false], [true, true]⟩,
    ⟨.C, true, [true, false, true, true, true, false, true, false, true, true, true, false], [true, true, false, true, true, true, true, true]⟩,
    ⟨.C, true, [true, false, true, true, true, false, true, false, true, true, true, false], [true, true, false, true, true, true, true, true, false, true, true, true, true, true]⟩,
    ⟨.C, true, [true, false, true, false, true, true, true, false, true, false, true, true], []⟩,
    ⟨.C, true, [true, false, true, false, true, true, true, false, true, false, true, true], [false, true, true, true, true, true]⟩,
    ⟨.C, true, [true, false, true, false, true, true, true, false, true, false, true, true], [false, true, true, true, true, true, false, true, true, true, true, true]⟩,
    ⟨.D, false, [true, true, true, false, true, false, true, true, true, false, true, false], [true, false, true, true, true, true, true]⟩,
    ⟨.D, false, [true, true, true, false, true, false, true, true, true, false, true, false], [true, false, true, true, true, true, true, false, true, true, true, true, true]⟩,
    ⟨.D, false, [true, true, true, true, false, true, false, true, true, true, false, true, false], []⟩,
    ⟨.E, false, [true, false, true, true, true, false, true, false, true, true, true, false], [true, true, true, true, true]⟩,
    ⟨.E, false, [true, false, true, true, true, false, true, false, true, true, true, false], [true, true, true, true, true, false, true, true, true, true, true]⟩,
    ⟨.E, true, [true, true, true, false, true, false, true, true, true, false, true, false], [true]⟩,
    ⟨.E, true, [true, true, false, true, false, true, true, true, false, true, false, true], [true, true]⟩,
    ⟨.E, true, [true, true, false, true, false, true, true, true, false, true, false, true], [true, true, false, true, true, true, true, true]⟩,
    ⟨.E, true, [true, true, false, true, false, true, true, true, false, true, false, true], [true, true, false, true, true, true, true, true, false, true, true, true, true, true]⟩,
    ⟨.E, true, [true, false, true, false, true, true, true, false, true, false, true, true], [true, true, true]⟩,
    ⟨.E, true, [true, false, true, false, true, true, true, false, true, false, true, true], [true, true, true, false, true, true, true, true, true]⟩,
    ⟨.E, true, [true, false, true, false, true, true, true, false, true, false, true, true], [true, true, true, false, true, true, true, true, true, false, true, true, true, true, true]⟩,
    ⟨.E, true, [false, true, false, true, true, true, false, true, false, true, true, true], [true, true, true, true]⟩,
    ⟨.E, true, [false, true, false, true, true, true, false, true, false, true, true, true], [true, true, true, true, false, true, true, true, true, true]⟩,
    ⟨.E, true, [false, true, false, true, true, true, false, true, false, true, true, true], [true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true]⟩,
    ⟨.F, true, [false, true, true, true, false, true, false, true, true, true, false, true], [false, true, true, true, true, true]⟩,
    ⟨.F, true, [false, true, true, true, false, true, false, true, true, true, false, true], [false, true, true, true, true, true, false, true, true, true, true, true]⟩]

/-- The words of short states are no longer than their rank, and no exit of the set is a turn. -/
def also (mem : St → Bool → Nat → Nat → Bool) : Bool :=
  nearAuto.rankOk 17 rank && turns.all fun e => allBelow (fun q =>
    let qf := farAuto.go q e.far
    let qn := nearAuto.cls e.near
    !(mem e.st e.h qn qf && exitAt e.st e.h qf qn)) farAuto.n

def wallTable : ByteArray := tableX trans nearAuto farAuto [.A, .B, .C, .D, .E, .F] num stOf exit .A 300000

def wallCert : Bool := runX trans nearAuto farAuto [.A, .B, .C, .D, .E, .F] num exit .A 300000 also wallTable

end H147121
