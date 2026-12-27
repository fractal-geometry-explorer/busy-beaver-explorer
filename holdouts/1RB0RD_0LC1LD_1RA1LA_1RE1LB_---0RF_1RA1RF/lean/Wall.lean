import Machine
import TM.DfaPairExit

/-! Two automata (143 states for the left half tape, 57 for the right one, which ends in a stretch of period 1), the
exits, and the test of the set they give. Written by `python3 tools/py/dfapair_exit.py 1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF R 1 6 8 5 10 3e5 2e7 LEAN_DIR`; the theorem is in `WallProof.lean`. -/

namespace H8646

open TM TM.DfaPair

def num : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

def stOf : Nat → St
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F

def farAuto : Dfa := Dfa.ofString "0 1 2 95 94 3 116 4 24 5 22 6 29 7 33 8 9 8 84 10 11 34 67 12 89 13 66 14 88 15 65 16 17 8 104 18 19 26 25 20 28 21 24 5 40 23 19 26 78 74 142 142 31 27 22 6 129 115 32 30 19 26 78 74 142 142 32 30 41 35 39 36 52 37 38 8 93 80 61 47 142 142 64 42 87 43 63 44 86 45 62 46 85 8 69 48 60 49 68 50 59 51 33 8 91 53 58 54 90 55 57 56 29 7 40 23 142 142 32 30 107 105 142 142 104 18 142 142 142 142 111 109 103 97 142 142 133 132 73 70 79 71 72 77 78 74 142 142 75 76 25 20 31 27 22 6 142 142 128 121 83 81 92 82 22 6 131 130 142 142 32 30 127 126 142 142 117 108 124 118 135 134 142 142 78 74 142 142 142 142 136 96 138 139 98 102 101 99 114 100 24 5 142 142 90 55 142 142 142 142 113 106 31 27 142 142 83 81 112 110 31 27 142 142 25 20 142 142 129 115 28 21 142 142 142 142 119 122 141 120 79 71 28 21 123 125 107 105 142 142 68 50 112 110 142 142 142 142 142 142 28 21 142 142 19 26 142 142 75 76 142 142 140 137 75 76 40 23 29 7 142 142 142 142 142 142"

def nearAuto : Dfa := Dfa.ofString "0 1 43 2 56 3 56 4 5 56 56 6 7 56 56 8 56 9 56 10 56 11 56 12 56 13 56 14 56 15 56 16 17 16 56 18 19 49 56 20 21 51 56 22 37 23 38 24 25 29 56 26 27 35 56 28 37 23 34 30 31 33 56 32 27 35 31 33 56 32 41 36 25 29 56 22 56 39 40 42 56 28 56 39 41 36 56 44 45 56 56 46 56 47 56 48 56 56 54 50 53 52 38 24 34 30 56 26 56 55 40 42 56 56"

/-- Number of cells of a short right half tape, by state of its automaton; 16 stands for "not known to be short". -/
def rankTable : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 3, 4, 5, 6, 7, 16, 16, 16, 16, 16, 16, 16, 16]

def rank (q : Nat) : Nat := rankTable.getD q 16

/-- The states of the automata at the turns: state, cell under the head, left half tape, right half tape. -/
def good : List (Nat × Bool × Nat × Nat) :=
  [(0, false, 8, 8), (0, false, 10, 46), (0, false, 15, 0), (0, false, 48, 1), (0, false, 70, 0), (0, true, 8, 5), (0, true, 10, 6), (0, true, 12, 44), (0, true, 14, 1), (0, true, 35, 43), (0, true, 69, 1), (1, false, 10, 6), (1, false, 12, 44), (1, false, 14, 1), (1, false, 16, 0), (1, false, 35, 4), (1, false, 69, 1), (1, false, 71, 0), (1, true, 8, 7), (1, true, 8, 9), (1, true, 8, 11), (1, true, 8, 13), (1, true, 8, 15), (1, true, 9, 47), (1, true, 34, 45), (1, true, 47, 2), (1, true, 49, 0), (2, false, 47, 43), (2, true, 9, 7), (2, true, 11, 45), (2, true, 13, 43), (2, true, 15, 0), (2, true, 34, 5), (2, true, 70, 0), (3, false, 8, 48), (3, false, 9, 4), (3, false, 39, 1), (3, true, 8, 8), (3, true, 8, 10), (3, true, 8, 12), (3, true, 8, 14), (3, true, 10, 46), (3, true, 11, 5), (3, true, 39, 3), (3, true, 48, 1), (3, true, 73, 0), (3, true, 88, 0), (3, true, 89, 43), (4, true, 8, 47), (4, true, 10, 3), (4, true, 47, 0), (5, false, 8, 6), (5, false, 14, 0), (5, false, 34, 44), (5, false, 69, 0), (5, true, 8, 7), (5, true, 8, 8), (5, true, 8, 9), (5, true, 8, 10), (5, true, 8, 11), (5, true, 8, 12), (5, true, 8, 13), (5, true, 8, 14), (5, true, 8, 15), (5, true, 9, 46), (5, true, 10, 45), (5, true, 11, 2), (5, true, 12, 1), (5, true, 13, 0)]

/-- Exits: the right half tape is short, and the situation is not a turn. -/
def exitAt (s : St) (h : Bool) (qf qn : Nat) : Bool := decide (rank qn < 16) && !good.contains (num s, h, qf, qn)

def exit (s : St) (h : Bool) (ql qr : Nat) : Bool := exitAt s h ql qr

/-- A turn at the right end: state, cell under the head, the nearest cells left of it, all cells right of it (nearest first). -/
structure Turn where
  st : St
  h : Bool
  far : List Bool
  near : List Bool
  deriving DecidableEq

/-- The 69 turns at the end of a long regular stretch. -/
def turns : List Turn :=
   [⟨.A, false, [true, true, true, true, false, true, false, true, true, true, true, true, true], []⟩,
    ⟨.A, false, [true, false, true, false, true, true, true, false, true, true, true, true, true, true], []⟩,
    ⟨.A, false, [true, true, false, true, true, true, false, true, true, true, true, true, true], [true]⟩,
    ⟨.A, false, [true, false, true, true, true, true, true, true], [true, false, true, false, true]⟩,
    ⟨.A, false, [true, true, true, true, true, true], [true, false, true, false, true, true, true, true]⟩,
    ⟨.A, true, [true, true, true, false, true, false, true, true, true, true, true, true], [true]⟩,
    ⟨.A, true, [true, false, true, false, true, true, true, true, true, true], [true, false, true]⟩,
    ⟨.A, true, [true, true, true, false, true, true, true, true, true, true], [false, true]⟩,
    ⟨.A, true, [false, true, false, true, true, true, false, true, true, true, true, true, true], [true]⟩,
    ⟨.A, true, [true, false, true, true, true, true, true, true], [true, false, true, true, true, true]⟩,
    ⟨.A, true, [true, true, true, true, true, true], [false, true, true, true, true]⟩,
    ⟨.B, false, [true, true, true, false, true, false, true, true, true, true, true, true], [true]⟩,
    ⟨.B, false, [true, true, true, true, true, false, true, false, true, true, true, true, true, true], []⟩,
    ⟨.B, false, [true, true, false, true, false, true, true, true, false, true, true, true, true, true, true], []⟩,
    ⟨.B, false, [true, false, true, false, true, true, true, true, true, true], [true, false, true]⟩,
    ⟨.B, false, [true, true, true, false, true, true, true, true, true, true], [true, true, true, true]⟩,
    ⟨.B, false, [false, true, false, true, true, true, false, true, true, true, true, true, true], [true]⟩,
    ⟨.B, false, [true, false, true, true, true, true, true, true], [true, false, true, true, true, true]⟩,
    ⟨.B, true, [true, false, true, true, true, false, true, true, true, true, true, true], [true, true]⟩,
    ⟨.B, true, [true, true, true, false, true, true, true, false, true, true, true, true, true, true], []⟩,
    ⟨.B, true, [true, true, false, true, true, true, true, true, true], [false, true, false, true]⟩,
    ⟨.B, true, [false, true, true, true, true, true, true], [true, true, false, true, false, true]⟩,
    ⟨.B, true, [true, true, true, true, true, true], [false, true, false, true, true, true, true]⟩,
    ⟨.B, true, [true, true, true, true, true, true], [true, true, false, true, false, true, true, true, true]⟩,
    ⟨.B, true, [true, true, true, true, true, true], [true, true, true, true, false, true, false, true, true, true, true]⟩,
    ⟨.B, true, [true, true, true, true, true, true], [true, true, true, true, true, true, false, true, false, true, true, true, true]⟩,
    ⟨.B, true, [true, true, true, true, true, true], [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true]⟩,
    ⟨.C, false, [true, false, true, true, true, false, true, true, true, true, true, true], [false, true]⟩,
    ⟨.C, true, [true, true, false, true, false, true, true, true, true, true, true], [false, true]⟩,
    ⟨.C, true, [true, true, true, true, false, true, false, true, true, true, true, true, true], []⟩,
    ⟨.C, true, [true, false, true, false, true, true, true, false, true, true, true, true, true, true], []⟩,
    ⟨.C, true, [false, true, false, true, true, true, true, true, true], [false, true, false, true]⟩,
    ⟨.C, true, [true, true, false, true, true, true, true, true, true], [false, true, true, true, true]⟩,
    ⟨.C, true, [false, true, true, true, true, true, true], [false, true, false, true, true, true, true]⟩,
    ⟨.D, false, [false, true, true, true, false, true, true, true, true, true, true], [true]⟩,
    ⟨.D, false, [false, true, true, true, true, true, true], [true, true, true, true]⟩,
    ⟨.D, false, [true, true, true, true, true, true], [true, true, true, false, true, false, true]⟩,
    ⟨.D, true, [false, true, false, true, false, true, true, true, true, true, true], [false, true]⟩,
    ⟨.D, true, [false, true, true, true, false, true, true, true, true, true, true], [true, true, true]⟩,
    ⟨.D, true, [false, true, true, true, false, true, false, true, true, true, true, true, true], []⟩,
    ⟨.D, true, [false, false, true, false, true, true, true, false, true, true, true, true, true, true], []⟩,
    ⟨.D, true, [false, true, false, true, true, true, true, true, true], [false, true, true, true, true]⟩,
    ⟨.D, true, [true, true, false, true, true, true, false, true, true, true, true, true, true], [true]⟩,
    ⟨.D, true, [true, false, true, true, true, true, true, true], [true, false, true, false, true]⟩,
    ⟨.D, true, [true, true, true, true, true, true], [true, false, true, false, true, true, true, true]⟩,
    ⟨.D, true, [true, true, true, true, true, true], [true, true, true, false, true, false, true, true, true, true]⟩,
    ⟨.D, true, [true, true, true, true, true, true], [true, true, true, true, true, false, true, false, true, true, true, true]⟩,
    ⟨.D, true, [true, true, true, true, true, true], [true, true, true, true, true, true, true, false, true, false, true, true, true, true]⟩,
    ⟨.E, true, [true, false, true, true, true, false, true, true, true, true, true, true], []⟩,
    ⟨.E, true, [true, false, true, true, true, true, true, true], [true, true, true]⟩,
    ⟨.E, true, [true, true, true, true, true, true], [true, true, false, true, false, true]⟩,
    ⟨.F, false, [true, true, true, false, true, false, true, true, true, true, true, true], []⟩,
    ⟨.F, false, [false, true, false, true, true, true, false, true, true, true, true, true, true], []⟩,
    ⟨.F, false, [true, true, false, true, true, true, true, true, true], [true, false, true]⟩,
    ⟨.F, false, [true, true, true, true, true, true], [true, false, true, true, true, true]⟩,
    ⟨.F, true, [true, true, false, true, false, true, true, true, true, true, true], []⟩,
    ⟨.F, true, [true, false, true, false, true, true, true, true, true, true], [true]⟩,
    ⟨.F, true, [false, true, false, true, true, true, true, true, true], [true, true]⟩,
    ⟨.F, true, [true, false, true, true, true, true, true, true], [false, true, false, true]⟩,
    ⟨.F, true, [false, true, true, true, true, true, true], [true, false, true, false, true]⟩,
    ⟨.F, true, [true, true, true, true, true, true], [false, true, false, true, true, true, true]⟩,
    ⟨.F, true, [true, true, true, true, true, true], [true, false, true, false, true, true, true, true]⟩,
    ⟨.F, true, [true, true, true, true, true, true], [true, true, false, true, false, true, true, true, true]⟩,
    ⟨.F, true, [true, true, true, true, true, true], [true, true, true, false, true, false, true, true, true, true]⟩,
    ⟨.F, true, [true, true, true, true, true, true], [true, true, true, true, false, true, false, true, true, true, true]⟩,
    ⟨.F, true, [true, true, true, true, true, true], [true, true, true, true, true, false, true, false, true, true, true, true]⟩,
    ⟨.F, true, [true, true, true, true, true, true], [true, true, true, true, true, true, false, true, false, true, true, true, true]⟩,
    ⟨.F, true, [true, true, true, true, true, true], [true, true, true, true, true, true, true, false, true, false, true, true, true, true]⟩,
    ⟨.F, true, [true, true, true, true, true, true], [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true]⟩]

/-- The words of short states are no longer than their rank, and no exit of the set is a turn. -/
def also (mem : St → Bool → Nat → Nat → Bool) : Bool :=
  nearAuto.rankOk 16 rank && turns.all fun e => allBelow (fun q =>
    let qf := farAuto.go q e.far
    let qn := nearAuto.cls e.near
    !(mem e.st e.h qf qn && exitAt e.st e.h qf qn)) farAuto.n

def wallTable : ByteArray := tableX trans farAuto nearAuto [.A, .B, .C, .D, .E, .F] num stOf exit .A 300000

def wallCert : Bool := runX trans farAuto nearAuto [.A, .B, .C, .D, .E, .F] num exit .A 300000 also wallTable

end H8646
