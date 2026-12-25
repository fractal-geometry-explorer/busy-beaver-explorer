import Machine
import TM.DfaPairExit

/-! Two automata (129 states for the left half tape, 157 for the right one, which ends in a stretch of period 8), the
exits, and the test of the set they give. Written by `python3 tools/py/dfapair_exit.py 1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA R 8 8 5 8 4 3e5 2e6 LEAN_DIR`; the theorem is in `WallProof.lean`. -/

namespace H98995

open TM TM.DfaPair

def num : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

def stOf : Nat → St
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F

def farAuto : Dfa := Dfa.ofString "0 1 2 60 128 3 128 4 128 5 6 98 67 7 25 8 128 9 10 12 91 11 25 8 128 13 14 33 128 15 18 16 128 17 10 12 128 19 20 44 128 21 31 22 128 23 24 27 67 7 128 26 20 42 128 28 29 33 128 30 48 16 128 32 31 22 128 34 36 35 36 35 74 37 38 16 128 39 20 40 128 41 24 77 128 43 24 46 128 45 24 88 128 47 92 33 128 49 20 50 128 51 24 52 128 53 54 107 128 55 56 118 128 57 112 58 128 59 81 52 128 61 62 128 63 65 128 64 69 128 66 106 128 26 128 68 69 128 128 70 71 128 128 72 73 76 128 32 128 75 90 128 128 23 128 78 79 33 128 80 56 16 82 85 128 83 84 128 128 70 96 86 128 87 10 12 128 89 54 33 128 70 128 68 128 93 94 16 128 95 20 58 128 97 20 42 128 99 100 33 128 101 102 16 128 103 20 104 128 105 24 122 128 9 128 108 109 123 110 111 128 75 38 16 128 113 116 114 128 115 24 27 128 117 31 22 128 119 125 120 128 121 14 33 128 53 128 124 36 35 126 127 128 68 25 8 128 128"

def nearAuto : Dfa := Dfa.ofString "0 1 2 156 156 3 156 4 156 5 156 6 156 7 8 156 156 9 10 156 156 11 156 12 156 13 156 14 156 15 16 156 156 17 18 156 156 19 156 20 156 21 87 22 156 23 24 71 156 25 26 67 156 27 29 28 156 21 156 30 31 77 156 32 33 74 156 34 35 73 156 36 37 38 156 36 156 39 40 46 156 41 42 65 156 43 60 44 156 45 40 46 156 47 48 54 156 49 58 50 156 51 63 52 156 53 48 54 156 55 56 62 156 57 58 50 156 59 60 44 156 61 37 38 56 62 156 64 42 65 156 66 63 52 156 68 69 101 156 70 95 98 156 72 110 121 156 39 156 75 76 79 156 41 156 78 80 84 156 47 156 81 82 83 156 43 156 66 156 85 86 89 156 49 156 88 90 138 156 55 156 91 92 134 156 93 94 133 156 36 156 96 130 97 156 45 156 99 100 103 156 64 156 102 104 108 156 53 156 105 106 107 156 59 156 51 156 109 112 115 156 111 113 118 156 57 156 114 116 117 56 62 156 61 156 45 156 119 120 123 156 64 150 122 124 128 156 53 156 125 126 127 156 59 156 51 148 129 131 132 156 61 156 57 56 62 156 39 156 135 136 137 156 41 156 47 156 139 140 144 156 141 142 143 156 43 156 66 156 145 146 147 156 49 156 55 156 149 58 50 156 151 154 152 156 153 63 52 156 155 60 44 156 156"

/-- Number of cells of a short right half tape, by state of its automaton; 21 stands for "not known to be short". -/
def rankTable : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21]

def rank (q : Nat) : Nat := rankTable.getD q 21

/-- The states of the automata at the turns: state, cell under the head, left half tape, right half tape. -/
def good : List (Nat × Bool × Nat × Nat) :=
  [(0, false, 59, 0), (0, false, 59, 7), (0, false, 59, 15), (1, false, 52, 0), (1, true, 52, 6), (1, true, 52, 14), (1, true, 54, 4), (1, true, 54, 12), (1, true, 54, 20), (1, true, 56, 2), (1, true, 56, 10), (1, true, 56, 18), (2, false, 53, 0), (2, false, 53, 8), (2, false, 53, 16), (2, false, 55, 6), (2, false, 55, 14), (2, true, 56, 5), (2, true, 56, 13), (2, true, 57, 4), (2, true, 57, 12), (2, true, 57, 20), (2, true, 58, 3), (2, true, 58, 11), (2, true, 58, 19), (2, true, 59, 2), (2, true, 59, 10), (2, true, 59, 18), (3, true, 52, 1), (3, true, 52, 9), (3, true, 52, 17), (3, true, 54, 7), (3, true, 54, 15), (4, false, 57, 1), (4, false, 57, 9), (4, false, 57, 17), (4, true, 53, 5), (4, true, 53, 13), (4, true, 55, 3), (4, true, 55, 11), (4, true, 55, 19), (5, true, 58, 0), (5, true, 58, 8), (5, true, 58, 16)]

/-- Exits: the right half tape is short, and the situation is not a turn. -/
def exitAt (s : St) (h : Bool) (qf qn : Nat) : Bool := decide (rank qn < 21) && !good.contains (num s, h, qf, qn)

def exit (s : St) (h : Bool) (ql qr : Nat) : Bool := exitAt s h ql qr

/-- A turn at the right end: state, cell under the head, the nearest cells left of it, all cells right of it (nearest first). -/
structure Turn where
  st : St
  h : Bool
  far : List Bool
  near : List Bool
  deriving DecidableEq

/-- The 44 turns at the end of a long regular stretch. -/
def turns : List Turn :=
   [⟨.A, false, [true, true, true, false, true, false, true, true, true, true, true, false, true, false, true, true], []⟩,
    ⟨.A, false, [true, true, true, false, true, false, true, true, true, true, true, false, true, false, true, true], [true, true, true, true, true, false, true]⟩,
    ⟨.A, false, [true, true, true, false, true, false, true, true, true, true, true, false, true, false, true, true], [true, true, true, true, true, false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.B, false, [true, true, true, true, false, true, false, true, true, true, true, true, false, true, false, true], []⟩,
    ⟨.B, true, [true, true, true, true, false, true, false, true, true, true, true, true, false, true, false, true], [true, true, true, true, false, true]⟩,
    ⟨.B, true, [true, true, true, true, false, true, false, true, true, true, true, true, false, true, false, true], [true, true, true, true, false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.B, true, [false, true, true, true, true, true, false, true, false, true, true, true, true, true, false, true], [true, true, false, true]⟩,
    ⟨.B, true, [false, true, true, true, true, true, false, true, false, true, true, true, true, true, false, true], [true, true, false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.B, true, [false, true, true, true, true, true, false, true, false, true, true, true, true, true, false, true], [true, true, false, true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.B, true, [false, true, false, true, true, true, true, true, false, true, false, true, true, true, true, true], [false, true]⟩,
    ⟨.B, true, [false, true, false, true, true, true, true, true, false, true, false, true, true, true, true, true], [false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.B, true, [false, true, false, true, true, true, true, true, false, true, false, true, true, true, true, true], [false, true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.C, false, [true, true, true, true, true, false, true, false, true, true, true, true, true, false, true, false], []⟩,
    ⟨.C, false, [true, true, true, true, true, false, true, false, true, true, true, true, true, false, true, false], [false, true, true, true, true, true, false, true]⟩,
    ⟨.C, false, [true, true, true, true, true, false, true, false, true, true, true, true, true, false, true, false], [false, true, true, true, true, true, false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.C, false, [true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, false], [true, true, true, true, false, true]⟩,
    ⟨.C, false, [true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, false], [true, true, true, true, false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.C, true, [true, true, true, false, true, false, true, true, true, true, true, false, true, false, true, true], [false, true]⟩,
    ⟨.C, true, [true, true, true, false, true, false, true, true, true, true, true, false, true, false, true, true], [false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.C, true, [true, true, true, false, true, false, true, true, true, true, true, false, true, false, true, true], [false, true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.C, true, [true, true, false, true, false, true, true, true, true, true, false, true, false, true, true, true], [true, false, true]⟩,
    ⟨.C, true, [true, true, false, true, false, true, true, true, true, true, false, true, false, true, true, true], [true, false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.C, true, [true, true, false, true, false, true, true, true, true, true, false, true, false, true, true, true], [true, false, true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.C, true, [true, false, true, false, true, true, true, true, true, false, true, false, true, true, true, true], [true, true, false, true]⟩,
    ⟨.C, true, [true, false, true, false, true, true, true, true, true, false, true, false, true, true, true, true], [true, true, false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.C, true, [true, false, true, false, true, true, true, true, true, false, true, false, true, true, true, true], [true, true, false, true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.C, true, [false, true, false, true, true, true, true, true, false, true, false, true, true, true, true, true], [true, true, true, false, true]⟩,
    ⟨.C, true, [false, true, false, true, true, true, true, true, false, true, false, true, true, true, true, true], [true, true, true, false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.D, true, [true, true, true, true, false, true, false, true, true, true, true, true, false, true, false, true], [true]⟩,
    ⟨.D, true, [true, true, true, true, false, true, false, true, true, true, true, true, false, true, false, true], [true, false, true, true, true, true, true, false, true]⟩,
    ⟨.D, true, [true, true, true, true, false, true, false, true, true, true, true, true, false, true, false, true], [true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.D, true, [false, true, true, true, true, true, false, true, false, true, true, true, true, true, false, true], [true, true, true, true, true, false, true]⟩,
    ⟨.D, true, [false, true, true, true, true, true, false, true, false, true, true, true, true, true, false, true], [true, true, true, true, true, false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.E, false, [true, false, true, false, true, true, true, true, true, false, true, false, true, true, true, true], [true]⟩,
    ⟨.E, false, [true, false, true, false, true, true, true, true, true, false, true, false, true, true, true, true], [true, false, true, true, true, true, true, false, true]⟩,
    ⟨.E, false, [true, false, true, false, true, true, true, true, true, false, true, false, true, true, true, true], [true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.E, true, [true, true, true, true, true, false, true, false, true, true, true, true, true, false, true, false], [true, true, true, false, true]⟩,
    ⟨.E, true, [true, true, true, true, true, false, true, false, true, true, true, true, true, false, true, false], [true, true, true, false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.E, true, [true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, false], [true, false, true]⟩,
    ⟨.E, true, [true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, false], [true, false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.E, true, [true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, false], [true, false, true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, false, true]⟩,
    ⟨.F, true, [true, true, false, true, false, true, true, true, true, true, false, true, false, true, true, true], []⟩,
    ⟨.F, true, [true, true, false, true, false, true, true, true, true, true, false, true, false, true, true, true], [false, true, true, true, true, true, false, true]⟩,
    ⟨.F, true, [true, true, false, true, false, true, true, true, true, true, false, true, false, true, true, true], [false, true, true, true, true, true, false, true, false, true, true, true, true, true, false, true]⟩]

/-- The words of short states are no longer than their rank, and no exit of the set is a turn. -/
def also (mem : St → Bool → Nat → Nat → Bool) : Bool :=
  nearAuto.rankOk 21 rank && turns.all fun e => allBelow (fun q =>
    let qf := farAuto.go q e.far
    let qn := nearAuto.cls e.near
    !(mem e.st e.h qf qn && exitAt e.st e.h qf qn)) farAuto.n

def wallTable : ByteArray := tableX trans farAuto nearAuto [.A, .B, .C, .D, .E, .F] num stOf exit .A 300000

def wallCert : Bool := runX trans farAuto nearAuto [.A, .B, .C, .D, .E, .F] num exit .A 300000 also wallTable

end H98995
