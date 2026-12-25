import Machine
import TM.DfaPairExit

/-! Two automata (30 states for the left half tape, 38 for the right one, which ends in a stretch of period 2), the
exits, and the test of the set they give. Written by `python3 tools/py/dfapair_exit.py 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB R 2 5 5 5 4 3e5 1e6 LEAN_DIR`; the theorem is in `WallProof.lean`. -/

namespace H726

open TM TM.DfaPair

def num : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

def stOf : Nat → St
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F

def farAuto : Dfa := Dfa.ofString "0 1 29 2 28 3 12 4 6 5 6 5 16 7 25 8 10 9 12 4 13 11 29 8 16 7 29 14 17 15 29 3 29 14 29 18 19 24 29 20 21 24 29 22 21 23 29 29 29 29 29 26 27 24 29 22 29 29 29 29"

def nearAuto : Dfa := Dfa.ofString "0 1 2 37 37 3 4 37 37 5 6 37 37 7 8 37 37 9 10 37 37 11 12 37 37 13 14 15 30 13 16 31 37 17 29 18 19 22 37 20 28 21 19 22 23 25 37 24 28 21 27 26 27 26 37 24 37 37 37 37 37 37 35 32 34 33 27 26 37 24 37 36 28 21 37 37"

/-- Number of cells of a short right half tape, by state of its automaton; 13 stands for "not known to be short". -/
def rankTable : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13]

def rank (q : Nat) : Nat := rankTable.getD q 13

/-- The states of the automata at the turns: state, cell under the head, left half tape, right half tape. -/
def good : List (Nat × Bool × Nat × Nat) :=
  [(0, false, 21, 0), (0, false, 21, 1), (0, false, 21, 3), (0, false, 21, 5), (0, false, 21, 7), (0, false, 21, 9), (0, false, 21, 11), (0, true, 23, 0), (0, true, 23, 2), (0, true, 23, 4), (0, true, 23, 6), (0, true, 23, 8), (0, true, 23, 10), (0, true, 23, 12), (1, false, 22, 0), (1, true, 22, 0), (1, true, 22, 2), (1, true, 22, 4), (1, true, 22, 6), (1, true, 22, 8), (1, true, 22, 10), (1, true, 22, 12), (2, false, 22, 1), (2, false, 22, 3), (2, false, 22, 5), (2, false, 22, 7), (2, false, 22, 9), (2, false, 22, 11), (2, true, 21, 0), (2, true, 21, 2), (2, true, 21, 4), (2, true, 21, 6), (2, true, 21, 8), (2, true, 21, 10), (2, true, 21, 12), (3, true, 22, 1), (3, true, 22, 3), (3, true, 22, 5), (3, true, 22, 7), (3, true, 22, 9), (3, true, 22, 11)]

/-- Exits: the right half tape is short, and the situation is not a turn. -/
def exitAt (s : St) (h : Bool) (qf qn : Nat) : Bool := decide (rank qn < 13) && !good.contains (num s, h, qf, qn)

def exit (s : St) (h : Bool) (ql qr : Nat) : Bool := exitAt s h ql qr

/-- A turn at the right end: state, cell under the head, the nearest cells left of it, all cells right of it (nearest first). -/
structure Turn where
  st : St
  h : Bool
  far : List Bool
  near : List Bool
  deriving DecidableEq

/-- The 41 turns at the end of a long regular stretch. -/
def turns : List Turn :=
   [⟨.A, false, [false, true, false, true, false, true, false], []⟩,
    ⟨.A, false, [false, true, false, true, false, true, false], [true]⟩,
    ⟨.A, false, [false, true, false, true, false, true, false], [true, false, true]⟩,
    ⟨.A, false, [false, true, false, true, false, true, false], [true, false, true, false, true]⟩,
    ⟨.A, false, [false, true, false, true, false, true, false], [true, false, true, false, true, false, true]⟩,
    ⟨.A, false, [false, true, false, true, false, true, false], [true, false, true, false, true, false, true, false, true]⟩,
    ⟨.A, false, [false, true, false, true, false, true, false], [true, false, true, false, true, false, true, false, true, false, true]⟩,
    ⟨.A, true, [true, true, false, true, false, true, false, true], []⟩,
    ⟨.A, true, [true, true, false, true, false, true, false, true], [false, true]⟩,
    ⟨.A, true, [true, true, false, true, false, true, false, true], [false, true, false, true]⟩,
    ⟨.A, true, [true, true, false, true, false, true, false, true], [false, true, false, true, false, true]⟩,
    ⟨.A, true, [true, true, false, true, false, true, false, true], [false, true, false, true, false, true, false, true]⟩,
    ⟨.A, true, [true, true, false, true, false, true, false, true], [false, true, false, true, false, true, false, true, false, true]⟩,
    ⟨.A, true, [true, true, false, true, false, true, false, true], [false, true, false, true, false, true, false, true, false, true, false, true]⟩,
    ⟨.B, false, [true, false, true, false, true, false, true], []⟩,
    ⟨.B, true, [true, false, true, false, true, false, true], []⟩,
    ⟨.B, true, [true, false, true, false, true, false, true], [false, true]⟩,
    ⟨.B, true, [true, false, true, false, true, false, true], [false, true, false, true]⟩,
    ⟨.B, true, [true, false, true, false, true, false, true], [false, true, false, true, false, true]⟩,
    ⟨.B, true, [true, false, true, false, true, false, true], [false, true, false, true, false, true, false, true]⟩,
    ⟨.B, true, [true, false, true, false, true, false, true], [false, true, false, true, false, true, false, true, false, true]⟩,
    ⟨.B, true, [true, false, true, false, true, false, true], [false, true, false, true, false, true, false, true, false, true, false, true]⟩,
    ⟨.C, false, [true, false, true, false, true, false, true], [true]⟩,
    ⟨.C, false, [true, false, true, false, true, false, true], [true, false, true]⟩,
    ⟨.C, false, [true, false, true, false, true, false, true], [true, false, true, false, true]⟩,
    ⟨.C, false, [true, false, true, false, true, false, true], [true, false, true, false, true, false, true]⟩,
    ⟨.C, false, [true, false, true, false, true, false, true], [true, false, true, false, true, false, true, false, true]⟩,
    ⟨.C, false, [true, false, true, false, true, false, true], [true, false, true, false, true, false, true, false, true, false, true]⟩,
    ⟨.C, true, [false, true, false, true, false, true, false], []⟩,
    ⟨.C, true, [false, true, false, true, false, true, false], [false, true]⟩,
    ⟨.C, true, [false, true, false, true, false, true, false], [false, true, false, true]⟩,
    ⟨.C, true, [false, true, false, true, false, true, false], [false, true, false, true, false, true]⟩,
    ⟨.C, true, [false, true, false, true, false, true, false], [false, true, false, true, false, true, false, true]⟩,
    ⟨.C, true, [false, true, false, true, false, true, false], [false, true, false, true, false, true, false, true, false, true]⟩,
    ⟨.C, true, [false, true, false, true, false, true, false], [false, true, false, true, false, true, false, true, false, true, false, true]⟩,
    ⟨.D, true, [true, false, true, false, true, false, true], [true]⟩,
    ⟨.D, true, [true, false, true, false, true, false, true], [true, false, true]⟩,
    ⟨.D, true, [true, false, true, false, true, false, true], [true, false, true, false, true]⟩,
    ⟨.D, true, [true, false, true, false, true, false, true], [true, false, true, false, true, false, true]⟩,
    ⟨.D, true, [true, false, true, false, true, false, true], [true, false, true, false, true, false, true, false, true]⟩,
    ⟨.D, true, [true, false, true, false, true, false, true], [true, false, true, false, true, false, true, false, true, false, true]⟩]

/-- The words of short states are no longer than their rank, and no exit of the set is a turn. -/
def also (mem : St → Bool → Nat → Nat → Bool) : Bool :=
  nearAuto.rankOk 13 rank && turns.all fun e => allBelow (fun q =>
    let qf := farAuto.go q e.far
    let qn := nearAuto.cls e.near
    !(mem e.st e.h qf qn && exitAt e.st e.h qf qn)) farAuto.n

def wallTable : ByteArray := tableX trans farAuto nearAuto [.A, .B, .C, .D, .E, .F] num stOf exit .A 300000

def wallCert : Bool := runX trans farAuto nearAuto [.A, .B, .C, .D, .E, .F] num exit .A 300000 also wallTable

end H726
