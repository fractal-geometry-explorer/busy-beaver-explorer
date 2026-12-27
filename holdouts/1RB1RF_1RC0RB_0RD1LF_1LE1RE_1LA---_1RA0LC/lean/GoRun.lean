import TM.RLE
import Machine

/-!
# The run as a program on short lists of numbers

The tape at a frame `L (10)^p D> 0 (10)^r R` is kept as the numbers `p`, `r` and two lists of runs of pairs:

* on the left, nearest first, `(c, n)` is a separator above a run of `n` pairs: `0` for `c = 0`, `1^(2c-1)` for `c > 0`;
* on the right `(b, s)` is a separator `b` and a run of `s` pairs behind it.

`frame` goes from one frame to the next.  It works on the numbers only: `inner` makes all inner cycles at once and
then uses what the two runs have left (0 or 1 pair each) to pick a rule.  What no rule covers (short runs, two runs used
up together) is returned as `stuck` or `mid`, and `bridge` takes such a tape to the next frame with the verified
run-length simulator of `TM/RLE.lean`.  The last argument counts steps (a lower bound).

This file is the program alone; `lean/GoProof.lean` proves that it follows the machine.
-/

namespace H131324

open TM

abbrev Lefts := List (Nat × Nat)
abbrev Rights := List (Bool × Nat)

/-- Where a piece of the run ends. -/
inductive Res where
  /-- At the frame `L (10)^p D> 0 (10)^r R`. -/
  | frame (L : Lefts) (p r : Nat) (R : Rights) (acc : Nat)
  /-- At the same tape, which no rule covers. -/
  | stuck (L : Lefts) (p r : Nat) (R : Rights) (acc : Nat)
  /-- Between inner cycles, at `L (10)^p (11)^m C> 1 0 0 (10)^r R`, which no rule covers. -/
  | mid (L : Lefts) (p m r : Nat) (R : Rights) (acc : Nat)

/-- With `L` on the left: the runs on the right are carried over, one after the other, and a new chain starts.
`ones = 0`: the head is just after a run of `k` pairs; `ones > 0`: also `0 0 1^(2 ones)` stands behind that run.
`none`: a run is too short for the rules. -/
def carry (L : Lefts) (k ones acc : Nat) : Rights → Option Res
  | [] =>
    if ones = 0 then if 3 ≤ k then some (.frame L (k - 1) 11 [] acc) else none
    else if 5 ≤ ones ∧ 1 ≤ k then some (.frame L (k + ones + 1) 11 [] acc) else none
  | (b, s) :: R =>
    if k = 0 then none
    else if ones = 0 then
      if b then if 2 ≤ s then carry ((0, k + 1) :: L) (s - 1) 0 acc R else none
      else if 1 ≤ s then carry L k (s + 1) acc R else none
    else if ones < 3 then none
    else if b then if 4 ≤ s then carry ((0, ones + 3) :: (1, k - 1) :: L) (s - 3) 0 acc R else none
      else if 3 ≤ s then carry ((1, k - 1) :: L) (ones + 2) (s - 1) acc R else none

/-- The left run is used up, with `p ≤ 1` of its pairs left: the separator below it goes. -/
def leftUp (L : Lefts) (p m r : Nat) (R : Rights) (acc : Nat) : Option Res :=
  match L with
  | [] =>
    if p = 0 then some (.frame [] 0 (m + 2) ((true, r - 1) :: R) acc)
    else if 3 ≤ r then some (.frame [] 0 (m + 4) ((false, r - 2) :: R) acc) else none
  | (_, 0) :: _ => none
  | (0, n) :: L =>
    if p = 0 then some (.frame L n (m + 2) ((true, r - 1) :: R) acc)
    else if 3 ≤ r then some (.frame L n (m + 4) ((false, r - 2) :: R) acc) else none
  | (j + 1, n) :: L =>
    if p = 0 then some (.frame L n (m + j + 1) ((false, r) :: R) acc)
    else some (.frame L n (m + j + 3) ((true, r - 1) :: R) acc)

/-- The right run is used up, with `r ≤ 1` of its pairs left: `inl` gives the tape on which the inner cycles go on
(`p`, `m`, `r` and the runs behind), `inr` a frame. -/
def rightUp (L : Lefts) (p m r : Nat) (R : Rights) (acc : Nat) : Option ((Nat × Nat × Nat × Rights) ⊕ Res) :=
  match R with
  | [] => if p < 2 then none else some (.inr (.frame L (p - 1) (if r = 0 then m + 4 else m + 7) [] acc))
  | (true, s) :: R' =>
    if r = 0 then
      if 1 ≤ p ∧ 4 ≤ s then (carry ((m + 3, p - 1) :: L) (s - 1) 0 acc R').map .inr else none
    else match R' with
      | [] => if 4 ≤ p ∧ 1 ≤ s then some (.inr (.frame L (p - 3) (m + s + 8) [] acc)) else none
      | (b, u) :: R'' =>
        if 5 ≤ p ∧ 1 ≤ s ∧ 3 ≤ u then
          some (.inl (if b then (p - 3, m + s + 6, u - 1, R'') else (p - 4, m + s + 8, u - 2, R'')))
        else none
  | (false, s) :: R' =>
    if p < 3 ∨ s = 0 then none else
    match R' with
    | [] =>
      if r = 0 then some (.inr (.frame L (p - 2) (m + s + 6) [] acc)) else some (.inl (p - 2, m + 4, s + 2, []))
    | (b, u) :: R'' =>
      if u < 3 then none
      else if r = 0 then
        some (.inl (if b then (p - 2, m + s + 4, u - 1, R'') else (p - 3, m + s + 6, u - 2, R'')))
      else some (.inl (if b then (p - 2, m + s + 7, u - 3, R'') else (p - 1, m + s + 5, u - 2, R'')))

/-- All inner cycles from `L (10)^p (11)^m C> 1 0 0 (10)^r R` at once, then what is left decides. -/
def inner (L : Lefts) : Nat → Nat → Nat → Nat → Rights → Nat → Res
  | 0, p, m, r, R, acc => .mid L p m r R acc
  | fuel + 1, p, m, r, R, acc =>
    let t := min p r / 2
    let acc := if t < 100000 then acc else acc + t * (8 * m + 16 * t)
    let p := p - 2 * t
    let r := r - 2 * t
    let m := m + 4 * t
    if r < 2 then
      match rightUp L p m r R acc with
      | none => .mid L p m r R acc
      | some (.inr x) => x
      | some (.inl (p', m', r', R')) => inner L fuel p' m' r' R' acc
    else (leftUp L p m r R acc).getD (.mid L p m r R acc)

/-- The next frame. -/
def next (L : Lefts) (p r : Nat) (R : Rights) (acc : Nat) : Res :=
  if 2 ≤ p ∧ 1 ≤ r then inner L 100 (p - 2) 2 (r - 1) R acc
  else match L with
    | [] => if p = 0 ∧ 3 ≤ r then (carry [] r 0 acc R).getD (.stuck L p r R acc) else .stuck L p r R acc
    | _ => .stuck L p r R acc

/-! ## The tapes no rule covers -/

/-- `n` cells `b` in front of a side written with single cells and the word `[a, !a]`, pairs formed as they appear. -/
def putCells (a b : Bool) (n : Nat) (s : Side) : Side :=
  if n = 0 then s
  else match s with
    | [] => if b then if a then rcons [true] (n - 1) [([true, false], 1)] else [([true], n)] else []
    | ([c], k + 1) :: s' =>
      if b = c then ([b], n + (k + 1)) :: s'
      else if b = a then rcons [b] (n - 1) (rconsM [a, !a] 1 (rcons [c] k s'))
      else ([b], n) :: s
    | _ => ([b], n) :: s

def putWord (a : Bool) : List Bool → Side → Side
  | [], s => s
  | b :: w, s => putCells a b 1 (putWord a w s)

def putWords (a : Bool) (w : List Bool) : Nat → Side → Side
  | 0, s => s
  | n + 1, s => putWord a w (putWords a w n s)

/-- `w^n` in front of such a side. -/
def putRun (a : Bool) (w : List Bool) (n : Nat) (s : Side) : Side :=
  if w = [a, !a] then rconsM w n s
  else if w = [!a, a] ∧ 0 < n then putCells a (!a) 1 (rconsM [a, !a] (n - 1) (putCells a a 1 s))
  else match w with
    | [b] => putCells a b n s
    | [b, c] => if b = c then putCells a b (2 * n) s else putWords a w n s
    | _ => putWords a w n s

/-- A side written with single cells and the word `[a, !a]`. -/
def tidy (a : Bool) : Side → Side
  | [] => []
  | (w, n) :: s => putRun a w n (tidy a s)

def readLefts : Side → Option Lefts
  | [] => some []
  | ([false], 1) :: ([false, true], n) :: s => (readLefts s).map ((0, n) :: ·)
  | ([true], k) :: ([false, true], n) :: s => if k % 2 = 1 then (readLefts s).map ((k / 2 + 1, n) :: ·) else none
  | _ => none

def readLeft : Side → Option (Nat × Lefts)
  | [] => some (0, [])
  | ([false, true], p) :: s => (readLefts s).map ((p, ·))
  | _ => none

def readRights : Side → Option Rights
  | [] => some []
  | ([b], 1) :: ([true, false], n) :: s => (readRights s).map ((b, n) :: ·)
  | _ => none

def readRight : Side → Option (Nat × Rights)
  | ([true, false], r) :: s => (readRights s).map ((r, ·))
  | _ => none

/-- The numbers of a frame, if the tape is one. -/
def readFrame (c : RCfg St) (acc : Nat) : Option Res :=
  if c.st = .D ∧ (pop c.r).1 = false then
    match readLeft (tidy false c.l), readRight (tidy true (pop c.r).2) with
    | some (p, L), some (r, R) => some (.frame L p r R acc)
    | _, _ => none
  else none

def words : List (List Bool) := [[true, false], [false, true], [true, true]]

/-- Move until the next frame. -/
def bridge : Nat → RCfg St → Nat → Option Res
  | 0, _, _ => none
  | fuel + 1, c, acc =>
    match move trans words (fun _ => none) c with
    | none => none
    | some (c', _) =>
      match readFrame c' acc with
      | some x => some x
      | none => bridge fuel c' acc

def writeLefts : Lefts → Side
  | [] => []
  | (0, n) :: L => ([false], 1) :: rcons [false, true] n (writeLefts L)
  | (j + 1, n) :: L => ([true], 1) :: rcons [true, true] j (rcons [false, true] n (writeLefts L))

def writeRights : Rights → Side
  | [] => []
  | (b, n) :: R => ([b], 1) :: rcons [true, false] n (writeRights R)

/-- The run: `true` once at least `target` steps are made. -/
def go (target : Nat) : Nat → Lefts → Nat → Nat → Rights → Nat → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, L, p, r, R, acc =>
    let step (x : Option Res) : Bool :=
      match x with
      | some (.frame L p r R acc) => if target ≤ acc then true else go target fuel L p r R acc
      | _ => false
    match next L p r R acc with
    | .frame L p r R acc => if target ≤ acc then true else go target fuel L p r R acc
    | .stuck L p r R acc => step (bridge 2000
        ⟨rcons [false, true] p (writeLefts L), ([false], 1) :: rcons [true, false] r (writeRights R), .D⟩ acc)
    | .mid L p m r R acc => step (bridge 2000
        ⟨rcons [true, true] m (rcons [false, true] p (writeLefts L)),
          pushCells [true, false, false] (rcons [true, false] r (writeRights R)), .C⟩ acc)

end H131324
