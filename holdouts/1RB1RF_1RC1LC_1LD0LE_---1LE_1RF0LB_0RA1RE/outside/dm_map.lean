/-
Runnable copy of DeepMind's macro steps for 1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1RC1LC_1LD0LE_HHH1LE_1RF0LB_0RA1RE.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1RC1LC_1LD0LE_HHH1LE_1RF0LB_0RA1RE/Proof.lean
    (main, commit b4d84c3)
Copyright 2026 Google LLC, Apache License 2.0 (tools/outside/LICENSE-APACHE). Changed: definitions extracted by
tools/outside/dm_extract.py into plain Lean 4.34 without Mathlib; the proofs are left out.

The step function is DeepMind's own `stepStack` (one call is one macro step); the start and the decoding are theirs too.
Nothing here is a proof. tools/outside/check_maps.py compares the decoded tapes with the machine's own run.

  lean dm_map.lean                                       print the first tapes: state left|head|right (left read outwards)
  lean -c m.c dm_map.lean && leanc -O2 -o m m.c && ./m 60    native run from the start for 60 seconds
-/
-- ---- plain-Lean stand-ins for the tape types of the cryptids library (tools/outside/prelude.lean) ----
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 100000
notation "ℕ" => Nat
/-- half a tape, nearest cell first; blank beyond the end -/
inductive ListBlank (Γ : Type) where
  | nil : ListBlank Γ
  | cons (a : Γ) (l : ListBlank Γ) : ListBlank Γ
deriving DecidableEq
instance {Γ : Type} : Inhabited (ListBlank Γ) := ⟨.nil⟩
instance {Γ : Type} [Repr Γ] : Repr (ListBlank Γ) := ⟨fun _ _ => "LB"⟩
namespace ListBlank
def head {Γ : Type} [Inhabited Γ] : ListBlank Γ → Γ | nil => default | cons a _ => a
def tail {Γ : Type} : ListBlank Γ → ListBlank Γ | nil => .nil | cons _ l => l
def append {Γ : Type} (a : List Γ) (l : ListBlank Γ) : ListBlank Γ := a.reverse.foldl (fun t x => .cons x t) l
def mk {Γ : Type} (a : List Γ) : ListBlank Γ := append a .nil
def nth {Γ : Type} [Inhabited Γ] : ListBlank Γ → Nat → Γ | nil, _ => default | cons a _, 0 => a | cons _ l, n+1 => nth l n
def toListAux {Γ : Type} : ListBlank Γ → List Γ → List Γ | nil, acc => acc | cons a l, acc => toListAux l (a :: acc)
def toList {Γ : Type} (l : ListBlank Γ) : List Γ := (toListAux l []).reverse
end ListBlank
namespace Turing
abbrev ListBlank := _root_.ListBlank
export _root_.ListBlank (cons append)
end Turing
abbrev zB := ListBlank (Fin 2)
abbrev LB := ListBlank (Fin 2)
abbrev ZTape := ListBlank (Fin 2)
structure Tape (Γ : Type) where
  head : Γ
  left : ListBlank Γ
  right : ListBlank Γ
/-- state and tape -/
structure Cfg (Γ Λ : Type) where
  q : Option Λ
  tape : Tape Γ
abbrev Cfg.headRight (q : Fin 6) (l r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) := ⟨some q, ⟨r.head, l, r.tail⟩⟩
abbrev Cfg.headLeft (q : Fin 6) (l r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) := ⟨some q, ⟨l.head, l.tail, r⟩⟩
infixr:67 " >> " => ListBlank.cons
notation:67 s:67 " << " a:68 => ListBlank.cons a s
infixr:67 " +> " => ListBlank.append
notation:67 s:67 " <+ " l:68 => ListBlank.append l s
notation:65 l:66 " {{" q "}}> " r:66 => Cfg.headRight q l r
notation:65 l:66 " <{{" q "}} " r:66 => Cfg.headLeft q l r
instance {α : Type} : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
def init (l : List (Fin 2)) : Cfg (Fin 2) (Fin 6) := Cfg.headRight 0 .nil (ListBlank.mk l)
/-- cells put in front of an encoded half tape, or put there after dropping its first cell -/
inductive HalfTapeView (Γ : Type) where
  | id (p : List Γ)
  | tail (p : List Γ)
deriving Repr
def applyView : HalfTapeView (Fin 2) → ListBlank (Fin 2) → ListBlank (Fin 2)
  | .id p, l => ListBlank.append p l
  | .tail p, l => ListBlank.append p l.tail
/-- a configuration as `state left|head|right`, both halves nearest cell first, without blank ends -/
def cfgStr (c : Cfg (Fin 2) (Fin 6)) : String :=
  let t (l : ListBlank (Fin 2)) := (l.toList.reverse.dropWhile (· == 0)).reverse
  let f (l : ListBlank (Fin 2)) := String.join ((t l).map fun x => if x == 0 then "0" else "1")
  (match c.q with | some q => toString q.val | none => "H") ++ " " ++ f c.tape.left ++ "|" ++ (if c.tape.head == 0 then "0" else "1") ++ "|" ++ f c.tape.right
/-- cells written on both sides of the head -/
def cfgWid (c : Cfg (Fin 2) (Fin 6)) : Nat := c.tape.left.toList.length + c.tape.right.toList.length
/-- write 64 blank cells at the end of a short half tape, so that a rule that reads zeros there applies -/
def padZ (l : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  let rec short : ListBlank (Fin 2) → Nat → Bool | .nil, _ => true | .cons _ _, 0 => false | .cons _ t, n+1 => short t n
  if short l 63 then ListBlank.append (l.toList ++ List.replicate 64 0) .nil else l

/-- `List.rec` that the compiler accepts -/
def dmListRec {α : Type} {β : Type} (b : β) (f : α → List α → β → β) : List α → β
  | [] => b
  | x :: xs => f x xs (dmListRec b f xs)

instance reprFinFun {n : Nat} : Repr (Fin n → Nat) := ⟨fun f _ => repr ((List.finRange n).map f)⟩

abbrev A : Fin 6 := 0
abbrev B : Fin 6 := 1
abbrev C : Fin 6 := 2
abbrev D : Fin 6 := 3
abbrev E : Fin 6 := 4
abbrev F : Fin 6 := 5
namespace SixState
abbrev A : Fin 6 := 0
abbrev B : Fin 6 := 1
abbrev C : Fin 6 := 2
abbrev D : Fin 6 := 3
abbrev E : Fin 6 := 4
abbrev F : Fin 6 := 5
end SixState

structure GuardedStackSpec (Γ : Type) (Tok : Type) where
  word : Tok → List Γ
  stride : Tok → ℕ
  offset : Tok → ℕ
  base : List Γ

def encGuardedHalf {Γ : Type} {Tok : Type} [Inhabited Γ]
    (spec : GuardedStackSpec Γ Tok) (xs : List (Tok × ℕ)) : ListBlank Γ :=
  dmListRec (spec.base +> default)
    (fun f _ ih => ((spec.word f.1) ^ (spec.stride f.1 * f.2 + spec.offset f.1)) +> ih) xs

structure GuardedStackState (StackMode : Type) (TokL : Type) (TokR : Type) where
  mode : StackMode
  L : List (TokL × ℕ)
  R : List (TokR × ℕ)
deriving Repr

inductive StackMode where
  | mAR
  | mER
  | mFR
  | mBL
  | mCL
  | mEL
  deriving DecidableEq, Repr

inductive TokL where
  | O
  | Z1
  | WL
  deriving DecidableEq, Repr

inductive TokR where
  | Z
  | O
  | Z1
  | WR
  deriving DecidableEq, Repr

def specL : GuardedStackSpec (Fin 2) TokL where
  word := fun
    | .O => [1]
    | .Z1 => [0, 1]
    | .WL => [1, 0, 1, 0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word := fun
    | .Z => [0]
    | .O => [1]
    | .Z1 => [0, 1]
    | .WR => [0, 0, 1, 0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def pushWLL : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, (.WL, d) :: rest => (.WL, d + k + 1) :: rest
  | k + 1, L => (.WL, k) :: L

def pushZ1L : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, (.Z1, d) :: rest => (.Z1, d + k + 1) :: rest
  | k + 1, L => (.Z1, k) :: L

def push1L : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, (.O, d) :: rest => (.O, d + k + 1) :: rest
  | k + 1, (.Z1, d + 1) :: rest =>
    let tail := match d with | 0 => rest | d' + 1 => (.Z1, d') :: rest
    let body := pushWLL 1 tail
    match k with
    | 0 => body
    | k' + 1 => (.O, k') :: body
  | k + 1, L => (.O, k) :: L

def push0L : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.O, 0) :: rest => pushZ1L 1 rest
  | (.O, d + 1) :: rest => pushZ1L 1 ((.O, d) :: rest)
  | (.WL, 0) :: rest => pushZ1L 3 rest
  | (.WL, d + 1) :: rest => pushZ1L 3 ((.WL, d) :: rest)
  | (.Z1, d) :: rest => (.Z1, d) :: rest

def push10L : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, [] =>
    match k with
    | 0 => [(.O, 0)]
    | 1 => [(.O, 0), (.Z1, 0)]
    | k' + 2 =>
      match k' with
      | 0 => [(.WL, 0)]
      | j + 1 => [(.WL, 0), (.Z1, j)]
  | k + 1, (.O, 0) :: rest => push1L 1 (pushZ1L (k + 1) rest)
  | k + 1, (.O, d + 1) :: rest => push1L 1 (pushZ1L (k + 1) ((.O, d) :: rest))
  | k + 1, (.WL, 0) :: rest => push1L 1 (pushZ1L (k + 3) rest)
  | k + 1, (.WL, d + 1) :: rest => push1L 1 (pushZ1L (k + 3) ((.WL, d) :: rest))
  | _ + 1, (.Z1, d) :: rest => (.Z1, d) :: rest

def pushWRR : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | k + 1, (.WR, d) :: rest => (.WR, d + k + 1) :: rest
  | k + 1, R => (.WR, k) :: R

def push1R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | k + 1, (.O, d) :: rest => (.O, d + k + 1) :: rest
  | k + 1, R => (.O, k) :: R

def pushZ1R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | k + 1, (.Z1, d) :: rest => (.Z1, d + k + 1) :: rest
  | k + 1, R => (.Z1, k) :: R

def push0R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | _ + 1, [] => []
  | k + 1, (.Z, d) :: rest => (.Z, d + k + 1) :: rest
  | k + 1, (.O, 0) :: rest => push0R k (pushZ1R 1 rest)
  | k + 1, (.O, d + 1) :: rest => push0R k (pushZ1R 1 ((.O, d) :: rest))
  | k + 1, (.Z1, d + 1) :: rest =>
    let tail := match d with | 0 => rest | d' + 1 => (.Z1, d') :: rest
    push0R k (pushWRR 1 tail)
  | k + 1, R => (.Z, k) :: R

def pushBitR (b : Bool) (R : List (TokR × ℕ)) : List (TokR × ℕ) :=
  if b then push1R 1 R else push0R 1 R

def pushBitsR : List Bool → List (TokR × ℕ) → List (TokR × ℕ)
  | [], R => R
  | b :: bs, R => pushBitR b (pushBitsR bs R)

def push010R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | q + 1, R => push0R 1 (push1R 1 (push0R 1 (push010R q R)))

def push001R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | q + 1, R => push0R 1 (push0R 1 (push1R 1 (push001R q R)))

def push100R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | q + 1, R => push1R 1 (push0R 1 (push0R 1 (push100R q R)))

def peelBitR : List (TokR × ℕ) → Bool × List (TokR × ℕ)
  | [] => (false, [])
  | (.Z, 0) :: rest => (false, rest)
  | (.Z, d + 1) :: rest => (false, (.Z, d) :: rest)
  | (.O, 0) :: rest => (true, rest)
  | (.O, d + 1) :: rest => (true, (.O, d) :: rest)
  | (.Z1, 0) :: rest => (false, push1R 1 rest)
  | (.Z1, d + 1) :: rest => (false, push1R 1 ((.Z1, d) :: rest))
  | (.WR, 0) :: rest => (false, pushBitsR [false, true, false, true] rest)
  | (.WR, d + 1) :: rest => (false, pushBitsR [false, true, false, true] ((.WR, d) :: rest))

def enterER (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    GuardedStackState StackMode TokL TokR :=
  match R with
  | (.O, 0) :: rest => ⟨.mBL, L, push0R 1 rest⟩
  | (.O, d + 1) :: rest => ⟨.mBL, L, push0R 1 ((.O, d) :: rest)⟩
  | _ => ⟨.mER, L, R⟩

def enterEL (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    GuardedStackState StackMode TokL TokR :=
  match L with
  | [] => ⟨.mFR, [(.O, 0)], R⟩
  | (.Z1, 0) :: rest => ⟨.mFR, push1L 2 rest, R⟩
  | (.Z1, d + 1) :: rest => ⟨.mFR, push1L 2 ((.Z1, d) :: rest), R⟩
  | _ => ⟨.mEL, L, R⟩

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mAR =>
    match s.R with
    | [] => some ⟨.mBL, s.L, pushBitsR [false, true, true] []⟩
    | (.Z, 0) :: rest =>
      match rest with
      | (.Z1, 0) :: r2 => some ⟨.mCL, s.L, pushBitsR [true, false, false] r2⟩
      | (.WR, 0) :: r2 => some ⟨.mBL, s.L, pushBitsR [false, true, true, true, false, true] r2⟩
      | (.WR, d2 + 1) :: r2 =>
        some ⟨.mBL, s.L, pushBitsR [false, true, true, true, false, true] ((.WR, d2) :: r2)⟩
      | _ => none
    | (.Z, 1) :: rest =>
      let (_, r3) := peelBitR rest
      some ⟨.mBL, s.L, pushBitsR [false, true, true] r3⟩
    | (.Z, 2) :: rest => some ⟨.mBL, s.L, pushBitsR [false, true, true] rest⟩
    | (.Z, d + 3) :: rest => some ⟨.mBL, s.L, pushBitsR [false, true, true] ((.Z, d) :: rest)⟩
    | (.O, 0) :: rest => some ⟨.mFR, push1L 1 s.L, rest⟩
    | (.O, 1) :: rest => some (enterER (push1L 2 s.L) rest)
    | (.O, 2) :: rest => some ⟨.mBL, push1L 2 s.L, push0R 1 rest⟩
    | (.O, d + 3) :: rest => some ⟨.mBL, push1L 2 s.L, push0R 1 ((.O, d) :: rest)⟩
    | (.Z1, d) :: rest =>
      match s.L with
      | [] => some ⟨.mFR, [(.O, 0)], (.Z1, d) :: rest⟩
      | (.Z1, 0) :: restL =>
        some ⟨.mFR, push10L (d + 1) (push1L 2 restL), rest⟩
      | (.Z1, dL + 1) :: restL =>
        some ⟨.mFR, push10L (d + 1) (push1L 2 ((.Z1, dL) :: restL)), rest⟩
      | _ => some ⟨.mEL, s.L, (.Z1, d) :: rest⟩
    | (.WR, 0) :: rest => some ⟨.mCL, s.L, pushBitsR [true, false, false, false, true] rest⟩
    | (.WR, d + 1) :: rest =>
      some ⟨.mCL, s.L, pushBitsR [true, false, false, false, true] ((.WR, d) :: rest)⟩
  | .mER =>
    match s.R with
    | [] => some ⟨.mFR, push1L 1 s.L, []⟩
    | (.Z, 0) :: rest => some ⟨.mFR, push1L 1 s.L, rest⟩
    | (.Z, 1) :: rest => some ⟨.mAR, push0L (push1L 1 s.L), rest⟩
    | (.Z, 2) :: rest =>
      let (_, r3) := peelBitR rest
      let (b4, r4) := peelBitR r3
      let l1 := push0L (push1L 1 s.L)
      if b4 then some ⟨.mCL, l1, pushBitsR [true, false, false] r4⟩
      else some ⟨.mBL, l1, pushBitsR [false, true, true] r4⟩
    | (.Z, 3) :: rest =>
      let (_, r5) := peelBitR rest
      some ⟨.mBL, push0L (push1L 1 s.L), pushBitsR [false, true, true] r5⟩
    | (.Z, 4) :: rest =>
      some ⟨.mBL, push0L (push1L 1 s.L), pushBitsR [false, true, true] rest⟩
    | (.Z, d + 5) :: rest =>
      some ⟨.mBL, push0L (push1L 1 s.L), pushBitsR [false, true, true] ((.Z, d) :: rest)⟩
    | (.O, _) :: _ => none
    | (.Z1, d) :: rest => some (enterER (push1L (2 * (d + 1)) s.L) rest)
    | (.WR, d) :: rest => some ⟨.mFR, pushWLL (d + 1) s.L, rest⟩
  | .mFR =>
    match s.R with
    | [] => some ⟨.mAR, push0L s.L, []⟩
    | (.Z, 0) :: rest => some ⟨.mAR, push0L s.L, rest⟩
    | (.Z, 1) :: rest =>
      let (_, r2) := peelBitR rest
      let (b3, r3) := peelBitR r2
      let l1 := push0L s.L
      if b3 then some ⟨.mCL, l1, pushBitsR [true, false, false] r3⟩
      else some ⟨.mBL, l1, pushBitsR [false, true, true] r3⟩
    | (.Z, 2) :: rest =>
      let (_, r4) := peelBitR rest
      some ⟨.mBL, push0L s.L, pushBitsR [false, true, true] r4⟩
    | (.Z, 3) :: rest =>
      some ⟨.mBL, push0L s.L, pushBitsR [false, true, true] rest⟩
    | (.Z, d + 4) :: rest =>
      some ⟨.mBL, push0L s.L, pushBitsR [false, true, true] ((.Z, d) :: rest)⟩
    | (.O, 0) :: rest => some (enterER (push1L 1 s.L) rest)
    | (.O, 1) :: rest => some ⟨.mBL, push1L 1 s.L, push0R 1 rest⟩
    | (.O, d + 2) :: rest => some ⟨.mBL, push1L 1 s.L, push0R 1 ((.O, d) :: rest)⟩
    | (.Z1, d) :: rest => some ⟨.mFR, push10L (d + 1) s.L, rest⟩
    | (.WR, d) :: rest => some ⟨.mFR, pushWLL (d + 1) s.L, rest⟩
  | .mBL =>
    match s.L with
    | [] =>
      let (b, r1) := peelBitR s.R
      if b then some ⟨.mBL, [], pushBitsR [false, false] r1⟩
      else some (enterEL [] (pushBitsR [true, true] r1))
    | (.O, d) :: rest =>
      let m := d + 1
      let q := m / 3
      let rMid := push001R q s.R
      match m % 3 with
      | 0 => some ⟨.mBL, rest, rMid⟩
      | 1 => some ⟨.mCL, rest, push1R 1 rMid⟩
      | _ => some (enterEL rest (pushBitsR [false, true] rMid))
    | (.WL, d) :: rest => some ⟨.mBL, rest, pushWRR (d + 1) s.R⟩
    | (.Z1, d) :: rest =>
      let (b, r1) := peelBitR s.R
      if b then
        match d with
        | 0 => some ⟨.mCL, rest, pushBitsR [true, false, false] r1⟩
        | 1 => some (enterEL rest (pushBitsR [true, true, true, false, false] r1))
        | 2 => some ⟨.mBL, rest, pushBitsR [false, false, true, false, true, false, false] r1⟩
        | d' + 3 =>
          some ⟨.mBL, rest, push0R 1 (push1R (2 * (d' + 1))
            (pushBitsR [false, true, false, true, false, false] r1))⟩
      else
        some ⟨.mBL, rest, push0R 1 (push1R (2 * (d + 1)) r1)⟩
  | .mCL =>
    match s.L with
    | [] => none
    | (.O, d) :: rest =>
      let m := d + 1
      let q := m / 3
      let rMid := push100R q s.R
      match m % 3 with
      | 0 => some ⟨.mCL, rest, rMid⟩
      | 1 => some (enterEL rest (push0R 1 rMid))
      | _ => some ⟨.mBL, rest, pushBitsR [false, false] rMid⟩
    | (.WL, 0) :: rest =>
      some ⟨.mAR, pushZ1L 1 (push1L 1 (pushZ1L 1 rest)), s.R⟩
    | (.WL, d + 1) :: rest =>
      some ⟨.mAR, pushZ1L 1 (push1L 1 (pushZ1L 1 ((.WL, d) :: rest))), s.R⟩
    | (.Z1, 0) :: rest => some (enterEL rest (push1R 2 s.R))
    | (.Z1, 1) :: rest => some ⟨.mFR, push1L 2 rest, push1R 2 s.R⟩
    | (.Z1, d + 2) :: rest => some ⟨.mFR, push1L 2 ((.Z1, d) :: rest), push1R 2 s.R⟩
  | .mEL =>
    match s.L with
    | (.O, d) :: rest =>
      let m := d + 1
      let q := m / 3
      let rMid := push010R q s.R
      match m % 3 with
      | 0 => some (enterEL rest rMid)
      | 1 => some ⟨.mBL, rest, push0R 1 rMid⟩
      | _ => some ⟨.mCL, rest, pushBitsR [true, false] rMid⟩
    | (.WL, d) :: rest =>
      some ⟨.mBL, rest, pushWRR d (pushBitsR [false, true, true, true, true] s.R)⟩
    | _ => none

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let lbL := encGuardedHalf specL s.L
  let lbR := encGuardedHalf specR s.R
  match s.mode with
  | .mAR => lbL {{(0 : Fin 6)}}> lbR
  | .mER => lbL {{(4 : Fin 6)}}> lbR
  | .mFR => lbL {{(5 : Fin 6)}}> lbR
  | .mBL => lbL <{{(1 : Fin 6)}} lbR
  | .mCL => lbL <{{(2 : Fin 6)}} lbR
  | .mEL => lbL <{{(4 : Fin 6)}} lbR

def s₀ : GuardedStackState StackMode TokL TokR := ⟨.mEL, [(.O, 0)], [(.O, 1)]⟩

def dmStart := s₀
def dmStep (s : type_of% dmStart) : Option (type_of% dmStart) := stepStack s
def dmStr (s : type_of% dmStart) : String := cfgStr (evalStackCfg s)
def dmWid (s : type_of% dmStart) : Nat := cfgWid (evalStackCfg s)

-- ---- running it (tools/outside/main.lean) ----

/-- the largest number written in a text, and the digits it has; digits inside a name (`w1110`) do not count -/
def dmNum (t : String) : Nat × Nat := Id.run do
  let mut best := 0
  let mut most := 0
  let mut n := 0
  let mut digits := 0
  let mut name := false
  for c in t.toList do
    if c.isAlpha || c == '_' then name := true
    else if !c.isDigit then name := false
    if c.isDigit && !name then
      n := if digits < 18 then 10 * n + (c.toNat - 48) else n
      digits := digits + 1
    else
      if digits > most then most := digits
      if n > best then best := n
      n := 0
      digits := 0
  return (max best n, max most digits)

/-- print the tape before each of the first `n` macro steps, as long as the state's numbers stay small -/
def dmShow : Nat → type_of% dmStart → IO Unit
  | 0, _ => pure ()
  | n + 1, s => do
    if (dmNum (reprStr s)).1 > 20000 then return
    IO.println ("C " ++ dmStr s)
    match dmStep s with
    | none => IO.println "STOP"
    | some t => dmShow n t

/-- run until `lim` milliseconds after `t0`: the clock is read once per chunk of macro steps -/
partial def dmLoop (t0 lim chunk n : Nat) (s : type_of% dmStart) : IO Unit := do
  let mut s := s
  for i in [0:chunk] do
    match dmStep s with
    | none =>
      IO.println s!"STOP {n + i} {(dmNum (reprStr s)).2}"
      return
    | some t => s := t
  let now ← IO.monoMsNow
  if now - t0 > lim then
    IO.println s!"RAN {n + chunk} {(dmNum (reprStr s)).2}"
  else
    dmLoop t0 lim (if (now - t0) * 20 < lim then chunk * 2 else chunk) (n + chunk) s

/-- WIDE true: in the first 120 states the tape is at least a hundredth as wide as the state's largest number.
Then RAN macro-steps digits-of-the-largest-number, or STOP if no step applies. -/
def main (a : List String) : IO Unit := do
  let mut s := dmStart
  let mut wide := true
  for _ in [0:120] do
    let k := (dmNum (reprStr s)).1
    if k > 100000 then break
    if dmWid s * 100 < k then wide := false
    match dmStep s with
    | none => break
    | some t => s := t
  IO.println s!"WIDE {wide}"
  dmLoop (← IO.monoMsNow) (a.head!.toNat! * 1000) 1 0 dmStart

#eval dmShow 500 dmStart
