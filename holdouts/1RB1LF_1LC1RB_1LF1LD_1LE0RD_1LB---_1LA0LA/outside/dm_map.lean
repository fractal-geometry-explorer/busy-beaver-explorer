/-
Runnable copy of DeepMind's macro steps for 1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LBHHH_1LA0LA.lean
    (pull request 109, open, commit 3392f63)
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

def rd0 : List (Fin 2) := [0, 0, 0, 0]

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

abbrev Seg := Nat × Bool

def ones : Nat → List Seg
  | 0 => []
  | n + 1 => (1, false) :: ones n

inductive StackMode
  | mBR0
  | mBR1
  | mDR
  | mFL
  | mCL
  | mEL
  deriving DecidableEq, Repr

inductive TokL
  | z
  | o
  | w
  deriving DecidableEq, Repr

inductive TokR
  | o
  | r10
  | rw
  deriving DecidableEq, Repr

def pushO (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.o, d) :: rest => (.o, d + k + 1) :: rest
  | xs => (.o, k) :: xs

def pushW (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.w, d) :: rest => (.w, d + k + 1) :: rest
  | xs => (.w, k) :: xs

def pushZ (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.z, d) :: rest => (.z, d + k + 1) :: rest
  | (.w, 0) :: rest => (.z, k + 1) :: pushO 4 rest
  | (.w, d + 1) :: rest => (.z, k + 1) :: (.o, 4) :: (.w, d) :: rest
  | (.o, d) :: rest =>
      match k with
      | 0 =>
          match d with
          | 4 => pushW 0 rest
          | d' + 5 => (.w, 0) :: (.o, d') :: rest
          | _ => (.z, 0) :: (.o, d) :: rest
      | k' + 1 => (.z, k' + 1) :: (.o, d) :: rest

def pushR10 (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.r10, d) :: rest => (.r10, d + k + 1) :: rest
  | xs => (.r10, k) :: xs

def pushRW (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.rw, d) :: rest => (.rw, d + k + 1) :: rest
  | xs => (.rw, k) :: xs

def bumpR (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] =>
      match k with
      | 0 => [(.r10, 0)]
      | k' + 1 => [(.o, k'), (.r10, 0)]
  | (.o, d0) :: rest =>
      match rest with
      | (.r10, e + 1) :: rest2 =>
          let tail_rw :=
            match e with
            | 0 => pushRW 0 rest2
            | e' + 1 => (.rw, 0) :: (.r10, e') :: rest2
          match d0 + k with
          | 0 => tail_rw
          | m + 1 => (.o, m) :: tail_rw
      | _ => (.o, d0 + k + 1) :: rest
  | (.r10, d0) :: rest =>
      match k, d0 with
      | k' + 1, e + 1 =>
          let tail_rw :=
            match e with
            | 0 => pushRW 0 rest
            | e' + 1 => (.rw, 0) :: (.r10, e') :: rest
          match k' with
          | 0 => tail_rw
          | m + 1 => (.o, m) :: tail_rw
      | _, _ => (.o, k) :: (.r10, d0) :: rest
  | (.rw, d0) :: rest => (.o, k) :: (.rw, d0) :: rest

def sweepOnesFL (ones : ℕ) (restL : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    GuardedStackState StackMode TokL TokR :=
  let q := ones / 2
  let rMid :=
    match q with
    | 0 => R
    | q' + 1 => pushR10 q' R
  if ones % 2 == 0 then
    ⟨.mFL, restL, rMid⟩
  else
    match restL with
    | [] => ⟨.mBR0, [(.o, 0)], rMid⟩
    | (.z, 0) :: rest2 => ⟨.mBR0, pushO 0 rest2, rMid⟩
    | (.z, d1 + 1) :: rest2 => ⟨.mBR0, pushO 0 (pushZ d1 rest2), rMid⟩
    | (.w, 0) :: rest2 => ⟨.mBR0, pushO 5 rest2, rMid⟩
    | (.w, d1 + 1) :: rest2 => ⟨.mBR0, (.o, 5) :: (.w, d1) :: rest2, rMid⟩
    | (.o, d1) :: rest2 => ⟨.mBR0, pushO 0 ((.o, d1) :: rest2), rMid⟩

def stepEL (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match L with
  | [] => some ⟨.mBR1, [(.o, 0)], bumpR 3 R⟩
  | (.o, _) :: _ => none
  | (.w, 0) :: restL => some ⟨.mBR1, pushO 4 restL, bumpR 0 R⟩
  | (.w, d0 + 1) :: restL => some ⟨.mBR1, (.o, 4) :: (.w, d0) :: restL, bumpR 0 R⟩
  | (.z, 0) :: [] => none
  | (.z, 0) :: f :: rest2 => some ⟨.mBR1, f :: rest2, bumpR 0 R⟩
  | (.z, 1) :: restL => some ⟨.mCL, restL, bumpR 1 R⟩
  | (.z, 2) :: restL => some ⟨.mFL, restL, bumpR 2 R⟩
  | (.z, 3) :: (.o, a) :: rest2 => some (sweepOnesFL a rest2 (bumpR 4 R))
  | (.z, 3) :: _ => none
  | (.z, 4) :: restL => some ⟨.mBR1, pushO 0 restL, bumpR 3 R⟩
  | (.z, d0 + 5) :: restL => some ⟨.mBR1, pushO 0 (pushZ d0 restL), bumpR 3 R⟩

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mBR0 =>
      match s.L, s.R with
      | (.o, a + 1) :: restL, (.rw, d) :: restR =>
          let baseL :=
            match a with
            | 0 => restL
            | a' + 1 => (.o, a') :: restL
          let l1 := pushZ 0 baseL
          let l2 :=
            match d with
            | 0 => l1
            | d' + 1 => pushW d' l1
          some ⟨.mBR0, pushO 6 l2, restR⟩
      | _, _ => some ⟨.mCL, s.L, bumpR 0 s.R⟩
  | .mBR1 =>
      match s.R with
      | (.r10, 0) :: restR => some ⟨.mBR0, pushO 0 s.L, restR⟩
      | (.r10, d0 + 1) :: restR => some ⟨.mCL, pushO 0 s.L, bumpR 0 ((.r10, d0) :: restR)⟩
      | (.o, d0) :: (.r10, 0) :: rest2 => some ⟨.mBR0, pushO (d0 + 1) s.L, rest2⟩
      | (.o, d0) :: (.r10, d1 + 1) :: rest2 =>
          some ⟨.mCL, pushO (d0 + 1) s.L, bumpR 0 ((.r10, d1) :: rest2)⟩
      | (.o, d0) :: (.rw, 0) :: rest2 =>
          some ⟨.mCL, pushO (d0 + 3) s.L, bumpR 0 (pushR10 0 rest2)⟩
      | (.o, d0) :: (.rw, d1 + 1) :: rest2 =>
          some ⟨.mCL, pushO (d0 + 3) s.L, bumpR 0 ((.r10, 0) :: (.rw, d1) :: rest2)⟩
      | (.rw, 0) :: restR =>
          some ⟨.mCL, pushO 2 s.L, bumpR 0 (pushR10 0 restR)⟩
      | (.rw, d0 + 1) :: restR =>
          some ⟨.mCL, pushO 2 s.L, bumpR 0 ((.r10, 0) :: (.rw, d0) :: restR)⟩
      | _ => none
  | .mDR =>
      match s.L with
      | [] =>
          match s.R with
          | [] => some ⟨.mEL, [], [(.r10, 0)]⟩
          | (.o, _) :: restR => some ⟨.mDR, [], restR⟩
          | (.r10, 0) :: restR => some ⟨.mCL, [], bumpR 2 restR⟩
          | (.r10, d0 + 1) :: restR => some ⟨.mCL, [], bumpR 2 ((.r10, d0) :: restR)⟩
          | (.rw, 0) :: restR => some ⟨.mFL, [], bumpR 3 (pushR10 0 restR)⟩
          | (.rw, d0 + 1) :: restR => some ⟨.mFL, [], bumpR 3 ((.r10, 0) :: (.rw, d0) :: restR)⟩
      | l0 :: lRest =>
          let L := l0 :: lRest
          match s.R with
          | [] => some ⟨.mEL, L, [(.r10, 0)]⟩
          | (.r10, 0) :: restR => some ⟨.mEL, pushZ 0 L, bumpR 0 restR⟩
          | (.r10, d0 + 1) :: restR => some ⟨.mEL, pushZ 0 L, bumpR 0 ((.r10, d0) :: restR)⟩
          | (.o, d0) :: (.r10, 0) :: rest2 => some ⟨.mEL, pushZ (d0 + 1) L, bumpR 0 rest2⟩
          | (.o, d0) :: (.r10, d1 + 1) :: rest2 =>
              some ⟨.mEL, pushZ (d0 + 1) L, bumpR 0 ((.r10, d1) :: rest2)⟩
          | (.o, d0) :: (.rw, 0) :: rest2 =>
              some ⟨.mEL, pushZ (d0 + 3) L, bumpR 0 (pushR10 0 rest2)⟩
          | (.o, d0) :: (.rw, d1 + 1) :: rest2 =>
              some ⟨.mEL, pushZ (d0 + 3) L, bumpR 0 ((.r10, 0) :: (.rw, d1) :: rest2)⟩
          | (.rw, 0) :: restR =>
              some ⟨.mEL, pushZ 2 L, bumpR 0 (pushR10 0 restR)⟩
          | (.rw, d0 + 1) :: restR =>
              some ⟨.mEL, pushZ 2 L, bumpR 0 ((.r10, 0) :: (.rw, d0) :: restR)⟩
          | _ => none
  | .mEL => stepEL s.L s.R
  | .mFL =>
      match s.L with
      | [] => some ⟨.mBR1, [(.o, 0)], bumpR 0 s.R⟩
      | (.w, d0) :: restL =>
          let r1 := bumpR 1 s.R
          let r2 :=
            match d0 with
            | 0 => r1
            | d0' + 1 => pushRW d0' r1
          some ⟨.mFL, restL, pushR10 1 r2⟩
      | (.o, d0) :: restL => some (sweepOnesFL (d0 + 1) restL s.R)
      | (.z, 0) :: (.o, b) :: rest2 => some (sweepOnesFL b rest2 (bumpR 1 s.R))
      | (.z, 0) :: _ => none
      | (.z, 1) :: restL => some ⟨.mBR1, pushO 0 restL, bumpR 0 s.R⟩
      | (.z, d0 + 2) :: restL => some ⟨.mBR1, pushO 0 (pushZ d0 restL), bumpR 0 s.R⟩
  | .mCL =>
      match s.L with
      | [] => some ⟨.mFL, [], bumpR 0 s.R⟩
      | (.w, d0 + 1) :: restL => some (sweepOnesFL 5 ((.w, d0) :: restL) (bumpR 0 s.R))
      | (.w, 0) :: (.o, a) :: rest2 => some (sweepOnesFL (a + 6) rest2 (bumpR 0 s.R))
      | (.w, 0) :: restL => some (sweepOnesFL 5 restL (bumpR 0 s.R))
      | (.z, 0) :: restL => some ⟨.mFL, restL, bumpR 0 s.R⟩
      | (.z, 1) :: (.o, b) :: rest2 => some (sweepOnesFL b rest2 (bumpR 2 s.R))
      | (.z, 1) :: _ => none
      | (.z, 2) :: restL => some ⟨.mBR1, pushO 0 restL, bumpR 1 s.R⟩
      | (.z, d0 + 3) :: restL => some ⟨.mBR1, pushO 0 (pushZ d0 restL), bumpR 1 s.R⟩
      | (.o, 0) :: [] => some ⟨.mEL, [], bumpR 1 s.R⟩
      | (.o, 0) :: (.w, _) :: _ => none
      | (.o, 0) :: (.z, 0) :: rest2 => some ⟨.mEL, rest2, bumpR 1 s.R⟩
      | (.o, 0) :: (.z, z + 1) :: rest2 => stepEL (pushZ z rest2) (bumpR 1 s.R)
      | (.o, 0) :: (.o, _) :: _ => none
      | (.o, 1) :: [] =>
          match s.R with
          | (.r10, 0) :: restR => some ⟨.mBR1, [(.o, 0)], bumpR 4 restR⟩
          | (.r10, rd0 + 1) :: restR => some ⟨.mBR1, [(.o, 0)], bumpR 4 ((.r10, rd0) :: restR)⟩
          | (.rw, 0) :: restR => some ⟨.mBR1, [(.o, 0)], bumpR 4 (pushR10 0 restR)⟩
          | (.rw, rd0 + 1) :: restR =>
              some ⟨.mBR1, [(.o, 0)], bumpR 4 ((.r10, 0) :: (.rw, rd0) :: restR)⟩
          | (.o, _) :: (.r10, 0) :: rest2 => some ⟨.mDR, [], (.r10, 0) :: rest2⟩
          | (.o, _) :: (.r10, rd1 + 1) :: rest2 =>
              some ⟨.mBR1, [(.o, 0)], bumpR 4 ((.r10, rd1) :: rest2)⟩
          | (.o, _) :: (.rw, 0) :: rest2 => some ⟨.mBR0, [(.o, 6)], rest2⟩
          | (.o, _) :: (.rw, rd1 + 1) :: rest2 => some ⟨.mBR0, [(.o, 6), (.w, rd1)], rest2⟩
          | _ => none
      | (.o, 1) :: f :: rest2 => some ⟨.mDR, pushZ 0 (f :: rest2), bumpR 0 s.R⟩
      | (.o, d0 + 2) :: restL => some ⟨.mDR, pushZ 0 ((.o, d0) :: restL), bumpR 0 s.R⟩

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .z => [0]
    | .o => [1]
    | .w => [0, 1, 1, 1, 1, 1]
  stride _ := 1
  offset _ := 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .o => [1]
    | .r10 => [1, 0]
    | .rw => [1, 1, 1, 0, 1, 0]
  stride _ := 1
  offset _ := 1
  base := []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encGuardedHalf specL s.L
  let r := encGuardedHalf specR s.R
  match s.mode with
  | .mBR0 => l {{1}}> ((0 : Fin 2) >> r)
  | .mBR1 => l {{1}}> r
  | .mDR  => l {{3}}> r
  | .mFL  => l <{{5}} r
  | .mCL  => l <{{2}} r
  | .mEL  => l <{{4}} r

def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR0, [(.o, 0)], []⟩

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
