/-
Runnable copy of DeepMind's macro steps for 1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OdometerReduction/M_1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_HHH0RD.lean
    (main, commit b4d84c3)
Copyright 2026 Google LLC, Apache License 2.0 (tools/outside/LICENSE-APACHE). Changed: definitions extracted by
tools/outside/dm_extract.py into plain Lean 4.34 without Mathlib; the proofs are left out.

The step function is DeepMind's own `next` (one call is one macro step); the start and the decoding are theirs too.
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

inductive LTok where
  | L0
  | L1
  | L2
  deriving DecidableEq, Repr

def cap : List LTok → Nat
  | [] => 0
  | .L0 :: l => 2 * cap l + 1
  | .L1 :: l => 2 * cap l
  | .L2 :: l => cap l / 2

def ceilLog3 (n : ℕ) : ℕ × ℕ :=
  if n ≤ 1 then
    (0, 1)
  else
    let r := ceilLog3 ((n + 2) / 3)
    (r.1 + 1, 3 * r.2)
termination_by n
decreasing_by omega

def balancedTernShift (c : ℕ) : ℕ × ℕ :=
  let dp := ceilLog3 (2 * c)
  (dp.1, (dp.2 - 1) / 2 + c)

inductive ElemL where
  
  | bin (m1 v : ℕ)
  
  | tri (k : ℕ)
  
  | b0 (k : ℕ)
  
  | b1 (k : ℕ)
deriving Repr

inductive ElemR where
  
  | dbl (k : ℕ)
  
  | tern (d1 x : ℕ)
  
  | b0 (k : ℕ)
  
  | b1 (k : ℕ)
deriving Repr

structure RNode where
  elem : ElemR
  cap : ℕ
  isBlank : Bool
deriving Repr

def topCap : List RNode → ℕ
  | [] => 0
  | nd :: _ => nd.cap

def topBlank : List RNode → Bool
  | [] => true
  | nd :: _ => nd.isBlank

def stepCap (e : ElemR) (pc : ℕ) (pb : Bool) : ℕ × Bool :=
  match e with
  | .b0 _ => (0, false)
  | .b1 _ => (0, false)
  | .dbl k => if pb then (0, true) else (pc / 2 ^ (k + 1), false)
  | .tern d1 x =>
    if pb then (0, true)
    else
      let p3 := 3 ^ (d1 + 1)
      (p3 * pc + (p3 - 1 - x), false)

def mkRNode (e : ElemR) (rest : List RNode) : RNode :=
  let cb := stepCap e (topCap rest) (topBlank rest)
  ⟨e, cb.1, cb.2⟩

inductive BaseState where
  | init
  | fwd (l : List ElemL) (r : List RNode)
  | rev (l : List ElemL) (r : List RNode)
  | halt (l : List ElemL) (r : List RNode)
deriving Repr

def pushBinL (m1 v : ℕ) : List ElemL → List ElemL
  | [] => [.bin m1 v]
  | .bin m0 v0 :: rest => .bin (m1 + m0 + 1) (v + v0 * 2 ^ (m1 + 1)) :: rest
  | .tri k :: rest => .bin m1 v :: .tri k :: rest
  | .b0 k :: rest => .bin m1 v :: .b0 k :: rest
  | .b1 k :: rest => .bin m1 v :: .b1 k :: rest

def pushTriL (k : ℕ) : List ElemL → List ElemL
  | [] => [.tri k]
  | .bin m0 v0 :: rest => .tri k :: .bin m0 v0 :: rest
  | .tri k0 :: rest => .tri (k + k0 + 1) :: rest
  | .b0 k0 :: rest => .tri k :: .b0 k0 :: rest
  | .b1 k0 :: rest => .tri k :: .b1 k0 :: rest

def pushB0L (k : ℕ) : List ElemL → List ElemL
  | [] => []
  | .bin m0 v0 :: rest => .b0 k :: .bin m0 v0 :: rest
  | .tri k0 :: rest => .b0 k :: .tri k0 :: rest
  | .b0 k0 :: rest => .b0 (k + k0 + 1) :: rest
  | .b1 k0 :: rest => .b0 k :: .b1 k0 :: rest

def pushB1L (k : ℕ) : List ElemL → List ElemL
  | [] => [.b1 k]
  | .bin m0 v0 :: rest => .b1 k :: .bin m0 v0 :: rest
  | .tri k0 :: rest => .b1 k :: .tri k0 :: rest
  | .b0 k0 :: rest => .b1 k :: .b0 k0 :: rest
  | .b1 k0 :: rest => .b1 (k + k0 + 1) :: rest

def pushBitL (b : Bool) (es : List ElemL) : List ElemL :=
  if b then
    pushB1L 0 es
  else
    match es with
    | [] => []
    | .bin m0 v0 :: rest => .b0 0 :: .bin m0 v0 :: rest
    | .tri k0 :: rest => .b0 0 :: .tri k0 :: rest
    | .b0 0 :: [] => [.b0 1]
    | .b0 0 :: .bin m0 v0 :: rest => .b0 1 :: .bin m0 v0 :: rest
    | .b0 0 :: .tri 0 :: rest => pushBinL 0 1 rest
    | .b0 0 :: .tri (kw + 1) :: rest => pushBinL 0 1 (.tri kw :: rest)
    | .b0 0 :: .b0 k0 :: rest => .b0 1 :: .b0 k0 :: rest
    | .b0 0 :: .b1 k0 :: rest => .b0 1 :: .b1 k0 :: rest
    | .b0 (k + 1) :: rest => .b0 (k + 2) :: rest
    | .b1 0 :: [] => [.b0 0, .b1 0]
    | .b1 0 :: .bin m0 v0 :: rest => .b0 0 :: .b1 0 :: .bin m0 v0 :: rest
    | .b1 0 :: .tri 0 :: rest => pushBinL 0 0 rest
    | .b1 0 :: .tri (kw + 1) :: rest => pushBinL 0 0 (.tri kw :: rest)
    | .b1 0 :: .b0 k0 :: rest => .b0 0 :: .b1 0 :: .b0 k0 :: rest
    | .b1 0 :: .b1 k0 :: rest => .b0 0 :: .b1 0 :: .b1 k0 :: rest
    | .b1 1 :: [] => pushTriL 0 []
    | .b1 1 :: .bin m0 v0 :: rest => .b0 0 :: .b1 1 :: .bin m0 v0 :: rest
    | .b1 1 :: .tri k0 :: rest => .b0 0 :: .b1 1 :: .tri k0 :: rest
    | .b1 1 :: .b0 0 :: rest => pushTriL 0 rest
    | .b1 1 :: .b0 (kb + 1) :: rest => pushTriL 0 (.b0 kb :: rest)
    | .b1 1 :: .b1 k0 :: rest => .b0 0 :: .b1 1 :: .b1 k0 :: rest
    | .b1 (k + 2) :: rest => .b0 0 :: .b1 (k + 2) :: rest

def pushZerosL : ℕ → List ElemL → List ElemL
  | 0, l => pushBitL false l
  | 1, l => pushBitL false (pushBitL false l)
  | k + 2, l => pushB0L k (pushBitL false (pushBitL false l))

def popBitL : List ElemL → Bool × List ElemL
  | [] => (false, [])
  | .b0 0 :: rest => (false, rest)
  | .b0 (k + 1) :: rest => (false, .b0 k :: rest)
  | .b1 0 :: rest => (true, rest)
  | .b1 (k + 1) :: rest => (true, .b1 k :: rest)
  | .tri 0 :: rest => (false, pushBitL true (pushBitL true (pushBitL false rest)))
  | .tri (k + 1) :: rest =>
    (false, pushBitL true (pushBitL true (pushBitL false (.tri k :: rest))))
  | .bin 0 v :: rest => (false, pushBitL (v % 2 == 0) (pushTriL 0 rest))
  | .bin (m1 + 1) v :: rest =>
    (false, pushBitL (v % 2 == 0) (pushTriL 0 (.bin m1 (v / 2) :: rest)))

def pushDblR (k : ℕ) : List RNode → List RNode
  | [] => [mkRNode (.dbl k) []]
  | ⟨.dbl k0, _, _⟩ :: rest => mkRNode (.dbl (k + k0 + 1)) rest :: rest
  | ⟨.tern d0 x0, c, b⟩ :: rest =>
    let ns := ⟨.tern d0 x0, c, b⟩ :: rest
    mkRNode (.dbl k) ns :: ns
  | ⟨.b0 k0, c, b⟩ :: rest =>
    let ns := ⟨.b0 k0, c, b⟩ :: rest
    mkRNode (.dbl k) ns :: ns
  | ⟨.b1 k0, c, b⟩ :: rest =>
    let ns := ⟨.b1 k0, c, b⟩ :: rest
    mkRNode (.dbl k) ns :: ns

def pushTernR (d1 x : ℕ) : List RNode → List RNode
  | [] => if d1 == 0 && x == 1 then [] else [⟨.tern d1 x, 0, true⟩]
  | ⟨.dbl k0, c, b⟩ :: rest =>
    let ns := ⟨.dbl k0, c, b⟩ :: rest
    mkRNode (.tern d1 x) ns :: ns
  | ⟨.tern d0 x0, _, _⟩ :: rest =>
    mkRNode (.tern (d1 + d0 + 1) (x + x0 * 3 ^ (d1 + 1))) rest :: rest
  | ⟨.b0 k0, c, b⟩ :: rest =>
    let ns := ⟨.b0 k0, c, b⟩ :: rest
    mkRNode (.tern d1 x) ns :: ns
  | ⟨.b1 k0, c, b⟩ :: rest =>
    let ns := ⟨.b1 k0, c, b⟩ :: rest
    mkRNode (.tern d1 x) ns :: ns

def pushB1R (k : ℕ) : List RNode → List RNode
  | [] => [⟨.b1 k, 0, false⟩]
  | ⟨.dbl k0, c, b⟩ :: rest => ⟨.b1 k, 0, false⟩ :: ⟨.dbl k0, c, b⟩ :: rest
  | ⟨.tern d0 x0, c, b⟩ :: rest => ⟨.b1 k, 0, false⟩ :: ⟨.tern d0 x0, c, b⟩ :: rest
  | ⟨.b0 k0, c, b⟩ :: rest => ⟨.b1 k, 0, false⟩ :: ⟨.b0 k0, c, b⟩ :: rest
  | ⟨.b1 k0, _, _⟩ :: rest => ⟨.b1 (k + k0 + 1), 0, false⟩ :: rest

def pushZeroR : List RNode → List RNode
  | [] => []
  | ⟨.dbl k0, c, b⟩ :: rest => ⟨.b0 0, 0, false⟩ :: ⟨.dbl k0, c, b⟩ :: rest
  | ⟨.tern d0 x0, c, b⟩ :: rest => ⟨.b0 0, 0, false⟩ :: ⟨.tern d0 x0, c, b⟩ :: rest
  | ⟨.b0 0, _, _⟩ :: rest => ⟨.b0 1, 0, false⟩ :: rest
  | ⟨.b0 1, _, _⟩ :: rest => ⟨.b0 2, 0, false⟩ :: rest
  | ⟨.b0 2, _, _⟩ :: rest => pushTernR 0 1 rest
  | ⟨.b0 (k + 3), _, _⟩ :: rest => ⟨.b0 (k + 4), 0, false⟩ :: rest
  | ⟨.b1 k0, c, b⟩ :: rest => ⟨.b0 0, 0, false⟩ :: ⟨.b1 k0, c, b⟩ :: rest

def push011R : List RNode → List RNode
  | [] => pushTernR 0 2 []
  | ⟨.dbl k, _, _⟩ :: rest => pushDblR k (push011R rest)
  | ⟨.b0 0, _, _⟩ :: rest => pushTernR 0 2 rest
  | ⟨.b0 (k + 1), _, _⟩ :: rest => pushTernR 0 2 (⟨.b0 k, 0, false⟩ :: rest)
  | ⟨.b1 0, _, _⟩ :: rest => pushTernR 0 0 rest
  | ⟨.b1 (k + 1), _, _⟩ :: rest => pushTernR 0 0 (⟨.b1 k, 0, false⟩ :: rest)
  | ⟨.tern d1 x, _, _⟩ :: rest =>
    let tail : List RNode :=
      Nat.casesOn d1 rest (fun d0 => mkRNode (.tern d0 (x / 3)) rest :: rest)
    if x % 3 = 0 then
      pushDblR 0 (pushB1R 0 tail)
    else if x % 3 = 1 then
      pushTernR 0 2 (pushZeroR (pushZeroR (pushZeroR tail)))
    else
      pushDblR 0 (pushZeroR tail)

def pushBitR (b : Bool) (ns : List RNode) : List RNode :=
  if b then
    pushB1R 0 ns
  else
    match ns with
    | [] => []
    | ⟨.dbl k0, c, b0⟩ :: rest => ⟨.b0 0, 0, false⟩ :: ⟨.dbl k0, c, b0⟩ :: rest
    | ⟨.tern d0 x0, c, b0⟩ :: rest => ⟨.b0 0, 0, false⟩ :: ⟨.tern d0 x0, c, b0⟩ :: rest
    | ⟨.b0 0, _, _⟩ :: rest => ⟨.b0 1, 0, false⟩ :: rest
    | ⟨.b0 1, _, _⟩ :: rest => ⟨.b0 2, 0, false⟩ :: rest
    | ⟨.b0 2, _, _⟩ :: rest => pushTernR 0 1 rest
    | ⟨.b0 (k + 3), _, _⟩ :: rest => ⟨.b0 (k + 4), 0, false⟩ :: rest
    | ⟨.b1 0, c, b0⟩ :: rest => ⟨.b0 0, 0, false⟩ :: ⟨.b1 0, c, b0⟩ :: rest
    | ⟨.b1 1, _, _⟩ :: rest => push011R rest
    | ⟨.b1 2, _, _⟩ :: rest => pushTernR 0 0 rest
    | ⟨.b1 (k + 3), _, _⟩ :: rest => pushTernR 0 0 (⟨.b1 k, 0, false⟩ :: rest)

def popBitR : List RNode → Bool × List RNode
  | [] => (false, [])
  | ⟨.b0 0, _, _⟩ :: rest => (false, rest)
  | ⟨.b0 (k + 1), _, _⟩ :: rest => (false, ⟨.b0 k, 0, false⟩ :: rest)
  | ⟨.b1 0, _, _⟩ :: rest => (true, rest)
  | ⟨.b1 (k + 1), _, _⟩ :: rest => (true, ⟨.b1 k, 0, false⟩ :: rest)
  | ⟨.dbl k, _, _⟩ :: rest =>
    let tail : List RNode :=
      Nat.casesOn k rest (fun k0 => mkRNode (.dbl k0) rest :: rest)
    (false, pushB1R 1 (pushBitR false (pushB1R 1 tail)))
  | ⟨.tern d1 x, _, _⟩ :: rest =>
    let tail : List RNode :=
      Nat.casesOn d1 rest (fun d0 => mkRNode (.tern d0 (x / 3)) rest :: rest)
    if x % 3 = 0 then
      (false, pushB1R 2 tail)
    else if x % 3 = 1 then
      (false, pushZeroR (pushZeroR (pushZeroR tail)))
    else
      (false, pushB1R 1 (pushZeroR tail))

def pushRevElemR : List ElemR → List RNode → List RNode
  | [], r => r
  | .dbl k :: rest, r => pushRevElemR rest (pushDblR k r)
  | .tern d1 x :: rest, r => pushRevElemR rest (pushTernR d1 x r)
  | .b0 _ :: rest, r => pushRevElemR rest r
  | .b1 k :: rest, r => pushRevElemR rest (pushB1R k r)

def drainBlank (c : ℕ) : List RNode :=
  Nat.casesOn c [] fun c0 =>
    let res := balancedTernShift (c0 + 1)
    pushTernR (res.1 - 1) res.2 []

def applyCarry : ℕ → List RNode → Option (List RNode)
  | 0, ns => some ns
  | c + 1, [] => some (drainBlank (c + 1))
  | c + 1, ⟨.dbl k, _, _⟩ :: rest =>
    match applyCarry (2 ^ (k + 1) * (c + 1)) rest with
    | none => none
    | some r' => some (pushDblR k r')
  | c + 1, ⟨.tern d1 x, _, _⟩ :: rest =>
    let p3 := 3 ^ (d1 + 1)
    let tot := x + (c + 1)
    match applyCarry (tot / p3) rest with
    | none => none
    | some r' => some (pushTernR d1 (tot % p3) r')
  | _ + 1, ⟨.b0 _, _, _⟩ :: _ => none
  | _ + 1, ⟨.b1 _, _, _⟩ :: _ => none

def evalLeftChain : List ElemL → ℕ × List ElemR
  | [] => (0, [])
  | .bin m1 v :: rest =>
    let sub := evalLeftChain rest
    (2 ^ (m1 + 1) * sub.1 + v, .dbl m1 :: sub.2)
  | .tri k :: rest =>
    let sub := evalLeftChain rest
    let p3 := 3 ^ (k + 1)
    (sub.1 / p3, .tern k (sub.1 % p3) :: sub.2)
  | .b0 _ :: rest => evalLeftChain rest
  | .b1 _ :: rest => evalLeftChain rest

def fitWordLen (v cap : ℕ) : ℕ :=
  if v = 0 then
    0
  else if v % 2 == 1 then
    if cap == 0 then 0
    else 1 + fitWordLen (v / 2) ((cap - 1) / 2)
  else
    1 + fitWordLen (v / 2) (cap / 2)
termination_by v
decreasing_by all_goals omega

def takeAllL : List ElemL → List ElemL × List ElemL
  | [] => ([], [])
  | .bin m1 v :: rest => let r := takeAllL rest; (.bin m1 v :: r.1, r.2)
  | .tri k :: rest => let r := takeAllL rest; (.tri k :: r.1, r.2)
  | .b0 k :: rest => ([], .b0 k :: rest)
  | .b1 k :: rest => ([], .b1 k :: rest)

def takeFitL : List ElemL → ℕ → List ElemL × List ElemL
  | [], _ => ([], [])
  | .tri k :: rest, cap =>
    let p3 := 3 ^ (k + 1)
    let r := takeFitL rest (p3 * cap + (p3 - 1))
    (.tri k :: r.1, r.2)
  | .bin m1 v :: rest, cap =>
    let m := m1 + 1
    if v ≤ cap then
      let r := takeFitL rest ((cap - v) / 2 ^ m)
      (.bin m1 v :: r.1, r.2)
    else
      let fit := fitWordLen v cap
      if fit == 0 then
        ([], .bin m1 v :: rest)
      else
        let p2f := 2 ^ fit
        ([.bin (fit - 1) (v % p2f)], .bin (m - fit - 1) (v / p2f) :: rest)
  | .b0 k :: rest, _ => ([], .b0 k :: rest)
  | .b1 k :: rest, _ => ([], .b1 k :: rest)

def driveB (l : List ElemL) : List RNode → List ElemL × List RNode
  | [] => (l, [])
  | ⟨.dbl k, _, false⟩ :: rest =>
    let co := topCap rest
    let p2 := 2 ^ (k + 1)
    driveB (pushBinL k (p2 - 1 - co % p2) l) rest
  | ⟨.dbl k, c, true⟩ :: rest => (l, ⟨.dbl k, c, true⟩ :: rest)
  | ⟨.tern d1 _, _, false⟩ :: rest =>
    driveB (pushTriL d1 l) rest
  | ⟨.tern d1 x, c, true⟩ :: rest => (l, ⟨.tern d1 x, c, true⟩ :: rest)
  | ⟨.b0 k, c, b⟩ :: rest => (l, ⟨.b0 k, c, b⟩ :: rest)
  | ⟨.b1 k, c, b⟩ :: rest => (l, ⟨.b1 k, c, b⟩ :: rest)

def sweepB1 (l : List ElemL) : List RNode → List ElemL × List RNode
  | [] => (l, [])
  | ⟨.dbl k, c, b⟩ :: rest => (l, ⟨.dbl k, c, b⟩ :: rest)
  | ⟨.tern d1 x, c, b⟩ :: rest => (l, ⟨.tern d1 x, c, b⟩ :: rest)
  | ⟨.b0 k, c, b⟩ :: rest => (l, ⟨.b0 k, c, b⟩ :: rest)
  | ⟨.b1 k, _, _⟩ :: rest => (pushZerosL k l, rest)

def singleStepB (l : List ElemL) (r : List RNode) : BaseState :=
  let sw := sweepB1 l r
  let l1 := sw.1
  let r1 := sw.2
  let p0 := popBitR r1
  if p0.1 then
    .fwd (pushBitL false l1) p0.2
  else
    let p1 := popBitR p0.2
    let p2 := popBitR p1.2
    if !p1.1 then
      .rev l1 (push011R p2.2)
    else if !p2.1 then
      .halt l1 p2.2
    else
      let p3 := popBitR p2.2
      if !p3.1 then
        .fwd (pushTriL 0 l1) p3.2
      else
        .rev l1 (pushTernR 0 1 p3.2)

def singleStepD (l : List ElemL) (r : List RNode) : BaseState :=
  let p0 := popBitL l
  let p1 := popBitL p0.2
  if !p0.1 then
    if !p1.1 then
      .fwd (pushBitL false (pushBitL true p1.2)) r
    else
      let p2 := popBitL p1.2
      if !p2.1 then
        .rev p2.2 (push011R r)
      else
        let p3 := popBitL p2.2
        if !p3.1 then
          .rev p3.2 (pushTernR 0 0 r)
        else
          let pr := popBitR r
          if !pr.1 then
            .fwd (pushBitL true (pushBitL true (pushBitL false (pushBitL false p3.2))))
              (pushBitR true pr.2)
          else
            .rev (pushBitL true (pushBitL false (pushBitL false p3.2)))
              (pushBitR false (pushBitR false pr.2))
  else
    if !p1.1 then
      .rev p1.2 (pushBitR false (pushBitR false r))
    else
      let p2 := popBitL p1.2
      if !p2.1 then
        .rev p2.2 (push011R r)
      else
        let pr := popBitR r
        .rev (pushBitL false p2.2) (push011R pr.2)

def stepModeB (l : List ElemL) (r : List RNode) : BaseState :=
  match r with
  | [] => singleStepB l []
  | ⟨.dbl k, c, b⟩ :: rest =>
    let r0 := ⟨.dbl k, c, b⟩ :: rest
    if b || 0 < c then
      match applyCarry 1 r0 with
      | some r' => .rev l r'
      | none => singleStepB l r0
    else
      let dr := driveB l r0
      singleStepB dr.1 dr.2
  | ⟨.tern d1 x, c, b⟩ :: rest =>
    let r0 := ⟨.tern d1 x, c, b⟩ :: rest
    if b || 0 < c then
      match applyCarry 1 r0 with
      | some r' => .rev l r'
      | none => singleStepB l r0
    else
      let dr := driveB l r0
      singleStepB dr.1 dr.2
  | ⟨.b0 k, c, b⟩ :: rest => singleStepB l (⟨.b0 k, c, b⟩ :: rest)
  | ⟨.b1 k, c, b⟩ :: rest => singleStepB l (⟨.b1 k, c, b⟩ :: rest)

def runLeftDrain (taken lRem : List ElemL) (r : List RNode) : Option BaseState :=
  match taken with
  | [] => none
  | _ :: _ =>
    let ev := evalLeftChain taken
    match applyCarry ev.1 r with
    | none => none
    | some r1 => some (.rev lRem (pushRevElemR ev.2 r1))

def stepModeD (l : List ElemL) (r : List RNode) : BaseState :=
  match l with
  | [] => singleStepD [] r
  | .bin m1 v :: rest =>
    let l0 := .bin m1 v :: rest
    if topBlank r then
      let sp := takeAllL l0
      match runLeftDrain sp.1 sp.2 r with
      | some bs' => bs'
      | none => singleStepD l0 r
    else
      let cap := topCap r
      let sp := takeFitL l0 cap
      match sp.1 with
      | _ :: _ =>
        match runLeftDrain sp.1 sp.2 r with
        | some bs' => bs'
        | none => singleStepD l0 r
      | [] =>
        if v % 2 == 1 && cap == 0 then
          let dr := driveB (.bin m1 (v - 1) :: rest) r
          singleStepB dr.1 dr.2
        else
          singleStepD l0 r
  | .tri k :: rest =>
    let l0 := .tri k :: rest
    let sp := if topBlank r then takeAllL l0 else takeFitL l0 (topCap r)
    match runLeftDrain sp.1 sp.2 r with
    | some bs' => bs'
    | none => singleStepD l0 r
  | .b0 k :: rest => singleStepD (.b0 k :: rest) r
  | .b1 k :: rest => singleStepD (.b1 k :: rest) r

def stepTotBase : BaseState → BaseState
  | .init => .fwd [.b1 0] []
  | .fwd l r => stepModeB l r
  | .rev l r => stepModeD l r
  | .halt l r => .halt l r

def buildR : List ElemR → List RNode
  | [] => []
  | e :: rest =>
    let tail := buildR rest
    mkRNode e tail :: tail

def popFin (l : List (Fin 2)) : Fin 2 × List (Fin 2) :=
  List.casesOn l (0, []) fun b xs => (b, xs)

def mkCfg (q : Fin 6) (h : Fin 2) (l r : List (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨h, ListBlank.append l default, ListBlank.append r default⟩⟩

def encB (l r : List (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  mkCfg 1 (popFin r).1 l (popFin r).2

def encD (l r : List (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  mkCfg 3 (popFin l).1 (popFin l).2 r

def repBits (u : List (Fin 2)) (k : ℕ) : List (Fin 2) :=
  Nat.rec [] (fun _ ih => u ++ ih) k

def wordBitBits (b : ℕ) : List (Fin 2) :=
  if b % 2 == 1 then [0, 0, 0, 1, 1, 0] else [0, 1, 0, 1, 1, 0]

def wordBits : ℕ → ℕ → List (Fin 2)
  | 0, _ => []
  | m + 1, v => wordBitBits v ++ wordBits m (v / 2)

def digit3Bits (dg : ℕ) : List (Fin 2) :=
  match dg % 3 with
  | 0 => [0, 1, 1, 1]
  | 1 => [0, 0, 0, 0]
  | _ => [0, 1, 1, 0]

def ternBits : ℕ → ℕ → List (Fin 2)
  | 0, _ => []
  | d + 1, x => digit3Bits x ++ ternBits d (x / 3)

def elemLBits : ElemL → List (Fin 2)
  | .bin m1 v => wordBits (m1 + 1) v
  | .tri k => repBits [0, 1, 1, 0] (k + 1)
  | .b0 k => repBits [0] (k + 1)
  | .b1 k => repBits [1] (k + 1)

def toListL : List ElemL → List (Fin 2)
  | [] => []
  | e :: rest => elemLBits e ++ toListL rest

def elemRBits : ElemR → List (Fin 2)
  | .dbl k => repBits [0, 1, 1, 0, 1, 1] (k + 1)
  | .tern d1 x => ternBits (d1 + 1) x
  | .b0 k => repBits [0] (k + 1)
  | .b1 k => repBits [1] (k + 1)

def toListR : List RNode → List (Fin 2)
  | [] => []
  | nd :: rest => elemRBits nd.elem ++ toListR rest

def encodeBase : BaseState → Cfg (Fin 2) (Fin 6)
  | .init => init []
  | .fwd l r => encB (toListL l) (toListR r)
  | .rev l r => encD (toListL l) (toListR r)
  | .halt l r => mkCfg 5 0 (1 :: 0 :: toListL l) (toListR r)

def normElemL : ElemL → ElemL
  | .bin m1 v => .bin m1 (v % 2 ^ (m1 + 1))
  | .tri k => .tri k
  | .b0 k => .b0 k
  | .b1 k => .b1 k

def normElemR : ElemR → ElemR
  | .dbl k => .dbl k
  | .tern d1 x => .tern d1 (x % 3 ^ (d1 + 1))
  | .b0 k => .b0 k
  | .b1 k => .b1 k

inductive State where
  | init
  | fwd (l : List ElemL) (r : List ElemR)
  | rev (l : List ElemL) (r : List ElemR)
  | halt (l : List ElemL) (r : List ElemR)
deriving Repr

def toBaseState : State → BaseState
  | .init => .init
  | .fwd l r => .fwd (l.map normElemL) (buildR (r.map normElemR))
  | .rev l r => .rev (l.map normElemL) (buildR (r.map normElemR))
  | .halt l r => .halt (l.map normElemL) (buildR (r.map normElemR))

def fromBaseState : BaseState → State
  | .init => .init
  | .fwd l r => .fwd l (r.map RNode.elem)
  | .rev l r => .rev l (r.map RNode.elem)
  | .halt l r => .halt l (r.map RNode.elem)

def start : State := .init

def encode (s : State) : Cfg (Fin 2) (Fin 6) :=
  encodeBase (toBaseState s)

def next : State → Option State
  | .init => some (fromBaseState (stepTotBase (toBaseState .init)))
  | .fwd l r => some (fromBaseState (stepTotBase (toBaseState (.fwd l r))))
  | .rev l r => some (fromBaseState (stepTotBase (toBaseState (.rev l r))))
  | .halt _ _ => none

def dmStart := start
def dmStep (s : type_of% dmStart) : Option (type_of% dmStart) := next s
def dmStr (s : type_of% dmStart) : String := cfgStr (encode s)
def dmWid (s : type_of% dmStart) : Nat := cfgWid (encode s)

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
