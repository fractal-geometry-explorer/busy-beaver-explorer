/-
Runnable copy of DeepMind's macro steps for 1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1REHHH/SolutionPart0.lean
    (main, commit b4d84c3)
Copyright 2026 Google LLC, Apache License 2.0 (tools/outside/LICENSE-APACHE). Changed: definitions extracted by
tools/outside/dm_extract.py into plain Lean 4.34 without Mathlib; the proofs are left out.

The step function is DeepMind's own `stepSeg31` (one call is one macro step); the start and the decoding are theirs too.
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

structure CCfg (Γ Λ : Type) where
  q : Λ
  cur : Γ
  l : List Γ
  r : List Γ
  deriving DecidableEq, Repr

abbrev CCfg.head {Γ Λ : Type} (c : CCfg Γ Λ) : Γ := c.cur

abbrev CCfg.left {Γ Λ : Type} (c : CCfg Γ Λ) : List Γ := c.l

abbrev CCfg.right {Γ Λ : Type} (c : CCfg Γ Λ) : List Γ := c.r

inductive Mode31 where
  | mAR
  | mDR
  | mAL
  deriving DecidableEq, Repr

abbrev PElem31 := Bool × ℕ

structure SegState31 where
  mode : Mode31
  p : List PElem31
  z : List ℕ
  deriving DecidableEq, Repr

def push0Z : List ℕ → List ℕ
  | [] => []
  | z :: Zs => (z + 1) :: Zs

def addOnes2 : List PElem31 → List PElem31
  | [] => [(false, 1)]
  | (false, d) :: Ps => (false, d + 2) :: Ps
  | (true, d) :: Ps => (false, 1) :: (false, d) :: Ps

def addOnes3 : List PElem31 → List PElem31
  | [] => [(false, 2)]
  | (false, d) :: Ps => (false, d + 3) :: Ps
  | (true, d) :: Ps => (false, 2) :: (false, d) :: Ps

def stepSeg31 (s : SegState31) : Option (SegState31 × ℕ) :=
  match s.mode, s.p, s.z with
  | .mAR, P, [] => some (⟨.mAL, (false, 1) :: P, [0]⟩, 3)
  | .mAR, P, 0 :: Zs => some (⟨.mAL, P, push0Z (push0Z Zs)⟩, 2)
  | .mAR, P, [1] => some (⟨.mAR, (true, 0) :: P, []⟩, 3)
  | .mAR, P, 1 :: 0 :: Zs => some (⟨.mDR, (true, 0) :: P, Zs⟩, 3)
  | .mAR, P, 1 :: (k + 1) :: Zs => some (⟨.mAR, (true, 0) :: P, k :: Zs⟩, 3)
  | .mAR, P, [2] => some (⟨.mAR, (false, 2) :: P, []⟩, 4)
  | .mAR, P, 2 :: 0 :: Zs => some (⟨.mDR, (false, 2) :: P, Zs⟩, 4)
  | .mAR, P, 2 :: (k + 1) :: Zs => some (⟨.mAR, (false, 2) :: P, k :: Zs⟩, 4)
  | .mAR, P, (k + 3) :: Zs => some (⟨.mAL, (false, 1) :: P, 0 :: k :: Zs⟩, 3)
  | .mDR, P, [] => some (⟨.mAL, addOnes2 P, [0]⟩, 4)
  | .mDR, P, [0] => some (⟨.mAR, addOnes3 P, []⟩, 7)
  | .mDR, _, 0 :: 0 :: _ => none
  | .mDR, P, 0 :: 1 :: Zs => some (⟨.mDR, addOnes3 P, Zs⟩, 7)
  | .mDR, P, 0 :: (k + 2) :: Zs => some (⟨.mAR, addOnes3 P, k :: Zs⟩, 7)
  | .mDR, P, [1] => some (⟨.mAR, addOnes3 P, []⟩, 5)
  | .mDR, P, 1 :: 0 :: Zs => some (⟨.mDR, addOnes3 P, Zs⟩, 5)
  | .mDR, P, 1 :: (k + 1) :: Zs => some (⟨.mAR, addOnes3 P, k :: Zs⟩, 5)
  | .mDR, P, (k + 2) :: Zs => some (⟨.mAL, addOnes2 P, 0 :: k :: Zs⟩, 4)
  | .mAL, [], [] => some (⟨.mAL, [(false, 1)], [0]⟩, 3)
  | .mAL, [], [0] => some (⟨.mAR, [(true, 0)], []⟩, 3)
  | .mAL, [], 0 :: 0 :: Zs => some (⟨.mDR, [(true, 0)], Zs⟩, 3)
  | .mAL, [], 0 :: (k + 1) :: Zs => some (⟨.mAR, [(true, 0)], k :: Zs⟩, 3)
  | .mAL, [], [1] => some (⟨.mAR, [(false, 2)], []⟩, 4)
  | .mAL, [], 1 :: 0 :: Zs => some (⟨.mDR, [(false, 2)], Zs⟩, 4)
  | .mAL, [], 1 :: (k + 1) :: Zs => some (⟨.mAR, [(false, 2)], k :: Zs⟩, 4)
  | .mAL, [], (k + 2) :: Zs => some (⟨.mAL, [(false, 1)], 0 :: k :: Zs⟩, 3)
  | .mAL, (false, 0) :: Ps, Z => some (⟨.mAL, Ps, push0Z (push0Z Z)⟩, 2)
  | .mAL, (false, 1) :: Ps, [] => some (⟨.mAR, addOnes3 Ps, []⟩, 8)
  | .mAL, (false, 1) :: Ps, 0 :: Zs => some (⟨.mDR, addOnes3 Ps, Zs⟩, 8)
  | .mAL, (false, 1) :: Ps, (k + 1) :: Zs => some (⟨.mAR, addOnes3 Ps, k :: Zs⟩, 8)
  | .mAL, (false, d + 2) :: Ps, Z => some (⟨.mAL, (false, d) :: Ps, 1 :: Z⟩, 4)
  | .mAL, (true, d) :: Ps, [] => some (⟨.mAL, (false, d + 2) :: Ps, [0]⟩, 3)
  | .mAL, (true, d) :: Ps, [0] => some (⟨.mAR, (true, d + 1) :: Ps, []⟩, 3)
  | .mAL, (true, d) :: Ps, 0 :: 0 :: Zs => some (⟨.mDR, (true, d + 1) :: Ps, Zs⟩, 3)
  | .mAL, (true, d) :: Ps, 0 :: (k + 1) :: Zs => some (⟨.mAR, (true, d + 1) :: Ps, k :: Zs⟩, 3)
  | .mAL, (true, d) :: Ps, [1] => some (⟨.mAR, (false, d + 3) :: Ps, []⟩, 4)
  | .mAL, (true, d) :: Ps, 1 :: 0 :: Zs => some (⟨.mDR, (false, d + 3) :: Ps, Zs⟩, 4)
  | .mAL, (true, d) :: Ps, 1 :: (k + 1) :: Zs => some (⟨.mAR, (false, d + 3) :: Ps, k :: Zs⟩, 4)
  | .mAL, (true, d) :: Ps, (k + 2) :: Zs => some (⟨.mAL, (false, d + 2) :: Ps, 0 :: k :: Zs⟩, 3)

def start143 : SegState31 := ⟨.mAL, [], [0]⟩

def pushOnesAux : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, lb => lb
  | d + 1, lb => ListBlank.cons 1 (pushOnesAux d lb)

def pushOnes (d : ℕ) (lb : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  ListBlank.cons 1 (pushOnesAux d lb)

def pushPTail : PElem31 → ListBlank (Fin 2) → ListBlank (Fin 2)
  | (false, d), lb => pushOnes d lb
  | (true, d), lb => ListBlank.cons 0 (pushOnes d lb)

def encP31 : List PElem31 → ListBlank (Fin 2)
  | [] => default
  | x :: Ps => ListBlank.cons 0 (pushPTail x (encP31 Ps))

def encPTail31 : List PElem31 → ListBlank (Fin 2)
  | [] => default
  | x :: Ps => pushPTail x (encP31 Ps)

def pushZerosOne : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, lb => ListBlank.cons 1 lb
  | k + 1, lb => ListBlank.cons 0 (pushZerosOne k lb)

def encZ31 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | k :: Zs => pushZerosOne k (encZ31 Zs)

def enc31 (s : SegState31) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mAR => ⟨some 0, ⟨(encZ31 s.z).head, encP31 s.p, (encZ31 s.z).tail⟩⟩
  | .mDR => ⟨some 3, ⟨(encZ31 s.z).head, encP31 s.p, (encZ31 s.z).tail⟩⟩
  | .mAL => ⟨some 0, ⟨(encPTail31 s.p).head, (encPTail31 s.p).tail, encZ31 s.z⟩⟩

def mirrorTape {Γ : Type} [Inhabited Γ] (T : Tape Γ) : Tape Γ :=
  ⟨T.head, T.right, T.left⟩

def perm143Inv : Fin 6 → Fin 6
  | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4 | 4 => 5 | 5 => 3

def unmapCfg143 (c : Cfg (Fin 2) (Fin 6)) : Cfg (Fin 2) (Fin 6) :=
  ⟨c.q.map perm143Inv, mirrorTape c.tape⟩

def enc143 (s : SegState31) : Cfg (Fin 2) (Fin 6) := unmapCfg143 (enc31 s)

def dmStart : SegState31 := start143
def dmStep (s : SegState31) : Option (SegState31) := (stepSeg31 s).map (·.1)
def dmStr (s : SegState31) : String := cfgStr (enc143 s)
def dmWid (s : SegState31) : Nat := cfgWid (enc143 s)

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
