/-
Runnable copy of DeepMind's macro steps for 1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RD_0LC0LF_1RD1LB_0REHHH_1RA0LC_0LA1LF.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RD_0LC0LF_1RD1LB_0REHHH_1RA0LC_0LA1LF/Proof.lean
    (main, commit b4d84c3)
Copyright 2026 Google LLC, Apache License 2.0 (tools/outside/LICENSE-APACHE). Changed: definitions extracted by
tools/outside/dm_extract.py into plain Lean 4.34 without Mathlib; the proofs are left out.

The step function is DeepMind's own `stepMacro` (one call is one macro step); the start and the decoding are theirs too.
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

abbrev sB : Fin 6 := 0

abbrev sC : Fin 6 := 1

abbrev sD : Fin 6 := 2

inductive MacroMode where
  | mAR
  | mCR
  | mBL
  deriving DecidableEq, Repr

def oWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | o + 1 => 1 :: oWord o

def lWord : ℕ × ℕ → List (Fin 2)
  | (0, o) => oWord o
  | (z + 1, o) => 0 :: lWord (z, o)

def rWord : ℕ × Bool → List (Fin 2)
  | (0, false) => [1, 0]
  | (0, true) => [1, 0, 0]
  | (d + 1, b) => 1 :: rWord (d, b)

def encLeft : List (ℕ × ℕ) → zB
  | [] => default
  | p :: L => lWord p +> encLeft L

def encRight : List (ℕ × Bool) → zB
  | [] => default
  | p :: R => rWord p +> encRight R

def push0L : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (z, o) :: L => (z + 1, o) :: L

def push1L : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (0, o) :: L => (0, o + 1) :: L
  | (z + 1, o) :: L => (0, 0) :: (z, o) :: L

def push10L (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  push1L (push0L L)

def push1LN : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L
  | d + 1, L => push1LN d (push1L L)

def peel1L : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, Lt => push0L Lt
  | o + 1, Lt => (0, o) :: Lt

def normHeadR : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => []
  | [(d, _)] => [(d, false)]
  | p :: q :: R => p :: q :: R

def push100R : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => [(0, false)]
  | p :: R => (0, true) :: p :: R

abbrev MacroState := MacroMode × List (ℕ × ℕ) × List (ℕ × Bool)

def evalMacroCfg : MacroMode → List (ℕ × ℕ) → List (ℕ × Bool) → Cfg (Fin 2) (Fin 6)
  | .mAR, L, R => (encLeft L) {{sB}}> (encRight R)
  | .mCR, L, R => (encLeft L) {{sD}}> (encRight R)
  | .mBL, L, R => (encLeft L) <{{sC}} (encRight R)

def stepFromSF0 : List (ℕ × ℕ) → List (ℕ × Bool) → MacroState
  | (0, o2) :: Lt2, R_pos => (.mAR, peel1L o2 Lt2, (0, false) :: normHeadR R_pos)
  | [], R_pos => (.mCR, [], (0, false) :: normHeadR R_pos)
  | (z2 + 1, o2) :: Lt2, R_pos => (.mCR, (z2, o2) :: Lt2, (0, false) :: normHeadR R_pos)

def stepFromSD0 (L0 : List (ℕ × ℕ)) (d : ℕ) : Bool → List (ℕ × Bool) → MacroState
  | _, [] => (.mAR, push10L (push1LN (d + 1) L0), [])
  | false, p :: Rt' => (.mAR, push10L (push1LN (d + 1) L0), normHeadR (p :: Rt'))
  | true, (d3 + 1, b3) :: Rt3 =>
    (.mAR, push1LN d L0, (0, false) :: (1, false) :: normHeadR ((d3, b3) :: Rt3))
  | true, [(0, _)] => (.mAR, push1LN d L0, [(0, false), (1, false)])
  | true, (0, false) :: p4 :: Rt4 =>
    (.mAR, push1LN d L0, (0, false) :: (1, true) :: normHeadR (p4 :: Rt4))
  | true, (0, true) :: p4 :: Rt4 =>
    (.mBL, push0L (push1L (push10L (push1L (push1L (push0L (push1LN d L0)))))),
      normHeadR (p4 :: Rt4))

def stepMacro : MacroMode → List (ℕ × ℕ) → List (ℕ × Bool) → Option MacroState
  | .mCR, L, [] => some (.mAR, push10L (push1L L), [])
  | .mCR, L, p :: Rt => some (.mBL, L, normHeadR (p :: Rt))
  | .mAR, L, [] => some (.mBL, push0L (push1L L), [])
  | .mAR, _, (_ + 1, _) :: _ => none
  | .mAR, L, [(0, _)] => some (.mAR, push10L (push0L L), [])
  | .mAR, L, (0, false) :: (d2, b2) :: Rt2 => some (stepFromSD0 (push0L L) d2 b2 Rt2)
  | .mAR, L, (0, true) :: p2 :: Rt2 => some (.mAR, push10L (push0L L), normHeadR (p2 :: Rt2))
  | .mBL, (0, 0) :: (0, o2) :: Lt2, R => some (.mAR, peel1L o2 Lt2, push100R R)
  | .mBL, [(0, 0)], [] => some (.mBL, [(1, 0)], [])
  | .mBL, [(0, 0)], p :: Rt => some (.mCR, [], (0, true) :: normHeadR (p :: Rt))
  | .mBL, (0, 0) :: (z2 + 1, o2) :: Lt2, [] =>
    some (.mBL, push0L (push1L ((z2, o2) :: Lt2)), [])
  | .mBL, (0, 0) :: (z2 + 1, o2) :: Lt2, p :: Rt =>
    some (.mCR, (z2, o2) :: Lt2, (0, true) :: normHeadR (p :: Rt))
  | .mBL, (0, o + 1) :: Lt, R => some (stepFromSF0 Lt ((o, false) :: normHeadR R))
  | .mBL, [], [] => some (.mCR, [], [])
  | .mBL, [], (d, b) :: Rt => some (stepFromSD0 [(0, 0)] d b Rt)
  | .mBL, (1, o) :: Lt, R => some (.mCR, peel1L o Lt, (0, false) :: normHeadR R)
  | .mBL, (z + 2, o) :: Lt, [] => some (.mCR, (z, o) :: Lt, [])
  | .mBL, (z + 2, o) :: Lt, (d, b) :: Rt =>
    some (stepFromSD0 (push1L ((z, o) :: Lt)) d b Rt)

instance : Inhabited MacroMode := ⟨.mAR⟩
def dmStart : MacroMode × List (ℕ × ℕ) × List (ℕ × Bool) := (((([.mAR,.mCR,.mBL] : List MacroMode).flatMap fun m => ([[],[(0,0)],[(1,0)],[(0,1)],[(2,0)],[(1,1)],[(0,2)],[(0,0),(0,0)],[(0,1),(0,0)],[(0,0),(1,0)],[(1,0),(0,0)],[(3,0)],[(0,3)]] : List (List (ℕ × ℕ))).flatMap fun l => ([[],[(0,false)],[(0,true)],[(1,false)],[(1,true)],[(0,false),(0,false)],[(0,true),(0,false)],[(0,false),(0,true)],[(2,false)],[(1,false),(0,false)]] : List (List (ℕ × Bool))).map fun r => ((m,l,r) : MacroMode × List (ℕ × ℕ) × List (ℕ × Bool))))[280]!)
def dmStep (s : MacroMode × List (ℕ × ℕ) × List (ℕ × Bool)) : Option (MacroMode × List (ℕ × ℕ) × List (ℕ × Bool)) := stepMacro s.1 s.2.1 s.2.2
def dmStr (s : MacroMode × List (ℕ × ℕ) × List (ℕ × Bool)) : String := cfgStr (evalMacroCfg s.1 s.2.1 s.2.2)
def dmWid (s : MacroMode × List (ℕ × ℕ) × List (ℕ × Bool)) : Nat := cfgWid (evalMacroCfg s.1 s.2.1 s.2.2)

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
