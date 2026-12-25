/-
Runnable copy of DeepMind's macro steps for 1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_HHH0LC.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_HHH0LC/Proof.lean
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

inductive SegMode where
  | mAR0
  | mB
  | mCL
  | mDL
  | mAL
deriving Repr

def oWord : ℕ → List (Fin 2)
  | 0 => [1]
  | m + 1 => 1 :: 1 :: oWord m

def oneWord (m : ℕ) : List (Fin 2) := 0 :: oWord m

def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k

def encLeft : List ℕ → ℕ → zB
  | [], b => (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ b) +> default)
  | m :: L, b => oneWord m +> encLeft L b

def encRight : List ℕ → zB
  | [] => default
  | k :: R => zWord k +> encRight R

abbrev SegState := SegMode × List ℕ × ℕ × List ℕ

def evalSegCfg : SegMode → List ℕ → ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mAR0, L, b, R => (applyView (.id []) (encLeft L b)) {{0}}> (applyView (.id []) (encRight R))
  | .mB, L, b, R => (applyView (.tail []) (encLeft L b)) {{1}}> (applyView (.id []) (encRight R))
  | .mCL, L, b, R => (applyView (.tail []) (encLeft L b)) <{{2}} (applyView (.id []) (encRight R))
  | .mDL, L, b, R => (applyView (.tail []) (encLeft L b)) <{{3}} (applyView (.id []) (encRight R))
  | .mAL, L, b, R => (applyView (.tail []) (encLeft L b)) <{{0}} (applyView (.id []) (encRight R))

def push11L : List ℕ → ℕ → List ℕ × ℕ
  | [], b => ([], b + 2)
  | m :: L, b => ((m + 1) :: L, b)

def push0R : List ℕ → List ℕ
  | [] => []
  | k :: R => (k + 1) :: R

def push0Iter : ℕ → List ℕ → List ℕ
  | 0, R => R
  | n + 1, R => push0Iter n (push0R R)

def stepMacro : SegMode → List ℕ → ℕ → List ℕ → Option SegState
  | .mAR0, L, b, [] => some (.mB, 0 :: L, b, [])
  | .mAR0, L, b, 0 :: R =>
    let lb := push11L L b
    some (.mB, lb.1, lb.2, R)
  | .mAR0, L, b, (k + 1) :: R => some (.mB, 0 :: L, b, k :: R)
  | .mB, L, b, [] => some (.mAL, L, b, [0, 0])
  | .mB, L, b, 0 :: R => some (.mAR0, L, b, R)
  | .mB, L, b, 1 :: R => some (.mDL, L, b, 0 :: push0R R)
  | .mB, L, b, (k + 2) :: R => some (.mAL, L, b, 0 :: 0 :: k :: R)
  | .mCL, [], 0, R => some (.mB, [], 1, 0 :: 0 :: R)
  | .mCL, [], b + 1, R => some (.mB, [], 1, 0 :: 0 :: push0Iter (b + 1) R)
  | .mCL, 0 :: L, b, R => some (.mDL, L, b, 0 :: push0R R)
  | .mCL, (m + 1) :: L, b, R => some (.mCL, m :: L, b, push0R (push0R R))
  | .mDL, [], 0, R => some (.mB, [], 1, 0 :: R)
  | .mDL, [], 1, R => some (.mAL, [], 0, 0 :: 0 :: R)
  | .mDL, [], b + 2, R => some (.mAR0, [], b, push0R R)
  | .mDL, 0 :: L, b, R => some (.mAL, L, b, 0 :: 0 :: R)
  | .mDL, (m + 1) :: L, b, R => some (.mAR0, m :: L, b, push0R R)
  | .mAL, [], 0, R => some (.mB, [], 1, R)
  | .mAL, [], 1, R => some (.mB, [], 2, R)
  | .mAL, [], 2, _ => none
  | .mAL, [], b + 3, R => some (.mCL, [], b, 1 :: push0R R)
  | .mAL, 0 :: L, b, R =>
    let lb := push11L L b
    some (.mB, lb.1, lb.2, R)
  | .mAL, 1 :: L, b, R => some (.mDL, L, b, 0 :: 1 :: push0R R)
  | .mAL, (m + 2) :: L, b, R => some (.mCL, m :: L, b, 2 :: push0R R)

def dmStart := ((.mB, [], 1, []) : (SegMode) × (List ℕ) × (ℕ) × (List ℕ))
def dmStep (s : type_of% dmStart) : Option (type_of% dmStart) := stepMacro s.1 s.2.1 s.2.2.1 s.2.2.2
def dmStr (s : type_of% dmStart) : String := cfgStr (evalSegCfg s.1 s.2.1 s.2.2.1 s.2.2.2)
def dmWid (s : type_of% dmStart) : Nat := cfgWid (evalSegCfg s.1 s.2.1 s.2.2.1 s.2.2.2)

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
