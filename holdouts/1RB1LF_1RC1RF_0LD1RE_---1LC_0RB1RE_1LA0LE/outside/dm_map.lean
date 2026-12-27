/-
Runnable copy of DeepMind's macro steps for 1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1LF_1RC1RF_0LD1RE_HHH1LC_0RB1RE_1LA0LE.lean
    (main, commit b4d84c3)
Copyright 2026 Google LLC, Apache License 2.0 (tools/outside/LICENSE-APACHE). Changed: definitions extracted by
tools/outside/dm_extract.py into plain Lean 4.34 without Mathlib; the proofs are left out.

The step function is DeepMind's own `highLevelNext` (one call is one macro step); the start and the decoding are theirs too.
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

abbrev left_bcd (b c d : ℕ) : ListBlank (Fin 2) :=
  ListBlank.append (([1] : List (Fin 2)) ^ b)
    (ListBlank.append (([0, 1] : List (Fin 2)) ^ c)
      (ListBlank.append (([1] : List (Fin 2)) ^ d) default))

def cfg_C (a b c d : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight C (left_bcd b c d)
    (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 0
      (ListBlank.append (([1, 0] : List (Fin 2)) ^ a)
        (ListBlank.cons 1 default)))))

def cfg_8 (a u b c d : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight A
    (ListBlank.cons 0 (ListBlank.append (([1, 0] : List (Fin 2)) ^ u)
      (ListBlank.cons 1 (left_bcd b c d))))
    (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1
      (ListBlank.append (([1, 1] : List (Fin 2)) ^ a) default)))))

def cfg_57 (a u b c d : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight A
    (ListBlank.cons 0 (ListBlank.append (([1, 0] : List (Fin 2)) ^ u)
      (ListBlank.cons 1 (left_bcd b c d))))
    (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1
      (ListBlank.append (([1, 1] : List (Fin 2)) ^ a) default))))

def cfg_89 (a k b c d : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight E (left_bcd b c d)
    (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1
      (ListBlank.append (([1, 1] : List (Fin 2)) ^ a)
        (ListBlank.cons 1 (ListBlank.cons 0
          (ListBlank.append (([1, 0] : List (Fin 2)) ^ k)
            (ListBlank.cons 1 default))))))))

def cfg_101 (a k u b c d : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight E
    (ListBlank.cons 1 (ListBlank.cons 0
      (ListBlank.append (([1, 0] : List (Fin 2)) ^ u)
        (ListBlank.cons 1 (left_bcd b c d)))))
    (ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1
      (ListBlank.append (([1, 1] : List (Fin 2)) ^ a)
        (ListBlank.cons 1 (ListBlank.cons 0
          (ListBlank.append (([1, 0] : List (Fin 2)) ^ k)
            (ListBlank.cons 1 default))))))))

inductive State where
  
  | C (a b c d : ℕ)
  
  | W (k b c d : ℕ)
  
  | M (k u b c d : ℕ)
  
  | S (a b c d : ℕ)
  
  | R (a b c d : ℕ)
deriving Repr

def encode : State → Cfg (Fin 2) (Fin 6)
  | .C a b c d => cfg_C a b c d
  | .W k b c d => cfg_89 0 k b c d
  | .M k u b c d => cfg_101 0 k u b c d
  | .S a b c d => cfg_57 a 0 b c d
  | .R a b c d => cfg_8 a 0 b c d

inductive HighLevelState where
  
  | C0 (a b : ℕ)
  
  | C1 (a b c : ℕ)
  deriving DecidableEq, Repr

def highLevelStart : HighLevelState := .C0 0 3

def toState : HighLevelState → State
  | .C0 a b => .C a b 0 0
  | .C1 a b c => .C a b c 1

def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)

def evalR (a b c : ℕ) (d1 : Bool) : Option HighLevelState :=
  if b = 0 then
    if !d1 then some (.C0 0 (2 * a + 7))
    else some (.C0 0 (2 * (a + c) + 5))
  else if b = 1 then
    if !d1 then some (.C0 0 (2 * a + 5))
    else if c = 0 then none
    else some (.C1 0 (2 * a + 5) c)
  else if b = 2 then
    if !d1 then none
    else some (.C0 (a + c + 3) 0)
  else
    if !d1 then some (.C0 (a + 3) (b - 3))
    else some (.C1 (a + 3) (b - 3) c)

def evalS (a b c : ℕ) (d1 : Bool) : Option HighLevelState :=
  if b = 0 then
    if !d1 then some (.C0 (a + 2) 0)
    else some (.C0 0 (2 * (a + c) + 4))
  else if b = 1 then
    if !d1 then some (.C0 0 (2 * a + 4))
    else if c = 0 then evalR (a + 1) 0 0 false
    else some (.C1 0 (2 * a + 4) c)
  else
    evalR (a + 1) (b - 2) c d1

def evalM (k u b c : ℕ) (d1 : Bool) : Option HighLevelState :=
  if k = 0 then
    evalS (u + 2) b c d1
  else
    let k' := k - 1
    if b = 0 then
      if !d1 then
        if k = 1 then some (.C1 0 0 (u + 5))
        else if k = 2 then some (.C1 0 3 (u + 5))
        else if k = 3 then some (.C1 0 4 (u + 5))
        else if k = 4 then some (.C1 2 2 (u + 5))
        else if k = 5 then evalS 0 5 (u + 5) true
        else evalM (k - 6) 0 3 (u + 5) true
      else
        if k' = 0 then some (.C0 2 (2 * (u + c) + 6))
        else if k' = 1 then evalS 0 (2 * (u + c) + 9) 0 false
        else evalM (k' - 2) 0 (2 * (u + c) + 7) 0 false
    else if b = 1 then
      if !d1 then
        if k' = 0 then some (.C0 2 (2 * u + 6))
        else if k' = 1 then evalS 0 (2 * u + 9) 0 false
        else evalM (k' - 2) 0 (2 * u + 7) 0 false
      else if c = 0 then
        evalM k' (u + 2) 0 0 false
      else
        if k' = 0 then some (.C1 2 (2 * u + 6) c)
        else if k' = 1 then evalS 0 (2 * u + 9) c true
        else evalM (k' - 2) 0 (2 * u + 7) c true
    else
      evalM k' (u + 2) (b - 2) c d1
termination_by k
decreasing_by all_goals omega

def evalW (k b c : ℕ) (d1 : Bool) : Option HighLevelState :=
  if k = 0 then
    if d1 then some (.C1 2 b c) else some (.C0 2 b)
  else if k = 1 then
    evalS 0 (b + 3) c d1
  else
    evalM (k - 2) 0 (b + 1) c d1

def evalCPos (a b c : ℕ) (d1 : Bool) : Option HighLevelState :=
  if b = 0 then
    if d1 && c == 0 then
      if a = 1 then evalS 0 2 0 false
      else evalM (a - 2) 0 0 0 false
    else
      if a = 1 then evalS 0 1 c d1
      else evalW (a - 2) 2 c d1
  else
    if a = 1 then evalS 0 (b + 1) c d1
    else evalM (a - 2) 0 (b - 1) c d1

def highLevelNext : HighLevelState → Option HighLevelState
  | .C0 a b =>
    if a = 0 then
      if b = 0 then evalCPos 2 1 0 false
      else if b = 1 then none
      else evalCPos 2 (b - 2) 0 false
    else
      evalCPos a b 0 false
  | .C1 a b c =>
    if a = 0 then
      if b = 0 then
        if c = 0 then none
        else evalCPos 2 1 c true
      else if b = 1 then
        some (.C0 (c + 2) 0)
      else
        evalCPos 2 (b - 2) c true
    else
      evalCPos a b c true

def dmStart := highLevelStart
def dmStep (s : type_of% dmStart) : Option (type_of% dmStart) := highLevelNext s
def dmStr (s : type_of% dmStart) : String := cfgStr (highLevelEncode s)
def dmWid (s : type_of% dmStart) : Nat := cfgWid (highLevelEncode s)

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

#eval dmShow 20 dmStart
