/-
Runnable copy of DeepMind's macro steps for 1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RBHHH.lean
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

def cfg_S0z (a c : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight SixState.A
    (ListBlank.append
      ([0, 1] : List (Fin 2))
      (ListBlank.append
        (([0, 1] : List (Fin 2)) ^ a)
        (ListBlank.append ([1] : List (Fin 2)) default)))
    (ListBlank.append
      ([1, 0] : List (Fin 2))
      (ListBlank.append
        (([1, 0] : List (Fin 2)) ^ c)
        (ListBlank.append ([0, 1] : List (Fin 2)) default)))

def cfg_S0p (a b c : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight SixState.A
    (ListBlank.append
      ([0, 1] : List (Fin 2))
      (ListBlank.append
        (([0, 1] : List (Fin 2)) ^ a)
        (ListBlank.append ([1] : List (Fin 2)) default)))
    (ListBlank.append
      ([0] : List (Fin 2))
      (ListBlank.append
        (([0] : List (Fin 2)) ^ b)
        (ListBlank.append
          ([1, 0] : List (Fin 2))
          (ListBlank.append
            (([1, 0] : List (Fin 2)) ^ c)
            (ListBlank.append ([0, 1] : List (Fin 2)) default)))))

def cfg_T1 (j m : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight E
    default
    (ListBlank.append
      ([1, 0] : List (Fin 2))
      (ListBlank.append
        (([1, 0] : List (Fin 2)) ^ j)
        (ListBlank.append
          ([1, 0, 0, 1] : List (Fin 2))
          (ListBlank.append
            (([0] : List (Fin 2)) ^ m)
            (ListBlank.append ([1] : List (Fin 2)) default)))))

def cfg_T0 (j m : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight E
    default
    (ListBlank.append
      ([1, 0] : List (Fin 2))
      (ListBlank.append
        (([1, 0] : List (Fin 2)) ^ j)
        (ListBlank.append
          ([1, 0, 0, 1] : List (Fin 2))
          (ListBlank.append
            (([0] : List (Fin 2)) ^ m)
            (ListBlank.append ([1, 1] : List (Fin 2)) default)))))

def cfg_T11 (j m : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight E
    default
    (ListBlank.append
      ([1, 0] : List (Fin 2))
      (ListBlank.append
        (([1, 0] : List (Fin 2)) ^ j)
        (ListBlank.append
          ([1, 0, 0, 1] : List (Fin 2))
          (ListBlank.append
            (([0] : List (Fin 2)) ^ m)
            (ListBlank.append ([1, 0, 1] : List (Fin 2)) default)))))

def cfg_T3 (j m : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight E
    default
    (ListBlank.append
      ([1, 0] : List (Fin 2))
      (ListBlank.append
        (([1, 0] : List (Fin 2)) ^ j)
        (ListBlank.append
          ([1, 0, 0, 1] : List (Fin 2))
          (ListBlank.append
            (([0] : List (Fin 2)) ^ m)
            (ListBlank.append ([1, 0, 0, 0, 1] : List (Fin 2)) default)))))

def cfg_T10 (j m : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight E
    default
    (ListBlank.append
      ([1, 0] : List (Fin 2))
      (ListBlank.append
        (([1, 0] : List (Fin 2)) ^ j)
        (ListBlank.append
          ([1, 0, 0, 1] : List (Fin 2))
          (ListBlank.append
            (([0] : List (Fin 2)) ^ m)
            (ListBlank.append ([1, 0, 1, 1] : List (Fin 2)) default)))))

def cfg_Tn (j : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight E
    default
    (ListBlank.append
      ([1, 0] : List (Fin 2))
      (ListBlank.append
        (([1, 0] : List (Fin 2)) ^ j)
        (ListBlank.append ([1, 0, 0, 1] : List (Fin 2)) default)))

def cfg_Ea (n : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight SixState.A
    default
    (ListBlank.append
      ([1, 1, 0, 0, 0, 0, 1, 0] : List (Fin 2))
      (ListBlank.append
        (([1, 0] : List (Fin 2)) ^ n)
        (ListBlank.append ([1, 0, 0, 0, 1, 0, 1] : List (Fin 2)) default)))

def cfg_Eb (k t : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight SixState.A
    default
    (ListBlank.append
      ([1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0,
        1] : List (Fin 2))
      (ListBlank.append
        (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] : List (Fin 2)) ^ k)
        (ListBlank.append
          (([0] : List (Fin 2)) ^ t)
          (ListBlank.append ([1, 1, 0, 1] : List (Fin 2)) default))))

def cfg_Ec (n : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight SixState.A
    default
    (ListBlank.append
      ([1, 1, 0, 0, 0, 0, 1, 0] : List (Fin 2))
      (ListBlank.append
        (([1, 0] : List (Fin 2)) ^ n)
        (ListBlank.append ([1] : List (Fin 2)) default)))

def cfg_Ed (k t : ℕ) : Cfg (Fin 2) (Fin 6) :=
  Cfg.headRight SixState.A
    default
    (ListBlank.append
      ([1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0,
        1] : List (Fin 2))
      (ListBlank.append
        (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] : List (Fin 2)) ^ k)
        (ListBlank.append
          (([0] : List (Fin 2)) ^ t)
          (ListBlank.append ([1] : List (Fin 2)) default))))

inductive State where
  | S0p (a b c : ℕ)
  | S0z (a c : ℕ)
  | T1 (j m : ℕ)
  | T0 (j m : ℕ)
  | T11 (j m : ℕ)
  | T3 (j m : ℕ)
  | T10 (j m : ℕ)
  | Tn (j : ℕ)
  | Ea (n : ℕ)
  | Eb (k t : ℕ)
  | Ec (n : ℕ)
  | Ed (k t : ℕ)
deriving Repr

def encode : State → Cfg (Fin 2) (Fin 6)
  | .S0p a b c => cfg_S0p a b c
  | .S0z a c => cfg_S0z a c
  | .T1 j m => cfg_T1 j m
  | .T0 j m => cfg_T0 j m
  | .T11 j m => cfg_T11 j m
  | .T3 j m => cfg_T3 j m
  | .T10 j m => cfg_T10 j m
  | .Tn j => cfg_Tn j
  | .Ea n => cfg_Ea n
  | .Eb k t => cfg_Eb k t
  | .Ec n => cfg_Ec n
  | .Ed k t => cfg_Ed k t

inductive HighLevelState where
  | S (b c : ℕ)
  | T (m : ℕ)
  | Tn (j : ℕ)
  | Eb (k t : ℕ)
  | Ed (k t : ℕ)
  deriving DecidableEq, Repr

def highLevelStart : HighLevelState := .S 1 3

def toState : HighLevelState → State
  | .S b c => .S0p 0 b c
  | .T m => .T1 0 m
  | .Tn j => .Tn j
  | .Eb k t => .Eb k t
  | .Ed k t => .Ed k t

def highLevelEncode (s : HighLevelState) : Cfg (Fin 2) (Fin 6) :=
  encode (toState s)

def highLevelNext : HighLevelState → Option HighLevelState
  | .S b c =>
    let a := 2 * (b / 3)
    if b % 3 = 0 then some (.S (2 * a + 1) (c + 4))
    else if b % 3 = 1 then some (.S (2 * a + 5) (c + 6))
    else if c = 0 then some (.T (2 * a + 7))
    else some (.S (2 * a + 8) (c - 1))
  | .T m =>
    let j0 := 2 * (m / 3)
    if m % 3 = 0 then some (.Tn 0)
    else if m % 3 = 2 then some (.S (2 * j0 + 5) 3)
    else
      let m1 := 2 * j0 + 7
      let j1 := 2 * (m1 / 3)
      if m1 % 3 = 0 then some (.T (2 * j1 + 6))
      else if m1 % 3 = 2 then some (.Eb 0 (2 * j1 + 1))
      else
        let m2 := 2 * j1 + 7
        let j2 := 2 * (m2 / 3)
        if m2 % 3 = 0 then some (.T (2 * j2 + 8))
        else if m2 % 3 = 2 then some (.Ed 0 (2 * j2 + 1))
        else
          let m3 := 2 * j2 + 7
          let j3 := 2 * (m3 / 3)
          if m3 % 3 ≠ 0 then none
          else
            let m4 := 2 * j3 + 6
            let j4 := 2 * (m4 / 3)
            if m4 % 3 = 1 then none
            else if m4 % 3 = 0 then some (.T (2 * j4 + 5))
            else some (.T (2 * j4 + 7))
  | .Tn j => some (.Tn (j + 2))
  | .Eb k t => some (.Eb (k + 1) t)
  | .Ed k t => some (.Ed (k + 1) t)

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
