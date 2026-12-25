/-
Runnable copy of DeepMind's macro steps for 1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_HHH1LD.lean
    (main, commit b4d84c3)
Copyright 2026 Google LLC, Apache License 2.0 (tools/outside/LICENSE-APACHE). Changed: definitions extracted by
tools/outside/dm_extract.py into plain Lean 4.34 without Mathlib; the proofs are left out.

DeepMind's file proves its rules one theorem at a time and has no step function. Each `dmR` below is one of those
theorems read as a rewriting rule; the first that applies is used. Rules that could not be turned into code are left out.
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

namespace SixState
abbrev A : Fin 6 := 0
abbrev B : Fin 6 := 1
abbrev C : Fin 6 := 2
abbrev D : Fin 6 := 3
abbrev E : Fin 6 := 4
abbrev F : Fin 6 := 5
end SixState

def A : Fin 6 := 0

def B : Fin 6 := 1

def C : Fin 6 := 2

def D : Fin 6 := 3

def E : Fin 6 := 4

def encLeft1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | a :: L => ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))

def encRight1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | d :: R => (([1] : List (Fin 2)) ^ (d + 1)) +> ((encRight1 R).cons 0)

def bumpHead : List ℕ → List ℕ
  | [] => [0]
  | b :: L => (b + 1) :: L

def cfg_A (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some A, ⟨0, encLeft1 L, encRight1 R⟩⟩

def cfg_B (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some B, ⟨0, encLeft1 L, encRight1 R⟩⟩

def cfg_C (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some C, ⟨0, encLeft1 L, encRight1 R⟩⟩

def cfg_D (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some D, ⟨0, encLeft1 L, encRight1 R⟩⟩

def cfg_E (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  ⟨some E, ⟨0, encLeft1 L, encRight1 R⟩⟩

inductive StackMode
  | A
  | B
  | C
  | D
  | E
  deriving DecidableEq, Repr

def evalStackCfg1 : StackMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .A, L, R => cfg_A L R
  | .B, L, R => cfg_B L R
  | .C, L, R => cfg_C L R
  | .D, L, R => cfg_D L R
  | .E, L, R => cfg_E L R

inductive DMSt where
  | cfg_A (a0 : List ℕ) (a1 : List ℕ)
  | cfg_B (a0 : List ℕ) (a1 : List ℕ)
  | cfg_C (a0 : List ℕ) (a1 : List ℕ)
  | cfg_D (a0 : List ℕ) (a1 : List ℕ)
  | cfg_E (a0 : List ℕ) (a1 : List ℕ)
  | evalStackCfg1 (a0 : StackMode) (a1 : List ℕ) (a2 : List ℕ)
deriving Repr

-- R:rule_A_nil
def dmR0 : DMSt → Option (Option DMSt)
  | .cfg_A L [] => some (some (.cfg_B (bumpHead L) []))
  | _ => none

-- R:rule_A_zero
def dmR1 : DMSt → Option (Option DMSt)
  | .cfg_A L (0 :: R) => some (some (.cfg_C (bumpHead (bumpHead L)) R))
  | _ => none

-- R:rule_A_one_nil
def dmR2 : DMSt → Option (Option DMSt)
  | .cfg_A L [1] => some (some (.cfg_E (bumpHead (bumpHead L)) []))
  | _ => none

-- R:rule_A_one_cons
def dmR3 : DMSt → Option (Option DMSt)
  | .cfg_A L (1 :: d₂ :: R) => some (some (.cfg_A (bumpHead (bumpHead (bumpHead L))) (d₂ :: R)))
  | _ => none

-- R:rule_A_two_nil
def dmR4 : DMSt → Option (Option DMSt)
  | .cfg_A L [2] => some (some (.cfg_A (bumpHead (bumpHead L)) []))
  | _ => none

-- R:rule_A_two_cons
def dmR5 : DMSt → Option (Option DMSt)
  | .cfg_A L (2 :: d₂ :: R) => some (some (.cfg_D (bumpHead (bumpHead (bumpHead L))) ((d₂ + 1) :: R)))
  | _ => none

-- R:rule_A_add_three
def dmR6 : DMSt → Option (Option DMSt)
  | .cfg_A L ((d + 3) :: R) => some (some (.cfg_B (bumpHead (bumpHead (bumpHead L))) (d :: R)))
  | _ => none

-- R:rule_B_nil_nil
def dmR7 : DMSt → Option (Option DMSt)
  | .cfg_B [] [] => some (some (.cfg_C [] []))
  | _ => none

-- R:rule_B_cons_nil
def dmR8 : DMSt → Option (Option DMSt)
  | .cfg_B (a :: L) [] => some (some (.cfg_D (a :: L) [0]))
  | _ => none

-- R:rule_B_nil_zero
def dmR9 : DMSt → Option (Option DMSt)
  | .cfg_B [] (0 :: R) => some (some (.cfg_D [] R))
  | _ => none

-- R:rule_B_cons_zero
def dmR10 : DMSt → Option (Option DMSt)
  | .cfg_B (a :: L) (0 :: R) => some (some (.cfg_A (0 :: a :: L) R))
  | _ => none

-- R:rule_B_nil_one_nil
def dmR11 : DMSt → Option (Option DMSt)
  | .cfg_B [] [1] => some (some (.cfg_A [] []))
  | _ => none

-- R:rule_B_cons_one_nil
def dmR12 : DMSt → Option (Option DMSt)
  | .cfg_B (a :: L) [1] => some (some (.cfg_B (0 :: a :: L) []))
  | _ => none

-- R:rule_B_one_cons
def dmR13 : DMSt → Option (Option DMSt)
  | .cfg_B L (1 :: d₂ :: R) => some (some (.cfg_D (0 :: L) ((d₂ + 1) :: R)))
  | _ => none

-- R:rule_B_add_two
def dmR14 : DMSt → Option (Option DMSt)
  | .cfg_B L ((d + 2) :: R) => some (some (.cfg_B (0 :: L) (d :: R)))
  | _ => none

-- R:rule_C_nil
def dmR15 : DMSt → Option (Option DMSt)
  | .cfg_C [] R => some (some (.cfg_D [] (bumpHead R)))
  | _ => none

-- R:rule_C_mod0
def dmR16 : DMSt → Option (Option DMSt)
  | .cfg_C ((dmv1) :: L) R => if dmv1 ≥ 0 ∧ (dmv1 - 0) % 3 = 0 then (let k := (dmv1 - 0) / 3; some (some (.cfg_B (bumpHead L) (List.replicate k 1 ++ bumpHead R)))) else none
  | _ => none

-- R:rule_C_mod1
def dmR17 : DMSt → Option (Option DMSt)
  | .cfg_C ((dmv1) :: L) R => if dmv1 ≥ 1 ∧ (dmv1 - 1) % 3 = 0 then (let k := (dmv1 - 1) / 3; some none) else none
  | _ => none

-- R:rule_C_mod2
def dmR18 : DMSt → Option (Option DMSt)
  | .cfg_C ((dmv1) :: L) R => if dmv1 ≥ 2 ∧ (dmv1 - 2) % 3 = 0 then (let k := (dmv1 - 2) / 3; some (some (.cfg_D L (List.replicate (k + 1) 1 ++ bumpHead R)))) else none
  | _ => none

-- R:rule_D_nil_nil
def dmR19 : DMSt → Option (Option DMSt)
  | .cfg_D [] [] => some (some (.cfg_E [] []))
  | _ => none

-- R:rule_D_zero_nil
def dmR20 : DMSt → Option (Option DMSt)
  | .cfg_D (0 :: L) [] => some (some (.cfg_B L []))
  | _ => none

-- R:rule_D_succ_nil
def dmR21 : DMSt → Option (Option DMSt)
  | .cfg_D ((a + 1) :: L) [] => some (some (.cfg_C (a :: L) []))
  | _ => none

-- R:rule_D_nil_cons
def dmR22 : DMSt → Option (Option DMSt)
  | .cfg_D [] (d :: R) => some (some (.cfg_A [0] (d :: R)))
  | _ => none

-- R:rule_D_mod0
def dmR23 : DMSt → Option (Option DMSt)
  | .cfg_D ((dmv1) :: L) (d :: R) => if dmv1 ≥ 0 ∧ (dmv1 - 0) % 3 = 0 then (let k := (dmv1 - 0) / 3; some (some (.cfg_D L (List.replicate k 1 ++ (0 :: d :: R))))) else none
  | _ => none

-- R:rule_D_mod1
def dmR24 : DMSt → Option (Option DMSt)
  | .cfg_D ((dmv1) :: L) (d :: R) => if dmv1 ≥ 1 ∧ (dmv1 - 1) % 3 = 0 then (let k := (dmv1 - 1) / 3; some (some (.cfg_B (bumpHead L) (List.replicate k 1 ++ (0 :: d :: R))))) else none
  | _ => none

-- R:rule_D_mod2
def dmR25 : DMSt → Option (Option DMSt)
  | .cfg_D ((dmv1) :: L) (d :: R) => if dmv1 ≥ 2 ∧ (dmv1 - 2) % 3 = 0 then (let k := (dmv1 - 2) / 3; some none) else none
  | _ => none

-- R:rule_E_nil
def dmR26 : DMSt → Option (Option DMSt)
  | .cfg_E L [] => some (some (.cfg_A (bumpHead L) []))
  | _ => none

-- R:rule_E_nil_cons
def dmR27 : DMSt → Option (Option DMSt)
  | .cfg_E [] (d :: R) => some (some (.cfg_D [] ((d + 1) :: R)))
  | _ => none

-- R:rule_E_mod0
def dmR28 : DMSt → Option (Option DMSt)
  | .cfg_E ((dmv1) :: L) (d :: R) => if dmv1 ≥ 0 ∧ (dmv1 - 0) % 3 = 0 then (let k := (dmv1 - 0) / 3; some (some (.cfg_B (bumpHead L) (List.replicate k 1 ++ ((d + 1) :: R))))) else none
  | _ => none

-- R:rule_E_mod1
def dmR29 : DMSt → Option (Option DMSt)
  | .cfg_E ((dmv1) :: L) (d :: R) => if dmv1 ≥ 1 ∧ (dmv1 - 1) % 3 = 0 then (let k := (dmv1 - 1) / 3; some none) else none
  | _ => none

-- R:rule_E_mod2
def dmR30 : DMSt → Option (Option DMSt)
  | .cfg_E ((dmv1) :: L) (d :: R) => if dmv1 ≥ 2 ∧ (dmv1 - 2) % 3 = 0 then (let k := (dmv1 - 2) / 3; some (some (.cfg_D L (List.replicate (k + 1) 1 ++ ((d + 1) :: R))))) else none
  | _ => none

-- R:turnaround_A_two_nil_safe
def dmR31 : DMSt → Option (Option DMSt)
  | .cfg_A ((dmv1) :: L') [2] => if dmv1 ≥ 0 ∧ (dmv1 - 0) % 3 = 0 then (let k := (dmv1 - 0) / 3; some (some (.cfg_D L' (List.replicate (k + 1) 1 ++ [0, 0])))) else none
  | _ => none

-- R:absorb_zero_A_one_cons
def dmR32 : DMSt → Option (Option DMSt)
  | .cfg_A (0 :: 0 :: L') (1 :: d₂ :: R') => some (some (.cfg_A (3 :: 0 :: L') (d₂ :: R')))
  | _ => none

def dmPad : DMSt → DMSt
  | .cfg_A a0 a1 => .cfg_A a0 a1
  | .cfg_B a0 a1 => .cfg_B a0 a1
  | .cfg_C a0 a1 => .cfg_C a0 a1
  | .cfg_D a0 a1 => .cfg_D a0 a1
  | .cfg_E a0 a1 => .cfg_E a0 a1
  | .evalStackCfg1 a0 a1 a2 => .evalStackCfg1 a0 a1 a2

def dmStep0 (s : DMSt) : Option (Option DMSt) :=
  dmR0 s <|> dmR1 s <|> dmR2 s <|> dmR3 s <|> dmR4 s <|> dmR5 s <|> dmR6 s <|> dmR7 s <|> dmR8 s <|> dmR9 s <|> dmR10 s <|> dmR11 s <|> dmR12 s <|> dmR13 s <|> dmR14 s <|> dmR15 s <|> dmR16 s <|> dmR17 s <|> dmR18 s <|> dmR19 s <|> dmR20 s <|> dmR21 s <|> dmR22 s <|> dmR23 s <|> dmR24 s <|> dmR25 s <|> dmR26 s <|> dmR27 s <|> dmR28 s <|> dmR29 s <|> dmR30 s <|> dmR31 s <|> dmR32 s

def dmStart : DMSt := .cfg_B [0] []

def dmDown : DMSt → Option DMSt
  | .evalStackCfg1 .A L R => some (.cfg_A L R)
  | .evalStackCfg1 .B L R => some (.cfg_B L R)
  | .evalStackCfg1 .C L R => some (.cfg_C L R)
  | .evalStackCfg1 .D L R => some (.cfg_D L R)
  | .evalStackCfg1 .E L R => some (.cfg_E L R)
  | _ => none

def dmUp : DMSt → Option DMSt
  | .cfg_A L R => some (.evalStackCfg1 .A L R)
  | .cfg_B L R => some (.evalStackCfg1 .B L R)
  | .cfg_C L R => some (.evalStackCfg1 .C L R)
  | .cfg_D L R => some (.evalStackCfg1 .D L R)
  | .cfg_E L R => some (.evalStackCfg1 .E L R)
  | _ => none

def dmForms (s : DMSt) : List DMSt :=
  let d := dmDown s
  [some s, d, d.bind dmDown, dmUp s, d.bind dmUp].filterMap id

def dmNorm (s : DMSt) : List DMSt :=
  ([] : List (Option (Option DMSt))).filterMap (·.bind id)

def dmStep (s : DMSt) : Option DMSt :=
  let s := dmPad s
  match dmStep0 s with
  | some r => r
  | none =>
    let l := dmForms s
    match l.findSome? dmStep0 with
    | some r => r
    | none => ((l.flatMap fun x => (dmNorm x).flatMap dmForms).findSome? dmStep0).bind id

def dmCfg : DMSt → Cfg (Fin 2) (Fin 6)
  | .cfg_A a0 a1 => cfg_A a0 a1
  | .cfg_B a0 a1 => cfg_B a0 a1
  | .cfg_C a0 a1 => cfg_C a0 a1
  | .cfg_D a0 a1 => cfg_D a0 a1
  | .cfg_E a0 a1 => cfg_E a0 a1
  | .evalStackCfg1 a0 a1 a2 => evalStackCfg1 a0 a1 a2

def dmStr (s : DMSt) : String := cfgStr (dmCfg s)
def dmWid (s : DMSt) : Nat := cfgWid (dmCfg s)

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
