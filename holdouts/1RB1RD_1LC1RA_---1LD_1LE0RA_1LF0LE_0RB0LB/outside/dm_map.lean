/-
Runnable copy of DeepMind's macro steps for 1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RD_1LC1RA_HHH1LD_1LE0RA_1LF0LE_0RB0LB.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RD_1LC1RA_HHH1LD_1LE0RA_1LF0LE_0RB0LB/Proof.lean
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
  | mD
  | mEL
  | mFL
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

def evalSegCfg : SegMode → List ℕ → ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mAR0, L, b, R => (applyView (.id []) (encLeft L b)) {{0}}> (applyView (.id []) (encRight R))
  | .mB, L, b, R => (applyView (.tail []) (encLeft L b)) {{1}}> (applyView (.id []) (encRight R))
  | .mD, L, b, R => (applyView (.tail []) (encLeft L b)) {{3}}> (applyView (.id []) (encRight R))
  | .mEL, L, b, R => (applyView (.tail []) (encLeft L b)) <{{4}} (applyView (.id []) (encRight R))
  | .mFL, L, b, R => (applyView (.tail []) (encLeft L b)) <{{5}} (applyView (.id []) (encRight R))

def push11L : List ℕ → ℕ → List ℕ × ℕ
  | [], b => ([], b + 2)
  | m :: L, b => ((m + 1) :: L, b)

def push0R : List ℕ → List ℕ
  | [] => []
  | k :: R => (k + 1) :: R

def push0Iter : ℕ → List ℕ → List ℕ
  | 0, R => R
  | n + 1, R => push0Iter n (push0R R)

def cfgC (L : List ℕ) (b : ℕ) (R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (applyView (.tail []) (encLeft L b)) <{{2}} (applyView (.id []) (encRight R))

inductive DMSt where
  | cfgC (a0 : List ℕ) (a1 : ℕ) (a2 : List ℕ)
  | evalSegCfg (a0 : SegMode) (a1 : List ℕ) (a2 : ℕ) (a3 : List ℕ)
deriving Repr

-- R:step_C_nil_1
def dmR0 : DMSt → Option (Option DMSt)
  | .cfgC [] 1 R => some (some (.evalSegCfg .mEL [] 0 (0 :: 0 :: R)))
  | _ => none

-- R:step_C_nil_succ2
def dmR1 : DMSt → Option (Option DMSt)
  | .cfgC [] (b + 2) R => some (some (.evalSegCfg .mAR0 [] b (0 :: R)))
  | _ => none

-- R:step_C_0
def dmR2 : DMSt → Option (Option DMSt)
  | .cfgC (0 :: L) b R => some (some (.evalSegCfg .mEL L b (0 :: 0 :: R)))
  | _ => none

-- R:step_C_succ
def dmR3 : DMSt → Option (Option DMSt)
  | .cfgC ((m + 1) :: L) b R => some (some (.evalSegCfg .mAR0 (m :: L) b (0 :: R)))
  | _ => none

-- R:step_mAR0_nil
def dmR4 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAR0 L b [] => some (some (.evalSegCfg .mB (0 :: L) b []))
  | _ => none

-- R:step_mAR0_0
def dmR5 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAR0 L b (0 :: R) => some (some (.evalSegCfg .mD (0 :: L) b R))
  | _ => none

-- R:step_mAR0_succ
def dmR6 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAR0 L b ((k + 1) :: R) => some (some (.evalSegCfg .mB (0 :: L) b (k :: R)))
  | _ => none

-- R:step_mD_nil
def dmR7 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mD L b [] => some (some (.evalSegCfg .mEL L b [0]))
  | _ => none

-- R:step_mD_0
def dmR8 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mD L b (0 :: R) => some (some (.evalSegCfg .mAR0 L b R))
  | _ => none

-- R:step_mD_succ
def dmR9 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mD L b ((k + 1) :: R) => some (some (.evalSegCfg .mEL L b (0 :: k :: R)))
  | _ => none

-- R:step_mB_nil_to_C
def dmR10 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB L b [] => some (some (.cfgC L b [0]))
  | _ => none

-- R:step_mB_0_nil
def dmR11 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB L b [0] => some (some (.evalSegCfg .mB (push11L L b).1 (push11L L b).2 []))
  | _ => none

-- R:step_mB_0_0
def dmR12 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB L b (0 :: 0 :: R) => some (some (.evalSegCfg .mD (push11L L b).1 (push11L L b).2 R))
  | _ => none

-- R:step_mB_0_succ
def dmR13 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB L b (0 :: (k + 1) :: R) => some (some (.evalSegCfg .mB (push11L L b).1 (push11L L b).2 (k :: R)))
  | _ => none

-- R:step_mB_succ_to_C
def dmR14 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB L b ((k + 1) :: R) => some (some (.cfgC L b (0 :: k :: R)))
  | _ => none

-- R:step_mEL_nil_0
def dmR15 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL [] 0 R => some (some (.evalSegCfg .mB [] 0 (0 :: R)))
  | _ => none

-- R:step_mEL_nil_step
def dmR16 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL [] (b + 1) R => some (some (.evalSegCfg .mEL [] b (push0R R)))
  | _ => none

-- R:step_mEL_nil_succ
def dmR17 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL [] (b + 1) R => some (some (.evalSegCfg .mB [] 0 (0 :: push0Iter (b + 1) R)))
  | _ => none

-- R:step_mEL_0
def dmR18 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL (0 :: L) b R => some (some (.evalSegCfg .mFL L b (0 :: push0R R)))
  | _ => none

-- R:step_mEL_succ
def dmR19 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL ((m + 1) :: L) b R => some (some (.evalSegCfg .mEL (m :: L) b (push0R (push0R R))))
  | _ => none

-- R:step_mFL_nil_0
def dmR20 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFL [] 0 R => some (some (.evalSegCfg .mB [] 0 R))
  | _ => none

-- R:step_mFL_nil_1_to_C
def dmR21 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFL [] 1 R => some (some (.cfgC [] 0 (0 :: push0R R)))
  | _ => none

-- R:step_mFL_nil_succ2
def dmR22 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFL [] (b + 2) R => some (some (.evalSegCfg .mB [] (b + 2) R))
  | _ => none

-- R:step_mFL_0_to_C
def dmR23 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFL (0 :: L) b R => some (some (.cfgC L b (0 :: push0R R)))
  | _ => none

-- R:step_mFL_succ
def dmR24 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFL ((m + 1) :: L) b R => some (some (.evalSegCfg .mB ((m + 1) :: L) b R))
  | _ => none

-- R:step_mB_zero_drain
def dmR25 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB L b (0 :: R) => some none
  | _ => none

-- R:segmented_step_sound
def dmR26 : DMSt → Option (Option DMSt)
  | .evalSegCfg m L b R => some none
  | _ => none

def dmPad : DMSt → DMSt
  | .cfgC a0 a1 a2 => .cfgC a0 a1 a2
  | .evalSegCfg a0 a1 a2 a3 => .evalSegCfg a0 a1 a2 a3

def dmStep0 (s : DMSt) : Option (Option DMSt) :=
  dmR0 s <|> dmR1 s <|> dmR2 s <|> dmR3 s <|> dmR4 s <|> dmR5 s <|> dmR6 s <|> dmR7 s <|> dmR8 s <|> dmR9 s <|> dmR10 s <|> dmR11 s <|> dmR12 s <|> dmR13 s <|> dmR14 s <|> dmR15 s <|> dmR16 s <|> dmR17 s <|> dmR18 s <|> dmR19 s <|> dmR20 s <|> dmR21 s <|> dmR22 s <|> dmR23 s <|> dmR24 s <|> dmR25 s <|> dmR26 s

def dmStart : DMSt := .evalSegCfg .mB [] 1 []

def dmStep (s : DMSt) : Option DMSt := match dmStep0 (dmPad s) with | some r => r | none => none

def dmCfg : DMSt → Cfg (Fin 2) (Fin 6)
  | .cfgC a0 a1 a2 => cfgC a0 a1 a2
  | .evalSegCfg a0 a1 a2 a3 => evalSegCfg a0 a1 a2 a3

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
