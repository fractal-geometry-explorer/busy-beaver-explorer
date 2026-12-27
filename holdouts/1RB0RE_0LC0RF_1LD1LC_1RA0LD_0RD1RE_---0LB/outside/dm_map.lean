/-
Runnable copy of DeepMind's macro steps for 1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_HHH0LB.lean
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
  | mAR
  | mER0
  | mER1
  | mCL
  | mDL
deriving Repr

def oWord (o : ℕ) : List (Fin 2) :=
  Nat.rec [1, 0] (fun _ acc => 1 :: acc) o

def lWord (p : ℕ × ℕ) : List (Fin 2) :=
  Nat.rec (oWord p.2) (fun _ acc => 0 :: acc) p.1

def rWord (p : ℕ × Bool) : List (Fin 2) :=
  Nat.rec (cond p.2 [1, 0, 0] [1, 0]) (fun _ acc => 1 :: acc) p.1

def encLeft (L : List (ℕ × ℕ)) : ListBlank (Fin 2) :=
  dmListRec default (fun p _ acc => lWord p +> acc) L

def encRight (R : List (ℕ × Bool)) : ListBlank (Fin 2) :=
  dmListRec default (fun p _ acc => rWord p +> acc) R

def fullR (Rs : List (ℕ × Bool)) (d_bot : ℕ) : List (ℕ × Bool) :=
  Rs ++ [(d_bot, false)]

def bumpR : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => [(0, false)]
  | (d, b) :: R => (d + 1, b) :: R

def bumpRN : ℕ → List (ℕ × Bool) → List (ℕ × Bool)
  | 0, R => R
  | n + 1, R => bumpRN n (bumpR R)

def push100R : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => [(0, false)]
  | p :: R => (0, true) :: p :: R

def push0L : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (z, o) :: L => (z + 1, o) :: L

def push0LN : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L
  | n + 1, L => push0LN n (push0L L)

def push1L : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (0, o) :: L => (0, o + 1) :: L
  | (z + 1, o) :: L => (0, 0) :: (z, o) :: L

def push1LN : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => L
  | n + 1, L => push1LN n (push1L L)

abbrev SegState := SegMode × List (ℕ × ℕ) × List (ℕ × Bool) × ℕ

def evalSegCfg : SegMode → List (ℕ × ℕ) → List (ℕ × Bool) → Cfg (Fin 2) (Fin 6)
  | .mAR, L, R => (applyView (.id []) (encRight R)) {{0}}> (applyView (.id []) (encLeft L))
  | .mER0, L, R => (applyView (.id [0]) (encRight R)) {{4}}> (applyView (.id []) (encLeft L))
  | .mER1, L, R => (applyView (.id []) (encRight R)) {{4}}> (applyView (.id []) (encLeft L))
  | .mCL, L, R => (applyView (.id []) (encRight R)) <{{2}} (applyView (.id []) (encLeft L))
  | .mDL, L, R => (applyView (.id []) (encRight R)) <{{3}} (applyView (.id []) (encLeft L))

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 (fullR s.2.2.1 s.2.2.2)

def s₀ : SegState := (.mAR, [(0, 1)], [], 0)

inductive DMSt where
  | evalCfg (a0 : SegState)
  | evalSegCfg (a0 : SegMode) (a1 : List (ℕ × ℕ)) (a2 : List (ℕ × Bool))
deriving Repr

-- R:step_mER1_sweep
def dmR0 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mER1 ((0, o) :: L) R => some (some (.evalSegCfg .mER1 (push0L L) (bumpRN (o + 1) R)))
  | _ => none

-- R:step_mCL_sweep_false
def dmR1 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL L ((d, false) :: R) => some (some (.evalSegCfg .mDL (push1LN (d + 2) L) R))
  | _ => none

-- R:step_mCL_sweep_true
def dmR2 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL L ((d, true) :: R) => some (some (.evalSegCfg .mAR (push1LN (d + 2) L) (bumpR R)))
  | _ => none

-- R:step_mDL_sweep_false
def dmR3 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDL L ((d, false) :: R) => some (some (.evalSegCfg .mAR (push0LN (d + 1) L) (bumpR R)))
  | _ => none

-- R:step_mDL_sweep_true
def dmR4 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDL L ((d, true) :: R) => some (some (.evalSegCfg .mAR (push0LN (d + 1) L) ((0, false) :: R)))
  | _ => none

-- R:step_mDL_02_peel1
def dmR5 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDL ((0, 2) :: Lt) ((0, true) :: R_tail) => some (some (.evalSegCfg .mDL ((0, 2) :: (1, 0) :: Lt) R_tail))
  | _ => none

-- R:step_mDL_nil
def dmR6 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDL L [] => some (some (.evalSegCfg .mAR L [(0, false)]))
  | _ => none

-- R:step_mAR_nil
def dmR7 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAR [] R => some (some (.evalSegCfg .mCL [] (bumpR R)))
  | _ => none

-- R:step_mAR_0_0
def dmR8 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAR ((0, 0) :: L) R => some (some (.evalSegCfg .mER0 (push0L L) R))
  | _ => none

-- R:step_mAR_0_succ
def dmR9 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAR ((0, o + 1) :: L) R => some (some (.evalSegCfg .mER0 ((0, o) :: L) R))
  | _ => none

-- R:step_mAR_1_0_halts
def dmR10 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAR ((1, 0) :: L) R => some none
  | _ => none

-- R:step_mAR_1_1
def dmR11 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAR ((1, 1) :: L) R => some (some (.evalSegCfg .mCL (push0L (push0L (push0L L))) (bumpR R)))
  | _ => none

-- R:step_mAR_1_succ2
def dmR12 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAR ((1, o + 2) :: L) R => some (some (.evalSegCfg .mCL ((2, o) :: L) (bumpR R)))
  | _ => none

-- R:step_mAR_succ2
def dmR13 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAR ((z + 2, o) :: L) R => some (some (.evalSegCfg .mCL ((z + 1, o) :: L) (bumpR R)))
  | _ => none

-- R:step_mER0_nil
def dmR14 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mER0 [] R => some (some (.evalSegCfg .mAR [] (push100R R)))
  | _ => none

-- R:step_mER0_0_0
def dmR15 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mER0 ((0, 0) :: L) R => some (some (.evalSegCfg .mER1 (push0L L) ((0, false) :: R)))
  | _ => none

-- R:step_mER0_0_succ
def dmR16 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mER0 ((0, o + 1) :: L) R => some (some (.evalSegCfg .mER1 ((0, o) :: L) ((0, false) :: R)))
  | _ => none

-- R:step_mER0_1_0
def dmR17 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mER0 ((1, 0) :: L) R => some (some (.evalSegCfg .mAR (push0L (push0L L)) ((0, false) :: R)))
  | _ => none

-- R:step_mER0_1_succ
def dmR18 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mER0 ((1, o + 1) :: L) R => some (some (.evalSegCfg .mAR ((1, o) :: L) ((0, false) :: R)))
  | _ => none

-- R:step_mER0_succ2
def dmR19 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mER0 ((z + 2, o) :: L) R => some (some (.evalSegCfg .mAR ((z, o) :: L) (push100R R)))
  | _ => none

-- R:step_mER1_nil
def dmR20 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mER1 [] R => some (some (.evalSegCfg .mAR [] ((0, false) :: R)))
  | _ => none

-- R:step_mER1_0_0
def dmR21 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mER1 ((0, 0) :: L) R => some (some (.evalSegCfg .mER1 (push0L L) (bumpR R)))
  | _ => none

-- R:step_mER1_0_succ
def dmR22 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mER1 ((0, o + 1) :: L) R => some (some (.evalSegCfg .mER1 ((0, o) :: L) (bumpR R)))
  | _ => none

-- R:step_mER1_1_0
def dmR23 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mER1 ((1, 0) :: L) R => some (some (.evalSegCfg .mAR (push0L (push0L L)) (bumpR R)))
  | _ => none

-- R:step_mER1_1_succ
def dmR24 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mER1 ((1, o + 1) :: L) R => some (some (.evalSegCfg .mAR ((1, o) :: L) (bumpR R)))
  | _ => none

-- R:step_mER1_succ2
def dmR25 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mER1 ((z + 2, o) :: L) R => some (some (.evalSegCfg .mAR ((z, o) :: L) ((0, false) :: R)))
  | _ => none

-- R:step_mCL_0_false
def dmR26 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL L ((0, false) :: R) => some (some (.evalSegCfg .mDL (push1L (push1L L)) R))
  | _ => none

-- R:step_mCL_0_true
def dmR27 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL L ((0, true) :: R) => some (some (.evalSegCfg .mAR (push1L (push1L L)) (bumpR R)))
  | _ => none

-- R:step_mCL_succ
def dmR28 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL L ((d + 1, b) :: R) => some (some (.evalSegCfg .mCL (push1L L) ((d, b) :: R)))
  | _ => none

-- R:step_mDL_0_false
def dmR29 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDL L ((0, false) :: R) => some (some (.evalSegCfg .mAR (push0L L) (bumpR R)))
  | _ => none

-- R:step_mDL_0_true
def dmR30 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDL L ((0, true) :: R) => some (some (.evalSegCfg .mAR (push0L L) ((0, false) :: R)))
  | _ => none

-- R:step_mDL_succ
def dmR31 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDL L ((d + 1, b) :: R) => some (some (.evalSegCfg .mDL (push0L L) ((d, b) :: R)))
  | _ => none

def dmPad : DMSt → DMSt
  | .evalCfg a0 => .evalCfg a0
  | .evalSegCfg a0 a1 a2 => .evalSegCfg a0 a1 a2

def dmStep0 (s : DMSt) : Option (Option DMSt) :=
  dmR0 s <|> dmR1 s <|> dmR2 s <|> dmR3 s <|> dmR4 s <|> dmR5 s <|> dmR6 s <|> dmR7 s <|> dmR8 s <|> dmR9 s <|> dmR10 s <|> dmR11 s <|> dmR12 s <|> dmR13 s <|> dmR14 s <|> dmR15 s <|> dmR16 s <|> dmR17 s <|> dmR18 s <|> dmR19 s <|> dmR20 s <|> dmR21 s <|> dmR22 s <|> dmR23 s <|> dmR24 s <|> dmR25 s <|> dmR26 s <|> dmR27 s <|> dmR28 s <|> dmR29 s <|> dmR30 s <|> dmR31 s

def dmStart : DMSt := .evalCfg s₀

def dmDown : DMSt → Option DMSt
  | .evalCfg s => some (.evalSegCfg s.1 s.2.1 (fullR s.2.2.1 s.2.2.2))
  | _ => none

def dmUp : DMSt → Option DMSt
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
  | .evalCfg a0 => evalCfg a0
  | .evalSegCfg a0 a1 a2 => evalSegCfg a0 a1 a2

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
