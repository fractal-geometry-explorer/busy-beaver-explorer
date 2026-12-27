/-
Runnable copy of DeepMind's macro steps for 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RAHHH_0LB0LF.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RAHHH_0LB0LF/Proof.lean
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
  | mBR
  | mCL
  | mDL
  | mBL
deriving Repr

def oRun : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | a + 1 => 1 :: oRun a

def lBlock : ℕ × ℕ → List (Fin 2)
  | (0, a) => oRun a
  | (z + 1, a) => 0 :: lBlock (z, a)

def rWord : ℕ × Bool → List (Fin 2)
  | (0, false) => [1, 0]
  | (0, true) => [1, 0, 0]
  | (d + 1, b) => 1 :: rWord (d, b)

def encLeft : List (ℕ × ℕ) → zB
  | [] => default
  | p :: L => lBlock p +> encLeft L

def encRight : List (ℕ × Bool) → zB
  | [] => default
  | p :: R => rWord p +> encRight R

abbrev SegState := SegMode × List (ℕ × ℕ) × List (ℕ × Bool)

def evalSegCfg : SegMode → List (ℕ × ℕ) → List (ℕ × Bool) → Cfg (Fin 2) (Fin 6)
  | .mBR, L, R => (applyView (.id []) (encRight R)) {{1}}> (applyView (.id []) (encLeft L))
  | .mCL, L, R => (applyView (.id []) (encRight R)) <{{2}} (applyView (.id []) (encLeft L))
  | .mDL, L, R => (applyView (.id []) (encRight R)) <{{3}} (applyView (.id []) (encLeft L))
  | .mBL, L, R => (applyView (.id []) (encRight R)) <{{1}} (applyView (.id []) (encLeft L))

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

def push1L : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (0, a) :: Lt => (0, a + 1) :: Lt
  | (z + 1, a) :: Lt => (0, 0) :: (z, a) :: Lt

def addZero1L : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (z, a) :: Lt => (z + 1, a) :: Lt

def addZeroL : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | k, (z, a) :: Lt => (z + k, a) :: Lt

def peel1L : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, Lt => addZero1L Lt
  | a + 1, Lt => (0, a) :: Lt

def s₀ : SegState := (.mCL, [(0, 0)], [(0, false)])

def frTailAfter (d : ℕ) (b : Bool) (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : SegState :=
  match b with
  | false => (.mBL, addZeroL (d + 1) L, Rt)
  | true => (.mCL, push1L (addZeroL (d + 1) L), Rt)

def sweepCL : List (ℕ × Bool) → List (ℕ × ℕ) → SegState
  | [], L => (.mDL, push1L L, [])
  | (0, false) :: Rt, L => sweepCL Rt (push1L (push1L L))
  | (0, true) :: Rt, L => (.mDL, push1L (push1L (push1L L)), Rt)
  | (d + 1, b) :: Rt, L => (.mBL, push1L L, (d, b) :: Rt)

inductive DMSt where
  | evalCfg (a0 : SegState)
  | evalSegCfg (a0 : SegMode) (a1 : List (ℕ × ℕ)) (a2 : List (ℕ × Bool))
deriving Repr

-- R:sweepCL_sound
def dmR0 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL L R => some (some (.evalCfg (sweepCL R L)))
  | _ => none

-- R:step_mCL_nil
def dmR1 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL L [] => some (some (.evalSegCfg .mDL (push1L L) []))
  | _ => none

-- R:step_mCL_0_false
def dmR2 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL L ((0, false) :: Rt) => some (some (.evalSegCfg .mCL (push1L (push1L L)) Rt))
  | _ => none

-- R:step_mCL_0_true
def dmR3 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL L ((0, true) :: Rt) => some (some (.evalSegCfg .mDL (push1L (push1L (push1L L))) Rt))
  | _ => none

-- R:step_mCL_succ
def dmR4 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL L ((d + 1, b) :: Rt) => some (some (.evalSegCfg .mBL (push1L L) ((d, b) :: Rt)))
  | _ => none

-- R:step_mDL_0_nil
def dmR5 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDL ((0, a) :: Lt) [] => some (some (.evalSegCfg .mBR Lt [(a + 2, false)]))
  | _ => none

-- R:step_mDL_cons
def dmR6 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDL L ((d, b) :: Rt) => some (some (.evalCfg (frTailAfter d b (addZero1L L) Rt)))
  | _ => none

-- R:step_mBR_nil
def dmR7 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR [] R => some (some (.evalSegCfg .mCL [(0, 0)] R))
  | _ => none

-- R:step_mBR_zsucc
def dmR8 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR ((z + 1, a) :: Lt) R => some (some (.evalSegCfg .mCL (push1L ((z, a) :: Lt)) R))
  | _ => none

-- R:step_mBR_0_0_nil
def dmR9 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR [(0, 0)] R => some (some (.evalSegCfg .mBR [] ((1, false) :: R)))
  | _ => none

-- R:step_mBR_0_0_zsucc
def dmR10 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR ((0, 0) :: (z2 + 1, a2) :: Lt2) R => some (some (.evalSegCfg .mBR ((z2, a2) :: Lt2) ((1, false) :: R)))
  | _ => none

-- R:step_mBR_0_0_0
def dmR11 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR ((0, 0) :: (0, a2) :: Lt2) R => some (some (.evalSegCfg .mBR Lt2 ((a2 + 2, false) :: R)))
  | _ => none

-- R:step_mBR_0_1
def dmR12 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR ((0, 1) :: Lt) R => some (some (.evalSegCfg .mBL (addZeroL 3 Lt) R))
  | _ => none

-- R:step_mBR_0_succ2
def dmR13 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR ((0, a + 2) :: Lt) R => some (some (.evalSegCfg .mBL ((2, a) :: Lt) R))
  | _ => none

-- R:step_mBL_nil
def dmR14 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL L [] => some (some (.evalSegCfg .mCL (push1L L) []))
  | _ => none

-- R:step_mBL_z0_0_false
def dmR15 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL ((0, a) :: Lt) ((0, false) :: Rt) => some (some (.evalSegCfg .mCL (push1L (addZero1L (addZero1L (peel1L a Lt)))) Rt))
  | _ => none

-- R:step_mBL_z0_0_true
def dmR16 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL ((0, a) :: Lt) ((0, true) :: Rt) => some (some (.evalSegCfg .mDL (push1L (push1L (addZero1L (addZero1L (peel1L a Lt))))) Rt))
  | _ => none

-- R:step_mBL_z0_succ
def dmR17 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL ((0, a) :: Lt) ((d + 1, b) :: Rt) => some (some (.evalSegCfg .mBL (addZero1L (addZero1L (peel1L a Lt))) ((d, b) :: Rt)))
  | _ => none

-- R:step_mBL_nil_0_false_nil
def dmR18 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL [] [(0, false)] => some (some (.evalSegCfg .mBR [] [(1, false)]))
  | _ => none

-- R:step_mBL_z1_0_false_nil
def dmR19 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL ((1, a) :: Lt) [(0, false)] => some (some (.evalSegCfg .mBR Lt [(a + 2, false)]))
  | _ => none

-- R:step_mBL_zsucc2_0_false_nil
def dmR20 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL ((z + 2, a) :: Lt) [(0, false)] => some (some (.evalSegCfg .mBR ((z, a) :: Lt) [(1, false)]))
  | _ => none

-- R:step_mBL_nil_0_false_cons
def dmR21 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL [] ((0, false) :: r1 :: Rt2) => some (some (.evalSegCfg .mBR [] ((1, true) :: r1 :: Rt2)))
  | _ => none

-- R:step_mBL_z1_0_false_cons
def dmR22 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL ((1, a) :: Lt) ((0, false) :: r1 :: Rt2) => some (some (.evalSegCfg .mBR Lt ((a + 2, true) :: r1 :: Rt2)))
  | _ => none

-- R:step_mBL_zsucc2_0_false_cons
def dmR23 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL ((z + 2, a) :: Lt) ((0, false) :: r1 :: Rt2) => some (some (.evalSegCfg .mBR ((z, a) :: Lt) ((1, true) :: r1 :: Rt2)))
  | _ => none

-- R:step_mBL_nil_succ
def dmR24 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL [] ((d + 1, b) :: Rt) => some (some (.evalSegCfg .mBR [] ((1, false) :: (d, b) :: Rt)))
  | _ => none

-- R:step_mBL_z1_succ
def dmR25 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL ((1, a) :: Lt) ((d + 1, b) :: Rt) => some (some (.evalSegCfg .mBR Lt ((a + 2, false) :: (d, b) :: Rt)))
  | _ => none

-- R:step_mBL_zsucc2_succ
def dmR26 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL ((z + 2, a) :: Lt) ((d + 1, b) :: Rt) => some (some (.evalSegCfg .mBR ((z, a) :: Lt) ((1, false) :: (d, b) :: Rt)))
  | _ => none

-- R:step_mBL_nil_0_true_halt
def dmR27 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL [] ((0, true) :: r1 :: Rt2) => some none
  | _ => none

-- R:step_mBL_zsucc3_0_true_halt
def dmR28 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL ((z + 3, a) :: Lt) ((0, true) :: r1 :: Rt2) => some none
  | _ => none

-- R:step_mBL_z2_odd_halt
def dmR29 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL ((2, dmv1) :: Lt) ((0, true) :: r1 :: Rt2) => if dmv1 ≥ 1 ∧ (dmv1 - 1) % 2 = 0 then (let k := (dmv1 - 1) / 2; some none) else none
  | _ => none

def dmPad : DMSt → DMSt
  | .evalCfg a0 => .evalCfg a0
  | .evalSegCfg a0 a1 a2 => .evalSegCfg a0 a1 a2

def dmStep0 (s : DMSt) : Option (Option DMSt) :=
  dmR0 s <|> dmR1 s <|> dmR2 s <|> dmR3 s <|> dmR4 s <|> dmR5 s <|> dmR6 s <|> dmR7 s <|> dmR8 s <|> dmR9 s <|> dmR10 s <|> dmR11 s <|> dmR12 s <|> dmR13 s <|> dmR14 s <|> dmR15 s <|> dmR16 s <|> dmR17 s <|> dmR18 s <|> dmR19 s <|> dmR20 s <|> dmR21 s <|> dmR22 s <|> dmR23 s <|> dmR24 s <|> dmR25 s <|> dmR26 s <|> dmR27 s <|> dmR28 s <|> dmR29 s

def dmStart : DMSt := .evalCfg s₀

def dmDown : DMSt → Option DMSt
  | .evalCfg s => some (.evalSegCfg s.1 s.2.1 s.2.2)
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
