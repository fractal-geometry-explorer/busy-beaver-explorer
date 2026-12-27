/-
Runnable copy of DeepMind's macro steps for 1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RE_1RC0LD_1LBHHH_1RA1LD_1RA0RF_1RE0LC.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RE_1RC0LD_1LBHHH_1RA1LD_1RA0RF_1RE0LC/Proof.lean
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
  | mBR
  | mER
  | mFR0
  | mBL
  | mDL
deriving Repr

inductive TokL where
  | t0
  | t1
  | t2
  | t3
  | t4
  | t5
  | t6
deriving Repr

def tokVal : TokL → ℕ
  | .t0 => 0
  | .t1 => 1
  | .t2 => 2
  | .t3 => 3
  | .t4 => 4
  | .t5 => 5
  | .t6 => 6

def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k

def oWord : ℕ → List (Fin 2)
  | 0 => [1]
  | m + 1 => 1 :: oWord m

def oneWord (m : ℕ) : List (Fin 2) := 0 :: oWord m

def encLeft : List ℕ → zB
  | [] => default
  | m :: R => oneWord m +> encLeft R

def encRight : List ℕ → zB
  | [] => default
  | k :: L => zWord k +> encRight L

def push0L : List ℕ → List ℕ
  | [] => []
  | k :: L => (k + 1) :: L

def push0LTok : List TokL → Option (List TokL)
  | [] => some []
  | .t0 :: L => some (.t1 :: L)
  | .t1 :: L => some (.t2 :: L)
  | .t2 :: L => some (.t3 :: L)
  | .t3 :: L => some (.t4 :: L)
  | .t4 :: L => some (.t5 :: L)
  | .t5 :: L => some (.t6 :: L)
  | .t6 :: _ => none

def bumpR : List ℕ → List ℕ
  | [] => [0]
  | m :: R => (m + 1) :: R

def prependZeros : ℕ → List ℕ → List ℕ
  | 0, L => L
  | m + 1, L => 0 :: prependZeros m L

def prependZerosTok : ℕ → List TokL → List TokL
  | 0, L => L
  | m + 1, L => .t0 :: prependZerosTok m L

abbrev SegState := SegMode × List TokL × List ℕ

def evalSegCfg : SegMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mAR, L, R => (applyView (.tail []) (encLeft R)) {{0}}> (applyView (.id []) (encRight L))
  | .mBR, L, R => (applyView (.tail []) (encLeft R)) {{1}}> (applyView (.id []) (encRight L))
  | .mER, L, R => (applyView (.tail []) (encLeft R)) {{4}}> (applyView (.id []) (encRight L))
  | .mFR0, L, R => (applyView (.id []) (encLeft R)) {{5}}> (applyView (.id []) (encRight L))
  | .mBL, L, R => (applyView (.tail []) (encLeft R)) <{{1}} (applyView (.id []) (encRight L))
  | .mDL, L, R => (applyView (.tail []) (encLeft R)) <{{3}} (applyView (.id []) (encRight L))

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 (s.2.1.map tokVal) s.2.2

def sweepER : List TokL → List ℕ → SegState
  | [], R => (.mAR, [], bumpR R)
  | .t0 :: L, R => (.mFR0, L, R)
  | .t1 :: L, R => sweepER L (bumpR (bumpR R))
  | .t2 :: L, R => (.mAR, .t1 :: L, bumpR R)
  | .t3 :: L, R => (.mAR, .t2 :: L, bumpR R)
  | .t4 :: L, R => (.mAR, .t3 :: L, bumpR R)
  | .t5 :: L, R => (.mAR, .t4 :: L, bumpR R)
  | .t6 :: L, R => (.mAR, .t5 :: L, bumpR R)

def stepMacro : SegState → Option SegState
  | (.mAR, [], R) => some (.mBR, [], bumpR R)
  | (.mAR, .t0 :: L, R) => some (.mER, L, bumpR R)
  | (.mAR, .t1 :: L, R) => some (.mBR, .t0 :: L, bumpR R)
  | (.mAR, .t2 :: L, R) => some (.mBR, .t1 :: L, bumpR R)
  | (.mAR, .t3 :: L, R) => some (.mBR, .t2 :: L, bumpR R)
  | (.mAR, .t4 :: L, R) => some (.mBR, .t3 :: L, bumpR R)
  | (.mAR, .t5 :: L, R) => some (.mBR, .t4 :: L, bumpR R)
  | (.mAR, .t6 :: L, R) => some (.mBR, .t5 :: L, bumpR R)
  | (.mBR, [], R) => some (.mBL, [.t0], bumpR R)
  | (.mBR, .t0 :: L, R) => (push0LTok L).map (fun Lp => (.mDL, Lp, R))
  | (.mBR, .t1 :: _, _) => none
  | (.mBR, .t2 :: L, R) => some (.mBL, .t0 :: .t0 :: L, bumpR R)
  | (.mBR, .t3 :: L, R) => some (.mBL, .t0 :: .t1 :: L, bumpR R)
  | (.mBR, .t4 :: L, R) => some (.mBL, .t0 :: .t2 :: L, bumpR R)
  | (.mBR, .t5 :: L, R) => some (.mBL, .t0 :: .t3 :: L, bumpR R)
  | (.mBR, .t6 :: L, R) => some (.mBL, .t0 :: .t4 :: L, bumpR R)
  | (.mER, L, R) => some (sweepER L R)
  | (.mFR0, [], R) => some (.mER, [], 0 :: R)
  | (.mFR0, .t0 :: L, R) => (push0LTok L).map (fun Lp => (.mBL, .t0 :: Lp, R))
  | (.mFR0, .t1 :: L, R) => some (.mER, .t0 :: L, 0 :: R)
  | (.mFR0, .t2 :: L, R) => some (.mER, .t1 :: L, 0 :: R)
  | (.mFR0, .t3 :: L, R) => some (.mER, .t2 :: L, 0 :: R)
  | (.mFR0, .t4 :: L, R) => some (.mER, .t3 :: L, 0 :: R)
  | (.mFR0, .t5 :: L, R) => some (.mER, .t4 :: L, 0 :: R)
  | (.mFR0, .t6 :: L, R) => some (.mER, .t5 :: L, 0 :: R)
  | (.mBL, [], []) => some (.mBL, [.t0], [0])
  | (.mBL, .t0 :: _, []) => none
  | (.mBL, .t1 :: L, []) => some (.mBL, .t0 :: .t0 :: L, [0])
  | (.mBL, .t2 :: L, []) => some (.mBL, .t0 :: .t1 :: L, [0])
  | (.mBL, .t3 :: L, []) => some (.mBL, .t0 :: .t2 :: L, [0])
  | (.mBL, .t4 :: L, []) => some (.mBL, .t0 :: .t3 :: L, [0])
  | (.mBL, .t5 :: L, []) => some (.mBL, .t0 :: .t4 :: L, [0])
  | (.mBL, .t6 :: L, []) => some (.mBL, .t0 :: .t5 :: L, [0])
  | (.mBL, L, 0 :: R) => (push0LTok L).map (fun Lp => (.mAR, Lp, bumpR R))
  | (.mBL, L, (m + 1) :: R) => (push0LTok L).map (fun Lp => (.mDL, Lp, m :: R))
  | (.mDL, L, []) => some (.mAR, L, [0])
  | (.mDL, L, m :: R) => some (.mAR, .t0 :: prependZerosTok m L, bumpR R)

inductive DMSt where
  | evalCfg (a0 : SegState)
  | evalSegCfg (a0 : SegMode) (a1 : List ℕ) (a2 : List ℕ)
deriving Repr

-- R:step_mDL_run
def dmR0 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDL L (m :: R) => some (some (.evalSegCfg .mAR (0 :: prependZeros m L) (bumpR R)))
  | _ => none

-- R:step_sweepER
def dmR1 : DMSt → Option (Option DMSt)
  | .evalCfg (.mER, L, R) => some (some (.evalCfg (sweepER L R)))
  | _ => none

-- R:step_mAR_nil
def dmR2 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAR [] R => some (some (.evalSegCfg .mBR [] (bumpR R)))
  | _ => none

-- R:step_mAR_0
def dmR3 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAR (0 :: L) R => some (some (.evalSegCfg .mER L (bumpR R)))
  | _ => none

-- R:step_mAR_succ
def dmR4 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAR ((k + 1) :: L) R => some (some (.evalSegCfg .mBR (k :: L) (bumpR R)))
  | _ => none

-- R:step_mBR_nil
def dmR5 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR [] R => some (some (.evalSegCfg .mBL [0] (bumpR R)))
  | _ => none

-- R:step_mBR_0
def dmR6 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR (0 :: L) R => some (some (.evalSegCfg .mDL (push0L L) R))
  | _ => none

-- R:step_mBR_succ2
def dmR7 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR ((k + 2) :: L) R => some (some (.evalSegCfg .mBL (0 :: k :: L) (bumpR R)))
  | _ => none

-- R:step_mER_nil
def dmR8 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mER [] R => some (some (.evalSegCfg .mAR [] (bumpR R)))
  | _ => none

-- R:step_mER_0
def dmR9 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mER (0 :: L) R => some (some (.evalSegCfg .mFR0 L R))
  | _ => none

-- R:step_mER_succ
def dmR10 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mER ((k + 1) :: L) R => some (some (.evalSegCfg .mAR (k :: L) (bumpR R)))
  | _ => none

-- R:step_mFR0_nil
def dmR11 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFR0 [] R => some (some (.evalSegCfg .mER [] (0 :: R)))
  | _ => none

-- R:step_mFR0_0
def dmR12 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFR0 (0 :: L) R => some (some (.evalSegCfg .mBL (0 :: push0L L) R))
  | _ => none

-- R:step_mFR0_succ
def dmR13 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFR0 ((k + 1) :: L) R => some (some (.evalSegCfg .mER (k :: L) (0 :: R)))
  | _ => none

-- R:step_mBL_nil_nil
def dmR14 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL [] [] => some (some (.evalSegCfg .mBL [0] [0]))
  | _ => none

-- R:step_mBL_succ_nil
def dmR15 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL ((k + 1) :: L) [] => some (some (.evalSegCfg .mBL (0 :: k :: L) [0]))
  | _ => none

-- R:step_mBL_0
def dmR16 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL L (0 :: R) => some (some (.evalSegCfg .mAR (push0L L) (bumpR R)))
  | _ => none

-- R:step_mBL_succ
def dmR17 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL L ((m + 1) :: R) => some (some (.evalSegCfg .mDL (push0L L) (m :: R)))
  | _ => none

-- R:step_mDL_nil
def dmR18 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDL L [] => some (some (.evalSegCfg .mAR L [0]))
  | _ => none

-- R:step_mDL_0
def dmR19 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDL L (0 :: R) => some (some (.evalSegCfg .mAR (0 :: L) (bumpR R)))
  | _ => none

-- R:step_mDL_succ
def dmR20 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDL L ((m + 1) :: R) => some (some (.evalSegCfg .mDL (0 :: L) (m :: R)))
  | _ => none

-- R:step_mBR_1_halts
def dmR21 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR (1 :: L) R => some none
  | _ => none

-- R:step_mBL_0_nil_halts
def dmR22 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBL (0 :: L) [] => some none
  | _ => none

-- R:segmented_step_sound
def dmR23 : DMSt → Option (Option DMSt)
  | .evalCfg s => match stepMacro s with | some s' => (some (some (.evalCfg s'))) | none => none
  | _ => none

def dmPad : DMSt → DMSt
  | .evalCfg a0 => .evalCfg a0
  | .evalSegCfg a0 a1 a2 => .evalSegCfg a0 a1 a2

def dmStep0 (s : DMSt) : Option (Option DMSt) :=
  dmR0 s <|> dmR1 s <|> dmR2 s <|> dmR3 s <|> dmR4 s <|> dmR5 s <|> dmR6 s <|> dmR7 s <|> dmR8 s <|> dmR9 s <|> dmR10 s <|> dmR11 s <|> dmR12 s <|> dmR13 s <|> dmR14 s <|> dmR15 s <|> dmR16 s <|> dmR17 s <|> dmR18 s <|> dmR19 s <|> dmR20 s <|> dmR21 s <|> dmR22 s <|> dmR23 s

def dmStart : DMSt := .evalCfg (.mBR, [], [0])

def dmDown : DMSt → Option DMSt
  | .evalCfg s => some (.evalSegCfg s.1 (s.2.1.map tokVal) s.2.2)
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
