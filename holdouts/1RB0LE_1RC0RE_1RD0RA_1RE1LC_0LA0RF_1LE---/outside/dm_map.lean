/-
Runnable copy of DeepMind's macro steps for 1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LEHHH.lean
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

/-- does a half tape start with these cells -/
def dmHas (w : List Nat) (v : ListBlank (Fin 2)) : Bool :=
  (List.range w.length).all fun i => (v.nth i).val == w[i]!
def dmCut : Nat → ListBlank (Fin 2) → ListBlank (Fin 2) | 0, v => v | n + 1, v => dmCut n v.tail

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

def oWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | d + 1 => 1 :: oWord d

def encO : List ℕ → zB
  | [] => default
  | d :: O => oWord d +> encO O

def bumpO : List ℕ → List ℕ
  | [] => [0]
  | d :: O => (d + 1) :: O

def tok0 (W : zB) : zB := (0 : Fin 2) >> W

def tok1 (W : zB) : zB := (1 : Fin 2) >> W

def tok01 (W : zB) : zB := tok0 (tok1 W)

def FwdC (L : List ℕ) (W : zB) : Cfg (Fin 2) (Fin 6) := (encO L) <{{0}} W

def RetD (M : List ℕ) (W : zB) : Cfg (Fin 2) (Fin 6) := (encO M) {{1}}> W

def RetE (M : List ℕ) (W : zB) : Cfg (Fin 2) (Fin 6) := (encO M) {{2}}> W

def RetF (M : List ℕ) (W : zB) : Cfg (Fin 2) (Fin 6) := ((1 : Fin 2) >> encO M) {{3}}> W

def RetB (M : List ℕ) (W : zB) : Cfg (Fin 2) (Fin 6) := (encO M) {{4}}> W

def RetC (M : List ℕ) (W : zB) : Cfg (Fin 2) (Fin 6) := ((0 : Fin 2) >> encO M) {{0}}> W

def RetA (M : List ℕ) (W : zB) : Cfg (Fin 2) (Fin 6) := ((0 : Fin 2) >> encO M) {{5}}> W

def RetB0 (M : List ℕ) (W : zB) : Cfg (Fin 2) (Fin 6) := ((0 : Fin 2) >> encO M) {{4}}> W

def RetA0 (M : List ℕ) (W : zB) : Cfg (Fin 2) (Fin 6) :=
  ((0 : Fin 2) >> (0 : Fin 2) >> encO M) {{5}}> W

inductive DMSt where
  | FwdC (a0 : List ℕ) (a1 : zB)
  | RetA (a0 : List ℕ) (a1 : zB)
  | RetA0 (a0 : List ℕ) (a1 : zB)
  | RetB (a0 : List ℕ) (a1 : zB)
  | RetB0 (a0 : List ℕ) (a1 : zB)
  | RetC (a0 : List ℕ) (a1 : zB)
  | RetD (a0 : List ℕ) (a1 : zB)
  | RetE (a0 : List ℕ) (a1 : zB)
  | RetF (a0 : List ℕ) (a1 : zB)
deriving Repr

-- R:step_FwdC_nil
def dmR0 : DMSt → Option (Option DMSt)
  | .FwdC [] W => some (some (.RetD [0] W))
  | _ => none

-- R:step_FwdC_0
def dmR1 : DMSt → Option (Option DMSt)
  | .FwdC (0 :: Lp) W => some (some (.FwdC Lp (tok0 (tok0 W))))
  | _ => none

-- R:step_FwdC_1
def dmR2 : DMSt → Option (Option DMSt)
  | .FwdC (1 :: Lp) W => some (some (.RetD (bumpO Lp) (tok01 W)))
  | _ => none

-- R:step_FwdC_ge2
def dmR3 : DMSt → Option (Option DMSt)
  | .FwdC ((a + 2) :: Lp) W => some (some (.FwdC (a :: Lp) (tok01 W)))
  | _ => none

-- R:step_RetD_tok0
def dmR4 : DMSt → Option (Option DMSt)
  | .RetD M dmv1 => if dmHas [0] dmv1 then (let W := dmCut 1 dmv1; some (some (.RetE (bumpO M) W))) else none
  | _ => none

-- R:step_RetE_tok0
def dmR5 : DMSt → Option (Option DMSt)
  | .RetE M dmv1 => if dmHas [0] dmv1 then (let W := dmCut 1 dmv1; some (some (.RetF M W))) else none
  | _ => none

-- R:step_RetF_tok0
def dmR6 : DMSt → Option (Option DMSt)
  | .RetF M dmv1 => if dmHas [0] dmv1 then (let W := dmCut 1 dmv1; some (some (.RetB (bumpO (bumpO M)) W))) else none
  | _ => none

-- R:step_RetC_tok0
def dmR7 : DMSt → Option (Option DMSt)
  | .RetC M dmv1 => if dmHas [0] dmv1 then (let W := dmCut 1 dmv1; some (some (.RetD (0 :: M) W))) else none
  | _ => none

-- R:step_RetB_tok0
def dmR8 : DMSt → Option (Option DMSt)
  | .RetB M dmv1 => if dmHas [0] dmv1 then (let W := dmCut 1 dmv1; some (some (.FwdC M (tok0 W)))) else none
  | _ => none

-- R:step_RetA_tok0
def dmR9 : DMSt → Option (Option DMSt)
  | .RetA M dmv1 => if dmHas [0] dmv1 then (let W := dmCut 1 dmv1; some (some (.FwdC M (tok0 (tok1 W))))) else none
  | _ => none

-- R:step_RetB0_tok0
def dmR10 : DMSt → Option (Option DMSt)
  | .RetB0 M dmv1 => if dmHas [0] dmv1 then (let W := dmCut 1 dmv1; some (some (.RetE (bumpO (bumpO M)) W))) else none
  | _ => none

-- R:step_RetA0_tok0
def dmR11 : DMSt → Option (Option DMSt)
  | .RetA0 M dmv1 => if dmHas [0] dmv1 then (let W := dmCut 1 dmv1; some (some (.RetC (bumpO (bumpO M)) W))) else none
  | _ => none

-- R:step_RetD_tok1
def dmR12 : DMSt → Option (Option DMSt)
  | .RetD M dmv1 => if dmHas [1] dmv1 then (let W := dmCut 1 dmv1; some (some (.RetB0 M W))) else none
  | _ => none

-- R:step_RetB0_tok1
def dmR13 : DMSt → Option (Option DMSt)
  | .RetB0 M dmv1 => if dmHas [1] dmv1 then (let W := dmCut 1 dmv1; some (some (.RetA0 M W))) else none
  | _ => none

-- R:step_RetE_tok1
def dmR14 : DMSt → Option (Option DMSt)
  | .RetE M dmv1 => if dmHas [1] dmv1 then (let W := dmCut 1 dmv1; some (some (.RetC M W))) else none
  | _ => none

-- R:step_RetC_tok1
def dmR15 : DMSt → Option (Option DMSt)
  | .RetC M dmv1 => if dmHas [1] dmv1 then (let W := dmCut 1 dmv1; some (some (.FwdC M (tok0 (tok0 W))))) else none
  | _ => none

-- R:step_RetF_tok1
def dmR16 : DMSt → Option (Option DMSt)
  | .RetF M dmv1 => if dmHas [1] dmv1 then (let W := dmCut 1 dmv1; some (some (.FwdC M (tok0 (tok0 W))))) else none
  | _ => none

-- R:step_RetB_tok1
def dmR17 : DMSt → Option (Option DMSt)
  | .RetB M dmv1 => if dmHas [1] dmv1 then (let W := dmCut 1 dmv1; some (some (.RetA M W))) else none
  | _ => none

-- R:step_FwdC_1_retC
def dmR18 : DMSt → Option (Option DMSt)
  | .FwdC (1 :: Lp) W => some (some (.RetC (bumpO (bumpO Lp)) W))
  | _ => none

-- R:step_FwdC_3_retB0
def dmR19 : DMSt → Option (Option DMSt)
  | .FwdC (3 :: Lp) W => some (some (.RetB0 (0 :: bumpO (bumpO Lp)) W))
  | _ => none

-- R:step_FwdC_add4
def dmR20 : DMSt → Option (Option DMSt)
  | .FwdC ((a + 4) :: Lp) W => some (some (.FwdC (a :: Lp) (tok01 (tok01 W))))
  | _ => none

-- R:step_RetC_tok01
def dmR21 : DMSt → Option (Option DMSt)
  | .RetC M dmv1 => if dmHas [0, 1] dmv1 then (let W := dmCut 2 dmv1; some (some (.RetB0 (0 :: M) W))) else none
  | _ => none

-- R:step_RetB0_0_tok01
def dmR22 : DMSt → Option (Option DMSt)
  | .RetB0 (0 :: M) dmv1 => if dmHas [0, 1] dmv1 then (let W := dmCut 2 dmv1; some (some (.RetC (2 :: M) W))) else none
  | _ => none

-- R:step_RetC_tok01_2
def dmR23 : DMSt → Option (Option DMSt)
  | .RetC M dmv2 => if dmHas [0, 1] dmv2 then (let dmv1 := dmCut 2 dmv2; if dmHas [0, 1] dmv1 then (let W := dmCut 2 dmv1; some (some (.RetC (2 :: M) W))) else none) else none
  | _ => none

-- R:step_RetB0_0_tok01_2
def dmR24 : DMSt → Option (Option DMSt)
  | .RetB0 (0 :: M) dmv2 => if dmHas [0, 1] dmv2 then (let dmv1 := dmCut 2 dmv2; if dmHas [0, 1] dmv1 then (let W := dmCut 2 dmv1; some (some (.RetB0 (0 :: 2 :: M) W))) else none) else none
  | _ => none

-- R:eval_FwdC_4k1
def dmR25 : DMSt → Option (Option DMSt)
  | .FwdC ((dmv1) :: Lp) W => if dmv1 ≥ 1 ∧ (dmv1 - 1) % 4 = 0 then (let k := (dmv1 - 1) / 4; some (some (.RetC (List.replicate k 2 ++ bumpO (bumpO Lp)) W))) else none
  | _ => none

-- R:eval_FwdC_4k3
def dmR26 : DMSt → Option (Option DMSt)
  | .FwdC ((dmv1) :: Lp) W => if dmv1 ≥ 3 ∧ (dmv1 - 3) % 4 = 0 then (let k := (dmv1 - 3) / 4; some (some (.RetB0 (0 :: (List.replicate k 2 ++ bumpO (bumpO Lp))) W))) else none
  | _ => none

-- R:step_FwdC_nil_tok01
def dmR27 : DMSt → Option (Option DMSt)
  | .FwdC [] dmv1 => if dmHas [0, 1] dmv1 then (let W := dmCut 2 dmv1; some (some (.RetC [1] W))) else none
  | _ => none

def dmPad : DMSt → DMSt
  | .FwdC a0 a1 => .FwdC a0 (padZ a1)
  | .RetA a0 a1 => .RetA a0 (padZ a1)
  | .RetA0 a0 a1 => .RetA0 a0 (padZ a1)
  | .RetB a0 a1 => .RetB a0 (padZ a1)
  | .RetB0 a0 a1 => .RetB0 a0 (padZ a1)
  | .RetC a0 a1 => .RetC a0 (padZ a1)
  | .RetD a0 a1 => .RetD a0 (padZ a1)
  | .RetE a0 a1 => .RetE a0 (padZ a1)
  | .RetF a0 a1 => .RetF a0 (padZ a1)

def dmStep0 (s : DMSt) : Option (Option DMSt) :=
  dmR0 s <|> dmR1 s <|> dmR2 s <|> dmR3 s <|> dmR4 s <|> dmR5 s <|> dmR6 s <|> dmR7 s <|> dmR8 s <|> dmR9 s <|> dmR10 s <|> dmR11 s <|> dmR12 s <|> dmR13 s <|> dmR14 s <|> dmR15 s <|> dmR16 s <|> dmR17 s <|> dmR18 s <|> dmR19 s <|> dmR20 s <|> dmR21 s <|> dmR22 s <|> dmR23 s <|> dmR24 s <|> dmR25 s <|> dmR26 s <|> dmR27 s

def dmStart : DMSt := .FwdC default default

def dmStep (s : DMSt) : Option DMSt := match dmStep0 (dmPad s) with | some r => r | none => none

def dmCfg : DMSt → Cfg (Fin 2) (Fin 6)
  | .FwdC a0 a1 => FwdC a0 a1
  | .RetA a0 a1 => RetA a0 a1
  | .RetA0 a0 a1 => RetA0 a0 a1
  | .RetB a0 a1 => RetB a0 a1
  | .RetB0 a0 a1 => RetB0 a0 a1
  | .RetC a0 a1 => RetC a0 a1
  | .RetD a0 a1 => RetD a0 a1
  | .RetE a0 a1 => RetE a0 a1
  | .RetF a0 a1 => RetF a0 a1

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
