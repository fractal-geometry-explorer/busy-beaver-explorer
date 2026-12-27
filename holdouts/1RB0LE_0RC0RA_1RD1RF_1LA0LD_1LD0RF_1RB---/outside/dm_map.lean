/-
Runnable copy of DeepMind's macro steps for 1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RBHHH.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RBHHH/SolutionPart0.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RBHHH/SolutionPart1.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RBHHH/SolutionPart2.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RBHHH/Proof.lean
    (main, commit b4d84c3)
Copyright 2026 Google LLC, Apache License 2.0 (tools/outside/LICENSE-APACHE). Changed: definitions extracted by
tools/outside/dm_extract.py into plain Lean 4.34 without Mathlib; the proofs are left out.

The step function is DeepMind's own `stepBase` (one call is one macro step); the start and the decoding are theirs too.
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

structure CCfg (Γ Λ : Type) where
  q : Λ
  cur : Γ
  l : List Γ
  r : List Γ
  deriving DecidableEq, Repr

abbrev CCfg.head {Γ Λ : Type} (c : CCfg Γ Λ) : Γ := c.cur

abbrev CCfg.left {Γ Λ : Type} (c : CCfg Γ Λ) : List Γ := c.l

abbrev CCfg.right {Γ Λ : Type} (c : CCfg Γ Λ) : List Γ := c.r

def sigma207To491 : Fin 6 → Fin 6
  | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 4 | 4 => 1 | 5 => 5

inductive Mode where
  | mFwdA
  | mFwdB
  | mRetC
  | mRetD
  | mRetF
  deriving DecidableEq, Repr

inductive Side where
  | nil
  | tZ (k : ℕ) (rest : Side)
  | tO (k : ℕ) (rest : Side)
  | tP (k : ℕ) (rest : Side)
  deriving DecidableEq, Repr

structure BaseState where
  mode : Mode
  ls : Side
  rs : Side
  deriving DecidableEq, Repr

def peelZ (k : ℕ) (rest : Side) : Side :=
  match k with | 0 => rest | km + 1 => .tZ km rest

def peelO (k : ℕ) (rest : Side) : Side :=
  match k with | 0 => rest | km + 1 => .tO km rest

def peelP (k : ℕ) (rest : Side) : Side :=
  match k with | 0 => rest | km + 1 => .tP km rest

def pushO (k : ℕ) : Side → Side
  | .tO k2 rest => .tO (k2 + k + 1) rest
  | s => .tO k s

def pushP (d : ℕ) : Side → Side
  | .tP d2 rest => .tP (d2 + d + 1) rest
  | s => .tP d s

def pushZ (z : ℕ) : Side → Side
  | .nil => .nil
  | .tZ k rest => .tZ (k + z + 1) rest
  | .tO k rest =>
    let tail := pushP 0 (peelO k rest)
    match z with
    | 0 => tail
    | zm + 1 => .tZ zm tail
  | .tP k rest => .tZ z (.tP k rest)

def stepBase (s : BaseState) : Option (BaseState × ℕ) :=
  match s.mode, s.ls, s.rs with
  | .mFwdA, l, .nil =>
    some (⟨.mFwdB, pushO 0 l, .nil⟩, 1)
  | .mFwdA, l, .tZ k r1 =>
    some (⟨.mFwdB, pushO 0 l, peelZ k r1⟩, 1)
  | .mFwdA, l, .tO k r1 =>
    some (⟨.mRetF, l, pushZ 0 (peelO k r1)⟩, 1)
  | .mFwdA, l, .tP k r1 =>
    some (⟨if k % 2 == 0 then .mFwdB else .mFwdA, pushP k l, r1⟩, 2 * (k + 1))
  | .mFwdB, l, .nil =>
    some (⟨.mRetD, pushO 0 l, .tO 0 .nil⟩, 2)
  | .mFwdB, l, .tP k r1 =>
    some (⟨if k % 2 == 0 then .mFwdA else .mFwdB, pushP k l, r1⟩, 2 * (k + 1))
  | .mFwdB, l, .tO k r1 =>
    some (⟨.mFwdB, pushZ k l, r1⟩, k + 1)
  | .mFwdB, l, .tZ (km + 1) r1 =>
    some (⟨.mRetD, pushO 0 l, pushO 0 (peelZ km r1)⟩, 2)
  | .mFwdB, l, .tZ 0 .nil =>
    some (⟨.mRetD, pushO 0 l, .tO 0 .nil⟩, 2)
  | .mFwdB, l, .tZ 0 (.tZ k2 r2) =>
    some (⟨.mRetD, pushO 0 l, pushO 0 (peelZ k2 r2)⟩, 2)
  | .mFwdB, l, .tZ 0 (.tP k2 r2) =>
    some (⟨.mRetD, pushO 0 l, pushO 1 (peelP k2 r2)⟩, 2)
  | .mFwdB, l, .tZ 0 (.tO k2 r2) =>
    some (⟨.mFwdA, pushP 0 l, peelO k2 r2⟩, 2)
  | .mRetC, .nil, r =>
    some (⟨.mRetD, .nil, pushO 0 r⟩, 1)
  | .mRetC, .tZ k l1, r =>
    some (⟨.mRetD, peelZ k l1, pushO 0 r⟩, 1)
  | .mRetC, .tO k l1, r =>
    some (⟨.mFwdA, pushZ 0 (peelO k l1), r⟩, 1)
  | .mRetC, .tP k l1, r =>
    some (⟨.mRetC, l1, pushP k r⟩, 2 * (k + 1))
  | .mRetF, .nil, r =>
    some (⟨.mRetD, .nil, pushO 0 r⟩, 1)
  | .mRetF, .tZ k l1, r =>
    some (⟨.mRetD, peelZ k l1, pushO 0 r⟩, 1)
  | .mRetF, .tP k l1, r =>
    some (⟨.mRetC, l1, pushP k r⟩, 2 * (k + 1))
  | .mRetF, .tO _ _, _ =>
    none
  | .mRetD, .nil, r =>
    some (⟨.mFwdA, .tP 0 .nil, pushZ 0 r⟩, 4)
  | .mRetD, .tO k l1, r =>
    some (⟨.mRetC, peelO k l1, pushZ 0 r⟩, 1)
  | .mRetD, .tP k l1, r =>
    some (⟨.mRetF, peelP k l1, pushO 0 (pushZ 0 r)⟩, 2)
  | .mRetD, .tZ (km + 2) l1, r =>
    some (⟨.mFwdA, pushP 0 (peelZ km l1), pushZ 0 r⟩, 4)
  | .mRetD, .tZ 1 .nil, r =>
    some (⟨.mFwdA, .tP 0 .nil, pushZ 0 r⟩, 4)
  | .mRetD, .tZ 1 (.tZ k2 l2), r =>
    some (⟨.mFwdA, pushP 0 (peelZ k2 l2), pushZ 0 r⟩, 4)
  | .mRetD, .tZ 1 (.tP k2 l2), r =>
    some (⟨.mFwdA, pushP 0 (pushO 0 (peelP k2 l2)), pushZ 0 r⟩, 4)
  | .mRetD, .tZ 1 (.tO k2 l2), r =>
    some (⟨.mFwdB, pushZ 0 (peelO k2 l2), pushO 0 (pushZ 0 r)⟩, 3)
  | .mRetD, .tZ 0 .nil, r =>
    some (⟨.mFwdA, .tP 0 .nil, pushZ 0 r⟩, 4)
  | .mRetD, .tZ 0 (.tO k2 l2), r =>
    some (⟨.mRetF, peelO k2 l2, pushO 0 (pushZ 0 r)⟩, 2)
  | .mRetD, .tZ 0 (.tP k2 l2), r =>
    some (⟨.mFwdB, pushZ 0 (peelP k2 l2), pushO 0 (pushZ 0 r)⟩, 3)
  | .mRetD, .tZ 0 (.tZ (k2m + 1) l2), r =>
    some (⟨.mFwdA, pushP 0 (peelZ k2m l2), pushZ 0 r⟩, 4)
  | .mRetD, .tZ 0 (.tZ 0 .nil), r =>
    some (⟨.mFwdA, .tP 0 .nil, pushZ 0 r⟩, 4)
  | .mRetD, .tZ 0 (.tZ 0 (.tZ k3 l3)), r =>
    some (⟨.mFwdA, pushP 0 (peelZ k3 l3), pushZ 0 r⟩, 4)
  | .mRetD, .tZ 0 (.tZ 0 (.tP k3 l3)), r =>
    some (⟨.mFwdA, pushP 0 (pushO 0 (peelP k3 l3)), pushZ 0 r⟩, 4)
  | .mRetD, .tZ 0 (.tZ 0 (.tO k3 l3)), r =>
    some (⟨.mFwdB, pushZ 0 (peelO k3 l3), pushO 0 (pushZ 0 r)⟩, 3)

def repBit (b : Fin 2) : ℕ → List (Fin 2)
  | 0 => []
  | n + 1 => b :: repBit b n

def repP : ℕ → List (Fin 2)
  | 0 => []
  | n + 1 => 0 :: 1 :: repP n

def encodeSide : Side → ListBlank (Fin 2)
  | .nil => default
  | .tZ k rest => ListBlank.append (repBit 0 (k + 1)) (encodeSide rest)
  | .tO k rest => ListBlank.append (repBit 1 (k + 1)) (encodeSide rest)
  | .tP k rest => ListBlank.append (repP (k + 1)) (encodeSide rest)

def mkCfgR (q : Fin 6) (l r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨r.head, r.tail, l⟩⟩

def mkCfgL (q : Fin 6) (l r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨l.head, r, l.tail⟩⟩

def encodeBase (s : BaseState) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mFwdA => mkCfgR 3 (encodeSide s.ls) (encodeSide s.rs)
  | .mFwdB => mkCfgR 1 (encodeSide s.ls) (encodeSide s.rs)
  | .mRetC => mkCfgL 2 (encodeSide s.ls) (encodeSide s.rs)
  | .mRetD => mkCfgL 4 (encodeSide s.ls) (encodeSide s.rs)
  | .mRetF => mkCfgL 5 (encodeSide s.ls) (encodeSide s.rs)

inductive SideTok where
  | kP (k : ℕ)
  | kO (k : ℕ)
  | kZ (k : ℕ)
  deriving DecidableEq, Repr

def toksToSide : List SideTok → Side
  | [] => .nil
  | .kP k :: rest => .tP k (toksToSide rest)
  | .kO k :: rest => .tO k (toksToSide rest)
  | .kZ k :: rest => .tZ k (toksToSide rest)

inductive SegMode where
  | L_A
  | L_B
  | L_D
  | R_B
  | R_C
  | R_F
  deriving DecidableEq, Repr

structure SegState where
  mode : SegMode
  leadP : ℕ
  rest : List SideTok
deriving Repr

def toSide (leadP : ℕ) (rest : List SideTok) : Side :=
  match leadP with
  | 0 => toksToSide rest
  | n + 1 => .tP n (toksToSide rest)

def toBase (s : SegState) : BaseState :=
  match s.mode with
  | .L_A => ⟨.mFwdA, .nil, toSide s.leadP s.rest⟩
  | .L_B => ⟨.mFwdB, .nil, toSide s.leadP s.rest⟩
  | .L_D => ⟨.mRetD, .nil, toSide s.leadP s.rest⟩
  | .R_B => ⟨.mFwdB, toSide s.leadP s.rest, .nil⟩
  | .R_C => ⟨.mRetC, toSide s.leadP s.rest, .nil⟩
  | .R_F => ⟨.mRetF, toSide s.leadP s.rest, .nil⟩

def s₀ : SegState := ⟨.L_B, 2, []⟩

def dmConj (σ : Fin 6 → Fin 6) (f : Bool) (c : Cfg (Fin 2) (Fin 6)) : Cfg (Fin 2) (Fin 6) := ⟨c.q.map σ, if f then ⟨c.tape.head, c.tape.right, c.tape.left⟩ else c.tape⟩
def dmStart : BaseState := toBase s₀
def dmStep (s : BaseState) : Option (BaseState) := (stepBase s).map (·.1)
def dmStr (s : BaseState) : String := cfgStr (dmConj sigma207To491 false (encodeBase s))
def dmWid (s : BaseState) : Nat := cfgWid (dmConj sigma207To491 false (encodeBase s))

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
