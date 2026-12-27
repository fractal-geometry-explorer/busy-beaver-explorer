/-
Runnable copy of DeepMind's macro steps for 1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LAHHH.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LAHHH/Proof.lean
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
  | mA
  | mB
  | mC
  | mD
  | mE
deriving Repr

def oneRunsL : ℕ → List Bool → List Bool
  | 0, Ls => Ls
  | k + 1, Ls => true :: oneRunsL k Ls

def zeroRunsR : ℕ → List Bool → List Bool
  | 0, Rs => Rs
  | k + 1, Rs => zeroRunsR k (false :: Rs)

def encBits : List Bool → zB
  | [] => default
  | false :: rest => (0 : Fin 2) >> encBits rest
  | true :: rest => (1 : Fin 2) >> encBits rest

abbrev SegState := SegMode × ℕ × List Bool × List Bool

def modeToQ : SegMode → Fin 6
  | .mA => 0
  | .mB => 1
  | .mC => 2
  | .mD => 3
  | .mE => 4

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  (encBits (oneRunsL s.2.1 s.2.2.1)) <{{modeToQ s.1}} (encBits s.2.2.2)

def s₀ : SegState := (.mC, 1, [false, false, true, false, false, true, true], [false, true, true])

def pushLBit (b : Bool) (k : ℕ) (Ls : List Bool) : ℕ × List Bool :=
  if b then (k + 1, Ls) else (0, false :: oneRunsL k Ls)

def pushL2 (nw br : Bool) (k : ℕ) (Ls : List Bool) : ℕ × List Bool :=
  let p1 := pushLBit nw k Ls
  pushLBit br p1.1 p1.2

def stepDLoop (Rs : List Bool) : List Bool → SegState
  | [] => (.mB, 0, [], true :: Rs)
  | false :: Ls' => (.mB, 0, Ls', true :: Rs)
  | true :: Ls' => stepDLoop (false :: Rs) Ls'

def popR : List Bool → Bool × List Bool
  | [] => (false, [])
  | b :: Rs' => (b, Rs')

def stepMacro : SegState → Option SegState
  | (.mD, k, Ls, Rs) => some (stepDLoop (zeroRunsR k Rs) Ls)
  | (.mB, 0, [], Rs) => some (.mC, 0, [], false :: Rs)
  | (.mB, 0, false :: Ls', Rs) => some (.mC, 0, Ls', false :: Rs)
  | (.mB, 0, true :: Ls', Rs) =>
    let (br, Rs') := popR Rs
    let (k', Ls'') := pushL2 false br 0 Ls'
    some (.mE, k', Ls'', Rs')
  | (.mB, k + 1, Ls, Rs) =>
    let (br, Rs') := popR Rs
    let (k', Ls'') := pushL2 false br k Ls
    some (.mE, k', Ls'', Rs')
  | (.mC, 0, [], Rs) =>
    let (br, Rs') := popR Rs
    let (k', Ls'') := pushL2 false br 0 []
    some (.mA, k', Ls'', Rs')
  | (.mC, 0, false :: Ls', Rs) =>
    let (br, Rs') := popR Rs
    let (k', Ls'') := pushL2 false br 0 Ls'
    some (.mA, k', Ls'', Rs')
  | (.mC, 0, true :: Ls', Rs) => some (.mD, 0, Ls', true :: Rs)
  | (.mC, k + 1, Ls, Rs) => some (.mD, k, Ls, true :: Rs)
  | (.mA, 0, [], Rs) =>
    let (br, Rs') := popR Rs
    let (k', Ls'') := pushL2 true br 0 []
    some (.mB, k', Ls'', Rs')
  | (.mA, 0, false :: Ls', Rs) =>
    let (br, Rs') := popR Rs
    let (k', Ls'') := pushL2 true br 0 Ls'
    some (.mB, k', Ls'', Rs')
  | (.mA, 0, [true], Rs) => some (.mA, 0, [], true :: false :: Rs)
  | (.mA, 0, true :: false :: Ls', Rs) => some (.mA, 0, Ls', true :: false :: Rs)
  | (.mA, 0, true :: true :: _, _) => none
  | (.mA, 1, [], Rs) => some (.mA, 0, [], true :: false :: Rs)
  | (.mA, 1, false :: Ls', Rs) => some (.mA, 0, Ls', true :: false :: Rs)
  | (.mA, 1, true :: _, _) => none
  | (.mA, _ + 2, _, _) => none
  | (.mE, 0, [], Rs) =>
    let (br, Rs') := popR Rs
    let (k', Ls'') := pushL2 false br 0 []
    some (.mA, k', Ls'', Rs')
  | (.mE, 0, false :: Ls', Rs) =>
    let (br, Rs') := popR Rs
    let (k', Ls'') := pushL2 false br 0 Ls'
    some (.mA, k', Ls'', Rs')
  | (.mE, 0, true :: Ls', Rs) =>
    let (br, Rs') := popR Rs
    let (k', Ls'') := pushL2 true br 0 Ls'
    some (.mC, k', Ls'', Rs')
  | (.mE, k + 1, Ls, Rs) =>
    let (br, Rs') := popR Rs
    let (k', Ls'') := pushL2 true br k Ls
    some (.mC, k', Ls'', Rs')

def dmStart := s₀
def dmStep (s : type_of% dmStart) : Option (type_of% dmStart) := stepMacro s
def dmStr (s : type_of% dmStart) : String := cfgStr (evalCfg s)
def dmWid (s : type_of% dmStart) : Nat := cfgWid (evalCfg s)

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
