/-
Runnable copy of DeepMind's macro steps for 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LA_1RCHHH_0LD1RD_0RA0RE_0RF1RC_1LF0LA.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LA_1RCHHH_0LD1RD_0RA0RE_0RF1RC_1LF0LA/Proof.lean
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
  | mC11
  | mC10
  | mF
  | mA
deriving Repr

inductive LBlock where
  | s1 (c : ℕ)
  | s2 (c : ℕ)
deriving Repr

inductive RBlock where
  | mk (z o : ℕ)
deriving Repr

def prependOnes : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (1 : Fin 2) >> prependOnes n t

def prependZeros : ℕ → zB → zB
  | 0, t => t
  | n + 1, t => (0 : Fin 2) >> prependZeros n t

def encLs : List LBlock → zB
  | [] => default
  | .s1 c :: Ls => (0 : Fin 2) >> (1 : Fin 2) >> prependOnes c (encLs Ls)
  | .s2 c :: Ls => (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> prependOnes c (encLs Ls)

def encRs : List RBlock → zB
  | [] => default
  | .mk z o :: Rs =>
    (0 : Fin 2) >> prependZeros z ((1 : Fin 2) >> (1 : Fin 2) >> prependOnes o (encRs Rs))

abbrev SegState := SegMode × ℕ × List LBlock × ℕ × List RBlock

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let Lb := prependOnes s.2.1 (encLs s.2.2.1)
  let Rb := prependOnes s.2.2.2.1 (encRs s.2.2.2.2)
  match s.1 with
  | .mC11 => ((1 : Fin 2) >> (1 : Fin 2) >> Lb) {{(2 : Fin 6)}}> Rb
  | .mC10 => ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> Lb) {{(2 : Fin 6)}}> Rb
  | .mF => Lb <{{(5 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> Rb)
  | .mA => Lb <{{(0 : Fin 6)}} ((0 : Fin 2) >> Rb)

def s₀ : SegState := (.mC11, 0, [], 0, [])

def cToLBase (is10 : Bool) (d : ℕ) (Ls : List LBlock) : ℕ × List LBlock :=
  match is10 with
  | false => (d + 1, Ls)
  | true => (0, .s1 (d + 1) :: Ls)

def push0L (is10 : Bool) (d : ℕ) (Ls : List LBlock) : List LBlock :=
  match is10 with
  | false => .s1 d :: Ls
  | true => .s2 (d + 1) :: Ls

def drainMod3 (is10 : Bool) (d : ℕ) (Ls : List LBlock) : ℕ → Bool × ℕ × List LBlock × Fin 3
  | 0 => (is10, d, Ls, 0)
  | 1 => (is10, d, Ls, 1)
  | 2 => (is10, d, Ls, 2)
  | r1 + 3 =>
    let p := cToLBase is10 d Ls
    drainMod3 true p.1 p.2 r1

def stepCSweep : List RBlock → Bool → ℕ → List LBlock → ℕ → Option SegState
  | [], is10, d, Ls, r1 =>
    let q := drainMod3 is10 d Ls r1
    let p := cToLBase q.1 q.2.1 q.2.2.1
    match q.2.2.2 with
    | ⟨0, _⟩ => some (.mF, p.1, p.2, 1, [])
    | ⟨1, _⟩ => some (.mC11, 0, .s1 (p.1 + 1) :: p.2, 0, [])
    | ⟨2, _⟩ => some (.mF, p.1 + 2, p.2, 1, [])
  | .mk z o :: Rs', is10, d, Ls, r1 =>
    let q := drainMod3 is10 d Ls r1
    let p := cToLBase q.1 q.2.1 q.2.2.1
    match q.2.2.2, z with
    | ⟨0, _⟩, 0 => stepCSweep Rs' false 0 (push0L q.1 q.2.1 q.2.2.1) (o + 1)
    | ⟨0, _⟩, 1 => some (.mF, p.1, p.2, o + 3, Rs')
    | ⟨0, _⟩, k + 2 => some (.mF, p.1, p.2, 1, .mk k o :: Rs')
    | ⟨1, _⟩, 0 => stepCSweep Rs' false (p.1 + 2) p.2 (o + 1)
    | ⟨1, _⟩, 1 => none
    | ⟨1, _⟩, 2 => stepCSweep Rs' false 0 (.s1 (p.1 + 1) :: p.2) (o + 2)
    | ⟨1, _⟩, k + 3 => some (.mC11, 0, .s1 (p.1 + 1) :: p.2, 0, .mk k o :: Rs')
    | ⟨2, _⟩, 0 => stepCSweep Rs' false 0 (.s1 (p.1 + 1) :: p.2) (o + 1)
    | ⟨2, _⟩, 1 => some (.mF, p.1 + 2, p.2, o + 3, Rs')
    | ⟨2, _⟩, k + 2 => some (.mF, p.1 + 2, p.2, 1, .mk k o :: Rs')

def stepF : ℕ → List LBlock → ℕ → List RBlock → SegState
  | d + 1, Ls, r1, Rs => (.mA, d, Ls, r1 + 2, Rs)
  | 0, [], r1, Rs => (.mF, 0, [], r1 + 1, Rs)
  | 0, .s1 c :: Ls', r1, Rs => (.mA, c, Ls', r1 + 3, Rs)
  | 0, .s2 c :: Ls', r1, Rs => (.mA, c, Ls', r1 + 4, Rs)

def popZeroL : List LBlock → ℕ × List LBlock
  | [] => (0, [])
  | .s1 c :: Ls' => (c + 1, Ls')
  | .s2 c :: Ls' => (0, .s1 c :: Ls')

def stepA : ℕ → List LBlock → ℕ → List RBlock → SegState
  | d + 1, Ls, 0, [] => (.mA, d, Ls, 0, [])
  | d + 1, Ls, 0, .mk z o :: Rs' => (.mA, d, Ls, 0, .mk (z + 1) o :: Rs')
  | d + 1, Ls, 1, Rs => (.mA, d, Ls, 0, Rs)
  | d + 1, Ls, o + 2, Rs => (.mA, d, Ls, 0, .mk 0 o :: Rs)
  | 0, Ls, 0, [] =>
    let p := popZeroL Ls
    (.mC11, p.1, p.2, 0, [])
  | 0, Ls, 0, .mk 0 o :: Rs' =>
    let p := popZeroL Ls
    (.mC11, 0, .s1 p.1 :: p.2, o + 1, Rs')
  | 0, Ls, 0, .mk 1 o :: Rs' =>
    let p := popZeroL Ls
    (.mA, p.1, p.2, o + 5, Rs')
  | 0, Ls, 0, .mk (k + 2) o :: Rs' =>
    let p := popZeroL Ls
    (.mA, p.1, p.2, 3, .mk k o :: Rs')
  | 0, Ls, 1, Rs => (.mC11, 0, Ls, 0, Rs)
  | 0, Ls, o + 2, Rs =>
    let p := popZeroL Ls
    (.mC11, p.1, p.2, o + 2, Rs)

def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mC11 => stepCSweep s.2.2.2.2 false s.2.1 s.2.2.1 s.2.2.2.1
  | .mC10 => stepCSweep s.2.2.2.2 true s.2.1 s.2.2.1 s.2.2.2.1
  | .mF => some (stepF s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
  | .mA => some (stepA s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)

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
