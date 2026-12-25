/-
Runnable copy of DeepMind's macro steps for 1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_HHH1RA.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_HHH1RA/Proof.lean
    (main, commit b4d84c3)
Copyright 2026 Google LLC, Apache License 2.0 (tools/outside/LICENSE-APACHE). Changed: definitions extracted by
tools/outside/dm_extract.py into plain Lean 4.34 without Mathlib; the proofs are left out.

The step function is DeepMind's own `stepStack` (one call is one macro step); the start and the decoding are theirs too.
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

structure GuardedStackSpec (Γ : Type) (Tok : Type) where
  word : Tok → List Γ
  stride : Tok → ℕ
  offset : Tok → ℕ
  base : List Γ

def encGuardedHalf {Γ : Type} {Tok : Type} [Inhabited Γ]
    (spec : GuardedStackSpec Γ Tok) (xs : List (Tok × ℕ)) : ListBlank Γ :=
  dmListRec (spec.base +> default)
    (fun f _ ih => ((spec.word f.1) ^ (spec.stride f.1 * f.2 + spec.offset f.1)) +> ih) xs

structure GuardedStackState (StackMode : Type) (TokL : Type) (TokR : Type) where
  mode : StackMode
  L : List (TokL × ℕ)
  R : List (TokR × ℕ)
deriving Repr

inductive StackMode where
  | mA0
  | mDR
  | mA1
  | mA1z
  deriving DecidableEq, Repr

inductive TokL where
  | Z
  | O
  | WL
  deriving DecidableEq, Repr

inductive TokR where
  | O
  | WR
  deriving DecidableEq, Repr

def pushOL : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, (.O, d) :: rest => (.O, d + k + 1) :: rest
  | k + 1, L => (.O, k) :: L

def pushWL : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, (.WL, d) :: rest => (.WL, d + k + 1) :: rest
  | k + 1, L => (.WL, k) :: L

def mergeZerosBeforeOL (tot ok : ℕ) (rest : List (TokL × ℕ)) : List (TokL × ℕ) :=
  if 3 ≤ tot then
    let tail := match ok with | 0 => rest | ok' + 1 => (.O, ok') :: rest
    let body := pushWL 1 tail
    match tot - 3 with
    | 0 => body
    | r' + 1 => (.Z, r') :: body
  else
    match tot with
    | 0 => (.O, ok) :: rest
    | t' + 1 => (.Z, t') :: (.O, ok) :: rest

def pushZL : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | _ + 1, [] => []
  | c + 1, (.Z, z) :: rest =>
    match rest with
    | [] => []
    | (.O, ok) :: r2 => mergeZerosBeforeOL (c + z + 2) ok r2
    | (.WL, wk) :: r2 => (.Z, z + c + 1) :: (.WL, wk) :: r2
    | (.Z, z2) :: r2 => (.Z, z + c + 1) :: (.Z, z2) :: r2
  | c + 1, (.O, ok) :: rest => mergeZerosBeforeOL (c + 1) ok rest
  | c + 1, (.WL, wk) :: rest => (.Z, c) :: (.WL, wk) :: rest

def pushOR : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | k + 1, (.O, d) :: rest => (.O, d + k + 1) :: rest
  | k + 1, R => (.O, k) :: R

def pushWR : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | k + 1, [] =>
    match k with
    | 0 => [(.O, 0)]
    | k' + 1 => [(.WR, k'), (.O, 0)]
  | k + 1, (.WR, d) :: rest => (.WR, d + k + 1) :: rest
  | k + 1, (.O, d) :: rest => (.WR, k) :: (.O, d) :: rest

def popL1 : List (TokL × ℕ) → Bool × List (TokL × ℕ)
  | [] => (false, [])
  | (.Z, 0) :: rest => (false, rest)
  | (.Z, d + 1) :: rest => (false, (.Z, d) :: rest)
  | (.O, 0) :: rest => (true, rest)
  | (.O, d + 1) :: rest => (true, (.O, d) :: rest)
  | (.WL, 0) :: rest => (false, pushZL 2 (pushOL 1 rest))
  | (.WL, d + 1) :: rest => (false, pushZL 2 (pushOL 1 ((.WL, d) :: rest)))

def loutExp : ℕ → List (TokL × ℕ)
  | 0 => [(.Z, 0), (.O, 4), (.WL, 0)]
  | m + 1 => [(.Z, 0), (.O, 4 * m + 8), (.Z, 4 * m + 3), (.WL, 0)]

def sweepA1OInto (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (z : Bool) :
    GuardedStackState StackMode TokL TokR :=
  match L with
  | (.O, d + 1) :: rest =>
    let cnt := d + 2
    let pairs := cnt / 2
    let R' := if z then pushWR pairs R else pushWR (pairs - 1) (pushOR 1 R)
    if cnt % 2 = 0 then ⟨.mA1z, rest, R'⟩ else ⟨.mA1z, (.O, 0) :: rest, R'⟩
  | _ =>
    if z then
      match R with
      | [] => ⟨.mA1, L, []⟩
      | _ => ⟨.mA1z, L, R⟩
    else ⟨.mA1, L, R⟩

def finishA0Step (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    GuardedStackState StackMode TokL TokR :=
  match R with
  | [] => ⟨.mDR, pushOL 1 L, [(.O, 0)]⟩
  | (.O, d) :: rest => ⟨.mA0, pushOL (d + 1) L, rest⟩
  | (.WR, 0) :: rest => ⟨.mDR, pushOL 2 L, pushOR 1 rest⟩
  | (.WR, 1) :: rest => ⟨.mDR, pushOL 2 L, pushOR 1 ((.WR, 0) :: rest)⟩
  | (.WR, d + 2) :: rest => ⟨.mA1, pushOL 1 L, pushOR 3 ((.WR, d) :: rest)⟩

def finishD0Step (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match L with
  | [] => some ⟨.mA0, [(.O, 2)], R⟩
  | (.O, 0) :: _ => none
  | (.O, d + 1) :: rest => some ⟨.mA0, (.O, d + 1) :: rest, R⟩
  | (.Z, 0) :: rest =>
    match rest with
    | [] => some ⟨.mA0, [(.O, 2)], R⟩
    | (.O, ok) :: r2 => some ⟨.mDR, pushZL 2 ((.O, ok) :: r2), R⟩
    | _ =>
      let L2 := (popL1 rest).2
      let L3 := (popL1 L2).2
      some (finishA0Step (pushOL 3 L3) R)
  | (.Z, 1) :: rest =>
    match rest with
    | [] => some ⟨.mA0, [(.O, 2)], R⟩
    | (.O, ok) :: r2 =>
      let L3 := match ok with | 0 => r2 | ok' + 1 => (.O, ok') :: r2
      some (sweepA1OInto L3 (pushOR 3 R) false)
    | _ =>
      let L3 := (popL1 rest).2
      some (finishA0Step (pushOL 3 L3) R)
  | (.Z, 2) :: rest => some (finishA0Step (pushOL 3 rest) R)
  | (.Z, d + 3) :: rest => some (finishA0Step (pushOL 3 ((.Z, d) :: rest)) R)
  | (.WL, 0) :: rest => some (finishA0Step (pushOL 4 rest) R)
  | (.WL, d + 1) :: rest => some (finishA0Step (pushOL 4 ((.WL, d) :: rest)) R)

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mA0 => some (finishA0Step s.L s.R)
  | .mDR =>
    match s.R with
    | [] => finishD0Step s.L []
    | (.O, d) :: rest => some ⟨.mDR, pushZL (d + 1) s.L, rest⟩
    | (.WR, 0) :: rest => finishD0Step (pushZL 1 s.L) rest
    | (.WR, 1) :: rest => finishD0Step (pushZL 1 s.L) ((.WR, 0) :: rest)
    | (.WR, d + 2) :: rest =>
      let tailR := (.WR, d + 1) :: rest
      let (b2, L2) := popL1 s.L
      if !b2 then
        let (b3, L3) := popL1 L2
        let R3 := pushOR 3 tailR
        if b3 then
          match s.L with
          | (.Z, 0) :: _ => some (sweepA1OInto L3 R3 false)
          | _ => some ⟨.mA1, L3, R3⟩
        else
          let Rtail := match d with | 0 => rest | d' + 1 => (.WR, d') :: rest
          some ⟨.mA1, pushOL 4 L3, pushOR 3 Rtail⟩
      else
        match d with
        | 0 => some ⟨.mDR, pushOL 5 s.L, pushOR 1 rest⟩
        | 1 => some ⟨.mA1, pushOL 4 s.L, pushOR 3 rest⟩
        | d' + 2 => some ⟨.mA1, pushOL 4 s.L, pushOR 3 ((.WR, d') :: rest)⟩
  | .mA1 =>
    match s.L with
    | (.O, d + 1) :: rest => some (sweepA1OInto ((.O, d + 1) :: rest) s.R false)
    | (.WL, d) :: rest =>
      match s.R with
      | [] => some ⟨.mA1z, rest, [(.O, 4 * d + 3)]⟩
      | _ =>
        let R1 := pushOR 1 s.R
        let tail := match d with | 0 => rest | d' + 1 => (.WL, d') :: rest
        some ⟨.mDR, pushOL 3 tail, pushOR 1 R1⟩
    | _ =>
      let (b1, L1) := popL1 s.L
      let R1 := pushOR 1 s.R
      if !b1 then
        let (b2, L2) := popL1 L1
        if !b2 then
          let (b3, L3) := popL1 L2
          let R3 := pushWR 1 R1
          if b3 then some (sweepA1OInto L3 R3 false)
          else some ⟨.mDR, pushOL 2 L3, pushOR 1 R1⟩
        else
          finishD0Step (pushOL 1 L2) R1
      else
        let (b2, L2) := popL1 L1
        if !b2 then some ⟨.mDR, pushOL 1 L2, pushOR 1 R1⟩
        else some ⟨.mA1z, L2, R1⟩
  | .mA1z =>
    match s.L, s.R with
    | [], (.WR, d) :: rest =>
      if d % 2 = 1 then
        some ⟨.mDR, loutExp ((d - 1) / 2), rest⟩
      else
        let R1 := pushWR 1 ((.WR, d) :: rest)
        some ⟨.mDR, [(.O, 1)], pushOR 1 R1⟩
    | (.WL, d) :: rest, _ => some ⟨.mA1z, rest, pushOR (4 * (d + 1)) s.R⟩
    | (.O, d + 1) :: rest, _ => some (sweepA1OInto ((.O, d + 1) :: rest) s.R true)
    | _, _ =>
      let (b1, L1) := popL1 s.L
      let R1 := pushWR 1 s.R
      if !b1 then
        let (b2, L2) := popL1 L1
        if !b2 then
          let (b3, L3) := popL1 L2
          let R3 := pushWR 1 R1
          if b3 then some (sweepA1OInto L3 R3 false)
          else some ⟨.mDR, pushOL 2 L3, pushOR 1 R1⟩
        else
          finishD0Step (pushOL 1 L2) R1
      else
        let (b2, L2) := popL1 L1
        if !b2 then some ⟨.mDR, pushOL 1 L2, pushOR 1 R1⟩
        else some ⟨.mA1z, L2, R1⟩

def specL : GuardedStackSpec (Fin 2) TokL where
  word := fun
    | .Z => [0]
    | .O => [1]
    | .WL => [0, 0, 0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word := fun
    | .O => [1]
    | .WR => [1, 0]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let lbL := encGuardedHalf specL s.L
  let lbR := encGuardedHalf specR s.R
  match s.mode with
  | .mA0 => ⟨some 0, ⟨0, lbL, lbR⟩⟩
  | .mDR => lbL {{3}}> lbR
  | .mA1 => ⟨some 0, ⟨1, lbL, lbR⟩⟩
  | .mA1z => ⟨some 0, ⟨1, lbL, (0 : Fin 2) >> lbR⟩⟩

def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [(.O, 0)], [(.O, 0)]⟩

def dmStart := s₀
def dmStep (s : type_of% dmStart) : Option (type_of% dmStart) := stepStack s
def dmStr (s : type_of% dmStart) : String := cfgStr (evalStackCfg s)
def dmWid (s : type_of% dmStart) : Nat := cfgWid (evalStackCfg s)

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
