/-
Runnable copy of DeepMind's macro steps for 1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_HHH1LC.lean
    (pull request 109, open, commit 3392f63)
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
  | mAR
  | mBR
  | mCR
  | mDL
  | mFL
  deriving DecidableEq, Repr

inductive TokL where
  | L0
  | L1
  | LW
  deriving DecidableEq, Repr

inductive TokR where
  | R0
  | R1
  | RW
  deriving DecidableEq, Repr

def push1L : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, (.L1, d) :: rest => (.L1, d + k + 1) :: rest
  | k + 1, L => (.L1, k) :: L

def pushLWs : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, (.LW, d) :: rest => (.LW, d + k + 1) :: rest
  | k + 1, L => (.LW, k) :: L

def push0L : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | _ + 1, [] => []
  | k + 1, (.L0, d) :: rest => (.L0, d + k + 1) :: rest
  | k + 1, (.LW, d) :: rest => (.L0, k) :: (.LW, d) :: rest
  | k + 1, (.L1, 0) :: rest => (.L0, k) :: (.L1, 0) :: rest
  | k + 1, (.L1, 1) :: rest => (.L0, k) :: (.L1, 1) :: rest
  | k + 1, (.L1, d' + 2) :: rest =>
      let tail1 := match d' with | 0 => rest | m + 1 => (.L1, m) :: rest
      let body := pushLWs 1 tail1
      match k with
      | 0 => body
      | k' + 1 => (.L0, k') :: body

def push1R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | k + 1, (.R1, d) :: rest => (.R1, d + k + 1) :: rest
  | k + 1, R => (.R1, k) :: R

def pushRWs : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | k + 1, (.RW, d) :: rest => (.RW, d + k + 1) :: rest
  | k + 1, R => (.RW, k) :: R

def push0R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | _ + 1, [] => []
  | k + 1, (.R0, d) :: rest => (.R0, d + k + 1) :: rest
  | k + 1, (.RW, d) :: rest => (.R0, k) :: (.RW, d) :: rest
  | k + 1, (.R1, d) :: rest =>
      let tail1 := match d with | 0 => rest | d' + 1 => (.R1, d') :: rest
      let body := pushRWs 1 tail1
      match k with
      | 0 => body
      | k' + 1 => (.R0, k') :: body

def push1101R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | n + 1, R => push1R 2 (pushRWs 1 (push1101R n R))

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mAR =>
    match s.R with
    | [] => some ⟨.mBR, push1L 1 s.L, []⟩
    | (.RW, d) :: Rt =>
      if d % 2 == 1 then
        let k := (d + 1) / 2
        some ⟨.mAR, pushLWs k s.L, Rt⟩
      else
        let k := d / 2
        some ⟨.mBR, push1L 1 (pushLWs k s.L), push1R 1 Rt⟩
    | (.R1, d) :: Rt =>
      let tailR := match d with | 0 => Rt | d' + 1 => (.R1, d') :: Rt
      some ⟨.mDL, s.L, push0R 1 tailR⟩
    | (.R0, 0) :: Rt => some ⟨.mBR, push1L 1 s.L, Rt⟩
    | (.R0, d' + 1) :: Rt =>
      match s.L with
      | [] => some ⟨.mBR, [(.L1, 0)], push1R 1 ((.R0, d') :: Rt)⟩
      | _ :: _ => some ⟨.mDL, push0L 1 s.L, (.R0, d') :: Rt⟩
  | .mBR =>
    match s.R with
    | [] =>
      match s.L with
      | (.L1, dL) :: Lt =>
        let tailL := match dL with | 0 => Lt | m + 1 => (.L1, m) :: Lt
        some ⟨.mDL, push0L 1 tailL, []⟩
      | _ => none
    | (.R0, d) :: Rt =>
      match s.L with
      | (.L1, dL) :: Lt =>
        let tailL := match dL with | 0 => Lt | m + 1 => (.L1, m) :: Lt
        some ⟨.mDL, push0L 1 tailL, (.R0, d) :: Rt⟩
      | _ => none
    | (.RW, d) :: Rt =>
      match s.L with
      | (.L1, dL) :: Lt =>
        let tailL := match dL with | 0 => Lt | m + 1 => (.L1, m) :: Lt
        some ⟨.mDL, push0L 1 tailL, (.RW, d) :: Rt⟩
      | _ => none
    | (.R1, d) :: Rt =>
      let L_mid := push1L 1 (push0L d (push1L 1 s.L))
      match Rt with
      | [] => some ⟨.mCR, L_mid, []⟩
      | (.R0, 0) :: Rt2 => some ⟨.mCR, L_mid, Rt2⟩
      | (.R0, d2' + 1) :: Rt2 =>
        let tailR2 := match d2' with | 0 => Rt2 | m + 1 => (.R0, m) :: Rt2
        some ⟨.mFL, L_mid, push1R 1 tailR2⟩
      | (.RW, 0) :: Rt2 => some ⟨.mCR, L_mid, push1R 1 Rt2⟩
      | (.RW, dw + 1) :: Rt2 =>
        let L_mid2 := push0L 1 L_mid
        if dw % 2 == 1 then
          let k := (dw + 1) / 2
          some ⟨.mAR, pushLWs k L_mid2, Rt2⟩
        else
          let k := dw / 2
          some ⟨.mBR, push1L 1 (pushLWs k L_mid2), push1R 1 Rt2⟩
      | (.R1, d2) :: Rt2 => some ⟨.mCR, L_mid, (.R1, d2) :: Rt2⟩
  | .mCR =>
    match s.R with
    | [] => some ⟨.mFL, s.L, [(.R1, 0)]⟩
    | (.R0, d) :: Rt =>
      let tailR := match d with | 0 => Rt | d' + 1 => (.R0, d') :: Rt
      some ⟨.mFL, s.L, push1R 1 tailR⟩
    | (.RW, d) :: Rt =>
      let tailR := match d with | 0 => Rt | d' + 1 => (.RW, d') :: Rt
      some ⟨.mFL, s.L, push1R 2 tailR⟩
    | (.R1, 0) :: Rt => some ⟨.mAR, push0L 1 s.L, Rt⟩
    | (.R1, 1) :: Rt =>
      some ⟨.mDL, push0L 1 s.L, push0R 1 Rt⟩
    | (.R1, 2) :: Rt =>
      some ⟨.mDL, push0L 1 s.L, push0R 1 ((.R1, 0) :: Rt)⟩
    | (.R1, d'' + 3) :: Rt =>
      match s.L with
      | [] => some ⟨.mBR, [(.L1, 0)], push1R 1 (push0R 1 ((.R1, d'' + 1) :: Rt))⟩
      | _ :: _ => some ⟨.mDL, push0L 1 s.L, push0R 1 ((.R1, d'' + 1) :: Rt)⟩
  | .mDL =>
    match s.L with
    | [] =>
      match s.R with
      | (.RW, d'' + 2) :: Rt =>
        if d'' % 2 == 0 then
          some ⟨.mAR, [(.LW, (d'' + 2) / 2)], Rt⟩
        else
          some ⟨.mBR, [(.L1, 0)], push1R 1 ((.RW, d'' + 2) :: Rt)⟩
      | R => some ⟨.mBR, [(.L1, 0)], push1R 1 R⟩
    | (.LW, d) :: Lt => some ⟨.mDL, Lt, push1101R (d + 1) s.R⟩
    | (.L1, d) :: Lt => some ⟨.mDL, Lt, push1R (d + 1) s.R⟩
    | (.L0, 0) :: Lt =>
      match Lt with
      | (.L1, d2) :: Lt2 => some ⟨.mDL, Lt2, push1R d2 (pushRWs 1 s.R)⟩
      | (.LW, d2) :: Lt2 =>
        let tailLW := match d2 with | 0 => Lt2 | m + 1 => (.LW, m) :: Lt2
        some ⟨.mBR, push1L 4 tailLW, push1R 1 s.R⟩
      | _ => some ⟨.mBR, [(.L1, 0)], push1R 1 s.R⟩
    | (.L0, d' + 1) :: Lt =>
      let tailL := match d' with | 0 => Lt | m + 1 => (.L0, m) :: Lt
      match s.R with
      | (.RW, dr'' + 2) :: Rt =>
        if dr'' % 2 == 0 then
          some ⟨.mAR, pushLWs ((dr'' + 2) / 2 + 1) tailL, Rt⟩
        else
          some ⟨.mBR, push1L 1 (push0L d' Lt), push1R 1 ((.RW, dr'' + 2) :: Rt)⟩
      | R => some ⟨.mBR, push1L 1 (push0L d' Lt), push1R 1 R⟩
  | .mFL =>
    match s.L with
    | (.L1, d' + 1) :: Lt =>
      let tailL := match d' with | 0 => Lt | m + 1 => (.L1, m) :: Lt
      some ⟨.mAR, push0L 1 tailL, push1R 1 s.R⟩
    | (.L1, 0) :: (.LW, d2) :: Lt2 =>
      let tailLW := match d2 with | 0 => Lt2 | m + 1 => (.LW, m) :: Lt2
      some ⟨.mAR, push0L 1 (push1L 1 tailLW), push1R 3 s.R⟩
    | (.L1, 0) :: (.L0, 0) :: (.L1, 0) :: Lt3 =>
      some ⟨.mFL, (.L1, 0) :: Lt3, push1R 2 s.R⟩
    | (.L1, 0) :: (.L0, 0) :: (.L1, d3' + 1) :: Lt3 =>
      let tail3 := match d3' with | 0 => Lt3 | m + 1 => (.L1, m) :: Lt3
      some ⟨.mAR, push0L 1 tail3, push1R 3 s.R⟩
    | _ => none

def specL : GuardedStackSpec (Fin 2) TokL where
  word := fun
    | .L0 => [0]
    | .L1 => [1]
    | .LW => [0, 1, 1, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word := fun
    | .R0 => [0]
    | .R1 => [1]
    | .RW => [0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let lbL := encGuardedHalf specL s.L
  let lbR := encGuardedHalf specR s.R
  match s.mode with
  | .mAR => lbL {{0}}> lbR
  | .mBR => lbL {{1}}> lbR
  | .mCR => lbL {{2}}> lbR
  | .mDL => lbL <{{3}} lbR
  | .mFL => lbL <{{5}} lbR

def s₀ : GuardedStackState StackMode TokL TokR := ⟨.mBR, [(.L1, 0)], []⟩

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
