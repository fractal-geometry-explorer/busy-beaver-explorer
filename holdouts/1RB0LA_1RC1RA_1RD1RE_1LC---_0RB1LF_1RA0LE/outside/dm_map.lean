/-
Runnable copy of DeepMind's macro steps for 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LA_1RC1RA_1RD1RE_1LCHHH_0RB1LF_1RA0LE.lean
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

inductive StackMode
  | mCR
  | mAL
  | mBL
  deriving DecidableEq, Repr

inductive TokL
  | L1
  | L01
  | L011
  deriving DecidableEq, Repr

inductive TokR
  | R0
  | R1
  | R01
  deriving DecidableEq, Repr

def pushL1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.L1, d) :: rest => (.L1, d + n + 1) :: rest
  | n + 1, xs => (.L1, n) :: xs

def pushL011 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.L011, d) :: rest => (.L011, d + n + 1) :: rest
  | n + 1, xs => (.L011, n) :: xs

def decL01 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L01, d) :: rest

def decL011 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L011, d) :: rest

def pushR1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, (.R1, d) :: rest => (.R1, d + n + 1) :: rest
  | n + 1, xs => (.R1, n) :: xs

def pushR01 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, (.R01, d) :: rest => (.R01, d + n + 1) :: rest
  | n + 1, xs => (.R01, n) :: xs

def pushR0One : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R0, d) :: rest => (.R0, d + 1) :: rest
  | (.R01, d) :: rest => (.R0, 0) :: (.R01, d) :: rest
  | (.R1, 0) :: rest => pushR01 1 rest
  | (.R1, d + 1) :: rest => (.R01, 0) :: (.R1, d) :: rest

def pushR0Many : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | _, [] => []
  | n + 1, (.R0, d) :: rest => (.R0, d + n + 1) :: rest
  | n + 1, (.R01, d) :: rest => (.R0, n) :: (.R01, d) :: rest
  | 1, (.R1, 0) :: rest => pushR01 1 rest
  | 1, (.R1, d + 1) :: rest => (.R01, 0) :: (.R1, d) :: rest
  | n + 2, (.R1, 0) :: rest => (.R0, n) :: pushR01 1 rest
  | n + 2, (.R1, d + 1) :: rest => (.R0, n) :: (.R01, 0) :: (.R1, d) :: rest

def pushR10Many : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, xs => pushR1 1 (pushR01 n (pushR0One xs))

def decR0 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.R0, d) :: rest

def decR1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.R1, d) :: rest

def decR01 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.R01, d) :: rest

def bounceAfterR0 (L : List (TokL × ℕ)) (z : ℕ) (k : ℕ) (rs3 : List (TokR × ℕ)) :
    GuardedStackState StackMode TokL TokR :=
  let tail1 := pushR1 1 (decR01 k rs3)
  let afterZeros := pushR0Many z tail1
  ⟨.mAL, L, pushR10Many 1 (pushR1 1 afterZeros)⟩

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mBL =>
      match s.L with
      | [] => some ⟨.mCR, [(.L1, 0)], s.R⟩
      | (.L1, d) :: ls => some ⟨.mBL, ls, pushR0Many (d + 1) s.R⟩
      | (.L01, d) :: ls => some ⟨.mCR, pushL1 2 (decL01 d ls), s.R⟩
      | (.L011, d) :: ls => some ⟨.mCR, pushL1 3 (decL011 d ls), s.R⟩
  | .mAL =>
      match s.L, s.R with
      | [(.L011, 3)], (.R1, 0) :: (.R01, 8) :: (.R0, d2 + 11) :: rs =>
          let tailAfter := pushR0Many d2 rs
          let pfxFrames : List (TokR × ℕ) :=
            [(.R01, 2), (.R0, 0), (.R01, 2), (.R0, 0), (.R01, 4), (.R0, 0)]
          some ⟨.mCR, [], pfxFrames ++ pushR01 9 tailAfter⟩
      | _, (.R1, 0) :: f1 :: rs2 =>
          let rAfterOpt : Option (List (TokR × ℕ)) :=
            match f1 with
            | (.R01, d1) => some ((.R1, 0) :: decR01 d1 rs2)
            | (.R0, d1) => some (decR0 d1 rs2)
            | (.R1, _) => none
          match rAfterOpt with
          | none => none
          | some rAfter =>
              match s.L with
              | [] => some ⟨.mBL, [], pushR0Many 3 rAfter⟩
              | (.L1, d) :: ls =>
                  if (d + 1) % 2 = 0 then
                    some ⟨.mAL, ls, pushR10Many ((d + 1) / 2) s.R⟩
                  else
                    some ⟨.mCR, ls, pushR0One (pushR10Many (d / 2) s.R)⟩
              | (.L01, 0) :: ls =>
                  some ⟨.mBL, pushL1 1 ls, pushR0Many 3 rAfter⟩
              | (.L01, d' + 1) :: ls =>
                  some ⟨.mCR, pushL1 2 (decL01 d' ls), pushR0Many 4 rAfter⟩
              | (.L011, 0) :: ls =>
                  some ⟨.mBL, pushL1 2 ls, pushR0Many 3 rAfter⟩
              | (.L011, d' + 1) :: ls =>
                  some ⟨.mCR, pushL1 3 (decL011 d' ls), pushR0Many 5 rAfter⟩
      | _, _ => none
  | .mCR =>
      match s.R with
      | [] => some ⟨.mAL, s.L, [(.R1, 0), (.R01, 0)]⟩
      | (.R01, d) :: rs =>
          let lMid := pushL011 1 s.L
          let lOut :=
            match d with
            | 0 => lMid
            | d' + 1 => (.L1, 2 * d' + 1) :: lMid
          match rs with
          | [] => some ⟨.mCR, lOut, []⟩
          | (.R0, 0) :: rs2 => some ⟨.mCR, lOut, rs2⟩
          | (.R0, 1) :: rs2 => some ⟨.mCR, lOut, (.R0, 0) :: rs2⟩
          | (.R0, d2' + 2) :: (.R01, k) :: rs3 =>
              some (bounceAfterR0 lOut d2' k rs3)
          | (.R0, _ + 2) :: _ => none
          | (.R1, d2) :: rs2 =>
              match d with
              | 0 => some ⟨.mAL, s.L, pushR10Many 1 (pushR1 (d2 + 1) rs2)⟩
              | d' + 1 => some ⟨.mBL, (.L1, 2 * d') :: lMid, pushR0One (decR1 d2 rs2)⟩
          | (.R01, _) :: _ => none
      | (.R0, 0) :: _ => none
      | (.R0, z' + 1) :: (.R01, k) :: rs3 =>
          some (bounceAfterR0 s.L z' k rs3)
      | (.R0, _ + 1) :: _ => none
      | (.R1, 0) :: rs =>
          let lAdd2 := pushL1 2 s.L
          match rs with
          | [] => some ⟨.mCR, lAdd2, []⟩
          | (.R0, 0) :: rs2 => some ⟨.mCR, lAdd2, rs2⟩
          | (.R0, 1) :: rs2 => some ⟨.mCR, lAdd2, (.R0, 0) :: rs2⟩
          | (.R0, d2' + 2) :: (.R01, k) :: rs3 =>
              some (bounceAfterR0 lAdd2 d2' k rs3)
          | (.R0, _ + 2) :: _ => none
          | (.R01, d2) :: rs2 =>
              some ⟨.mCR, pushL1 (2 * (d2 + 1)) s.L, pushR1 1 rs2⟩
          | (.R1, _) :: _ => none
      | (.R1, 1) :: rs =>
          some ⟨.mBL, s.L, pushR0Many 2 rs⟩
      | (.R1, d' + 2) :: rs =>
          match s.L with
          | (.L01, _) :: _ => none
          | (.L011, _) :: _ => none
          | _ => some ⟨.mBL, s.L, pushR0Many 2 ((.R1, d') :: rs)⟩

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L1 => [1]
    | .L01 => [0, 1]
    | .L011 => [0, 1, 1]
  stride _ := 1
  offset _ := 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .R0 => [0]
    | .R1 => [1]
    | .R01 => [0, 1]
  stride _ := 1
  offset _ := 1
  base := []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encGuardedHalf specL s.L
  let r := encGuardedHalf specR s.R
  match s.mode with
  | .mCR => l {{1}}> r
  | .mAL => l <{{5}} r
  | .mBL => l <{{0}} r

def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 0)], []⟩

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
