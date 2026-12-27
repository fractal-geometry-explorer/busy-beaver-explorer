/-
Runnable copy of DeepMind's macro steps for 1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RD_1RC1LD_0LA1RA_1LE0RC_HHH1LF_0LA0LB/PriorGuarded.lean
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

structure CounterRecordSpec (Γ : Type) (Tok : Type) where
  delim : Tok → List Γ
  body : Tok → List Γ
  sfx : Tok → List Γ
  stride : Tok → ℕ
  offset : Tok → ℕ

def evalCounterRecord {Γ : Type} {Tok : Type}
    (spec : CounterRecordSpec Γ Tok) (r : Tok × ℕ) : List Γ :=
  spec.delim r.1 ++ ((spec.body r.1) ^ (spec.stride r.1 * r.2 + spec.offset r.1)) ++ spec.sfx r.1

def encCounterHalf {Γ : Type} {Tok : Type} [Inhabited Γ]
    (spec : CounterRecordSpec Γ Tok) : List (Tok × ℕ) → ListBlank Γ
  | [] => default
  | r :: rs => (evalCounterRecord spec r) +> encCounterHalf spec rs

structure GLCState (Mode : Type) (TokL : Type) (TokR : Type) where
  mode : Mode
  L : List (TokL × ℕ)
  R : List (TokR × ℕ)
  deriving DecidableEq, Repr

inductive ListCounterMode
  | mCR
  | mFL
  | mAL
  deriving DecidableEq, Repr

inductive TokL
  | L011
  | L0
  | L1
  deriving DecidableEq, Repr

inductive TokR
  | RO
  deriving DecidableEq, Repr

def specL : CounterRecordSpec (Fin 2) TokL where
  delim := fun _ => []
  body := fun
    | .L011 => [0, 1, 1]
    | .L0 => [0]
    | .L1 => [1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def specR : CounterRecordSpec (Fin 2) TokR where
  delim := fun _ => []
  body := fun .RO => [1]
  sfx := fun .RO => [0]
  stride := fun _ => 1
  offset := fun _ => 1

def pushL1 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match n with
  | 0 => L
  | n' + 1 =>
      match L with
      | (.L1, d) :: rest => (.L1, d + n' + 1) :: rest
      | _ => (.L1, n') :: L

def pushL011 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match n with
  | 0 => L
  | n' + 1 =>
      match L with
      | (.L011, d) :: rest => (.L011, d + n' + 1) :: rest
      | _ => (.L011, n') :: L

def pushBit0 (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match L with
  | [] => []
  | (.L0, d) :: rest => (.L0, d + 1) :: rest
  | (.L011, d) :: rest => (.L0, 0) :: (.L011, d) :: rest
  | (.L1, 0) :: rest => (.L0, 0) :: (.L1, 0) :: rest
  | (.L1, 1) :: rest => pushL011 1 rest
  | (.L1, d + 2) :: rest => (.L011, 0) :: (.L1, d) :: rest

def push01 (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  pushBit0 (pushL1 1 L)

def bumpR (delta : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match delta with
  | 0 => R
  | d' + 1 =>
      match R with
      | [] => [(.RO, d')]
      | (.RO, d) :: rest => (.RO, d + d' + 1) :: rest

def stepCR (L : List (TokL × ℕ)) : List (TokR × ℕ) → Option (GLCState ListCounterMode TokL TokR)
  | [] => some ⟨.mAL, L, []⟩
  | (.RO, d) :: Rs =>
      let q := d / 3
      let L_mid := pushL011 q L
      match d % 3 with
      | 0 =>
          match Rs with
          | [] => some ⟨.mCR, pushL1 3 L_mid, []⟩
          | _ :: _ => some ⟨.mCR, push01 L_mid, Rs⟩
      | 1 => some ⟨.mFL, pushL1 1 L_mid, bumpR 2 Rs⟩
      | _ => some ⟨.mCR, pushL1 4 L_mid, Rs⟩

def stepAL_L1_2 : List (TokL × ℕ) → Option (GLCState ListCounterMode TokL TokR)
  | [] => none
  | (.L0, d2) :: Ls2 =>
      match d2, Ls2 with
      | 0, (.L1, 0) :: Ls3 => some ⟨.mFL, Ls3, [(.RO, 2), (.RO, 1)]⟩
      | _, _ => none
  | (.L011, d2) :: Ls2 =>
      let k_blk := d2 + 1
      let mm := k_blk / 2
      if k_blk % 2 = 1 then
        some ⟨.mFL, pushL1 1 Ls2, (.RO, 2) :: (List.replicate mm (.RO, 4) ++ [(.RO, 1)])⟩
      else
        some ⟨.mFL, pushL1 2 Ls2, List.replicate mm (.RO, 4) ++ [(.RO, 1)]⟩
  | (.L1, _) :: _ => none

def stepAL : List (TokL × ℕ) → Option (GLCState ListCounterMode TokL TokR)
  | [] => some ⟨.mCR, [(.L1, 1)], []⟩
  | (t, d) :: Ls =>
      match t with
      | .L0 =>
          match d with
          | 0 => some ⟨.mCR, pushL1 2 Ls, []⟩
          | d' + 1 => some ⟨.mCR, pushL1 2 ((.L0, d') :: Ls), []⟩
      | .L011 =>
          match d with
          | 0 => some ⟨.mCR, pushL1 4 Ls, []⟩
          | d' + 1 => some ⟨.mCR, pushL1 4 ((.L011, d') :: Ls), []⟩
      | .L1 =>
          match d with
          | 0 => some ⟨.mFL, Ls, [(.RO, 1)]⟩
          | 1 => some ⟨.mFL, (.L1, 0) :: Ls, [(.RO, 1)]⟩
          | 2 => stepAL_L1_2 Ls
          | 3 => some ⟨.mCR, pushBit0 Ls, [(.RO, 0), (.RO, 1)]⟩
          | d' + 4 => some ⟨.mCR, pushBit0 ((.L1, d') :: Ls), [(.RO, 0), (.RO, 1)]⟩

def stepFL_L0_0 (R : List (TokR × ℕ)) : List (TokL × ℕ) → Option (GLCState ListCounterMode TokL TokR)
  | (.L1, 0) :: Ls2 => some ⟨.mFL, Ls2, bumpR 2 R⟩
  | (.L011, d2) :: Ls2 =>
      match d2 with
      | 0 => some ⟨.mCR, pushL1 4 Ls2, R⟩
      | d2' + 1 => some ⟨.mCR, pushL1 4 ((.L011, d2') :: Ls2), R⟩
  | _ => none

def stepFL_L1_0 (R : List (TokR × ℕ)) : List (TokL × ℕ) → Option (GLCState ListCounterMode TokL TokR)
  | [] => some ⟨.mFL, [], bumpR 2 R⟩
  | (t2, d2) :: Ls2 =>
      match t2 with
      | .L0 =>
          match d2 with
          | 0 => some ⟨.mFL, Ls2, bumpR 2 R⟩
          | 1 => some ⟨.mFL, (.L0, 0) :: Ls2, bumpR 2 R⟩
          | 2 => some ⟨.mCR, pushL1 2 Ls2, bumpR 2 R⟩
          | d2' + 3 => some ⟨.mCR, pushL1 2 ((.L0, d2') :: Ls2), bumpR 2 R⟩
      | .L011 =>
          let k_blk := d2 + 1
          let mm := k_blk / 2
          if k_blk % 2 = 1 then
            some ⟨.mFL, pushL1 2 Ls2, List.replicate mm (.RO, 4) ++ bumpR 2 R⟩
          else
            some ⟨.mFL, pushL1 1 Ls2, (.RO, 2) :: (List.replicate (mm - 1) (.RO, 4) ++ bumpR 2 R)⟩
      | .L1 => none

def stepFL_L1_1 (R : List (TokR × ℕ)) : List (TokL × ℕ) → Option (GLCState ListCounterMode TokL TokR)
  | [] => none
  | (t2, d2) :: Ls2 =>
      match t2 with
      | .L0 =>
          match d2, Ls2 with
          | 0, (.L1, 0) :: Ls3 => some ⟨.mFL, Ls3, (.RO, 2) :: R⟩
          | _, _ => none
      | .L011 =>
          let k_blk := d2 + 1
          let mm := k_blk / 2
          if k_blk % 2 = 1 then
            some ⟨.mFL, pushL1 1 Ls2, (.RO, 2) :: (List.replicate mm (.RO, 4) ++ R)⟩
          else
            some ⟨.mFL, pushL1 2 Ls2, List.replicate mm (.RO, 4) ++ R⟩
      | .L1 => none

def stepFL (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match L with
  | [] => some ⟨.mCR, [(.L1, 1)], R⟩
  | (t, d) :: Ls =>
      match t with
      | .L0 =>
          match d with
          | 0 => stepFL_L0_0 R Ls
          | 1 => some ⟨.mCR, pushL1 2 Ls, R⟩
          | d' + 2 => some ⟨.mCR, pushL1 2 ((.L0, d') :: Ls), R⟩
      | .L011 =>
          match d with
          | 0 => some ⟨.mFL, pushL1 1 Ls, bumpR 2 R⟩
          | d' + 1 =>
              let k_blk := d' + 2
              let mm := k_blk / 2
              if k_blk % 2 = 0 then
                some ⟨.mFL, pushL1 2 Ls, List.replicate (mm - 1) (.RO, 4) ++ bumpR 4 R⟩
              else
                some ⟨.mFL, pushL1 1 Ls, (.RO, 2) :: (List.replicate (mm - 1) (.RO, 4) ++ bumpR 4 R)⟩
      | .L1 =>
          match d with
          | 0 => stepFL_L1_0 R Ls
          | 1 => stepFL_L1_1 R Ls
          | 2 => some ⟨.mCR, pushBit0 Ls, (.RO, 0) :: R⟩
          | d' + 3 => some ⟨.mCR, pushBit0 ((.L1, d') :: Ls), (.RO, 0) :: R⟩

def stepMacro (s : GLCState ListCounterMode TokL TokR) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mCR => stepCR s.L s.R
  | .mAL => stepAL s.L
  | .mFL => stepFL s.L s.R

def startState : GLCState ListCounterMode TokL TokR :=
  ⟨.mCR, [(.L1, 1)], []⟩

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mCR => encCounterHalf specL s.L {{2}}> encCounterHalf specR s.R
  | .mFL => encCounterHalf specL s.L <{{5}} encCounterHalf specR s.R
  | .mAL => encCounterHalf specL s.L <{{0}} encCounterHalf specR s.R

def dmStart := startState
def dmStep (s : type_of% dmStart) : Option (type_of% dmStart) := stepMacro s
def dmStr (s : type_of% dmStart) : String := cfgStr (evalListCounterCfg s)
def dmWid (s : type_of% dmStart) : Nat := cfgWid (evalListCounterCfg s)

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
