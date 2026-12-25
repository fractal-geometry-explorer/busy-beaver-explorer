/-
Runnable copy of DeepMind's macro steps for 1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH/Part0.lean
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

structure WordStackSpec (Γ : Type) (Tok : Type) (numRegs : ℕ) where
  word : Tok → List Γ
  stride : Tok → ℕ
  offset : Tok → ℕ
  base : List Γ
  regWord : Fin numRegs → List Γ

def encRegsAux {Γ : Type} [Inhabited Γ] :
    (m : ℕ) → (Fin m → List Γ) → (Fin m → ℕ) → ListBlank Γ → ListBlank Γ
  | 0, _, _, tail => tail
  | m + 1, rw, r, tail =>
      ListBlank.append ((rw 0) ^ (r 0))
        (encRegsAux m (fun i => rw i.succ) (fun i => r i.succ) tail)

def encRegs {Γ : Type} {Tok : Type} [Inhabited Γ] {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) (regs : Fin numRegs → ℕ) : ListBlank Γ :=
  encRegsAux numRegs spec.regWord regs (ListBlank.append spec.base default)

def encHalf {Γ : Type} {Tok : Type} [Inhabited Γ] {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) (regs : Fin numRegs → ℕ) :
    List (Tok × ℕ) → ListBlank Γ
  | [] => encRegs spec regs
  | (t, d) :: rest =>
      ListBlank.append ((spec.word t) ^ (spec.stride t * d + spec.offset t))
        (encHalf spec regs rest)

def frameBitLen {Γ : Type} {Tok : Type} {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) (f : Tok × ℕ) : ℕ :=
  (spec.word f.1).length * (spec.stride f.1 * f.2 + spec.offset f.1)

def topFrameBitLen {Γ : Type} {Tok : Type} {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) : List (Tok × ℕ) → ℕ
  | [] => 0
  | f :: _ => frameBitLen spec f

structure WordSysState (Mode : Type) (TokL : Type) (TokR : Type)
    (numRegsL numRegsR : ℕ) where
  mode : Mode
  regsL : Fin numRegsL → ℕ
  regsR : Fin numRegsR → ℕ
  L : List (TokL × ℕ)
  R : List (TokR × ℕ)
deriving Repr

def pushRun {Tok : Type} [DecidableEq Tok] (t : Tok) (k : ℕ) : List (Tok × ℕ) → List (Tok × ℕ)
  | [] => [(t, k)]
  | (t', d) :: rest => if t' = t then (t, d + k + 1) :: rest else (t, k) :: (t', d) :: rest

inductive WordMode where
  | DL
  | BR
  | AL0
  deriving DecidableEq, Repr

inductive TokL where
  | W001
  | Z00
  | W01
  | D011
  | D0011
  deriving DecidableEq, Repr

inductive TokR where
  | O1
  | O01
  deriving DecidableEq, Repr

def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .W001 => [0, 0, 1]
    | .Z00 => [0, 0]
    | .W01 => [0, 1]
    | .D011 => [0, 1, 1]
    | .D0011 => [0, 0, 1, 1]
  stride
    | .W001 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .O1 => [1]
    | .O01 => [0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

abbrev Sys := WordSysState WordMode TokL TokR 0 0

abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

def evalCfg (s : Sys) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .DL => (encHalf specL s.regsL s.L) <{{3}} (encHalf specR s.regsR s.R)
  | .BR => (encHalf specL s.regsL s.L) {{1}}> (encHalf specR s.regsR s.R)
  | .AL0 => (encHalf specL s.regsL s.L) <{{0}} (applyView (.id [0]) (encHalf specR s.regsR s.R))

abbrev pushW001 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .W001 n L

abbrev pushO1 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .O1 n R

abbrev pushO01 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .O01 n R

def peelW001 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.W001, d) :: rest

def peelO01 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.O01, d) :: rest

def prependZ00 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | q + 1, L => (.Z00, 0) :: prependZ00 q L

def bumpZeroL : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.Z00, _) :: rest => (.Z00, 0) :: bumpZeroL rest
  | (.W01, _) :: rest => pushW001 0 rest
  | (.W001, d) :: rest => (.Z00, 0) :: (.W01, 0) :: peelW001 d rest
  | (.D011, _) :: rest => (.D0011, 0) :: rest
  | (.D0011, _) :: rest => (.Z00, 0) :: (.D011, 0) :: rest

def pushZerosL (cnt : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  prependZ00 (cnt / 2) (if cnt % 2 = 1 then bumpZeroL L else L)

def peelZeroL : List (TokL × ℕ) → ℕ × List (TokL × ℕ)
  | [] => (0, [])
  | (.Z00, _) :: rest => (0, bumpZeroL rest)
  | (.W001, d) :: rest => (0, (.W01, 0) :: peelW001 d rest)
  | (.D0011, _) :: rest => (0, (.D011, 0) :: rest)
  | (.W01, _) :: rest => (1, rest)
  | (.D011, _) :: rest => (2, rest)

def finishA (m_ones : ℕ) (Lb : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  let q := m_ones / 2
  if m_ones % 2 = 1 then
    let R2 := if q = 0 then pushO1 0 R else pushO1 0 (pushO01 (q - 1) R)
    mkSys .DL Lb R2
  else
    let R2 := if q ≤ 1 then pushO1 0 R else pushO1 0 (pushO01 (q - 2) R)
    mkSys .AL0 Lb R2

def stepFromC (m_ones : ℕ) (Lb : List (TokL × ℕ)) : List (TokR × ℕ) → Option Sys
  | [] => some (finishA m_ones Lb [(.O1, 0)])
  | (.O01, d) :: rest => some (finishA m_ones Lb (pushO1 1 (peelO01 d rest)))
  | (.O1, d) :: [] => some (finishA (m_ones + d + 1) Lb [(.O1, 0)])
  | (.O1, d) :: (.O01, d2) :: rest =>
      some (finishA (m_ones + d + 1) Lb (pushO1 1 (peelO01 d2 rest)))
  | (.O1, _) :: (.O1, _) :: _ => none

def stepMacro1 (s : Sys) : Option Sys :=
  match s.mode with
  | .DL =>
      match s.R with
      | (.O1, dR) :: xs =>
          match s.L with
          | [] => some (mkSys .BR (pushZerosL (dR + 2) [(.W01, 0)]) xs)
          | (.W001, d) :: rest => some (mkSys .DL rest ((.O1, dR + 3 * d + 3) :: xs))
          | (.D0011, _) :: rest => some (mkSys .AL0 rest ((.O1, dR + 3) :: xs))
          | (.D011, _) :: rest => stepFromC 2 rest ((.O1, dR + 1) :: xs)
          | (.W01, _) :: rest =>
              let p1 := peelZeroL rest
              if p1.1 ≠ 0 then none
              else
                let p2 := peelZeroL p1.2
                if p2.1 = 0 then
                  let p3 := peelZeroL p2.2
                  if p3.1 = 0 then some (mkSys .DL p3.2 ((.O1, dR + 5) :: xs))
                  else if p3.1 = 1 then some (mkSys .AL0 p3.2 ((.O1, dR + 5) :: xs))
                  else none
                else if p2.1 = 1 then
                  stepFromC 1 (bumpZeroL p2.2) ((.O1, dR + 3) :: xs)
                else if p2.1 = 2 then
                  stepFromC 1 ((.W01, 0) :: p2.2) ((.O1, dR + 3) :: xs)
                else none
          | (.Z00, _) :: rest =>
              let p := peelZeroL rest
              if p.1 = 0 then
                some (mkSys .BR (pushZerosL (dR + 2) ((.W01, 0) :: p.2)) xs)
              else if p.1 = 1 then
                some (mkSys .BR (pushZerosL (dR + 2) ((.D011, 0) :: p.2)) xs)
              else none
      | _ => none
  | .BR =>
      match s.R with
      | (.O01, d) :: rest => stepFromC 1 s.L (pushO1 0 (peelO01 d rest))
      | _ => none
  | .AL0 =>
      match s.R with
      | (.O1, _) :: _ =>
          let p := peelZeroL s.L
          stepFromC (p.1 + 2) p.2 s.R
      | _ => none

def iterFastStep1 : ℕ → Sys → Option Sys
  | 0, s => some s
  | k + 1, s =>
      match stepMacro1 s with
      | none => none
      | some s1 =>
          if decide (18 ≤ topFrameBitLen specL s1.L) ||
              decide (18 ≤ topFrameBitLen specR s1.R) then
            some s1
          else
            iterFastStep1 k s1

def stepMacro (s : Sys) : Option Sys :=
  if decide (4 ≤ s.L.length) && decide (13 ≤ s.L.length + s.R.length) &&
      decide (topFrameBitLen specL s.L ≤ 3) && decide (topFrameBitLen specR s.R ≤ 3) then
    match iterFastStep1 16 s with
    | some s16 => some s16
    | none => stepMacro1 s
  else stepMacro1 s

def s0 : Sys := mkSys .DL [] [(.O1, 0), (.O01, 0), (.O1, 2)]

def s1 : Sys := mkSys .BR [(.Z00, 0), (.W01, 0)] [(.O01, 0), (.O1, 2)]

def dmStart := s0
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
