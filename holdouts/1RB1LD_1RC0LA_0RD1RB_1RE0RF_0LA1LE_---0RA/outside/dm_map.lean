/-
Runnable copy of DeepMind's macro steps for 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_HHH0RA.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_HHH0RA/Proof.lean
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

structure WordSysState (Mode : Type) (TokL : Type) (TokR : Type)
    (numRegsL numRegsR : ℕ) where
  mode : Mode
  regsL : Fin numRegsL → ℕ
  regsR : Fin numRegsR → ℕ
  L : List (TokL × ℕ)
  R : List (TokR × ℕ)
deriving Repr

def bump : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => [(0, false)]
  | (a, sep) :: rest => (a + 1, sep) :: rest

inductive SegMode where
  | FwdD
  | SweepB
  | RetC
  deriving DecidableEq, Repr

inductive TokL where
  | U1
  | U01
  | U001
  | U0001
  deriving DecidableEq, Repr

inductive TokR where
  | W1
  | W01
  | W001
  deriving DecidableEq, Repr

def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .U1 => [1]
    | .U01 => [0, 1]
    | .U001 => [0, 0, 1]
    | .U0001 => [0, 0, 0, 1]
  stride
    | .U1 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .W1 => [1]
    | .W01 => [0, 1]
    | .W001 => [0, 0, 1]
  stride
    | .W1 => 1
    | .W01 => 1
    | .W001 => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

abbrev Sys := WordSysState SegMode TokL TokR 0 0

abbrev mkSys (m : SegMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

def qMode : SegMode → Fin 6
  | .FwdD => 1
  | .SweepB => 4
  | .RetC => 0

def vL : SegMode → HalfTapeView (Fin 2)
  | _ => .id []

def vR : SegMode → HalfTapeView (Fin 2)
  | .FwdD => .id []
  | .SweepB => .id [1]
  | .RetC => .id [1, 0, 1, 1]

def evalCfg (s : Sys) : Cfg (Fin 2) (Fin 6) :=
  (applyView (vL s.mode) (encHalf specL s.regsL s.L)) {{qMode s.mode}}>
    (applyView (vR s.mode) (encHalf specR s.regsR s.R))

def pushRun {Tok : Type} [DecidableEq Tok] (t : Tok) (k : ℕ) :
    List (Tok × ℕ) → List (Tok × ℕ)
  | [] => [(t, k)]
  | (t', d) :: rest => if t' = t then (t, d + k + 1) :: rest else (t, k) :: (t', d) :: rest

abbrev pushU1 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .U1 n L

abbrev pushW1 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .W1 n R

abbrev pushW01 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .W01 n R

def peelU1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.U1, d) :: rest

def peelW1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.W1, d) :: rest

def peelW01 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.W01, d) :: rest

def stepRetCU1 : ℕ → List (TokL × ℕ) → List (TokR × ℕ) → Option Sys
  | 1, l_rest, R => some (mkSys .RetC l_rest (pushW01 0 R))
  | 0, [], R => some (mkSys .SweepB [(.U1, 0)] (pushW01 0 R))
  | 0, (.U1, _) :: _, _ => none
  | 0, (.U01, _) :: l₂, R => some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: l₂) (pushW01 0 R))
  | 0, (.U001, _) :: l₂, R => some (mkSys .SweepB ((.U1, 0) :: (.U0001, 0) :: l₂) (pushW01 0 R))
  | 0, (.U0001, _) :: l₂, R =>
      some (mkSys .FwdD ((.U1, 2) :: (.U001, 0) :: l₂) ((.W1, 0) :: pushW01 0 R))
  | d + 2, l_rest, R => stepRetCU1 d l_rest (pushW01 0 R)

def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .FwdD =>
      match s.R with
      | [] => some (mkSys .SweepB s.L [(.W1, 1)])
      | (.W01, dR) :: r_rest => some (mkSys .FwdD (pushU1 (2 * dR + 1) s.L) r_rest)
      | (.W001, _) :: [] => none
      | (.W001, _) :: (.W01, _) :: _ => none
      | (.W001, _) :: (.W001, _) :: _ => none
      | (.W001, _) :: (.W1, d₂ + 1) :: r₂ =>
          some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: s.L) (peelW1 d₂ r₂))
      | (.W001, _) :: (.W1, 0) :: [] =>
          some (mkSys .FwdD ((.U1, 0) :: (.U0001, 0) :: s.L) [])
      | (.W001, _) :: (.W1, 0) :: (.W1, _) :: _ => none
      | (.W001, _) :: (.W1, 0) :: (.W001, _) :: r₃ =>
          some (mkSys .FwdD ((.U1, 0) :: (.U0001, 0) :: s.L) (pushW01 0 r₃))
      | (.W001, _) :: (.W1, 0) :: (.W01, d₃ + 1) :: r₃ =>
          some (mkSys .FwdD ((.U1, 0) :: (.U0001, 0) :: s.L) ((.W1, 0) :: (.W01, d₃) :: r₃))
      | (.W001, _) :: (.W1, 0) :: (.W01, 0) :: [] =>
          some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: s.L) [])
      | (.W001, _) :: (.W1, 0) :: (.W01, 0) :: (.W1, d₄) :: r₄ =>
          some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: s.L) (pushW01 0 (peelW1 d₄ r₄)))
      | (.W001, _) :: (.W1, 0) :: (.W01, 0) :: (.W01, _) :: _ => none
      | (.W001, _) :: (.W1, 0) :: (.W01, 0) :: (.W001, _) :: r₄ =>
          some (mkSys .SweepB ((.U1, 0) :: (.U0001, 0) :: pushU1 0 s.L) (pushW01 0 r₄))
      | (.W1, dR) :: r_rest =>
          match s.L with
          | (.U1, 0) :: l_rest =>
              match dR with
              | dR' + 1 =>
                  let bump := pushW01 0 (peelW1 dR' r_rest)
                  match l_rest with
                  | [] => some (mkSys .SweepB [(.U1, 0)] bump)
                  | (.U001, _) :: l₂ => some (mkSys .RetC l₂ bump)
                  | (.U0001, _) :: l₂ => some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: l₂) bump)
                  | _ => none
              | 0 =>
                  match r_rest with
                  | [] =>
                      match l_rest with
                      | [] => some (mkSys .SweepB [(.U1, 0)] [])
                      | (.U001, _) :: l₂ => some (mkSys .RetC l₂ [])
                      | (.U0001, _) :: l₂ => some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: l₂) [])
                      | _ => none
                  | (.W01, d₂) :: r₂ =>
                      let rp := peelW01 d₂ r₂
                      match l_rest with
                      | [] => some (mkSys .FwdD [(.U1, 0)] ((.W01, 0) :: (.W1, 0) :: (.W001, 0) :: rp))
                      | (.U001, _) :: l₂ => some (mkSys .RetC l₂ ((.W001, 0) :: rp))
                      | (.U0001, _) :: l₂ =>
                          some (mkSys .FwdD (pushU1 3 l₂) ((.W1, 0) :: (.W001, 0) :: rp))
                      | _ => none
                  | _ => none
          | (.U1, dL + 2) :: l_rest =>
              let lr3 := peelU1 dL l_rest
              match dR with
              | dR' + 2 =>
                  some (mkSys .RetC lr3 (pushW01 0 (peelW1 dR' r_rest)))
              | 1 =>
                  match r_rest with
                  | [] => some (mkSys .SweepB ((.U1, 0) :: (.U01, 0) :: lr3) [])
                  | (.W01, d₂) :: r₂ =>
                      some (mkSys .FwdD ((.U1, 0) :: (.U001, 0) :: lr3) ((.W1, 0) :: (.W01, d₂) :: r₂))
                  | _ => none
              | 0 =>
                  some (mkSys .FwdD ((.U1, 0) :: (.U001, 0) :: lr3) r_rest)
          | _ => none
  | .SweepB =>
      match s.L with
      | [] => some (mkSys .FwdD [(.U1, 2)] s.R)
      | (.U1, dL) :: l_rest => some (mkSys .SweepB l_rest (pushW1 dL s.R))
      | (.U001, _) :: l_rest => some (mkSys .FwdD (pushU1 3 l_rest) s.R)
      | (.U0001, _) :: l_rest => some (mkSys .FwdD ((.U1, 2) :: (.U01, 0) :: l_rest) s.R)
      | (.U01, _) :: l_rest =>
          match s.R with
          | (.W1, dR) :: r_rest => some (mkSys .RetC l_rest (peelW1 dR r_rest))
          | (.W001, _) :: _ => none
          | _ =>
              match l_rest with
              | [] => some (mkSys .SweepB [(.U1, 0)] (pushW01 0 s.R))
              | (.U01, _) :: l₂ => some (mkSys .SweepB (pushU1 1 l₂) (pushW01 0 s.R))
              | (.U001, _) :: l₂ => some (mkSys .SweepB ((.U1, 0) :: (.U01, 0) :: l₂) (pushW01 0 s.R))
              | (.U0001, _) :: l₂ => some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: l₂) (pushW01 0 s.R))
              | (.U1, d₂ + 1) :: l₂ =>
                  some (mkSys .FwdD ((.U1, 0) :: (.U001, 0) :: peelU1 d₂ l₂) ((.W1, 0) :: s.R))
              | (.U1, 0) :: [] =>
                  some (mkSys .FwdD [(.U1, 0)] ((.W1, 0) :: s.R))
              | (.U1, 0) :: (.U1, _) :: _ => none
              | (.U1, 0) :: (.U01, _) :: l₃ =>
                  some (mkSys .FwdD ((.U1, 0) :: (.U0001, 0) :: l₃) ((.W1, 0) :: s.R))
              | (.U1, 0) :: (.U001, _) :: l₃ =>
                  match s.R with
                  | [] => some (mkSys .SweepB ((.U1, 0) :: (.U0001, 0) :: l₃) [])
                  | (.W01, dR) :: r_rest =>
                      some (mkSys .FwdD ((.U1, 2) :: (.U01, 0) :: l₃)
                        ((.W1, 0) :: (.W001, 0) :: peelW01 dR r_rest))
                  | _ => none
              | (.U1, 0) :: (.U0001, _) :: l₃ =>
                  match s.R with
                  | [] => some (mkSys .FwdD ((.U1, 2) :: (.U001, 0) :: l₃) [(.W1, 0)])
                  | (.W01, dR) :: r_rest =>
                      some (mkSys .FwdD ((.U1, 2) :: (.U001, 0) :: l₃)
                        ((.W1, 0) :: (.W001, 0) :: peelW01 dR r_rest))
                  | _ => none
  | .RetC =>
      match s.L with
      | [] => some (mkSys .SweepB [(.U1, 0)] ((.W01, 0) :: pushW1 0 s.R))
      | (.U01, _) :: l_rest => some (mkSys .SweepB (pushU1 1 l_rest) ((.W01, 0) :: pushW1 0 s.R))
      | (.U001, _) :: l_rest => some (mkSys .RetC l_rest ((.W01, 0) :: pushW1 0 s.R))
      | (.U0001, _) :: l_rest =>
          some (mkSys .FwdD (pushU1 3 l_rest) ((.W1, 0) :: (.W01, 0) :: pushW1 0 s.R))
      | (.U1, dL) :: l_rest => stepRetCU1 dL l_rest s.R

abbrev SegState := SegMode × List (TokL × ℕ) × List (TokR × ℕ)

def toSys (s : SegState) : Sys := mkSys s.1 s.2.1 s.2.2

def s₀ : SegState := (.FwdD, [(.U1, 0)], [(.W01, 0), (.W1, 2)])

def dmStart : Sys := toSys s₀
def dmStep (s : Sys) : Option (Sys) := stepMacro s
def dmStr (s : Sys) : String := cfgStr (evalCfg s)
def dmWid (s : Sys) : Nat := cfgWid (evalCfg s)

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
