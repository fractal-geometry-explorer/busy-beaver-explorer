/-
Runnable copy of DeepMind's macro steps for 1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_HHH1RD.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_HHH1RD/Proof.lean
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

inductive SegMode where
  | MidE
  | SweepA
  | FwdD
  deriving DecidableEq, Repr

inductive TokL where
  | U1
  | U01
  | U001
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
  stride
    | .U1 => 1
    | .U01 => 1
    | .U001 => 0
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

abbrev SegState := SegMode × List (TokL × ℕ) × List (TokR × ℕ)

def qMode : SegMode → Fin 6
  | .MidE => 4
  | .SweepA => 0
  | .FwdD => 3

def vL : SegMode → HalfTapeView (Fin 2)
  | _ => .id []

def vR : SegMode → HalfTapeView (Fin 2)
  | .MidE => .id [0]
  | .SweepA => .id []
  | .FwdD => .id []

abbrev eL (L : List (TokL × ℕ)) : ListBlank (Fin 2) := encHalf specL Fin.elim0 L

abbrev eR (R : List (TokR × ℕ)) : ListBlank (Fin 2) := encHalf specR Fin.elim0 R

def evalSeg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  (applyView (vL s.1) (eL s.2.1)) {{qMode s.1}}> (applyView (vR s.1) (eR s.2.2))

def pushRun {Tok : Type} [DecidableEq Tok] (t : Tok) (k : ℕ) :
    List (Tok × ℕ) → List (Tok × ℕ)
  | [] => [(t, k)]
  | (t', d) :: rest => if t' = t then (t, d + k + 1) :: rest else (t, k) :: (t', d) :: rest

abbrev pushU1 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .U1 n L

abbrev pushU01 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .U01 n L

abbrev pushW1 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .W1 n R

abbrev pushW01 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .W01 n R

def peelU01 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.U01, d) :: rest

def peelW1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.W1, d) :: rest

def peelW01 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.W01, d) :: rest

def popSweepAL : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.U01, d) :: rest => pushU1 0 (peelU01 d rest)
  | (.U001, _) :: rest => pushU01 0 rest
  | (.U1, _) :: rest => rest

def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .SweepA =>
      match s.2.1 with
      | (.U1, dL) :: lr =>
          match s.2.2 with
          | [] => some (.FwdD, (.U01, 0) :: (.U1, dL + 1) :: lr, [])
          | (.W01, dR) :: rr => some (.SweepA, (.U1, dL + 2 * dR + 2) :: lr, rr)
          | (.W001, _) :: rr => some (.SweepA, (.U1, 0) :: (.U01, 0) :: (.U1, dL) :: lr, rr)
          | (.W1, dR) :: rr =>
              match dL with
              | 0 =>
                  match dR with
                  | 0 =>
                      match rr with
                      | [] => some (.MidE, popSweepAL lr, [(.W1, 0)])
                      | (.W01, d₂) :: rr₂ =>
                          let rp := peelW01 d₂ rr₂
                          match lr with
                          | [] => some (.MidE, [(.U1, 0)], (.W1, 0) :: pushW01 0 rp)
                          | (.U001, _) :: lr₂ =>
                              some (.MidE, (.U1, 0) :: pushU01 0 lr₂, (.W1, 0) :: pushW01 0 rp)
                          | (.U01, 0) :: (.U1, d₃) :: lr₃ =>
                              some (.MidE, (.U1, d₃ + 1) :: lr₃, (.W1, 0) :: (.W001, 0) :: rp)
                          | _ => none
                      | _ => none
                  | dR' + 1 =>
                      some (.MidE, popSweepAL lr, (.W1, 0) :: pushW01 0 (peelW1 dR' rr))
              | 1 => none
              | 2 =>
                  let l_new := (.U1, 0) :: pushU01 0 lr
                  match dR with
                  | 0 =>
                      match rr with
                      | [] => some (.SweepA, l_new, [])
                      | (.W01, d₂) :: rr₂ => some (.SweepA, l_new, (.W001, 0) :: peelW01 d₂ rr₂)
                      | _ => none
                  | dR' + 1 => some (.SweepA, l_new, pushW01 0 (peelW1 dR' rr))
              | 3 => none
              | dL4 + 4 =>
                  let l_new := (.U1, 0) :: (.U01, 0) :: (.U1, dL4 + 1) :: lr
                  match dR with
                  | 0 =>
                      match rr with
                      | [] => some (.SweepA, l_new, [])
                      | (.W01, d₂) :: rr₂ => some (.SweepA, l_new, (.W001, 0) :: peelW01 d₂ rr₂)
                      | _ => none
                  | dR' + 1 => some (.SweepA, l_new, pushW01 0 (peelW1 dR' rr))
      | _ => none
  | .FwdD =>
      match s.2.2 with
      | [] => some (.MidE, pushU1 0 s.2.1, [])
      | (.W001, _) :: _ => none
      | (.W1, 0) :: _ => none
      | (.W1, dR' + 1) :: rr =>
          if (dR' + 1) % 2 = 1 then
            some (.FwdD, pushU1 (2 * ((dR' + 1) / 2) + 1) s.2.1, rr)
          else
            some (.FwdD, pushU1 (2 * (dR' / 2) + 1) s.2.1, (.W1, 0) :: rr)
      | (.W01, 0) :: [] => some (.FwdD, pushU01 1 s.2.1, [])
      | (.W01, 0) :: (.W001, _) :: (.W1, d₃) :: rr₃ =>
          some (.FwdD, pushU01 1 s.2.1, (.W1, d₃ + 1) :: rr₃)
      | (.W01, 0) :: (.W001, _) :: _ => none
      | (.W01, 0) :: (.W1, d₂) :: rr₂ =>
          some (.SweepA, (.U1, 0) :: pushU01 0 s.2.1, peelW1 d₂ rr₂)
      | (.W01, 0) :: (.W01, _) :: _ => none
      | (.W01, dR' + 1) :: rr =>
          some (.SweepA, (.U1, 0) :: (.U001, 0) :: s.2.1, peelW01 dR' rr)
  | .MidE =>
      match s.2.1 with
      | (.U1, 0) :: [] => some (.MidE, [], pushW1 1 s.2.2)
      | (.U1, 0) :: (.U001, _) :: lr₂ => some (.MidE, pushU01 0 lr₂, pushW1 1 s.2.2)
      | (.U1, 0) :: (.U01, d₂) :: lr₂ =>
          some (.MidE, pushU1 0 lr₂, pushW1 (2 * d₂ + 1) s.2.2)
      | (.U1, 0) :: (.U1, _) :: _ => none
      | (.U1, dL' + 1) :: lr =>
          match s.2.2 with
          | (.W1, dR) :: rr =>
              let r_tail := peelW1 dR rr
              match dL' with
              | 0 => some (.MidE, lr, (.W1, 0) :: pushW01 0 r_tail)
              | m + 1 =>
                  if (dL' + 1) % 2 = 1 then
                    some (.MidE, lr, (.W1, 0) :: pushW01 (dL' / 2) r_tail)
                  else
                    some (.MidE, (.U1, 0) :: lr, (.W1, 0) :: pushW01 (m / 2) r_tail)
          | [] =>
              match dL' with
              | 0 =>
                  match lr with
                  | [] => some (.SweepA, [(.U1, 0)], [(.W1, 0)])
                  | (.U01, d₂) :: lr₂ =>
                      some (.SweepA, (.U1, 0) :: (.U001, 0) :: peelU01 d₂ lr₂, [(.W1, 0)])
                  | (.U001, _) :: lr₂ =>
                      some (.FwdD, (.U001, 0) :: lr₂, [(.W1, 1)])
                  | (.U1, _) :: _ => none
              | 1 => some (.SweepA, (.U1, 0) :: pushU01 0 lr, [(.W1, 0)])
              | dL3 + 2 => some (.SweepA, (.U1, 0) :: (.U01, 0) :: (.U1, dL3) :: lr, [(.W1, 0)])
          | _ => none
      | L => some (.FwdD, L, pushW1 0 s.2.2)

def s₀ : SegState := (.FwdD, [(.U01, 0), (.U1, 0)], [])

def dmStart := s₀
def dmStep (s : type_of% dmStart) : Option (type_of% dmStart) := stepMacro s
def dmStr (s : type_of% dmStart) : String := cfgStr (evalSeg s)
def dmWid (s : type_of% dmStart) : Nat := cfgWid (evalSeg s)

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
