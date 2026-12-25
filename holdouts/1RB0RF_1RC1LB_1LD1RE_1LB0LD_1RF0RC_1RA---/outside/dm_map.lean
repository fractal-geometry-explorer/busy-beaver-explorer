/-
Runnable copy of DeepMind's macro steps for 1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RAHHH.lean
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

def pushRun {Tok : Type} [DecidableEq Tok] (t : Tok) (k : ℕ) : List (Tok × ℕ) → List (Tok × ℕ)
  | [] => [(t, k)]
  | (t', d) :: rest => if t' = t then (t, d + k + 1) :: rest else (t, k) :: (t', d) :: rest

def remB : List Bool → ℕ
  | [] => 0
  | false :: t => 2 * remB t + 1
  | true :: t => 2 * remB t

def incB : List Bool → List Bool
  | [] => []
  | false :: t => true :: t
  | true :: t => false :: incB t

def iterInc : ℕ → List Bool → List Bool
  | 0, u => u
  | n + 1, u => incB (iterInc n u)

def trimB : List Bool → List Bool
  | [] => []
  | b :: rest =>
      let t := trimB rest
      match b, t with
      | false, [] => []
      | _, _ => b :: t

def splitLeadingFalse : List Bool → ℕ × List Bool
  | [] => (0, [])
  | false :: rest =>
      let p := splitLeadingFalse rest
      (p.1 + 1, p.2)
  | true :: rest => (0, rest)

def splitLeadingTrue : List Bool → ℕ × List Bool
  | [] => (0, [])
  | true :: rest =>
      let p := splitLeadingTrue rest
      (p.1 + 1, p.2)
  | false :: rest => (0, false :: rest)

def allFalse : List Bool → Bool
  | [] => true
  | false :: t => allFalse t
  | true :: _ => false

inductive WordMode where
  | A0
  | C
  | DL
  | BL
  | C1
  deriving DecidableEq, Repr

inductive TokL where
  | L0
  | L1
  | L5
  | Lz0
  | Lz1
  deriving DecidableEq, Repr

inductive TokR where
  | R0
  | R1
  | R2
  | Rz4
  deriving DecidableEq, Repr

def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .L0 => [1, 0]
    | .L1 => [1, 1]
    | .L5 => [1, 1, 1, 1, 1]
    | .Lz0 => [0, 1, 0]
    | .Lz1 => [0, 1, 1]
  stride
    | .L0 => 1
    | .L1 => 1
    | .L5 => 1
    | .Lz0 => 0
    | .Lz1 => 0
  offset _ := 1
  base := []
  regWord i := i.elim0

def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .R0 => [0, 0, 0, 0, 0]
    | .R1 => [1, 0, 0, 0, 0]
    | .R2 => [1, 1]
    | .Rz4 => [0, 0, 0, 0]
  stride
    | .R0 => 0
    | .R1 => 1
    | .R2 => 1
    | .Rz4 => 0
  offset _ := 1
  base := []
  regWord i := i.elim0

abbrev Sys := WordSysState WordMode TokL TokR 0 0

abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

def qMode : WordMode → Fin 6
  | .A0 => 0
  | .C => 2
  | .DL => 3
  | .BL => 1
  | .C1 => 2

def vL : WordMode → HalfTapeView (Fin 2)
  | .A0 => .id [1, 1, 1]
  | _ => .id []

def vR : WordMode → HalfTapeView (Fin 2)
  | .BL => .id [1]
  | .C1 => .id [1]
  | _ => .id []

def evalCfg (s : Sys) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .DL => (applyView (vL .DL) (encHalf specL s.regsL s.L)) <{{qMode .DL}}
      (applyView (vR .DL) (encHalf specR s.regsR s.R))
  | .BL => (applyView (vL .BL) (encHalf specL s.regsL s.L)) <{{qMode .BL}}
      (applyView (vR .BL) (encHalf specR s.regsR s.R))
  | m => (applyView (vL m) (encHalf specL s.regsL s.L)) {{qMode m}}>
      (applyView (vR m) (encHalf specR s.regsR s.R))

def encDataL : List Bool → List (TokL × ℕ)
  | [] => [(.L1, 0)]
  | false :: wt => pushRun .L0 0 (encDataL wt)
  | true :: wt => pushRun .L1 0 (encDataL wt)

def encZDataL : List Bool → List (TokL × ℕ)
  | [] => [(.Lz1, 0)]
  | false :: wt => (.Lz0, 0) :: encDataL wt
  | true :: wt => (.Lz1, 0) :: encDataL wt

def decDataL : List (TokL × ℕ) → List Bool
  | [] => []
  | [(.L1, 0)] => []
  | [(.L1, d + 1)] => List.replicate (d + 1) true
  | (.L0, d) :: rest => List.replicate (d + 1) false ++ decDataL rest
  | (.L1, d) :: f :: rest => List.replicate (d + 1) true ++ decDataL (f :: rest)
  | _ :: rest => decDataL rest

def decZDataL : List (TokL × ℕ) → List Bool
  | [(.Lz1, 0)] => []
  | (.Lz0, 0) :: rest => false :: decDataL rest
  | (.Lz1, 0) :: rest => true :: decDataL rest
  | _ => []

def encRDataR : List Bool → List (TokR × ℕ)
  | [] => []
  | false :: rest =>
      match encRDataR rest with
      | [] => []
      | r => (.R0, 0) :: r
  | true :: rest => pushRun .R1 0 (encRDataR rest)

def decRDataR : List (TokR × ℕ) → List Bool
  | [] => []
  | (.R0, _) :: rest => false :: decRDataR rest
  | (.R1, d) :: rest => List.replicate (d + 1) true ++ decRDataR rest
  | _ :: rest => decRDataR rest

def resolveA1 : ℕ → List Bool → List Bool → Sys
  | 0, w, _ => mkSys .A0 (encZDataL w) [(.R1, 0)]
  | fuel + 1, w, z =>
      match trimB z with
      | [] => mkSys .A0 (encZDataL w) [(.R1, 0)]
      | true :: tail =>
          match encRDataR tail with
          | [] => mkSys .A0 (encZDataL w) [(.R2, 0)]
          | rt => mkSys .A0 (encZDataL w) ((.R2, 0) :: (.Rz4, 0) :: rt)
      | false :: true :: tail =>
          resolveA1 fuel ([false, false, true, true, true] ++ w) tail
      | false :: false :: true :: tail =>
          mkSys .C (encZDataL ([true, true, false, true, true, true, true] ++ w))
            (encRDataR (true :: tail))
      | false :: false :: false :: true :: tail =>
          let p := splitLeadingTrue tail
          let r0 := p.1 + 1
          let z_rest := p.2.tail
          let w_mid := [false, true, true, true, true, true, true, true] ++ w
          let w_fin := iterInc (2 ^ (r0 + 1) - 1) w_mid
          if r0 % 2 = 0 then
            let q := r0 / 2
            resolveA1 fuel (true :: List.replicate (5 * q) false ++ true :: w_fin) z_rest
          else
            let q := r0 / 2
            mkSys .C1 (encZDataL (false :: true :: List.replicate (5 * q + 3) false ++ true
              :: w_fin))
              (encRDataR z_rest)
      | false :: false :: false :: false :: z' =>
          resolveA1 fuel (List.replicate 10 true ++ w) z'
      | _ => mkSys .A0 (encZDataL w) [(.R1, 0)]

def resolvePad3 (w : List Bool) (r0 : ℕ) (z_rest : List Bool) : Sys :=
  let w_fin := iterInc (2 ^ (r0 + 1) - 1) w
  if r0 % 2 = 0 then
    let q := r0 / 2
    resolveA1 (z_rest.length + 1) (true :: List.replicate (5 * q) false ++ true :: w_fin) z_rest
  else
    let q := r0 / 2
    mkSys .C1 (encZDataL (false :: true :: List.replicate (5 * q + 3) false ++ true :: w_fin))
      (encRDataR z_rest)

def resolveC1R0 (w : List Bool) (k0 : ℕ) (z3 : List Bool) : Sys :=
  let z3t := trimB z3
  let d := k0 + 1
  if z3t.isEmpty && allFalse w && decide (d = w.length) then
    let w_inc := iterInc (2 ^ d - 1) (List.replicate (d + 1) false)
    if (d - 1) % 2 = 0 then
      let q := (d - 1) / 2
      mkSys .C (encZDataL (List.replicate (5 * q + 2) false ++ true :: w_inc)) []
    else
      let q := (d - 1) / 2
      mkSys .C1 (encZDataL (List.replicate (5 * q + 4) false ++ true :: w_inc)) []
  else
    let w_inc := iterInc (2 ^ (k0 + 2) - 2) w
    if d % 2 = 0 then
      let q := d / 2
      let w_new := List.replicate (5 * q) true ++ false :: w_inc
      match encRDataR z3t with
      | [] => mkSys .C (encZDataL w_new) []
      | r3 => mkSys .C (encZDataL w_new) ((.Rz4, 0) :: r3)
    else
      let p := (d - 1) / 2
      let w_new := List.replicate (5 * p + 3) false ++ true :: w_inc
      match z3t with
      | [] => mkSys .C (encZDataL w_new) []
      | _ =>
          let pr := splitLeadingFalse z3t
          resolvePad3 w_new pr.1 pr.2

def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .A0 =>
      match s.R with
      | [] => some (mkSys .BL (encDataL (decZDataL s.L)) [(.R0, 0), (.R1, 0)])
      | [(.R1, 0)] => some (mkSys .A0 (encZDataL (true :: true :: decZDataL s.L)) [(.R1, 0)])
      | (.R2, _) :: _ => none
      | _ => none
  | .C =>
      match s.L with
      | (.L5, d) :: lr =>
          match s.R with
          | [] => some (mkSys .DL lr (List.replicate (d + 1) (.R0, 0) ++ [(.R1, 0)]))
          | (.R0, _) :: rr =>
              some (mkSys .DL lr (List.replicate (d + 1) (.R0, 0) ++ pushRun .R1 0 rr))
          | _ => none
      | _ =>
          match s.R with
          | (.Rz4, _) :: rr =>
              let w := decZDataL s.L
              let z := decRDataR rr
              let p := splitLeadingFalse z
              let k := p.1
              let s_tail := p.2
              let w_inc := iterInc (2 ^ (k + 1) - 1) w
              if k % 2 = 0 then
                let m := k / 2
                let w_new := List.replicate (5 * m + 1) false ++ true :: w_inc
                some (mkSys .C (encZDataL w_new) (encRDataR (true :: s_tail)))
              else
                let m := (k - 1) / 2
                let w_new := List.replicate (5 * m + 4) false ++ true :: w_inc
                match encRDataR s_tail with
                | [] =>
                    let a := 5 * m + 4
                    let L' := w_new.length
                    let z3 := iterInc (remB w_inc) (List.replicate w.length false)
                    some (resolveC1R0 (List.replicate L' false) (a - 1) z3)
                | rs => some (mkSys .C (encZDataL w_new) ((.Rz4, 0) :: rs))
          | (.R2, d) :: rr =>
              let w := decZDataL s.L
              some (mkSys .C (encZDataL (List.replicate (d + 1) false ++ w)) rr)
          | (.R1, d) :: rr =>
              some (mkSys .C ((.L5, d) :: s.L) rr)
          | [] => some (mkSys .DL s.L [(.R1, 0)])
          | (.R0, _) :: rr => some (mkSys .DL s.L (pushRun .R1 0 rr))
  | .DL =>
      match s.L with
      | (.Lz0, _) :: lr => some (mkSys .C ((.Lz1, 0) :: lr) s.R)
      | (.Lz1, _) :: [] => some (mkSys .C1 [(.Lz1, 0)] s.R)
      | (.Lz1, _) :: lr => some (mkSys .BL lr (pushRun .R2 0 s.R))
      | _ => none
  | .BL =>
      match s.L with
      | [(.L1, 0)] => some (mkSys .C1 [(.Lz1, 0)] s.R)
      | (.L0, 0) :: lr => some (mkSys .C ((.Lz1, 0) :: lr) s.R)
      | (.L0, d + 1) :: lr => some (mkSys .C ((.Lz1, 0) :: (.L0, d) :: lr) s.R)
      | [(.L1, d + 1)] => some (mkSys .C1 [(.Lz1, 0)] (pushRun .R2 d s.R))
      | (.L1, d) :: lr => some (mkSys .BL lr (pushRun .R2 d s.R))
      | _ => none
  | .C1 =>
      match s.R with
      | (.R2, d) :: rr =>
          let w := decZDataL s.L
          some (mkSys .C1 (encZDataL (List.replicate (d + 1) false ++ w)) rr)
      | [(.R1, 0)] =>
          let w := decZDataL s.L
          some (mkSys .DL (encZDataL (false :: w)) [(.R1, 0)])
      | (.R1, 0) :: rr =>
          let w := decZDataL s.L
          some (mkSys .C (encZDataL (false :: w)) ((.Rz4, 0) :: rr))
      | (.R1, d + 1) :: rr =>
          let w := decZDataL s.L
          some (mkSys .C (encZDataL (false :: w)) ((.Rz4, 0) :: (.R1, d) :: rr))
      | [] => some (mkSys .C ((.L5, 0) :: s.L) [])
      | (.R0, _) :: rr =>
          let w := decZDataL s.L
          let z := decRDataR ((.R0, 0) :: rr)
          let p := splitLeadingFalse z
          some (resolveC1R0 w (p.1 - 1) p.2)
      | _ => none

def s₀ : Sys := mkSys .A0 [(.Lz0, 0), (.L1, 0), (.L0, 0), (.L1, 0)] []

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
