/-
Runnable copy of DeepMind's macro steps for 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH/Part0.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH/Part1.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH/Part2.lean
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

inductive WordMode where
  | BR
  | CL
  | ER
  | FR
  deriving DecidableEq, Repr

inductive TokL where
  | O1
  | O01
  deriving DecidableEq, Repr

inductive OldTokR where
  | W001
  | Z00
  | W01
  | O1
  deriving DecidableEq, Repr

def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .O1 => [1]
    | .O01 => [0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

abbrev OldSys := WordSysState WordMode TokL OldTokR 0 0

abbrev mkOldSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) : OldSys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

def qMode : WordMode → Fin 6
  | .BR => 1
  | .CL => 2
  | .ER => 4
  | .FR => 5

abbrev pushO1 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .O1 n L

abbrev pushO01 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .O01 n L

abbrev pushW001 (n : ℕ) (R : List (OldTokR × ℕ)) : List (OldTokR × ℕ) := pushRun .W001 n R

def pushO01Cnt : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, L => pushO01 k L

def peelO1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.O1, d) :: rest

def peelO01 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.O01, d) :: rest

def pushZeroFromO1 : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (_, d) :: rest => pushO01 0 (peelO1 d rest)

def peelW001 : ℕ → List (OldTokR × ℕ) → List (OldTokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.W001, d) :: rest

def prependZ00 : ℕ → List (OldTokR × ℕ) → List (OldTokR × ℕ)
  | 0, R => R
  | q + 1, R => (.Z00, 0) :: prependZ00 q R

def bumpZeroR : List (OldTokR × ℕ) → List (OldTokR × ℕ)
  | [] => []
  | (.Z00, _) :: rest => (.Z00, 0) :: bumpZeroR rest
  | (.W01, _) :: rest => pushW001 0 rest
  | (.W001, d) :: rest => (.Z00, 0) :: (.W01, 0) :: peelW001 d rest
  | (.O1, d) :: rest => (.O1, d) :: rest

def pushZerosR (cnt : ℕ) (R : List (OldTokR × ℕ)) : List (OldTokR × ℕ) :=
  prependZ00 (cnt / 2) (if cnt % 2 = 1 then bumpZeroR R else R)

def peelZeroR : List (OldTokR × ℕ) → ℕ × List (OldTokR × ℕ)
  | [] => (0, [])
  | (.Z00, _) :: rest => (0, bumpZeroR rest)
  | (.W001, d) :: rest => (0, (.W01, 0) :: peelW001 d rest)
  | (.W01, _) :: (.O1, d) :: rest => (d + 2, rest)
  | (.W01, _) :: rest => (1, rest)
  | (.O1, _) :: rest => (0, rest)

def pushW01Ones (ex : ℕ) (Rs : List (OldTokR × ℕ)) : List (OldTokR × ℕ) :=
  if ex = 0 then (.W01, 0) :: Rs
  else (.W01, 0) :: (.O1, ex - 1) :: Rs

def notHeadO1 : List (OldTokR × ℕ) → Bool
  | (.O1, _) :: _ => false
  | _ => true

def finishOnesB (L_at_B : List (TokL × ℕ)) (tot : ℕ) (Rs : List (OldTokR × ℕ)) : OldSys :=
  if tot = 0 then mkOldSys .BR L_at_B Rs
  else
    let L_cur := pushO01Cnt (tot / 2) L_at_B
    if tot % 2 = 0 then mkOldSys .BR L_cur Rs
    else mkOldSys .ER (pushO1 0 L_cur) Rs

def bounceTailB (tailL : List (TokL × ℕ)) (r_ones extra : ℕ) (Rs : List
    (OldTokR × ℕ)) : Option OldSys :=
  let tot := r_ones + extra
  match tailL with
  | [] => some (finishOnesB [(.O01, 0), (.O1, 0)] (tot - 1) Rs)
  | (.O01, d2) :: r2 =>
      let tail2 := peelO01 d2 r2
      let L_at_B := pushZeroFromO1 (pushO1 2 tail2)
      some (finishOnesB L_at_B (tot - 1) Rs)
  | (.O1, _) :: _ => none

def stepClO01 : List (TokL × ℕ) → List (OldTokR × ℕ) → Option OldSys
  | (.O01, d) :: rest, R =>
      let tail1 := peelO01 d rest
      match tail1 with
      | (.O1, d2) :: r2 => bounceTailB r2 (d2 + 2) 0 R
      | _ => bounceTailB tail1 1 0 R
  | _, _ => none

def stepBrO01 : List (TokL × ℕ) → List (OldTokR × ℕ) → Option OldSys
  | (.O01, d) :: rest, R =>
      let (extra, Rs) := peelZeroR R
      match d, rest with
      | 0, (.O1, d2) :: r2 => bounceTailB r2 (d2 + 3) extra Rs
      | _, _ => bounceTailB (peelO01 d rest) 2 extra Rs
  | _, _ => none

def stepClChain (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) : Option OldSys :=
  match stepClO01 L R with
  | some s1 =>
      match s1.mode, s1.L with
      | .BR, (.O01, _) :: _ =>
          if notHeadO1 s1.R && decide ((peelZeroR s1.R).1 = 0) then stepBrO01 s1.L s1.R else some s1
      | _, _ => some s1
  | none => none

def stepErBody (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) : Option OldSys :=
  match R with
  | [] => some (mkOldSys .BR (pushO1 1 L) [])
  | (.W001, d) :: rest => some (mkOldSys .ER (pushO1 (3 * d + 2) L) rest)
  | (.W01, _) :: (.O1, _) :: _ => none
  | (.W01, _) :: rest => some (mkOldSys .FR (pushO1 1 L) rest)
  | (.Z00, _) :: rest =>
      match L, rest with
      | (.O1, dL) :: xs, g :: gs =>
          if g.1 = .O1 then none
          else
            let (ex1, Rs1) := peelZeroR (g :: gs)
            some (mkOldSys .CL xs (pushZerosR (dL + 2) (pushW01Ones ex1 Rs1)))
      | _, _ => none
  | (.O1, dR) :: rest =>
      match L with
      | (.O1, _) :: _ => some (finishOnesB (pushZeroFromO1 L) dR rest)
      | _ => none

def oldStepMacro (s : OldSys) : Option OldSys :=
  match s.mode with
  | .ER => stepErBody s.L s.R
  | .FR =>
      match s.R with
      | [] => some (mkOldSys .BR (pushO1 1 s.L) [])
      | (.Z00, _) :: rest => some (mkOldSys .BR (pushO1 1 s.L) rest)
      | (.W001, d) :: rest => some (mkOldSys .ER (pushO1 2 s.L) (peelW001 d rest))
      | (.W01, _) :: (.O1, _) :: _ => none
      | (.W01, _) :: rest => some (mkOldSys .FR (pushO1 1 s.L) rest)
      | (.O1, _) :: _ => none
  | .BR =>
      match s.L with
      | [] => none
      | (.O1, d) :: xs =>
          if notHeadO1 s.R then
            let (extra, Rs) := peelZeroR s.R
            some (mkOldSys .CL xs (pushZerosR d (pushW01Ones extra Rs)))
          else none
      | (.O01, _) :: _ =>
          if notHeadO1 s.R then stepBrO01 s.L s.R else none
  | .CL =>
      match s.L with
      | (.O01, _) :: _ =>
          if notHeadO1 s.R then stepClChain s.L s.R else none
      | _ => none

inductive TokR where
  | W001
  | Z00
  | W01
  | D011
  | D0011
  deriving DecidableEq, Repr

def specR : WordStackSpec (Fin 2) TokR 0 where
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

abbrev Sys := WordSysState WordMode TokL TokR 0 0

abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

def evalCfg (s : Sys) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .CL => (encHalf specL s.regsL s.L) <{{2}} (encHalf specR s.regsR s.R)
  | m => (encHalf specL s.regsL s.L) {{qMode m}}> (encHalf specR s.regsR s.R)

def toOldR : List (TokR × ℕ) → List (OldTokR × ℕ)
  | [] => []
  | (.W001, d) :: rest => pushW001 d (toOldR rest)
  | (.Z00, _) :: rest => (.Z00, 0) :: toOldR rest
  | (.W01, _) :: rest => (.W01, 0) :: toOldR rest
  | (.D011, _) :: rest => (.W01, 0) :: (.O1, 0) :: toOldR rest
  | (.D0011, _) :: rest => (.W001, 0) :: (.O1, 0) :: toOldR rest

def toOld (s : Sys) : OldSys :=
  mkOldSys s.mode s.L (toOldR s.R)

def fromOldR : List (OldTokR × ℕ) → Option (List (TokR × ℕ))
  | [] => some []
  | (.Z00, 0) :: rest => (fromOldR rest).map ((.Z00, 0) :: ·)
  | (.W01, 0) :: (.O1, 0) :: rest => (fromOldR rest).map ((.D011, 0) :: ·)
  | (.W01, 0) :: rest => (fromOldR rest).map ((.W01, 0) :: ·)
  | (.W001, d) :: (.O1, 0) :: rest =>
      match d with
      | 0 => (fromOldR rest).map ((.D0011, 0) :: ·)
      | d' + 1 => (fromOldR rest).map (fun r => (.W001, d') :: (.D0011, 0) :: r)
  | (.W001, d) :: rest => (fromOldR rest).map ((.W001, d) :: ·)
  | _ => none

def fromOld (os : OldSys) : Option Sys :=
  (fromOldR os.R).map (mkSys os.mode os.L)

def stepUntil : ℕ → OldSys → Option Sys
  | 0, _ => none
  | fuel + 1, os =>
      match oldStepMacro os with
      | none => none
      | some os' =>
          match fromOld os' with
          | some s' => some s'
          | none => stepUntil fuel os'

def stepMacro (s : Sys) : Option Sys :=
  let fuel := match s.mode, s.L, s.R with
    | .ER, (.O1, d0) :: _, [(.Z00, _), (.D011, _)] => 8 * 2 ^ (d0 / 3)
    | _, _, _ => 2
  stepUntil fuel (toOld s)

def s0 : Sys := mkSys .BR [(.O01, 2), (.O1, 0)] [(.W001, 0)]

def s1 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 0)] [(.W01, 0)]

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
