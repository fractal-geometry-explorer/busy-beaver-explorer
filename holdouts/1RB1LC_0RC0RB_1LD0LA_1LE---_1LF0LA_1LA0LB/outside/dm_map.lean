/-
Runnable copy of DeepMind's macro steps for 1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF0LA_1LA0LB.lean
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

def remB : List Bool → ℕ
  | [] => 0
  | false :: t => 2 * remB t + 1
  | true :: t => 2 * remB t

def incB : List Bool → List Bool
  | [] => []
  | false :: t => true :: t
  | true :: t => false :: incB t

def incB_grow : List Bool → List Bool
  | [] => [true]
  | false :: t => true :: t
  | true :: t => false :: incB_grow t

def addNatB : ℕ → List Bool → List Bool
  | _, [] => []
  | n, false :: wt => decide (n % 2 = 1) :: addNatB (n / 2) wt
  | n, true :: wt => decide (n % 2 = 0) :: addNatB ((n + 1) / 2) wt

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

def wTailInc (steps : ℕ) : List Bool → List Bool
  | [] => []
  | w0 :: w_hi => w0 :: addNatB steps w_hi

inductive WordMode where
  | B0
  | CL
  | FL
  deriving DecidableEq, Repr

inductive TokL where
  | L0
  | L1
  | L01
  deriving DecidableEq, Repr

inductive TokR where
  | R0
  | R1
  | R5
  deriving DecidableEq, Repr

def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .L0 => [0, 0, 0, 0, 0]
    | .L1 => [0, 0, 0, 0, 1]
    | .L01 => [0, 1]
  stride
    | .L0 => 0
    | .L1 => 1
    | .L01 => 0
  offset _ := 1
  base := []
  regWord i := i.elim0

def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .R0 => [0, 1]
    | .R1 => [1, 1]
    | .R5 => [1, 1, 1, 1, 1]
  stride
    | .R0 => 1
    | .R1 => 1
    | .R5 => 1
  offset _ := 1
  base := [1]
  regWord i := i.elim0

abbrev Sys := WordSysState WordMode TokL TokR 0 0

abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

def qMode : WordMode → Fin 6
  | .B0 => 1
  | .CL => 2
  | .FL => 5

def vL : WordMode → HalfTapeView (Fin 2)
  | .B0 => .id [0]
  | _ => .id []

def vR : WordMode → HalfTapeView (Fin 2)
  | .B0 => .id []
  | .CL => .id [1]
  | .FL => .id [1, 1, 1, 1]

def evalCfg (s : Sys) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .B0 => (applyView (vL .B0) (encHalf specL s.regsL s.L)) {{qMode .B0}}>
      (applyView (vR .B0) (encHalf specR s.regsR s.R))
  | .CL => (applyView (vL .CL) (encHalf specL s.regsL s.L)) <{{qMode .CL}}
      (applyView (vR .CL) (encHalf specR s.regsR s.R))
  | .FL => (applyView (vL .FL) (encHalf specL s.regsL s.L)) <{{qMode .FL}}
      (applyView (vR .FL) (encHalf specR s.regsR s.R))

def pushRun {Tok : Type} [DecidableEq Tok] (t : Tok) (k : ℕ) :
    List (Tok × ℕ) → List (Tok × ℕ)
  | [] => [(t, k)]
  | (t', d') :: rest =>
      if t = t' then (t, d' + k + 1) :: rest
      else (t, k) :: (t', d') :: rest

def encLDataL : List Bool → List (TokL × ℕ)
  | [] => []
  | false :: rest =>
      match encLDataL rest with
      | [] => []
      | r => (.L0, 0) :: r
  | true :: rest => pushRun .L1 0 (encLDataL rest)

def decLDataL : List (TokL × ℕ) → List Bool
  | [] => []
  | (.L0, _) :: rest => false :: decLDataL rest
  | (.L1, d) :: rest => List.replicate (d + 1) true ++ decLDataL rest
  | _ :: rest => decLDataL rest

def encRDataR : List Bool → List (TokR × ℕ)
  | [] => []
  | false :: wt => pushRun .R0 0 (encRDataR wt)
  | true :: wt => pushRun .R1 0 (encRDataR wt)

def decRDataR : List (TokR × ℕ) → List Bool
  | [] => []
  | (.R0, d) :: rest => List.replicate (d + 1) false ++ decRDataR rest
  | (.R1, d) :: rest => List.replicate (d + 1) true ++ decRDataR rest
  | _ :: rest => decRDataR rest

def countLeadingL0 : List (TokL × ℕ) → ℕ
  | (.L0, _) :: rest => countLeadingL0 rest + 1
  | _ => 0

def resolveP13Empty (pad : ℕ) (k : ℕ) (w : List Bool) : List Bool × List Bool :=
  let q := k / 2
  if k % 2 = 0 then
    ([true], List.replicate (5 * q + pad) false ++ true :: w)
  else
    ([true], true :: List.replicate (5 * q + 2 + pad) false ++ true :: w)

def resolveP13 : ℕ → ℕ → ℕ → List Bool → List Bool → List Bool × List Bool
  | 0, pad, k, _, w => resolveP13Empty pad k w
  | fuel + 1, pad, k, z, w =>
      match trimB z with
      | [] => resolveP13Empty pad k w
      | b :: zt =>
          let q := k / 2
          if k % 2 = 0 then
            let w_mid := List.replicate (5 * q + pad) false ++ true :: w
            let p4 := fun (k4 : ℕ) (z4 w4 : List Bool) =>
              let w_n := wTailInc (2 ^ (k4 + 1)) w4
              match trimB z4 with
              | [] => resolveP13Empty 1 (k4 + 1) w_n
              | false :: ztt =>
                  let k' := k4 + 1
                  let q' := k' / 2
                  if k' % 2 = 0 then
                    (incB_grow ztt, List.replicate (5 * q' + 1) false ++ true :: w_n)
                  else
                    resolveP13 fuel 0 0 ztt (List.replicate (5 * q' + 3) false ++ true :: w_n)
              | true :: ztt =>
                  let k' := k4 + 1
                  let q' := k' / 2
                  let zi := incB_grow ztt
                  if k' % 2 = 0 then
                    (zi, List.replicate (5 * q' + 1) true ++ false :: w_n)
                  else
                    let w_r := List.replicate (5 * q' + 3) false ++ true :: w_n
                    let ps := splitLeadingFalse zi
                    let w_r2 := wTailInc (2 ^ (ps.1 + 1) - 1) w_r
                    resolveP13 fuel 0 (ps.1 + 1) ps.2 w_r2
            if b then
              p4 0 zt w_mid
            else
              match trimB zt with
              | [] => ([true], w_mid)
              | zt' =>
                  let ps := splitLeadingFalse zt'
                  let w_next := wTailInc (2 ^ (ps.1 + 1) - 1) w_mid
                  p4 (ps.1 + 1) ps.2 w_next
          else
            let w_mid := true :: List.replicate (5 * q + 2 + pad) false ++ true :: w
            if b then
              resolveP13 fuel 1 0 zt w_mid
            else
              match trimB zt with
              | [] => ([true], w_mid)
              | zt' =>
                  let ps := splitLeadingFalse zt'
                  let w_next := wTailInc (2 ^ (ps.1 + 1) - 1) w_mid
                  resolveP13 fuel 1 (ps.1 + 1) ps.2 w_next

def resolveP4Top (fuel : ℕ) (k4 : ℕ) (z4 w4 : List Bool) : List Bool × List Bool :=
  let w_n := wTailInc (2 ^ (k4 + 1)) w4
  match trimB z4 with
  | [] => resolveP13Empty 1 (k4 + 1) w_n
  | false :: ztt =>
      let k' := k4 + 1
      let q' := k' / 2
      if k' % 2 = 0 then
        (incB_grow ztt, List.replicate (5 * q' + 1) false ++ true :: w_n)
      else
        resolveP13 fuel 0 0 ztt (List.replicate (5 * q' + 3) false ++ true :: w_n)
  | true :: ztt =>
      let k' := k4 + 1
      let q' := k' / 2
      let zi := incB_grow ztt
      if k' % 2 = 0 then
        (zi, List.replicate (5 * q' + 1) true ++ false :: w_n)
      else
        let w_r := List.replicate (5 * q' + 3) false ++ true :: w_n
        let ps := splitLeadingFalse zi
        let w_r2 := wTailInc (2 ^ (ps.1 + 1) - 1) w_r
        resolveP13 fuel 0 (ps.1 + 1) ps.2 w_r2

def resolveOverflow (z : List Bool) (w0 : Bool) (N : ℕ) : Sys :=
  let zt := trimB z
  let ps := splitLeadingFalse zt
  let a := ps.1
  let z_rest := ps.2
  if w0 then
    if a + 1 = N then
      let w2 :=
        if N % 2 = 1 then
          let q := N / 2
          List.replicate (5 * q + 1) false ++ List.replicate (2 * q + 2) true ++ [false]
        else
          let q := N / 2 - 1
          true :: List.replicate (5 * q + 3) false ++ List.replicate (2 * q + 3) true ++ [false]
      mkSys .B0 [(.L1, 0)] (encRDataR (false :: w2))
    else
      let w_next := wTailInc (2 ^ (a + 1) - 1) (List.replicate N false)
      let res := resolveP13 (z_rest.length + 1) 0 (a + 1) z_rest w_next
      mkSys .B0 (encLDataL res.1) (encRDataR (false :: res.2))
  else
    if a + 1 = N then
      if N % 2 = 0 then
        let q := N / 2
        let w_halt := List.replicate (5 * q + 1) false ++ [true, false]
          ++ List.replicate (2 * q) true
        mkSys .CL [(.L01, 0)] (encRDataR w_halt)
      else
        let q := N / 2
        let w2 := [true, true] ++ List.replicate (5 * q + 2) false ++ [true, false] ++
          List.replicate (2 * q + 1) true
        mkSys .B0 [(.L1, 0)] (encRDataR (false :: w2))
    else if 1 ≤ a then
      let w_next := wTailInc (2 ^ a - 1) (true :: List.replicate N false)
      let res := resolveP4Top (z_rest.length + 1) a z_rest w_next
      mkSys .B0 (encLDataL res.1) (encRDataR (false :: res.2))
    else
      let res := resolveP4Top (z_rest.length + 1) 0 z_rest (true :: List.replicate N false)
      mkSys .B0 (encLDataL res.1) (encRDataR (false :: res.2))

def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .B0 =>
      match s.R with
      | (.R5, d) :: rr =>
          some (mkSys .B0 (List.replicate (d + 1) (.L0, 0) ++ s.L) rr)
      | _ =>
          match decRDataR s.R with
          | false :: w0 :: w_hi =>
              let rem := remB w_hi
              if 0 < rem then
                let a := countLeadingL0 s.L
                if 1 ≤ a then
                  let steps := 2 ^ a - 1
                  if steps ≤ rem then
                    some (mkSys .B0 (pushRun .L1 (a - 1) (s.L.drop a))
                      (encRDataR (false :: w0 :: addNatB steps w_hi)))
                  else
                    let z := decLDataL s.L
                    let z_next := addNatB rem (List.replicate a false) ++ z.drop a
                    some (mkSys .B0 (encLDataL z_next)
                      (encRDataR (false :: w0 :: List.replicate w_hi.length true)))
                else
                  some (mkSys .CL s.L (encRDataR (false :: w0 :: incB w_hi)))
              else
                some (resolveOverflow (decLDataL s.L) w0 (w_hi.length + 1))
          | _ => none
  | .CL =>
      match s.L with
      | [] => some (mkSys .B0 [(.L1, 0)] s.R)
      | (.L01, _) :: _ => none
      | (.L1, 0) :: lr => some (mkSys .FL ((.L01, 0) :: lr) s.R)
      | (.L1, d + 1) :: lr => some (mkSys .CL lr (pushRun .R5 (d + 1) s.R))
      | (.L0, _) :: lr => some (mkSys .B0 (pushRun .L1 0 lr) s.R)
  | .FL =>
      match s.L with
      | (.L01, 0) :: lr => some (mkSys .CL lr (pushRun .R5 0 s.R))
      | _ => none

def s₀ : Sys := mkSys .B0 [(.L1, 0)] [(.R0, 0), (.R1, 0)]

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
