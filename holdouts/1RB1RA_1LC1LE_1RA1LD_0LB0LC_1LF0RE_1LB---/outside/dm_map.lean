/-
Runnable copy of DeepMind's macro steps for 1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LBHHH.lean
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
  | mAR
  | mCL
  | mCL3
  | mER
  | mFL
  deriving DecidableEq, Repr

inductive TokL
  | L0
  | L1
  | LW
  deriving DecidableEq, Repr

inductive TokR
  | R1
  | R10
  deriving DecidableEq, Repr

def pushD1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.L1, d) :: rest => (.L1, d + n + 1) :: rest
  | n + 1, xs => (.L1, n) :: xs

def pushDW : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.LW, d) :: rest => (.LW, d + n + 1) :: rest
  | n + 1, xs => (.LW, n) :: xs

def decD1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L1, d) :: rest

def decD0 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L0, d) :: rest

def decDW : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.LW, d) :: rest

def decN10 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.R10, d) :: rest

def pushD0 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, (.LW, d) :: rest => (.L0, n) :: (.LW, d) :: rest
  | n + 1, (.L1, d) :: rest =>
      if n + 1 < 3 then (.L0, n) :: (.L1, d) :: rest
      else if n + 1 = 3 then pushDW 1 (decD1 d rest)
      else (.L0, n - 3) :: pushDW 1 (decD1 d rest)
  | n + 1, (.L0, d) :: rest =>
      match rest with
      | (.L1, od) :: rest2 =>
          let tot := n + d + 2
          if tot < 3 then (.L0, tot - 1) :: (.L1, od) :: rest2
          else if tot = 3 then pushDW 1 (decD1 od rest2)
          else (.L0, tot - 4) :: pushDW 1 (decD1 od rest2)
      | _ => (.L0, n + d + 1) :: rest

def pushN10 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, (.R10, d) :: rest => (.R10, d + n + 1) :: rest
  | n + 1, xs => (.R10, n) :: xs

def pushN1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, [] =>
      match n with
      | 0 => [(.R10, 0)]
      | n' + 1 => [(.R1, n'), (.R10, 0)]
  | n + 1, (.R1, d) :: rest => (.R1, d + n + 1) :: rest
  | n + 1, (.R10, d) :: rest => (.R1, n) :: (.R10, d) :: rest

def mkCL (Ds : List (TokL × ℕ)) (Ns : List (TokR × ℕ)) :
    GuardedStackState StackMode TokL TokR :=
  match Ds with
  | (.L1, 2) :: rest => ⟨.mCL3, rest, Ns⟩
  | (.L1, 3) :: rest => ⟨.mCL3, (.L1, 0) :: rest, Ns⟩
  | _ => ⟨.mCL, Ds, Ns⟩

def consumeZeros (need : ℕ) : List (TokL × ℕ) → Option (List (TokL × ℕ))
  | [] => some []
  | (.L0, d) :: rest =>
      if Nat.ble need (d + 1) then
        let rem := d + 1 - need
        some (if rem == 0 then rest else (.L0, rem - 1) :: rest)
      else none
  | _ => none

def mkDAsweepOdd (k : ℕ) (rem_tail : List (TokL × ℕ)) : List (TokL × ℕ) :=
  pushD1 (4 * k) (pushD0 (4 * k - 1) (pushD1 1 rem_tail))

def mkDAsweepEven (k : ℕ) (rem_tail : List (TokL × ℕ)) : List (TokL × ℕ) :=
  pushD0 1 (pushD1 (4 * k + 1) (pushD0 (4 * k - 1) (pushD1 1 rem_tail)))

def stepCLOnes (n_ones : ℕ) (Ds : List (TokL × ℕ)) (Ns : List (TokR × ℕ)) :
    Option (GuardedStackState StackMode TokL TokR) :=
  if n_ones % 2 == 1 then
    let q := n_ones / 2
    let n1 := pushN10 q (pushN1 1 Ns)
    match Ds with
    | [] => some ⟨.mCL, [], pushN10 1 n1⟩
    | (.LW, d) :: ds2 =>
        some ⟨.mAR, pushD1 2 (decDW d ds2), pushN10 1 n1⟩
    | (.L0, 0) :: ds2 =>
        match ds2 with
        | (.LW, d2) :: ds3 =>
            some ⟨.mAR, (.L1, 0) :: (.L0, 0) :: pushD1 1 (decDW d2 ds3), pushN10 1 n1⟩
        | (.L1, 0) :: ds3 =>
            let n2 := pushN1 1 (pushN10 1 n1)
            match ds3 with
            | [] => some ⟨.mFL, [], n2⟩
            | (.L0, 0) :: ds4 => some ⟨.mFL, ds4, n2⟩
            | (.L0, 1) :: ds4 => some ⟨.mFL, (.L0, 0) :: ds4, n2⟩
            | (.L0, 2) :: ds4 => some (mkCL ds4 (pushN1 2 n2))
            | (.L0, d3 + 3) :: ds4 => some ⟨.mAR, pushD1 1 (decD0 d3 ds4), pushN1 2 n2⟩
            | (.LW, 0) :: ds4 => some (mkCL (pushD1 1 ds4) (pushN1 2 n2))
            | (.LW, d3 + 1) :: ds4 =>
                some ⟨.mAR, pushD1 2 (decDW d3 ds4), pushN10 1 (pushN1 3 n2)⟩
            | _ => none
        | (.L1, d2 + 1) :: ds3 =>
            some ⟨.mER, pushD0 1 (decD1 d2 ds3), pushN10 1 n1⟩
        | _ => none
    | (.L0, 1) :: ds2 => some (mkCL ds2 (pushN10 1 n1))
    | (.L0, d + 2) :: ds2 => some ⟨.mAR, pushD1 1 (decD0 d ds2), pushN10 1 n1⟩
    | _ => none
  else
    let q := n_ones / 2 - 1
    let n1 := pushN10 q (pushN1 1 Ns)
    match Ds with
    | [] => some ⟨.mER, [(.L0, 0), (.L1, 0)], n1⟩
    | (.L0, 0) :: ds2 => some ⟨.mER, pushD0 1 (pushD1 1 ds2), n1⟩
    | (.L0, d + 1) :: ds2 =>
        some ⟨.mER, (.L0, 0) :: (.L1, 0) :: (.L0, d) :: ds2, n1⟩
    | (.LW, d) :: ds2 =>
        some ⟨.mER, (.L0, 0) :: (.L1, 0) :: (.L0, 1) :: pushD1 1 (decDW d ds2), n1⟩
    | _ => none

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mAR =>
      match s.R with
      | [] => none
      | (.R1, dn) :: (.R10, 0) :: [] =>
          some (mkCL (pushD1 (dn + 3) s.L) [(.R10, 0)])
      | (.R1, dn) :: (.R10, 0) :: f :: ns2 =>
          some ⟨.mER, pushD0 1 (pushD1 (dn + 2) s.L), f :: ns2⟩
      | (.R1, dn) :: (.R10, e + 1) :: ns2 =>
          some ⟨.mFL, pushD0 2 (pushD1 (dn + 2) s.L), pushN1 1 (decN10 e ns2)⟩
      | (.R1, _) :: _ => none
      | (.R10, 0) :: [] =>
          some (mkCL (pushD1 2 s.L) [(.R10, 0)])
      | (.R10, 0) :: f :: ns =>
          some ⟨.mER, pushD0 1 (pushD1 1 s.L), f :: ns⟩
      | (.R10, 1) :: ns =>
          some ⟨.mFL, pushD0 2 (pushD1 1 s.L), pushN1 1 ns⟩
      | (.R10, dn' + 2) :: ns =>
          let k := dn' / 2 + 1
          match ns, s.L with
          | _ :: _, (.L1, 0) :: restD =>
              match consumeZeros (4 * k - 3) restD with
              | some rem_tail =>
                  if (dn' + 3) % 2 == 1 then
                    some ⟨.mAR, mkDAsweepOdd k rem_tail, ns⟩
                  else
                    some ⟨.mER, mkDAsweepEven k rem_tail, ns⟩
              | none =>
                  some ⟨.mFL, pushD0 2 (pushD1 1 s.L), pushN1 1 (decN10 (dn' + 1) ns)⟩
          | _, _ =>
              some ⟨.mFL, pushD0 2 (pushD1 1 s.L), pushN1 1 (decN10 (dn' + 1) ns)⟩
  | .mER =>
      match s.R with
      | [] => none
      | (.R1, dn) :: ns =>
          match s.L with
          | [] => some ⟨.mER, [], ns⟩
          | _ :: _ =>
              match ns with
              | (.R10, e) :: ns2 =>
                  some ⟨.mFL, pushD0 (dn + 2) s.L, pushN1 1 (decN10 e ns2)⟩
              | _ => none
      | (.R10, dn) :: ns =>
          match s.L with
          | [] => some ⟨.mCL, [], pushN1 3 (decN10 dn ns)⟩
          | _ :: _ => some ⟨.mFL, pushD0 1 s.L, pushN1 1 (decN10 dn ns)⟩
  | .mFL =>
      match s.L with
      | [] => some ⟨.mAR, [(.L1, 0)], pushN1 2 s.R⟩
      | (.L1, _) :: _ => none
      | (.LW, d) :: rest => some ⟨.mAR, pushD1 2 (decDW d rest), pushN1 2 s.R⟩
      | (.L0, 0) :: rest =>
          match rest with
          | (.LW, d2) :: rest2 =>
              some ⟨.mAR, (.L1, 0) :: (.L0, 0) :: pushD1 1 (decDW d2 rest2), pushN1 2 s.R⟩
          | (.L1, 0) :: rest2 =>
              match rest2 with
              | [] => some ⟨.mFL, [], pushN1 3 s.R⟩
              | (.L0, 0) :: rest3 => some ⟨.mFL, rest3, pushN1 3 s.R⟩
              | (.L0, 1) :: rest3 => some ⟨.mFL, (.L0, 0) :: rest3, pushN1 3 s.R⟩
              | (.L0, 2) :: rest3 => some (mkCL rest3 (pushN1 5 s.R))
              | (.L0, d3 + 3) :: rest3 => some ⟨.mAR, pushD1 1 (decD0 d3 rest3), pushN1 5 s.R⟩
              | (.LW, 0) :: rest3 => some (mkCL (pushD1 1 rest3) (pushN1 5 s.R))
              | (.LW, d3 + 1) :: rest3 =>
                  some ⟨.mAR, pushD1 2 (decDW d3 rest3), pushN10 1 (pushN1 6 s.R)⟩
              | _ => none
          | (.L1, d2 + 1) :: rest2 =>
              some ⟨.mER, pushD0 1 (decD1 d2 rest2), pushN1 2 s.R⟩
          | _ => none
      | (.L0, 1) :: rest => some (mkCL rest (pushN1 2 s.R))
      | (.L0, d + 2) :: rest => some ⟨.mAR, pushD1 1 (decD0 d rest), pushN1 2 s.R⟩
  | .mCL =>
      match s.L with
      | [] => some ⟨.mAR, [(.L1, 0)], s.R⟩
      | (.L0, d) :: rest => some ⟨.mAR, pushD1 1 (decD0 d rest), s.R⟩
      | (.LW, d) :: rest => some ⟨.mAR, (.L1, 0) :: (.L0, 1) :: pushD1 1 (decDW d rest), s.R⟩
      | (.L1, d) :: rest => stepCLOnes (d + 1) rest s.R
  | .mCL3 =>
      match s.L with
      | [] => stepCLOnes 3 [] s.R
      | (.LW, d) :: rest =>
          match rest with
          | (.L1, d1 + 1) :: rest2 =>
              some ⟨.mCL, (.L1, d1 + 4) :: rest2, pushN1 (4 * (d + 1)) s.R⟩
          | _ =>
              some ⟨.mCL3, rest, pushN1 (4 * (d + 1)) s.R⟩
      | (.L1, d) :: rest => stepCLOnes (d + 4) rest s.R
      | (.L0, d) :: rest => stepCLOnes 3 ((.L0, d) :: rest) s.R

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L0 => [0]
    | .L1 => [1]
    | .LW => [0, 0, 0, 1]
  stride _ := 1
  offset _ := 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .R1 => [1]
    | .R10 => [1, 0]
  stride _ := 1
  offset _ := 1
  base := []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encGuardedHalf specL s.L
  let r := encGuardedHalf specR s.R
  match s.mode with
  | .mAR => l {{0}}> r
  | .mCL => l <{{2}} r
  | .mCL3 => ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{2}} r
  | .mER => l {{4}}> r
  | .mFL => l <{{5}} r

def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 0)], [(.R10, 0)]⟩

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
