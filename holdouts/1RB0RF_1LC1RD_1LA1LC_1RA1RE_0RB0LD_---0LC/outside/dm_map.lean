/-
Runnable copy of DeepMind's macro steps for 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_HHH0LC.lean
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
  | mB1
  | mB0
  | mC1
  | mC0
  | mD
  deriving DecidableEq, Repr

inductive TokL
  | L1
  | L10
  | L50
  deriving DecidableEq, Repr

inductive TokR
  | Z
  | O
  | W
  deriving DecidableEq, Repr

def divMod2 : ℕ → ℕ × Bool
  | 0 => (0, false)
  | n + 1 =>
      let p := divMod2 n
      if p.2 then (p.1 + 1, false) else (p.1, true)

def divMod3 : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
      let p := divMod3 n
      match p.2 with
      | 0 => (p.1, 1)
      | 1 => (p.1, 2)
      | _ => (p.1 + 1, 0)

def decND10 (d : ℕ) (rest : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match d with
  | 0 => rest
  | d' + 1 => (.L10, d') :: rest

def decND50 (d : ℕ) (rest : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match d with
  | 0 => rest
  | d' + 1 => (.L50, d') :: rest

def pushND10_1 : List (TokL × ℕ) → List (TokL × ℕ)
  | (.L10, d) :: rest => (.L10, d + 1) :: rest
  | xs => (.L10, 0) :: xs

def pushND50 (k : ℕ) (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match k with
  | 0 => xs
  | k' + 1 =>
      match xs with
      | (.L50, d) :: rest => (.L50, d + k' + 1) :: rest
      | _ => (.L50, k') :: xs

def pushND1 (c : ℕ) (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match c with
  | 0 => xs
  | c' + 1 =>
      match xs with
      | [] => [(.L1, c')]
      | (.L1, d₀) :: rest =>
          if Nat.beq (d₀ + c' + 1) 3 then
            match rest with
            | (.L10, e) :: rest2 => pushND50 1 (decND10 e rest2)
            | _ => (.L1, 3) :: rest
          else
            (.L1, d₀ + c' + 1) :: rest
      | (.L10, d₀) :: rest =>
          if Nat.beq c' 3 then pushND50 1 (decND10 d₀ rest)
          else (.L1, c') :: (.L10, d₀) :: rest
      | (.L50, d₀) :: rest =>
          (.L1, c' + 4) :: pushND10_1 (decND50 d₀ rest)

def repND_1_10 : ℕ → List (TokL × ℕ)
  | 0 => []
  | k + 1 => (.L1, 0) :: (.L10, 0) :: repND_1_10 k

def pushND_011 (isB0 : Bool) (q' : ℕ) (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  repND_1_10 q' ++ (if isB0 then (.L1, 0) :: pushND10_1 xs else pushND1 2 xs)

def pushND_111 (isB0 : Bool) (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  if isB0 then (.L1, 1) :: pushND10_1 xs else pushND1 3 xs

def decWD (w : ℕ) (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match w with
  | 0 => xs
  | w' + 1 => (.W, w') :: xs

def decZD (z : ℕ) (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match z with
  | 0 => xs
  | z' + 1 => (.Z, z') :: xs

def pushWD1 : List (TokR × ℕ) → List (TokR × ℕ)
  | (.W, w) :: rest => (.W, w + 1) :: rest
  | xs => (.W, 0) :: xs

def pushOD (c : ℕ) (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match c with
  | 0 => xs
  | c' + 1 =>
      match xs with
      | [] => [(.O, c')]
      | (.O, d₀) :: rest => (.O, d₀ + c' + 1) :: rest
      | (.W, w) :: rest => (.O, c') :: (.W, w) :: rest
      | (.Z, 1) :: (.O, d₁ + 2) :: rt2 =>
          let tail := match d₁ with | 0 => rt2 | d₁' + 1 => (.O, d₁') :: rt2
          let mid := pushWD1 tail
          match c' with
          | 0 => mid
          | c'' + 1 => (.O, c'') :: mid
      | (.Z, d₀) :: rest => (.O, c') :: (.Z, d₀) :: rest

def pushZD (c : ℕ) (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match c with
  | 0 => xs
  | c' + 1 =>
      match xs with
      | [] => []
      | (.Z, d₀) :: rest => (.Z, d₀ + c' + 1) :: rest
      | f :: rest => (.Z, c') :: f :: rest

def repWO5 : ℕ → List (TokR × ℕ)
  | 0 => []
  | k + 1 => (.W, 0) :: (.O, 5) :: repWO5 k

def push50D (m : ℕ) (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match m with
  | 0 => xs
  | m' + 1 => (.O, 3) :: repWO5 m' ++ pushWD1 (pushOD 2 xs)

def pushOD5_push50D (m : ℕ) (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match m with
  | 0 => pushOD 5 xs
  | m' + 1 => (.O, 8) :: repWO5 m' ++ pushWD1 (pushOD 2 xs)

def stepMain (isB0 : Bool) (nd : List (TokL × ℕ)) (d : List (TokR × ℕ)) :
    Option (GuardedStackState StackMode TokL TokR) :=
  let mA : StackMode := if isB0 then .mC0 else .mC1
  match d with
  | [] => some ⟨mA, nd, [(.O, 0)]⟩
  | (.Z, d₀) :: rt => some ⟨mA, nd, pushOD 1 (decZD d₀ rt)⟩
  | (.W, d₀) :: rt =>
      let nd' := if isB0 then pushND50 (d₀ + 1) nd else pushND50 d₀ (pushND1 5 nd)
      some ⟨.mB0, nd', rt⟩
  | (.O, 0) :: rt =>
      match rt with
      | [] => some ⟨.mB1, pushND_111 isB0 nd, []⟩
      | (.W, w) :: rt2 =>
          some ⟨.mC0, pushND_011 isB0 0 nd, pushOD 4 (decWD w rt2)⟩
      | (.Z, 0) :: (.O, 0) :: (.W, w) :: rt4 =>
          some ⟨.mC0, pushND_011 isB0 0 nd, pushZD 3 (pushOD 3 (decWD w rt4))⟩
      | (.Z, 0) :: (.O, 1) :: rt3 =>
          some ⟨.mC0, pushND_011 isB0 0 nd, pushZD 1 rt3⟩
      | (.Z, 0) :: (.O, a + 2) :: rt3 =>
          some ⟨.mC0, pushND_011 isB0 0 nd, pushZD 1 (pushOD (a + 1) rt3)⟩
      | (.Z, 0) :: _ => none
      | (.Z, 1) :: rt2 => some ⟨.mB1, pushND_111 isB0 nd, rt2⟩
      | (.Z, 2) :: rt2 => some ⟨.mC1, pushND_111 isB0 nd, pushOD 1 rt2⟩
      | (.Z, z + 3) :: rt2 =>
          some ⟨.mC1, pushND_111 isB0 nd, pushOD 1 ((.Z, z) :: rt2)⟩
      | (.O, _) :: _ => none
  | (.O, 1) :: rt =>
      match rt with
      | [] => some ⟨.mB0, pushND_011 isB0 0 nd, []⟩
      | (.W, w) :: rt2 =>
          some ⟨.mC0, pushND_011 isB0 0 nd, [(.O, 0), (.Z, 0)] ++ pushOD 3 (decWD w rt2)⟩
      | (.Z, 0) :: rt2 => some ⟨.mB0, pushND_011 isB0 0 nd, rt2⟩
      | (.Z, 1) :: rt2 => some ⟨.mB0, pushND_011 isB0 0 nd, (.Z, 0) :: rt2⟩
      | (.Z, z + 2) :: rt2 =>
          some ⟨.mC0, pushND_011 isB0 0 nd, pushOD 1 ((.Z, z) :: rt2)⟩
      | (.O, _) :: _ => none
  | (.O, d₀ + 2) :: rt =>
      match rt with
      | (.W, w) :: rt2 =>
          let p := divMod3 (d₀ + 1)
          match p.2 with
          | 0 =>
              some ⟨.mC0, pushND_011 isB0 p.1 nd, [(.O, 0), (.Z, 0)] ++ pushOD 3 (decWD w rt2)⟩
          | 1 =>
              some ⟨.mB0, pushND50 (w + 1) (pushND_011 isB0 p.1 nd), rt2⟩
          | _ =>
              some ⟨.mC0, pushND_011 isB0 (p.1 + 1) nd, pushOD 4 (decWD w rt2)⟩
      | _ =>
          let p := divMod3 d₀
          match p.2 with
          | 0 => some ⟨.mB0, pushND_011 isB0 p.1 nd, rt⟩
          | 1 => some ⟨.mD, pushND_011 isB0 p.1 nd, (.O, 0) :: rt⟩
          | _ => some ⟨.mD, pushND_011 isB0 p.1 nd, (.O, 1) :: rt⟩

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  let nd := s.L
  let d := s.R
  match s.mode with
  | .mD => some ⟨.mB0, nd, d⟩
  | .mB1 => stepMain false nd d
  | .mB0 => stepMain true nd d
  | .mC1 =>
      match nd with
      | [] => none
      | (.L1, d₀) :: [] =>
          some ⟨.mB1, [(.L1, 0)], pushOD (d₀ + 2) d⟩
      | (.L1, d₀) :: (.L10, 0) :: ls2 =>
          some ⟨.mC0, ls2, pushOD (d₀ + 2) d⟩
      | (.L1, d₀) :: (.L10, e' + 1) :: ls2 =>
          let ls_rem := match e' with | 0 => ls2 | e'' + 1 => (.L10, e'') :: ls2
          some ⟨.mB1, pushND1 1 ls_rem, [(.O, 0), (.Z, 0)] ++ pushOD (d₀ + 2) d⟩
      | (.L1, _) :: _ :: _ => none
      | (.L10, 0) :: ls =>
          some ⟨.mC0, ls, pushOD 1 d⟩
      | (.L10, d' + 1) :: ls =>
          let ls_rem := match d' with | 0 => ls | d'' + 1 => (.L10, d'') :: ls
          some ⟨.mB1, pushND1 1 ls_rem, [(.O, 0), (.Z, 0)] ++ pushOD 1 d⟩
      | (.L50, d₀) :: ls =>
          let p := divMod2 d₀
          if p.2 then
            some ⟨.mC1, ls, push50D (p.1 + 1) d⟩
          else
            some ⟨.mC0, ls, pushOD5_push50D p.1 d⟩
  | .mC0 =>
      match nd with
      | [] => none
      | (.L1, d₀) :: [] =>
          some ⟨.mB1, [(.L1, 0)], pushOD 1 (pushZD (d₀ + 1) d)⟩
      | (.L1, d₀) :: ls =>
          some ⟨.mC0, ls, pushZD (d₀ + 1) d⟩
      | (.L10, d₀) :: ls =>
          let ls_rem := match d₀ with | 0 => ls | d' + 1 => (.L10, d') :: ls
          let ln := pushND1 1 ls_rem
          match d with
          | [] => some ⟨.mB1, pushND_111 false ln, []⟩
          | _ :: _ => some ⟨.mB1, ln, pushOD 1 (pushZD 1 d)⟩
      | (.L50, d₀) :: ls =>
          let p := divMod2 d₀
          let r_mid := pushOD 5 (pushZD 2 d)
          if p.2 then
            some ⟨.mC0, ls, pushOD5_push50D p.1 r_mid⟩
          else
            some ⟨.mC1, ls, push50D p.1 r_mid⟩

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L1 => [1]
    | .L10 => [1, 0]
    | .L50 => [1, 1, 1, 1, 1, 0]
  stride _ := 1
  offset _ := 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .Z => [0]
    | .O => [1]
    | .W => [1, 0, 0, 1, 1, 1]
  stride _ := 1
  offset _ := 1
  base := []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encGuardedHalf specL s.L
  let r := encGuardedHalf specR s.R
  match s.mode with
  | .mB1 => l {{1}}> r
  | .mB0 => ((0 : Fin 2) >> l) {{1}}> r
  | .mC1 => l <{{2}} r
  | .mC0 => ((0 : Fin 2) >> l) <{{2}} r
  | .mD => l <{{3}} ((0 : Fin 2) >> r)

def s₀ : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 0)], []⟩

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
