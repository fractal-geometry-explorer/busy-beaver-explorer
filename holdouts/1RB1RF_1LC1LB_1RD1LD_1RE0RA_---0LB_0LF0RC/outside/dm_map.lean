/-
Runnable copy of DeepMind's macro steps for 1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RF_1LC1LB_1RD1LD_1RE0RA_HHH0LB_0LF0RC.lean
    (main, commit b4d84c3)
Copyright 2026 Google LLC, Apache License 2.0 (tools/outside/LICENSE-APACHE). Changed: definitions extracted by
tools/outside/dm_extract.py into plain Lean 4.34 without Mathlib; the proofs are left out.

The step function is DeepMind's own `next` (one call is one macro step); the start and the decoding are theirs too.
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

inductive TokL where
  | b0 : TokL
  | b1 : TokL
  | w01 : ℕ → TokL
  | w001 : ℕ → TokL
  deriving DecidableEq, Repr

inductive TokR where
  | b0 : TokR
  | b1 : ℕ → TokR
  | w110 : ℕ → TokR
  | w1110 : ℕ → TokR
  | w31 : ℕ → TokR
  deriving DecidableEq, Repr

inductive State where
  | c0 : List TokL → List TokR → State
  | d0 : List TokL → List TokR → State
  | b1 : List TokL → List TokR → State
  deriving DecidableEq, Repr

def start : State := .d0 [] [.b1 0]

def pushW01 (n : ℕ) : List TokL → List TokL
  | .w01 m :: ls => .w01 (n + m + 1) :: ls
  | ls => .w01 n :: ls

def pushW001 (n : ℕ) : List TokL → List TokL
  | .w001 m :: ls => .w001 (n + m + 1) :: ls
  | ls => .w001 n :: ls

def pushW001Opt : ℕ → List TokL → List TokL
  | 0, ls => ls
  | k + 1, ls => pushW001 k ls

def pushB0L : List TokL → List TokL
  | [] => []
  | .b1 :: ls => pushW01 0 ls
  | .b0 :: .b1 :: ls => pushW001 0 ls
  | .w01 0 :: ls => pushW001 0 ls
  | .w01 (n + 1) :: ls => pushW001 0 (.w01 n :: ls)
  | ls => .b0 :: ls

def pushB1L (ls : List TokL) : List TokL := .b1 :: ls

def popBitL : List TokL → Fin 2 × List TokL
  | [] => (0, [])
  | .b0 :: ls => (0, ls)
  | .b1 :: ls => (1, ls)
  | .w01 0 :: ls => (0, .b1 :: ls)
  | .w01 (n + 1) :: ls => (0, .b1 :: .w01 n :: ls)
  | .w001 0 :: ls => (0, .w01 0 :: ls)
  | .w001 (n + 1) :: ls => (0, .w01 0 :: .w001 n :: ls)

def pushW110 (n : ℕ) : List TokR → List TokR
  | .w110 m :: rs => .w110 (n + m + 1) :: rs
  | rs => .w110 n :: rs

def pushW1110 (n : ℕ) : List TokR → List TokR
  | .w1110 m :: rs => .w1110 (n + m + 1) :: rs
  | rs => .w1110 n :: rs

def pushW1110Opt : ℕ → List TokR → List TokR
  | 0, rs => rs
  | k + 1, rs => pushW1110 k rs

def pushW31 (n : ℕ) : List TokR → List TokR
  | .w31 m :: rs => .w31 (n + m + 1) :: rs
  | rs => .w31 n :: rs

def pushB0R : List TokR → List TokR
  | [] => []
  | rs => .b0 :: rs

def pushB1R (n : ℕ) (rs : List TokR) : List TokR :=
  let (tot, rest) := match rs with
    | .b1 m :: rs' => (n + m + 1, rs')
    | _ => (n, rs)
  if tot = 1 then
    match rest with
    | [] => [.w110 0]
    | .b0 :: rs' => pushW110 0 rs'
    | _ => .b1 1 :: rest
  else if tot = 2 then
    match rest with
    | [] => [.w1110 0]
    | .b0 :: rs' => pushW1110 0 rs'
    | _ => .b1 2 :: rest
  else
    .b1 tot :: rest

def popBitR : List TokR → Fin 2 × List TokR
  | [] => (0, [])
  | .b0 :: rs => (0, rs)
  | .b1 0 :: rs => (1, rs)
  | .b1 (n + 1) :: rs => (1, .b1 n :: rs)
  | .w110 0 :: rs => (1, .b1 0 :: .b0 :: rs)
  | .w110 (n + 1) :: rs => (1, .b1 0 :: .b0 :: .w110 n :: rs)
  | .w1110 0 :: rs => (1, .b1 1 :: .b0 :: rs)
  | .w1110 (n + 1) :: rs => (1, .b1 1 :: .b0 :: .w1110 n :: rs)
  | .w31 0 :: rs => (1, .b1 1 :: .b0 :: .b1 0 :: .b0 :: rs)
  | .w31 (n + 1) :: rs => (1, .b1 1 :: .b0 :: .b1 0 :: .b0 :: .w31 n :: rs)

def headBit1R : List TokR → Bool
  | [] => false
  | .b0 :: _ => false
  | _ => true

def is2OnesR : List TokR → Bool
  | .b1 0 :: rs => headBit1R rs
  | .b1 (_ + 1) :: _ => true
  | .w110 _ :: _ => true
  | .w1110 _ :: _ => true
  | .w31 _ :: _ => true
  | _ => false

def pop2OnesR : List TokR → List TokR
  | .b1 0 :: rs => (popBitR rs).2
  | .b1 1 :: rs => rs
  | .b1 (k + 2) :: rs => .b1 k :: rs
  | .w110 0 :: rs => .b0 :: rs
  | .w110 (n + 1) :: rs => .b0 :: .w110 n :: rs
  | .w1110 0 :: rs => .b1 0 :: .b0 :: rs
  | .w1110 (n + 1) :: rs => .b1 0 :: .b0 :: .w1110 n :: rs
  | .w31 0 :: rs => .b1 0 :: .b0 :: .b1 0 :: .b0 :: rs
  | .w31 (n + 1) :: rs => .b1 0 :: .b0 :: .b1 0 :: .b0 :: .w31 n :: rs
  | rs => rs

def is4OnesR : List TokR → Bool
  | .b1 (_ + 3) :: _ => true
  | .b1 1 :: .w110 _ :: _ => true
  | .b1 0 :: .w1110 _ :: _ => true
  | _ => false

def pop4OnesR : List TokR → List TokR
  | .b1 3 :: rs => rs
  | .b1 (k + 4) :: rs => .b1 k :: rs
  | .b1 1 :: .w110 0 :: rs => .b0 :: rs
  | .b1 1 :: .w110 (n + 1) :: rs => .b0 :: .w110 n :: rs
  | .b1 0 :: .w1110 0 :: rs => .b0 :: rs
  | .b1 0 :: .w1110 (n + 1) :: rs => .b0 :: .w1110 n :: rs
  | rs => rs

def nextLoopIIBridgeIII (n0 : ℕ) (rTail : List TokR) : State :=
  let p := n0 / 2
  let m := p + 1
  let (na0, nb0) := if n0 % 2 = 0 then (4, 3) else (3, 4)
  let q := m / 2
  let na := na0 + 3 * q
  let nb := nb0 + 3 * q
  if m % 2 = 0 then
    .c0 [] (pushW110 na (pushW1110 nb rTail))
  else if is2OnesR rTail then
    .c0 [] (pushW110 (na + 2) (pushW1110 (nb + 2) (pop2OnesR rTail)))
  else
    .c0 [] (pushW110 na (pushW1110 nb (pushW31 0 rTail)))

def popW001Tail : ℕ → List TokL → List TokL
  | 0, ls => ls
  | c + 1, ls => .w001 c :: ls

def popW110Tail : ℕ → List TokR → List TokR
  | 0, rs => rs
  | k + 1, rs => .w110 k :: rs

def nextFinishLoopV (na2 nb2 : ℕ) (rTail2 : List TokR) : State :=
  match rTail2 with
  | .w110 n2 :: rs =>
    .c0 [] (pushW110 (na2 + 2) (pushW1110 (nb2 + 1) (pushB0R (popW110Tail n2 rs))))
  | _ =>
    if headBit1R rTail2 then
      .c0 [] (pushW110 (na2 + 1) (pushW1110 nb2 (pushB1R 2 (popBitR rTail2).2)))
    else
      .c0 [] (pushW110 na2 (pushW1110 nb2 (pushB1R 0 (pushB0R rTail2))))

def nextC0Fallback (L : List TokL) (R : List TokR) : Option State :=
  let (r0, R1) := popBitR R
  let (r1, R2) := popBitR R1
  if r0 = 0 then
    if r1 = 0 then none else some (.d0 (pushB1L L) R2)
  else
    let (r2, R3) := popBitR R2
    if r1 = 0 then
      if r2 = 0 then
        some (.d0 (pushB1L L) (pushB1R 0 R3))
      else
        let (l0, L1) := popBitL L
        if l0 = 0 then
          some (.d0 L1 (pushB1R 2 R3))
        else
          some (.d0 (pushB1L (pushB0L L1)) (pushB1R 0 R3))
    else
      if r2 = 0 then
        some (.c0 (pushW001 0 L) R3)
      else
        let (r3, R4) := popBitR R3
        if r3 = 0 then
          some (.c0 (pushW01 1 L) R4)
        else
          some (.d0 (pushB1L (pushB0L (pushB1L L))) R4)

def nextC0SweepOrFallback (L : List TokL) : List TokR → Option State
  | .w110 n :: R' => some (.c0 (pushW001 n L) R')
  | .w1110 n :: R' => some (.c0 (pushW01 (2 * n + 1) L) R')
  | R => nextC0Fallback L R

def nextC0ClimbOrSweep (L : List TokL) (R : List TokR) : Option State :=
  match L, R with
  | .b1 :: L', .w1110 nb :: rAfter =>
    if is4OnesR rAfter then
      let r4 := pop4OnesR rAfter
      match L' with
      | [.w001 (n0 + 3)] => some (nextLoopIIBridgeIII n0 (pushW1110Opt nb r4))
      | _ => some (.d0 (.b1 :: pushB0L L') (pushB1R 0 (pushB0R (pushW1110 nb r4))))
    else
      nextC0SweepOrFallback L R
  | _, _ => nextC0SweepOrFallback L R

def nextC0DiveOrClimb (L : List TokL) (R : List TokR) : Option State :=
  match R with
  | .w110 na :: .w1110 nb :: .b0 :: rt =>
    match rt with
    | .w1110 (nc0 + 1) :: .b0 :: rt2 =>
      if headBit1R rt2 then
        let L1 := .b1 :: pushW001Opt na L
        some (.c0 (.b1 :: pushW01 (2 * nb + 3) L1) (pushW1110 (nc0 + 1) (popBitR rt2).2))
      else
        some (.c0 (.b1 :: pushW001Opt na L) (pushW1110 (nb + 1) (popBitR rt).2))
    | _ =>
      if headBit1R rt then
        some (.c0 (.b1 :: pushW001Opt na L) (pushW1110 (nb + 1) (popBitR rt).2))
      else
        nextC0ClimbOrSweep L R
  | .w1110 nb :: .b1 1 :: .b0 :: .w1110 nc :: .b0 :: rt =>
    if headBit1R rt then
      some (.c0 (.b1 :: pushW01 (2 * nb + 1) L) (pushW1110 (nc + 1) (popBitR rt).2))
    else
      nextC0ClimbOrSweep L R
  | [.w1110 nb, .b1 0] =>
    some (.d0 (.b1 :: L) [.w1110 nb, .b1 0])
  | _ => nextC0ClimbOrSweep L R

def nextC0Blank (na nb : ℕ) (rMid : List TokR) : Option State :=
  match rMid with
  | .b1 (k0 + 3) :: .b0 :: rt =>
    let m := k0 / 4 + 1
    let rem := k0 % 4
    match rem, rt with
    | 1, .w1110 nm :: rt2 =>
      let mv := nm + 1
      some (nextFinishLoopV (na + m + 2 * mv) (nb + m + mv) rt2)
    | _, _ =>
      let rRem := if rem = 0 then pushB0R rt else pushB1R (rem - 1) (pushB0R rt)
      some (.c0 [] (pushW110 (na + m) (pushW1110 (nb + m) rRem)))
  | [.b1 (k0 + 3)] =>
    let m := k0 / 4 + 1
    let rem := k0 % 4
    let rRem := if rem = 0 then [] else pushB1R (rem - 1) []
    some (.c0 [] (pushW110 (na + m) (pushW1110 (nb + m) rRem)))
  | .b1 0 :: .w1110 nc :: rt =>
    let rAfter4 := pushB0R (pushW1110Opt nc rt)
    some (.c0 [] (pushW110 (na + 1) (pushW1110 (nb + 1) rAfter4)))
  | .w31 (n31 + 1) :: rt =>
    let m := n31 / 2 + 1
    let rTail := if n31 % 2 = 0 then rt else .w31 0 :: rt
    some (.c0 [] (pushW110 (na + 3 * m) (pushW1110 (nb + 3 * m) rTail)))
  | .w31 0 :: rt =>
    if headBit1R rt then
      some (.c0 [] (pushW110 (na + 1) (pushW1110 (nb + 1) (pushB1R 2 (popBitR rt).2))))
    else
      nextC0DiveOrClimb [] (.w110 na :: .w1110 nb :: rMid)
  | .b1 0 :: .b0 :: rt =>
    match rt with
    | .w1110 nm :: rt2 =>
      let mv := nm + 1
      some (nextFinishLoopV (na + 2 * mv) (nb + mv) rt2)
    | .b0 :: rt2 =>
      some (.c0 (.b1 :: pushW001Opt na []) (pushW1110 (nb + 1) (pushB1R 0 rt2)))
    | _ =>
      if headBit1R rt then
        some (.c0 [] (pushW110 (na + 1) (pushW1110 nb (pushB1R 2 (popBitR rt).2))))
      else
        nextC0DiveOrClimb [] (.w110 na :: .w1110 nb :: rMid)
  | .w110 na2 :: .w1110 nc :: .b0 :: rt =>
    if headBit1R rt then
      let lBase := pushW01 (2 * nb + 1) (pushW001 na [])
      some (.c0 (.b1 :: pushW001Opt na2 lBase) (pushW1110 (nc + 1) (popBitR rt).2))
    else
      nextC0DiveOrClimb [] (.w110 na :: .w1110 nb :: rMid)
  | _ => nextC0DiveOrClimb [] (.w110 na :: .w1110 nb :: rMid)

def nextC0 (L : List TokL) (R : List TokR) : Option State :=
  match L, R with
  
  | _, [.w1110 nb, .b1 1, .b0, .w1110 nc, .b1 0] =>
    let R1 := pushW1110Opt nb [.b1 1, .w110 0, .w1110 (nc + 1), .b1 0]
    match L with
    | [.b1, .w01 k1, .b1, .w001 (na + 2)] =>
      if k1 % 2 = 1 then
        let p2 := k1 / 2
        let R2 := pushW1110Opt p2 (pushB1R 1 (pushW110 0 R1))
        match R2 with
        | .w1110 nb2 :: rt2 =>
          let ra4 := pushB0R (pushW1110Opt nb2 rt2)
          some (.c0 [] (pushW110 (na + 2) (pushW1110 2 ra4)))
        | _ =>
          some (.c0 [] (pushW110 (na + 1) (pushW1110 1 (pushB1R 0 R2))))
      else
        some (.d0 (.b1 :: L) R1)
    | [.b1, .w01 k1, .w001 (n0 + 4)] =>
      if k1 % 2 = 1 then
        let p2 := k1 / 2
        let rTail := pushW1110Opt p2 (pushB0R R1)
        some (nextLoopIIBridgeIII n0 rTail)
      else
        some (.d0 (.b1 :: L) R1)
    | _ => some (.d0 (.b1 :: L) R1)
  
  | .b1 :: L', .w1110 nb :: .b1 1 :: .b0 :: .w1110 nc :: .b1 1 :: .w110 n2 :: rt =>
    let r4 := pushB0R (popW110Tail n2 rt)
    let rMid := pushW1110Opt nb (pushW110 0 (pushW1110 (nc + 1) r4))
    match L', rMid with
    | [.w001 (n0 + 3)], .w1110 nbTop :: rRest =>
      some (nextLoopIIBridgeIII n0 (pushW1110Opt nbTop rRest))
    | _, _ =>
      some (.d0 (.b1 :: pushB0L L') (pushB1R 0 (pushB0R rMid)))
  
  | .b1 :: .w01 n :: L', .w1110 0 :: .b1 0 :: .b0 :: .b1 (k0 + 2) :: rt =>
    let m := n + 1
    some (.d0 (.b1 :: pushB0L L') (pushB1R 0 (pushB0R (pushB1R (k0 + 2 * m + 4) rt))))
  
  
  | .b1 :: .w01 n :: L', .w1110 0 :: .b1 0 :: .b0 :: .w1110 n3 :: rt =>
    let m := n + 1
    let tail2 := pushW1110Opt n3 rt
    match L' with
    | [.b1, .w001 na] =>
      some (.c0 [] (pushW110 (na + 2) (pushW1110 0 (pushB1R (6 + 2 * m) (pushB0R tail2)))))
    | _ =>
      some (.d0 (.b1 :: pushB0L L') (pushB1R 0 (pushB0R (pushB1R (4 + 2 * m) (pushB0R tail2)))))
  
  | .b1 :: .w001 (n0 + 1) :: L', .w1110 1 :: .b1 4 :: .b0 :: rt =>
    match L' with
    | [] => some (nextLoopIIBridgeIII n0 rt)
    | _ =>
      let p := n0 / 2
      let lNew := if n0 % 2 = 0 then .b1 :: L' else .b1 :: .w001 0 :: L'
      some (.c0 lNew (.w1110 1 :: .b1 4 :: .b0 :: pushW31 p rt))
  
  | .b1 :: .w001 (n0 + 1) :: L', [.w1110 1, .b1 4] =>
    match L' with
    | [] => some (nextLoopIIBridgeIII n0 [])
    | _ =>
      let p := n0 / 2
      let lNew := if n0 % 2 = 0 then .b1 :: L' else .b1 :: .w001 0 :: L'
      some (.c0 lNew (.w1110 1 :: .b1 4 :: .b0 :: pushW31 p []))
  
  | [], .w110 na :: .w1110 nb :: rMid =>
    nextC0Blank na nb rMid
  | _, _ =>
    nextC0DiveOrClimb L R

def nextD0SweepOrFallback (L : List TokL) (R : List TokR) : State :=
  match L with
  | .b1 :: .w01 (n0 + 1) :: L' =>
    let p := n0 / 2
    let lNew := if n0 % 2 = 0 then .b1 :: L' else .b1 :: .w01 0 :: L'
    .d0 lNew (pushW1110 p R)
  | .w01 0 :: .w001 n :: L' =>
    .d0 (.w01 0 :: L') (pushW110 n R)
  | _ =>
    let (l0, L1) := popBitL L
    let (l1, L2) := popBitL L1
    if l0 = 0 then
      if l1 = 0 then
        .c0 L2 (pushW110 0 R)
      else
        let (l2, L3) := popBitL L2
        if l2 = 0 then
          .d0 L3 (pushW110 0 R)
        else
          .d0 (pushB1L (pushB0L L3)) (pushB0R R)
    else
      if l1 = 0 then
        let (l2, L3) := popBitL L2
        if l2 = 0 then
          .c0 L3 (pushW1110 0 R)
        else
          let (l3, L4) := popBitL L3
          if l3 = 0 then
            .d0 L4 (pushW1110 0 R)
          else
            .d0 (pushB1L (pushB0L L4)) (pushB1R 0 (pushB0R R))
      else
        .b1 L1 (pushB1R 0 (pushB0R R))

def nextD0 (L : List TokL) (R : List TokR) : State :=
  match L, R with
  | [.b1, .w001 0, .w01 n, .b1, .w001 na], .b1 0 :: .b0 :: .w1110 n3 :: rt =>
    let m := n + 1
    let tail2 := pushW1110Opt n3 rt
    .c0 [] (pushW110 (na + 2) (pushW1110 0 (pushB1R (6 + 2 * m) (pushB0R tail2))))
  | [.b1, .w01 k, .w001 na], _ =>
    if k % 2 = 0 then
      .c0 [] (pushW110 (na + 1) (pushW1110 0 (pushW1110Opt (k / 2) R)))
    else
      nextD0SweepOrFallback L R
  | .b1 :: .b0 :: .w001 (cnt0 + 1) :: L', .b1 0 :: .b0 :: rAfter =>
    match L', cnt0, rAfter with
    | [], n0 + 2, .w1110 nc :: rt =>
      nextLoopIIBridgeIII n0 (pushW1110Opt nc rt)
    | _, _, _ =>
      if headBit1R rAfter then
        let lRem := popW001Tail cnt0 L'
        .c0 (.b1 :: lRem) (pushW1110 1 (pushB1R 2 (popBitR rAfter).2))
      else
        nextD0SweepOrFallback L R
  | [.b1, .b1, .w001 (na + 2)], _ =>
    match R with
    | .w1110 nb :: rt =>
      let ra4 := pushB0R (pushW1110Opt nb rt)
      .c0 [] (pushW110 (na + 2) (pushW1110 2 ra4))
    | _ =>
      .c0 [] (pushW110 (na + 1) (pushW1110 1 (pushB1R 0 R)))
  | .b1 :: .b1 :: .w01 k :: L', _ =>
    if k % 2 = 1 then
      .d0 (.b1 :: L') (pushW1110Opt (k / 2) (pushB1R 1 (pushW110 0 R)))
    else
      nextD0SweepOrFallback L R
  | _, _ => nextD0SweepOrFallback L R

def nextB1 (L : List TokL) (R : List TokR) : State :=
  let (l0, L1) := popBitL L
  if l0 = 1 then
    .b1 L1 (pushB1R 0 R)
  else
    let (l1, L2) := popBitL L1
    if l1 = 0 then
      .c0 L2 (pushB1R 1 R)
    else
      let (l2, L3) := popBitL L2
      if l2 = 0 then
        .d0 L3 (pushB1R 1 R)
      else
        .d0 (pushB1L (pushB0L L3)) R

def next : State → Option State
  | .c0 L R => nextC0 L R
  | .d0 L R => some (nextD0 L R)
  | .b1 L R => some (nextB1 L R)

def encodePrepend : List (Fin 2) → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], lb => lb
  | b :: bs, lb => ListBlank.cons b (encodePrepend bs lb)

def encodeRep (w : List (Fin 2)) : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, lb => lb
  | n + 1, lb => encodePrepend w (encodeRep w n lb)

def encodeTokL : TokL → ListBlank (Fin 2) → ListBlank (Fin 2)
  | .b0, lb => ListBlank.cons 0 lb
  | .b1, lb => ListBlank.cons 1 lb
  | .w01 n, lb => encodeRep [0, 1] (n + 1) lb
  | .w001 n, lb => encodeRep [0, 0, 1] (n + 1) lb

def encodeL : List TokL → ListBlank (Fin 2)
  | [] => default
  | t :: ts => encodeTokL t (encodeL ts)

def encodeTokR : TokR → ListBlank (Fin 2) → ListBlank (Fin 2)
  | .b0, lb => ListBlank.cons 0 lb
  | .b1 n, lb => encodeRep [1] (n + 1) lb
  | .w110 n, lb => encodeRep [1, 1, 0] (n + 1) lb
  | .w1110 n, lb => encodeRep [1, 1, 1, 0] (n + 1) lb
  | .w31 n, lb => encodeRep [1, 1, 1, 0, 1, 0] (n + 1) lb

def encodeR : List TokR → ListBlank (Fin 2)
  | [] => default
  | t :: ts => encodeTokR t (encodeR ts)

def encode : State → Cfg (Fin 2) (Fin 6)
  | .c0 L R => ⟨some 2, ⟨0, encodeL L, encodeR R⟩⟩
  | .d0 L R => ⟨some 3, ⟨0, encodeL L, ListBlank.cons 1 (encodeR R)⟩⟩
  | .b1 L R => ⟨some 1, ⟨1, encodeL L, encodeR R⟩⟩

def dmStart := start
def dmStep (s : type_of% dmStart) : Option (type_of% dmStart) := next s
def dmStr (s : type_of% dmStart) : String := cfgStr (encode s)
def dmWid (s : type_of% dmStart) : Nat := cfgWid (encode s)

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
