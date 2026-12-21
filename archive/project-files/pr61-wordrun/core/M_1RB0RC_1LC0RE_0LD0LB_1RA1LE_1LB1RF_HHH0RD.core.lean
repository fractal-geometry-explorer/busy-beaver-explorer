universe u v w x y
notation "ℕ" => Nat
namespace BusyBeaver
structure WordStackSpec (Γ : Type u) (Tok : Type v) (numRegs : ℕ) where
  word : Tok → List Γ
  stride : Tok → ℕ
  offset : Tok → ℕ
  base : List Γ
  regWord : Fin numRegs → List Γ
structure WordSysState (Mode : Type u) (TokL : Type v) (TokR : Type w)
    (numRegsL numRegsR : ℕ) where
  mode : Mode
  regsL : Fin numRegsL → ℕ
  regsR : Fin numRegsR → ℕ
  L : List (TokL × ℕ)
  R : List (TokR × ℕ)
def frameBitLen {Γ : Type u} {Tok : Type v} {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) (f : Tok × ℕ) : ℕ :=
  (spec.word f.1).length * (spec.stride f.1 * f.2 + spec.offset f.1)
def topFrameBitLen {Γ : Type u} {Tok : Type v} {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) : List (Tok × ℕ) → ℕ
  | [] => 0
  | f :: _ => frameBitLen spec f
def stackBitLen {Γ : Type u} {Tok : Type v} {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) : List (Tok × ℕ) → ℕ
  | [] => 0
  | f :: rest => frameBitLen spec f + stackBitLen spec rest
def regsBitLenAux {Γ : Type u} : (m : ℕ) → (Fin m → List Γ) → (Fin m → ℕ) → ℕ
  | 0, _, _ => 0
  | m + 1, rw, r => (rw 0).length * r 0 + regsBitLenAux m (fun i => rw i.succ) (fun i => r i.succ)
def totalSystemBitLen {Γ : Type u} {Mode : Type v} {TokL : Type w} {TokR : Type x}
    {numRegsL numRegsR : ℕ}
    (specL : WordStackSpec Γ TokL numRegsL)
    (specR : WordStackSpec Γ TokR numRegsR)
    (s : WordSysState Mode TokL TokR numRegsL numRegsR) : ℕ :=
  stackBitLen specL s.L + stackBitLen specR s.R +
    regsBitLenAux numRegsL specL.regWord s.regsL +
    regsBitLenAux numRegsR specR.regWord s.regsR
def iterWordMacro {S : Type u} (stepMacro : S → Option S) : ℕ → S → Option S
  | 0, s => some s
  | k + 1, s =>
      match stepMacro s with
      | none => none
      | some s' => iterWordMacro stepMacro k s'
def regsToList : (n : ℕ) → (Fin n → ℕ) → List ℕ
  | 0, _ => []
  | n + 1, f => f 0 :: regsToList n (fun i => f i.succ)
def regsOfList (n : ℕ) (xs : List ℕ) : Fin n → ℕ := fun i => xs.getD i.val 0
end BusyBeaver
namespace BusyBeaver.WordRunStack
end BusyBeaver.WordRunStack
namespace BusyBeaver.WordRunReduction
end BusyBeaver.WordRunReduction
namespace BusyBeaver
def mergedB {Γ : Type u} {Tok : Type v} [DecidableEq Tok] {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) : List (Tok × ℕ) → Bool
  | [] => true
  | [(t, d)] => spec.stride t != 0 || d == 0
  | (t₁, d₁) :: (t₂, d₂) :: rest =>
      (spec.stride t₁ != 0 || d₁ == 0) && (spec.stride t₁ == 0 || t₁ != t₂) && mergedB spec ((t₂, d₂) :: rest)
def MergedRunFrames {Γ : Type u} {Tok : Type v} [DecidableEq Tok] {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) (xs : List (Tok × ℕ)) : Prop := mergedB spec xs = true
instance {Γ : Type u} {Tok : Type v} [DecidableEq Tok] {numRegs : ℕ} (spec : WordStackSpec Γ Tok numRegs) (xs : List (Tok × ℕ)) :
  Decidable (MergedRunFrames spec xs) := inferInstanceAs (Decidable (_ = true))
def anchoredB {k numRegs : ℕ} {Tok : Type u} (spec : WordStackSpec (Fin (k + 2)) Tok numRegs) : List (Tok × ℕ) → Bool
  | [] => true
  | [(t, _)] => (spec.word t).any (· != 0) || spec.base.any (· != 0)
  | _ :: f₂ :: rest => anchoredB spec (f₂ :: rest)
def AnchoredFrames {k numRegs : ℕ} {Tok : Type u} (spec : WordStackSpec (Fin (k + 2)) Tok numRegs) (xs : List (Tok × ℕ)) : Prop :=
  anchoredB spec xs = true
instance {k numRegs : ℕ} {Tok : Type u} (spec : WordStackSpec (Fin (k + 2)) Tok numRegs) (xs : List (Tok × ℕ)) :
  Decidable (AnchoredFrames spec xs) := inferInstanceAs (Decidable (_ = true))
def adjB {Tok : Type u} [DecidableEq Tok] : List (Tok × ℕ) → Bool
  | [] => true
  | [_] => true
  | (t₁, _) :: (t₂, d₂) :: rest => t₁ != t₂ && adjB ((t₂, d₂) :: rest)
def AdjacentDistinctTok {Tok : Type u} [DecidableEq Tok] (xs : List (Tok × ℕ)) : Prop := adjB xs = true
instance {Tok : Type u} [DecidableEq Tok] (xs : List (Tok × ℕ)) : Decidable (AdjacentDistinctTok xs) := inferInstanceAs (Decidable (_ = true))
end BusyBeaver

open Nat BusyBeaver

namespace BusyBeaver.WordRunReduction

private def concatWords {Γ : Type _} : List (List Γ) → List Γ
  | [] => []
  | w :: ws => w ++ concatWords ws

private def expandFrameWords {Γ Tok : Type _} {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) : List (Tok × ℕ) → List (List Γ)
  | [] => []
  | (t, d) :: rest =>
      List.replicate (spec.stride t * d + spec.offset t) (spec.word t) ++
        expandFrameWords spec rest

private def takeWordsUpTo {Γ : Type _} : ℕ → List (List Γ) → List (List Γ)
  | 0, _ => []
  | _ + 1, [] => []
  | rem + 1, w :: ws =>
      if rem + 1 ≤ w.length then [w]
      else w :: takeWordsUpTo (rem + 1 - w.length) ws

private def wordConcatExact {Γ : Type _} (W : List (List Γ)) : ℕ → ℕ → List (List Γ)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | fuel + 1, n + 1 =>
      W.flatMap fun w =>
        if w.length ≤ n + 1 then
          (wordConcatExact W fuel (n + 1 - w.length)).map (w ++ ·)
        else []

private def scaledWeight {Γ : Type _} (a b M : ℕ) : List (List Γ) → ℕ
  | [] => 0
  | w :: ws => b ^ w.length * a ^ (M - w.length) + scaledWeight a b M ws

private def sumConcatLengths {Γ : Type _} (W : List (List Γ)) : ℕ → ℕ
  | 0 => 0
  | K + 1 => sumConcatLengths W K + (wordConcatExact W K K).length

private def allFinElems : (B : ℕ) → List (Fin B)
  | 0 => []
  | B + 1 => (0 : Fin (B + 1)) :: (allFinElems B).map Fin.succ

private def allFinWords (B : ℕ) : ℕ → List (List (Fin B))
  | 0 => [[]]
  | n + 1 => (allFinElems B).flatMap fun c => (allFinWords B n).map (c :: ·)

private def eraseFirst {α : Type _} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: bs => if b = a then bs else b :: eraseFirst a bs

private def findMissing {α : Type _} [DecidableEq α] (ys : List α) : List α → Option α
  | [] => none
  | x :: xs => if x ∈ ys then findMissing ys xs else some x

def pushRun {Tok : Type _} [DecidableEq Tok] (t : Tok) (k : ℕ) : List (Tok × ℕ) → List (Tok × ℕ)
  | [] => [(t, k)]
  | (t', d) :: rest => if t' = t then (t, d + k + 1) :: rest else (t, k) :: (t', d) :: rest

end BusyBeaver.WordRunReduction


open Nat BusyBeaver

namespace BusyBeaver.M_1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_HHH0RD

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

private inductive WordMode where
  | mB0
  | mER
  | mDR
  deriving DecidableEq, Repr

private inductive TokL where
  | L1
  | Z01
  | Z000
  | Z0011
  deriving DecidableEq, Repr

private inductive TokR where
  | R1
  | R01
  deriving DecidableEq, Repr

private def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .L1 => [1]
    | .Z01 => [0, 1]
    | .Z000 => [0, 0, 0]
    | .Z0011 => [0, 0, 1, 1]
  stride
    | .L1 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .R1 => [1]
    | .R01 => [0, 1]
  stride
    | .R1 => 1
    | .R01 => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private abbrev Sys := WordSysState WordMode TokL TokR 0 0

private abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

private def qMode : WordMode → Fin 6
  | .mB0 => 1
  | .mER => 4
  | .mDR => 3

private abbrev pushL1 (k : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .L1 k L

private abbrev pushR1 (k : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .R1 k R

private def bL0 (q : Fin 31) : Fin 31 :=
  match q.val with
  | 0 => 0 | 1 => 0 | 2 => 3 | 3 => 0 | 4 => 6 | 5 => 8 | 6 => 10 | 7 => 12 | 8 => 0 | 9 => 14
  | 10 => 10 | 11 => 17 | 12 => 0 | 13 => 18 | 14 => 20 | 15 => 21 | 16 => 23 | 17 => 0 | 18 => 0
  | 19 => 25 | 20 => 20 | 21 => 27 | 22 => 21 | 23 => 0 | 24 => 28 | 25 => 0 | 26 => 6 | 27 => 27
  | 28 => 0 | 29 => 12 | 30 => 0 | _ => 0

private def bL1 (q : Fin 31) : Fin 31 :=
  match q.val with
  | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 5 | 4 => 7 | 5 => 9 | 6 => 11 | 7 => 4 | 8 => 13 | 9 => 15
  | 10 => 16 | 11 => 9 | 12 => 5 | 13 => 19 | 14 => 11 | 15 => 22 | 16 => 4 | 17 => 13 | 18 => 24
  | 19 => 26 | 20 => 16 | 21 => 11 | 22 => 15 | 23 => 5 | 24 => 0 | 25 => 5 | 26 => 29 | 27 => 16
  | 28 => 30 | 29 => 26 | 30 => 0 | _ => 0

private def pZL (q : Fin 31) : Fin 31 := if q = 1 then 1 else bL0 q

private def bR0 (q : Fin 21) : Fin 21 :=
  match q.val with
  | 0 => 0 | 1 => 0 | 2 => 3 | 3 => 0 | 4 => 6 | 5 => 8 | 6 => 0 | 7 => 10 | 8 => 0 | 9 => 0
  | 10 => 0 | 11 => 14 | 12 => 15 | 13 => 17 | 14 => 0 | 15 => 0 | 16 => 0 | 17 => 0 | 18 => 0
  | 19 => 20 | 20 => 0 | _ => 0

private def bR1 (q : Fin 21) : Fin 21 :=
  match q.val with
  | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 5 | 4 => 7 | 5 => 9 | 6 => 5 | 7 => 11 | 8 => 5 | 9 => 12
  | 10 => 13 | 11 => 7 | 12 => 16 | 13 => 18 | 14 => 5 | 15 => 13 | 16 => 12 | 17 => 5 | 18 => 19
  | 19 => 16 | 20 => 13 | _ => 0

private def pZR (q : Fin 21) : Fin 21 := if q = 1 then 1 else bR0 q

private def iterB1L : ℕ → Fin 31 → Fin 31
  | 0, q => bL1 q
  | d + 1, q => bL1 (iterB1L d q)

private def dfaL : List (TokL × ℕ) → Fin 31
  | [] => 1
  | (.L1, d) :: rest => iterB1L d (dfaL rest)
  | (.Z01, _) :: rest => bL0 (bL1 (dfaL rest))
  | (.Z0011, _) :: rest => bL0 (bL0 (bL1 (bL1 (dfaL rest))))
  | (.Z000, _) :: rest => bL0 (bL0 (bL0 (dfaL rest)))

private def iterB1R : ℕ → Fin 21 → Fin 21
  | 0, q => bR1 q
  | d + 1, q => bR1 (iterB1R d q)

private def dfaR : List (TokR × ℕ) → Fin 21
  | [] => 1
  | (.R1, d) :: rest => iterB1R d (dfaR rest)
  | (.R01, _) :: rest => bR0 (bR1 (dfaR rest))

private def validTuple : WordMode → Fin 31 → Fin 21 → Bool
  | .mB0, ql, qr =>
      match ql.val, qr.val with
      | 1, 8 => true | 1, 9 => true | 1, 15 => true | 1, 16 => true | 1, 17 => true | 1, 18 => true
      | 1, 20 => true | 2, 3 => true | 2, 8 => true | 2, 9 => true | 2, 10 => true | 2, 14 => true
      | 2, 15 => true | 2, 16 => true | 2, 17 => true | 2, 18 => true | 2, 20 => true | 3, 4 => true
      | 3, 9 => true | 3, 16 => true | 3, 18 => true | 4, 8 => true | 4, 9 => true | 4, 10 => true
      | 4, 14 => true | 4, 15 => true | 4, 16 => true | 4, 17 => true | 4, 18 => true
      | 4, 20 => true | 5, 1 => true | 5, 3 => true | 5, 4 => true | 5, 6 => true | 5, 7 => true
      | 5, 8 => true | 5, 9 => true | 5, 10 => true | 5, 11 => true | 5, 14 => true | 5, 15 => true
      | 5, 16 => true | 5, 17 => true | 5, 18 => true | 5, 20 => true | 6, 4 => true | 6, 8 => true
      | 6, 9 => true | 6, 15 => true | 6, 16 => true | 6, 17 => true | 6, 18 => true | 6, 20 => true
      | 7, 3 => true | 7, 8 => true | 7, 9 => true | 7, 10 => true | 7, 14 => true | 7, 15 => true
      | 7, 16 => true | 7, 17 => true | 7, 18 => true | 7, 20 => true | 8, 4 => true | 8, 9 => true
      | 8, 16 => true | 8, 18 => true | 9, 1 => true | 9, 8 => true | 9, 9 => true | 9, 10 => true
      | 9, 14 => true | 9, 15 => true | 9, 16 => true | 9, 17 => true | 9, 18 => true
      | 9, 20 => true | 10, 8 => true | 10, 9 => true | 10, 15 => true | 10, 16 => true
      | 10, 17 => true | 10, 18 => true | 10, 20 => true | 11, 3 => true | 11, 4 => true
      | 11, 7 => true | 11, 8 => true | 11, 9 => true | 11, 10 => true | 11, 11 => true
      | 11, 14 => true | 11, 15 => true | 11, 16 => true | 11, 17 => true | 11, 18 => true
      | 11, 20 => true | 12, 4 => true | 12, 9 => true | 12, 16 => true | 12, 18 => true
      | 13, 1 => true | 13, 3 => true | 13, 4 => true | 13, 6 => true | 13, 7 => true
      | 13, 8 => true | 13, 9 => true | 13, 10 => true | 13, 11 => true | 13, 14 => true
      | 13, 15 => true | 13, 16 => true | 13, 17 => true | 13, 18 => true | 13, 20 => true
      | 14, 4 => true | 14, 8 => true | 14, 9 => true | 14, 15 => true | 14, 16 => true
      | 14, 17 => true | 14, 18 => true | 14, 20 => true | 15, 1 => true | 15, 2 => true
      | 15, 4 => true | 15, 7 => true | 15, 8 => true | 15, 9 => true | 15, 10 => true
      | 15, 11 => true | 15, 14 => true | 15, 15 => true | 15, 16 => true | 15, 17 => true
      | 15, 18 => true | 15, 20 => true | 16, 3 => true | 16, 8 => true | 16, 9 => true
      | 16, 10 => true | 16, 14 => true | 16, 15 => true | 16, 16 => true | 16, 17 => true
      | 16, 18 => true | 16, 20 => true | 17, 4 => true | 17, 9 => true | 17, 16 => true
      | 17, 18 => true | 19, 1 => true | 19, 3 => true | 19, 8 => true | 19, 9 => true
      | 19, 10 => true | 19, 14 => true | 19, 15 => true | 19, 16 => true | 19, 17 => true
      | 19, 18 => true | 19, 20 => true | 20, 8 => true | 20, 9 => true | 20, 15 => true
      | 20, 16 => true | 20, 17 => true | 20, 18 => true | 20, 20 => true | 21, 4 => true
      | 21, 8 => true | 21, 9 => true | 21, 15 => true | 21, 16 => true | 21, 17 => true
      | 21, 18 => true | 21, 20 => true | 22, 8 => true | 22, 9 => true | 22, 10 => true
      | 22, 14 => true | 22, 15 => true | 22, 16 => true | 22, 17 => true | 22, 18 => true
      | 22, 20 => true | 23, 4 => true | 23, 9 => true | 23, 16 => true | 23, 18 => true
      | 24, 3 => true | 24, 8 => true | 24, 10 => true | 24, 15 => true | 24, 17 => true
      | 24, 20 => true | 25, 4 => true | 25, 9 => true | 25, 16 => true | 25, 18 => true
      | 26, 1 => true | 26, 2 => true | 26, 4 => true | 26, 7 => true | 26, 8 => true
      | 26, 9 => true | 26, 10 => true | 26, 11 => true | 26, 14 => true | 26, 15 => true
      | 26, 16 => true | 26, 17 => true | 26, 18 => true | 26, 20 => true | 27, 8 => true
      | 27, 9 => true | 27, 15 => true | 27, 16 => true | 27, 17 => true | 27, 18 => true
      | 27, 20 => true | 29, 3 => true | 29, 8 => true | 29, 9 => true | 29, 10 => true
      | 29, 14 => true | 29, 15 => true | 29, 16 => true | 29, 17 => true | 29, 18 => true
      | 29, 20 => true | 30, 3 => true | 30, 8 => true | 30, 10 => true | 30, 15 => true
      | 30, 17 => true | 30, 20 => true | _, _ => false
  | .mER, ql, qr =>
      match ql.val, qr.val with
      | 1, 13 => true | 3, 13 => true | 6, 1 => true | 6, 2 => true | 6, 4 => true | 6, 5 => true
      | 6, 7 => true | 6, 11 => true | 6, 12 => true | 6, 13 => true | 6, 19 => true | 8, 13 => true
      | 10, 2 => true | 10, 4 => true | 10, 5 => true | 10, 7 => true | 10, 9 => true
      | 10, 11 => true | 10, 12 => true | 10, 13 => true | 10, 16 => true | 10, 18 => true
      | 10, 19 => true | 12, 13 => true | 14, 5 => true | 14, 12 => true | 14, 13 => true
      | 14, 19 => true | 17, 13 => true | 18, 13 => true | 20, 5 => true | 20, 9 => true
      | 20, 12 => true | 20, 13 => true | 20, 16 => true | 20, 18 => true | 20, 19 => true
      | 21, 1 => true | 21, 2 => true | 21, 4 => true | 21, 5 => true | 21, 7 => true
      | 21, 11 => true | 21, 12 => true | 21, 13 => true | 21, 19 => true | 23, 13 => true
      | 25, 13 => true | 27, 2 => true | 27, 4 => true | 27, 5 => true | 27, 7 => true
      | 27, 9 => true | 27, 11 => true | 27, 12 => true | 27, 13 => true | 27, 16 => true
      | 27, 18 => true | 27, 19 => true | _, _ => false
  | .mDR, ql, qr =>
      match ql.val, qr.val with
      | 3, 10 => true | 3, 15 => true | 3, 20 => true | 8, 10 => true | 8, 15 => true
      | 8, 20 => true | 17, 1 => true | 17, 3 => true | 17, 6 => true | 17, 8 => true
      | 17, 10 => true | 17, 14 => true | 17, 15 => true | 17, 17 => true | 17, 20 => true
      | 18, 10 => true | 18, 15 => true | 18, 20 => true | 23, 1 => true | 23, 3 => true
      | 23, 6 => true | 23, 8 => true | 23, 10 => true | 23, 14 => true | 23, 15 => true
      | 23, 17 => true | 23, 20 => true | 28, 10 => true | 28, 15 => true | 28, 20 => true
      | _, _ => false

private def ValidState (s : Sys) : Prop :=
  MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧
  validTuple s.mode (dfaL s.L) (dfaR s.R) = true

private def NotHeadL1 : List (TokL × ℕ) → Prop
  | (.L1, _) :: _ => False
  | _ => True

private def NotHeadR1 : List (TokR × ℕ) → Prop
  | (.R1, _) :: _ => False
  | _ => True

private def pushZeroL : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L1, 0) :: rest => (.Z01, 0) :: rest
  | (.L1, d + 1) :: rest => (.Z01, 0) :: (.L1, d) :: rest
  | (.Z01, _) :: (.L1, 0) :: r2 => (.Z0011, 0) :: r2
  | (.Z01, _) :: (.L1, d2 + 1) :: r2 => (.Z0011, 0) :: (.L1, d2) :: r2
  | (.Z01, _) :: rest => rest
  | (.Z0011, _) :: rest => (.Z000, 0) :: pushL1 1 rest
  | (.Z000, _) :: rest => (.Z000, 0) :: pushZeroL rest

private def pushZeroR : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R1, 0) :: rest => (.R01, 0) :: rest
  | (.R1, d + 1) :: rest => (.R01, 0) :: (.R1, d) :: rest
  | (.R01, _) :: rest => rest

private def peel0L : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.Z01, _) :: rest => pushL1 0 rest
  | (.Z0011, _) :: rest => (.Z01, 0) :: pushL1 0 rest
  | (.Z000, _) :: (.L1, 1) :: r2 => (.Z0011, 0) :: r2
  | (.Z000, _) :: (.L1, d2 + 2) :: r2 => (.Z0011, 0) :: (.L1, d2) :: r2
  | (.Z000, _) :: rest => (.Z000, 0) :: peel0L rest
  | (.L1, _) :: rest => rest

private def validMB1 (ql : Fin 31) (qr : Fin 21) : Bool :=
  match ql.val, qr.val with
  | 1, 8 => true | 1, 15 => true | 1, 17 => true | 1, 18 => true | 1, 20 => true | 2, 8 => true
  | 2, 15 => true | 2, 17 => true | 2, 18 => true | 2, 20 => true | 3, 3 => true | 3, 8 => true
  | 3, 15 => true | 3, 17 => true | 3, 20 => true | 4, 2 => true | 4, 4 => true | 4, 7 => true
  | 4, 8 => true | 4, 9 => true | 4, 11 => true | 4, 15 => true | 4, 16 => true | 4, 17 => true
  | 4, 18 => true | 4, 20 => true | 5, 3 => true | 5, 6 => true | 5, 8 => true | 5, 10 => true
  | 5, 14 => true | 5, 15 => true | 5, 17 => true | 5, 18 => true | 5, 20 => true | 6, 3 => true
  | 6, 4 => true | 6, 7 => true | 6, 8 => true | 6, 9 => true | 6, 11 => true | 6, 12 => true
  | 6, 15 => true | 6, 16 => true | 6, 17 => true | 6, 18 => true | 6, 19 => true | 6, 20 => true
  | 7, 8 => true | 7, 15 => true | 7, 17 => true | 7, 18 => true | 7, 20 => true | 8, 3 => true
  | 8, 8 => true | 8, 15 => true | 8, 17 => true | 8, 20 => true | 9, 8 => true | 9, 9 => true
  | 9, 15 => true | 9, 16 => true | 9, 17 => true | 9, 18 => true | 9, 20 => true | 10, 4 => true
  | 10, 7 => true | 10, 8 => true | 10, 9 => true | 10, 11 => true | 10, 12 => true | 10, 15 => true
  | 10, 16 => true | 10, 17 => true | 10, 18 => true | 10, 19 => true | 10, 20 => true
  | 11, 3 => true | 11, 6 => true | 11, 8 => true | 11, 10 => true | 11, 14 => true | 11, 15 => true
  | 11, 17 => true | 11, 18 => true | 11, 20 => true | 12, 3 => true | 12, 8 => true
  | 12, 15 => true | 12, 17 => true | 12, 20 => true | 13, 3 => true | 13, 6 => true | 13, 8 => true
  | 13, 10 => true | 13, 14 => true | 13, 15 => true | 13, 17 => true | 13, 18 => true
  | 13, 20 => true | 14, 3 => true | 14, 8 => true | 14, 9 => true | 14, 12 => true | 14, 15 => true
  | 14, 16 => true | 14, 17 => true | 14, 18 => true | 14, 19 => true | 14, 20 => true
  | 15, 1 => true | 15, 2 => true | 15, 3 => true | 15, 4 => true | 15, 6 => true | 15, 7 => true
  | 15, 8 => true | 15, 9 => true | 15, 10 => true | 15, 11 => true | 15, 14 => true
  | 15, 15 => true | 15, 16 => true | 15, 17 => true | 15, 18 => true | 15, 20 => true
  | 16, 8 => true | 16, 15 => true | 16, 17 => true | 16, 18 => true | 16, 20 => true
  | 17, 3 => true | 17, 8 => true | 17, 15 => true | 17, 17 => true | 17, 20 => true | 19, 8 => true
  | 19, 15 => true | 19, 17 => true | 19, 18 => true | 19, 20 => true | 20, 8 => true
  | 20, 9 => true | 20, 12 => true | 20, 15 => true | 20, 16 => true | 20, 17 => true
  | 20, 18 => true | 20, 19 => true | 20, 20 => true | 21, 3 => true | 21, 4 => true | 21, 7 => true
  | 21, 8 => true | 21, 9 => true | 21, 11 => true | 21, 12 => true | 21, 15 => true
  | 21, 16 => true | 21, 17 => true | 21, 18 => true | 21, 19 => true | 21, 20 => true
  | 22, 2 => true | 22, 4 => true | 22, 7 => true | 22, 8 => true | 22, 9 => true | 22, 11 => true
  | 22, 15 => true | 22, 16 => true | 22, 17 => true | 22, 18 => true | 22, 20 => true
  | 23, 3 => true | 23, 8 => true | 23, 15 => true | 23, 17 => true | 23, 20 => true | 25, 3 => true
  | 25, 8 => true | 25, 15 => true | 25, 17 => true | 25, 20 => true | 26, 1 => true | 26, 2 => true
  | 26, 3 => true | 26, 4 => true | 26, 6 => true | 26, 7 => true | 26, 8 => true | 26, 9 => true
  | 26, 10 => true | 26, 11 => true | 26, 14 => true | 26, 15 => true | 26, 16 => true
  | 26, 17 => true | 26, 18 => true | 26, 20 => true | 27, 4 => true | 27, 7 => true | 27, 8 => true
  | 27, 9 => true | 27, 11 => true | 27, 12 => true | 27, 15 => true | 27, 16 => true
  | 27, 17 => true | 27, 18 => true | 27, 19 => true | 27, 20 => true | 29, 8 => true
  | 29, 15 => true | 29, 17 => true | 29, 18 => true | 29, 20 => true | _, _ => false

private def validMD0 (ql : Fin 31) (qr : Fin 21) : Bool :=
  match ql.val, qr.val with
  | 1, 4 => true | 1, 9 => true | 1, 11 => true | 1, 16 => true | 1, 18 => true | 1, 20 => true
  | 2, 6 => true | 2, 9 => true | 2, 10 => true | 2, 11 => true | 2, 14 => true | 2, 15 => true
  | 2, 16 => true | 2, 18 => true | 2, 20 => true | 3, 1 => true | 3, 2 => true | 3, 3 => true
  | 3, 4 => true | 3, 6 => true | 3, 7 => true | 3, 8 => true | 3, 9 => true | 3, 10 => true
  | 3, 11 => true | 3, 14 => true | 3, 15 => true | 3, 16 => true | 3, 17 => true | 3, 18 => true
  | 3, 20 => true | 4, 4 => true | 4, 9 => true | 4, 11 => true | 4, 16 => true | 4, 18 => true
  | 4, 20 => true | 5, 2 => true | 5, 6 => true | 5, 9 => true | 5, 10 => true | 5, 11 => true
  | 5, 14 => true | 5, 15 => true | 5, 16 => true | 5, 18 => true | 5, 20 => true | 6, 1 => true
  | 6, 3 => true | 6, 4 => true | 6, 6 => true | 6, 8 => true | 6, 9 => true | 6, 10 => true
  | 6, 11 => true | 6, 14 => true | 6, 15 => true | 6, 16 => true | 6, 17 => true | 6, 18 => true
  | 6, 20 => true | 7, 6 => true | 7, 9 => true | 7, 10 => true | 7, 11 => true | 7, 14 => true
  | 7, 15 => true | 7, 16 => true | 7, 18 => true | 7, 20 => true | 8, 1 => true | 8, 2 => true
  | 8, 3 => true | 8, 4 => true | 8, 6 => true | 8, 7 => true | 8, 8 => true | 8, 9 => true
  | 8, 10 => true | 8, 11 => true | 8, 14 => true | 8, 15 => true | 8, 16 => true | 8, 17 => true
  | 8, 18 => true | 8, 20 => true | 9, 1 => true | 9, 2 => true | 9, 3 => true | 9, 6 => true
  | 9, 8 => true | 9, 9 => true | 9, 10 => true | 9, 11 => true | 9, 14 => true | 9, 15 => true
  | 9, 16 => true | 9, 17 => true | 9, 18 => true | 9, 20 => true | 10, 4 => true | 10, 9 => true
  | 10, 11 => true | 10, 16 => true | 10, 18 => true | 10, 20 => true | 11, 2 => true
  | 11, 6 => true | 11, 9 => true | 11, 10 => true | 11, 11 => true | 11, 14 => true
  | 11, 15 => true | 11, 16 => true | 11, 18 => true | 11, 20 => true | 12, 1 => true
  | 12, 2 => true | 12, 3 => true | 12, 4 => true | 12, 6 => true | 12, 7 => true | 12, 8 => true
  | 12, 9 => true | 12, 10 => true | 12, 11 => true | 12, 14 => true | 12, 15 => true
  | 12, 16 => true | 12, 17 => true | 12, 18 => true | 12, 20 => true | 13, 2 => true
  | 13, 4 => true | 13, 9 => true | 13, 11 => true | 13, 16 => true | 13, 18 => true
  | 13, 20 => true | 14, 1 => true | 14, 3 => true | 14, 4 => true | 14, 6 => true | 14, 8 => true
  | 14, 9 => true | 14, 10 => true | 14, 11 => true | 14, 14 => true | 14, 15 => true
  | 14, 16 => true | 14, 17 => true | 14, 18 => true | 14, 20 => true | 15, 6 => true
  | 15, 9 => true | 15, 10 => true | 15, 11 => true | 15, 14 => true | 15, 15 => true
  | 15, 16 => true | 15, 18 => true | 15, 20 => true | 16, 6 => true | 16, 9 => true
  | 16, 10 => true | 16, 11 => true | 16, 14 => true | 16, 15 => true | 16, 16 => true
  | 16, 18 => true | 16, 20 => true | 17, 1 => true | 17, 2 => true | 17, 3 => true | 17, 4 => true
  | 17, 6 => true | 17, 7 => true | 17, 8 => true | 17, 9 => true | 17, 10 => true | 17, 11 => true
  | 17, 14 => true | 17, 15 => true | 17, 16 => true | 17, 17 => true | 17, 18 => true
  | 17, 20 => true | 18, 4 => true | 18, 9 => true | 18, 11 => true | 18, 16 => true
  | 18, 18 => true | 19, 1 => true | 19, 2 => true | 19, 3 => true | 19, 6 => true | 19, 8 => true
  | 19, 9 => true | 19, 10 => true | 19, 11 => true | 19, 14 => true | 19, 15 => true
  | 19, 16 => true | 19, 17 => true | 19, 18 => true | 19, 20 => true | 20, 4 => true
  | 20, 9 => true | 20, 11 => true | 20, 16 => true | 20, 18 => true | 20, 20 => true
  | 21, 1 => true | 21, 3 => true | 21, 4 => true | 21, 6 => true | 21, 8 => true | 21, 9 => true
  | 21, 10 => true | 21, 11 => true | 21, 14 => true | 21, 15 => true | 21, 16 => true
  | 21, 17 => true | 21, 18 => true | 21, 20 => true | 22, 1 => true | 22, 2 => true | 22, 3 => true
  | 22, 6 => true | 22, 8 => true | 22, 9 => true | 22, 10 => true | 22, 11 => true | 22, 14 => true
  | 22, 15 => true | 22, 16 => true | 22, 17 => true | 22, 18 => true | 22, 20 => true
  | 23, 1 => true | 23, 2 => true | 23, 3 => true | 23, 4 => true | 23, 6 => true | 23, 7 => true
  | 23, 8 => true | 23, 9 => true | 23, 10 => true | 23, 11 => true | 23, 14 => true
  | 23, 15 => true | 23, 16 => true | 23, 17 => true | 23, 18 => true | 23, 20 => true
  | 25, 1 => true | 25, 2 => true | 25, 3 => true | 25, 4 => true | 25, 6 => true | 25, 7 => true
  | 25, 8 => true | 25, 9 => true | 25, 10 => true | 25, 11 => true | 25, 14 => true
  | 25, 15 => true | 25, 16 => true | 25, 17 => true | 25, 18 => true | 25, 20 => true
  | 26, 4 => true | 26, 9 => true | 26, 11 => true | 26, 16 => true | 26, 18 => true
  | 26, 20 => true | 27, 4 => true | 27, 9 => true | 27, 11 => true | 27, 16 => true
  | 27, 18 => true | 27, 20 => true | 28, 4 => true | 28, 9 => true | 28, 11 => true
  | 28, 16 => true | 28, 18 => true | 29, 1 => true | 29, 2 => true | 29, 3 => true | 29, 6 => true
  | 29, 8 => true | 29, 9 => true | 29, 10 => true | 29, 11 => true | 29, 14 => true
  | 29, 15 => true | 29, 16 => true | 29, 17 => true | 29, 18 => true | 29, 20 => true
  | _, _ => false

private def finishMB1 (L : List (TokL × ℕ)) : List (TokR × ℕ) → Sys
  | [] => mkSys .mB0 L [(.R1, 0)]
  | (.R1, 0) :: rest => mkSys .mER (pushZeroL L) rest
  | (.R1, d + 1) :: rest => mkSys .mER (pushZeroL L) ((.R1, d) :: rest)
  | (.R01, _) :: rest => mkSys .mB0 L (pushR1 1 rest)

private def finishMD0 (L : List (TokL × ℕ)) : List (TokR × ℕ) → Sys
  | [] => mkSys .mB0 (pushL1 2 L) []
  | (.R1, 0) :: rest => mkSys .mB0 (pushL1 0 L) (pushZeroR rest)
  | (.R1, d + 1) :: rest => mkSys .mB0 (pushL1 0 L) (pushZeroR ((.R1, d) :: rest))
  | (.R01, _) :: rest => finishMB1 (pushL1 2 L) rest

private def Starts00 : List (TokL × ℕ) → Prop
  | (.Z0011, _) :: _ => True
  | (.Z000, _) :: _ => True
  | _ => False

private def sweepERR1 : ℕ → List (TokL × ℕ) → List (TokR × ℕ) → Sys
  | 0, L, r_rest => mkSys .mDR ((.Z01, 0) :: L) r_rest
  | d + 1, L, r_rest => sweepERR1 d (pushZeroL L) r_rest

private def sweepB0L1 : ℕ → List (TokL × ℕ) → List (TokR × ℕ) → Sys
  | 0, rest, R => mkSys .mB0 (peel0L rest) ((.R01, 0) :: R)
  | 1, rest, R => mkSys .mB0 rest (pushR1 1 R)
  | d + 2, rest, R => sweepB0L1 d rest (pushR1 1 R)

private def stepZ01_00 (X : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  mkSys .mB0 (peel0L (peel0L X)) ((.R1, 1) :: (.R01, 0) :: R)

private def step00 (X : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  finishMB1 (pushL1 1 (peel0L (peel0L X))) R

private def isHaltSys (s : Sys) : Bool :=
  match s.mode, s.R with
  | .mER, [] => true
  | .mER, (.R01, _) :: _ => true
  | _, _ => false

private def step1 (s : Sys) : Sys :=
  match s.mode with
  | .mDR =>
      match s.R with
      | [] => mkSys .mB0 (pushL1 1 s.L) []
      | (.R01, _) :: rest => finishMD0 s.L rest
      | (.R1, _) :: _ => s
  | .mER =>
      match s.R with
      | (.R1, d) :: rest => sweepERR1 d s.L rest
      | _ => s
  | .mB0 =>
      match s.L with
      | [] => finishMB1 [(.L1, 1)] s.R
      | (.L1, d) :: rest => sweepB0L1 d rest s.R
      | (.Z01, _) :: [] => mkSys .mB0 [] ((.R1, 1) :: (.R01, 0) :: s.R)
      | (.Z01, _) :: (.L1, 0) :: r2 => finishMD0 ((.Z01, 0) :: r2) s.R
      | (.Z01, _) :: (.L1, d2 + 1) :: r2 => finishMD0 ((.Z01, 0) :: (.L1, d2) :: r2) s.R
      | (.Z01, _) :: (.Z01, _) :: r2 => finishMB1 r2 ((.R1, 1) :: (.R01, 0) :: s.R)
      | (.Z01, _) :: (.Z0011, d2) :: r2 => stepZ01_00 ((.Z0011, d2) :: r2) s.R
      | (.Z01, _) :: (.Z000, d2) :: r2 => stepZ01_00 ((.Z000, d2) :: r2) s.R
      | (.Z0011, d1) :: rest => step00 ((.Z0011, d1) :: rest) s.R
      | (.Z000, d1) :: rest => step00 ((.Z000, d1) :: rest) s.R

private def popsTopB {Tok : Type _} [DecidableEq Tok] (xs xs' : List (Tok × ℕ)) : Bool :=
  match xs with
  | [] => false
  | _ :: rest => decide (rest = xs')

private def isBigPop (s : Sys) : Bool :=
  let ns := step1 s
  (popsTopB s.L ns.L && decide (18 ≤ topFrameBitLen specL s.L)) ||
  (popsTopB s.R ns.R && decide (18 ≤ topFrameBitLen specR s.R))

private def stepLoop : Sys → ℕ → Sys
  | cur, 0 => cur
  | cur, fuel + 1 =>
      if isHaltSys cur || isBigPop cur then cur
      else stepLoop (step1 cur) fuel

private def stepMacro (s : Sys) : Option Sys :=
  if isHaltSys s then none
  else
    let s₁ := step1 s
    if decide (2 < topFrameBitLen specL s.L) ||
       decide (2 < topFrameBitLen specR s.R) ||
       decide (totalSystemBitLen specL specR s < 40) ||
       isBigPop s then
      some s₁
    else
      some (stepLoop s₁ 96)

private def s_depth (D : ℕ) : Sys :=
  mkSys .mB0 (List.replicate D (.Z000, 0) ++ [(.Z0011, 0)]) [(.R1, 1), (.R01, 0)]

private def s_fam (d : ℕ) : Sys := mkSys .mER [(.Z01, 0), (.L1, 0)] [(.R1, 2 * d)]

private def s₀ : Sys := mkSys .mER [(.Z01, 0), (.L1, 0)] [(.R1, 2)]

private def iterVal (k : ℕ) (s : Sys) : Sys := (iterWordMacro stepMacro k s).getD s

private def s20 : Sys := mkSys .mB0 [(.L1, 0), (.Z000, 0), (.Z0011, 0)] [(.R01, 0), (.R01, 0),
    (.R1, 3)]

private def s40 : Sys := mkSys .mER [(.Z01, 0), (.L1, 0)] [(.R1, 4), (.R01, 0), (.R01, 0),
    (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s60 : Sys := mkSys .mB0 [(.Z0011, 0), (.L1, 0), (.Z01, 0), (.Z000, 0), (.Z000, 0),
    (.Z01, 0), (.L1, 0)] [(.R01, 0), (.R01, 0), (.R1, 5)]

private def s80 : Sys := mkSys .mB0 [(.L1, 4), (.Z01, 0), (.Z000, 0), (.Z0011, 0),
    (.L1, 1)] [(.R1, 1), (.R01, 0), (.R01, 0), (.R1, 3)]

private def s100 : Sys := mkSys .mB0 [(.Z01, 0), (.L1, 1), (.Z01, 0), (.Z000, 0), (.L1, 2),
    (.Z01, 0), (.Z000, 0), (.Z000, 0), (.Z000, 0), (.L1, 1)] [(.R1, 1), (.R01, 0), (.R1, 1)]

private def s110 : Sys := mkSys .mDR [(.Z01, 0), (.Z01, 0), (.L1, 0), (.Z000, 0),
    (.Z0011, 0)] [(.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R1, 1)]

private def s130 : Sys := mkSys .mB0 [(.L1, 1), (.Z01, 0), (.L1, 0)] [(.R01, 0), (.R01, 0),
    (.R1, 5), (.R01, 0), (.R1, 5), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s150 : Sys := mkSys .mB0 [(.Z0011, 0)] [(.R1, 3), (.R01, 0), (.R01, 0), (.R1, 1),
    (.R01, 0), (.R1, 5), (.R01, 0), (.R1, 5), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s170 : Sys := mkSys .mB0 [(.Z000, 0), (.Z01, 0), (.L1, 0)] [(.R1, 3), (.R01, 0),
    (.R1, 7), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R1, 1)]

private def s178 : Sys := mkSys .mDR [(.Z01, 0), (.Z000, 0), (.L1, 3), (.Z000, 0), (.Z000, 0),
    (.L1, 1)] [(.R01, 0), (.R1, 7), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 3), (.R01, 0),
      (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 5), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s198 : Sys := mkSys .mB0 [(.L1, 1), (.Z000, 0), (.Z01, 0), (.L1, 0),
    (.Z0011, 0)] [(.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0),
      (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s218 : Sys := mkSys .mDR [(.Z01, 0), (.Z000, 0), (.Z000, 0), (.Z01, 0), (.L1, 4),
    (.Z0011, 0)] [(.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s238 : Sys := mkSys .mB0 [(.Z000, 0), (.Z000, 0), (.L1, 1), (.Z0011, 0),
    (.L1, 1)] [(.R1, 5), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 3),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s248 : Sys := mkSys .mB0 [(.L1, 17)] [(.R1, 1), (.R01, 0), (.R1, 1), (.R01, 0),
    (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s250 : Sys := mkSys .mER [(.Z01, 0), (.L1, 0)] [(.R1, 18), (.R01, 0), (.R1, 1),
    (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s270 : Sys := mkSys .mB0 [(.L1, 3), (.Z000, 0), (.Z000, 0), (.Z000, 0), (.Z000, 0),
    (.L1, 3)] [(.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s290 : Sys := mkSys .mER [(.Z01, 0), (.L1, 6)] [(.R1, 12), (.R01, 0), (.R1, 1),
    (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 1),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s310 : Sys := mkSys .mER [(.Z01, 0), (.L1, 2), (.Z000, 0), (.Z01, 0), (.L1, 0),
    (.Z0011, 0), (.Z000, 0), (.Z01, 0), (.L1, 0)] [(.R1, 2), (.R01, 0), (.R01, 0), (.R1, 1),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 3), (.R01, 0),
        (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
            (.R01, 0), (.R01, 0), (.R1, 1)]

private def s330 : Sys := mkSys .mDR [(.Z01, 0), (.Z000, 0), (.Z000, 0), (.Z000, 0), (.Z0011, 0),
    (.L1, 1), (.Z0011, 0), (.Z0011, 0)] [(.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
        (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
            (.R01, 0), (.R01, 0), (.R1, 1)]

private def s350 : Sys := mkSys .mB0 [(.L1, 5), (.Z0011, 0), (.Z000, 0), (.Z000, 0), (.Z0011, 0),
    (.L1, 1)] [(.R1, 1), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
      (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s370 : Sys := mkSys .mER [(.Z01, 0), (.L1, 0), (.Z000, 0), (.Z000, 0), (.Z000, 0),
    (.Z01, 0), (.L1, 4)] [(.R1, 4), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 1), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
            (.R1, 1)]

private def s390 : Sys := mkSys .mB0 [(.L1, 0), (.Z01, 0), (.L1, 1), (.Z01, 0), (.Z000, 0),
    (.L1, 3), (.Z0011, 0), (.Z0011, 0), (.L1, 7)] [(.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
      (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
            (.R1, 1)]

private def s410 : Sys := mkSys .mB0 [(.L1, 1), (.Z0011, 0), (.L1, 5), (.Z0011, 0), (.Z000, 0),
    (.Z000, 0), (.L1, 1)] [(.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
            (.R1, 1)]

private def s430 : Sys := mkSys .mB0 [(.L1, 0), (.Z000, 0), (.Z000, 0), (.Z000, 0), (.L1, 1),
    (.Z000, 0), (.Z01, 0), (.L1, 2), (.Z000, 0), (.Z01, 0), (.L1, 0)] [(.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
            (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s450 : Sys := mkSys .mER [(.Z01, 0), (.L1, 0), (.Z000, 0), (.Z01, 0), (.L1, 0),
    (.Z000, 0), (.Z01, 0), (.L1, 0), (.Z0011, 0)] [(.R1, 6), (.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
            (.R01, 0), (.R01, 0), (.R1, 1)]

private def s470 : Sys := mkSys .mB0 [(.L1, 0), (.Z01, 0), (.Z000, 0), (.Z0011, 0), (.Z0011, 0),
    (.L1, 1), (.Z000, 0), (.Z01, 0), (.L1, 2), (.Z0011, 0)] [(.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 3),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
            (.R1, 1)]

private def s490 : Sys := mkSys .mDR [(.Z01, 0), (.Z000, 0), (.Z000, 0), (.Z000, 0), (.Z000, 0),
    (.Z000, 0), (.Z000, 0), (.Z000, 0), (.L1, 3)] [(.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
            (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s510 : Sys := mkSys .mB0 [(.Z000, 0), (.Z000, 0), (.Z000, 0), (.Z000, 0), (.L1, 1),
    (.Z0011, 0), (.L1, 1)] [(.R1, 5), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
        (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
            (.R01, 0), (.R1, 1)]

private def s530 : Sys := mkSys .mDR [(.Z01, 0), (.Z000, 0), (.Z000, 0), (.Z01, 0), (.L1, 0),
    (.Z0011, 0), (.Z0011, 0), (.L1, 1), (.Z0011, 0), (.L1, 1)] [(.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1),
        (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
            (.R1, 1)]

private def s550 : Sys := mkSys .mB0 [(.L1, 0), (.Z01, 0), (.L1, 1), (.Z01, 0), (.Z000, 0),
    (.L1, 7), (.Z0011, 0), (.Z000, 0), (.Z01, 0), (.L1, 4)] [(.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1), (.R01, 0),
        (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s570 : Sys := mkSys .mER [(.Z01, 0), (.L1, 2), (.Z000, 0), (.Z01, 0), (.L1, 0),
    (.Z0011, 0), (.L1, 5)] [(.R1, 4), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 3), (.R01, 0),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 1), (.R01, 0),
        (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s590 : Sys := mkSys .mB0 [(.Z0011, 0), (.Z000, 0), (.Z000, 0), (.Z000, 0), (.Z000, 0),
    (.Z0011, 0)] [(.R1, 7), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s610 : Sys := mkSys .mDR [(.Z01, 0), (.Z000, 0), (.Z0011, 0), (.Z000, 0), (.Z000, 0),
    (.Z000, 0), (.Z01, 0), (.L1, 0), (.Z000, 0), (.Z000, 0), (.L1, 1)] [(.R01, 0), (.R1, 3),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
            (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s630 : Sys := mkSys .mB0 [(.L1, 2), (.Z01, 0), (.Z000, 0), (.L1, 5), (.Z0011, 0),
    (.L1, 5), (.Z000, 0), (.Z000, 0), (.L1, 1)] [(.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 3),
        (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s650 : Sys := mkSys .mB0 [(.Z0011, 0), (.Z0011, 0), (.Z0011, 0), (.L1, 1), (.Z0011, 0),
    (.Z000, 0), (.Z01, 0), (.L1, 0)] [(.R1, 3), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 3),
        (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s670 : Sys := mkSys .mER [(.Z01, 0), (.L1, 0), (.Z0011, 0), (.Z0011, 0), (.L1, 3),
    (.Z000, 0), (.Z01, 0), (.L1, 0)] [(.R1, 6), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 3),
      (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
        (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s690 : Sys := mkSys .mDR [(.Z01, 0), (.Z000, 0), (.Z000, 0), (.Z01, 0), (.L1, 0),
    (.Z000, 0), (.Z01, 0), (.L1, 0), (.Z000, 0), (.Z000, 0), (.L1, 1),
      (.Z0011, 0)] [(.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0),
        (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
          (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
            (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s710 : Sys := mkSys .mB0 [(.Z0011, 0), (.Z000, 0), (.Z01, 0), (.L1, 0), (.Z0011, 0),
    (.Z0011, 0), (.Z0011, 0)] [(.R1, 5), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 3), (.R01, 0),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1),
        (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s730 : Sys := mkSys .mB0 [(.L1, 17), (.Z0011, 0), (.Z0011, 0)] [(.R1, 1), (.R01, 0),
    (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s750 : Sys := mkSys .mDR [(.Z01, 0), (.Z000, 0), (.L1, 3), (.Z0011, 0), (.Z0011, 0),
    (.L1, 1), (.Z0011, 0), (.L1, 1), (.Z0011, 0)] [(.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
            (.R01, 0), (.R1, 1)]

private def s770 : Sys := mkSys .mB0 [(.L1, 11), (.Z0011, 0), (.L1, 5), (.Z0011, 0)] [(.R1, 1),
    (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s790 : Sys := mkSys .mB0 [(.L1, 0), (.Z01, 0), (.Z01, 0), (.L1, 1), (.Z01, 0),
    (.Z01, 0), (.L1, 1), (.Z01, 0), (.Z000, 0), (.L1, 3), (.Z0011, 0), (.L1, 3), (.Z000, 0),
      (.Z000, 0), (.Z0011, 0), (.L1, 1)] [(.R01, 0), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
            (.R01, 0), (.R01, 0), (.R1, 1)]

private def s810 : Sys := mkSys .mDR [(.Z01, 0), (.Z000, 0), (.Z0011, 0), (.L1, 1), (.Z000, 0),
    (.Z01, 0), (.L1, 0), (.Z0011, 0), (.Z000, 0), (.Z01, 0), (.L1, 2)] [(.R01, 0), (.R1, 3),
      (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
            (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s830 : Sys := mkSys .mER [(.Z01, 0), (.L1, 2), (.Z000, 0), (.Z000, 0), (.Z0011, 0),
    (.Z0011, 0), (.L1, 1)] [(.R1, 6), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1),
      (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 3),
        (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
            (.R1, 1)]

private def s850 : Sys := mkSys .mB0 [(.L1, 3), (.Z0011, 0), (.L1, 1), (.Z000, 0), (.Z000, 0),
    (.L1, 3), (.Z0011, 0), (.L1, 1)] [(.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0),
        (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s870 : Sys := mkSys .mB0 [(.L1, 0), (.Z000, 0), (.L1, 5), (.Z0011, 0), (.L1, 7),
    (.Z0011, 0), (.L1, 1)] [(.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
            (.R01, 0), (.R1, 1)]

private def s890 : Sys := mkSys .mER [(.Z01, 0), (.L1, 2), (.Z0011, 0), (.Z0011, 0), (.L1, 1),
    (.Z000, 0), (.Z01, 0), (.L1, 4)] [(.R1, 2), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0),
        (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
            (.R01, 0), (.R01, 0), (.R1, 1)]

private def s910 : Sys := mkSys .mB0 [(.L1, 2), (.Z01, 0), (.Z01, 0), (.L1, 1), (.Z01, 0),
    (.Z000, 0), (.L1, 3), (.Z000, 0), (.Z01, 0), (.L1, 0), (.Z0011, 0), (.L1, 1), (.Z0011, 0),
      (.L1, 3)] [(.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1),
        (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
            (.R1, 1)]

private def s930 : Sys := mkSys .mER [(.Z01, 0), (.L1, 2), (.Z000, 0), (.Z01, 0), (.L1, 0),
    (.Z0011, 0), (.Z0011, 0), (.L1, 5)] [(.R1, 2), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1),
        (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
            (.R1, 1)]

private def s950 : Sys := mkSys .mB0 [(.L1, 1), (.Z000, 0), (.Z000, 0), (.Z0011, 0), (.L1, 1),
    (.Z0011, 0), (.L1, 7)] [(.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0),
          (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
            (.R01, 0), (.R1, 1)]

private def s962 : Sys := mkSys .mB0 [(.L1, 25)] [(.R1, 1), (.R01, 0), (.R1, 1), (.R01, 0),
    (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
        (.R1, 3), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private def s964 : Sys := mkSys .mER [(.Z01, 0), (.L1, 0)] [(.R1, 26), (.R01, 0), (.R1, 1),
    (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
        (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

end BusyBeaver.M_1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_HHH0RD

