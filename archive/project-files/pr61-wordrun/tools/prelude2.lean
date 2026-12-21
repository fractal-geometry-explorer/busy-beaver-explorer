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

