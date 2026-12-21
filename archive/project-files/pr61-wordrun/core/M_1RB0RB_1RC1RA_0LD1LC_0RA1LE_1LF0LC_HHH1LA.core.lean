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

namespace BusyBeaver.M_1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_HHH1LA

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

private inductive WordMode where
  | AR
  | BR
  | CL
  | SweepL
  deriving DecidableEq, Repr

private inductive TokL where
  | L1
  | L01
  | L6
  deriving DecidableEq, Repr

private inductive TokR where
  | R1
  | R01
  | R6
  deriving DecidableEq, Repr

private def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .L1 => [1]
    | .L01 => [0, 1]
    | .L6 => [0, 1, 1, 1, 1, 1]
  stride
    | .L6 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .R1 => [1]
    | .R01 => [0, 1]
    | .R6 => [1, 0, 1, 0, 1, 1]
  stride
    | .R6 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private abbrev Sys := WordSysState WordMode TokL TokR 0 0

private abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

private def qMode : WordMode → Fin 6
  | .AR => 0
  | .BR => 1
  | .CL => 2
  | .SweepL => 2

private def ValidL : Bool → List (TokL × ℕ) → Prop
  | _, [] => True
  | b, (.L1, _) :: rest => ValidL (!b) rest
  | false, (.L01, _) :: rest => ValidL false rest
  | false, (.L6, _) :: rest => ValidL false rest
  | true, _ :: _ => False

private def NonEmptyNotR01 : List (TokR × ℕ) → Prop
  | [] => False
  | (.R01, _) :: _ => False
  | _ :: _ => True

private def ValidMode (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Prop :=
  match m with
  | .AR => ValidL false L
  | .BR => ValidL false L
  | .CL => ValidL true L ∨ (ValidL false L ∧ NonEmptyNotR01 R)
  | .SweepL => ValidL false L ∨ ValidL true L

private def ValidState (s : Sys) : Prop :=
  MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧ ValidMode s.mode s.L s.R

private abbrev pushL6 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .L6 n L

private abbrev pushR6 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .R6 n R

private def peelL6 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L6, d) :: rest

private def peelR6 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.R6, d) :: rest

private def prependZeroR : List (TokR × ℕ) → Option (List (TokR × ℕ))
  | (.R1, _) :: rr => some ((.R01, 0) :: rr)
  | (.R6, d) :: rr =>
      some ((.R01, 0) :: (.R01, 0) :: (.R01, 0) :: (.R1, 0) :: peelR6 d rr)
  | _ => none

private def stepEL (L : List (TokL × ℕ)) (R₀ : List (TokR × ℕ)) : Option Sys :=
  match L with
  | [] => none
  | (.L1, _) :: lr => some (mkSys .CL lr ((.R01, 0) :: R₀))
  | (.L01, _) :: lr =>
      let rr := (.R1, 0) :: (.R1, 0) :: (.R1, 0) :: R₀
      match lr with
      | [] => some (mkSys .BR [(.L1, 0)] rr)
      | (.L1, _) :: [] => some (mkSys .BR [] rr)
      | (.L1, _) :: (.L1, _) :: lr₃ => some (mkSys .BR ((.L01, 0) :: lr₃) rr)
      | (.L1, _) :: _ => none
      | (.L01, _) :: lr₂ => some (mkSys .BR ((.L1, 0) :: (.L1, 0) :: lr₂) rr)
      | (.L6, d₂) :: lr₂ =>
          some (mkSys .BR ((.L1, 0) :: (.L1, 0) :: (.L1, 0) :: (.L1, 0) ::
            (.L1, 0) :: (.L1, 0) :: peelL6 d₂ lr₂) rr)
  | (.L6, d) :: lr =>
      some (mkSys .BR ((.L01, 0) :: (.L1, 0) :: (.L1, 0) :: peelL6 d lr)
        ((.R1, 0) :: (.R1, 0) :: (.R1, 0) :: R₀))

private def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .AR =>
      match s.R with
      | [] => some (mkSys .BR ((.L1, 0) :: (.L1, 0) :: s.L) [])
      | (.R1, _) :: rr => some (mkSys .BR ((.L01, 0) :: s.L) rr)
      | (.R01, _) :: rr => some (mkSys .AR ((.L1, 0) :: (.L1, 0) :: s.L) rr)
      | (.R6, d) :: rr =>
          some (mkSys .CL ((.L1, 0) :: (.L01, 0) :: s.L)
            ((.R1, 0) :: (.R01, 0) :: (.R1, 0) :: peelR6 d rr))
  | .BR =>
      match s.R with
      | [] => stepEL s.L []
      | (.R1, _) :: rr => some (mkSys .AR s.L rr)
      | (.R01, _) :: rr => some (mkSys .CL ((.L1, 0) :: s.L) ((.R1, 0) :: rr))
      | (.R6, d) :: rr => some (mkSys .BR (pushL6 d s.L) rr)
  | .CL =>
      match s.L with
      | [] => some (mkSys .BR [(.L1, 0)] s.R)
      | (.L1, _) :: lr =>
          match s.R with
          | (.R1, _) :: rr => some (mkSys .SweepL lr rr)
          | _ => some (mkSys .CL lr ((.R1, 0) :: s.R))
      | (.L01, _) :: lr =>
          match prependZeroR s.R with
          | some p => stepEL lr p
          | none => none
      | (.L6, d) :: lr =>
          match prependZeroR s.R with
          | some p =>
              some (mkSys .CL ((.L1, 0) :: (.L1, 0) :: (.L1, 0) :: peelL6 d lr) ((.R01, 0) :: p))
          | none => none
  | .SweepL =>
      match s.L with
      | [] => some (mkSys .BR [(.L1, 0)] ((.R1, 0) :: (.R1, 0) :: s.R))
      | (.L1, _) :: lr => some (mkSys .SweepL lr ((.R1, 0) :: s.R))
      | (.L01, _) :: lr =>
          match lr with
          | (.L1, _) :: (.L1, _) :: lr₂ => some (mkSys .CL lr₂ (pushR6 0 s.R))
          | _ => stepEL lr ((.R01, 0) :: (.R1, 0) :: s.R)
      | (.L6, d) :: lr => some (mkSys .SweepL lr (pushR6 d s.R))

private def s₀ : Sys := mkSys .BR [(.L1, 0)] []

private def iterVal (k : ℕ) (s : Sys) : Sys := (iterWordMacro stepMacro k s).getD s

private def s64 : Sys := mkSys .CL [(.L01, 0), (.L01, 0), (.L01, 0), (.L1, 0)] [(.R6, 0), (.R1, 0),
    (.R01, 0)]

private def s140 : Sys := mkSys .CL [] [(.R01, 0), (.R01, 0), (.R1, 0), (.R1, 0), (.R1, 0),
    (.R1, 0), (.R1, 0), (.R1, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 0), (.R1, 0),
      (.R1, 0), (.R01, 0)]

private def s217 : Sys := mkSys .CL [(.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0), (.L1, 0),
    (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0),
      (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0),
        (.L1, 0)] [(.R01, 0)]

private def s263 : Sys := mkSys .BR [(.L6, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0),
    (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0),
      (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0)] [(.R1, 0), (.R01, 0)]

private def s330 : Sys := mkSys .CL [(.L1, 0), (.L1, 0), (.L6, 1), (.L01, 0), (.L01, 0), (.L1, 0),
    (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0),
      (.L01, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0),
        (.L1, 0)] [(.R1, 0), (.R01, 0)]

private def s379 : Sys := mkSys .BR [(.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0),
    (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0),
      (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0)] [(.R6, 2), (.R1, 0), (.R01, 0)]

private def s445 : Sys := mkSys .BR [(.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0),
    (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0),
      (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0),
        (.L1, 0)] [(.R6, 3), (.R1, 0), (.R01, 0)]

private def s508 : Sys := mkSys .SweepL [(.L6, 4), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0),
    (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0),
      (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0)] [(.R1, 0), (.R01, 0)]

private def s520 : Sys := mkSys .CL [(.L1, 0), (.L1, 0), (.L1, 0), (.L6, 4), (.L01, 0), (.L1, 0),
    (.L1, 0), (.L01, 0), (.L01, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L1, 0),
      (.L1, 0), (.L01, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0),
        (.L1, 0)] [(.R01, 0)]

private def s591 : Sys := mkSys .SweepL [(.L6, 5), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0),
    (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0),
      (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L1, 0), (.L01, 0), (.L01, 0), (.L1, 0), (.L1, 0),
        (.L01, 0), (.L1, 0)] [(.R1, 0), (.R01, 0)]

end BusyBeaver.M_1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_HHH1LA

