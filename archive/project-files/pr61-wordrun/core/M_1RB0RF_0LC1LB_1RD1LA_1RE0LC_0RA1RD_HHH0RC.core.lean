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

namespace BusyBeaver.M_1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_HHH0RC

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

private inductive WordMode where
  | FwdD
  | SweepB
  | RetC
  deriving DecidableEq, Repr

private inductive TokL where
  | U1
  | U01
  | U001
  | U0001
  deriving DecidableEq, Repr

private inductive TokR where
  | W1
  | W01
  | W001
  deriving DecidableEq, Repr

private def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .U1 => [1]
    | .U01 => [0, 1]
    | .U001 => [0, 0, 1]
    | .U0001 => [0, 0, 0, 1]
  stride
    | .U1 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private def specR : WordStackSpec (Fin 2) TokR 0 where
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

private abbrev Sys := WordSysState WordMode TokL TokR 0 0

private abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

private def qMode : WordMode → Fin 6
  | .FwdD => 3
  | .SweepB => 1
  | .RetC => 2

private def HeadNotW001 : List (TokR × ℕ) → Prop
  | (.W001, _) :: _ => False
  | _ => True

private def NoW1SuccW001 : List (TokR × ℕ) → Prop
  | [] => True
  | (.W1, _ + 1) :: rest => HeadNotW001 rest ∧ NoW1SuccW001 rest
  | (.W1, 0) :: rest => NoW1SuccW001 rest
  | (.W01, _) :: rest => NoW1SuccW001 rest
  | (.W001, _) :: rest => NoW1SuccW001 rest

private def HeadNotW1W001 : List (TokR × ℕ) → Prop
  | (.W1, _) :: (.W001, _) :: _ => False
  | _ => True

private def HeadNotU01 : List (TokL × ℕ) → Prop
  | (.U01, _) :: _ => False
  | _ => True

private def ValidHead (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Prop :=
  match m with
  | .RetC => HeadNotW1W001 R
  | .SweepB => HeadNotW001 R ∧ HeadNotW1W001 R
  | .FwdD =>
      match L with
      | (.U1, 0) :: rest => HeadNotU01 rest ∧ HeadNotW1W001 R
      | (.U1, _ + 2) :: _ => True
      | _ => False

private def ValidState (s : Sys) : Prop :=
  MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧
  NoW1SuccW001 s.R ∧ ValidHead s.mode s.L s.R

private abbrev pushU1 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .U1 n L

private abbrev pushW1 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .W1 n R

private abbrev pushW01 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .W01 n R

private def peelU1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.U1, d) :: rest

private def peelW1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.W1, d) :: rest

private def peelW01 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.W01, d) :: rest

private def stepRetCU1 : ℕ → List (TokL × ℕ) → List (TokR × ℕ) → Option Sys
  | 1, l_rest, R => some (mkSys .RetC l_rest (pushW01 0 R))
  | 0, [], R => some (mkSys .SweepB [(.U1, 0)] (pushW01 0 R))
  | 0, (.U1, _) :: _, _ => none
  | 0, (.U01, _) :: l₂, R => some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: l₂) (pushW01 0 R))
  | 0, (.U001, _) :: l₂, R => some (mkSys .SweepB ((.U1, 0) :: (.U0001, 0) :: l₂) (pushW01 0 R))
  | 0, (.U0001, _) :: l₂, R =>
      some (mkSys .FwdD ((.U1, 2) :: (.U001, 0) :: l₂) ((.W1, 0) :: pushW01 0 R))
  | d + 2, l_rest, R => stepRetCU1 d l_rest (pushW01 0 R)

private def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .FwdD =>
      match s.R with
      | [] => some (mkSys .SweepB s.L [(.W1, 1)])
      | (.W01, dR) :: r_rest => some (mkSys .FwdD (pushU1 (2 * dR + 1) s.L) r_rest)
      | (.W001, _) :: [] => none
      | (.W001, _) :: (.W01, _) :: _ => none
      | (.W001, _) :: (.W001, _) :: _ => none
      | (.W001, _) :: (.W1, d₂ + 1) :: r₂ =>
          some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: s.L) (peelW1 d₂ r₂))
      | (.W001, _) :: (.W1, 0) :: [] =>
          some (mkSys .FwdD ((.U1, 0) :: (.U0001, 0) :: s.L) [])
      | (.W001, _) :: (.W1, 0) :: (.W1, _) :: _ => none
      | (.W001, _) :: (.W1, 0) :: (.W001, _) :: r₃ =>
          some (mkSys .FwdD ((.U1, 0) :: (.U0001, 0) :: s.L) (pushW01 0 r₃))
      | (.W001, _) :: (.W1, 0) :: (.W01, d₃ + 1) :: r₃ =>
          some (mkSys .FwdD ((.U1, 0) :: (.U0001, 0) :: s.L) ((.W1, 0) :: (.W01, d₃) :: r₃))
      | (.W001, _) :: (.W1, 0) :: (.W01, 0) :: [] =>
          some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: s.L) [])
      | (.W001, _) :: (.W1, 0) :: (.W01, 0) :: (.W1, d₄) :: r₄ =>
          some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: s.L) (pushW01 0 (peelW1 d₄ r₄)))
      | (.W001, _) :: (.W1, 0) :: (.W01, 0) :: (.W01, _) :: _ => none
      | (.W001, _) :: (.W1, 0) :: (.W01, 0) :: (.W001, _) :: r₄ =>
          some (mkSys .SweepB ((.U1, 0) :: (.U0001, 0) :: pushU1 0 s.L) (pushW01 0 r₄))
      | (.W1, dR) :: r_rest =>
          match s.L with
          | (.U1, 0) :: l_rest =>
              match dR with
              | dR' + 1 =>
                  let bump := pushW01 0 (peelW1 dR' r_rest)
                  match l_rest with
                  | [] => some (mkSys .SweepB [(.U1, 0)] bump)
                  | (.U001, _) :: l₂ => some (mkSys .RetC l₂ bump)
                  | (.U0001, _) :: l₂ => some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: l₂) bump)
                  | _ => none
              | 0 =>
                  match r_rest with
                  | [] =>
                      match l_rest with
                      | [] => some (mkSys .SweepB [(.U1, 0)] [])
                      | (.U001, _) :: l₂ => some (mkSys .RetC l₂ [])
                      | (.U0001, _) :: l₂ => some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: l₂) [])
                      | _ => none
                  | (.W01, d₂) :: r₂ =>
                      let rp := peelW01 d₂ r₂
                      match l_rest with
                      | [] =>
                          some (mkSys .FwdD [(.U1, 0)] ((.W01, 0) :: (.W1, 0) :: (.W001, 0) :: rp))
                      | (.U001, _) :: l₂ => some (mkSys .RetC l₂ ((.W001, 0) :: rp))
                      | (.U0001, _) :: l₂ =>
                          some (mkSys .FwdD (pushU1 3 l₂) ((.W1, 0) :: (.W001, 0) :: rp))
                      | _ => none
                  | _ => none
          | (.U1, dL + 2) :: l_rest =>
              let lr3 := peelU1 dL l_rest
              match dR with
              | dR' + 2 =>
                  some (mkSys .RetC lr3 (pushW01 0 (peelW1 dR' r_rest)))
              | 1 =>
                  match r_rest with
                  | [] => some (mkSys .SweepB ((.U1, 0) :: (.U01, 0) :: lr3) [])
                  | (.W01, d₂) :: r₂ =>
                      some (mkSys .FwdD ((.U1, 0) :: (.U001, 0) :: lr3)
                        ((.W1, 0) :: (.W01, d₂) :: r₂))
                  | _ => none
              | 0 =>
                  some (mkSys .FwdD ((.U1, 0) :: (.U001, 0) :: lr3) r_rest)
          | _ => none
  | .SweepB =>
      match s.L with
      | [] => some (mkSys .FwdD [(.U1, 2)] s.R)
      | (.U1, dL) :: l_rest => some (mkSys .SweepB l_rest (pushW1 dL s.R))
      | (.U001, _) :: l_rest => some (mkSys .FwdD (pushU1 3 l_rest) s.R)
      | (.U0001, _) :: l_rest => some (mkSys .FwdD ((.U1, 2) :: (.U01, 0) :: l_rest) s.R)
      | (.U01, _) :: l_rest =>
          match s.R with
          | (.W1, dR) :: r_rest => some (mkSys .RetC l_rest (peelW1 dR r_rest))
          | (.W001, _) :: _ => none
          | _ =>
              match l_rest with
              | [] => some (mkSys .SweepB [(.U1, 0)] (pushW01 0 s.R))
              | (.U01, _) :: l₂ => some (mkSys .SweepB (pushU1 1 l₂) (pushW01 0 s.R))
              | (.U001, _) :: l₂ =>
                  some (mkSys .SweepB ((.U1, 0) :: (.U01, 0) :: l₂) (pushW01 0 s.R))
              | (.U0001, _) :: l₂ =>
                  some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: l₂) (pushW01 0 s.R))
              | (.U1, d₂ + 1) :: l₂ =>
                  some (mkSys .FwdD ((.U1, 0) :: (.U001, 0) :: peelU1 d₂ l₂) ((.W1, 0) :: s.R))
              | (.U1, 0) :: [] =>
                  some (mkSys .FwdD [(.U1, 0)] ((.W1, 0) :: s.R))
              | (.U1, 0) :: (.U1, _) :: _ => none
              | (.U1, 0) :: (.U01, _) :: l₃ =>
                  some (mkSys .FwdD ((.U1, 0) :: (.U0001, 0) :: l₃) ((.W1, 0) :: s.R))
              | (.U1, 0) :: (.U001, _) :: l₃ =>
                  match s.R with
                  | [] => some (mkSys .SweepB ((.U1, 0) :: (.U0001, 0) :: l₃) [])
                  | (.W01, dR) :: r_rest =>
                      some (mkSys .FwdD ((.U1, 2) :: (.U01, 0) :: l₃)
                        ((.W1, 0) :: (.W001, 0) :: peelW01 dR r_rest))
                  | _ => none
              | (.U1, 0) :: (.U0001, _) :: l₃ =>
                  match s.R with
                  | [] => some (mkSys .FwdD ((.U1, 2) :: (.U001, 0) :: l₃) [(.W1, 0)])
                  | (.W01, dR) :: r_rest =>
                      some (mkSys .FwdD ((.U1, 2) :: (.U001, 0) :: l₃)
                        ((.W1, 0) :: (.W001, 0) :: peelW01 dR r_rest))
                  | _ => none
  | .RetC =>
      match s.L with
      | [] => some (mkSys .SweepB [(.U1, 0)] ((.W01, 0) :: pushW1 0 s.R))
      | (.U01, _) :: l_rest => some (mkSys .SweepB (pushU1 1 l_rest) ((.W01, 0) :: pushW1 0 s.R))
      | (.U001, _) :: l_rest => some (mkSys .RetC l_rest ((.W01, 0) :: pushW1 0 s.R))
      | (.U0001, _) :: l_rest =>
          some (mkSys .FwdD (pushU1 3 l_rest) ((.W1, 0) :: (.W01, 0) :: pushW1 0 s.R))
      | (.U1, dL) :: l_rest => stepRetCU1 dL l_rest s.R

private def s₀ : Sys := mkSys .FwdD [(.U1, 0)] [(.W01, 0), (.W1, 0)]

private def iterVal (k : ℕ) (s : Sys) : Sys := (iterWordMacro stepMacro k s).getD s

private def s71 : Sys := mkSys .RetC [(.U1, 0)] [(.W001, 0), (.W1, 0), (.W01, 0), (.W1, 0),
    (.W01, 1), (.W1, 0), (.W01, 1)]

private def s124 : Sys := mkSys .FwdD [(.U1, 9), (.U001, 0), (.U001, 0), (.U1, 3), (.U001, 0),
    (.U001, 0), (.U001, 0)] [(.W1, 2)]

private def s200 : Sys := mkSys .FwdD [(.U1, 2)] [(.W1, 0), (.W01, 0), (.W1, 0), (.W01, 0),
    (.W1, 0), (.W01, 2), (.W1, 0), (.W01, 3), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 1), (.W1, 0),
      (.W01, 1), (.W1, 0)]

private def s280 : Sys := mkSys .FwdD [(.U1, 3), (.U01, 0), (.U1, 3), (.U001, 0), (.U001, 0),
    (.U001, 0)] [(.W1, 11), (.W01, 0), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 4), (.W1, 0)]

private def s360 : Sys := mkSys .SweepB [(.U1, 12), (.U001, 0), (.U01, 0), (.U001, 0), (.U1, 3),
    (.U001, 0), (.U1, 7), (.U001, 0), (.U1, 5), (.U001, 0), (.U1, 1), (.U001, 0),
      (.U001, 0)] [(.W1, 1)]

private def s440 : Sys := mkSys .SweepB [(.U1, 0), (.U001, 0), (.U1, 6), (.U001, 0), (.U1, 3),
    (.U001, 0), (.U001, 0), (.U001, 0)] [(.W01, 7), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 1),
      (.W1, 0), (.W01, 1), (.W1, 5)]

private def s467 : Sys := mkSys .FwdD [(.U1, 2)] [(.W1, 0), (.W01, 0), (.W1, 0), (.W01, 0),
    (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 2), (.W1, 0), (.W01, 4), (.W1, 0),
      (.W01, 7), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 1), (.W1, 0), (.W01, 1), (.W1, 2)]

private def s540 : Sys := mkSys .RetC [(.U1, 3), (.U001, 0), (.U01, 0), (.U001, 0), (.U1, 13),
    (.U001, 0), (.U1, 7), (.U001, 0), (.U1, 3), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0),
      (.U001, 0), (.U001, 0), (.U001, 0)] [(.W01, 0), (.W1, 0)]

private def s583 : Sys := mkSys .FwdD [(.U1, 0), (.U001, 0), (.U01, 0), (.U01, 0), (.U1, 7),
    (.U001, 0), (.U1, 3), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0),
      (.U001, 0)] [(.W01, 10), (.W1, 0), (.W01, 1), (.W1, 6)]

private def s589 : Sys := mkSys .RetC [(.U1, 19), (.U001, 0), (.U01, 0), (.U01, 0), (.U1, 7),
    (.U001, 0), (.U1, 3), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0),
      (.U001, 0)] [(.W01, 0), (.W1, 0), (.W01, 1), (.W1, 3)]

private def s660 : Sys := mkSys .FwdD [(.U1, 0), (.U001, 0), (.U001, 0)] [(.W01, 0), (.W1, 0),
    (.W01, 0), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 0),
      (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 2), (.W1, 0),
        (.W01, 3), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 10), (.W1, 0),
          (.W01, 1), (.W1, 0)]

private def s737 : Sys := mkSys .FwdD [(.U1, 0), (.U001, 0), (.U1, 3), (.U001, 0), (.U01, 0),
    (.U1, 5), (.U001, 0), (.U1, 3), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0),
      (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0),
        (.U001, 0)] [(.W01, 12), (.W1, 0), (.W01, 1)]

private def s748 : Sys := mkSys .FwdD [(.U1, 0), (.U001, 0), (.U01, 0), (.U1, 3), (.U001, 0),
    (.U01, 0), (.U1, 5), (.U001, 0), (.U1, 3), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0),
      (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0),
        (.U001, 0)] [(.W01, 13), (.W1, 3)]

end BusyBeaver.M_1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_HHH0RC

