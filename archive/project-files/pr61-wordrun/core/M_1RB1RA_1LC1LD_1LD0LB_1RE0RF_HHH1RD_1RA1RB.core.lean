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

namespace BusyBeaver.M_1RB1RA_1LC1LD_1LD0LB_1RE0RF_HHH1RD_1RA1RB

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

private inductive WordMode where
  | FwdA
  | SweepC
  | DrainF
  | FwdE
  deriving DecidableEq, Repr

private inductive TokL where
  | U1
  | U01
  deriving DecidableEq, Repr

private inductive TokR where
  | W1
  | W01
  | W011
  | W0111
  deriving DecidableEq, Repr

private def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .U1 => [1]
    | .U01 => [0, 1]
  stride
    | .U1 => 1
    | .U01 => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .W1 => [1]
    | .W01 => [0, 1]
    | .W011 => [0, 1, 1]
    | .W0111 => [0, 1, 1, 1]
  stride
    | .W1 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private abbrev Sys := WordSysState WordMode TokL TokR 0 0

private abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

private def qMode : WordMode → Fin 6
  | .FwdA => 0
  | .SweepC => 2
  | .DrainF => 5
  | .FwdE => 4

private def HeadIsU1 : List (TokL × ℕ) → Prop
  | (.U1, _) :: _ => True
  | _ => False

private def StartsWithU1Pos : List (TokL × ℕ) → Prop
  | (.U1, _ + 1) :: _ => True
  | _ => False

private def U01Ok : List (TokL × ℕ) → Prop
  | [] => True
  | (.U1, _) :: rest => U01Ok rest
  | (.U01, _) :: rest => HeadIsU1 rest ∧ U01Ok rest

private def HeadIsW1 : List (TokR × ℕ) → Prop
  | (.W1, _) :: _ => True
  | _ => False

private def HeadNotW1 : List (TokR × ℕ) → Prop
  | (.W1, _) :: _ => False
  | _ => True

private def HeadNotW01 : List (TokR × ℕ) → Prop
  | (.W01, _) :: _ => False
  | _ => True

private def HeadNotW0111 : List (TokR × ℕ) → Prop
  | (.W0111, _) :: _ => False
  | _ => True

private def HeadNotW01OrW0111 : List (TokR × ℕ) → Prop
  | (.W01, _) :: _ => False
  | (.W0111, _) :: _ => False
  | _ => True

private def HeadW1Le1 : List (TokR × ℕ) → Prop
  | (.W1, _ + 2) :: _ => False
  | _ => True

private def StartsWithW11 : List (TokR × ℕ) → Prop
  | (.W1, 1) :: _ => True
  | _ => False

private def StartsWithW10W01 : List (TokR × ℕ) → Prop
  | (.W1, 0) :: (.W01, _) :: _ => True
  | _ => False

private def HeadW011OrNil : List (TokR × ℕ) → Prop
  | [] => True
  | (.W011, _) :: _ => True
  | _ => False

private def NoW1All : List (TokR × ℕ) → Prop
  | [] => True
  | (.W1, _) :: _ => False
  | _ :: rest => NoW1All rest

private def W01FollowedByW011 : List (TokR × ℕ) → Prop
  | [] => True
  | (.W01, _) :: rest => HeadW011OrNil rest ∧ W01FollowedByW011 rest
  | _ :: rest => W01FollowedByW011 rest

private def TailNoW1 : List (TokR × ℕ) → Prop
  | [] => True
  | _ :: rest => NoW1All rest

private def GoodR (R : List (TokR × ℕ)) : Prop :=
  TailNoW1 R ∧ W01FollowedByW011 R

private def ValidFwdER : List (TokR × ℕ) → Prop
  | [] => True
  | (.W01, 0) :: rr => HeadNotW1 rr ∧ ValidFwdER rr
  | (.W011, 0) :: rr => NoW1All rr ∧ W01FollowedByW011 rr
  | (.W1, 0) :: rr => NoW1All rr ∧ W01FollowedByW011 rr
  | _ => False

private def ValidModeR (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Prop :=
  match m with
  | .FwdE => HeadIsU1 L ∧ ValidFwdER R
  | .DrainF => GoodR R ∧ (R = [] ∨ HeadIsW1 R)
  | .FwdA =>
      GoodR R ∧
      match L with
      | (.U1, 0) :: _ => (R = [] ∨ HeadIsW1 R) ∧ ¬ StartsWithW10W01 R
      | (.U1, 1) :: _ => HeadNotW01 R
      | (.U1, _ + 2) :: _ => True
      | _ => False
  | .SweepC =>
      GoodR R ∧
      match L with
      | [] => HeadNotW01 R
      | (.U01, _) :: l_rest =>
          HeadNotW01OrW0111 R ∧ HeadW1Le1 R ∧ (StartsWithW11 R → StartsWithU1Pos l_rest)
      | (.U1, 0) :: _ => HeadNotW1 R ∧ HeadNotW0111 R
      | (.U1, _ + 1) :: _ => HeadNotW1 R

private def ValidState (s : Sys) : Prop :=
  MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧
  U01Ok s.L ∧ ValidModeR s.mode s.L s.R

private abbrev pushU1 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .U1 n L

private abbrev pushW1 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .W1 n R

private def prepend01R : List (TokR × ℕ) → Option (List (TokR × ℕ))
  | [] => some [(.W01, 0)]
  | (.W1, 0) :: rr => some ((.W011, 0) :: rr)
  | (.W1, 1) :: rr => some ((.W0111, 0) :: rr)
  | (.W1, _ + 2) :: _ => none
  | f :: rr => some ((.W01, 0) :: f :: rr)

private def consume0R : List (TokR × ℕ) → Option (List (TokR × ℕ))
  | [] => some []
  | (.W01, _) :: rr => some (pushW1 0 rr)
  | (.W011, _) :: rr => some (pushW1 1 rr)
  | (.W0111, _) :: rr => some (pushW1 2 rr)
  | (.W1, _) :: _ => none

private def stepSweepCU1 : ℕ → List (TokL × ℕ) → List (TokR × ℕ) → Option Sys
  | 0, [], R => (prepend01R R).map (mkSys .FwdE [(.U1, 0)])
  | 0, (.U01, _) :: l₂, R => (prepend01R R).map (mkSys .FwdE (pushU1 1 l₂))
  | 0, (.U1, _) :: _, _ => none
  | 1, [], R => some (mkSys .SweepC [] (pushW1 0 R))
  | 1, (.U01, _) :: l₂, R => some (mkSys .DrainF l₂ (pushW1 1 R))
  | 1, (.U1, _) :: _, _ => none
  | 2, l_rest, R => some (mkSys .SweepC l_rest ((.W011, 0) :: R))
  | d + 3, l_rest, R => stepSweepCU1 d l_rest ((.W011, 0) :: R)

private def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .FwdA =>
      match s.L with
      | (.U1, dL) :: l_rest =>
          match s.R with
          | [] => some (mkSys .SweepC ((.U1, dL) :: l_rest) [])
          | (.W1, dR) :: r_rest =>
              some (mkSys .FwdA ((.U1, dL + dR + 1) :: l_rest) r_rest)
          | (.W01, _) :: r_rest =>
              match dL with
              | 0 => none
              | d + 1 => (consume0R r_rest).map (mkSys .SweepC ((.U01, 0) :: (.U1, d) :: l_rest))
          | (.W011, _) :: r_rest =>
              match dL with
              | 0 => none
              | d + 1 => (consume0R r_rest).map (mkSys .DrainF ((.U1, d + 1) :: l_rest))
          | (.W0111, _) :: r_rest =>
              match dL with
              | 0 => none
              | d + 1 => (consume0R r_rest).map (mkSys .DrainF ((.U01, 0) :: (.U1, d) :: l_rest))
      | _ => none
  | .DrainF =>
      match s.L with
      | [] => some (mkSys .SweepC [] s.R)
      | (.U1, dL) :: l_rest => some (mkSys .DrainF l_rest (pushW1 dL s.R))
      | (.U01, _) :: l_rest =>
          some (mkSys .FwdA ((.U1, 0) :: (.U01, 0) :: pushU1 1 l_rest) (pushW1 0 s.R))
  | .FwdE =>
      match s.R with
      | [] => none
      | (.W01, _) :: r_rest => some (mkSys .FwdE (pushU1 1 s.L) r_rest)
      | (.W011, _) :: r_rest => some (mkSys .FwdE (pushU1 1 s.L) ((.W1, 0) :: r_rest))
      | (.W1, 0) :: r_rest =>
          match s.L with
          | (.U1, dL) :: l_rest =>
              (consume0R r_rest).map (mkSys .FwdA ((.U1, 0) :: (.U01, 0) :: (.U1, dL) :: l_rest))
          | _ => none
      | (.W1, _ + 1) :: _ => none
      | (.W0111, _) :: _ => none
  | .SweepC =>
      match s.L with
      | [] => some (mkSys .FwdA [(.U1, 0), (.U01, 0), (.U1, 0)] (pushW1 0 s.R))
      | (.U01, _) :: l_rest => (prepend01R s.R).map (mkSys .SweepC l_rest)
      | (.U1, dL) :: l_rest => stepSweepCU1 dL l_rest s.R

private def s₀ : Sys := mkSys .SweepC [] []

private def iterVal (k : ℕ) (s : Sys) : Sys := (iterWordMacro stepMacro k s).getD s

private def s73 : Sys := mkSys .FwdA [(.U1, 0), (.U01, 0), (.U1, 6)] [(.W1, 17)]

private def s93 : Sys := mkSys .FwdA [(.U1, 0), (.U01, 0), (.U1, 0)] [(.W1, 19), (.W011, 0),
    (.W011, 0), (.W011, 0)]

private def s95 : Sys := mkSys .DrainF [(.U1, 20), (.U01, 0), (.U1, 0)] [(.W1, 1), (.W011, 0)]

private def s101 : Sys := mkSys .FwdA [(.U1, 0), (.U01, 0), (.U1, 4)] [(.W1, 25)]

private def s103 : Sys := mkSys .SweepC [(.U1, 26), (.U01, 0), (.U1, 4)] []

private def s146 : Sys := mkSys .SweepC [(.U1, 5), (.U01, 0), (.U1, 6)] [(.W0111, 0), (.W011, 0),
    (.W011, 0), (.W011, 0), (.W011, 0), (.W011, 0), (.W011, 0), (.W011, 0)]

private def s210 : Sys := iterVal 64 s146

private def s274 : Sys := iterVal 64 s210

private def s329 : Sys := mkSys .FwdA [(.U1, 0), (.U01, 0), (.U1, 0)] [(.W1, 7), (.W0111, 0),
    (.W011, 0), (.W0111, 0), (.W011, 0), (.W011, 0), (.W011, 0), (.W011, 0), (.W011, 0), (.W011, 0),
      (.W011, 0), (.W011, 0), (.W011, 0), (.W011, 0), (.W011, 0), (.W011, 0), (.W011, 0),
        (.W011, 0)]

end BusyBeaver.M_1RB1RA_1LC1LD_1LD0LB_1RE0RF_HHH1RD_1RA1RB

