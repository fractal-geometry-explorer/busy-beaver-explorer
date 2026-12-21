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

namespace BusyBeaver.M_1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_HHH0LC

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

private inductive WordMode where
  | FwdA
  | ModeB
  | SweepD
  deriving DecidableEq, Repr

private inductive TokL where
  | L1
  | L01
  | L001
  deriving DecidableEq, Repr

private inductive TokR where
  | R1
  | R01
  | R001
  | R0001
  deriving DecidableEq, Repr

private def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .L1 => [1]
    | .L01 => [0, 1]
    | .L001 => [0, 0, 1]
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
    | .R001 => [0, 0, 1]
    | .R0001 => [0, 0, 0, 1]
  stride
    | .R1 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private abbrev Sys := WordSysState WordMode TokL TokR 0 0

private abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

private def qMode : WordMode → Fin 6
  | .FwdA => 0
  | .ModeB => 1
  | .SweepD => 3

private abbrev pushL1 (k : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .L1 k L

private abbrev pushR1 (k : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .R1 k R

private def consume0R : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R01, _) :: rr => pushR1 0 rr
  | (.R001, _) :: rr => (.R01, 0) :: rr
  | (.R0001, _) :: rr => (.R001, 0) :: rr
  | R => R

private def consume00R : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R001, _) :: rr => pushR1 0 rr
  | (.R0001, _) :: rr => (.R01, 0) :: rr
  | R => R

private def peelL1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L1, d) :: rest

private def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .SweepD =>
      match s.L with
      | [] => some (mkSys .ModeB [(.L1, 0)] s.R)
      | (.L1, d) :: lr => some (mkSys .SweepD lr (pushR1 d s.R))
      | (.L01, _) :: lr => some (mkSys .ModeB (pushL1 1 lr) s.R)
      | (.L001, _) :: lr => some (mkSys .ModeB ((.L1, 0) :: (.L01, 0) :: lr) s.R)
  | .FwdA =>
      match s.R with
      | (.R1, dR) :: rr => some (mkSys .FwdA (pushL1 dR s.L) rr)
      | (.R01, _) :: rr =>
          match s.L with
          | [] => none
          | (.L1, d) :: lr => some (mkSys .FwdA ((.L1, 0) :: (.L01, 0) :: peelL1 d lr) rr)
          | (.L01, _) :: lr => some (mkSys .FwdA ((.L1, 0) :: (.L001, 0) :: lr) rr)
          | (.L001, _) :: _ => none
      | _ => some (mkSys .ModeB (pushL1 1 s.L) (consume00R s.R))
  | .ModeB =>
      match s.L with
      | (.L1, dL) :: lr =>
          match s.R with
          | (.R1, dR) :: rr =>
              let base := (.L01, 0) :: peelL1 dL lr
              some (mkSys .FwdA (peelL1 dR base) rr)
          | _ =>
              match dL with
              | 0 => none
              | 1 =>
                  let cR := consume0R s.R
                  match lr with
                  | [] => some (mkSys .ModeB [(.L1, 3)] cR)
                  | (.L01, _) :: lr₂ => some (mkSys .ModeB (pushL1 4 lr₂) cR)
                  | (.L001, _) :: lr₂ => some (mkSys .ModeB ((.L1, 3) :: (.L01, 0) :: lr₂) cR)
                  | (.L1, _) :: _ => none
              | 2 => some (mkSys .SweepD lr ((.R0001, 0) :: consume0R s.R))
              | k + 3 => some (mkSys .SweepD lr ((.R1, k) :: (.R0001, 0) :: consume0R s.R))
      | _ => none

private def headL1 : List (TokL × ℕ) → Bool
  | (.L1, _) :: _ => true
  | _ => false

private def headL01 : List (TokL × ℕ) → Bool
  | (.L01, _) :: _ => true
  | _ => false

private def headL001 : List (TokL × ℕ) → Bool
  | (.L001, _) :: _ => true
  | _ => false

private def headNotL001 : List (TokL × ℕ) → Bool
  | (.L001, _) :: _ => false
  | _ => true

private def isSingleL01 : List (TokL × ℕ) → Bool
  | [(.L01, _)] => true
  | _ => false

private def isDoubleL01 : List (TokL × ℕ) → Bool
  | (.L01, _) :: (.L01, _) :: _ => true
  | _ => false

private def reachesL12 : List (TokL × ℕ) → Bool
  | (.L01, _) :: (.L1, 2) :: (.L001, _) :: _ => true
  | (.L01, _) :: (.L1, 0) :: rest => reachesL12 rest
  | _ => false

private def reachesL12Tail : List (TokL × ℕ) → Bool
  | (.L1, 2) :: (.L001, _) :: _ => true
  | (.L1, 0) :: rest => reachesL12 rest
  | _ => false

private def reachesEndL12 : List (TokL × ℕ) → Bool
  | [(.L01, _), (.L1, 2)] => true
  | (.L01, _) :: (.L1, 0) :: rest => reachesEndL12 rest
  | _ => false

private def strictL2 : List (TokL × ℕ) → Bool
  | [] => true
  | (.L1, d) :: rest =>
      (match rest with
       | (.L1, _) :: _ => false
       | (.L001, _) :: _ => decide (2 ≤ d)
       | _ => true) && strictL2 rest
  | (.L01, _) :: rest => headL1 rest && strictL2 rest
  | (.L001, _) :: rest => headL1 rest && !reachesL12Tail rest && strictL2 rest

private def goodLTop2 : List (TokL × ℕ) → Bool
  | [(.L01, _)] => true
  | [(.L1, _), (.L01, _)] => true
  | (.L01, _) :: (.L01, d) :: rest => !reachesL12Tail rest && strictL2 ((.L01, d) :: rest)
  | (.L1, _) :: (.L01, _) :: (.L01, d) :: rest =>
      !reachesL12Tail rest && strictL2 ((.L01, d) :: rest)
  | L => strictL2 L

private def cleanHaltL : List (TokL × ℕ) → Bool
  | [] => true
  | (.L001, _) :: _ => true
  | [(.L01, _)] => true
  | (.L01, _) :: (.L001, _) :: _ => true
  | _ => false

private def headR1 : List (TokR × ℕ) → Bool
  | (.R1, _) :: _ => true
  | _ => false

private def headNotR01 : List (TokR × ℕ) → Bool
  | (.R01, _) :: _ => false
  | _ => true

private def startsR0001R01 : List (TokR × ℕ) → Bool
  | (.R0001, _) :: (.R01, _) :: _ => true
  | _ => false

private def startsR1_0_R0001 : List (TokR × ℕ) → Bool
  | (.R1, 0) :: (.R0001, _) :: _ => true
  | _ => false

private def startsR1_1_R0001 : List (TokR × ℕ) → Bool
  | (.R1, 1) :: (.R0001, _) :: _ => true
  | _ => false

private def pureR : List (TokR × ℕ) → Bool
  | [] => true
  | (.R1, _) :: r => pureR r
  | (.R001, _) :: r => pureR r
  | _ => false

private def isR01_R1_1 : List (TokR × ℕ) → Bool
  | [(.R01, _), (.R1, 1)] => true
  | _ => false

private def isR0001_R1_1 : List (TokR × ℕ) → Bool
  | [(.R0001, _), (.R1, 1)] => true
  | _ => false

private def isSingleR1_0 : List (TokR × ℕ) → Bool
  | [(.R1, 0)] => true
  | _ => false

private def isSingleR1_1 : List (TokR × ℕ) → Bool
  | [(.R1, 1)] => true
  | _ => false

private def isR001Star_R1_0 : List (TokR × ℕ) → Bool
  | [(.R1, 0)] => true
  | (.R001, _) :: rt => isR001Star_R1_0 rt
  | _ => false

private def isR001s_R1_0 : List (TokR × ℕ) → Bool
  | (.R001, _) :: rt => isR001Star_R1_0 rt
  | _ => false

private def isR01_R1_0_R001s : List (TokR × ℕ) → Bool
  | (.R01, _) :: (.R1, 0) :: rt => isR001s_R1_0 rt
  | _ => false

private def startsR001_R1_0_R001s : List (TokR × ℕ) → Bool
  | (.R001, _) :: (.R1, 0) :: rt => isR001s_R1_0 rt
  | _ => false

private def goodRTail : List (TokR × ℕ) → Bool
  | [] => true
  | (.R0001, _) :: _ => false
  | R => !isR01_R1_1 R &&
      match R with
      | (.R01, _) :: rest => headR1 rest && pureR rest
      | _ :: rest => pureR rest
      | [] => true

private def goodRD : List (TokR × ℕ) → Bool
  | (.R0001, _) :: rt => !isR01_R1_0_R001s rt && goodRTail rt
  | (.R1, 0) :: (.R0001, _) :: rt => !isR01_R1_0_R001s rt && goodRTail rt
  | (.R1, _ + 1) :: (.R0001, _) :: rt => pureR rt
  | _ => false

private def goodRA : List (TokR × ℕ) → Bool
  | [] => true
  | (.R0001, _) :: rt => !isR01_R1_0_R001s rt && goodRTail rt
  | (.R1, _) :: (.R0001, _) :: rt => pureR rt
  | R => goodRTail R

private def goodRB : List (TokR × ℕ) → Bool
  | [] => true
  | (.R1, 0) :: rr => goodRA rr
  | (.R1, _ + 1) :: rr => headNotR01 rr && !startsR0001R01 rr && goodRA rr
  | (.R01, _) :: rr => goodRTail rr
  | (.R001, _) :: rr => headR1 rr && !isSingleR1_1 rr && pureR rr
  | (.R0001, _) :: rr => pureR rr

private def badFinFwdA : List (TokL × ℕ) → List (TokR × ℕ) → Bool
  | [(.L1, 0)], [(.R1, 1), (.R0001, _)] => true
  | [(.L1, 0)], [(.R001, _), (.R1, 2)] => true
  | [(.L1, 0), (.L01, _)], (.R0001, _) :: rt => isR001Star_R1_0 rt
  | [(.L1, 1)], [(.R1, 0), (.R0001, _)] => true
  | [(.L1, 2)], [(.R0001, _)] => true
  | [(.L1, 2), (.L01, _), (.L1, 1)], [] => true
  | [(.L01, _), (.L1, 1)], [(.R1, 2)] => true
  | [(.L1, 0), (.L01, _), (.L1, 1)], [(.R1, 1)] => true
  | [(.L1, 1), (.L01, _), (.L1, 1)], [(.R1, 0)] => true
  | (.L1, 0) :: lr, [(.R0001, _)] => reachesEndL12 lr
  | L, [(.R1, 0), (.R0001, _)] => reachesEndL12 L
  | _, _ => false

private def badFinModeB : List (TokL × ℕ) → List (TokR × ℕ) → Bool
  | [(.L1, 0)], (.R1, 1) :: (.R0001, _) :: rt => isR001Star_R1_0 rt
  | [(.L1, 2)], [(.R1, 3)] => true
  | [(.L1, 2), (.L01, _)], (.R01, _) :: rt => isR001Star_R1_0 rt
  | [(.L1, 4)], [(.R01, _)] => true
  | [(.L1, 4)], (.R0001, _) :: rt => isR001Star_R1_0 rt
  | [(.L1, 1)], (.R0001, _) :: (.R1, 0) :: rt => isR001s_R1_0 rt
  | [(.L1, 3)], [(.R1, 1), (.R0001, _)] => true
  | [(.L1, 4), (.L01, _), (.L1, 1)], [] => true
  | (.L1, 1) :: lr, [(.R1, 1), (.R0001, _)] => reachesEndL12 lr
  | (.L1, 4) :: (.L01, _) :: lr, [] => reachesEndL12 lr
  | (.L1, 2) :: lr, [(.R01, _)] => reachesEndL12 lr
  | (.L1, 2) :: lr, (.R0001, _) :: rt => reachesEndL12 lr && isR001Star_R1_0 rt
  | _, _ => false

private def badFinSweepD : List (TokL × ℕ) → List (TokR × ℕ) → Bool
  | [], (.R1, 1) :: (.R0001, _) :: rt => isR001Star_R1_0 rt
  | [(.L1, 0)], (.R1, 0) :: (.R0001, _) :: rt => isR001Star_R1_0 rt
  | [(.L1, 1)], (.R0001, _) :: rt => isR001Star_R1_0 rt
  | [(.L01, _)], (.R0001, _) :: (.R1, 0) :: rt => isR001s_R1_0 rt
  | [(.L01, _), (.L1, 1)], [(.R1, 1), (.R0001, _)] => true
  | [(.L1, 0), (.L01, _), (.L1, 1)], [(.R1, 0), (.R0001, _)] => true
  | [(.L1, 1), (.L01, _), (.L1, 1)], [(.R0001, _)] => true
  | (.L1, 0) :: (.L01, _) :: lr, [(.R1, 0), (.R0001, _)] => reachesEndL12 lr
  | (.L1, 1) :: (.L01, _) :: lr, [(.R0001, _)] => reachesEndL12 lr
  | (.L01, _) :: lr, [(.R1, 1), (.R0001, _)] => reachesEndL12 lr
  | L, (.R0001, _) :: rt => reachesEndL12 L && isR001Star_R1_0 rt
  | _, _ => false

private def isBadFin : WordMode → List (TokL × ℕ) → List (TokR × ℕ) → Bool
  | .FwdA, L, R => badFinFwdA L R
  | .ModeB, L, R => badFinModeB L R
  | .SweepD, L, R => badFinSweepD L R

private def headR0001 : List (TokR × ℕ) → Bool
  | (.R0001, _) :: _ => true
  | _ => false

private def headR01 : List (TokR × ℕ) → Bool
  | (.R01, _) :: _ => true
  | _ => false

private def headR001 : List (TokR × ℕ) → Bool
  | (.R001, _) :: _ => true
  | _ => false

private def startsR01R01 : List (TokR × ℕ) → Bool
  | (.R01, _) :: (.R01, _) :: _ => true
  | _ => false

private def startsR1_0_bad : List (TokR × ℕ) → Bool
  | (.R1, 0) :: rt => isR01_R1_0_R001s rt
  | _ => false

private def startsR01_bad : List (TokR × ℕ) → Bool
  | (.R01, _) :: rt => isR01_R1_0_R001s rt
  | _ => false

private def startsR0001_bad : List (TokR × ℕ) → Bool
  | (.R0001, _) :: rt => isR01_R1_0_R001s rt
  | _ => false

private def startsR1_0_R01_or_R001s : List (TokR × ℕ) → Bool
  | (.R1, 0) :: rt => headR01 rt || isR001s_R1_0 rt
  | _ => false

private def startsR1_0_R001s : List (TokR × ℕ) → Bool
  | (.R1, 0) :: rt => isR001s_R1_0 rt
  | _ => false

private def validSweepD (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Bool :=
  goodRD R && !(isDoubleL01 L && !headR1 R) &&
  match L with
  | (.L1, d) :: lr =>
      !(startsR0001R01 R && decide (d ≠ 0)) &&
      !(headR1 R && startsR0001R01 R.tail) &&
      !(isDoubleL01 lr && decide (d = 0) && headR0001 R) &&
      !(headL001 lr && ((decide (d = 0) && startsR1_0_R0001 R) || (decide (d = 1) && !headR1 R))) &&
      goodLTop2 lr
  | _ =>
      goodLTop2 L && !startsR0001R01 R &&
      match L with
      | (.L001, _) :: _ => headR1 R && !startsR1_1_R0001 R
      | (.L01, _) :: lr =>
          !(reachesL12 L && !headR1 R) &&
          if !headL1 lr then
            !isR0001_R1_1 R && (!headR0001 R || headR1 R.tail)
          else true
      | _ => true

private def validModeB (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Bool :=
  goodLTop2 L && goodRB R &&
  match L with
  | (.L1, dL) :: lr =>
      (if headL001 lr then decide (3 ≤ dL) && !(decide (dL = 4) && !headR1 R) else true) &&
      !(startsR01R01 R && decide (dL ≠ 1)) &&
      !(headR001 R && decide (3 < dL)) &&
      !(decide (dL = 1) && headR0001 R &&
        (!headR1 R.tail || isR0001_R1_1 R || headL01 lr)) &&
      !(headR1 R && (isSingleL01 lr || (decide (1 ≤ dL) && isDoubleL01 lr))) &&
      !(decide (1 ≤ dL) && startsR1_0_bad R) &&
      !(decide (dL = 1) && startsR01_bad R) &&
      !(decide (2 ≤ dL) && startsR001_R1_0_R001s R) &&
      !(((decide (dL = 3) && headL001 lr) || (decide (dL = 1) && reachesL12 lr)) &&
        (isSingleR1_1 R || startsR1_1_R0001 R || startsR1_0_R01_or_R001s R)) &&
      match dL with
      | 0 =>
          !reachesL12 lr && !(decide (lr ≠ []) && startsR1_1_R0001 R) && goodRD R &&
          if headR1 R then strictL2 lr else cleanHaltL lr
      | 1 => if isDoubleL01 lr then headR01 R else true
      | 2 =>
          if !headR1 R then
            !reachesL12 lr && !headR001 R && !isDoubleL01 lr &&
              (if isSingleL01 lr then headR01 R else true)
          else true
      | _ + 3 => true
  | _ => false

private def headR1_and_R0001_second : List (TokR × ℕ) → Bool
  | (.R1, _) :: (.R0001, _) :: _ => true
  | _ => false

private def validFwdA (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Bool :=
  goodRA R && headNotL001 L &&
  match L with
  | [] => false
  | (t0, d0) :: lr =>
      !(startsR0001R01 R && decide (t0 ≠ .L01)) &&
      if headR01 R then
        match t0 with
        | .L01 => headL1 lr && strictL2 L && !reachesL12 L && !isR01_R1_0_R001s R
        | .L1 =>
            strictL2 L && decide (1 ≤ d0) && (decide (3 ≤ d0) || headNotL001 lr) &&
            !(decide (d0 = 1) && reachesL12 lr &&
              (isSingleR1_0 R.tail || startsR1_0_R0001 R.tail || isR001s_R1_0 R.tail))
        | .L001 => false
      else
        !(decide (t0 = .L01) && startsR0001_bad R) &&
        !(decide (t0 = .L01) && reachesL12 L &&
          (isSingleR1_0 R || startsR1_0_R0001 R || isR001s_R1_0 R)) &&
        !(decide (t0 = .L1) && decide (d0 = 0) && reachesL12 lr &&
          (decide (R = []) || headR0001 R)) &&
        if isSingleL01 L || (decide (t0 = .L1) && isSingleL01 lr) then
          headR0001 R
        else
          match t0 with
          | .L1 =>
              goodLTop2 lr && !isSingleL01 lr &&
              if isDoubleL01 lr then
                if d0 = 0 then headR1_and_R0001_second R
                else headR0001 R || headR1_and_R0001_second R
              else if headL001 lr then
                match d0 with
                | 0 => headR1 R && !isSingleR1_1 R && !startsR1_1_R0001 R && !startsR1_0_R001s R
                | 1 => !isSingleR1_0 R && !startsR1_0_R0001 R && !isR001s_R1_0 R
                | 2 => decide (R ≠ []) && !headR0001 R
                | _ + 3 => true
              else true
          | .L01 => goodLTop2 L && (if !headL1 lr then headR0001 R else true)
          | .L001 => false

private def noAdjL1 : List (TokL × ℕ) → Bool
  | (.L1, _) :: (.L1, _) :: _ => false
  | _ :: rest => noAdjL1 rest
  | [] => true

private def noAdjR1 : List (TokR × ℕ) → Bool
  | (.R1, _) :: (.R1, _) :: _ => false
  | _ :: rest => noAdjR1 rest
  | [] => true

private def validMode (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Bool :=
  noAdjL1 L && noAdjR1 R && !isBadFin m L R &&
  match m with
  | .SweepD => validSweepD L R
  | .ModeB => validModeB L R
  | .FwdA => validFwdA L R

private def ValidState (s : Sys) : Prop :=
  MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧ validMode s.mode s.L s.R = true

private def s₀ : Sys := mkSys .ModeB [(.L1, 1)] []

private def iterVal (k : ℕ) (s : Sys) : Sys := (iterWordMacro stepMacro k s).getD s

private def s83 : Sys := mkSys .FwdA [(.L1, 0), (.L001, 0), (.L1, 3)] [(.R1, 0), (.R001, 0),
    (.R1, 3), (.R001, 0), (.R001, 0)]

private def s151 : Sys := mkSys .ModeB [(.L1, 10), (.L01, 0), (.L1, 3), (.L01, 0), (.L1, 6),
    (.L01, 0), (.L1, 3)] []

private def s215 : Sys := mkSys .ModeB [(.L1, 5), (.L01, 0), (.L1, 17), (.L01, 0),
    (.L1, 3)] [(.R01, 0), (.R1, 1), (.R001, 0)]

private def s254 : Sys := mkSys .ModeB [(.L1, 34), (.L01, 0), (.L1, 3)] [(.R0001, 0), (.R1, 0)]

private def s256 : Sys := mkSys .ModeB [(.L1, 5)] [(.R1, 31), (.R0001, 0), (.R001, 0), (.R1, 0)]

private def s320 : Sys := mkSys .ModeB [(.L1, 21)] [(.R0001, 0), (.R1, 15), (.R001, 0), (.R1, 0)]

private def s384 : Sys := mkSys .FwdA [(.L1, 8), (.L01, 0), (.L1, 13), (.L01, 0),
    (.L1, 12)] [(.R0001, 0), (.R1, 2), (.R001, 0)]

private def s448 : Sys := mkSys .SweepD [(.L01, 0), (.L1, 8), (.L01, 0), (.L1, 25)] [(.R1, 10),
    (.R0001, 0)]

private def s512 : Sys := mkSys .ModeB [(.L1, 8), (.L01, 0), (.L1, 32)] [(.R01, 0), (.R1, 5),
    (.R001, 0), (.R1, 1)]

private def s526 : Sys := mkSys .ModeB [(.L1, 37)] [(.R0001, 0), (.R1, 9), (.R001, 0), (.R1, 1)]

private def s590 : Sys := mkSys .ModeB [(.L1, 5), (.L01, 0), (.L1, 14)] [(.R01, 0), (.R1, 14),
    (.R001, 0), (.R1, 9), (.R001, 0), (.R1, 1)]

private def s613 : Sys := mkSys .ModeB [(.L1, 20), (.L01, 0), (.L1, 17), (.L01, 0), (.L1, 20)] []

end BusyBeaver.M_1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_HHH0LC

