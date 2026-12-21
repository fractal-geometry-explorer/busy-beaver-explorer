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

namespace BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

inductive WordMode where
  | BR
  | CL
  | ER
  | FR
  deriving DecidableEq, Repr

inductive TokL where
  | O1
  | O01
  deriving DecidableEq, Repr

inductive OldTokR where
  | W001
  | Z00
  | W01
  | O1
  deriving DecidableEq, Repr

def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .O1 => [1]
    | .O01 => [0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

def oldWord : OldTokR → List (Fin 2)
  | .W001 => [0, 0, 1]
  | .Z00 => [0, 0]
  | .W01 => [0, 1]
  | .O1 => [1]

def oldStride : OldTokR → ℕ
  | .W001 => 1
  | .O1 => 1
  | _ => 0

def MrgR : List (OldTokR × ℕ) → Prop
  | [] => True
  | [(t, d)] => oldStride t = 0 → d = 0
  | (t₁, d₁) :: (t₂, d₂) :: rest =>
      (oldStride t₁ = 0 → d₁ = 0) ∧
      (1 ≤ oldStride t₁ → t₁ ≠ t₂) ∧
      MrgR ((t₂, d₂) :: rest)

def AncR : List (OldTokR × ℕ) → Prop
  | [] => True
  | [(t, _)] => t ≠ .Z00
  | _ :: f₂ :: rest => AncR (f₂ :: rest)

def rFrameBitLen : OldTokR × ℕ → ℕ
  | (.W001, d) => 3 * (d + 1)
  | (.Z00, _) => 2
  | (.W01, _) => 2
  | (.O1, d) => d + 1

def rTopBitLen : List (OldTokR × ℕ) → ℕ
  | [] => 0
  | f :: _ => rFrameBitLen f

def rStackBitLen : List (OldTokR × ℕ) → ℕ
  | [] => 0
  | f :: r => rFrameBitLen f + rStackBitLen r

abbrev OldSys := WordSysState WordMode TokL OldTokR 0 0

abbrev mkOldSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) : OldSys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

def qMode : WordMode → Fin 6
  | .BR => 1
  | .CL => 2
  | .ER => 4
  | .FR => 5

abbrev pushO1 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .O1 n L

abbrev pushO01 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .O01 n L

abbrev pushW001 (n : ℕ) (R : List (OldTokR × ℕ)) : List (OldTokR × ℕ) := pushRun .W001 n R

def pushO01Cnt : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, L => pushO01 k L

def peelO1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.O1, d) :: rest

def peelO01 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.O01, d) :: rest

def pushZeroFromO1 : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (_, d) :: rest => pushO01 0 (peelO1 d rest)

def peelW001 : ℕ → List (OldTokR × ℕ) → List (OldTokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.W001, d) :: rest

def prependZ00 : ℕ → List (OldTokR × ℕ) → List (OldTokR × ℕ)
  | 0, R => R
  | q + 1, R => (.Z00, 0) :: prependZ00 q R

def bumpZeroR : List (OldTokR × ℕ) → List (OldTokR × ℕ)
  | [] => []
  | (.Z00, _) :: rest => (.Z00, 0) :: bumpZeroR rest
  | (.W01, _) :: rest => pushW001 0 rest
  | (.W001, d) :: rest => (.Z00, 0) :: (.W01, 0) :: peelW001 d rest
  | (.O1, d) :: rest => (.O1, d) :: rest

def pushZerosR (cnt : ℕ) (R : List (OldTokR × ℕ)) : List (OldTokR × ℕ) :=
  prependZ00 (cnt / 2) (if cnt % 2 = 1 then bumpZeroR R else R)

def peelZeroR : List (OldTokR × ℕ) → ℕ × List (OldTokR × ℕ)
  | [] => (0, [])
  | (.Z00, _) :: rest => (0, bumpZeroR rest)
  | (.W001, d) :: rest => (0, (.W01, 0) :: peelW001 d rest)
  | (.W01, _) :: (.O1, d) :: rest => (d + 2, rest)
  | (.W01, _) :: rest => (1, rest)
  | (.O1, _) :: rest => (0, rest)

def pushW01Ones (ex : ℕ) (Rs : List (OldTokR × ℕ)) : List (OldTokR × ℕ) :=
  if ex = 0 then (.W01, 0) :: Rs
  else (.W01, 0) :: (.O1, ex - 1) :: Rs

def countO1 : List (OldTokR × ℕ) → ℕ
  | [] => 0
  | (.O1, _) :: rest => 1 + countO1 rest
  | _ :: rest => countO1 rest

def noZ00BeforeO1 : List (OldTokR × ℕ) → Bool
  | [] => true
  | (.Z00, _) :: (.O1, _) :: _ => false
  | _ :: rest => noZ00BeforeO1 rest

def notHeadO1 : List (OldTokR × ℕ) → Bool
  | (.O1, _) :: _ => false
  | _ => true

def finishOnesB (L_at_B : List (TokL × ℕ)) (tot : ℕ) (Rs : List (OldTokR × ℕ)) : OldSys :=
  if tot = 0 then mkOldSys .BR L_at_B Rs
  else
    let L_cur := pushO01Cnt (tot / 2) L_at_B
    if tot % 2 = 0 then mkOldSys .BR L_cur Rs
    else mkOldSys .ER (pushO1 0 L_cur) Rs

def bounceTailB (tailL : List (TokL × ℕ)) (r_ones extra : ℕ) (Rs : List
    (OldTokR × ℕ)) : Option OldSys :=
  let tot := r_ones + extra
  match tailL with
  | [] => some (finishOnesB [(.O01, 0), (.O1, 0)] (tot - 1) Rs)
  | (.O01, d2) :: r2 =>
      let tail2 := peelO01 d2 r2
      let L_at_B := pushZeroFromO1 (pushO1 2 tail2)
      some (finishOnesB L_at_B (tot - 1) Rs)
  | (.O1, _) :: _ => none

def stepClO01 : List (TokL × ℕ) → List (OldTokR × ℕ) → Option OldSys
  | (.O01, d) :: rest, R =>
      let tail1 := peelO01 d rest
      match tail1 with
      | (.O1, d2) :: r2 => bounceTailB r2 (d2 + 2) 0 R
      | _ => bounceTailB tail1 1 0 R
  | _, _ => none

def stepBrO01 : List (TokL × ℕ) → List (OldTokR × ℕ) → Option OldSys
  | (.O01, d) :: rest, R =>
      let (extra, Rs) := peelZeroR R
      match d, rest with
      | 0, (.O1, d2) :: r2 => bounceTailB r2 (d2 + 3) extra Rs
      | _, _ => bounceTailB (peelO01 d rest) 2 extra Rs
  | _, _ => none

def stepClChain (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) : Option OldSys :=
  match stepClO01 L R with
  | some s1 =>
      match s1.mode, s1.L with
      | .BR, (.O01, _) :: _ =>
          if notHeadO1 s1.R && decide ((peelZeroR s1.R).1 = 0) then stepBrO01 s1.L s1.R else some s1
      | _, _ => some s1
  | none => none

def stepErBody (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) : Option OldSys :=
  match R with
  | [] => some (mkOldSys .BR (pushO1 1 L) [])
  | (.W001, d) :: rest => some (mkOldSys .ER (pushO1 (3 * d + 2) L) rest)
  | (.W01, _) :: (.O1, _) :: _ => none
  | (.W01, _) :: rest => some (mkOldSys .FR (pushO1 1 L) rest)
  | (.Z00, _) :: rest =>
      match L, rest with
      | (.O1, dL) :: xs, g :: gs =>
          if g.1 = .O1 then none
          else
            let (ex1, Rs1) := peelZeroR (g :: gs)
            some (mkOldSys .CL xs (pushZerosR (dL + 2) (pushW01Ones ex1 Rs1)))
      | _, _ => none
  | (.O1, dR) :: rest =>
      match L with
      | (.O1, _) :: _ => some (finishOnesB (pushZeroFromO1 L) dR rest)
      | _ => none

def oldStepMacro (s : OldSys) : Option OldSys :=
  match s.mode with
  | .ER => stepErBody s.L s.R
  | .FR =>
      match s.R with
      | [] => some (mkOldSys .BR (pushO1 1 s.L) [])
      | (.Z00, _) :: rest => some (mkOldSys .BR (pushO1 1 s.L) rest)
      | (.W001, d) :: rest => some (mkOldSys .ER (pushO1 2 s.L) (peelW001 d rest))
      | (.W01, _) :: (.O1, _) :: _ => none
      | (.W01, _) :: rest => some (mkOldSys .FR (pushO1 1 s.L) rest)
      | (.O1, _) :: _ => none
  | .BR =>
      match s.L with
      | [] => none
      | (.O1, d) :: xs =>
          if notHeadO1 s.R then
            let (extra, Rs) := peelZeroR s.R
            some (mkOldSys .CL xs (pushZerosR d (pushW01Ones extra Rs)))
          else none
      | (.O01, _) :: _ =>
          if notHeadO1 s.R then stepBrO01 s.L s.R else none
  | .CL =>
      match s.L with
      | (.O01, _) :: _ =>
          if notHeadO1 s.R then stepClChain s.L s.R else none
      | _ => none

def rMeasure : List (OldTokR × ℕ) → ℕ
  | [] => 0
  | (.Z00, _) :: r => 2 + rMeasure r
  | (.W01, _) :: r => 2 + rMeasure r
  | (.W001, d) :: r => 3 * d + 3 + rMeasure r
  | (.O1, d) :: r => d + 1 + rMeasure r

def onesR : List (OldTokR × ℕ) → ℕ
  | [] => 0
  | (.Z00, _) :: r => onesR r
  | (.W01, _) :: r => 1 + onesR r
  | (.W001, d) :: r => d + 1 + onesR r
  | (.O1, d) :: r => d + 1 + onesR r

private abbrev Lex5 :=
  Prod.Lex (· < · : ℕ → ℕ → Prop)
    (Prod.Lex (· < · : ℕ → ℕ → Prop)
      (Prod.Lex (· < · : ℕ → ℕ → Prop)
        (Prod.Lex (· < · : ℕ → ℕ → Prop) (· < · : ℕ → ℕ → Prop))))

def okBase (d0 b : ℕ) : Bool :=
  decide (7 ≤ b) &&
  decide (if d0 % 3 = 0 then 2 * (d0 / 3) + 3 ≤ b else 2 * (d0 / 3) + 5 ≤ b)

def okPeelBr : ℕ → Bool
  | 0 | 1 => true
  | _ => false

def okPeelEr (d0 c : ℕ) (rest : List (OldTokR × ℕ)) (ex : ℕ) : Bool :=
  match ex with
  | 0 | 1 => true
  | _ => decide (rest = [(.W01, 0), (.O1, 0)]) && decide (d0 % 3 = 0) &&
         decide (4 * (2 ^ (d0 / 3) - 1) + 7 ≤ c)

mutual

def okBrNormal (c b : ℕ) (R : List (OldTokR × ℕ)) (fuel : ℕ) : Bool :=
  decide (countO1 R ≤ 2) && decide (3 ≤ c) && decide (7 ≤ b) && notHeadO1 R &&
  match R with
  | [] => okBase 0 b
  | f :: rs =>
      let p := peelZeroR (f :: rs)
      let e := p.1 / 2
      if p.1 % 2 = 0 then
        okEr 0 ((2 ^ e) * (c - 1) - 1) (b + p.1) p.2 fuel
      else
        okBrNormal ((2 ^ (e + 1)) * (c - 1) - 1) (b + p.1 + 1) p.2 fuel
termination_by (fuel, rMeasure R, 0, 0, 1)
decreasing_by all_goals sorry
def okBrEp (j c_sub b_sub : ℕ) (R : List (OldTokR × ℕ)) (fuel : ℕ) : Bool :=
  decide (countO1 R ≤ 2) && decide (7 ≤ b_sub) && decide (1 ≤ c_sub) && notHeadO1 R &&
  match R with
  | [] =>
      let c_grow := (2 ^ (j + 2)) * c_sub - 1
      let b_after := b_sub + 2 * j + 4
      okBrNormal c_grow b_after [] fuel
  | f :: rs =>
      let p := peelZeroR (f :: rs)
      let e := p.1 / 2
      let c_grow := (2 ^ (j + 2 + e)) * c_sub - 1
      let b_after := b_sub + 2 * j + 4 + 2 * e
      if p.1 % 2 = 0 then okBrNormal c_grow b_after p.2 fuel
      else okEr 0 c_grow b_after p.2 fuel
termination_by (fuel, rMeasure R, 0, 0, 2)
decreasing_by all_goals sorry
def okClEp (j c_sub b_sub : ℕ) (R : List (OldTokR × ℕ)) (fuel : ℕ) : Bool :=
  decide (countO1 R ≤ 2) && decide (7 ≤ b_sub) && decide (1 ≤ c_sub) && notHeadO1 R &&
  okEr 0 ((2 ^ (j + 1)) * c_sub - 1) (b_sub + 2 * j + 2) R fuel
termination_by (fuel, rMeasure R + 1, 0, 0, 0)
decreasing_by all_goals sorry
def okErEp (j c_sub b_sub : ℕ) (fuel : ℕ) : Bool :=
  decide (7 ≤ b_sub) && decide (1 ≤ c_sub) &&
  match fuel with
  | 0 => false
  | fuel' + 1 => okClEp j c_sub b_sub [(.Z00, 0), (.W01, 0)] fuel'
termination_by (fuel, 0, 0, 0, 0)
decreasing_by all_goals sorry
def okErO1 (d0 dR c b : ℕ) (rest : List (OldTokR × ℕ)) (fuel : ℕ) : Bool :=
  decide (countO1 rest ≤ 1) && decide (7 ≤ b) && decide (1 ≤ c) && notHeadO1 rest &&
  if d0 = 0 then
    let q := dR / 2
    let nc := (2 ^ (q + 1)) * (c + 1) - 1
    let nb := b + 2 + 2 * q
    if dR % 2 = 0 then okBrNormal nc nb rest fuel
    else okEr 0 nc nb rest fuel
  else if d0 % 2 = 0 then
    let c1 := (2 ^ (d0 / 2 + 1)) * c + 1
    let b1 := b + d0 + 2
    let q := dR / 2
    let nc := (2 ^ q) * (c1 + 1) - 1
    let nb := b1 + 2 * q
    if dR % 2 = 0 then okBrNormal nc nb rest fuel
    else okEr 0 nc nb rest fuel
  else
    let j := (d0 - 1) / 2
    if dR = 0 then okBrEp j c b rest fuel
    else if dR = 1 then
      match rest with
      | [] => okErEp j c b fuel
      | _ :: _ => false
    else false
termination_by (fuel, d0 + dR + 1 + rMeasure rest, c, dR + 1 + onesR rest, 4)
decreasing_by all_goals sorry
def okBrO1 (d0 c b : ℕ) (R : List (OldTokR × ℕ)) (fuel : ℕ) : Bool :=
  decide (countO1 R ≤ 2) && decide (7 ≤ b) && decide (1 ≤ c) && decide (2 ≤ d0) && notHeadO1 R &&
  match R with
  | [] => okBase (d0 - 2) b
  | g :: gs =>
      let p := peelZeroR (g :: gs)
      let R_cl := pushZerosR d0 (pushW01Ones p.1 p.2)
      if okPeelBr p.1 && decide (countO1 R_cl ≤ 2) then
        if c = 1 || c = 3 then
          match fuel with
          | 0 => false
          | fuel' + 1 => okClXs c b R_cl fuel'
        else if h5 : 5 ≤ c then
          if h2 : 2 ≤ d0 then
            let R_er := pushZerosR (d0 - 1) (pushW01Ones p.1 p.2)
            okEr 0 (c - 4) b R_er fuel
          else false
        else false
      else false
termination_by (fuel, d0 + rMeasure R, c, onesR R + 1, 3)
decreasing_by all_goals sorry
def okFr (d0 c b : ℕ) (R : List (OldTokR × ℕ)) (fuel : ℕ) : Bool :=
  decide (countO1 R ≤ 2) && decide (7 ≤ b) && decide (1 ≤ c) && notHeadO1 R &&
  match R with
  | [] => okBase d0 b
  | (.O1, _) :: _ => false
  | (.Z00, _) :: rest => okBrO1 (d0 + 2) c b rest fuel
  | (.W001, d) :: rest => okEr (d0 + 3) c b (peelW001 d rest) fuel
  | (.W01, _) :: (.O1, _) :: _ => true
  | (.W01, _) :: rest => okFr (d0 + 2) c b rest fuel
termination_by (fuel, d0 + rMeasure R, c, onesR R + 1, 4)
decreasing_by all_goals sorry
def okEr (d0 c b : ℕ) (R : List (OldTokR × ℕ)) (fuel : ℕ) : Bool :=
  decide (countO1 R ≤ 2) && decide (7 ≤ b) && decide (1 ≤ c) &&
  match R with
  | [] => okBase d0 b
  | (.W001, d) :: rest => okEr (d0 + 3 * d + 3) c b rest fuel
  | (.W01, _) :: (.O1, _) :: _ => true
  | (.W01, _) :: rest => okFr (d0 + 2) c b rest fuel
  | (.O1, dR) :: rest => okErO1 d0 dR c b rest fuel
  | (.Z00, _dz) :: rest =>
      match rest with
      | [] => false
      | g :: gs =>
          if g.1 = .O1 then false
          else
            let p := peelZeroR (g :: gs)
            let R_cl := pushZerosR (d0 + 2) (pushW01Ones p.1 p.2)
            if okPeelEr d0 c (g :: gs) p.1 && decide (countO1 R_cl ≤ 2) then
              if c = 1 || c = 3 then
                match fuel with
                | 0 => false
                | fuel' + 1 => okClXs c b R_cl fuel'
              else if h5 : 5 ≤ c then
                let R_er := pushZerosR (d0 + 1) (pushW01Ones p.1 p.2)
                okEr 0 (c - 4) b R_er fuel
              else false
            else false
termination_by (fuel, d0 + rMeasure R, c, onesR R, 5)
decreasing_by all_goals sorry
def okClXs (c b : ℕ) (R : List (OldTokR × ℕ)) (fuel : ℕ) : Bool :=
  decide (countO1 R ≤ 2) && decide (7 ≤ b) && notHeadO1 R &&
  match R with
  | [] => false
  | f :: rs =>
      let p := peelZeroR (f :: rs)
      if p.1 ≠ 0 then false
      else if c = 1 then
        let j := (b - 3) / 2
        okEr 0 ((2 ^ (j + 1)) - 1) b (f :: rs) fuel
      else if c = 3 then
        let j := (b - 5) / 2
        okBrNormal ((2 ^ (j + 3)) - 1) (b + 2) p.2 fuel
      else if 5 ≤ c then
        okEr 0 (c - 4) b p.2 fuel
      else false
termination_by (fuel, rMeasure R + 1, 0, 0, 0)
decreasing_by all_goals sorry
end

def compSl : List (TokL × ℕ) → ℕ
  | [] => 0
  | [(.O1, _)] => 0
  | (.O01, d) :: rest => (2 ^ (d + 1)) * (compSl rest + 1) - 1
  | (.O1, d) :: rest => (2 ^ ((d + 1) / 2)) * compSl rest

def validSlTail : List (TokL × ℕ) → Bool
  | [(.O1, d)] => decide (d % 2 = 0)
  | (.O1, d) :: f2 :: rest => decide (d % 2 = 1) && validSlTail (f2 :: rest)
  | (.O01, _) :: f2 :: rest => validSlTail (f2 :: rest)
  | _ => false

def validSlStruct (sl : List (TokL × ℕ)) : Bool :=
  match sl with
  | (.O01, _) :: f2 :: rest =>
      validSlTail (f2 :: rest) && decide (7 ≤ stackBitLen specL sl)
  | _ => false

def isEpL : List (TokL × ℕ) → Bool
  | (.O01, 0) :: (.O1, d1) :: _ :: _ => decide (d1 % 2 = 0)
  | _ => false

def validStateBool (m : WordMode) (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) : Bool :=
  if !noZ00BeforeO1 R || decide (2 < countO1 R) then false
  else
  match L with
  | [] => false
  | [_] => false
  | (.O1, d0) :: xs =>
      if isEpL xs then
        match xs with
        | (.O01, 0) :: (.O1, d1) :: f2 :: r2 =>
            let sl := f2 :: r2
            if !validSlStruct sl then false
            else
              let j := d1 / 2
              let cs := compSl sl
              let bs := stackBitLen specL sl
              match m with
              | .ER => decide (d0 = 0) && decide (R = []) && okErEp j cs bs 2
              | .BR => decide (d0 = 2) && decide (R = []) && okClEp j cs bs [(.Z00, 0), (.W01, 0)] 2
              | _ => false
        | _ => false
      else if !validSlStruct xs then false
      else
        let c := compSl xs
        let b := stackBitLen specL xs
        match m with
        | .ER => okEr d0 c b R 2
        | .FR => okFr d0 c b R 2
        | .BR => okBrO1 d0 c b R 2
        | .CL => false
  | (.O01, d0) :: f1 :: rest =>
      let xs := (.O01, d0) :: f1 :: rest
      if isEpL xs then
        match f1, rest with
        | (.O1, d1), f2 :: r2 =>
            let sl := f2 :: r2
            if !validSlStruct sl then false
            else
              let j := d1 / 2
              let cs := compSl sl
              let bs := stackBitLen specL sl
              match m with
              | .BR => okBrEp j cs bs R 2
              | .CL => okClEp j cs bs R 2
              | _ => false
        | _, _ => false
      else if !validSlStruct xs then false
      else
        let c := compSl xs
        let b := stackBitLen specL xs
        match m with
        | .BR => okBrNormal c b R 2
        | .CL => okClXs c b R 2
        | _ => false

def OldValidState (s : OldSys) : Prop :=
  MergedRunFrames specL s.L ∧ MrgR s.R ∧
  AncR s.R ∧ validStateBool s.mode s.L s.R = true

def isHeadW01O1 : List (OldTokR × ℕ) → Bool
  | (.W01, _) :: (.O1, _) :: _ => true
  | _ => false

def isHeadW001 : List (OldTokR × ℕ) → Bool
  | (.W001, _) :: _ => true
  | _ => false

def isHeadZ00 : List (OldTokR × ℕ) → Bool
  | (.Z00, _) :: _ => true
  | _ => false

inductive TokR where
  | W001
  | Z00
  | W01
  | D011
  | D0011
  deriving DecidableEq, Repr

def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .W001 => [0, 0, 1]
    | .Z00 => [0, 0]
    | .W01 => [0, 1]
    | .D011 => [0, 1, 1]
    | .D0011 => [0, 0, 1, 1]
  stride
    | .W001 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

abbrev Sys := WordSysState WordMode TokL TokR 0 0

abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

def toOldR : List (TokR × ℕ) → List (OldTokR × ℕ)
  | [] => []
  | (.W001, d) :: rest => pushW001 d (toOldR rest)
  | (.Z00, _) :: rest => (.Z00, 0) :: toOldR rest
  | (.W01, _) :: rest => (.W01, 0) :: toOldR rest
  | (.D011, _) :: rest => (.W01, 0) :: (.O1, 0) :: toOldR rest
  | (.D0011, _) :: rest => (.W001, 0) :: (.O1, 0) :: toOldR rest

def toOld (s : Sys) : OldSys :=
  mkOldSys s.mode s.L (toOldR s.R)

def fromOldR : List (OldTokR × ℕ) → Option (List (TokR × ℕ))
  | [] => some []
  | (.Z00, 0) :: rest => (fromOldR rest).map ((.Z00, 0) :: ·)
  | (.W01, 0) :: (.O1, 0) :: rest => (fromOldR rest).map ((.D011, 0) :: ·)
  | (.W01, 0) :: rest => (fromOldR rest).map ((.W01, 0) :: ·)
  | (.W001, d) :: (.O1, 0) :: rest =>
      match d with
      | 0 => (fromOldR rest).map ((.D0011, 0) :: ·)
      | d' + 1 => (fromOldR rest).map (fun r => (.W001, d') :: (.D0011, 0) :: r)
  | (.W001, d) :: rest => (fromOldR rest).map ((.W001, d) :: ·)
  | _ => none

def fromOld (os : OldSys) : Option Sys :=
  (fromOldR os.R).map (mkSys os.mode os.L)

def allO1Zero : List (OldTokR × ℕ) → Bool
  | [] => true
  | (.O1, d) :: rest => decide (d = 0) && allO1Zero rest
  | _ :: rest => allO1Zero rest

def stepUntil : ℕ → OldSys → Option Sys
  | 0, _ => none
  | fuel + 1, os =>
      match oldStepMacro os with
      | none => none
      | some os' =>
          match fromOld os' with
          | some s' => some s'
          | none => stepUntil fuel os'

def stepMacro (s : Sys) : Option Sys :=
  let fuel := match s.mode, s.L, s.R with
    | .ER, (.O1, d0) :: _, [(.Z00, _), (.D011, _)] => 8 * 2 ^ (d0 / 3)
    | _, _, _ => 2
  stepUntil fuel (toOld s)

def ValidState (s : Sys) : Prop :=
  MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧
  AnchoredFrames specR s.R ∧ OldValidState (toOld s)

end BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH

open Nat BusyBeaver

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

namespace BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH

def all2U : List (OldTokR × ℕ) → Bool
  | [] => true
  | [(.O1, 0)] => true
  | [(.W01, 0)] => true
  | (.W001, _) :: rest => all2U rest
  | (.Z00, 0) :: rest =>
      if rest = [(.W01, 0)] then true
      else match rest with
      | [] => false
      | g :: gs =>
          if g.1 = .O1 then false
          else
            let p := peelZeroR (g :: gs)
            decide (p.1 = 0) && all2U p.2
  | _ => false
termination_by R => rMeasure R
decreasing_by all_goals sorry

def endsZW : List (OldTokR × ℕ) → Bool
  | [] => false
  | [(.O1, 0)] => false
  | [(.W01, 0)] => false
  | (.W001, _) :: rest => endsZW rest
  | (.Z00, 0) :: rest =>
      if rest = [(.W01, 0)] then true
      else match rest with
      | [] => false
      | g :: gs => endsZW (peelZeroR (g :: gs)).2
  | _ => false
termination_by R => rMeasure R
decreasing_by all_goals sorry

def keU (k : ℕ) : List (OldTokR × ℕ) → ℕ
  | [] => k
  | [(.O1, 0)] => k
  | [(.W01, 0)] => k + 1
  | (.W001, d) :: rest => keU (k + d + 1) rest
  | (.Z00, 0) :: rest =>
      if rest = [(.W01, 0)] then k + 1
      else match rest with
      | [] => k
      | g :: gs => keU (k + 1) (peelZeroR (g :: gs)).2
  | _ => k
termination_by R => rMeasure R
decreasing_by all_goals sorry

def dropU (k : ℕ) : List (OldTokR × ℕ) → ℕ
  | [] => 0
  | [(.O1, 0)] => 0
  | [(.W01, 0)] => 0
  | (.W001, d) :: rest => dropU (k + d + 1) rest
  | (.Z00, 0) :: rest =>
      if rest = [(.W01, 0)] then 0
      else match rest with
      | [] => 0
      | g :: gs => 4 * 2 ^ k + dropU (k + 1) (peelZeroR (g :: gs)).2
  | _ => 0
termination_by R => rMeasure R
decreasing_by all_goals sorry

private def stripW001 : List (OldTokR × ℕ) → ℕ × List (OldTokR × ℕ)
  | (.W001, d) :: r => (3 * (d + 1), r)
  | r => (0, r)

end BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH

open Nat BusyBeaver

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

namespace BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH

def s0 : Sys := mkSys .BR [(.O01, 2), (.O1, 0)] [(.W001, 0)]

def s1 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 0)] [(.W01, 0)]

def s2 : Sys := mkSys .FR [(.O1, 2), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 0)] []

def s4 : Sys := mkSys .CL [(.O01, 0), (.O1, 1), (.O01, 0), (.O1, 0)] [(.Z00, 0), (.Z00, 0),
    (.W01, 0)]

def s8 : Sys := mkSys .CL [(.O01, 2), (.O1, 0)] [(.Z00, 0), (.D011, 0), (.W01, 0)]

def s9 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 2)] [(.D0011, 0), (.W01, 0)]

def s16 : Sys := mkSys .BR [(.O1, 5), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 2)] []

def s20 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 0), (.O1, 4)] [(.W001, 1)]

def s32 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 3), (.O01, 3), (.O1, 0)] [(.W001, 0),
    (.W01, 0), (.W001, 0)]

def s48 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 1),
    (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0), (.W01, 0)]

def s64 : Sys := mkSys .CL [(.O01, 0), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s80 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1),
    (.O1, 2)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W01, 0)]

def s96 : Sys := mkSys .CL [(.O01, 0), (.O1, 1), (.O01, 2), (.O1, 4)] [(.Z00, 0), (.W01, 0),
    (.W001, 2), (.W01, 0)]

def s112 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 8)] [(.Z00, 0),
    (.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s127 : Sys := mkSys .FR [(.O1, 2), (.O01, 3), (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 2),
    (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s128 : Sys := mkSys .BR [(.O1, 4), (.O01, 3), (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 2),
    (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0)]

def s144 : Sys := mkSys .ER [(.O1, 0), (.O01, 2), (.O1, 1), (.O01, 0), (.O1, 5), (.O01, 2),
    (.O1, 0)] [(.W001, 1), (.W01, 0), (.W01, 0)]

def s160 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 11), (.O01, 2), (.O1, 0)] [(.Z00, 0),
    (.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0), (.W01, 0)]

def s176 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 2), (.O1, 1),
    (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.D011, 0)]

def s192 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 3), (.O1, 1), (.O01, 1),
    (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.W001, 0)]

def s208 : Sys := mkSys .CL [(.O01, 2), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 1),
    (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0),
      (.W001, 1)]

def s224 : Sys := mkSys .CL [(.O01, 3), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1),
    (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.W001, 0)]

def s240 : Sys := mkSys .CL [(.O01, 2), (.O1, 1), (.O01, 1), (.O1, 3), (.O01, 1), (.O1, 1),
    (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)]

def s256 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 5), (.O01, 1),
    (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 1)]

def s272 : Sys := mkSys .ER [(.O1, 15), (.O01, 1), (.O1, 11), (.O01, 1), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] []

def s288 : Sys := mkSys .ER [(.O1, 3), (.O01, 1), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 2),
    (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)]

def s304 : Sys := mkSys .CL [(.O01, 1), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1),
    (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0), (.Z00, 0),
        (.Z00, 0), (.W01, 0)]

def s320 : Sys := mkSys .ER [(.O1, 0), (.O01, 2), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 1)]

def s336 : Sys := mkSys .CL [(.O01, 4), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1),
    (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.W001, 2)]

def s352 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 9), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.W001, 5)]

def s353 : Sys := mkSys .ER [(.O1, 18), (.O01, 1), (.O1, 9), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] []

def s368 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1),
    (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s384 : Sys := mkSys .ER [(.O1, 6), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)]

def s400 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 2), (.O1, 5), (.O01, 0), (.O1, 1),
    (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s416 : Sys := mkSys .ER [(.O1, 0), (.O01, 4), (.O1, 7), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s432 : Sys := mkSys .CL [(.O01, 2), (.O1, 11), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0), (.W001, 3), (.Z00, 0),
      (.Z00, 0), (.W01, 0)]

def s448 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 3),
    (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.W001, 1)]

def s464 : Sys := mkSys .ER [(.O1, 6), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 2),
    (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0)]

def s480 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 1), (.O1, 3),
    (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 2)]

def s496 : Sys := mkSys .ER [(.O1, 0), (.O01, 4), (.O1, 3), (.O01, 1), (.O1, 3), (.O01, 0),
    (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.W001, 2)]

def s512 : Sys := mkSys .CL [(.O01, 2), (.O1, 7), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 1),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0), (.W001, 5)]

def s528 : Sys := mkSys .CL [(.O01, 3), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 0), (.O1, 3),
    (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.W001, 0)]

def s544 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.W001, 1), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s560 : Sys := mkSys .ER [(.O1, 3), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 3), (.O01, 0),
    (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0),
        (.Z00, 0), (.Z00, 0), (.W001, 0)]

def s576 : Sys := mkSys .CL [(.O01, 1), (.O1, 5), (.O01, 0), (.O1, 3), (.O01, 0), (.O1, 3),
    (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.W001, 1), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)]

def s592 : Sys := mkSys .ER [(.O1, 0), (.O01, 2), (.O1, 9), (.O01, 0), (.O1, 3), (.O01, 0),
    (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0),
      (.W001, 2), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)]

def s608 : Sys := mkSys .CL [(.O01, 3), (.O1, 1), (.O01, 2), (.O1, 5), (.O01, 0), (.O1, 1),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0),
      (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s624 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 1),
    (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.W001, 1), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0),
        (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s640 : Sys := mkSys .ER [(.O1, 3), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 0),
    (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0),
        (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s656 : Sys := mkSys .CL [(.O01, 1), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 5),
    (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.W001, 2), (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s672 : Sys := mkSys .ER [(.O1, 0), (.O01, 2), (.O1, 7), (.O01, 0), (.O1, 5), (.O01, 0),
    (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0),
      (.W001, 3), (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s688 : Sys := mkSys .CL [(.O01, 3), (.O1, 1), (.O01, 1), (.O1, 7), (.O01, 0), (.O1, 1),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0),
      (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0)]

def s704 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 7), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.W001, 1), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.W001, 1)]

def s720 : Sys := mkSys .ER [(.O1, 3), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 9), (.O01, 0),
    (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0)]

def s736 : Sys := mkSys .CL [(.O01, 1), (.O1, 5), (.O01, 0), (.O1, 9), (.O01, 0), (.O1, 1),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.W001, 1), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0)]

def s752 : Sys := mkSys .ER [(.O1, 0), (.O01, 2), (.O1, 15), (.O01, 0), (.O1, 1), (.O01, 1),
    (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 2), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.W001, 0)]

def s768 : Sys := mkSys .CL [(.O01, 3), (.O1, 1), (.O01, 5), (.O1, 3), (.O01, 1), (.O1, 1),
    (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.W001, 2)]

def s784 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 4),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.W001, 1), (.Z00, 0), (.Z00, 0),
      (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 1)]

def s800 : Sys := mkSys .ER [(.O1, 3), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 3),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.W001, 2)]

def s816 : Sys := mkSys .CL [(.O01, 1), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 3), (.O1, 3),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.W001, 4)]

def s832 : Sys := mkSys .ER [(.O1, 0), (.O01, 2), (.O1, 7), (.O01, 3), (.O1, 3), (.O01, 1),
    (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 5)]

def s836 : Sys := mkSys .BR [(.O1, 26), (.O01, 1), (.O1, 9), (.O01, 3), (.O1, 3), (.O01, 1),
    (.O1, 1), (.O01, 1), (.O1, 0)] []

def s837 : Sys := mkSys .CL [(.O01, 1), (.O1, 9), (.O01, 3), (.O1, 3), (.O01, 1), (.O1, 1),
    (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s848 : Sys := mkSys .ER [(.O1, 0), (.O01, 3), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 2),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.Z00, 0), (.W01, 0)]

def s864 : Sys := mkSys .CL [(.O01, 2), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1),
    (.O01, 2), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.Z00, 0), (.Z00, 0), (.W001, 0)]

def s880 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 3), (.O01, 2),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.Z00, 0), (.W01, 0)]

def s896 : Sys := mkSys .ER [(.O1, 9), (.O01, 1), (.O1, 5), (.O01, 0), (.O1, 3), (.O01, 2),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s912 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 0), (.O1, 7), (.O01, 2), (.O1, 3),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W001, 3), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s928 : Sys := mkSys .ER [(.O1, 0), (.O01, 3), (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 1),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.W001, 0)]

def s944 : Sys := mkSys .CL [(.O01, 2), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1),
    (.O01, 1), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0),
        (.Z00, 0), (.Z00, 0), (.W001, 0)]

def s960 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 1), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0),
        (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)]

def s976 : Sys := mkSys .ER [(.O1, 9), (.O01, 1), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 1), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.W001, 0)]

def s992 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 0), (.O1, 5), (.O01, 0), (.O1, 1),
    (.O01, 1), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0),
      (.W001, 4), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)]

def s1008 : Sys := mkSys .ER [(.O1, 0), (.O01, 3), (.O1, 1), (.O01, 1), (.O1, 3), (.O01, 1),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0),
        (.Z00, 0), (.W01, 0)]

def s1024 : Sys := mkSys .CL [(.O01, 2), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 3),
    (.O01, 1), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0),
        (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s1040 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 5), (.O01, 1),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0),
        (.Z00, 0), (.W01, 0)]

def s1056 : Sys := mkSys .ER [(.O1, 9), (.O01, 1), (.O1, 5), (.O01, 0), (.O1, 5), (.O01, 1),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s1072 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 0), (.O1, 9), (.O01, 1), (.O1, 3),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W001, 3), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s1088 : Sys := mkSys .ER [(.O1, 0), (.O01, 3), (.O1, 1), (.O01, 3), (.O1, 1), (.O01, 0),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 1), (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s1104 : Sys := mkSys .CL [(.O01, 2), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 2), (.O1, 1),
    (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0),
        (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s1120 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 1),
    (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0),
        (.W001, 1), (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s1136 : Sys := mkSys .ER [(.O1, 9), (.O01, 1), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 1),
    (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 1), (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s1152 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 0), (.O1, 5), (.O01, 1), (.O1, 1),
    (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0),
      (.W001, 5), (.Z00, 0), (.Z00, 0), (.W01, 0)]

def s1168 : Sys := mkSys .ER [(.O1, 0), (.O01, 3), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 1)]

def s1184 : Sys := mkSys .CL [(.O01, 2), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1),
    (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.W01, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0),
        (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0)]

def s1200 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 3), (.O01, 0),
    (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0),
        (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 1)]

def s1216 : Sys := mkSys .ER [(.O1, 9), (.O01, 1), (.O1, 5), (.O01, 0), (.O1, 3), (.O01, 0),
    (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 1)]

def s1232 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 0), (.O1, 7), (.O01, 0), (.O1, 1),
    (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0),
      (.W001, 3), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 1)]

def s1248 : Sys := mkSys .ER [(.O1, 0), (.O01, 3), (.O1, 1), (.O01, 2), (.O1, 3), (.O01, 0),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0),
        (.W001, 0)]

def s1264 : Sys := mkSys .CL [(.O01, 2), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 3),
    (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0),
        (.Z00, 0), (.W01, 0), (.W001, 0)]

def s1280 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 0),
    (.O1, 3), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0),
        (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0)]

def s1296 : Sys := mkSys .ER [(.O1, 9), (.O01, 1), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 3), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0),
        (.W001, 0)]

def s1312 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 0), (.O1, 5), (.O01, 0), (.O1, 3),
    (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0),
      (.W001, 4), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 0)]

def s1328 : Sys := mkSys .ER [(.O1, 0), (.O01, 3), (.O1, 1), (.O01, 1), (.O1, 5), (.O01, 0),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 1)]

def s1344 : Sys := mkSys .CL [(.O01, 2), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 5),
    (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 2)]

def s1360 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 7), (.O01, 0),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 1)]

def s1376 : Sys := mkSys .ER [(.O1, 9), (.O01, 1), (.O1, 5), (.O01, 0), (.O1, 7), (.O01, 0),
    (.O1, 3), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.W001, 1)]

def s1392 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 0), (.O1, 11), (.O01, 0), (.O1, 3),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W001, 3), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.W001, 1)]

def s1408 : Sys := mkSys .ER [(.O1, 0), (.O01, 3), (.O1, 1), (.O01, 4), (.O1, 5), (.O01, 1),
    (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.W001, 3)]

def s1424 : Sys := mkSys .CL [(.O01, 2), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 3), (.O1, 5),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.W01, 0), (.W001, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 2)]

def s1440 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 2),
    (.O1, 5), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.W001, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 3)]

def s1456 : Sys := mkSys .ER [(.O1, 9), (.O01, 1), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 2),
    (.O1, 5), (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0),
      (.W001, 3)]

def s1472 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 0), (.O1, 5), (.O01, 2), (.O1, 5),
    (.O01, 1), (.O1, 1), (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W001, 7)]

def s1477 : Sys := mkSys .BR [(.O1, 29), (.O01, 1), (.O1, 9), (.O01, 2), (.O1, 5), (.O01, 1),
    (.O1, 1), (.O01, 1), (.O1, 0)] []

def s1478 : Sys := mkSys .CL [(.O01, 1), (.O1, 9), (.O01, 2), (.O1, 5), (.O01, 1), (.O1, 1),
    (.O01, 1), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.W001, 0)]

def altFrames : ℕ → List (TokL × ℕ)
  | 0 => [(.O01, 2), (.O1, 0)]
  | n + 1 => (.O01, 0) :: (.O1, 1) :: altFrames n

def s_fam (d : ℕ) : Sys :=
  mkSys .ER [(.O1, 0), (.O01, d + 2), (.O1, 0)] [(.W001, d)]

end BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH

open Nat BusyBeaver

namespace BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

end BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH

