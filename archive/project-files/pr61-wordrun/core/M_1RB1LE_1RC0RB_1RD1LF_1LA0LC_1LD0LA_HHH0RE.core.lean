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

namespace BusyBeaver.M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

inductive WordMode where
  | EL
  | BR
  | AL0
  deriving DecidableEq, Repr

inductive TokL where
  | W001
  | Z00
  | W01
  | D011
  | D0011
  deriving DecidableEq, Repr

inductive TokR where
  | O1
  | O01
  deriving DecidableEq, Repr

def specL : WordStackSpec (Fin 2) TokL 0 where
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

def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .O1 => [1]
    | .O01 => [0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

abbrev Sys := WordSysState WordMode TokL TokR 0 0

abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

abbrev pushW001 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .W001 n L

abbrev pushO1 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .O1 n R

abbrev pushO01 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .O01 n R

def peelW001 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.W001, d) :: rest

def peelO1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.O1, d) :: rest

def peelO01 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.O01, d) :: rest

def prependZ00 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | q + 1, L => (.Z00, 0) :: prependZ00 q L

def bumpZeroL : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.Z00, _) :: rest => (.Z00, 0) :: bumpZeroL rest
  | (.W01, _) :: rest => pushW001 0 rest
  | (.W001, d) :: rest => (.Z00, 0) :: (.W01, 0) :: peelW001 d rest
  | (.D011, _) :: rest => (.D0011, 0) :: rest
  | (.D0011, _) :: rest => (.Z00, 0) :: (.D011, 0) :: rest

def pushZerosL (cnt : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  prependZ00 (cnt / 2) (if cnt % 2 = 1 then bumpZeroL L else L)

def peelZeroL : List (TokL × ℕ) → ℕ × List (TokL × ℕ)
  | [] => (0, [])
  | (.Z00, _) :: rest => (0, bumpZeroL rest)
  | (.W001, d) :: rest => (0, (.W01, 0) :: peelW001 d rest)
  | (.D0011, _) :: rest => (0, (.D011, 0) :: rest)
  | (.W01, _) :: rest => (1, rest)
  | (.D011, _) :: rest => (2, rest)

def push10sR (q : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (_, d) :: rest => (.O1, 0) :: pushO01 (q - 1) (peelO1 d rest)

def finishE (m_ones : ℕ) (Lb : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  if m_ones = 0 then mkSys .EL Lb R
  else
    let q := m_ones / 2
    let R1 := if 1 ≤ q then push10sR q R else R
    if m_ones % 2 = 0 then mkSys .EL Lb R1
    else mkSys .AL0 Lb R1

def stepFromD (m_ones : ℕ) (Lb : List (TokL × ℕ)) : List (TokR × ℕ) → Option Sys
  | (.O1, d) :: [] => some (finishE (m_ones + d) Lb [(.O1, 1)])
  | (.O1, d) :: (.O01, d2) :: r2 =>
      some (finishE (m_ones + d) Lb (pushO1 2 (peelO01 d2 r2)))
  | _ => none

def stepFromC (m_ones : ℕ) (Lb : List (TokL × ℕ)) : List (TokR × ℕ) → Option Sys
  | [] => some (finishE m_ones Lb [(.O1, 1)])
  | (.O01, d) :: rest => stepFromD (m_ones + 1) Lb (pushO1 0 (peelO01 d rest))
  | (.O1, d) :: [] => some (finishE (m_ones + d + 1) Lb [(.O1, 1)])
  | (.O1, d) :: (.O01, d2) :: r2 =>
      stepFromD (m_ones + d + 2) Lb (pushO1 0 (peelO01 d2 r2))
  | (.O1, _) :: (.O1, _) :: _ => none

def stepMacro1 (s : Sys) : Option Sys :=
  match s.mode with
  | .EL =>
      match s.R with
      | (.O1, dR) :: xs =>
          match s.L with
          | [] => some (mkSys .BR (pushZerosL (dR + 2) [(.W01, 0)]) xs)
          | (.W001, d) :: rest => some (mkSys .EL rest ((.O1, dR + 3 * d + 3) :: xs))
          | (.D011, _) :: _ => none
          | (.W01, _) :: rest =>
              let (ex, Ls) := peelZeroL rest
              some (finishE ex Ls ((.O1, dR + 3) :: xs))
          | (.Z00, _) :: rest =>
              let (ex, Ls) := peelZeroL rest
              if ex = 0 then
                some (mkSys .BR (pushZerosL (dR + 2) ((.W01, 0) :: Ls)) xs)
              else if ex = 1 then
                some (mkSys .BR (pushZerosL (dR + 2) ((.D011, 0) :: Ls)) xs)
              else none
          | (.D0011, _) :: rest => some (mkSys .AL0 rest ((.O1, dR + 3) :: xs))
      | _ => none
  | .BR =>
      match s.R with
      | (.O01, d) :: rest => stepFromC 1 s.L (pushO1 0 (peelO01 d rest))
      | _ => none
  | .AL0 =>
      match s.R with
      | (.O1, _) :: _ =>
          let (ex, Ls) := peelZeroL s.L
          stepFromC (ex + 2) Ls s.R
      | _ => none

def stepMacro (s : Sys) : Option Sys :=
  if decide (4 ≤ s.L.length) && decide (13 ≤ s.L.length + s.R.length) &&
      decide (topFrameBitLen specL s.L ≤ 3) && decide (topFrameBitLen specR s.R ≤ 3) then
    match iterWordMacro stepMacro1 8 s with
    | some s8 => some s8
    | none => stepMacro1 s
  else stepMacro1 s

def lMeasure : List (TokL × ℕ) → ℕ
  | [] => 0
  | (.Z00, _) :: r => 2 + lMeasure r
  | (.W01, _) :: r => 2 + lMeasure r
  | (.D011, _) :: r => 3 + lMeasure r
  | (.D0011, _) :: r => 4 + lMeasure r
  | (.W001, d) :: r => 3 * d + 3 + lMeasure r

def onesL : List (TokL × ℕ) → ℕ
  | [] => 0
  | (.Z00, _) :: r => onesL r
  | (.W01, _) :: r => 1 + onesL r
  | (.W001, d) :: r => d + 1 + onesL r
  | (.D011, _) :: r => 2 + onesL r
  | (.D0011, _) :: r => 2 + onesL r

def all2L : List (TokL × ℕ) → Bool
  | [] => true
  | (.W001, _) :: r1 => all2L r1
  | (.Z00, _) :: (.Z00, _) :: (.W01, _) :: r3 => all2L r3
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W001, _) :: r4 => all2L r4
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.Z00, d4) :: r4 => all2L ((.Z00, d4) :: r4)
  | _ => false

def kAfterAll2 : ℕ → List (TokL × ℕ) → ℕ
  | k, [] => k
  | k, (.W001, d) :: r1 => kAfterAll2 (k + d + 1) r1
  | k, (.Z00, _) :: (.Z00, _) :: (.W01, _) :: r3 => kAfterAll2 (k + 2) r3
  | k, (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W001, d3) :: r4 => kAfterAll2 (k + d3 + 3) r4
  | k, (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.Z00, d4) :: r4 =>
      kAfterAll2 (k + 2) ((.Z00, d4) :: r4)
  | k, _ => k

def dropAll2 : ℕ → List (TokL × ℕ) → ℕ
  | _, [] => 0
  | k, (.W001, d) :: r1 => dropAll2 (k + d + 1) r1
  | k, (.Z00, _) :: (.Z00, _) :: (.W01, _) :: r3 => 8 * (2 ^ k) + dropAll2 (k + 2) r3
  | k, (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W001, d3) :: r4 =>
      24 * (2 ^ k) + dropAll2 (k + d3 + 3) r4
  | k, (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.Z00, d4) :: r4 =>
      24 * (2 ^ k) + dropAll2 (k + 2) ((.Z00, d4) :: r4)
  | _, _ => 0

def okAll2Core (k c b : ℕ) (L : List (TokL × ℕ)) : Bool :=
  decide (2 * kAfterAll2 k L + 3 ≤ b) &&
  decide (dropAll2 k L < c) &&
  decide (c + 8 * (2 ^ kAfterAll2 k L) ≤ dropAll2 k L + 4 * (2 ^ ((b - 1) / 2)))

def okElOnes (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnAl0 : ℕ → ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnZ : ℕ → ℕ → List (TokL × ℕ) → Bool) :
    ℕ → ℕ → ℕ → ℕ → List (TokL × ℕ) → Bool
  | 0, _, _, _, _ => false
  | o_fuel + 1, k, c, b, L =>
      if c < 3 || c % 4 ≠ 3 || b < 7 || b % 2 ≠ 1 then false
      else
        match L with
        | [] =>
            if okAll2Core k c b [] then true
            else if (c = 3 || c = 7) && decide (2 * k + 3 ≤ b) then
              fnBr c b (pushZerosL (3 * k + 2) [(.W01, 0)])
            else false
        | (.W001, d0) :: rest =>
            okElOnes fnBr fnAl0 fnZ o_fuel (k + d0 + 1) c b rest
        | (.D011, _) :: _ => true
        | (.W01, _) :: [] =>
            if !(decide (2 * k + 3 ≤ b)) then false
            else if okAll2Core (k + 1) c b [] then true
            else if (c = 3 || c = 7) && decide (2 * (k + 1) + 3 ≤ b) then
              fnBr c b (pushZerosL (3 * (k + 1) + 2) [(.W01, 0)])
            else false
        | (.W01, _) :: g :: gs =>
            if !(decide (2 * k + 3 ≤ b)) then false
            else
              let p := peelZeroL (g :: gs)
              if p.1 = 0 then okElOnes fnBr fnAl0 fnZ o_fuel (k + 1) c b p.2
              else if p.1 = 1 then fnAl0 (3 * k + 3) c b p.2
              else false
        | (.D0011, _) :: rest =>
            decide (2 * k + 3 ≤ b) && fnAl0 (3 * k + 3) c b rest
        | (.Z00, d0) :: rest =>
            match rest with
            | [] => false
            | g :: gs =>
                if all2L ((.Z00, d0) :: g :: gs) && decide (dropAll2 k ((.Z00, d0) :: g :: gs)
                  < c) then
                  okAll2Core k c b ((.Z00, d0) :: g :: gs)
                else if c = 3 || c = 7 then
                  if decide (2 * k + 3 ≤ b) then
                    let p := peelZeroL (g :: gs)
                    if p.1 = 0 then
                      fnBr c b (pushZerosL (3 * k + 2) ((.W01, 0) :: p.2))
                    else if p.1 = 1 then
                      fnBr c b (pushZerosL (3 * k + 2) ((.D011, 0) :: p.2))
                    else false
                  else false
                else if decide (11 ≤ c) && decide (2 * k + 3 ≤ b) then
                  let p := peelZeroL (g :: gs)
                  if p.1 = 0 then
                    fnZ (c - 8) b (pushZerosL (3 * k + 1) ((.W01, 0) :: p.2))
                  else if p.1 = 1 then
                    fnZ (c - 8) b (pushZerosL (3 * k + 1) ((.D011, 0) :: p.2))
                  else false
                else false

def okElC (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnAl0 : ℕ → ℕ → ℕ → List (TokL × ℕ) → Bool) :
    ℕ → ℕ → ℕ → ℕ → List (TokL × ℕ) → Bool
  | 0, _, _, _, _ => false
  | c_fuel + 1, k, c, b, L =>
      okElOnes fnBr fnAl0 (fun c' b' L' => okElC fnBr fnAl0 c_fuel 0 c' b' L')
        (onesL L + 1) k c b L

def okAl0Fuel (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) :
    ℕ → ℕ → ℕ → ℕ → List (TokL × ℕ) → Bool
  | 0, _, _, _, _ => false
  | al_fuel + 1, dR, c, b, L =>
      if c = 0 || c % 2 = 0 || b < 5 || b % 2 ≠ 1 then false
      else
        let fnAl0Next := okAl0Fuel fnBr al_fuel
        let fnElNext := fun c' b' L' => okElC fnBr fnAl0Next (c' / 8 + 1) 0 c' b' L'
        let p := peelZeroL L
        if c = 1 then
          if dR ≠ 0 then false
          else
            let tot := p.1 + b + 2
            let q := tot / 2
            let c_o := (2 ^ q) - 1
            let b_o := 2 * q + 1
            if tot % 2 = 0 then
              decide (7 ≤ b_o) && fnElNext c_o b_o p.2
            else
              match L with
              | [] =>
                  decide (3 ≤ c_o && c_o % 4 = 3 && 5 ≤ b_o) &&
                    fnElNext (2 * c_o - 3) (b_o + 2) []
              | f_hd :: r_tl => fnAl0Next 0 c_o b_o (peelZeroL (f_hd :: r_tl)).2
        else if c % 4 = 1 then
          if dR ≠ 0 || b < 7 then false
          else
            let tot := p.1 + 2
            let q_s := tot / 2
            let c_o := (2 ^ q_s) * (c - 1) - 1
            let b_o := b + 2 * q_s
            if tot % 2 = 0 then
              decide (7 ≤ b_o) && fnElNext c_o b_o p.2
            else
              match L with
              | [] =>
                  decide (3 ≤ c_o && c_o % 4 = 3 && 5 ≤ b_o) &&
                    fnElNext (2 * c_o - 3) (b_o + 2) []
              | f_hd :: r_tl => fnAl0Next 0 c_o b_o (peelZeroL (f_hd :: r_tl)).2
        else
          if 0 < dR && b < 7 then false
          else
            let tot := dR + p.1 + 4
            let q := tot / 2
            let c_o := (2 ^ q) * ((c - 1) / 2) - 1
            let b_o := b + 2 * q - 2
            if tot % 2 = 0 then
              decide (7 ≤ b_o) && fnElNext c_o b_o p.2
            else
              match L with
              | [] =>
                  decide (3 ≤ c_o && c_o % 4 = 3 && 5 ≤ b_o) &&
                    fnElNext (2 * c_o - 3) (b_o + 2) []
              | f_hd :: r_tl => fnAl0Next 0 c_o b_o (peelZeroL (f_hd :: r_tl)).2

def okAl0Ar (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (dR c b : ℕ) (L : List (TokL × ℕ)) : Bool :=
  okAl0Fuel fnBr (dR + lMeasure L + 1) dR c b L

def okElAr (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (k c b : ℕ) (L : List (TokL × ℕ)) : Bool :=
  okElC fnBr (okAl0Ar fnBr) (c / 8 + 1) k c b L

def okBrAr (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (c b : ℕ) (L : List (TokL × ℕ)) : Bool :=
  if c < 3 || c % 4 ≠ 3 || b < 7 || b % 2 ≠ 1 then false
  else if c = 3 then
    let j := (b - 5) / 2
    okElAr fnBr 0 ((2 ^ (j + 2)) - 1) b L
  else
    okAl0Ar fnBr 0 ((c - 5) / 2) (b - 2) L

def fnBrOfAr : ℕ → (ℕ → ℕ → List (TokL × ℕ) → Bool)
  | 0 => fun _ _ _ => false
  | ar + 1 => okBrAr (fnBrOfAr ar)

def okBr (c b : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) : Bool :=
  okBrAr (fnBrOfAr ar) c b L

def okAl0 (dR c b : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) : Bool :=
  okAl0Ar (fnBrOfAr ar) dR c b L

def okEl (k c b : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) : Bool :=
  okElAr (fnBrOfAr ar) k c b L

def compSl : List (TokR × ℕ) → ℕ
  | [] => 0
  | [(.O1, _)] => 0
  | (.O01, d) :: rest => (2 ^ (d + 1)) * (compSl rest + 1) - 1
  | (.O1, d) :: rest => (2 ^ ((d + 1) / 2)) * compSl rest

def validSlTail : List (TokR × ℕ) → Bool
  | [(.O1, d)] => decide (d % 2 = 0)
  | (.O1, d) :: f2 :: rest => decide (d % 2 = 1) && validSlTail (f2 :: rest)
  | (.O01, _) :: f2 :: rest => validSlTail (f2 :: rest)
  | _ => false

def validSl0 : List (TokR × ℕ) → Bool
  | (.O01, d0) :: f1 :: rest =>
      validSlTail (f1 :: rest) && decide (5 ≤ stackBitLen specR ((.O01, d0) :: f1 :: rest))
  | _ => false

def validSl1 : List (TokR × ℕ) → Bool
  | (.O01, d0) :: f1 :: rest =>
      decide (1 ≤ d0) && validSlTail (f1 :: rest) &&
        decide (7 ≤ stackBitLen specR ((.O01, d0) :: f1 :: rest))
  | _ => false

def validStateBool (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Bool :=
  match m with
  | .EL =>
      match R with
      | (.O1, dR) :: xs =>
          decide (dR % 3 = 0) && validSl1 xs &&
            okEl (dR / 3) (compSl xs) (stackBitLen specR xs) L 2
      | _ => false
  | .BR => validSl1 R && okBr (compSl R) (stackBitLen specR R) L 2
  | .AL0 =>
      match R with
      | (.O1, 0) :: xs => validSl0 xs && okAl0 0 (compSl xs) (stackBitLen specR xs) L 2
      | (.O1, dR + 1) :: xs =>
          decide ((dR + 1) % 3 = 0) && validSl1 xs &&
            okAl0 (dR + 1) (compSl xs) (stackBitLen specR xs) L 2
      | _ => false

def ValidState (s : Sys) : Prop :=
  MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧
  AnchoredFrames specL s.L ∧ validStateBool s.mode s.L s.R = true

private def qd (m d : ℕ) (T : List (TokL × ℕ)) : List (TokL × ℕ) :=
  pushZerosL (3 * m + 1) ((.W01, 0) :: peelW001 d T)

def altFrames : ℕ → List (TokR × ℕ)
  | 0 => [(.O01, 2), (.O1, 0)]
  | D + 1 => (.O01, 1) :: (.O1, 1) :: altFrames D

private def forceNatSys (n : ℕ) (k : ℕ → Option Sys) : Option Sys :=
  Nat.rec none (fun v _ => k v) (Nat.succ n)

private def forceFramesL : List (TokL × ℕ) → (List (TokL × ℕ) → Option Sys) → Option Sys
  | [], k => k []
  | (t, d) :: xs, k =>
      TokL.casesOn t
        (forceNatSys d fun d' => forceFramesL xs fun xs' => k ((.W001, d') :: xs'))
        (forceNatSys d fun d' => forceFramesL xs fun xs' => k ((.Z00, d') :: xs'))
        (forceNatSys d fun d' => forceFramesL xs fun xs' => k ((.W01, d') :: xs'))
        (forceNatSys d fun d' => forceFramesL xs fun xs' => k ((.D011, d') :: xs'))
        (forceNatSys d fun d' => forceFramesL xs fun xs' => k ((.D0011, d') :: xs'))

private def forceFramesR : List (TokR × ℕ) → (List (TokR × ℕ) → Option Sys) → Option Sys
  | [], k => k []
  | (t, d) :: xs, k =>
      TokR.casesOn t
        (forceNatSys d fun d' => forceFramesR xs fun xs' => k ((.O1, d') :: xs'))
        (forceNatSys d fun d' => forceFramesR xs fun xs' => k ((.O01, d') :: xs'))

private def forceSys (s : Sys) : Option Sys :=
  WordMode.casesOn s.mode
    (forceFramesL s.L fun L' => forceFramesR s.R fun R' => some (mkSys .EL L' R'))
    (forceFramesL s.L fun L' => forceFramesR s.R fun R' => some (mkSys .BR L' R'))
    (forceFramesL s.L fun L' => forceFramesR s.R fun R' => some (mkSys .AL0 L' R'))

private def iterFast : ℕ → Sys → Option Sys
  | 0, s => some s
  | n + 1, s =>
      match stepMacro s with
      | none => none
      | some s1 =>
          match forceSys s1 with
          | none => none
          | some s1' => iterFast n s1'

private def beqMode : WordMode → WordMode → Bool
  | .EL, .EL | .BR, .BR | .AL0, .AL0 => true
  | _, _ => false

private def beqTokL : TokL → TokL → Bool
  | .W001, .W001 | .Z00, .Z00 | .W01, .W01 | .D011, .D011 | .D0011, .D0011 => true
  | _, _ => false

private def beqTokR : TokR → TokR → Bool
  | .O1, .O1 | .O01, .O01 => true
  | _, _ => false

private def beqFramesL : List (TokL × ℕ) → List (TokL × ℕ) → Bool
  | [], [] => true
  | (t1, d1) :: xs1, (t2, d2) :: xs2 =>
      beqTokL t1 t2 && Nat.beq d1 d2 && beqFramesL xs1 xs2
  | _, _ => false

private def beqFramesR : List (TokR × ℕ) → List (TokR × ℕ) → Bool
  | [], [] => true
  | (t1, d1) :: xs1, (t2, d2) :: xs2 =>
      beqTokR t1 t2 && Nat.beq d1 d2 && beqFramesR xs1 xs2
  | _, _ => false

private def beqOptSys : Option Sys → Option Sys → Bool
  | some a, some b => beqMode a.mode b.mode && beqFramesL a.L b.L && beqFramesR a.R b.R
  | none, none => true
  | _, _ => false

def s0 : Sys := mkSys .EL [(.W01, 0)] [(.O1, 0), (.O01, 1), (.O1, 2)]

def s2 : Sys := mkSys .BR [(.Z00, 0), (.Z00, 0), (.W001, 0)] [(.O01, 1), (.O1, 2)]

def s5 : Sys := mkSys .AL0 [(.Z00, 0), (.W01, 0), (.Z00, 0), (.W01, 0)] [(.O1, 0), (.O01, 0),
    (.O1, 2)]

def s15 : Sys := mkSys .BR [(.Z00, 0), (.D011, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)] [(.O01, 3),
    (.O1, 0)]

def s17 : Sys := mkSys .EL [(.D0011, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)] [(.O1, 0), (.O01, 2),
    (.O1, 2)]

def s36 : Sys := mkSys .EL [(.W001, 1)] [(.O1, 0), (.O01, 1), (.O1, 3), (.O01, 3), (.O1, 4)]

def s64 : Sys := mkSys .EL [(.W001, 3)] [(.O1, 0), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 3),
    (.O01, 0), (.O1, 4)]

def s154 : Sys := mkSys .EL [(.W001, 5)] [(.O1, 0), (.O01, 2), (.O1, 3), (.O01, 0), (.O1, 1),
    (.O01, 0), (.O1, 3), (.O01, 3), (.O1, 0)]

def s155 : Sys := mkSys .EL [] [(.O1, 18), (.O01, 2), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 3), (.O01, 3), (.O1, 0)]

def s547 : Sys := mkSys .EL [] [(.O1, 27), (.O01, 2), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 0), (.O1, 0)]

def s548 : Sys := mkSys .BR [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
    (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W001, 0)] [(.O01, 2), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 2),
        (.O1, 1), (.O01, 0), (.O1, 0)]

def s995 : Sys := mkSys .EL [] [(.O1, 30), (.O01, 2), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 3), (.O1, 2)]

def s996 : Sys := mkSys .BR [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
    (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.W01, 0)] [(.O01, 2), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0),
        (.O1, 1), (.O01, 3), (.O1, 2)]

def s1444 : Sys := mkSys .BR [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
    (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W001, 1)] [(.O01, 2), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 2),
        (.O1, 4)]

def s1893 : Sys := mkSys .BR [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
    (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)] [(.O01, 1), (.O1, 5), (.O01, 0), (.O1, 1),
        (.O01, 0), (.O1, 1), (.O01, 5), (.O1, 0)]

def s_fam (d : ℕ) : Sys := mkSys .EL [(.W001, d)] [(.O1, 0), (.O01, d + 4), (.O1, 0)]

end BusyBeaver.M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE

open Nat BusyBeaver

namespace BusyBeaver.M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

end BusyBeaver.M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE

