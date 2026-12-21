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

namespace BusyBeaver.M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

inductive WordMode where
  | DL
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

def finishA (m_ones : ℕ) (Lb : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  let q := m_ones / 2
  if m_ones % 2 = 1 then
    let R2 := if q = 0 then pushO1 0 R else pushO1 0 (pushO01 (q - 1) R)
    mkSys .DL Lb R2
  else
    let R2 := if q ≤ 1 then pushO1 0 R else pushO1 0 (pushO01 (q - 2) R)
    mkSys .AL0 Lb R2

def stepFromC (m_ones : ℕ) (Lb : List (TokL × ℕ)) : List (TokR × ℕ) → Option Sys
  | [] => some (finishA m_ones Lb [(.O1, 0)])
  | (.O01, d) :: rest => some (finishA m_ones Lb (pushO1 1 (peelO01 d rest)))
  | (.O1, d) :: [] => some (finishA (m_ones + d + 1) Lb [(.O1, 0)])
  | (.O1, d) :: (.O01, d2) :: rest =>
      some (finishA (m_ones + d + 1) Lb (pushO1 1 (peelO01 d2 rest)))
  | (.O1, _) :: (.O1, _) :: _ => none

def stepMacro1 (s : Sys) : Option Sys :=
  match s.mode with
  | .DL =>
      match s.R with
      | (.O1, dR) :: xs =>
          match s.L with
          | [] => some (mkSys .BR (pushZerosL (dR + 2) [(.W01, 0)]) xs)
          | (.W001, d) :: rest => some (mkSys .DL rest ((.O1, dR + 3 * d + 3) :: xs))
          | (.D0011, _) :: rest => some (mkSys .AL0 rest ((.O1, dR + 3) :: xs))
          | (.D011, _) :: rest => stepFromC 2 rest ((.O1, dR + 1) :: xs)
          | (.W01, _) :: rest =>
              let p1 := peelZeroL rest
              if p1.1 ≠ 0 then none
              else
                let p2 := peelZeroL p1.2
                if p2.1 = 0 then
                  let p3 := peelZeroL p2.2
                  if p3.1 = 0 then some (mkSys .DL p3.2 ((.O1, dR + 5) :: xs))
                  else if p3.1 = 1 then some (mkSys .AL0 p3.2 ((.O1, dR + 5) :: xs))
                  else none
                else if p2.1 = 1 then
                  stepFromC 1 (bumpZeroL p2.2) ((.O1, dR + 3) :: xs)
                else if p2.1 = 2 then
                  stepFromC 1 ((.W01, 0) :: p2.2) ((.O1, dR + 3) :: xs)
                else none
          | (.Z00, _) :: rest =>
              let p := peelZeroL rest
              if p.1 = 0 then
                some (mkSys .BR (pushZerosL (dR + 2) ((.W01, 0) :: p.2)) xs)
              else if p.1 = 1 then
                some (mkSys .BR (pushZerosL (dR + 2) ((.D011, 0) :: p.2)) xs)
              else none
      | _ => none
  | .BR =>
      match s.R with
      | (.O01, d) :: rest => stepFromC 1 s.L (pushO1 0 (peelO01 d rest))
      | _ => none
  | .AL0 =>
      match s.R with
      | (.O1, _) :: _ =>
          let p := peelZeroL s.L
          stepFromC (p.1 + 2) p.2 s.R
      | _ => none

def iterFastStep1 : ℕ → Sys → Option Sys
  | 0, s => some s
  | k + 1, s =>
      match stepMacro1 s with
      | none => none
      | some s1 =>
          if decide (18 ≤ topFrameBitLen specL s1.L) ||
              decide (18 ≤ topFrameBitLen specR s1.R) then
            some s1
          else
            iterFastStep1 k s1

def stepMacro (s : Sys) : Option Sys :=
  if decide (4 ≤ s.L.length) && decide (13 ≤ s.L.length + s.R.length) &&
      decide (topFrameBitLen specL s.L ≤ 3) && decide (topFrameBitLen specR s.R ≤ 3) then
    match iterFastStep1 16 s with
    | some s16 => some s16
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

def splitAll2Aux : ℕ → ℕ → List (TokL × ℕ) → ℕ × ℕ × List (TokL × ℕ)
  | k, dr, [] => (k, dr, [])
  | k, dr, (.W001, d0) :: rest => splitAll2Aux (k + d0 + 1) dr rest
  | k, dr, (.Z00, _) :: (.Z00, _) :: (.W01, _) :: rest =>
      splitAll2Aux (k + 2) (dr + 4 * (2 ^ k)) rest
  | k, dr, (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W001, d3) :: rest =>
      splitAll2Aux (k + d3 + 3) (dr + 12 * (2 ^ k)) rest
  | k, dr, (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.Z00, d4) :: rest =>
      splitAll2Aux (k + 2) (dr + 12 * (2 ^ k)) ((.Z00, d4) :: rest)
  | k, dr, [(.Z00, _), (.W001, 0)] =>
      (k + 1, dr + 4 * (2 ^ k), [(.W01, 0)])
  | k, dr, [(.Z00, _), (.Z00, _), (.Z00, _), (.W01, _)] =>
      (k + 2, dr + 12 * (2 ^ k), [(.W01, 0)])
  | k, dr, L => (k, dr, L)

def splitAll2 (k : ℕ) (L : List (TokL × ℕ)) : ℕ × ℕ × List (TokL × ℕ) :=
  splitAll2Aux k 0 L

def okAll2Core (k c b : ℕ) : Bool :=
  decide (2 * k + 3 ≤ b) &&
  decide (0 < c) &&
  decide (c + 4 * (2 ^ k) ≤ 2 * (2 ^ ((b - 1) / 2)))

def okCoreMod2 (k c b : ℕ) : Bool :=
  let P := 2 ^ ((b - 1) / 2)
  let s := 3 * c + 8 * (2 ^ k)
  decide (7 ≤ b) &&
  decide (2 * k + 5 ≤ b) &&
  decide (s < 4 * P) &&
  (decide (2 * P < s) ||
   decide (2 * s < P) ||
   (decide (1 ≤ k) && (decide (c % 16 = 9) || decide (c % 16 = 15))) ||
   (decide (2 ≤ k) &&
     (decide (c % 32 = 27) ||
      (decide (b = 19) &&
        ((decide (k = 2) && decide (c = 299)) ||
         (decide (k = 4) && decide (c = 267)) ||
         (decide (k = 6) && decide (c = 139)))))))

def okCoreMod1 (k c b : ℕ) : Bool :=
  let P := 2 ^ ((b - 1) / 2)
  decide (2 * k + 3 ≤ b) &&
  (decide (8 * (2 ^ k) < c) ||
   (decide (b ≤ 2 * k + 5) && decide (c % 4 = 1) && decide (2 * P < 3 * c) && decide (c < P)))

def okEmptyCore (dR c b : ℕ) : Bool :=
  if dR % 3 = 0 then okAll2Core (dR / 3) c b
  else if dR % 3 = 1 then okCoreMod1 (dR / 3) c b
  else okCoreMod2 (dR / 3) c b

def okAll2Shortcut (k c b : ℕ) (L : List (TokL × ℕ)) : Bool :=
  let res := splitAll2 k L
  let kf := res.1
  let dr := res.2.1
  let tail := res.2.2
  if !(decide (dr < c)) then false
  else
    match tail with
    | [] => okAll2Core kf (c - dr) b
    | (.W01, _) :: [] => okCoreMod2 (kf + 1) (c - dr) b
    | (.W01, _) :: g :: gs =>
        decide ((peelZeroL (g :: gs)).1 ≠ 0) && decide (2 * kf + 3 ≤ b)
    | _ => false

def okDlOnes (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnAl0 : ℕ → Bool → ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnAl0E : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnDl0 : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnZ : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnZ0 : ℕ → ℕ → List (TokL × ℕ) → Bool) :
    ℕ → ℕ → ℕ → ℕ → List (TokL × ℕ) → Bool
  | 0, _, _, _, _ => false
  | o_fuel + 1, dR, c, b, L =>
      if c < 1 || c % 2 ≠ 1 || b < 5 || b % 2 ≠ 1 then false
      else
        let k := dR / 3
        match L with
        | [] =>
            if okEmptyCore dR c b then true
            else if (c = 1 || c = 3) && decide (2 * k + 3 ≤ b) then
              fnBr c b (pushZerosL (dR + 2) [(.W01, 0)])
            else if decide (5 ≤ c) && decide (2 * k + 3 ≤ b) then
              fnZ0 (c - 4) b (pushZerosL (dR + 1) [(.W01, 0)])
            else false
        | (.W001, d0) :: rest =>
            okDlOnes fnBr fnAl0 fnAl0E fnDl0 fnZ fnZ0 o_fuel (dR + 3 * d0 + 3) c b rest
        | (.D0011, _) :: rest =>
            fnAl0 (dR + 3) false c b rest
        | (.D011, _) :: rest =>
            let m_ones := dR + 4
            let q := m_ones / 2
            let cn := (2 ^ q) * c - 1
            let bn := b + 2 * q
            if m_ones % 2 = 1 then fnDl0 cn bn rest
            else fnAl0E cn bn rest
        | (.W01, _) :: rest =>
            let p1 := peelZeroL rest
            if p1.1 ≠ 0 then true
            else
              let p2 := peelZeroL p1.2
              if p2.1 = 0 then
                let p3 := peelZeroL p2.2
                if p3.1 = 0 then
                  okDlOnes fnBr fnAl0 fnAl0E fnDl0 fnZ fnZ0 o_fuel (dR + 5) c b p3.2
                else if p3.1 = 1 then
                  fnAl0 (dR + 5) false c b p3.2
                else false
              else if p2.1 = 1 || p2.1 = 2 then
                let Lnext := if p2.1 = 1 then bumpZeroL p2.2 else (.W01, 0) :: p2.2
                let m_ones := dR + 5
                let q := m_ones / 2
                let cn := (2 ^ q) * c - 1
                let bn := b + 2 * q
                if m_ones % 2 = 1 then fnDl0 cn bn Lnext
                else fnAl0E cn bn Lnext
              else false
        | (.Z00, d0) :: rest =>
            match rest with
            | [] => false
            | g :: gs =>
                if dR % 3 = 0 && okAll2Shortcut k c b ((.Z00, d0) :: g :: gs) then true
                else if c = 1 || c = 3 then
                  if decide (2 * k + 3 ≤ b) then
                    let p := peelZeroL (g :: gs)
                    if p.1 = 0 then
                      fnBr c b (pushZerosL (dR + 2) ((.W01, 0) :: p.2))
                    else if p.1 = 1 then
                      fnBr c b (pushZerosL (dR + 2) ((.D011, 0) :: p.2))
                    else false
                  else false
                else if decide (5 ≤ c) && decide (2 * k + 3 ≤ b) then
                  let p := peelZeroL (g :: gs)
                  if p.1 = 0 then
                    fnZ (c - 4) b (pushZerosL (dR + 1) ((.W01, 0) :: p.2))
                  else if p.1 = 1 then
                    fnZ (c - 4) b (pushZerosL (dR + 1) ((.D011, 0) :: p.2))
                  else false
                else false

def okDlC (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnAl0 : ℕ → Bool → ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnAl0E : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnDl0 : ℕ → ℕ → List (TokL × ℕ) → Bool) :
    ℕ → ℕ → ℕ → ℕ → List (TokL × ℕ) → Bool
  | 0, _, _, _, _ => false
  | c_fuel + 1, dR, c, b, L =>
      okDlOnes fnBr fnAl0 fnAl0E fnDl0
        (fun c' b' L' => okDlC fnBr fnAl0 fnAl0E fnDl0 c_fuel 0 c' b' L')
        (fun c' b' L' =>
          okDlC fnBr (fun _ _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
            c_fuel 0 c' b' L')
        (onesL L + 1) dR c b L

def okDlNil (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (dR c b : ℕ) : Bool :=
  okDlC fnBr (fun _ _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
    (c / 4 + 1) dR c b []

def okStepTriple (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) :
    ℕ → (ℕ → ℕ → ℕ → List (TokL × ℕ) → Bool) ×
        (ℕ → ℕ → List (TokL × ℕ) → Bool) ×
        (ℕ → Bool → ℕ → ℕ → List (TokL × ℕ) → Bool)
  | 0 => (fun _ _ _ _ => false, fun _ _ _ => false, fun _ _ _ _ _ => false)
  | af + 1 =>
      let prev := okStepTriple fnBr af
      let fDl := fun dR c b L =>
        okDlC fnBr prev.2.2 prev.2.1 (fun c' b' L' => prev.1 0 c' b' L') (c / 4 + 1) dR c b L
      let fAl0E := fun c_al b_al L =>
        if c_al < 1 || c_al % 2 ≠ 1 || b_al < 5 || b_al % 2 ≠ 1 then false
        else
          let p := peelZeroL L
          if c_al = 1 then
            let M := (b_al - 1) / 2
            let c1 := (2 ^ (M + 1)) - 1
            let b1 := b_al + 2
            if p.1 = 0 then
              match L with
              | [] => okDlNil fnBr 0 (c1 - 2) b1
              | _ :: _ => prev.2.1 c1 b1 p.2
            else if p.1 = 1 then
              prev.1 0 c1 b1 p.2
            else if p.1 = 2 then
              let c2 := (2 ^ (M + 2)) - 1
              let b2 := b_al + 4
              match p.2 with
              | [] => okDlNil fnBr 0 (c2 - 2) b2
              | g :: gs => prev.2.1 c2 b2 (g :: gs)
            else false
          else
            if p.1 = 0 then
              match L with
              | [] => okDlNil fnBr 0 (c_al - 2) b_al
              | _ :: _ => prev.1 0 (c_al - 2) b_al p.2
            else if p.1 = 1 then
              let c1 := 2 * c_al - 3
              let b1 := b_al + 2
              match p.2 with
              | [] => okDlNil fnBr 0 (c1 - 2) b1
              | g :: gs => prev.2.1 c1 b1 (g :: gs)
            else if p.1 = 2 then
              prev.1 0 (2 * c_al - 3) (b_al + 2) p.2
            else false
      let fAl0 := fun dR xs_empty c_xs b_xs L =>
        if xs_empty then
          if dR % 2 ≠ 1 || dR + 2 < 5 then false
          else fAl0E 1 (dR + 2) L
        else if dR % 2 = 0 then
          if c_xs < 1 || c_xs % 2 ≠ 1 || b_xs < 3 || b_xs % 2 ≠ 1 then false
          else fAl0E ((2 ^ (dR / 2 + 1)) * c_xs + 1) (b_xs + dR + 2) L
        else
          if c_xs < 1 || c_xs % 2 ≠ 1 || b_xs < 3 || b_xs % 2 ≠ 1 then false
          else
            let p := peelZeroL L
            let m_ones := dR + p.1 + 3
            let q := m_ones / 2
            let cn := (2 ^ q) * c_xs - 1
            let bn := b_xs + 2 * q
            if m_ones % 2 = 1 then
              prev.1 0 cn bn p.2
            else
              match p.2 with
              | [] => okDlNil fnBr 0 (cn - 2) bn
              | g :: gs => prev.2.1 cn bn (g :: gs)
      (fDl, fAl0E, fAl0)

def okDlFuel (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (af dR c b : ℕ) (L : List (TokL × ℕ)) : Bool :=
  (okStepTriple fnBr af).1 dR c b L

def okAl0EFuel (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (af c_al b_al : ℕ)
    (L : List (TokL × ℕ)) : Bool :=
  (okStepTriple fnBr af).2.1 c_al b_al L

def okAl0FuelFrom (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (af dR : ℕ) (xs_empty : Bool)
    (c_xs b_xs : ℕ) (L : List (TokL × ℕ)) : Bool :=
  (okStepTriple fnBr af).2.2 dR xs_empty c_xs b_xs L

def okDlAr (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (dR c b : ℕ) (L : List (TokL × ℕ)) : Bool :=
  okDlFuel fnBr (dR + lMeasure L + 1) dR c b L

def okAl0EAr (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (c_al b_al : ℕ) (L : List (TokL × ℕ)) : Bool :=
  okAl0EFuel fnBr (lMeasure L + 1) c_al b_al L

def okAl0Ar (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (dR : ℕ) (xs_empty : Bool)
    (c_xs b_xs : ℕ) (L : List (TokL × ℕ)) : Bool :=
  okAl0FuelFrom fnBr (dR + lMeasure L + 1) dR xs_empty c_xs b_xs L

def okBrAr (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (c b : ℕ) (L : List (TokL × ℕ)) : Bool :=
  if c < 1 || c % 2 ≠ 1 || b < 5 || b % 2 ≠ 1 then false
  else if c = 1 then
    let M := (b - 1) / 2
    okDlAr fnBr 0 ((2 ^ M) - 1) b L
  else
    okAl0EAr fnBr (c - 2) b L

def fnBrOfAr : ℕ → (ℕ → ℕ → List (TokL × ℕ) → Bool)
  | 0 => fun _ _ _ => false
  | ar + 1 => okBrAr (fnBrOfAr ar)

def okBr (c b : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) : Bool :=
  okBrAr (fnBrOfAr ar) c b L

def okAl0E (c_al b_al : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) : Bool :=
  okAl0EAr (fnBrOfAr ar) c_al b_al L

def okAl0 (dR : ℕ) (xs_empty : Bool) (c_xs b_xs : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) : Bool :=
  okAl0Ar (fnBrOfAr ar) dR xs_empty c_xs b_xs L

def okDl (dR c b : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) : Bool :=
  okDlAr (fnBrOfAr ar) dR c b L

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
      validSlTail (f1 :: rest) && decide (3 ≤ stackBitLen specR ((.O01, d0) :: f1 :: rest))
  | _ => false

def validSl1 : List (TokR × ℕ) → Bool
  | (.O01, d0) :: f1 :: rest =>
      validSlTail (f1 :: rest) && decide (5 ≤ stackBitLen specR ((.O01, d0) :: f1 :: rest))
  | _ => false

def validStateBool (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Bool :=
  match m with
  | .DL =>
      match R with
      | (.O1, dR) :: xs =>
          validSl1 xs && okDl dR (compSl xs) (stackBitLen specR xs) L 3
      | _ => false
  | .BR => validSl1 R && okBr (compSl R) (stackBitLen specR R) L 3
  | .AL0 =>
      match R with
      | [(.O1, dR)] => okAl0 dR true 0 0 L 3
      | (.O1, dR) :: f1 :: rest =>
          validSl0 (f1 :: rest) &&
            okAl0 dR false (compSl (f1 :: rest)) (stackBitLen specR (f1 :: rest)) L 3
      | _ => false

def ValidState (s : Sys) : Prop :=
  MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧
  AnchoredFrames specL s.L ∧ validStateBool s.mode s.L s.R = true

private inductive PoolKind
  | nil
  | w01
  | zw
  | zzw0
  | halt (g : TokL × ℕ) (gs : List (TokL × ℕ))
  deriving DecidableEq, Repr

private def poolBaseMrgAnc (pk : PoolKind) : Prop :=
  match pk with
  | .halt g gs =>
      MergedRunFrames specL ((.W01, 0) :: g :: gs) ∧
      AnchoredFrames specL ((.W01, 0) :: g :: gs)
  | _ => True

private def poolBase : PoolKind → List (TokL × ℕ)
  | .nil => []
  | .w01 => [(.W01, 0)]
  | .zw => [(.Z00, 0), (.W01, 0)]
  | .zzw0 => [(.Z00, 0), (.Z00, 0), (.W001, 0)]
  | .halt g gs => (.W01, 0) :: g :: gs

private def NonHaltPk (pk : PoolKind) : Prop :=
  pk = .nil ∨ pk = .w01 ∨ pk = .zw ∨ pk = .zzw0

private def WalkMOk (pk : PoolKind) (k kf c M : ℕ) : Prop :=
  (k + kf + 6 ≤ M) ∨
  (pk = .nil ∧ (k + kf + 4 ≤ M ∨ (M = k + kf + 3 ∧ c % 4 = 1))) ∨
  (pk = .w01 ∧ c % 4 = 1 ∧ (M = k + kf + 3 ∨ M = k + kf + 4))

def altFrames : ℕ → List (TokR × ℕ)
  | 0 => [(.O01, 1), (.O1, 0)]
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
    (forceFramesL s.L fun L' => forceFramesR s.R fun R' => some (mkSys .DL L' R'))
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
  | .DL, .DL | .BR, .BR | .AL0, .AL0 => true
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

def s0 : Sys := mkSys .DL [] [(.O1, 0), (.O01, 0), (.O1, 2)]

def s1 : Sys := mkSys .BR [(.Z00, 0), (.W01, 0)] [(.O01, 0), (.O1, 2)]

def s3 : Sys := mkSys .BR [(.Z00, 0), (.D011, 0)] [(.O01, 1), (.O1, 0)]

def s4 : Sys := mkSys .AL0 [(.Z00, 0), (.D011, 0)] [(.O1, 3)]

def s5 : Sys := mkSys .AL0 [(.D0011, 0)] [(.O1, 0), (.O01, 1), (.O1, 0)]

def s11 : Sys := mkSys .DL [(.W001, 0)] [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 2)]

def s18 : Sys := mkSys .DL [(.W001, 1)] [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 4)]

def s64 : Sys := mkSys .AL0 [(.Z00, 0), (.W01, 0), (.W001, 2), (.Z00, 0), (.Z00, 0),
    (.W01, 0)] [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 2), (.O1, 1), (.O01, 0),
      (.O1, 0)]

def s69 : Sys := mkSys .DL [(.W001, 5)] [(.O1, 0), (.O01, 0), (.O1, 3), (.O01, 0), (.O1, 5),
    (.O01, 1), (.O1, 1), (.O01, 0), (.O1, 0)]

def s70 : Sys := mkSys .DL [] [(.O1, 18), (.O01, 0), (.O1, 3), (.O01, 0), (.O1, 5), (.O01, 1),
    (.O1, 1), (.O01, 0), (.O1, 0)]

def s71 : Sys := mkSys .BR [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
    (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)] [(.O01, 0), (.O1, 3), (.O01, 0),
      (.O1, 5), (.O01, 1), (.O1, 1), (.O01, 0), (.O1, 0)]

def s263 : Sys := mkSys .DL [] [(.O1, 26), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 5), (.O01, 0),
    (.O1, 1), (.O01, 4), (.O1, 0)]

def s264 : Sys := mkSys .BR [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
    (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W01, 0)] [(.O01, 1), (.O1, 3), (.O01, 0), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 4),
        (.O1, 0)]

def s552 : Sys := mkSys .DL [] [(.O1, 32), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 5), (.O01, 0),
    (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 2), (.O1, 0)]

def s553 : Sys := mkSys .BR [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
    (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)] [(.O01, 1), (.O1, 3), (.O01, 0), (.O1, 5),
        (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 2), (.O1, 0)]

private def s840 : Sys := mkSys .DL [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)] [(.O1, 27),
    (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)]

private def s1128 : Sys := mkSys .DL [(.Z00, 0), (.W001, 0)] [(.O1, 30), (.O01, 1), (.O1, 3),
    (.O01, 0), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 0)]

private def s1416 : Sys := mkSys .DL [(.Z00, 0), (.Z00, 0), (.W01, 0), (.W01, 0)] [(.O1, 27),
    (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 0),
      (.O1, 0)]

def s1706 : Sys := mkSys .BR [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
    (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.W01, 0)] [(.O01, 1), (.O1, 3), (.O01, 0), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 0),
          (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 0)]

def s_fam (d : ℕ) : Sys := mkSys .DL [(.W001, d)] [(.O1, 0), (.O01, d + 2), (.O1, 0)]

end BusyBeaver.M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH

open Nat BusyBeaver

namespace BusyBeaver.M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

end BusyBeaver.M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH

