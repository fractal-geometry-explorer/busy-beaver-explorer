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

namespace BusyBeaver.M_1RBHHH_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

private inductive WordMode where
  | BR
  | CL
  | ER
  | FR
  deriving DecidableEq, Repr

private inductive TokL where
  | O1
  | O01
  deriving DecidableEq, Repr

private inductive TokR where
  | W001
  | Z00
  | W01
  | D011
  | D0011
  | T0111
  | T00111
  deriving DecidableEq, Repr

private def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .O1 => [1]
    | .O01 => [0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .W001 => [0, 0, 1]
    | .Z00 => [0, 0]
    | .W01 => [0, 1]
    | .D011 => [0, 1, 1]
    | .D0011 => [0, 0, 1, 1]
    | .T0111 => [0, 1, 1, 1]
    | .T00111 => [0, 0, 1, 1, 1]
  stride
    | .W001 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private abbrev Sys := WordSysState WordMode TokL TokR 0 0

private abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

private def qMode : WordMode → Fin 6
  | .BR => 1
  | .CL => 2
  | .ER => 4
  | .FR => 0

private abbrev pushO1 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .O1 n L

private abbrev pushO01 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .O01 n L

private abbrev pushW001 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .W001 n R

private def pushO01Cnt : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, L => pushO01 k L

private def peelO1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.O1, d) :: rest

private def peelO01 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.O01, d) :: rest

private def pushZeroFromO1 : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (_, d) :: rest => pushO01 0 (peelO1 d rest)

private def peelW001 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.W001, d) :: rest

private def prependZ00 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | q + 1, R => (.Z00, 0) :: prependZ00 q R

private def bumpZeroR : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.Z00, _) :: rest => (.Z00, 0) :: bumpZeroR rest
  | (.W01, _) :: rest => pushW001 0 rest
  | (.W001, d) :: rest => (.Z00, 0) :: (.W01, 0) :: peelW001 d rest
  | (.D011, _) :: rest => (.D0011, 0) :: rest
  | (.D0011, _) :: rest => (.Z00, 0) :: (.D011, 0) :: rest
  | (.T0111, _) :: rest => (.T00111, 0) :: rest
  | (.T00111, _) :: rest => (.Z00, 0) :: (.T0111, 0) :: rest

private def pushZerosR (cnt : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) :=
  prependZ00 (cnt / 2) (if cnt % 2 = 1 then bumpZeroR R else R)

private def peelZeroR : List (TokR × ℕ) → ℕ × List (TokR × ℕ)
  | [] => (0, [])
  | (.Z00, _) :: rest => (0, bumpZeroR rest)
  | (.W001, d) :: rest => (0, (.W01, 0) :: peelW001 d rest)
  | (.D0011, _) :: rest => (0, (.D011, 0) :: rest)
  | (.T00111, _) :: rest => (0, (.T0111, 0) :: rest)
  | (.W01, _) :: rest => (1, rest)
  | (.D011, _) :: rest => (2, rest)
  | (.T0111, _) :: rest => (3, rest)

private def finishOnesB (L_at_B : List (TokL × ℕ)) (tot : ℕ) (Rs : List (TokR × ℕ)) : Sys :=
  if tot = 0 then mkSys .BR L_at_B Rs
  else
    let L_cur := pushO01Cnt (tot / 2) L_at_B
    if tot % 2 = 0 then mkSys .BR L_cur Rs
    else mkSys .ER (pushO1 0 L_cur) Rs

private def bounceTailB (tailL : List (TokL × ℕ)) (r_ones extra : ℕ)
    (Rs : List (TokR × ℕ)) : Option Sys :=
  let tot := r_ones + extra
  match tailL with
  | [] => some (finishOnesB [(.O01, 0), (.O1, 0)] (tot - 1) Rs)
  | (.O01, d2) :: r2 =>
      let tail2 := peelO01 d2 r2
      let L_at_B := pushZeroFromO1 (pushO1 2 tail2)
      some (finishOnesB L_at_B (tot - 1) Rs)
  | (.O1, _) :: _ => none

private def stepClO01 : List (TokL × ℕ) → List (TokR × ℕ) → Option Sys
  | (.O01, d) :: rest, R =>
      let tail1 := peelO01 d rest
      match tail1 with
      | (.O1, d2) :: r2 => bounceTailB r2 (d2 + 2) 0 R
      | _ => bounceTailB tail1 1 0 R
  | _, _ => none

private def stepBrO01 : List (TokL × ℕ) → List (TokR × ℕ) → Option Sys
  | (.O01, d) :: rest, R =>
      let (extra, Rs) := peelZeroR R
      match d, rest with
      | 0, (.O1, d2) :: r2 => bounceTailB r2 (d2 + 3) extra Rs
      | _, _ => bounceTailB (peelO01 d rest) 2 extra Rs
  | _, _ => none

private def stepClChain (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Option Sys :=
  match stepClO01 L R with
  | some s1 =>
      match s1.mode, s1.L with
      | .BR, (.O01, _) :: _ =>
          if (peelZeroR s1.R).1 = 0 then stepBrO01 s1.L s1.R else some s1
      | _, _ => some s1
  | none => none

private def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .ER =>
      match s.R with
      | [] => some (mkSys .BR (pushO1 1 s.L) [])
      | (.W001, d) :: rest => some (mkSys .ER (pushO1 (3 * d + 2) s.L) rest)
      | (.Z00, _) :: rest =>
          match s.L with
          | (.O1, dL) :: xs =>
              match xs with
              | (.O01, _) :: _ =>
                  let (ex1, Rs1) := peelZeroR rest
                  if ex1 = 0 then
                    stepClChain xs (pushZerosR (dL + 2) ((.W01, 0) :: Rs1))
                  else if ex1 = 1 then
                    some (mkSys .CL xs (pushZerosR (dL + 2) ((.D011, 0) :: Rs1)))
                  else if ex1 = 2 then
                    some (mkSys .CL xs (pushZerosR (dL + 2) ((.T0111, 0) :: Rs1)))
                  else none
              | _ => none
          | _ => none
      | (.D0011, _) :: rest => some (mkSys .BR (pushZeroFromO1 (pushO1 2 s.L)) rest)
      | (.T00111, _) :: rest => some (finishOnesB (pushO1 1 s.L) 3 rest)
      | (.W01, _) :: rest => some (mkSys .FR (pushO1 1 s.L) rest)
      | (.D011, _) :: _ => none
      | (.T0111, _) :: _ => none
  | .BR =>
      match s.L with
      | [] => none
      | (.O1, d) :: xs =>
          let (extra, Rs) := peelZeroR s.R
          if extra = 0 then
            some (mkSys .CL xs (pushZerosR d ((.W01, 0) :: Rs)))
          else none
      | (.O01, _) :: _ => stepBrO01 s.L s.R
  | .CL =>
      match s.L with
      | (.O01, _) :: _ => stepClChain s.L s.R
      | _ => none
  | .FR =>
      match s.L with
      | (.O1, d0) :: xs =>
          match xs with
          | (.O01, _) :: _ =>
              let (ex1, Rs1) := peelZeroR s.R
              if ex1 = 0 then
                let (ex2, Rs2) := peelZeroR Rs1
                if ex2 = 0 then
                  some (mkSys .CL xs (pushZerosR (d0 + 1) ((.W01, 0) :: Rs2)))
                else if ex2 = 1 then
                  some (mkSys .CL xs (pushZerosR (d0 + 1) ((.D011, 0) :: Rs2)))
                else if ex2 = 2 then
                  some (mkSys .CL xs (pushZerosR (d0 + 1) ((.T0111, 0) :: Rs2)))
                else none
              else none
          | _ => none
      | _ => none

private def rMeasure : List (TokR × ℕ) → ℕ
  | [] => 0
  | (.Z00, _) :: r => 2 + rMeasure r
  | (.W01, _) :: r => 2 + rMeasure r
  | (.D011, _) :: r => 3 + rMeasure r
  | (.D0011, _) :: r => 4 + rMeasure r
  | (.T0111, _) :: r => 4 + rMeasure r
  | (.T00111, _) :: r => 5 + rMeasure r
  | (.W001, d) :: r => 3 * d + 3 + rMeasure r

private def all2R : List (TokR × ℕ) → Bool
  | [] => true
  | (.W001, _) :: r1 => all2R r1
  | (.Z00, _) :: (.Z00, _) :: (.W01, _) :: r3 => all2R r3
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W001, _) :: r4 => all2R r4
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.Z00, d4) :: r4 => all2R ((.Z00, d4) :: r4)
  | _ => false

private def kAfterAll2 : ℕ → List (TokR × ℕ) → ℕ
  | k, [] => k
  | k, (.W001, d) :: r1 => kAfterAll2 (k + d + 1) r1
  | k, (.Z00, _) :: (.Z00, _) :: (.W01, _) :: r3 => kAfterAll2 (k + 2) r3
  | k, (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W001, d3) :: r4 => kAfterAll2 (k + d3 + 3) r4
  | k, (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.Z00, d4) :: r4 =>
      kAfterAll2 (k + 2) ((.Z00, d4) :: r4)
  | k, _ => k

private def dropAll2 : ℕ → List (TokR × ℕ) → ℕ
  | _, [] => 0
  | k, (.W001, d) :: r1 => dropAll2 (k + d + 1) r1
  | k, (.Z00, _) :: (.Z00, _) :: (.W01, _) :: r3 => 4 * (2 ^ k) + dropAll2 (k + 2) r3
  | k, (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W001, d3) :: r4 =>
      12 * (2 ^ k) + dropAll2 (k + d3 + 3) r4
  | k, (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.Z00, d4) :: r4 =>
      12 * (2 ^ k) + dropAll2 (k + 2) ((.Z00, d4) :: r4)
  | _, _ => 0

private def okAll2Core (k c b : ℕ) (R : List (TokR × ℕ)) : Bool :=
  decide (2 * kAfterAll2 k R + 3 ≤ b) &&
  decide (dropAll2 k R < c) &&
  decide (c + 4 * (2 ^ kAfterAll2 k R) ≤ dropAll2 k R + 2 * (2 ^ ((b - 1) / 2)))

private abbrev Lex5 :=
  Prod.Lex (· < · : ℕ → ℕ → Prop)
    (Prod.Lex (· < · : ℕ → ℕ → Prop)
      (Prod.Lex (· < · : ℕ → ℕ → Prop)
        (Prod.Lex (· < · : ℕ → ℕ → Prop) (· < · : ℕ → ℕ → Prop))))

mutual

private def okBrNormal (c b : ℕ) (R : List (TokR × ℕ)) (ar : ℕ) : Bool :=
  decide (3 ≤ c) &&
  match R with
  | [] => okAll2Core 0 (c - 2) b []
  | f :: rs =>
      let p := peelZeroR (f :: rs)
      if p.1 = 0 then okEr 0 (c - 2) b p.2 ar
      else if p.1 = 1 then okBrNormal (2 * c - 3) (b + 2) p.2 ar
      else false
termination_by (ar, rMeasure R, 0, 0, 1)
decreasing_by all_goals sorry
private def okBrEp (j c_sub b_sub : ℕ) (R : List (TokR × ℕ)) (ar : ℕ) : Bool :=
  let c_grow := (2 ^ (j + 2)) * c_sub - 1
  let b_after := b_sub + 2 * j + 4
  match R with
  | [] => okBrNormal c_grow b_after [] ar
  | f :: rs =>
      let p := peelZeroR (f :: rs)
      if p.1 = 0 then okBrNormal c_grow b_after p.2 ar
      else if p.1 = 1 then okEr 0 c_grow b_after p.2 ar
      else false
termination_by (ar, rMeasure R, 0, 0, 2)
decreasing_by all_goals sorry
private def okErEp (k_er j cs bs : ℕ) (R : List (TokR × ℕ)) (ar : ℕ) : Bool :=
  let cg := (2 ^ (j + 1)) * cs - 1
  let ba := bs + 2 * j + 2
  match R with
  | [] => okEr 0 cg ba (pushZerosR (3 * k_er + 2) [(.W01, 0)]) ar
  | (.W001, d0) :: rest => okErEp (k_er + d0 + 1) j cs bs rest ar
  | (.D011, _) :: _ => true
  | (.T0111, _) :: _ => true
  | (.Z00, _) :: g :: gs =>
      let p := peelZeroR (g :: gs)
      if p.1 = 0 then okEr 0 cg ba (pushZerosR (3 * k_er + 2) ((.W01, 0) :: p.2)) ar
      else if p.1 = 1 then okEr 0 cg ba (pushZerosR (3 * k_er + 2) ((.D011, 0) :: p.2)) ar
      else if p.1 = 2 then okEr 0 cg ba (pushZerosR (3 * k_er + 2) ((.T0111, 0) :: p.2)) ar
      else false
  | _ => false
termination_by (ar, 3 * k_er + 5 + rMeasure R, 0, R.length, 3)
decreasing_by all_goals sorry
private def okFr (k_fr c b : ℕ) (R : List (TokR × ℕ)) (ar : ℕ) : Bool :=
  match R with
  | [] =>
      if 1 ≤ ar then okClXs c b (pushZerosR (3 * k_fr + 3) [(.W01, 0)]) (ar - 1)
      else false
  | f :: rs =>
      let p1 := peelZeroR (f :: rs)
      if p1.1 ≠ 0 then false
      else if p1.2 = [] then false
      else
        let p2 := peelZeroR p1.2
        if c = 1 || c = 3 then
          if 1 ≤ ar then
            if p2.1 = 0 then okClXs c b (pushZerosR (3 * k_fr + 3) ((.W01, 0) :: p2.2)) (ar - 1)
            else if p2.1 = 1 then okClXs c b (pushZerosR (3 * k_fr + 3) ((.D011, 0) :: p2.2))
              (ar - 1)
            else if p2.1 = 2 then okClXs c b (pushZerosR (3 * k_fr + 3) ((.T0111, 0) :: p2.2))
              (ar - 1)
            else false
          else false
        else if decide (5 ≤ c) && decide (2 * k_fr + 3 ≤ b) then
          if p2.1 = 0 then okEr 0 (c - 4) b (pushZerosR (3 * k_fr + 2) ((.W01, 0) :: p2.2)) ar
          else if p2.1 = 1 then okEr 0 (c - 4) b (pushZerosR (3 * k_fr + 2) ((.D011, 0) :: p2.2)) ar
          else if p2.1 = 2 then okEr 0 (c - 4) b (pushZerosR (3 * k_fr + 2)
            ((.T0111, 0) :: p2.2)) ar
          else false
        else false
termination_by (ar, 3 * k_fr + 2 + rMeasure R, c, 0, 4)
decreasing_by all_goals sorry
private def okD0011 (k c b : ℕ) (rest : List (TokR × ℕ)) (ar : ℕ) : Bool :=
  if k % 2 = 0 then
    okBrEp (3 * (k / 2) + 1) c b rest ar
  else
    okBrNormal ((2 ^ (3 * (k / 2) + 4)) * c + 1) (b + 3 * k + 5) rest ar
termination_by (ar, rMeasure rest, 0, 0, 4)
decreasing_by all_goals sorry
private def okT00111 (k c b : ℕ) (rest : List (TokR × ℕ)) (ar : ℕ) : Bool :=
  if k % 2 = 0 then
    okErEp 0 (3 * (k / 2) + 1) c b rest ar
  else
    okEr 0 ((2 ^ (3 * (k / 2) + 4)) * c + 1) (b + 3 * k + 5) rest ar
termination_by (ar, 3 * k + 5 + rMeasure rest, 0, rest.length + 1, 4)
decreasing_by all_goals sorry
private def okEr (k c b : ℕ) (R : List (TokR × ℕ)) (ar : ℕ) : Bool :=
  match R with
  | [] => okAll2Core k c b []
  | (.W001, d0) :: rest => okEr (k + d0 + 1) c b rest ar
  | (.W01, _) :: rest => decide (1 ≤ c) && decide (2 * k + 3 ≤ b) && okFr k c b rest ar
  | (.D0011, _) :: rest => decide (1 ≤ c) && decide (2 * k + 3 ≤ b) && okD0011 k c b rest ar
  | (.T00111, _d0) :: rest => decide (1 ≤ c) && decide (2 * k + 3 ≤ b) && okT00111 k c b rest ar
  | (.D011, _) :: _ => true
  | (.T0111, _) :: _ => true
  | (.Z00, d0) :: rest =>
      match rest with
      | [] => false
      | g :: gs =>
          if all2R ((.Z00, d0) :: g :: gs) && decide (dropAll2 k ((.Z00, d0) :: g :: gs) < c) then
            okAll2Core k c b ((.Z00, d0) :: g :: gs)
          else if c = 1 || c = 3 then
            if 1 ≤ ar then
              let p := peelZeroR (g :: gs)
              if p.1 = 0 then
                okClXs c b (pushZerosR (3 * k + 2) ((.W01, 0) :: p.2)) (ar - 1)
              else if p.1 = 1 then
                okClXs c b (pushZerosR (3 * k + 2) ((.D011, 0) :: p.2)) (ar - 1)
              else if p.1 = 2 then
                okClXs c b (pushZerosR (3 * k + 2) ((.T0111, 0) :: p.2)) (ar - 1)
              else false
            else false
          else if decide (5 ≤ c) && decide (2 * k + 3 ≤ b) then
            let p := peelZeroR (g :: gs)
            if p.1 = 0 then
              okEr 0 (c - 4) b (pushZerosR (3 * k + 1) ((.W01, 0) :: p.2)) ar
            else if p.1 = 1 then
              okEr 0 (c - 4) b (pushZerosR (3 * k + 1) ((.D011, 0) :: p.2)) ar
            else if p.1 = 2 then
              okEr 0 (c - 4) b (pushZerosR (3 * k + 1) ((.T0111, 0) :: p.2)) ar
            else false
          else false
termination_by (ar, 3 * k + rMeasure R, c, R.length, 5)
decreasing_by all_goals sorry
private def okClXs (c b : ℕ) (R : List (TokR × ℕ)) (ar : ℕ) : Bool :=
  match R with
  | [] => false
  | f :: rs =>
      let p := peelZeroR (f :: rs)
      if p.1 ≠ 0 then false
      else if c = 1 then
        let j := (b - 3) / 2
        okEr 0 ((2 ^ (j + 1)) - 1) b (f :: rs) ar
      else if c = 3 then
        let j := (b - 5) / 2
        okBrNormal ((2 ^ (j + 3)) - 1) (b + 2) p.2 ar
      else if 5 ≤ c then
        okEr 0 (c - 4) b p.2 ar
      else false
termination_by (ar, rMeasure R + 1, 0, 0, 0)
decreasing_by all_goals sorry
end

private def compSl : List (TokL × ℕ) → ℕ
  | [] => 0
  | [(.O1, _)] => 0
  | (.O01, d) :: rest => (2 ^ (d + 1)) * (compSl rest + 1) - 1
  | (.O1, d) :: rest => (2 ^ ((d + 1) / 2)) * compSl rest

private def validSlTail : List (TokL × ℕ) → Bool
  | [(.O1, d)] => decide (d % 2 = 0)
  | (.O1, d) :: f2 :: rest => decide (d % 2 = 1) && validSlTail (f2 :: rest)
  | (.O01, _) :: f2 :: rest => validSlTail (f2 :: rest)
  | _ => false

private def validSlStruct (sl : List (TokL × ℕ)) : Bool :=
  match sl with
  | (.O01, _) :: f2 :: rest =>
      validSlTail (f2 :: rest) && decide (7 ≤ stackBitLen specL sl)
  | _ => false

private def isEpL : List (TokL × ℕ) → Bool
  | (.O01, 0) :: (.O1, d1) :: _ :: _ => decide (d1 % 2 = 0)
  | _ => false

private def validStateBool (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Bool :=
  match L with
  | [] => false
  | [_] => false
  | (.O1, d0) :: xs =>
      if isEpL xs then
        match xs with
        | (.O01, 0) :: (.O1, d1) :: f2 :: r2 =>
            let sl := f2 :: r2
            let j := d1 / 2
            if !validSlStruct sl || !decide (1 ≤ j) then false
            else
              match m with
              | .ER =>
                  decide (d0 % 3 = 0) && okErEp (d0 / 3) j (compSl sl) (stackBitLen specL sl) R 3
              | .BR =>
                  decide (d0 % 3 = 2) && decide (R = []) &&
                    okEr 0 ((2 ^ (j + 1)) * compSl sl - 1) (stackBitLen specL sl + 2 * j + 2)
                      (pushZerosR d0 [(.W01, 0)]) 3
              | _ => false
        | _ => false
      else if !validSlStruct xs then false
      else
        let c := compSl xs
        let b := stackBitLen specL xs
        match m with
        | .ER => decide (d0 % 3 = 0) && okEr (d0 / 3) c b R 3
        | .BR =>
            decide (d0 % 3 = 2) && decide (R = []) &&
              okClXs c b (pushZerosR d0 [(.W01, 0)]) 3
        | .FR => decide (d0 % 3 = 2) && okFr (d0 / 3) c b R 3
        | .CL => false
  | (.O01, d0) :: f1 :: rest =>
      match m with
      | .ER => false
      | .FR => false
      | m =>
          let xs := (.O01, d0) :: f1 :: rest
          if isEpL xs then
            match m, f1, rest with
            | .BR, (.O1, d1), f2 :: r2 =>
                let sl := f2 :: r2
                validSlStruct sl && okBrEp (d1 / 2) (compSl sl) (stackBitLen specL sl) R 3
            | .CL, (.O1, d1), f2 :: r2 =>
                let sl := f2 :: r2
                let j := d1 / 2
                validSlStruct sl && decide (1 ≤ j) &&
                  okEr 0 ((2 ^ (j + 1)) * compSl sl - 1) (stackBitLen specL sl + 2 * j + 2) R 3
            | _, _, _ => false
          else if !validSlStruct xs then false
          else
            let c := compSl xs
            let b := stackBitLen specL xs
            match m with
            | .BR =>
                if c = 1 then
                  match f1 with
                  | (.O1, d1) => okBrEp (d1 / 2) 1 1 R 3
                  | _ => false
                else okBrNormal c b R 3
            | .CL => okClXs c b R 3
            | _ => false

private def ValidState (s : Sys) : Prop :=
  MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧
  AnchoredFrames specR s.R ∧ validStateBool s.mode s.L s.R = true

private def qd (m d : ℕ) (T : List (TokR × ℕ)) : List (TokR × ℕ) :=
  pushZerosR (3 * m + 1) ((.W01, 0) :: peelW001 d T)

private def s0 : Sys := mkSys .BR [(.O01, 2), (.O1, 0)] [(.W001, 0)]

private def s64 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 3),
    (.O01, 3), (.O1, 0)] [(.Z00, 0), (.D011, 0)]

private def s128 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1),
    (.O1, 7), (.O01, 0), (.O1, 3), (.O01, 3), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]

private def s192 : Sys := mkSys .ER [(.O1, 3), (.O01, 0), (.O1, 5), (.O01, 0), (.O1, 3), (.O01, 2),
    (.O1, 5), (.O01, 3), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.W001, 0)]

private def s256 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 2),
    (.O1, 1), (.O01, 0), (.O1, 5), (.O01, 3), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 1)]

private def s320 : Sys := mkSys .ER [(.O1, 3), (.O01, 0), (.O1, 9), (.O01, 0), (.O1, 3), (.O01, 0),
    (.O1, 5), (.O01, 3), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 1), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.W001, 0)]

private def s384 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 3), (.O01, 1), (.O1, 7), (.O01, 3), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 1)]

private def s448 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 2),
    (.O1, 9), (.O01, 3), (.O1, 0)] [(.W001, 1), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 3)]

private def s512 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 5), (.O01, 0),
    (.O1, 11), (.O01, 3), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 2), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]

private def s576 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 3), (.O01, 5),
    (.O1, 1), (.O01, 2), (.O1, 0)] [(.W001, 2), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]

private def s640 : Sys := mkSys .ER [(.O1, 3), (.O01, 0), (.O1, 5), (.O01, 3), (.O1, 1), (.O01, 3),
    (.O1, 1), (.O01, 2), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W01, 0), (.W001, 1), (.Z00, 0), (.Z00, 0), (.W01, 0)]

private def s704 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 5), (.O01, 0),
    (.O1, 3), (.O01, 3), (.O1, 1), (.O01, 2), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W001, 2), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 1)]

private def s768 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 3), (.O01, 1),
    (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 2), (.O1, 0)] [(.W001, 2), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 1)]

private def s832 : Sys := mkSys .ER [(.O1, 3), (.O01, 0), (.O1, 5), (.O01, 3), (.O1, 3), (.O01, 2),
    (.O1, 1), (.O01, 2), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W01, 0), (.W001, 3)]

private def s1 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 0)] [(.W01, 0)]

private def s2 : Sys := mkSys .FR [(.O1, 2), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 0)] []

private def s3 : Sys := mkSys .CL [(.O01, 0), (.O1, 1), (.O01, 0), (.O1, 0)] [(.Z00, 0), (.W001, 0)]

private def s5 : Sys := mkSys .CL [(.O01, 0), (.O1, 4)] [(.Z00, 0), (.D011, 0)]

private def s7 : Sys := mkSys .CL [(.O01, 2), (.O1, 0)] [(.Z00, 0), (.T0111, 0)]

private def s8 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 2)] [(.T00111, 0)]

private def s14 : Sys := mkSys .ER [(.O1, 0), (.O01, 2), (.O1, 4)] [(.D0011, 0)]

private def s25 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 4)] [(.W001, 1)]

private def s126 : Sys := mkSys .BR [(.O1, 17), (.O01, 0), (.O1, 3), (.O01, 2), (.O1, 7), (.O01, 0),
    (.O1, 3), (.O01, 3), (.O1, 0)] []

private def s127 : Sys := mkSys .CL [(.O01, 0), (.O1, 3), (.O01, 2), (.O1, 7), (.O01, 0), (.O1, 3),
    (.O01, 3), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.W001, 0)]

private def s174 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 3), (.O01, 2), (.O1, 1), (.O01, 2),
    (.O1, 5), (.O01, 3), (.O1, 0)] [(.W001, 5)]

private def s175 : Sys := mkSys .ER [(.O1, 18), (.O01, 0), (.O1, 3), (.O01, 2), (.O1, 1), (.O01, 2),
    (.O1, 5), (.O01, 3), (.O1, 0)] []

private def s468 : Sys := mkSys .BR [(.O1, 26), (.O01, 0), (.O1, 3), (.O01, 2), (.O1, 1), (.O01, 0),
    (.O1, 9), (.O01, 3), (.O1, 0)] []

private def s469 : Sys := mkSys .CL [(.O01, 0), (.O1, 3), (.O01, 2), (.O1, 1), (.O01, 0), (.O1, 9),
    (.O01, 3), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]

private def s854 : Sys := mkSys .BR [(.O1, 29), (.O01, 0), (.O1, 3), (.O01, 2), (.O1, 1), (.O01, 0),
    (.O1, 3), (.O01, 2), (.O1, 1), (.O01, 2), (.O1, 0)] []

private def s855 : Sys := mkSys .CL [(.O01, 0), (.O1, 3), (.O01, 2), (.O1, 1), (.O01, 0), (.O1, 3),
    (.O01, 2), (.O1, 1), (.O01, 2), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.Z00, 0), (.Z00, 0), (.W001, 0)]

private def altFrames : ℕ → List (TokL × ℕ)
  | 0 => [(.O01, 2), (.O1, 0)]
  | D + 1 => (.O01, 1) :: (.O1, 1) :: altFrames D

private def s_fam (d : ℕ) : Sys := mkSys .ER [(.O1, 0), (.O01, d + 3), (.O1, 0)] [(.W001, d)]

end BusyBeaver.M_1RBHHH_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA

