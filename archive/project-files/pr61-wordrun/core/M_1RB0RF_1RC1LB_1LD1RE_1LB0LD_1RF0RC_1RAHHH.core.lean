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

namespace BusyBeaver.M_1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RAHHH

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

private def ones5 : List (Fin 2) := [1, 1, 1, 1, 1]

private def rd0 : List (Fin 2) := [0, 0, 0, 0, 0]

private def rd1 : List (Fin 2) := [1, 0, 0, 0, 0]

private def bit (b : Bool) : List (Fin 2) := if b then [1, 1] else [1, 0]

private def rblock (b : Bool) : List (Fin 2) := if b then rd1 else rd0

private def valB : List Bool → ℕ
  | [] => 0
  | false :: t => 2 * valB t
  | true :: t => 2 * valB t + 1

private def remB : List Bool → ℕ
  | [] => 0
  | false :: t => 2 * remB t + 1
  | true :: t => 2 * remB t

private def incB : List Bool → List Bool
  | [] => []
  | false :: t => true :: t
  | true :: t => false :: incB t

private def iterInc : ℕ → List Bool → List Bool
  | 0, u => u
  | n + 1, u => incB (iterInc n u)

private def trimB : List Bool → List Bool
  | [] => []
  | b :: rest =>
      let t := trimB rest
      match b, t with
      | false, [] => []
      | _, _ => b :: t

private def splitLeadingFalse : List Bool → ℕ × List Bool
  | [] => (0, [])
  | false :: rest =>
      let p := splitLeadingFalse rest
      (p.1 + 1, p.2)
  | true :: rest => (0, rest)

private def splitLeadingTrue : List Bool → ℕ × List Bool
  | [] => (0, [])
  | true :: rest =>
      let p := splitLeadingTrue rest
      (p.1 + 1, p.2)
  | false :: rest => (0, false :: rest)

private def allFalse : List Bool → Bool
  | [] => true
  | false :: t => allFalse t
  | true :: _ => false

private inductive WordMode where
  | A0
  | C
  | DL
  | BL
  | C1
  deriving DecidableEq, Repr

private inductive TokL where
  | L0
  | L1
  | L5
  | Lz0
  | Lz1
  deriving DecidableEq, Repr

private inductive TokR where
  | R0
  | R1
  | R2
  | Rz4
  deriving DecidableEq, Repr

private def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .L0 => [1, 0]
    | .L1 => [1, 1]
    | .L5 => [1, 1, 1, 1, 1]
    | .Lz0 => [0, 1, 0]
    | .Lz1 => [0, 1, 1]
  stride
    | .L0 => 1
    | .L1 => 1
    | .L5 => 1
    | .Lz0 => 0
    | .Lz1 => 0
  offset _ := 1
  base := []
  regWord i := i.elim0

private def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .R0 => [0, 0, 0, 0, 0]
    | .R1 => [1, 0, 0, 0, 0]
    | .R2 => [1, 1]
    | .Rz4 => [0, 0, 0, 0]
  stride
    | .R0 => 0
    | .R1 => 1
    | .R2 => 1
    | .Rz4 => 0
  offset _ := 1
  base := []
  regWord i := i.elim0

private abbrev Sys := WordSysState WordMode TokL TokR 0 0

private abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

private def qMode : WordMode → Fin 6
  | .A0 => 0
  | .C => 2
  | .DL => 3
  | .BL => 1
  | .C1 => 2

private def encDataL : List Bool → List (TokL × ℕ)
  | [] => [(.L1, 0)]
  | false :: wt => pushRun .L0 0 (encDataL wt)
  | true :: wt => pushRun .L1 0 (encDataL wt)

private def encZDataL : List Bool → List (TokL × ℕ)
  | [] => [(.Lz1, 0)]
  | false :: wt => (.Lz0, 0) :: encDataL wt
  | true :: wt => (.Lz1, 0) :: encDataL wt

private def decDataL : List (TokL × ℕ) → List Bool
  | [] => []
  | [(.L1, 0)] => []
  | [(.L1, d + 1)] => List.replicate (d + 1) true
  | (.L0, d) :: rest => List.replicate (d + 1) false ++ decDataL rest
  | (.L1, d) :: f :: rest => List.replicate (d + 1) true ++ decDataL (f :: rest)
  | _ :: rest => decDataL rest

private def decZDataL : List (TokL × ℕ) → List Bool
  | [(.Lz1, 0)] => []
  | (.Lz0, 0) :: rest => false :: decDataL rest
  | (.Lz1, 0) :: rest => true :: decDataL rest
  | _ => []

private def encRDataR : List Bool → List (TokR × ℕ)
  | [] => []
  | false :: rest =>
      match encRDataR rest with
      | [] => []
      | r => (.R0, 0) :: r
  | true :: rest => pushRun .R1 0 (encRDataR rest)

private def decRDataR : List (TokR × ℕ) → List Bool
  | [] => []
  | (.R0, _) :: rest => false :: decRDataR rest
  | (.R1, d) :: rest => List.replicate (d + 1) true ++ decRDataR rest
  | _ :: rest => decRDataR rest

private def ValidC1Tail (w_len rem_w : ℕ) (z : List Bool) : Prop :=
  1 ≤ w_len ∧
  match z with
  | [] => True
  | true :: zt => zt.length ≤ w_len ∧ 2 ^ zt.length ≤ 2 * rem_w + 1
  | false :: _ =>
      let p := splitLeadingFalse z
      let d := p.1
      let z3 := p.2
      (d + z3.length ≤ w_len ∧ 2 ^ (d + 1) - 2 ≤ rem_w ∧
        2 ^ z3.length ≤ 2 * (rem_w - (2 ^ (d + 1) - 2))) ∨
      (z3 = [] ∧ d = w_len ∧ rem_w = 2 ^ w_len - 1)

private def ValidMode (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Prop :=
  match m with
  | .A0 =>
      ∃ w : List Bool, L = encZDataL w ∧
        ((R = [] ∧ 2 ≤ w.length) ∨
         R = [(.R1, 0)] ∨
         R = [(.R2, 0)] ∨
         (∃ z : List Bool, trimB z = z ∧ z ≠ [] ∧ R = (.R2, 0) :: (.Rz4, 0) :: encRDataR z))
  | .C =>
      (∃ (d : ℕ) (w z_hi : List Bool),
        L = (.L5, d) :: encZDataL w ∧ trimB z_hi = z_hi ∧
        (z_hi = [] ∨ ∃ t, z_hi = false :: t) ∧ R = encRDataR z_hi ∧
        1 ≤ w.length ∧
        (2 ^ (d + 1) - 1) + 2 ^ (d + 1) * valB z_hi + remB w + 1 < 2 ^ (w.length + 1)) ∨
      (∃ (w z : List Bool),
        L = encZDataL w ∧ trimB z = z ∧ z ≠ [] ∧ R = (.Rz4, 0) :: encRDataR z ∧
        z.length + 1 ≤ w.length ∧ 2 ^ z.length ≤ remB w) ∨
      (∃ (a : ℕ) (u z : List Bool),
        L = encZDataL u ∧ trimB z = z ∧ z ≠ [] ∧ R = (.R2, a) :: encRDataR z ∧
        valB z + 2 ^ (a + 1) * (remB u + 1) < 2 ^ (a + 1 + u.length + 1)) ∨
      (∃ (w z : List Bool),
        L = encZDataL w ∧ trimB z = z ∧ R = encRDataR z ∧
        1 ≤ w.length ∧ valB z + remB w + 1 < 2 ^ (w.length + 1))
  | .DL =>
      ∃ (w z : List Bool),
        L = encZDataL w ∧ trimB z = z ∧ z ≠ [] ∧ R = encRDataR z ∧
        1 ≤ w.length ∧ valB z + remB w < 2 ^ (w.length + 1)
  | .BL =>
      (∃ (a : ℕ) (wt z : List Bool),
        L = encDataL wt ∧ trimB z = z ∧ z ≠ [] ∧ R = (.R2, a) :: encRDataR z ∧
        valB z + 2 ^ (a + 1) * remB wt < 2 ^ (a + 1 + wt.length + 1)) ∨
      (∃ (wt z : List Bool),
        L = encDataL wt ∧ trimB z = z ∧ z ≠ [] ∧ R = encRDataR z ∧
        1 ≤ wt.length ∧ valB z + remB wt < 2 ^ (wt.length + 1))
  | .C1 =>
      (∃ (a : ℕ) (u z : List Bool),
        L = encZDataL u ∧ trimB z = z ∧ R = (.R2, a) :: encRDataR z ∧
        ValidC1Tail (a + 1 + u.length) (2 ^ (a + 1) * remB u + (2 ^ (a + 1) - 1)) z) ∨
      (∃ (u z : List Bool),
        L = encZDataL u ∧ trimB z = z ∧ R = encRDataR z ∧
        ValidC1Tail u.length (remB u) z)

private def ValidState (s : Sys) : Prop := ValidMode s.mode s.L s.R

private def resolveA1 : ℕ → List Bool → List Bool → Sys
  | 0, w, _ => mkSys .A0 (encZDataL w) [(.R1, 0)]
  | fuel + 1, w, z =>
      match trimB z with
      | [] => mkSys .A0 (encZDataL w) [(.R1, 0)]
      | true :: tail =>
          match encRDataR tail with
          | [] => mkSys .A0 (encZDataL w) [(.R2, 0)]
          | rt => mkSys .A0 (encZDataL w) ((.R2, 0) :: (.Rz4, 0) :: rt)
      | false :: true :: tail =>
          resolveA1 fuel ([false, false, true, true, true] ++ w) tail
      | false :: false :: true :: tail =>
          mkSys .C (encZDataL ([true, true, false, true, true, true, true] ++ w))
            (encRDataR (true :: tail))
      | false :: false :: false :: true :: tail =>
          let p := splitLeadingTrue tail
          let r0 := p.1 + 1
          let z_rest := p.2.tail
          let w_mid := [false, true, true, true, true, true, true, true] ++ w
          let w_fin := iterInc (2 ^ (r0 + 1) - 1) w_mid
          if r0 % 2 = 0 then
            let q := r0 / 2
            resolveA1 fuel (true :: List.replicate (5 * q) false ++ true :: w_fin) z_rest
          else
            let q := r0 / 2
            mkSys .C1 (encZDataL (false :: true :: List.replicate (5 * q + 3) false ++ true
              :: w_fin))
              (encRDataR z_rest)
      | false :: false :: false :: false :: z' =>
          resolveA1 fuel (List.replicate 10 true ++ w) z'
      | _ => mkSys .A0 (encZDataL w) [(.R1, 0)]

private def resolvePad3 (w : List Bool) (r0 : ℕ) (z_rest : List Bool) : Sys :=
  let w_fin := iterInc (2 ^ (r0 + 1) - 1) w
  if r0 % 2 = 0 then
    let q := r0 / 2
    resolveA1 (z_rest.length + 1) (true :: List.replicate (5 * q) false ++ true :: w_fin) z_rest
  else
    let q := r0 / 2
    mkSys .C1 (encZDataL (false :: true :: List.replicate (5 * q + 3) false ++ true :: w_fin))
      (encRDataR z_rest)

private def resolveC1R0 (w : List Bool) (k0 : ℕ) (z3 : List Bool) : Sys :=
  let z3t := trimB z3
  let d := k0 + 1
  if z3t.isEmpty && allFalse w && decide (d = w.length) then
    let w_inc := iterInc (2 ^ d - 1) (List.replicate (d + 1) false)
    if (d - 1) % 2 = 0 then
      let q := (d - 1) / 2
      mkSys .C (encZDataL (List.replicate (5 * q + 2) false ++ true :: w_inc)) []
    else
      let q := (d - 1) / 2
      mkSys .C1 (encZDataL (List.replicate (5 * q + 4) false ++ true :: w_inc)) []
  else
    let w_inc := iterInc (2 ^ (k0 + 2) - 2) w
    if d % 2 = 0 then
      let q := d / 2
      let w_new := List.replicate (5 * q) true ++ false :: w_inc
      match encRDataR z3t with
      | [] => mkSys .C (encZDataL w_new) []
      | r3 => mkSys .C (encZDataL w_new) ((.Rz4, 0) :: r3)
    else
      let p := (d - 1) / 2
      let w_new := List.replicate (5 * p + 3) false ++ true :: w_inc
      match z3t with
      | [] => mkSys .C (encZDataL w_new) []
      | _ =>
          let pr := splitLeadingFalse z3t
          resolvePad3 w_new pr.1 pr.2

private def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .A0 =>
      match s.R with
      | [] => some (mkSys .BL (encDataL (decZDataL s.L)) [(.R0, 0), (.R1, 0)])
      | [(.R1, 0)] => some (mkSys .A0 (encZDataL (true :: true :: decZDataL s.L)) [(.R1, 0)])
      | (.R2, _) :: _ => none
      | _ => none
  | .C =>
      match s.L with
      | (.L5, d) :: lr =>
          match s.R with
          | [] => some (mkSys .DL lr (List.replicate (d + 1) (.R0, 0) ++ [(.R1, 0)]))
          | (.R0, _) :: rr =>
              some (mkSys .DL lr (List.replicate (d + 1) (.R0, 0) ++ pushRun .R1 0 rr))
          | _ => none
      | _ =>
          match s.R with
          | (.Rz4, _) :: rr =>
              let w := decZDataL s.L
              let z := decRDataR rr
              let p := splitLeadingFalse z
              let k := p.1
              let s_tail := p.2
              let w_inc := iterInc (2 ^ (k + 1) - 1) w
              if k % 2 = 0 then
                let m := k / 2
                let w_new := List.replicate (5 * m + 1) false ++ true :: w_inc
                some (mkSys .C (encZDataL w_new) (encRDataR (true :: s_tail)))
              else
                let m := (k - 1) / 2
                let w_new := List.replicate (5 * m + 4) false ++ true :: w_inc
                match encRDataR s_tail with
                | [] =>
                    let a := 5 * m + 4
                    let L' := w_new.length
                    let z3 := iterInc (remB w_inc) (List.replicate w.length false)
                    some (resolveC1R0 (List.replicate L' false) (a - 1) z3)
                | rs => some (mkSys .C (encZDataL w_new) ((.Rz4, 0) :: rs))
          | (.R2, d) :: rr =>
              let w := decZDataL s.L
              some (mkSys .C (encZDataL (List.replicate (d + 1) false ++ w)) rr)
          | (.R1, d) :: rr =>
              some (mkSys .C ((.L5, d) :: s.L) rr)
          | [] => some (mkSys .DL s.L [(.R1, 0)])
          | (.R0, _) :: rr => some (mkSys .DL s.L (pushRun .R1 0 rr))
  | .DL =>
      match s.L with
      | (.Lz0, _) :: lr => some (mkSys .C ((.Lz1, 0) :: lr) s.R)
      | (.Lz1, _) :: [] => some (mkSys .C1 [(.Lz1, 0)] s.R)
      | (.Lz1, _) :: lr => some (mkSys .BL lr (pushRun .R2 0 s.R))
      | _ => none
  | .BL =>
      match s.L with
      | [(.L1, 0)] => some (mkSys .C1 [(.Lz1, 0)] s.R)
      | (.L0, 0) :: lr => some (mkSys .C ((.Lz1, 0) :: lr) s.R)
      | (.L0, d + 1) :: lr => some (mkSys .C ((.Lz1, 0) :: (.L0, d) :: lr) s.R)
      | [(.L1, d + 1)] => some (mkSys .C1 [(.Lz1, 0)] (pushRun .R2 d s.R))
      | (.L1, d) :: lr => some (mkSys .BL lr (pushRun .R2 d s.R))
      | _ => none
  | .C1 =>
      match s.R with
      | (.R2, d) :: rr =>
          let w := decZDataL s.L
          some (mkSys .C1 (encZDataL (List.replicate (d + 1) false ++ w)) rr)
      | [(.R1, 0)] =>
          let w := decZDataL s.L
          some (mkSys .DL (encZDataL (false :: w)) [(.R1, 0)])
      | (.R1, 0) :: rr =>
          let w := decZDataL s.L
          some (mkSys .C (encZDataL (false :: w)) ((.Rz4, 0) :: rr))
      | (.R1, d + 1) :: rr =>
          let w := decZDataL s.L
          some (mkSys .C (encZDataL (false :: w)) ((.Rz4, 0) :: (.R1, d) :: rr))
      | [] => some (mkSys .C ((.L5, 0) :: s.L) [])
      | (.R0, _) :: rr =>
          let w := decZDataL s.L
          let z := decRDataR ((.R0, 0) :: rr)
          let p := splitLeadingFalse z
          some (resolveC1R0 w (p.1 - 1) p.2)
      | _ => none

private def altWord : ℕ → List Bool
  | 0 => [false, true]
  | n + 1 => false :: true :: altWord n

private def sDepth (D : ℕ) : Sys := mkSys .C (encZDataL (altWord D)) []

private def s₀ : Sys := mkSys .A0 [(.Lz0, 0), (.L1, 0), (.L0, 0), (.L1, 0)] []

private def iterVal (k : ℕ) (s : Sys) : Sys := (iterWordMacro stepMacro k s).getD s

private def s64 : Sys := mkSys .C [(.Lz1, 0), (.L0, 2), (.L1, 0), (.L0, 0), (.L1, 0)] [(.R0, 0),
    (.R1, 2)]

private def s68 : Sys := mkSys .C [(.Lz0, 0), (.L1, 0), (.L0, 1), (.L1, 0), (.L0, 0),
    (.L1, 0)] [(.R1, 3)]

private def s69 : Sys := mkSys .C [(.L5, 3), (.Lz0, 0), (.L1, 0), (.L0, 1), (.L1, 0), (.L0, 0),
    (.L1, 0)] []

private def s140 : Sys := mkSys .DL [(.Lz1, 0), (.L0, 0), (.L1, 0), (.L0, 1), (.L1, 1)] [(.R1, 1),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R1, 0)]

private def s210 : Sys := mkSys .C [(.Lz1, 0), (.L1, 2)] [(.R2, 2), (.R1, 0), (.R0, 0), (.R1, 0),
    (.R0, 0), (.R1, 1)]

private def s280 : Sys := mkSys .C [(.Lz1, 0), (.L0, 0), (.L1, 2), (.L0, 4), (.L1, 0)] [(.R2, 3),
    (.R1, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R1, 0)]

private def s350 : Sys := mkSys .DL [(.Lz0, 0), (.L1, 0), (.L0, 2), (.L1, 3), (.L0, 4),
    (.L1, 0)] [(.R0, 0), (.R0, 0), (.R1, 0), (.R0, 0), (.R0, 0), (.R1, 0)]

private def s420 : Sys := mkSys .DL [(.Lz1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 4), (.L0, 4),
    (.L1, 0)] [(.R1, 2), (.R0, 0), (.R1, 1)]

private def s453 : Sys := mkSys .C [(.Lz0, 0), (.L1, 7), (.L0, 4), (.L1, 0)] [(.R1, 5)]

private def s520 : Sys := mkSys .C [(.Lz1, 0), (.L0, 3), (.L1, 0), (.L0, 3), (.L1, 0)] [(.R2, 3),
    (.R1, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R1, 0), (.R0, 0), (.R1, 0)]

private def s590 : Sys := mkSys .DL [(.Lz0, 0), (.L1, 0), (.L0, 2), (.L1, 0), (.L0, 2), (.L1, 0),
    (.L0, 3), (.L1, 0)] [(.R0, 0), (.R0, 0), (.R1, 0), (.R0, 0), (.R0, 0), (.R1, 1)]

private def s660 : Sys := mkSys .DL [(.Lz1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 1), (.L0, 2),
    (.L1, 0), (.L0, 3), (.L1, 0)] [(.R1, 2), (.R0, 0), (.R1, 2)]

private def s693 : Sys := mkSys .C [(.Lz0, 0), (.L1, 4), (.L0, 2), (.L1, 0), (.L0, 3),
    (.L1, 0)] [(.R1, 6)]

private def s695 : Sys := mkSys .DL [(.Lz0, 0), (.L1, 4), (.L0, 2), (.L1, 0), (.L0, 3),
    (.L1, 0)] [(.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R1, 0)]

private def sFam (d : ℕ) : Sys := mkSys .C [(.Lz1, 0), (.L1, d + 1)] [(.R1, d)]

end BusyBeaver.M_1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RAHHH

