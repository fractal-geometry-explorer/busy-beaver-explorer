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

namespace BusyBeaver.M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF0LA_1LA0LB

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

private def ones1 : List (Fin 2) := [1]

private def zeros1 : List (Fin 2) := [0]

private def twos1 : List (Fin 2) := [1, 1]

private def zo : List (Fin 2) := [1, 0]

private def ones5 : List (Fin 2) := [1, 1, 1, 1, 1]

private def ld0 : List (Fin 2) := [0, 0, 0, 0, 0]

private def ld1 : List (Fin 2) := [0, 0, 0, 0, 1]

private def bit1 (b : Bool) : Fin 2 := if b then 1 else 0

private def lblock (b : Bool) : List (Fin 2) := if b then ld1 else ld0

private def rbit (b : Bool) : List (Fin 2) := if b then [1, 1] else [0, 1]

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

private def incB_grow : List Bool → List Bool
  | [] => [true]
  | false :: t => true :: t
  | true :: t => false :: incB_grow t

private def addNatB : ℕ → List Bool → List Bool
  | _, [] => []
  | n, false :: wt => decide (n % 2 = 1) :: addNatB (n / 2) wt
  | n, true :: wt => decide (n % 2 = 0) :: addNatB ((n + 1) / 2) wt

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

private def wTailInc (steps : ℕ) : List Bool → List Bool
  | [] => []
  | w0 :: w_hi => w0 :: addNatB steps w_hi

private inductive WordMode where
  | B0
  | CL
  | FL
  deriving DecidableEq, Repr

private inductive TokL where
  | L0
  | L1
  | L01
  deriving DecidableEq, Repr

private inductive TokR where
  | R0
  | R1
  | R5
  deriving DecidableEq, Repr

private def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .L0 => [0, 0, 0, 0, 0]
    | .L1 => [0, 0, 0, 0, 1]
    | .L01 => [0, 1]
  stride
    | .L0 => 0
    | .L1 => 1
    | .L01 => 0
  offset _ := 1
  base := []
  regWord i := i.elim0

private def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .R0 => [0, 1]
    | .R1 => [1, 1]
    | .R5 => [1, 1, 1, 1, 1]
  stride
    | .R0 => 1
    | .R1 => 1
    | .R5 => 1
  offset _ := 1
  base := [1]
  regWord i := i.elim0

private abbrev Sys := WordSysState WordMode TokL TokR 0 0

private abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

private def qMode : WordMode → Fin 6
  | .B0 => 1
  | .CL => 2
  | .FL => 5

private def pushRun {Tok : Type _} [DecidableEq Tok] (t : Tok) (k : ℕ) :
    List (Tok × ℕ) → List (Tok × ℕ)
  | [] => [(t, k)]
  | (t', d') :: rest =>
      if t = t' then (t, d' + k + 1) :: rest
      else (t, k) :: (t', d') :: rest

private def encLDataL : List Bool → List (TokL × ℕ)
  | [] => []
  | false :: rest =>
      match encLDataL rest with
      | [] => []
      | r => (.L0, 0) :: r
  | true :: rest => pushRun .L1 0 (encLDataL rest)

private def decLDataL : List (TokL × ℕ) → List Bool
  | [] => []
  | (.L0, _) :: rest => false :: decLDataL rest
  | (.L1, d) :: rest => List.replicate (d + 1) true ++ decLDataL rest
  | _ :: rest => decLDataL rest

private def encRDataR : List Bool → List (TokR × ℕ)
  | [] => []
  | false :: wt => pushRun .R0 0 (encRDataR wt)
  | true :: wt => pushRun .R1 0 (encRDataR wt)

private def decRDataR : List (TokR × ℕ) → List Bool
  | [] => []
  | (.R0, d) :: rest => List.replicate (d + 1) false ++ decRDataR rest
  | (.R1, d) :: rest => List.replicate (d + 1) true ++ decRDataR rest
  | _ :: rest => decRDataR rest

private def countLeadingL0 : List (TokL × ℕ) → ℕ
  | (.L0, _) :: rest => countLeadingL0 rest + 1
  | _ => 0

private def ValidMode (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Prop :=
  match m with
  | .B0 =>
      (∃ z w : List Bool,
        trimB z = z ∧ z ≠ [] ∧ 1 ≤ w.length ∧
        L = encLDataL z ∧ R = encRDataR (false :: w) ∧
        valB z + remB w.tail < 2 ^ w.length) ∨
      (∃ (d : ℕ) (z_hi w : List Bool),
        trimB z_hi = z_hi ∧ 1 ≤ w.length ∧
        L = encLDataL (true :: z_hi) ∧ R = (.R5, d) :: encRDataR (false :: w) ∧
        2 ^ (d + 1) * (1 + 2 * valB z_hi) + remB w.tail < 2 ^ w.length)
  | .CL =>
      (∃ z w : List Bool,
        trimB z = z ∧ z ≠ [] ∧ 1 ≤ w.length ∧
        L = encLDataL z ∧ R = encRDataR (false :: w) ∧
        valB z + remB w.tail + 1 < 2 ^ w.length) ∨
      (∃ (d : ℕ) (z_hi w : List Bool),
        trimB z_hi = z_hi ∧ (z_hi = [] ∨ ∃ t, z_hi = false :: t) ∧ 1 ≤ w.length ∧
        L = encLDataL z_hi ∧ R = (.R5, d) :: encRDataR (false :: w) ∧
        (2 ^ (d + 1) - 1) + 2 ^ (d + 1) * valB z_hi + remB w.tail + 1 < 2 ^ w.length) ∨
      (∃ w : List Bool, L = [(.L01, 0)] ∧ R = encRDataR w)
  | .FL =>
      ∃ z_hi w : List Bool,
        trimB z_hi = z_hi ∧ (z_hi = [] ∨ ∃ t, z_hi = false :: t) ∧ 1 ≤ w.length ∧
        L = (.L01, 0) :: encLDataL z_hi ∧ R = encRDataR (false :: w) ∧
        (1 + 2 * valB z_hi) + remB w.tail + 1 < 2 ^ w.length

private def ValidState (s : Sys) : Prop := ValidMode s.mode s.L s.R

private def resolveP13Empty (pad : ℕ) (k : ℕ) (w : List Bool) : List Bool × List Bool :=
  let q := k / 2
  if k % 2 = 0 then
    ([true], List.replicate (5 * q + pad) false ++ true :: w)
  else
    ([true], true :: List.replicate (5 * q + 2 + pad) false ++ true :: w)

private def resolveP13 : ℕ → ℕ → ℕ → List Bool → List Bool → List Bool × List Bool
  | 0, pad, k, _, w => resolveP13Empty pad k w
  | fuel + 1, pad, k, z, w =>
      match trimB z with
      | [] => resolveP13Empty pad k w
      | b :: zt =>
          let q := k / 2
          if k % 2 = 0 then
            let w_mid := List.replicate (5 * q + pad) false ++ true :: w
            let p4 := fun (k4 : ℕ) (z4 w4 : List Bool) =>
              let w_n := wTailInc (2 ^ (k4 + 1)) w4
              match trimB z4 with
              | [] => resolveP13Empty 1 (k4 + 1) w_n
              | false :: ztt =>
                  let k' := k4 + 1
                  let q' := k' / 2
                  if k' % 2 = 0 then
                    (incB_grow ztt, List.replicate (5 * q' + 1) false ++ true :: w_n)
                  else
                    resolveP13 fuel 0 0 ztt (List.replicate (5 * q' + 3) false ++ true :: w_n)
              | true :: ztt =>
                  let k' := k4 + 1
                  let q' := k' / 2
                  let zi := incB_grow ztt
                  if k' % 2 = 0 then
                    (zi, List.replicate (5 * q' + 1) true ++ false :: w_n)
                  else
                    let w_r := List.replicate (5 * q' + 3) false ++ true :: w_n
                    let ps := splitLeadingFalse zi
                    let w_r2 := wTailInc (2 ^ (ps.1 + 1) - 1) w_r
                    resolveP13 fuel 0 (ps.1 + 1) ps.2 w_r2
            if b then
              p4 0 zt w_mid
            else
              match trimB zt with
              | [] => ([true], w_mid)
              | zt' =>
                  let ps := splitLeadingFalse zt'
                  let w_next := wTailInc (2 ^ (ps.1 + 1) - 1) w_mid
                  p4 (ps.1 + 1) ps.2 w_next
          else
            let w_mid := true :: List.replicate (5 * q + 2 + pad) false ++ true :: w
            if b then
              resolveP13 fuel 1 0 zt w_mid
            else
              match trimB zt with
              | [] => ([true], w_mid)
              | zt' =>
                  let ps := splitLeadingFalse zt'
                  let w_next := wTailInc (2 ^ (ps.1 + 1) - 1) w_mid
                  resolveP13 fuel 1 (ps.1 + 1) ps.2 w_next

private def resolveP4Top (fuel : ℕ) (k4 : ℕ) (z4 w4 : List Bool) : List Bool × List Bool :=
  let w_n := wTailInc (2 ^ (k4 + 1)) w4
  match trimB z4 with
  | [] => resolveP13Empty 1 (k4 + 1) w_n
  | false :: ztt =>
      let k' := k4 + 1
      let q' := k' / 2
      if k' % 2 = 0 then
        (incB_grow ztt, List.replicate (5 * q' + 1) false ++ true :: w_n)
      else
        resolveP13 fuel 0 0 ztt (List.replicate (5 * q' + 3) false ++ true :: w_n)
  | true :: ztt =>
      let k' := k4 + 1
      let q' := k' / 2
      let zi := incB_grow ztt
      if k' % 2 = 0 then
        (zi, List.replicate (5 * q' + 1) true ++ false :: w_n)
      else
        let w_r := List.replicate (5 * q' + 3) false ++ true :: w_n
        let ps := splitLeadingFalse zi
        let w_r2 := wTailInc (2 ^ (ps.1 + 1) - 1) w_r
        resolveP13 fuel 0 (ps.1 + 1) ps.2 w_r2

private def resolveOverflow (z : List Bool) (w0 : Bool) (N : ℕ) : Sys :=
  let zt := trimB z
  let ps := splitLeadingFalse zt
  let a := ps.1
  let z_rest := ps.2
  if w0 then
    if a + 1 = N then
      let w2 :=
        if N % 2 = 1 then
          let q := N / 2
          List.replicate (5 * q + 1) false ++ List.replicate (2 * q + 2) true ++ [false]
        else
          let q := N / 2 - 1
          true :: List.replicate (5 * q + 3) false ++ List.replicate (2 * q + 3) true ++ [false]
      mkSys .B0 [(.L1, 0)] (encRDataR (false :: w2))
    else
      let w_next := wTailInc (2 ^ (a + 1) - 1) (List.replicate N false)
      let res := resolveP13 (z_rest.length + 1) 0 (a + 1) z_rest w_next
      mkSys .B0 (encLDataL res.1) (encRDataR (false :: res.2))
  else
    if a + 1 = N then
      if N % 2 = 0 then
        let q := N / 2
        let w_halt := List.replicate (5 * q + 1) false ++ [true, false]
          ++ List.replicate (2 * q) true
        mkSys .CL [(.L01, 0)] (encRDataR w_halt)
      else
        let q := N / 2
        let w2 := [true, true] ++ List.replicate (5 * q + 2) false ++ [true, false] ++
          List.replicate (2 * q + 1) true
        mkSys .B0 [(.L1, 0)] (encRDataR (false :: w2))
    else if 1 ≤ a then
      let w_next := wTailInc (2 ^ a - 1) (true :: List.replicate N false)
      let res := resolveP4Top (z_rest.length + 1) a z_rest w_next
      mkSys .B0 (encLDataL res.1) (encRDataR (false :: res.2))
    else
      let res := resolveP4Top (z_rest.length + 1) 0 z_rest (true :: List.replicate N false)
      mkSys .B0 (encLDataL res.1) (encRDataR (false :: res.2))

private def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .B0 =>
      match s.R with
      | (.R5, d) :: rr =>
          some (mkSys .B0 (List.replicate (d + 1) (.L0, 0) ++ s.L) rr)
      | _ =>
          match decRDataR s.R with
          | false :: w0 :: w_hi =>
              let rem := remB w_hi
              if 0 < rem then
                let a := countLeadingL0 s.L
                if 1 ≤ a then
                  let steps := 2 ^ a - 1
                  if steps ≤ rem then
                    some (mkSys .B0 (pushRun .L1 (a - 1) (s.L.drop a))
                      (encRDataR (false :: w0 :: addNatB steps w_hi)))
                  else
                    let z := decLDataL s.L
                    let z_next := addNatB rem (List.replicate a false) ++ z.drop a
                    some (mkSys .B0 (encLDataL z_next)
                      (encRDataR (false :: w0 :: List.replicate w_hi.length true)))
                else
                  some (mkSys .CL s.L (encRDataR (false :: w0 :: incB w_hi)))
              else
                some (resolveOverflow (decLDataL s.L) w0 (w_hi.length + 1))
          | _ => none
  | .CL =>
      match s.L with
      | [] => some (mkSys .B0 [(.L1, 0)] s.R)
      | (.L01, _) :: _ => none
      | (.L1, 0) :: lr => some (mkSys .FL ((.L01, 0) :: lr) s.R)
      | (.L1, d + 1) :: lr => some (mkSys .CL lr (pushRun .R5 (d + 1) s.R))
      | (.L0, _) :: lr => some (mkSys .B0 (pushRun .L1 0 lr) s.R)
  | .FL =>
      match s.L with
      | (.L01, 0) :: lr => some (mkSys .CL lr (pushRun .R5 0 s.R))
      | _ => none

private def seamPrefix (pad : ℕ) : List (Fin 2) :=
  if pad = 0 then [1] else [0, 0, 1]

private def InvP13 (pad k : ℕ) (z w : List Bool) : Prop :=
  (pad = 0 ∨ pad = 1) ∧
  1 ≤ w.length ∧
  z.length + 1 ≤ w.length ∧
  2 ^ z.length ≤ remB w + 1 ∧
  (pad = 0 → k = 0 → 2 ^ (z.length + 1) ≤ remB w + 1)

private def InvP4 (k4 : ℕ) (z4 w4 : List Bool) : Prop :=
  1 ≤ w4.length ∧
  z4.length + 1 ≤ w4.length ∧
  2 ^ (k4 + 1) + 2 ^ z4.length ≤ remB w4.tail + 1

private def altWord : ℕ → List Bool
  | 0 => [false, true]
  | n + 1 => false :: true :: altWord n

private def sDepth (D : ℕ) : Sys := mkSys .B0 [(.L1, 0)] (encRDataR (false :: altWord D))

private def sFam (d : ℕ) : Sys :=
  mkSys .B0 [(.L1, 0)] ((.R5, d) :: encRDataR (false :: List.replicate (d + 3) true))

private def s₀ : Sys := mkSys .B0 [(.L1, 0)] [(.R0, 0), (.R1, 0)]

private def iterVal (k : ℕ) (s : Sys) : Sys := (iterWordMacro stepMacro k s).getD s

private def s32 : Sys := mkSys .B0 [(.L1, 0)] [(.R5, 3), (.R0, 0), (.R1, 3), (.R0, 1), (.R1, 1),
    (.R0, 0), (.R1, 1), (.R0, 0), (.R1, 0), (.R0, 1)]

private def s64 : Sys := mkSys .B0 [(.L1, 10)] [(.R0, 0), (.R1, 0), (.R0, 0), (.R1, 1), (.R0, 0),
    (.R1, 0), (.R0, 0), (.R1, 0), (.R0, 0), (.R1, 1), (.R0, 1), (.R1, 0), (.R0, 0)]

private def s65 : Sys := mkSys .CL [(.L1, 10)] [(.R0, 0), (.R1, 3), (.R0, 0), (.R1, 0), (.R0, 0),
    (.R1, 0), (.R0, 0), (.R1, 1), (.R0, 1), (.R1, 0), (.R0, 0)]

private def s67 : Sys := mkSys .B0 [(.L1, 0)] [(.R5, 10), (.R0, 0), (.R1, 3), (.R0, 0), (.R1, 0),
    (.R0, 0), (.R1, 0), (.R0, 0), (.R1, 1), (.R0, 1), (.R1, 0), (.R0, 0)]

private def s70 : Sys := mkSys .CL [(.L1, 11)] [(.R0, 0), (.R1, 3), (.R0, 0), (.R1, 0), (.R0, 0),
    (.R1, 0), (.R0, 0), (.R1, 1), (.R0, 0), (.R1, 1), (.R0, 0)]

private def s90 : Sys := mkSys .B0 [(.L0, 0), (.L0, 0), (.L0, 0), (.L0, 0), (.L1, 2)] [(.R0, 2),
    (.R1, 1), (.R0, 1), (.R1, 0), (.R0, 0), (.R1, 0), (.R0, 0), (.R1, 0), (.R0, 5), (.R1, 0),
      (.R0, 0), (.R1, 3), (.R0, 9)]

private def s109 : Sys := mkSys .B0 [(.L1, 0)] [(.R5, 9), (.R0, 2), (.R1, 1), (.R0, 0), (.R1, 1),
    (.R0, 2), (.R1, 1), (.R0, 4), (.R1, 0), (.R0, 0), (.R1, 3), (.R0, 9)]

end BusyBeaver.M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF0LA_1LA0LB

