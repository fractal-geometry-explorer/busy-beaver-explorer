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

namespace BusyBeaver.M_1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LEHHH

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

private abbrev Q_A : Fin 6 := 0

private abbrev Q_B : Fin 6 := 1

private abbrev Q_C : Fin 6 := 2

private abbrev Q_D : Fin 6 := 3

private abbrev Q_E : Fin 6 := 4

private abbrev Q_F : Fin 6 := 5

private def bit : Bool → Fin 2
  | false => 0
  | true => 1

private def incB : List Bool → List Bool
  | [] => [true]
  | false :: u => true :: u
  | true :: u => false :: incB u

private def iterInc : Nat → List Bool → List Bool
  | 0, u => u
  | n + 1, u => incB (iterInc n u)

private def rem : List Bool → Nat
  | [] => 0
  | false :: u => 2 * rem u + 1
  | true :: u => 2 * rem u

private def NoTrailZero : List Bool → Prop
  | [] => True
  | [b] => b = true
  | _ :: b :: u => NoTrailZero (b :: u)

private inductive SegMode where
  | modeP3
  | modeP0
  | modeP1
  | modeP2
  | modeP10
  | modeP100
  | modeP0010
  | modeP00010
  deriving DecidableEq, Repr

private abbrev SegState := SegMode × List Bool × List Bool

private def capExp (m : SegMode) (z : List Bool) : Nat :=
  let L := z.length
  match m with
  | .modeP3 => 0
  | .modeP0 => 2 ^ L
  | .modeP1 => if L = 0 then 1 else 2 ^ (L - 1) + 1
  | .modeP2 => if L = 0 then 1 else if L = 1 then 0 else 2 ^ (L - 1)
  | .modeP10 => if L = 0 then 1 else 2 ^ L + 1
  | .modeP100 => 2 ^ L
  | .modeP0010 => if L = 0 then 0 else 2 ^ (L - 1)
  | .modeP00010 => if L = 0 then 1 else 2 ^ L - 1

private def ValidSeg (s : SegState) : Prop :=
  ∃ b u, s.2.1 = false :: b :: u ∧
    2 ≤ u.length ∧
    s.2.2.length ≤ u.length ∧
    NoTrailZero s.2.2 ∧
    capExp s.1 s.2.2 ≤ rem u

private def trimR : List Bool → List Bool
  | [] => []
  | b :: u =>
    match trimR u with
    | [] => if b then [true] else []
    | c :: v => b :: c :: v

private inductive WordMode where
  | mA
  | mB
  | mE
  deriving DecidableEq, Repr

private inductive TokL where
  | LF
  | L3
  deriving DecidableEq, Repr

private inductive TokR where
  | R0
  | R10
  | R3
  | R1100
  deriving DecidableEq, Repr

private def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .LF => [0, 1, 1]
    | .L3 => [1, 1, 1]
  stride
    | .LF => 1
    | .L3 => 1
  offset := fun _ => 1
  base := [1]
  regWord := Fin.elim0

private def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .R0 => [0]
    | .R10 => [1, 0]
    | .R3 => [1, 1, 1]
    | .R1100 => [1, 1, 0, 0]
  stride
    | .R3 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private abbrev Sys := WordSysState WordMode TokL TokR 0 0

private abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

private def qMode : WordMode → Fin 6
  | .mA => 0
  | .mB => 1
  | .mE => 4

private def tokOfBool : Bool → TokL
  | false => .LF
  | true => .L3

private def boolOfTok : TokL → Bool
  | .LF => false
  | .L3 => true

private def encodeW : List Bool → List (TokL × ℕ)
  | [] => []
  | b :: w => pushRun (tokOfBool b) 0 (encodeW w)

private def decodeW : List (TokL × ℕ) → List Bool
  | [] => []
  | (t, d) :: rest => List.replicate (d + 1) (boolOfTok t) ++ decodeW rest

private def encRRdataNtz : List Bool → List (TokR × ℕ)
  | [] => []
  | [true] => [(.R10, 0)]
  | [false] => []
  | false :: b₂ :: rest =>
      (.R0, 0) :: (.R0, 0) :: (.R0, 0) :: (.R0, 0) :: encRRdataNtz (b₂ :: rest)
  | true :: b₂ :: rest =>
      (.R10, 0) :: (.R0, 0) :: (.R0, 0) :: encRRdataNtz (b₂ :: rest)

private def encRRdata (z : List Bool) : List (TokR × ℕ) :=
  encRRdataNtz (trimR z)

private def encodeRmA (m : SegMode) (z : List Bool) : List (TokR × ℕ) :=
  let rs := encRRdata z
  match m with
  | .modeP3 => if rs = [] then [] else (.R0, 0) :: (.R0, 0) :: (.R0, 0) :: rs
  | .modeP0 => rs
  | .modeP1 => if rs = [] then [] else (.R0, 0) :: rs
  | .modeP2 => if rs = [] then [] else (.R0, 0) :: (.R0, 0) :: rs
  | .modeP10 => (.R10, 0) :: rs
  | .modeP100 => if rs = [] then [(.R10, 0)] else (.R10, 0) :: (.R0, 0) :: rs
  | .modeP0010 => (.R0, 0) :: (.R0, 0) :: (.R10, 0) :: rs
  | .modeP00010 => (.R0, 0) :: (.R0, 0) :: (.R0, 0) :: (.R10, 0) :: rs

private def decRdata : List (TokR × ℕ) → Option (List Bool)
  | [(.R10, 0)] => some [true]
  | (.R0, 0) :: (.R0, 0) :: (.R0, 0) :: (.R0, 0) :: rest =>
      (decRdata rest).map (false :: ·)
  | (.R10, 0) :: (.R0, 0) :: (.R0, 0) :: rest =>
      (decRdata rest).map (true :: ·)
  | _ => none

private def decodeRmA (R : List (TokR × ℕ)) : Option (SegMode × List Bool) :=
  if R = [] then some (.modeP3, [])
  else if R = [(.R10, 0)] then some (.modeP10, [])
  else if R = [(.R0, 0), (.R0, 0), (.R10, 0)] then some (.modeP0010, [])
  else if R = [(.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)] then some (.modeP3, [true])
  else
    let bl4 := (stackBitLen specR R) % 4
    match R with
    | [] => some (.modeP3, [])
    | (.R10, 0) :: rest =>
        if bl4 = 2 then (decRdata R).map (.modeP0, ·)
        else if bl4 = 0 then (decRdata rest).map (.modeP10, ·)
        else match rest with
          | (.R0, 0) :: rest2 =>
              if bl4 = 1 then (decRdata rest2).map (.modeP100, ·) else none
          | _ => none
    | _ =>
        match R with
        | (.R0, 0) :: (.R0, 0) :: (.R10, 0) :: rest3 =>
            if bl4 = 2 then (decRdata rest3).map (.modeP0010, ·)
            else if bl4 = 0 then (decRdata ((.R10, 0) :: rest3)).map (.modeP2, ·)
            else none
        | (.R0, 0) :: (.R0, 0) :: (.R0, 0) :: (.R10, 0) :: rest4 =>
            if bl4 = 3 then (decRdata rest4).map (.modeP00010, ·)
            else if bl4 = 1 then (decRdata ((.R10, 0) :: rest4)).map (.modeP3, ·)
            else none
        | _ =>
            if bl4 = 2 then (decRdata R).map (.modeP0, ·)
            else match R with
              | (.R0, 0) :: rest1 =>
                  if bl4 = 3 then (decRdata rest1).map (.modeP1, ·)
                  else match rest1 with
                    | (.R0, 0) :: rest2 =>
                        if bl4 = 0 then (decRdata rest2).map (.modeP2, ·)
                        else match rest2 with
                          | (.R0, 0) :: rest3 =>
                              if bl4 = 1 then (decRdata rest3).map (.modeP3, ·) else none
                          | _ => none
                    | _ => none
              | _ => none

private def rHalt : Nat → List (TokR × ℕ)
  | 0 => [(.R0, 0), (.R1100, 0)]
  | 1 => [(.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R1100, 0)]
  | _ => [(.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R1100, 0)]

private def preHaltL (n : Nat) : List (TokL × ℕ) :=
  let q3 := 4 * (n / 3)
  let baseL := encodeW (false :: true :: (List.replicate n false ++ [true]))
  if q3 = 0 then baseL else (.L3, q3 - 1) :: baseL

private def preHaltSys (n : Nat) : Sys :=
  mkSys .mA (preHaltL n) (rHalt (n % 3))

private inductive NextSegRes where
  | seg (s : SegState)
  | preHalt (n : Nat)
  deriving DecidableEq, Repr

private def ValidNextSeg : NextSegRes → Prop
  | .seg s => ValidSeg s
  | .preHalt n => 2 ≤ n

private def splitNtz : List Bool → Option (Nat × List Bool)
  | [] => none
  | true :: s => some (0, s)
  | false :: z =>
      match splitNtz z with
      | none => none
      | some (k, s) => some (k + 1, s)

private def splitFirstFalse : List Bool → Nat × List Bool
  | [] => (0, [])
  | false :: s => (0, s)
  | true :: z =>
      let p := splitFirstFalse z
      (p.1 + 1, p.2)

private def mod3Branch {α : Type _} (k : Nat) (b0 b1 b2 : α) : α :=
  match k % 3 with
  | 0 => b0
  | 1 => b1
  | _ => b2

private def p0PostCountNext (k' : Nat) (b0 : Bool) (v0 s : List Bool) : NextSegRes :=
  let q := k' / 3
  match s with
  | [] =>
      mod3Branch k'
        (.seg (.modeP0, false :: false :: (List.replicate (4 * q) false ++ (true :: b0 :: v0)),
          [true, true]))
        (.seg (.modeP0010, false :: true :: (List.replicate (4 * q + 2) false
          ++ (true :: b0 :: v0)), []))
        (.seg (.modeP3, false :: false :: (List.replicate (4 * q + 3) false ++ (true :: b0 :: v0)),
          [true]))
  | false :: s' =>
      mod3Branch k'
        (.seg (.modeP0, false :: false :: (true :: false :: incB (List.replicate (4 * q) false
          ++ (true :: b0 :: v0))), incB s'))
        (.seg (.modeP0010, false :: true :: (List.replicate (4 * q + 2) false
          ++ (true :: b0 :: v0)), s'))
        (.seg (.modeP00010, false :: false :: (List.replicate (4 * q + 3) false
          ++ (true :: b0 :: v0)), s'))
  | true :: s' =>
      mod3Branch k'
        (.seg (.modeP0, false :: true :: (List.replicate (4 * q + 2) false ++ (true :: b0 :: v0)),
          s'))
        (.seg (.modeP1, false :: false :: (List.replicate (4 * q + 3) false ++ (true :: b0 :: v0)),
          s'))
        (match s' with
          | [] =>
              .seg (.modeP0, false :: false :: (List.replicate (4 * q + 4) false
                ++ (true :: b0 :: v0)), [true])
          | c'' :: s'' =>
              .seg (.modeP10, false :: false :: (List.replicate (4 * q + 4) false
                ++ (true :: b0 :: v0)), c'' :: s''))

private def postN1aNext : Nat → NextSegRes
  | 0 | 1 | 2 => .seg (.modeP0, [false, false, false, false, true, false, true, true, false], [])
  | 3 =>
      .seg (.modeP100, [false, true, false, false, true, false, true, true, false, false], [true])
  | 4 =>
      .seg (.modeP0, [false, true, false, true, true, true, false, true, false, true, true, false,
        false, false], [])
  | d' + 5 =>
      let wt := List.replicate (d' + 1) false
      let w_rest := [false, true, true, true, false, true, false, true, true, false, false, false]
        ++ wt
      let q := d' / 3
      mod3Branch d'
        (.seg (.modeP3, false :: false :: (List.replicate (4 * q) false ++ (true :: w_rest)),
          [true]))
        (.seg (.modeP0, false :: false :: (List.replicate (4 * q + 1) false ++ (true :: w_rest)),
          [true, true]))
        (.seg (.modeP0010, false :: true :: (List.replicate (4 * q + 3) false ++ (true :: w_rest)),
          []))

private def postN1bNext : Nat → NextSegRes
  | 0 | 1 | 2 => .seg (.modeP3, [false, true, false, false, true, false, true, true, false], [true])
  | 3 =>
      .seg (.modeP100, [false, true, false, false, true, false, true, true, false, false],
        [false, true])
  | 4 =>
      .seg (.modeP100, [false, false, true, false, false, false, false, true, true, false, true,
        true, false, false, false], [true])
  | 5 =>
      .seg (.modeP1, [false, true, false, false, true, false, true, false, false, true, true, false,
        true, true, false, false, false, false], [true])
  | e + 6 =>
      let wt := List.replicate (e + 2) false
      let v_in := [false, true, false, true, true, false, true, true, false, false, false] ++ wt
      let v_end := iterInc (2 ^ (1 + e + 1) - 2 ^ 1 - 1) v_in
      let q := e / 3
      mod3Branch e
        (.seg (.modeP2, false :: false :: (List.replicate (4 * q + 3) false
          ++ (true :: false :: v_end)), [true]))
        (.seg (.modeP100, false :: false :: (List.replicate (4 * q + 4) false
          ++ (true :: false :: v_end)), [true]))
        (.seg (.modeP1, false :: true :: (List.replicate (4 * q + 6) false
          ++ (true :: false :: v_end)), [true]))

private def nextSegP3After (b : Bool) (n k1 : Nat) (zt : List Bool) : NextSegRes :=
  match b with
  | false =>
      let u1 := incB (List.replicate n false)
      match List.replicate k1 false ++ true :: zt with
      | false :: z_tail => .seg (.modeP00010, false :: true :: false :: u1, z_tail)
      | [true] => .seg (.modeP0, false :: false :: true :: false :: u1, [true])
      | true :: c' :: zt' => .seg (.modeP10, false :: false :: true :: false :: u1, c' :: zt')
      | [] => .seg (.modeP3, false :: false :: u1, [])
  | true =>
      if k1 + 2 ≤ n then
        if n = 2 ∧ k1 = 0 ∧ zt = [] then
          .seg (.modeP0010, [false, false, false, true, true, true], [true])
        else
          p0PostCountNext k1 false (iterInc (2 ^ (k1 + 2) - 1) (List.replicate n false)) zt
      else if k1 = n - 1 then
        match zt with
        | [] => postN1aNext n
        | _ :: _ => postN1bNext n
      else
        .preHalt n

private def nextSeg (m : SegMode) (b : Bool) (u z : List Bool) : NextSegRes :=
  match m with
  | .modeP10 =>
      match z with
      | [] => .seg (.modeP2, false :: b :: incB u, [true])
      | c :: zt => .seg (.modeP2, false :: b :: incB u, incB (c :: zt))
  | .modeP1 =>
      match z with
      | [] => .seg (.modeP3, false :: b :: incB u, [true])
      | false :: zt => .seg (.modeP00010, false :: b :: incB u, zt)
      | true :: zt => .seg (.modeP2, false :: true :: b :: u, zt)
  | .modeP0010 =>
      match z with
      | [] => .seg (.modeP3, false :: true :: b :: u, [true])
      | false :: zt => .seg (.modeP00010, false :: true :: b :: u, zt)
      | [true] => .seg (.modeP0, false :: false :: true :: b :: u, [true])
      | true :: c' :: zt' => .seg (.modeP10, false :: false :: true :: b :: u, c' :: zt')
  | .modeP2 =>
      match splitNtz z with
      | none => .seg (.modeP3, false :: b :: incB u, [true])
      | some (0, s) => .seg (.modeP3, false :: true :: b :: u, incB s)
      | some (k' + 1, s) =>
          let v := iterInc (2 ^ (k' + 1) - 1) u
          let q := k' / 3
          mod3Branch k'
            (.seg (.modeP0, false :: false :: (List.replicate (4 * q) false ++ (true :: b :: v)),
              true :: incB s))
            (.seg (.modeP2, false :: true :: (List.replicate (4 * q + 2) false ++ (true :: b :: v)),
              incB s))
            (.seg (.modeP3, false :: false :: (List.replicate (4 * q + 3) false
              ++ (true :: b :: v)), incB s))
  | .modeP00010 =>
      match splitNtz z with
      | none => .seg (.modeP3, false :: b :: incB u, [false, true])
      | some (0, []) => .seg (.modeP0, false :: false :: true :: b :: u, [true])
      | some (0, c' :: zt') => .seg (.modeP100, false :: false :: true :: b :: u, c' :: zt')
      | some (k' + 1, s) =>
          let v := iterInc (2 ^ (k' + 2) - 2) u
          let q := k' / 3
          mod3Branch k'
            (.seg (.modeP1, false :: true :: (List.replicate (4 * q + 2) false ++ (true :: b :: v)),
              s))
            (.seg (.modeP2, false :: false :: (List.replicate (4 * q + 3) false
              ++ (true :: b :: v)), s))
            (match s with
              | [] =>
                  .seg (.modeP0, false :: false :: (List.replicate (4 * q + 4) false
                    ++ (true :: b :: v)), [true])
              | c'' :: s'' =>
                  .seg (.modeP100, false :: false :: (List.replicate (4 * q + 4) false
                    ++ (true :: b :: v)), c'' :: s''))
  | .modeP0 =>
      match splitNtz z with
      | none => .seg (.modeP3, false :: b :: incB u, [true])
      | some (0, s) => .seg (.modeP0010, false :: b :: incB u, s)
      | some (k' + 1, s) =>
          let v0 := iterInc (2 ^ (k' + 2) - 1) u
          p0PostCountNext k' b v0 s
  | .modeP100 =>
      match splitNtz z with
      | none => .seg (.modeP2, false :: b :: incB u, [true])
      | some (0, s) => .seg (.modeP0010, false :: true :: b :: incB u, s)
      | some (k' + 1, s) =>
          p0PostCountNext k' true (b :: iterInc (2 ^ (k' + 1)) u) s
  | .modeP3 =>
      let n := u.length
      let d := n - z.length
      let z_pad := z ++ List.replicate (d + 1) false
      let z1 := iterInc (rem u) z_pad
      let p := splitFirstFalse z1
      nextSegP3After b n p.1 (trimR p.2)

private def rTailB (b : Bool) (zn : List Bool) : List (TokR × ℕ) :=
  match b with
  | false => (.R1100, 0) :: (.R0, 0) :: encRRdata zn
  | true => (.R10, 0) :: (.R0, 0) :: (.R0, 0) :: (.R0, 0) :: encRRdata zn

private def pushL3AfterLF0 : List (TokL × ℕ) → List (TokL × ℕ)
  | (.L3, d) :: rest => (.LF, 0) :: (.L3, d + 1) :: rest
  | rest => (.LF, 0) :: (.L3, 0) :: rest

private def stepLF_mB (d0 : ℕ) (lr : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match d0 with
  | 0 => pushL3AfterLF0 lr
  | d0' + 1 => (.LF, 0) :: (.L3, 0) :: (.LF, d0') :: lr

private def stepLF_mE_R10 (dL : ℕ) (lr : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match dL with
  | 0 | 1 => pushL3AfterLF0 lr
  | dL' + 2 => (.LF, 0) :: (.L3, 0) :: (.LF, dL') :: lr

private def dropFalse3 (u : List Bool) : Option (List Bool) :=
  if u.take 3 = [false, false, false] then some (u.drop 3) else none

private def inc2 (z : List Bool) : List Bool := incB (incB z)

private def inc4 (z : List Bool) : List Bool := inc2 (inc2 z)

private def jump7 (z : List Bool) : List Bool := inc4 (inc2 (incB z))

private def stepMacroP3Fallback (b : Bool) (u z : List Bool) : Option Sys :=
  let zn := incB z
  if 0 < rem u ∧ zn.length ≤ u.length then
    some (mkSys .mB (encodeW u) ((.R3, 0) :: rTailB b zn))
  else
    match nextSeg .modeP3 b u z with
    | .seg (m2, w2, z2) => some (mkSys .mA (encodeW w2) (encodeRmA m2 z2))
    | .preHalt n_val => some (preHaltSys n_val)

private def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .mA =>
      let L := s.L
      let R := s.R
      if R = rHalt 0 ∨ R = rHalt 1 ∨ R = rHalt 2 then
        none
      else if L = [(.LF, 1), (.L3, 0)] ∧ R = [(.R10, 0)] then
        some (mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0)] [(.R1100, 0), (.R10, 0)])
      else
        match decodeW L, decodeRmA R with
        | false :: b :: u, some (m, z) =>
            if u.length < 2 then none
            else
              match m with
              | .modeP3 =>
                  match dropFalse3 u with
                  | some u_rest =>
                      let z_jump := jump7 z
                      if z_jump.length ≤ u.length then
                        let u2 := [true, true, true] ++ u_rest
                        some (mkSys .mA (encodeW (false :: b :: u2)) (encodeRmA .modeP3 z_jump))
                      else
                        stepMacroP3Fallback b u z
                  | none => stepMacroP3Fallback b u z
              | _ =>
                  match nextSeg m b u z with
                  | .seg (m2, w2, z2) => some (mkSys .mA (encodeW w2) (encodeRmA m2 z2))
                  | .preHalt n_val => some (preHaltSys n_val)
        | _, _ => none
  | .mB =>
      match s.L, s.R with
      | (.L3, d0) :: lr, (_, q) :: rt =>
          some (mkSys .mB lr ((.R3, q + d0 + 1) :: rt))
      | (.LF, d0) :: lr, R@(_ :: _) =>
          some (mkSys .mE (stepLF_mB d0 lr) R)
      | _, _ => none
  | .mE =>
      match s.R with
      | (.R3, d0) :: rt =>
          some (mkSys .mE (pushRun .LF d0 s.L) rt)
      | (.R1100, 0) :: rt =>
          some (mkSys .mA s.L ((.R0, 0) :: (.R0, 0) :: rt))
      | (_, _) :: rt =>
          match s.L with
          | (_, dL) :: lr => some (mkSys .mA (stepLF_mE_R10 dL lr) rt)
          | [] => none
      | [] => none

private def ValidMode : WordMode → List (TokL × ℕ) → List (TokR × ℕ) → Prop
  | .mA, L, R =>
      (L = [(.LF, 1), (.L3, 0)] ∧ R = [(.R10, 0)]) ∨
      (R = rHalt 0 ∨ R = rHalt 1 ∨ R = rHalt 2) ∨
      (∃ m z, R = encodeRmA m z ∧ ValidSeg (m, decodeW L, z))
  | .mB, L, R =>
      ∃ q b zn, R = (.R3, q) :: rTailB b zn ∧
        zn ≠ [] ∧ NoTrailZero zn ∧
        0 < rem (decodeW L) ∧
        2 ≤ q + (decodeW L).length ∧
        zn.length ≤ q + (decodeW L).length
  | .mE, L, R =>
      (L = [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0)] ∧ R = [(.R1100, 0), (.R10, 0)]) ∨
      (∃ q b zn u_e, L = encodeW (false :: u_e) ∧ R = (.R3, q) :: rTailB b zn ∧
        zn ≠ [] ∧ NoTrailZero zn ∧ 2 ≤ q + u_e.length ∧ zn.length ≤ q + u_e.length) ∨
      (∃ b zn u_new, L = encodeW (false :: false :: u_new) ∧ R = rTailB b zn ∧
        zn ≠ [] ∧ NoTrailZero zn ∧ 2 ≤ u_new.length ∧ zn.length ≤ u_new.length)

private def ValidState (s : Sys) : Prop :=
  MergedRunFrames specL s.L ∧
  MergedRunFrames specR s.R ∧
  AnchoredFrames specR s.R ∧
  ValidMode s.mode s.L s.R

private def altFrames : ℕ → List (TokL × ℕ)
  | 0 => [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0)]
  | D + 1 => (.LF, 0) :: (.L3, 0) :: altFrames D

private def iterVal (k : ℕ) (s : Sys) : Sys := (iterWordMacro stepMacro k s).getD s

private def s₀ : Sys := mkSys .mA [(.LF, 1), (.L3, 0)] [(.R10, 0)]

private def s1 : Sys := mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0)] [(.R1100, 0), (.R10, 0)]

private def s2 : Sys := mkSys .mA [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0)] [(.R0, 0), (.R0, 0),
    (.R10, 0)]

private def s4 : Sys := mkSys .mB [(.L3, 0), (.LF, 0), (.L3, 0)] [(.R3, 0), (.R10, 0), (.R0, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s24 : Sys := mkSys .mE [(.LF, 0), (.L3, 2), (.LF, 1)] [(.R3, 5), (.R10, 0), (.R0, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s44 : Sys := mkSys .mA [(.LF, 0), (.L3, 0), (.LF, 2), (.L3, 4), (.LF, 1)] [(.R0, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s64 : Sys := mkSys .mB [(.L3, 2), (.LF, 0), (.L3, 0), (.LF, 2), (.L3, 0),
    (.LF, 0)] [(.R3, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R10, 0)]

private def s94 : Sys := mkSys .mB [(.L3, 5), (.LF, 1), (.L3, 0), (.LF, 0)] [(.R3, 0), (.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s124 : Sys := mkSys .mB [(.L3, 2), (.LF, 1), (.L3, 1), (.LF, 0), (.L3, 0),
    (.LF, 0)] [(.R3, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s154 : Sys := mkSys .mB [(.L3, 3), (.LF, 2), (.L3, 1), (.LF, 0)] [(.R3, 0), (.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0),
        (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R10, 0)]

private def s184 : Sys := mkSys .mB [(.L3, 2), (.LF, 0), (.L3, 1), (.LF, 0), (.L3, 1),
    (.LF, 0)] [(.R3, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
          (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s214 : Sys := mkSys .mB [(.L3, 4), (.LF, 0), (.L3, 2), (.LF, 0)] [(.R3, 0), (.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s238 : Sys := mkSys .mB [(.L3, 8), (.LF, 0)] [(.R3, 0), (.R10, 0), (.R0, 0), (.R0, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s239 : Sys := mkSys .mB [(.LF, 0)] [(.R3, 9), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R10, 0)]

private def s240 : Sys := mkSys .mE [(.LF, 0), (.L3, 0)] [(.R3, 9), (.R10, 0), (.R0, 0), (.R0, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s241 : Sys := mkSys .mE [(.LF, 10), (.L3, 0)] [(.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R10, 0)]

private def s270 : Sys := mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0), (.LF, 2),
    (.L3, 0)] [(.R3, 3), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
            (.R10, 0)]

private def s300 : Sys := mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0), (.LF, 1),
    (.L3, 0)] [(.R3, 4), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0),
        (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s330 : Sys := mkSys .mE [(.LF, 0), (.L3, 3), (.LF, 1), (.L3, 0)] [(.R3, 3), (.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s360 : Sys := mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 0), (.LF, 0),
    (.L3, 0)] [(.R3, 5), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s390 : Sys := mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 1), (.L3, 1), (.LF, 0),
    (.L3, 0)] [(.R3, 3), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0),
          (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s420 : Sys := mkSys .mE [(.LF, 0), (.L3, 3), (.LF, 0), (.L3, 0)] [(.R3, 4), (.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
            (.R10, 0)]

private def s450 : Sys := mkSys .mE [(.LF, 0), (.L3, 1), (.LF, 2), (.L3, 1)] [(.R3, 3), (.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
            (.R0, 0), (.R10, 0)]

private def s480 : Sys := mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 1)] [(.R3, 6), (.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s510 : Sys := mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 0), (.L3, 1), (.LF, 0),
    (.L3, 1)] [(.R3, 3), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
            (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s540 : Sys := mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 1), (.L3, 2)] [(.R3, 4), (.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0),
        (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s570 : Sys := mkSys .mE [(.LF, 0), (.L3, 2), (.LF, 0), (.L3, 2)] [(.R3, 3), (.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
          (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
            (.R10, 0)]

private def s600 : Sys := mkSys .mE [(.LF, 0), (.L3, 4)] [(.R3, 5), (.R10, 0), (.R0, 0), (.R0, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s630 : Sys := mkSys .mE [(.LF, 5), (.L3, 1), (.LF, 0), (.L3, 2), (.LF, 6)] [(.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s660 : Sys := mkSys .mE [(.LF, 4), (.L3, 1), (.LF, 0), (.L3, 3), (.LF, 6)] [(.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s690 : Sys := mkSys .mE [(.LF, 11), (.L3, 0), (.LF, 5)] [(.R10, 0), (.R0, 0), (.R0, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
        (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s720 : Sys := mkSys .mE [(.LF, 4), (.L3, 0), (.LF, 0), (.L3, 0), (.LF, 3), (.L3, 0),
    (.LF, 5)] [(.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
        (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s750 : Sys := mkSys .mE [(.LF, 5), (.L3, 0), (.LF, 0), (.L3, 0), (.LF, 2), (.L3, 0),
    (.LF, 5)] [(.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0)]

private def s780 : Sys := mkSys .mE [(.LF, 4), (.L3, 3), (.LF, 2), (.L3, 0), (.LF, 5)] [(.R10, 0),
    (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0),
      (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0),
          (.R10, 0)]

private def s797 : Sys := mkSys .mE [(.LF, 0), (.L3, 0), (.LF, 1), (.L3, 0), (.LF, 1), (.L3, 0),
    (.LF, 5)] [(.R3, 4), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
      (.R0, 0), (.R10, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
        (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
          (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0), (.R0, 0),
            (.R0, 0), (.R10, 0)]

end BusyBeaver.M_1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LEHHH

