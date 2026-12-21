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

namespace BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

inductive Mode where
  | sEL1
  | sARA
  | sARB
  | sDL (k : ℕ)
  | sHalt
  deriving DecidableEq, Repr

inductive SegR where
  | r2
  | r3
  | r1 (z : ℕ)
  deriving DecidableEq, Repr

abbrev BaseL := List (ℕ × ℕ)

abbrev BaseR := List SegR

abbrev BaseState := Mode × BaseL × BaseR

def repCons {α : Type} (x : α) : ℕ → List α → List α
  | 0, rest => rest
  | n + 1, rest => x :: repCons x n rest

def repQ : ℕ → BaseL → BaseL
  | 0, rest => rest
  | n + 1, rest => (0, 0) :: (1, 0) :: repQ n rest

def repP : ℕ → BaseR → BaseR
  | 0, rest => rest
  | n + 1, rest => .r2 :: .r1 0 :: repP n rest

def z1Word : ℕ → List (Fin 2)
  | 0 => [0, 1]
  | z + 1 => 0 :: z1Word z

def rWord : SegR → List (Fin 2)
  | .r2 => [0, 1, 1]
  | .r3 => [0, 1, 1, 1]
  | .r1 z => z1Word z

def oWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | o + 1 => 1 :: oWord o

def lWord : ℕ × ℕ → List (Fin 2)
  | (0, o) => oWord o
  | (z + 1, o) => 0 :: lWord (z, o)

def expandBaseL : BaseL → List (Fin 2)
  | [] => []
  | p :: xs => lWord p ++ expandBaseL xs

def expandBaseR : BaseR → List (Fin 2)
  | [] => []
  | s :: xs => rWord s ++ expandBaseR xs

def pop : List (Fin 2) → Fin 2 × List (Fin 2)
  | [] => (0, [])
  | b :: xs => (b, xs)

def addLast (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | [m] => [m + k]
  | m :: m2 :: rest => m :: addLast k (m2 :: rest)

def bounceOut (k a : ℕ) (ms : List ℕ) : ℕ × List ℕ :=
  match ms with
  | [] => (a + 2 * k, [])
  | _ :: _ => (a + k, addLast k ms)

def push0L : BaseL → BaseL
  | [] => []
  | (z, o) :: bL => (z + 1, o) :: bL

def push1L : BaseL → BaseL
  | [] => [(0, 0)]
  | (0, o) :: bL => (0, o + 1) :: bL
  | (z + 1, o) :: bL => (0, 0) :: (z, o) :: bL

def encBlocks : List ℕ → BaseR → BaseR
  | [], tail => tail
  | m :: ms, tail => repP m (.r3 :: encBlocks ms tail)

def ValidMids : List ℕ → Prop
  | [] => True
  | [_] => True
  | m :: m2 :: rest => 1 ≤ m ∧ ValidMids (m2 :: rest)

def coreOut (A : ℕ) (ms : List ℕ) : ℕ × List ℕ :=
  match ms with
  | [] => (A, [])
  | _ :: _ => (A - 1, addLast 1 ms)

inductive WordMode where
  | sARB
  | sEL1
  | sEL1_10
  | sARA
  deriving DecidableEq, Repr

inductive TokL where
  | q
  | l20
  | l01
  deriving DecidableEq, Repr

inductive TokR where
  | p
  | r3
  | r2
  | r11
  | r12
  | r13
  deriving DecidableEq, Repr

def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .q   => [1, 0, 0, 1, 0]
    | .l20 => [0, 0, 1, 0]
    | .l01 => [1, 1, 0]
  stride
    | .q   => 1
    | .l20 => 1
    | .l01 => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .p   => [0, 1, 1, 0, 1]
    | .r3  => [0, 1, 1, 1]
    | .r2  => [0, 1, 1]
    | .r11 => [0, 0, 1]
    | .r12 => [0, 0, 0, 1]
    | .r13 => [0, 0, 0, 0, 1]
  stride
    | .p   => 1
    | .r3  => 1
    | .r2  => 0
    | .r11 => 0
    | .r12 => 1
    | .r13 => 1
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

abbrev Sys := WordSysState WordMode TokL TokR 0 0

abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

def tokLToBase : List (TokL × ℕ) → BaseL
  | [] => []
  | (.q, d) :: rest => repQ (d + 1) (tokLToBase rest)
  | (.l20, d) :: rest => repCons (2, 0) (d + 1) (tokLToBase rest)
  | (.l01, _) :: rest => (0, 1) :: tokLToBase rest

def tokRToBase : List (TokR × ℕ) → BaseR
  | [] => []
  | (.p, d) :: rest => repP (d + 1) (tokRToBase rest)
  | (.r3, d) :: rest => repCons .r3 (d + 1) (tokRToBase rest)
  | (.r2, _) :: rest => .r2 :: tokRToBase rest
  | (.r11, _) :: rest => .r1 1 :: tokRToBase rest
  | (.r12, d) :: rest => repCons (.r1 2) (d + 1) (tokRToBase rest)
  | (.r13, d) :: rest => repCons (.r1 3) (d + 1) (tokRToBase rest)

def fibB : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => fibB (k + 1) + fibB k + 2

def baseT : ℕ → BaseR
  | 0 => [.r1 2, .r2]
  | 1 => [.r1 3, .r1 2, .r3, .r2]
  | k + 2 => repCons (.r1 3) (fibB (k + 2)) (.r1 2 :: .r3 :: baseT k)

def baseTm1 : ℕ → BaseR
  | 0 => [.r2]
  | k + 1 => baseT k

def revL : List ℕ → BaseL → BaseL
  | [], L => L
  | a :: as, L => revL as ((2, 0) :: repQ a L)

def encStream : List ℕ → BaseR → BaseR
  | [], R => R
  | a :: as, R => repCons (.r1 3) a (.r1 2 :: encStream as R)

def encStreamNoEnd : List ℕ → BaseR → BaseR
  | [], R => R
  | [a], R => repCons (.r1 3) a R
  | a :: b :: rest, R => repCons (.r1 3) a (.r1 2 :: encStreamNoEnd (b :: rest) R)

def encStreamRest : List ℕ → BaseR → BaseR
  | [], R => R
  | a :: as, R => .r1 2 :: repCons (.r1 3) a (encStreamRest as R)

def encDrainTail : List ℕ → BaseR → BaseR
  | [], R => R
  | a :: as, R => .r3 :: repCons (.r1 3) a (encDrainTail as R)

def encDrainHead : List ℕ → ℕ → BaseR → BaseR
  | [], c, R => repCons (.r1 3) c R
  | b :: rest, c, R => repCons (.r1 3) b (.r3 :: encDrainHead rest c R)

def AllPos : List ℕ → Prop
  | [] => True
  | a :: as => 1 ≤ a ∧ AllPos as

end BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH

open Nat BusyBeaver

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

namespace BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH

inductive LTokKind where
  | pair (z o : ℕ)
  | q
  deriving DecidableEq, Repr

abbrev LTok := LTokKind × ℕ

inductive RTokKind where
  | r2
  | r3
  | r1 (z : ℕ)
  | p
  deriving DecidableEq, Repr

abbrev RTok := RTokKind × ℕ

abbrev State := Mode × List LTok × List RTok

def toBaseL : List LTok → BaseL
  | [] => []
  | (.pair z o, c) :: xs => repCons (z, o) (c + 1) (toBaseL xs)
  | (.q, c) :: xs => repQ (c + 1) (toBaseL xs)

def toBaseR : List RTok → BaseR
  | [] => []
  | (.r2, c) :: xs => repCons .r2 (c + 1) (toBaseR xs)
  | (.r3, c) :: xs => repCons .r3 (c + 1) (toBaseR xs)
  | (.r1 z, c) :: xs => repCons (.r1 z) (c + 1) (toBaseR xs)
  | (.p, c) :: xs => repP (c + 1) (toBaseR xs)

def pushTokL (k : LTokKind) (c : ℕ) : List LTok → List LTok
  | [] => [(k, c)]
  | (k0, c0) :: xs =>
    if k = k0 then (k0, (c + 1) + c0) :: xs
    else (k, c) :: (k0, c0) :: xs

def pushQN : ℕ → List LTok → List LTok
  | 0, xs => xs
  | n + 1, xs => pushTokL .q n xs

def pushPair1 (z o : ℕ) : List LTok → List LTok
  | [] => [(.pair z o, 0)]
  | (k0, c0) :: xs =>
    if z = 0 ∧ o = 0 ∧ k0 = .pair 1 0 then
      match c0 with
      | 0 => pushTokL .q 0 xs
      | c' + 1 => (.q, 0) :: (.pair 1 0, c') :: xs
    else
      pushTokL (.pair z o) 0 ((k0, c0) :: xs)

def popL : List LTok → Option ((ℕ × ℕ) × List LTok)
  | [] => none
  | (k, c) :: xs =>
    let rem := match c with | 0 => xs | c' + 1 => (k, c') :: xs
    match k with
    | .pair z o => some ((z, o), rem)
    | .q => some ((0, 0), pushTokL (.pair 1 0) 0 rem)

def push0LTok (L : List LTok) : List LTok :=
  match popL L with
  | none => []
  | some ((z, o), L1) => pushPair1 (z + 1) o L1

def push1LTok (L : List LTok) : List LTok :=
  match popL L with
  | none => pushPair1 0 0 []
  | some ((0, o), L1) => pushPair1 0 (o + 1) L1
  | some ((z + 1, o), L1) => pushPair1 0 0 (pushPair1 z o L1)

def segToKind : SegR → RTokKind
  | .r2 => .r2
  | .r3 => .r3
  | .r1 z => .r1 z

def pushTokR (k : RTokKind) (c : ℕ) : List RTok → List RTok
  | [] => [(k, c)]
  | (k0, c0) :: xs =>
    if k = k0 then (k0, (c + 1) + c0) :: xs
    else (k, c) :: (k0, c0) :: xs

def pushPN : ℕ → List RTok → List RTok
  | 0, xs => xs
  | n + 1, xs => pushTokR .p n xs

def pushSeg1 (s : SegR) : List RTok → List RTok
  | [] => [(segToKind s, 0)]
  | (k0, c0) :: xs =>
    if s = .r2 ∧ k0 = .r1 0 then
      match c0 with
      | 0 => pushTokR .p 0 xs
      | c' + 1 => (.p, 0) :: (.r1 0, c') :: xs
    else
      pushTokR (segToKind s) 0 ((k0, c0) :: xs)

def popR : List RTok → Option (SegR × List RTok)
  | [] => none
  | (k, c) :: xs =>
    let rem := match c with | 0 => xs | c' + 1 => (k, c') :: xs
    match k with
    | .r2 => some (.r2, rem)
    | .r3 => some (.r3, rem)
    | .r1 z => some (.r1 z, rem)
    | .p => some (.r2, pushTokR (.r1 0) 0 rem)

def parseMids : List RTok → Option (List ℕ × ℕ × List RTok)
  | (.r1 3, c0) :: rest => some ([], c0 + 1, rest)
  | (.p, cm) :: (.r3, 0) :: rAfter =>
    match parseMids rAfter with
    | some (msSub, cVal, rt) => some ((cm + 1) :: msSub, cVal, rt)
    | none => none
  | (.p, cm) :: (.r3, 1) :: (.r1 3, cc) :: rest =>
    some ([cm + 1, 0], cc + 1, rest)
  | _ => none

def parseEraBodyAux : ℕ → List RTok → Option (ℕ × List ℕ × ℕ × List RTok)
  | a, (.r3, 0) :: r3 =>
    match parseMids r3 with
    | some (ms, cVal, rt) => some (a, ms, cVal, rt)
    | none => none
  | a, (.r3, 1) :: (.r1 3, cc) :: rest =>
    some (a, [0], cc + 1, rest)
  | _, _ => none

def parseEraBody : List RTok → Option (ℕ × List ℕ × ℕ × List RTok)
  | (.p, ca) :: r2 => parseEraBodyAux (ca + 1) r2
  | r1 => parseEraBodyAux 0 r1

def pushBlocksTok : List ℕ → List RTok → List RTok
  | [], tail => tail
  | m :: ms, tail => pushPN m (pushTokR .r3 0 (pushBlocksTok ms tail))

def pushR13N : ℕ → List RTok → List RTok
  | 0, tail => tail
  | n + 1, tail => pushTokR (.r1 3) n tail

def buildEraBodyToks (aNew : ℕ) (msNew : List ℕ) (cRem : ℕ) (tail : List RTok) : List RTok :=
  pushPN aNew (pushTokR .r3 0 (pushBlocksTok msNew (pushR13N cRem tail)))

def sweepARBGo (acc : ℕ) (L : List LTok) : List RTok → ℕ × List LTok × List RTok
  | (.p, rc) :: rRest =>
    sweepARBGo (acc + 13 * (rc + 1)) (pushTokL .q rc L) rRest
  | (.r3, rc) :: rRest =>
    sweepARBGo (acc + 8 * (rc + 1)) (pushTokL (.pair 2 0) rc L) rRest
  | rRest => (acc, L, rRest)

def sweepEL1R14Go (acc : ℕ) : List LTok → List RTok → ℕ × List LTok × List RTok
  | (.q, cm) :: lRest, R =>
    sweepEL1R14Go (acc + 37 * (cm + 1)) lRest (pushTokR .p cm R)
  | (.pair 2 0, 0) :: (.q, cm) :: lRest, R =>
    sweepEL1R14Go (acc + 37 * (cm + 1) + 36) lRest
      (pushPN cm (pushTokR .r3 0 (pushTokR .p 0 R)))
  | lRest, R => (acc, lRest, R)

def sweepEL1Top10Go (acc : ℕ) : List LTok → List RTok → ℕ × List LTok × List RTok
  | (.q, lc) :: lRest, R =>
    sweepEL1Top10Go (acc + 7 * (lc + 1)) lRest (pushTokR (.r1 3) lc R)
  | (.pair 2 0, lc) :: lRest, R =>
    sweepEL1Top10Go (acc + 6 * (lc + 1)) lRest (pushTokR (.r1 2) lc R)
  | lRest, R => (acc, lRest, R)

def tryHubEra (L : List LTok) (R : List RTok) : Option (State × ℕ) :=
  match L, R with
  | [], (.r1 2, 0) :: r1 =>
    match parseEraBody r1 with
    | some (a, ms, cVal, rt) =>
      let r := ms.length
      let M := ms.sum
      let out := bounceOut cVal a ms
      let rOut := pushSeg1 (.r1 2) (buildEraBodyToks out.1 out.2 0 rt)
      let c := cVal * (50 * (a + M) + 44 * r + 93) + 50 * cVal * cVal
      some ((.sEL1, [], rOut), c)
    | none => none
  | _, _ => none

def trySubhubEra (L : List LTok) (R : List RTok) : Option (State × ℕ) :=
  match L with
  | (.pair 0 1, 0) :: (.q, cu) :: lt =>
    let uVal := cu + 1
    match parseEraBody R with
    | some (a, ms, cVal, rt) =>
      if 1 ≤ a then
        let kSteps := Nat.min uVal cVal
        let r := ms.length
        let M := ms.sum
        let out := bounceOut kSteps a ms
        let rOut := buildEraBodyToks out.1 out.2 (cVal - kSteps) rt
        let lOut := pushPair1 0 1 (pushQN (uVal - kSteps) lt)
        let c := kSteps * (50 * (a + M) + 44 * r + 39) + 50 * kSteps * kSteps
        some ((.sARB, lOut, rOut), c)
      else
        none
    | none => none
  | _ => none

def tryEL1R14Sweep (L : List LTok) (R : List RTok) : Option (State × ℕ) :=
  match R with
  | (.r1 4, rc) :: rTail =>
    let rBase := match rc with | 0 => rTail | rc' + 1 => (.r1 4, rc') :: rTail
    let sw := sweepEL1R14Go 0 L rBase
    if 0 < sw.1 then
      some ((.sEL1, sw.2.1, pushTokR (.r1 4) 0 sw.2.2), sw.1)
    else
      none
  | _ => none

def tryEL1Sweeps (L : List LTok) (R : List RTok) : Option (State × ℕ) :=
  match tryEL1R14Sweep L R with
  | some res => some res
  | none =>
    match L with
    | (.pair 1 0, 0) :: lTail =>
      let sw := sweepEL1Top10Go 0 lTail R
      if 0 < sw.1 then
        some ((.sEL1, pushPair1 1 0 sw.2.1, sw.2.2), sw.1)
      else
        none
    | (.pair 1 0, 1) :: (.q, cm) :: lt =>
      some ((.sEL1, pushTokL (.pair 1 0) 1 lt, pushTokR .p cm R), 15 * (cm + 1))
    | _ => none

def stepFast : State → Option (State × ℕ)
  | (.sHalt, _, _) => none
  | (.sEL1, L, R) =>
    match tryHubEra L R with
    | some res => some res
    | none =>
      match tryEL1Sweeps L R with
      | some res => some res
      | none =>
        match popL L with
        | none => some ((.sARA, [], R), 1)
        | some ((0, 0), L1) => some ((.sARB, push0LTok L1, R), 3)
        | some ((0, o + 1), L1) => some ((.sARB, pushPair1 0 o L1, R), 3)
        | some ((z + 1, o), L1) => some ((.sARA, pushPair1 z o L1, R), 1)
  | (.sARA, L, R) =>
    match popL L with
    | none => some ((.sARB, push1LTok [], R), 6)
    | some ((0, 0), L1) => some ((.sDL 2, L1, R), 4)
    | some ((0, 1), L1) => some ((.sHalt, push0LTok L1, R), 1)
    | some ((0, o + 2), L1) => some ((.sHalt, pushPair1 0 o L1, R), 1)
    | some ((z + 1, o), L1) => some ((.sARB, push1LTok (pushPair1 z o L1), R), 6)
  | (.sARB, L, R) =>
    match trySubhubEra L R with
    | some res => some res
    | none =>
      let sw := sweepARBGo 0 L R
      if 0 < sw.1 then
        some ((.sARB, sw.2.1, sw.2.2), sw.1)
      else
        match popR R with
        | none => some ((.sEL1, L, pushSeg1 .r2 []), 6)
        | some (.r2, R1) => some ((.sARB, push0LTok (push1LTok (push0LTok L)), R1), 7)
        | some (.r3, R1) => some ((.sARB, push0LTok (push0LTok (push1LTok (push0LTok L))), R1), 8)
        | some (.r1 0, R1) => some ((.sARB, push1LTok (push0LTok L), R1), 6)
        | some (.r1 1, R1) => some ((.sEL1, L, pushSeg1 .r3 R1), 6)
        | some (.r1 (z + 2), R1) => some ((.sEL1, L, pushSeg1 .r2 (pushSeg1 (.r1 z) R1)), 6)
  | (.sDL dk, L, R) =>
    match popL L with
    | none => some ((.sEL1, [], pushSeg1 (.r1 dk) R), 1)
    | some ((0, o), L1) => some ((.sDL (dk + o + 1), push0LTok L1, R), o + 1)
    | some ((z + 1, o), L1) => some ((.sEL1, pushPair1 z o L1, pushSeg1 (.r1 dk) R), 1)

def runBatchAux : ℕ → State → ℕ → State × ℕ
  | 0, s, acc => (s, acc)
  | k + 1, s, acc =>
    match stepFast s with
    | none => (s, acc)
    | some (s', c) => runBatchAux k s' (acc + c)

def s0Fast : State := (.sARB, [], [(.r3, 0)])

def s1Fast : State :=
  (.sARB, [], [(.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0),
    (.p, 2), (.r3, 0), (.p, 4), (.r1 3, 1), (.r1 2, 0), (.r3, 0), (.r2, 0)])

end BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH

open Nat BusyBeaver

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

namespace BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH

def tailM1 (k' : ℕ) : BaseR :=
  repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2)
    (.r1 2 :: .r3 :: baseT (k' + 1)))

def tailM1_m1 (k' : ℕ) : BaseR :=
  repCons (.r1 3) (fibB (k' + 2)) (.r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2)
    (.r1 2 :: .r3 :: baseT (k' + 1)))

def tailM1Z (k' : ℕ) : BaseR :=
  .r1 2 :: repCons (.r1 3) (fibB (k' + 1) + 2) (.r1 2 :: .r3 :: baseT (k' + 1))

def tailM2 (k' : ℕ) : BaseR :=
  repCons (.r1 3) (fibB (k' + 4)) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))

def tailM2Z (k' : ℕ) : BaseR :=
  .r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2)

def tailM3 (k' : ℕ) : BaseR :=
  repCons (.r1 3) (fibB (k' + 3) + 1)
    (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2)))

def tailM3Z (k' : ℕ) : BaseR :=
  .r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))

end BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH

open Nat BusyBeaver

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

namespace BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH

def tailM2_m1 (k' : ℕ) : BaseR :=
  repCons (.r1 3) (fibB (k' + 4) - 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3 :: baseT (k' + 2))

def tailM3_m1 (k' : ℕ) : BaseR :=
  repCons (.r1 3) (fibB (k' + 3))
    (.r1 2 :: repCons (.r1 3) (fibB (k' + 2) + 1) (.r1 2 :: .r1 3 :: .r1 2 :: .r3
      :: baseT (k' + 2)))

def tailTk_m3 (k' : ℕ) : BaseR :=
  repCons (.r1 3) (fibB (k' + 2) - 3) (.r1 2 :: .r3 :: baseT k')

end BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH

open Nat BusyBeaver

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

namespace BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH

def sysToBase (s : Sys) : BaseState :=
  match s.mode with
  | .sARB => (.sARB, tokLToBase s.L, tokRToBase s.R)
  | .sEL1 => (.sEL1, tokLToBase s.L, tokRToBase s.R)
  | .sEL1_10 => (.sEL1, (1, 0) :: tokLToBase s.L, tokRToBase s.R)
  | .sARA => (.sARA, tokLToBase s.L, tokRToBase s.R)

inductive NFam where
  | S1
  | S (k' : ℕ)
  | M1 (k' : ℕ)
  | M2 (k' : ℕ)
  | M3 (k' : ℕ)
  deriving DecidableEq, Repr

inductive ZFam where
  | Z1
  | Z (k' : ℕ)
  | M1Z (k' : ℕ)
  | M2Z (k' : ℕ)
  | M3Z (k' : ℕ)
  deriving DecidableEq, Repr

def sFamOf : ℕ → NFam
  | 0 => .S1
  | k' + 1 => .S k'

def zFamOf : ℕ → ZFam
  | 0 => .Z1
  | k' + 1 => .Z k'

def buildTW : ℕ → List (TokR × ℕ)
  | 0 => [(.r12, 0), (.r2, 0)]
  | 1 => [(.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
  | k + 2 => (.r13, fibB (k + 2) - 1) :: (.r12, 0) :: (.r3, 0) :: buildTW k

def NFam.tailW : NFam → List (TokR × ℕ)
  | .S1 => [(.r13, 1), (.r12, 0), (.r3, 0), (.r2, 0)]
  | .S k' => (.r13, fibB (k' + 2)) :: (.r12, 0) :: (.r3, 0) :: buildTW k'
  | .M1 k' =>
      (.r13, fibB (k' + 2)) :: (.r12, 0) :: (.r13, fibB (k' + 1) + 1) :: (.r12, 0) :: (.r3, 0) ::
        buildTW (k' + 1)
  | .M2 k' =>
      (.r13, fibB (k' + 4) - 1) :: (.r12, 0) :: (.r13, 0) :: (.r12, 0) :: (.r3, 0) ::
        buildTW (k' + 2)
  | .M3 k' =>
      (.r13, fibB (k' + 3)) :: (.r12, 0) :: (.r13, fibB (k' + 2)) :: (.r12, 0) :: (.r13, 0) ::
        (.r12, 0) :: (.r3, 0) :: buildTW (k' + 2)

def NFam.tailM1W : NFam → List (TokR × ℕ)
  | .S1 => [(.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
  | .S k' => (.r13, fibB (k' + 2) - 1) :: (.r12, 0) :: (.r3, 0) :: buildTW k'
  | .M1 k' =>
      (.r13, fibB (k' + 2) - 1) :: (.r12, 0) :: (.r13, fibB (k' + 1) + 1) :: (.r12, 0) ::
        (.r3, 0) :: buildTW (k' + 1)
  | .M2 k' =>
      (.r13, fibB (k' + 4) - 2) :: (.r12, 0) :: (.r13, 0) :: (.r12, 0) :: (.r3, 0) ::
        buildTW (k' + 2)
  | .M3 k' =>
      (.r13, fibB (k' + 3) - 1) :: (.r12, 0) :: (.r13, fibB (k' + 2)) :: (.r12, 0) :: (.r13, 0) ::
        (.r12, 0) :: (.r3, 0) :: buildTW (k' + 2)

def ZFam.tailRestW : ZFam → List (TokR × ℕ)
  | .Z1 => (.r3, 0) :: buildTW 1
  | .Z k' => (.r3, 0) :: buildTW (k' + 2)
  | .M1Z k' => (.r13, fibB (k' + 1) + 1) :: (.r12, 0) :: (.r3, 0) :: buildTW (k' + 1)
  | .M2Z k' => (.r13, 0) :: (.r12, 0) :: (.r3, 0) :: buildTW (k' + 2)
  | .M3Z k' =>
      (.r13, fibB (k' + 2)) :: (.r12, 0) :: (.r13, 0) :: (.r12, 0) :: (.r3, 0) :: buildTW (k' + 2)

def ZFam.tailW (f : ZFam) : List (TokR × ℕ) :=
  (.r12, 0) :: f.tailRestW

def pushOptR13 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | m + 1, R => (.r13, m) :: R

def pushOptQ : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | m + 1, L => (.q, m) :: L

def buildTailTkM3W (k' : ℕ) : List (TokR × ℕ) :=
  pushOptR13 (fibB (k' + 2) - 3) ((.r12, 0) :: (.r3, 0) :: buildTW k')

def pushMergeL (t : TokL) (cnt : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] =>
      match cnt with
      | 0 => []
      | c + 1 => [(t, c)]
  | (t0, d0) :: rest =>
      match cnt with
      | 0 => (t0, d0) :: rest
      | c + 1 =>
          if t == t0 && specL.stride t != 0 then (t0, d0 + c + 1) :: rest
          else (t, c) :: (t0, d0) :: rest

def pushMergeR (t : TokR) (cnt : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] =>
      match cnt with
      | 0 => []
      | c + 1 => [(t, c)]
  | (t0, d0) :: rest =>
      match cnt with
      | 0 => (t0, d0) :: rest
      | c + 1 =>
          if t == t0 && specR.stride t != 0 then (t0, d0 + c + 1) :: rest
          else (t, c) :: (t0, d0) :: rest

def encBlocksW : List ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | [], tail => tail
  | a :: as, tail => (.p, a - 1) :: (.r3, 0) :: encBlocksW as tail

def encNonZPre (A : List ℕ) (x : ℕ) : List (TokR × ℕ) :=
  encBlocksW A [(.p, x - 1)]

def revLW : List ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | [], L => L
  | a :: as, L => revLW as ((.l20, 0) :: (.q, a - 1) :: L)

def afterTurnL (A : List ℕ) : ℕ → List (TokL × ℕ)
  | 0 => []
  | 1 => pushMergeL .l20 1 (revLW A [])
  | x' + 2 => (.l20, 0) :: (.q, x') :: revLW A []

def encStreamW : List ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | [], tail => tail
  | a :: as, tail => (.r13, a - 1) :: (.r12, 0) :: encStreamW as tail

def encStreamEnd1W : List ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | [], tail => tail
  | [a], tail => (.r13, a - 1) :: (.r12, 1) :: tail
  | a :: b :: rest, tail => (.r13, a - 1) :: (.r12, 0) :: encStreamEnd1W (b :: rest) tail

def encSARAR (f : NFam) (A : List ℕ) : ℕ → List (TokR × ℕ)
  | 0 => []
  | 1 =>
      match A with
      | [] => (.r12, 1) :: (.r3, 0) :: f.tailM1W
      | a :: as => (.r12, 0) :: encStreamEnd1W (a :: as) ((.r3, 0) :: f.tailM1W)
  | x' + 2 => (.r12, 0) :: encStreamW (A ++ [x' + 1]) ((.r3, 0) :: f.tailM1W)

def revFlipARB : List (TokR × ℕ) → List (TokL × ℕ) → List (TokL × ℕ)
  | [], L => L
  | (.p, d) :: xs, L => revFlipARB xs ((.q, d) :: L)
  | (.r3, 0) :: xs, L => revFlipARB xs ((.l20, 0) :: L)
  | _ :: xs, L => revFlipARB xs L

def revFlipEL1 : List (TokL × ℕ) → List (TokR × ℕ) → List (TokR × ℕ)
  | [], R => R
  | (.q, d) :: xs, R => revFlipEL1 xs (pushMergeR .r13 (d + 1) R)
  | (.l20, d) :: xs, R => revFlipEL1 xs (pushMergeR .r12 (d + 1) R)
  | _ :: xs, R => revFlipEL1 xs R

def splitLast : List ℕ → Option (List ℕ × ℕ)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: rest =>
      match splitLast (y :: rest) with
      | some (pre, last) => some (x :: pre, last)
      | none => none

def matchTW : List (TokR × ℕ) → Option ℕ
  | [(.r12, 0), (.r2, 0)] => some 0
  | [(.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)] => some 1
  | (.r13, m) :: (.r12, 0) :: (.r3, 0) :: rest =>
      match matchTW rest with
      | some k => if m == fibB (k + 2) - 1 then some (k + 2) else none
      | none => none
  | _ => none

def matchNFamTailM1W : List (TokR × ℕ) → Option NFam
  | (.r13, m) :: (.r12, 0) :: (.r3, 0) :: rest =>
      match matchTW ((.r13, m) :: (.r12, 0) :: (.r3, 0) :: rest) with
      | some 1 => some .S1
      | some (k' + 2) => some (.S k')
      | _ => none
  | (.r13, m) :: (.r12, 0) :: (.r13, 0) :: (.r12, 0) :: (.r3, 0) :: rest =>
      match matchTW rest with
      | some (k' + 2) => if m == fibB (k' + 4) - 2 then some (.M2 k') else none
      | _ => none
  | (.r13, m) :: (.r12, 0) :: (.r13, d + 1) :: (.r12, 0) :: (.r3, 0) :: rest =>
      match matchTW rest with
      | some (k' + 1) =>
          if m == fibB (k' + 2) - 1 && d == fibB (k' + 1) then some (.M1 k') else none
      | _ => none
  | (.r13, m) :: (.r12, 0) :: (.r13, d) :: (.r12, 0) :: (.r13, 0) :: (.r12, 0) :: (.r3, 0)
      :: rest =>
      match matchTW rest with
      | some (k' + 2) =>
          if m == fibB (k' + 3) - 1 && d == fibB (k' + 2) then some (.M3 k') else none
      | _ => none
  | _ => none

def matchZFamTailRestW : List (TokR × ℕ) → Option ZFam
  | (.r3, 0) :: rest =>
      match matchTW rest with
      | some 1 => some .Z1
      | some (k' + 2) => some (.Z k')
      | _ => none
  | (.r13, 0) :: (.r12, 0) :: (.r3, 0) :: rest =>
      match matchTW rest with
      | some (k' + 2) => some (.M2Z k')
      | _ => none
  | (.r13, d + 1) :: (.r12, 0) :: (.r3, 0) :: rest =>
      match matchTW rest with
      | some (k' + 1) => if d == fibB (k' + 1) then some (.M1Z k') else none
      | _ => none
  | (.r13, d) :: (.r12, 0) :: (.r13, 0) :: (.r12, 0) :: (.r3, 0) :: rest =>
      match matchTW rest with
      | some (k' + 2) => if d == fibB (k' + 2) then some (.M3Z k') else none
      | _ => none
  | _ => none

def decodeBody : List (TokR × ℕ) → Option (List ℕ × ℕ × NFam)
  | (.r13, d) :: (.r12, 0) :: (.r3, 0) :: tail =>
      match matchNFamTailM1W tail with
      | some f => some ([], d + 2, f)
      | none => none
  | (.r13, d) :: (.r12, 1) :: (.r3, 0) :: tail =>
      match matchNFamTailM1W tail with
      | some f => some ([d + 1], 1, f)
      | none => none
  | (.r13, d) :: (.r12, 0) :: (.r13, d2) :: rest =>
      match decodeBody ((.r13, d2) :: rest) with
      | some (A, x, f) => some ((d + 1) :: A, x, f)
      | none => none
  | _ => none

def decodeSARAR : List (TokR × ℕ) → Option (NFam × List ℕ × ℕ)
  | (.r12, 1) :: (.r3, 0) :: tail =>
      match matchNFamTailM1W tail with
      | some .S1 => none
      | some f => some (f, [], 1)
      | none => none
  | (.r12, 0) :: rest =>
      match decodeBody rest with
      | some (A, x, f) =>
          match f with
          | .S1 => if 3 ≤ x then some (.S1, A, x) else none
          | _ => some (f, A, x)
      | none => none
  | _ => none

def decodeRevLW : List (TokL × ℕ) → List ℕ → Option (List ℕ)
  | [], acc => some acc
  | (.l20, 0) :: (.q, d) :: rest, acc => decodeRevLW rest ((d + 1) :: acc)
  | _, _ => none

def decodeZMid (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Option (ZFam × List ℕ × ℕ) :=
  match L, R with
  | (.l01, 0) :: (.q, d) :: L_rest, (.p, 0) :: R_rest =>
      match matchZFamTailRestW R_rest, decodeRevLW L_rest [] with
      | some f, some A =>
          match f with
          | .Z1 => if 2 ≤ d + 1 then some (.Z1, A, d + 1) else none
          | _ => some (f, A, d + 1)
      | _, _ => none
  | _, _ => none

abbrev mkNonZ (f : NFam) (A : List ℕ) (x : ℕ) : Sys :=
  mkSys .sARB [] (encNonZPre A x ++ f.tailW)

abbrev mkZ (f : ZFam) (A : List ℕ) (a : ℕ) : Sys :=
  mkSys .sARB [] (encBlocksW (A ++ [a]) [] ++ f.tailW)

def predictBounceNonZ (f : NFam) (A : List ℕ) (x : ℕ) : Sys :=
  match f with
  | .S1 =>
      mkNonZ (.S 0) ((A.sum + x - 1) :: A) (x - 2)
  | .S k' =>
      let bk := fibB (k' + 2)
      if bk + 2 ≤ x then
        mkNonZ (.S (k' + 1)) ((A.sum + x - 1) :: A) (x - bk - 1)
      else if x == bk + 1 then
        match splitLast A with
        | none => mkZ (zFamOf k') [] (fibB (k' + 4) + fibB (k' + 3))
        | some (A_pre, aLast) =>
            mkZ (zFamOf k') ((A.sum + fibB (k' + 4) - 1) :: A_pre) (aLast + fibB (k' + 3) + 1)
      else if 2 ≤ x then
        mkNonZ (sFamOf k') ((3 * A.sum + bk + x - 3) :: A) (x + fibB (k' + 1) + 3)
      else
        match splitLast A with
        | none => mkNonZ (sFamOf k') [bk + 1] (fibB (k' + 1) + 3)
        | some (A_pre, a) =>
            if bk + 1 ≤ a then
              mkNonZ (.M1 k') ((A_pre.sum + a) :: A_pre) (a - bk)
            else if a == bk then
              match splitLast A_pre with
              | none => mkZ (.M1Z k') [] (3 * bk + 2)
              | some (A_pre', aLast) =>
                  mkZ (.M1Z k') ((A_pre.sum + 2 * bk + 1) :: A_pre') (aLast + bk + 1)
            else
              mkNonZ (sFamOf k') ((3 * A_pre.sum + bk + a - 2) :: (A_pre ++ [a + 1]))
                (fibB (k' + 1) + 3)
  | .M1 k' =>
      let bk1 := fibB (k' + 3)
      if bk1 + 2 ≤ x then
        mkNonZ (.M2 k') ((A.sum + x - 1) :: A) (x - bk1 - 1)
      else if x == bk1 + 1 then
        match splitLast A with
        | none => mkZ (.M2Z k') [] (2 * fibB (k' + 4) + bk1)
        | some (A_pre, aLast) =>
            mkZ (.M2Z k') ((A.sum + fibB (k' + 4) + bk1) :: A_pre) (aLast + fibB (k' + 4))
      else if 2 ≤ x then
        mkNonZ (.S k') ((3 * A.sum + bk1 + x - 3) :: (A ++ [x + fibB (k' + 2) + 1])) 2
      else
        match splitLast A with
        | none => mkNonZ (.S k') [bk1 + 1, fibB (k' + 2) + 1] 2
        | some (A_pre, a) =>
            if bk1 + 1 ≤ a then
              mkNonZ (.M3 k') ((A_pre.sum + a) :: A_pre) (a - bk1)
            else if a == bk1 then
              match splitLast A_pre with
              | none => mkZ (.M3Z k') [] (3 * bk1 + 2)
              | some (A_pre', aLast) =>
                  mkZ (.M3Z k') ((A_pre.sum + 2 * bk1 + 1) :: A_pre') (aLast + bk1 + 1)
            else
              mkNonZ (.S k') ((3 * A_pre.sum + bk1 + a - 2) :: (A_pre ++ [a + 1,
                fibB (k' + 2) + 1])) 2
  | .M2 k' =>
      let bk2 := fibB (k' + 4)
      if bk2 + 1 ≤ x then
        mkSys .sARA
          ((.l01, 0) :: pushOptQ (x - bk2 - 1) (revLW A ((.l20, 0) :: [(.q, A.sum + x - 3)])))
          ((.p, 2 * bk2 - 1) :: (.r2, 0) :: (.r12, 0) :: (.p, 4) :: (.r3, 0) :: buildTailTkM3W k')
      else if x == bk2 then
        mkNonZ (sFamOf k')
          ((4 * A.sum + 4 * bk2 + fibB (k' + 2) - 8) ::
            (((2 * A.sum + bk2 - 3) :: (A.sum + bk2 - 2) :: A) ++ [2 * bk2]))
          (fibB (k' + 1) + 5)
      else if 2 ≤ x then
        mkNonZ (sFamOf k')
          ((7 * A.sum + 3 * bk2 + fibB (k' + 2) + 3 * x - 9) :: (A ++ [bk2 + x]))
          (fibB (k' + 1) + 5)
      else
        match splitLast A with
        | none =>
            mkNonZ (sFamOf k') [3 * bk2 + fibB (k' + 2) - 1, bk2] (fibB (k' + 1) + 5)
        | some (A_pre, a) =>
            if bk2 ≤ a then
              mkSys .sARA
                ((.l01, 0) :: pushOptQ (a - bk2) (revLW A_pre ((.l20, 0)
                  :: [(.q, A_pre.sum + a - 2)])))
                ((.p, bk2 - 1) :: (.r2, 0) :: (.r11, 0) :: (.r13, bk2 - 1) :: (.p, 5) :: (.r3, 0) ::
                  buildTailTkM3W k')
            else if a == bk2 - 1 then
              mkNonZ (sFamOf k')
                ((4 * A_pre.sum + 4 * bk2 + fibB (k' + 2) - 8) ::
                  (((2 * A_pre.sum + bk2 - 3) :: (A_pre.sum + bk2 - 2) :: A_pre) ++ [bk2, bk2]))
                (fibB (k' + 1) + 5)
            else
              mkNonZ (sFamOf k')
                ((7 * A_pre.sum + 3 * bk2 + fibB (k' + 2) + 3 * a - 6) :: (A_pre ++ [a + 1, bk2]))
                (fibB (k' + 1) + 5)
  | .M3 k' =>
      let bk2 := fibB (k' + 4)
      if bk2 + 1 ≤ x then
        mkSys .sARA
          ((.l01, 0) :: pushOptQ (x - bk2 - 1) (revLW A ((.l20, 0) :: [(.q, A.sum + x - 3)])))
          ((.p, bk2 + fibB (k' + 3)) :: (.r2, 0) :: (.r11, 0) :: (.r13, fibB (k' + 2)) :: (.p, 5) ::
            (.r3, 0) :: buildTailTkM3W k')
      else if x == bk2 then
        mkNonZ (sFamOf k')
          ((4 * A.sum + 4 * bk2 + fibB (k' + 2) - 8) ::
            (((2 * A.sum + bk2 - 3) :: (A.sum + bk2 - 2) :: A) ++
              [bk2 + fibB (k' + 3) + 1, fibB (k' + 2) + 1]))
          (fibB (k' + 1) + 5)
      else if 2 ≤ x then
        mkNonZ (sFamOf k')
          ((7 * A.sum + 3 * bk2 + fibB (k' + 2) + 3 * x - 9) ::
            (A ++ [fibB (k' + 3) + 1 + x, fibB (k' + 2) + 1]))
          (fibB (k' + 1) + 5)
      else
        match splitLast A with
        | none =>
            mkNonZ (sFamOf k')
              [3 * bk2 + fibB (k' + 2) - 1, fibB (k' + 3) + 1, fibB (k' + 2) + 1]
              (fibB (k' + 1) + 5)
        | some (A_pre, a) =>
            if bk2 ≤ a then
              mkSys .sARA
                ((.l01, 0) :: pushOptQ (a - bk2) (revLW A_pre ((.l20, 0)
                  :: [(.q, A_pre.sum + a - 2)])))
                ((.p, bk2 - 1) :: (.r2, 0) :: (.r11, 0) :: (.r13, fibB (k' + 3)) :: (.r3, 0) ::
                  (.r13, fibB (k' + 2)) :: (.p, 5) :: (.r3, 0) :: buildTailTkM3W k')
            else if a == bk2 - 1 then
              mkNonZ (sFamOf k')
                ((4 * A_pre.sum + 4 * bk2 + fibB (k' + 2) - 8) ::
                  (((2 * A_pre.sum + bk2 - 3) :: (A_pre.sum + bk2 - 2) :: A_pre) ++
                    [bk2, fibB (k' + 3) + 1, fibB (k' + 2) + 1]))
                (fibB (k' + 1) + 5)
            else
              mkNonZ (sFamOf k')
                ((7 * A_pre.sum + 3 * bk2 + fibB (k' + 2) + 3 * a - 6) ::
                  (A_pre ++ [a + 1, fibB (k' + 3) + 1, fibB (k' + 2) + 1]))
                (fibB (k' + 1) + 5)

def predictBounceZ (f : ZFam) (A : List ℕ) (a : ℕ) : Sys :=
  match f with
  | .Z1 =>
      match A with
      | [] => mkNonZ (.S 0) [] a
      | a0 :: A_rest => mkNonZ (.S 0) ((a0 + 1) :: A_rest) (a - 1)
  | .Z k' =>
      let bk := fibB (k' + 2)
      if bk + 1 ≤ a then
        match A with
        | [] => mkNonZ (.S (k' + 1)) [] (a - bk + 1)
        | a0 :: A_rest => mkNonZ (.S (k' + 1)) ((a0 + 1) :: A_rest) (a - bk)
      else if a == bk then
        match A with
        | [] => mkNonZ (sFamOf k') [] (fibB (k' + 3) + 2)
        | a0 :: A_rest =>
            match splitLast A_rest with
            | none => mkZ (zFamOf k') [] (a0 + fibB (k' + 4) + fibB (k' + 1) + 3)
            | some (A_mid, aLast) =>
                mkZ (zFamOf k') ((a0 + fibB (k' + 3) + 2) :: A_mid) (aLast + fibB (k' + 3) + 1)
      else
        match A with
        | [] => mkNonZ (sFamOf k') [] (fibB (k' + 3) + 2)
        | a0 :: A_rest =>
            mkNonZ (sFamOf k') ((2 * a0 + A_rest.sum + bk - a) :: A_rest) (a + fibB (k' + 1) + 4)
  | .M1Z k' =>
      match A with
      | [] => mkNonZ (.S k') [a + fibB (k' + 1) + 3] 2
      | a0 :: A_rest => mkNonZ (.S k') ((a0 + fibB (k' + 1) + 3) :: (A_rest ++ [a])) 2
  | .M2Z k' =>
      match A with
      | [] => mkNonZ (sFamOf k') [2 * a + fibB (k' + 2) + 1] (fibB (k' + 1) + 5)
      | a0 :: A_rest =>
          mkNonZ (sFamOf k') ((2 * a0 + A_rest.sum + a + fibB (k' + 2) + 1) :: (A_rest ++ [a]))
            (fibB (k' + 1) + 5)
  | .M3Z k' =>
      match A with
      | [] =>
          mkNonZ (sFamOf k')
            [2 * a + 2 * (fibB (k' + 3) + fibB (k' + 2) - fibB (k' + 1)), fibB (k' + 2) + 1]
            (fibB (k' + 1) + 5)
      | a0 :: A_rest =>
          mkNonZ (sFamOf k')
            ((2 * a0 + A_rest.sum + a + 2 * (fibB (k' + 3) + fibB (k' + 2) - fibB (k' + 1))) ::
              (A_rest ++ [a, fibB (k' + 2) + 1]))
            (fibB (k' + 1) + 5)

def s0R : List (TokR × ℕ) := [(.r3, 0)]

def s0 : Sys := mkSys .sARB [] s0R

def s1R : List (TokR × ℕ) :=
  [(.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0),
    (.p, 2), (.r3, 0), (.p, 4), (.r13, 1), (.r12, 0), (.r3, 0), (.r2, 0)]

def stepMacro (s : Sys) : Option Sys :=
  match s.mode, s.L, s.R with
  | .sARB, [], [(.r3, 0)] =>
      some (mkSys .sARB [] s1R)
  | .sARB, (.l01, 0) :: L_rest, R =>
      match decodeZMid ((.l01, 0) :: L_rest) R with
      | some (f, A, a) => some (predictBounceZ f A a)
      | none => none
  | .sARB, L, (.p, d) :: R_rest =>
      some (mkSys .sARB ((.q, d) :: L) R_rest)
  | .sARB, L, (.r3, 0) :: R_rest =>
      some (mkSys .sARB ((.l20, 0) :: L) R_rest)
  | .sARB, L, (.r13, m) :: R_rest =>
      let R_rem := match m with | 0 => R_rest | m' + 1 => (.r13, m') :: R_rest
      some (mkSys .sEL1 L ((.r2, 0) :: (.r11, 0) :: R_rem))
  | .sARB, (.l20, 0) :: L_rest, (.r12, 0) :: R_rest =>
      some (mkSys .sARB ((.l01, 0) :: L_rest) ((.p, 0) :: R_rest))
  | .sEL1, (.q, d) :: L_rest, (.r2, 0) :: (.r11, 0) :: R_rest =>
      let L_new := match d with
        | 0 => pushMergeL .l20 1 L_rest
        | d' + 1 => (.l20, 0) :: (.q, d') :: L_rest
      some (mkSys .sEL1_10 L_new ((.r3, 0) :: R_rest))
  | .sEL1_10, (.q, d) :: L_rest, R =>
      some (mkSys .sEL1_10 L_rest (pushMergeR .r13 (d + 1) R))
  | .sEL1_10, (.l20, d) :: L_rest, R =>
      some (mkSys .sEL1_10 L_rest (pushMergeR .r12 (d + 1) R))
  | .sEL1_10, [], R =>
      some (mkSys .sARA [] (pushMergeR .r12 1 R))
  | .sARA, [], R =>
      match decodeSARAR R with
      | some (f, A, x) => some (predictBounceNonZ f A x)
      | none => none
  | _, _, _ => none

def s_depth (D : ℕ) : Sys :=
  mkSys .sARB [] (encNonZPre (List.replicate D 1) 3 ++ NFam.S1.tailW)

def s_fam (d : ℕ) : Sys :=
  mkSys .sARB [] ((.p, d + 2) :: NFam.S1.tailW)

def s1 : Sys := mkSys .sARB [] [(.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 2),
    (.r3, 0), (.p, 4), (.r13, 1), (.r12, 0), (.r3, 0), (.r2, 0)]

def s2 : Sys := mkSys .sARB [(.q, 27)] [(.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 2),
    (.r3, 0), (.p, 4), (.r13, 1), (.r12, 0), (.r3, 0), (.r2, 0)]

def s3 : Sys := mkSys .sARB [(.l20, 0), (.q, 27)] [(.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 2),
    (.r3, 0), (.p, 4), (.r13, 1), (.r12, 0), (.r3, 0), (.r2, 0)]

def s11 : Sys := mkSys .sEL1 [(.q, 4), (.l20, 0), (.q, 2), (.l20, 0), (.q, 5), (.l20, 0), (.q, 11),
    (.l20, 0), (.q, 27)] [(.r2, 0), (.r11, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

def s12 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 3), (.l20, 0), (.q, 2), (.l20, 0), (.q, 5),
    (.l20, 0), (.q, 11), (.l20, 0), (.q, 27)] [(.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s16 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 5), (.l20, 0), (.q, 11), (.l20, 0),
    (.q, 27)] [(.r13, 2), (.r12, 0), (.r13, 3), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
      (.r2, 0)]

def s23 : Sys := mkSys .sARA [] [(.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5),
    (.r12, 0), (.r13, 2), (.r12, 0), (.r13, 3), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
      (.r2, 0)]

private def s32 : Sys := mkSys .sARB [(.l20, 0), (.q, 5), (.l20, 0), (.q, 11), (.l20, 0), (.q, 27),
    (.l20, 0), (.q, 52)] [(.p, 2), (.r3, 0), (.p, 2), (.r13, 3), (.r12, 0), (.r3, 0), (.r12, 0),
      (.r2, 0)]

private def s48 : Sys := mkSys .sEL1_10 [(.q, 52)] [(.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11),
    (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 2), (.r12, 0), (.r13, 1), (.r12, 0), (.r3, 0),
      (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

def s64 : Sys := mkSys .sARB [(.q, 6), (.l20, 0), (.q, 2), (.l20, 0), (.q, 5), (.l20, 0), (.q, 11),
    (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308)] [(.r13, 1), (.r12, 0), (.r3, 0),
      (.r2, 0)]

def s67 : Sys := mkSys .sEL1_10 [(.q, 5), (.l20, 0), (.q, 2), (.l20, 0), (.q, 5), (.l20, 0),
    (.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0),
      (.q, 308)] [(.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

def s68 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 2), (.l20, 0), (.q, 5), (.l20, 0), (.q, 11),
    (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308)] [(.r13, 5), (.r12, 0), (.r3, 0),
      (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

def s73 : Sys := mkSys .sEL1_10 [(.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0),
    (.q, 308)] [(.r12, 0), (.r13, 5), (.r12, 0), (.r13, 2), (.r12, 0), (.r13, 5), (.r12, 0),
      (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

def s74 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0),
    (.q, 308)] [(.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 2), (.r12, 0), (.r13, 5),
      (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s80 : Sys := mkSys .sEL1_10 [] [(.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0),
    (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 2), (.r12, 0),
      (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

def s82 : Sys := mkSys .sARB [] [(.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0),
    (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 2), (.r3, 0), (.p, 4),
      (.r13, 3), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

def s83 : Sys := mkSys .sARB [(.q, 416)] [(.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0),
    (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 2), (.r3, 0), (.p, 4),
      (.r13, 3), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s96 : Sys := mkSys .sARB [(.l20, 0), (.q, 2), (.l20, 0), (.q, 5), (.l20, 0), (.q, 11),
    (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0),
      (.q, 416)] [(.p, 4), (.r13, 3), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s112 : Sys := mkSys .sEL1_10 [(.q, 308), (.l20, 0), (.q, 416)] [(.r12, 0), (.r13, 52),
    (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 2),
      (.r12, 0), (.r13, 3), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0),
        (.r2, 0)]

private def s128 : Sys := mkSys .sARB [(.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52),
    (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831)] [(.r3, 0), (.p, 5), (.r3, 0),
      (.p, 2), (.r3, 0), (.p, 0), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
        (.r2, 0)]

private def s144 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0),
    (.q, 416), (.l20, 0), (.q, 831)] [(.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5),
      (.r12, 0), (.r13, 2), (.r12, 1), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0),
        (.r12, 0), (.r3, 0), (.r2, 0)]

private def s160 : Sys := mkSys .sARB [(.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0),
    (.q, 4977)] [(.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0),
      (.p, 5), (.r3, 0), (.p, 3), (.r3, 0), (.p, 5), (.r13, 3), (.r12, 0), (.r3, 0), (.r12, 0),
        (.r2, 0)]

private def s176 : Sys := mkSys .sEL1_10 [(.q, 4), (.l20, 0), (.q, 3), (.l20, 0), (.q, 5),
    (.l20, 0), (.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0),
      (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977)] [(.r12, 0), (.r3, 0), (.r13, 2),
        (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s192 : Sys := mkSys .sEL1_10 [(.q, 831), (.l20, 0), (.q, 4977)] [(.r12, 0), (.r13, 416),
    (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11),
      (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 3), (.r12, 0), (.r13, 4), (.r12, 0), (.r3, 0),
        (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s208 : Sys := mkSys .sARB [(.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416),
    (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643)] [(.r3, 0), (.p, 27),
      (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 3), (.r3, 0), (.p, 1), (.r13, 6),
        (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s224 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 5), (.l20, 0), (.q, 11), (.l20, 0),
    (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831),
      (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643)] [(.r13, 3), (.r12, 0), (.r13, 0), (.r12, 0),
        (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s240 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 6643)] [(.r13, 4977), (.r12, 0),
    (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0),
      (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 3), (.r12, 0),
        (.r13, 0), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0),
          (.r3, 0), (.r2, 0)]

private def s256 : Sys := mkSys .sARB [(.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0),
    (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0),
      (.q, 39853)] [(.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0),
        (.p, 3), (.r3, 0), (.p, 7), (.r13, 3), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s272 : Sys := mkSys .sEL1_10 [(.q, 3), (.l20, 0), (.q, 5), (.l20, 0), (.q, 11),
    (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0),
      (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0),
        (.q, 39853)] [(.r12, 0), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0),
          (.r12, 0), (.r2, 0)]

private def s288 : Sys := mkSys .sEL1_10 [(.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0),
    (.q, 39853)] [(.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0),
      (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0),
        (.r13, 3), (.r12, 0), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0),
          (.r12, 0), (.r2, 0)]

private def s304 : Sys := mkSys .sARB [(.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643),
    (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143)] [(.r3, 0), (.p, 416), (.r3, 0), (.p, 308),
      (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0),
        (.p, 3), (.r3, 0), (.p, 3), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
          (.r2, 0)]

private def s320 : Sys := mkSys .sARB [(.q, 3), (.l20, 0), (.q, 3), (.l20, 0), (.q, 5), (.l20, 0),
    (.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416),
      (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853),
        (.l20, 0), (.q, 53143)] [(.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
          (.r2, 0)]

private def s336 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0),
    (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0),
      (.q, 53143)] [(.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0),
        (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 3), (.r12, 0), (.r13, 2), (.r12, 0),
          (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s352 : Sys := mkSys .sARB [(.l20, 0), (.q, 318849)] [(.p, 53143), (.r3, 0), (.p, 39853),
    (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0),
      (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5),
        (.r3, 0), (.p, 3), (.r3, 0), (.p, 9), (.r13, 3), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s368 : Sys := mkSys .sARB [(.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0),
    (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0),
      (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849)] [(.p, 27), (.r3, 0), (.p, 11),
        (.r3, 0), (.p, 5), (.r3, 0), (.p, 3), (.r3, 0), (.p, 9), (.r13, 3), (.r12, 0), (.r3, 0),
          (.r12, 0), (.r2, 0)]

private def s384 : Sys := mkSys .sEL1_10 [(.q, 5), (.l20, 0), (.q, 11), (.l20, 0), (.q, 27),
    (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831),
      (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143),
        (.l20, 0), (.q, 318849)] [(.r12, 0), (.r13, 3), (.r12, 0), (.r13, 8), (.r12, 0), (.r3, 0),
          (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s400 : Sys := mkSys .sEL1_10 [(.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0),
    (.q, 53143), (.l20, 0), (.q, 318849)] [(.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831),
      (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27),
        (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 3), (.r12, 0), (.r13, 8),
          (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s416 : Sys := mkSys .sARB [(.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849),
    (.l20, 0), (.q, 425139)] [(.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831),
      (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0),
        (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 3), (.r3, 0), (.p, 5), (.r13, 6), (.r12, 0),
          (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s432 : Sys := mkSys .sARB [(.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52),
    (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977),
      (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
        (.q, 318849), (.l20, 0), (.q, 425139)] [(.r3, 0), (.p, 5), (.r3, 0), (.p, 3), (.r3, 0),
          (.p, 5), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s448 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0),
    (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0),
      (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849),
        (.l20, 0), (.q, 425139)] [(.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 3), (.r12, 0),
          (.r13, 4), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0),
            (.r3, 0), (.r2, 0)]

private def s464 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849),
    (.l20, 0), (.q, 425139)] [(.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977),
      (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52),
        (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 3),
          (.r12, 0), (.r13, 4), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0),
            (.r12, 0), (.r3, 0), (.r2, 0)]

private def s480 : Sys := mkSys .sARB [(.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0),
    (.q, 425139), (.l20, 0), (.q, 2550821)] [(.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0),
      (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52),
        (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 3), (.r3, 0),
          (.p, 11), (.r13, 3), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s496 : Sys := mkSys .sARB [(.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0),
    (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0),
      (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849),
        (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821)] [(.p, 11), (.r3, 0), (.p, 5), (.r3, 0),
          (.p, 3), (.r3, 0), (.p, 11), (.r13, 3), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s512 : Sys := mkSys .sEL1_10 [(.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52),
    (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977),
      (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
        (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821)] [(.r12, 0), (.r13, 5),
          (.r12, 0), (.r13, 3), (.r12, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0),
            (.r3, 0), (.r12, 0), (.r2, 0)]

private def s528 : Sys := mkSys .sEL1_10 [(.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
    (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821)] [(.r12, 0), (.r13, 6643),
      (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0),
        (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0),
          (.r13, 5), (.r12, 0), (.r13, 3), (.r12, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2),
            (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s544 : Sys := mkSys .sARB [(.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
    (.q, 3401103)] [(.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0),
      (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0),
        (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5),
          (.r3, 0), (.p, 3), (.r3, 0), (.p, 7), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0),
            (.r12, 0), (.r3, 0), (.r2, 0)]

private def s560 : Sys := mkSys .sARB [(.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831),
    (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143),
      (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
        (.q, 3401103)] [(.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0),
          (.p, 5), (.r3, 0), (.p, 3), (.r3, 0), (.p, 7), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0),
            (.r12, 0), (.r3, 0), (.r2, 0)]

private def s576 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 3), (.l20, 0), (.q, 5), (.l20, 0),
    (.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416),
      (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853),
        (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0),
          (.q, 2550821), (.l20, 0), (.q, 3401103)] [(.r13, 6), (.r12, 0), (.r3, 0), (.r13, 5),
            (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s592 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0),
    (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139),
      (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103)] [(.r13, 831), (.r12, 0), (.r13, 416),
        (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11),
          (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 3), (.r12, 0), (.r13, 6), (.r12, 0), (.r3, 0),
            (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s608 : Sys := mkSys .sEL1_10 [] [(.r13, 3401103), (.r12, 0), (.r13, 2550821), (.r12, 0),
    (.r13, 425139), (.r12, 0), (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853),
      (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0),
        (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27),
          (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 3), (.r12, 0), (.r13, 6),
            (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
              (.r2, 0)]

private def s624 : Sys := mkSys .sARB [(.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
    (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103),
      (.l20, 0), (.q, 6802203)] [(.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0),
        (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11),
          (.r3, 0), (.p, 5), (.r3, 0), (.p, 3), (.r3, 0), (.p, 0), (.r13, 11), (.r12, 0), (.r3, 0),
            (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s640 : Sys := mkSys .sARB [(.l20, 0), (.q, 11), (.l20, 0), (.q, 27), (.l20, 0),
    (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0),
      (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
        (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103),
          (.l20, 0), (.q, 6802203)] [(.p, 5), (.r3, 0), (.p, 3), (.r3, 0), (.p, 0), (.r13, 11),
            (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s656 : Sys := mkSys .sEL1_10 [(.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416),
    (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853),
      (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0),
        (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203)] [(.r12, 0), (.r13, 27),
          (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 3), (.r12, 1), (.r3, 0),
            (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s672 : Sys := mkSys .sEL1_10 [(.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0),
    (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203)] [(.r12, 0), (.r13, 53143),
      (.r12, 0), (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0),
        (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52),
          (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 3),
            (.r12, 1), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0),
              (.r12, 0), (.r2, 0)]

private def s688 : Sys := mkSys .sARB [(.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0),
    (.q, 40813203)] [(.r3, 0), (.p, 2550821), (.r3, 0), (.p, 425139), (.r3, 0), (.p, 318849),
      (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977),
        (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0),
          (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 8),
            (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s704 : Sys := mkSys .sARB [(.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643),
    (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0),
      (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203),
        (.l20, 0), (.q, 40813203)] [(.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52),
          (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0),
            (.p, 8), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s720 : Sys := mkSys .sARB [(.q, 8), (.l20, 0), (.q, 4), (.l20, 0), (.q, 5), (.l20, 0),
    (.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416),
      (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853),
        (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0),
          (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0),
            (.q, 40813203)] [(.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
              (.r2, 0)]

private def s736 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0),
    (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
      (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103),
        (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203)] [(.r13, 308), (.r12, 0), (.r13, 52),
          (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4),
            (.r12, 0), (.r13, 7), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0),
              (.r12, 0), (.r3, 0), (.r2, 0)]

private def s752 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103),
    (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203)] [(.r13, 425139), (.r12, 0), (.r13, 318849),
      (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0),
        (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308),
          (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5),
            (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 7), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0),
              (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s768 : Sys := mkSys .sARB [(.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203),
    (.l20, 0), (.q, 54417613)] [(.p, 3401103), (.r3, 0), (.p, 2550821), (.r3, 0), (.p, 425139),
      (.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643),
        (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308),
          (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0),
            (.p, 4), (.r3, 0), (.p, 1), (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0),
              (.r3, 0), (.r12, 0), (.r2, 0)]

private def s784 : Sys := mkSys .sARB [(.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0),
    (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139),
      (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0),
        (.q, 40813203), (.l20, 0), (.q, 54417613)] [(.p, 831), (.r3, 0), (.p, 416), (.r3, 0),
          (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5),
            (.r3, 0), (.p, 4), (.r3, 0), (.p, 1), (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2),
              (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s800 : Sys := mkSys .sARB [(.l20, 0), (.q, 4), (.l20, 0), (.q, 5), (.l20, 0), (.q, 11),
    (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0),
      (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0),
        (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821),
          (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
            (.q, 54417613)] [(.p, 1), (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0),
              (.r3, 0), (.r12, 0), (.r2, 0)]

private def s816 : Sys := mkSys .sEL1_10 [(.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831),
    (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143),
      (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
        (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
          (.q, 54417613)] [(.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11),
            (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 0), (.r12, 0), (.r3, 0),
              (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s832 : Sys := mkSys .sEL1_10 [(.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
    (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
      (.q, 54417613)] [(.r12, 0), (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0),
        (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831),
          (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0),
            (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4),
              (.r12, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2),
                (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s848 : Sys := mkSys .sARB [(.q, 54417613), (.l20, 0), (.q, 326505669)] [(.r3, 0),
    (.p, 40813203), (.r3, 0), (.p, 6802203), (.r3, 0), (.p, 3401103), (.r3, 0), (.p, 2550821),
      (.r3, 0), (.p, 425139), (.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853),
        (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416),
          (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0),
            (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 10), (.r13, 6), (.r12, 0), (.r3, 0),
              (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s864 : Sys := mkSys .sARB [(.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849),
    (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0),
      (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
        (.q, 326505669)] [(.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0),
          (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0),
            (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 10), (.r13, 6),
              (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s880 : Sys := mkSys .sARB [(.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52),
    (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977),
      (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
        (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103),
          (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
            (.q, 326505669)] [(.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 10), (.r13, 6),
              (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s896 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0),
    (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0),
      (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849),
        (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0),
          (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
            (.q, 326505669)] [(.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0),
              (.r13, 9), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0),
                (.r3, 0), (.r2, 0)]

private def s912 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849),
    (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0),
      (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
        (.q, 326505669)] [(.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977),
          (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0),
            (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5),
              (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 9), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0),
                (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s928 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 326505669)] [(.r13, 54417613), (.r12, 0),
    (.r13, 40813203), (.r12, 0), (.r13, 6802203), (.r12, 0), (.r13, 3401103), (.r12, 0),
      (.r13, 2550821), (.r12, 0), (.r13, 425139), (.r12, 0), (.r13, 318849), (.r12, 0),
        (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977),
          (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0),
            (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5),
              (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 9), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0),
                (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s944 : Sys := mkSys .sARB [(.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203),
    (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
      (.q, 435340899)] [(.p, 2550821), (.r3, 0), (.p, 425139), (.r3, 0), (.p, 318849), (.r3, 0),
        (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0),
          (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0),
            (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 3),
              (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s960 : Sys := mkSys .sARB [(.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0),
    (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0),
      (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203),
        (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
          (.q, 435340899)] [(.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27),
            (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 3), (.r13, 11),
              (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s976 : Sys := mkSys .sEL1 [(.q, 3), (.l20, 0), (.q, 4), (.l20, 0), (.q, 5), (.l20, 0),
    (.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416),
      (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853),
        (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0),
          (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0),
            (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
              (.q, 435340899)] [(.r2, 0), (.r11, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2),
                (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s992 : Sys := mkSys .sEL1_10 [(.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977),
    (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849),
      (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0),
        (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
          (.q, 326505669), (.l20, 0), (.q, 435340899)] [(.r12, 0), (.r13, 308), (.r12, 0),
            (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5),
              (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r13, 10),
                (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1008 : Sys := mkSys .sEL1_10 [(.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0),
    (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669),
      (.l20, 0), (.q, 435340899)] [(.r12, 0), (.r13, 425139), (.r12, 0), (.r13, 318849), (.r12, 0),
        (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977),
          (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0),
            (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5),
              (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r13, 10),
                (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1024 : Sys := mkSys .sARB [(.q, 2612045381)] [(.r3, 0), (.p, 435340899), (.r3, 0),
    (.p, 326505669), (.r3, 0), (.p, 54417613), (.r3, 0), (.p, 40813203), (.r3, 0), (.p, 6802203),
      (.r3, 0), (.p, 3401103), (.r3, 0), (.p, 2550821), (.r3, 0), (.p, 425139), (.r3, 0),
        (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0),
          (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0),
            (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4),
              (.r3, 0), (.p, 12), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
                (.r2, 0)]

private def s1040 : Sys := mkSys .sARB [(.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
    (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613),
      (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
        (.q, 2612045381)] [(.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853),
          (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416),
            (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11),
              (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 12), (.r13, 6), (.r12, 0),
                (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s1056 : Sys := mkSys .sARB [(.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831),
    (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143),
      (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
        (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
          (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
            (.q, 2612045381)] [(.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0),
              (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 12), (.r13, 6), (.r12, 0), (.r3, 0),
                (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s1072 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 4), (.l20, 0), (.q, 5), (.l20, 0),
    (.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416),
      (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853),
        (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0),
          (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0),
            (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
              (.q, 435340899), (.l20, 0), (.q, 2612045381)] [(.r13, 11), (.r12, 0), (.r3, 0),
                (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s1088 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0),
    (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139),
      (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0),
        (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
          (.q, 435340899), (.l20, 0), (.q, 2612045381)] [(.r13, 831), (.r12, 0), (.r13, 416),
            (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0),
              (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 11),
                (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
                  (.r2, 0)]

private def s1104 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203),
    (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
      (.q, 2612045381)] [(.r13, 3401103), (.r12, 0), (.r13, 2550821), (.r12, 0), (.r13, 425139),
        (.r12, 0), (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0),
          (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416),
            (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0),
              (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 11),
                (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
                  (.r2, 0)]

private def s1120 : Sys := mkSys .sARB [(.l20, 0), (.q, 3482727183)] [(.p, 2612045381), (.r3, 0),
    (.p, 435340899), (.r3, 0), (.p, 326505669), (.r3, 0), (.p, 54417613), (.r3, 0), (.p, 40813203),
      (.r3, 0), (.p, 6802203), (.r3, 0), (.p, 3401103), (.r3, 0), (.p, 2550821), (.r3, 0),
        (.p, 425139), (.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853),
          (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416),
            (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11),
              (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 5), (.r13, 11), (.r12, 0),
                (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1136 : Sys := mkSys .sARB [(.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103),
    (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
      (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
        (.q, 3482727183)] [(.p, 425139), (.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0),
          (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0),
            (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0),
              (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 5), (.r13, 11),
                (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1152 : Sys := mkSys .sARB [(.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0),
    (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
      (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103),
        (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
          (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
            (.q, 3482727183)] [(.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0),
              (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 5), (.r13, 11),
                (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1168 : Sys := mkSys .sEL1_10 [(.q, 4), (.l20, 0), (.q, 4), (.l20, 0), (.q, 5),
    (.l20, 0), (.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0),
      (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0),
        (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139),
          (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0),
            (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
              (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
                (.q, 3482727183)] [(.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2),
                  (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1184 : Sys := mkSys .sEL1_10 [(.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643),
    (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0),
      (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203),
        (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
          (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
            (.q, 3482727183)] [(.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0),
              (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5),
                (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 4), (.r12, 0), (.r3, 0), (.r13, 10),
                  (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1200 : Sys := mkSys .sEL1_10 [(.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0),
    (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
      (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183)] [(.r12, 0),
        (.r13, 2550821), (.r12, 0), (.r13, 425139), (.r12, 0), (.r13, 318849), (.r12, 0),
          (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977),
            (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0),
              (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5),
                (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 4), (.r12, 0), (.r3, 0), (.r13, 10),
                  (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1216 : Sys := mkSys .sARA [] [(.r12, 0), (.r13, 3482727183), (.r12, 0),
    (.r13, 2612045381), (.r12, 0), (.r13, 435340899), (.r12, 0), (.r13, 326505669), (.r12, 0),
      (.r13, 54417613), (.r12, 0), (.r13, 40813203), (.r12, 0), (.r13, 6802203), (.r12, 0),
        (.r13, 3401103), (.r12, 0), (.r13, 2550821), (.r12, 0), (.r13, 425139), (.r12, 0),
          (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0),
            (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416),
              (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0),
                (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 4),
                  (.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0),
                    (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1232 : Sys := mkSys .sARB [(.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
    (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
      (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081)] [(.r3, 0),
        (.p, 3401103), (.r3, 0), (.p, 2550821), (.r3, 0), (.p, 425139), (.r3, 0), (.p, 318849),
          (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977),
            (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52),
              (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4),
                (.r3, 0), (.p, 14), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
                  (.r2, 0)]

private def s1248 : Sys := mkSys .sARB [(.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853),
    (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0),
      (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203),
        (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899),
          (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
            (.q, 20896363081)] [(.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308),
              (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5),
                (.r3, 0), (.p, 4), (.r3, 0), (.p, 14), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0),
                  (.r12, 0), (.r3, 0), (.r2, 0)]

private def s1264 : Sys := mkSys .sARB [(.q, 4), (.l20, 0), (.q, 5), (.l20, 0), (.q, 11), (.l20, 0),
    (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831),
      (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143),
        (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
          (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
            (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
              (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
                (.q, 20896363081)] [(.r3, 0), (.p, 14), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0),
                  (.r12, 0), (.r3, 0), (.r2, 0)]

private def s1280 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0),
    (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0),
      (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821),
        (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
          (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
            (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
              (.q, 20896363081)] [(.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11),
                (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 13), (.r12, 0),
                  (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
                    (.r2, 0)]

private def s1296 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821),
    (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
      (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
        (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
          (.q, 20896363081)] [(.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853),
            (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0),
              (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27),
                (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0),
                  (.r13, 13), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0),
                    (.r12, 0), (.r3, 0), (.r2, 0)]

private def s1312 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183),
    (.l20, 0), (.q, 20896363081)] [(.r13, 435340899), (.r12, 0), (.r13, 326505669), (.r12, 0),
      (.r13, 54417613), (.r12, 0), (.r13, 40813203), (.r12, 0), (.r13, 6802203), (.r12, 0),
        (.r13, 3401103), (.r12, 0), (.r13, 2550821), (.r12, 0), (.r13, 425139), (.r12, 0),
          (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0),
            (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416),
              (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0),
                (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 13),
                  (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0),
                    (.r3, 0), (.r2, 0)]

private def s1328 : Sys := mkSys .sARB [(.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183),
    (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451)] [(.p, 435340899), (.r3, 0),
      (.p, 326505669), (.r3, 0), (.p, 54417613), (.r3, 0), (.p, 40813203), (.r3, 0), (.p, 6802203),
        (.r3, 0), (.p, 3401103), (.r3, 0), (.p, 2550821), (.r3, 0), (.p, 425139), (.r3, 0),
          (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643),
            (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308),
              (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5),
                (.r3, 0), (.p, 4), (.r3, 0), (.p, 7), (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2),
                  (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1344 : Sys := mkSys .sARB [(.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821),
    (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
      (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
        (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0),
          (.q, 27861817451)] [(.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0),
            (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0),
              (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0),
                (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 7), (.r13, 11), (.r12, 0), (.r3, 0),
                  (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1360 : Sys := mkSys .sARB [(.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0),
    (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0),
      (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821),
        (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
          (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
            (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0),
              (.q, 27861817451)] [(.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0),
                (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 7), (.r13, 11), (.r12, 0), (.r3, 0),
                  (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1376 : Sys := mkSys .sEL1_10 [(.q, 4), (.l20, 0), (.q, 5), (.l20, 0), (.q, 11),
    (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0),
      (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0),
        (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821),
          (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
            (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
              (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081),
                (.l20, 0), (.q, 27861817451)] [(.r12, 0), (.r13, 6), (.r12, 0), (.r3, 0),
                  (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0),
                    (.r2, 0)]

private def s1392 : Sys := mkSys .sEL1_10 [(.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0),
    (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139),
      (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0),
        (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
          (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
            (.q, 20896363081), (.l20, 0), (.q, 27861817451)] [(.r12, 0), (.r13, 831), (.r12, 0),
              (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27),
                (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0),
                  (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2),
                    (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1408 : Sys := mkSys .sEL1_10 [(.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
    (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
      (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0),
        (.q, 27861817451)] [(.r12, 0), (.r13, 3401103), (.r12, 0), (.r13, 2550821), (.r12, 0),
          (.r13, 425139), (.r12, 0), (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0),
            (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831),
              (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0),
                (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4),
                  (.r12, 0), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0),
                    (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1424 : Sys := mkSys .sEL1_10 [(.q, 27861817451)] [(.r12, 0), (.r13, 20896363081),
    (.r12, 0), (.r13, 3482727183), (.r12, 0), (.r13, 2612045381), (.r12, 0), (.r13, 435340899),
      (.r12, 0), (.r13, 326505669), (.r12, 0), (.r13, 54417613), (.r12, 0), (.r13, 40813203),
        (.r12, 0), (.r13, 6802203), (.r12, 0), (.r13, 3401103), (.r12, 0), (.r13, 2550821),
          (.r12, 0), (.r13, 425139), (.r12, 0), (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0),
            (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831),
              (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0),
                (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4),
                  (.r12, 0), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0),
                    (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1440 : Sys := mkSys .sARB [(.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
    (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0),
      (.q, 27861817451), (.l20, 0), (.q, 167170904685)] [(.r3, 0), (.p, 54417613), (.r3, 0),
        (.p, 40813203), (.r3, 0), (.p, 6802203), (.r3, 0), (.p, 3401103), (.r3, 0), (.p, 2550821),
          (.r3, 0), (.p, 425139), (.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0),
            (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0),
              (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0),
                (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 16), (.r13, 6),
                  (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s1456 : Sys := mkSys .sARB [(.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0),
    (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203),
      (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
        (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
          (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0),
            (.q, 167170904685)] [(.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977),
              (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52),
                (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4),
                  (.r3, 0), (.p, 16), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0),
                    (.r3, 0), (.r2, 0)]

private def s1472 : Sys := mkSys .sARB [(.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308),
    (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643),
      (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0),
        (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203),
          (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669),
            (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183),
              (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0),
                (.q, 167170904685)] [(.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4),
                  (.r3, 0), (.p, 16), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0),
                    (.r3, 0), (.r2, 0)]

private def s1488 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 11), (.l20, 0), (.q, 27), (.l20, 0),
    (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0),
      (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
        (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103),
          (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
            (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
              (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451),
                (.l20, 0), (.q, 167170904685)] [(.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0),
                  (.r13, 15), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0),
                    (.r12, 0), (.r3, 0), (.r2, 0)]

private def s1504 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143),
    (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
      (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613),
        (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381),
          (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451),
            (.l20, 0), (.q, 167170904685)] [(.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0),
              (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52),
                (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0),
                  (.r13, 4), (.r12, 0), (.r13, 15), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0),
                    (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s1520 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669),
    (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
      (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0),
        (.q, 167170904685)] [(.r13, 40813203), (.r12, 0), (.r13, 6802203), (.r12, 0),
          (.r13, 3401103), (.r12, 0), (.r13, 2550821), (.r12, 0), (.r13, 425139), (.r12, 0),
            (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0),
              (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416),
                (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0),
                  (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 15),
                    (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0),
                      (.r3, 0), (.r2, 0)]

private def s1536 : Sys := mkSys .sEL1_10 [] [(.r13, 167170904685), (.r12, 0), (.r13, 27861817451),
    (.r12, 0), (.r13, 20896363081), (.r12, 0), (.r13, 3482727183), (.r12, 0), (.r13, 2612045381),
      (.r12, 0), (.r13, 435340899), (.r12, 0), (.r13, 326505669), (.r12, 0), (.r13, 54417613),
        (.r12, 0), (.r13, 40813203), (.r12, 0), (.r13, 6802203), (.r12, 0), (.r13, 3401103),
          (.r12, 0), (.r13, 2550821), (.r12, 0), (.r13, 425139), (.r12, 0), (.r13, 318849),
            (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0),
              (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308),
                (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0),
                  (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 15), (.r12, 0), (.r3, 0),
                    (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s1552 : Sys := mkSys .sARB [(.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381),
    (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451),
      (.l20, 0), (.q, 167170904685), (.l20, 0), (.q, 222894539591)] [(.p, 326505669), (.r3, 0),
        (.p, 54417613), (.r3, 0), (.p, 40813203), (.r3, 0), (.p, 6802203), (.r3, 0), (.p, 3401103),
          (.r3, 0), (.p, 2550821), (.r3, 0), (.p, 425139), (.r3, 0), (.p, 318849), (.r3, 0),
            (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977),
              (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52),
                (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4),
                  (.r3, 0), (.p, 9), (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0),
                    (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1568 : Sys := mkSys .sARB [(.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0),
    (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203),
      (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
        (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0),
          (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0),
            (.q, 222894539591)] [(.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0),
              (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0),
                (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0),
                  (.p, 4), (.r3, 0), (.p, 9), (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0),
                    (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1584 : Sys := mkSys .sARB [(.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0),
    (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0),
      (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139),
        (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0),
          (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
            (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
              (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0), (.q, 167170904685),
                (.l20, 0), (.q, 222894539591)] [(.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5),
                  (.r3, 0), (.p, 4), (.r3, 0), (.p, 9), (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2),
                    (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1600 : Sys := mkSys .sEL1_10 [(.q, 5), (.l20, 0), (.q, 11), (.l20, 0), (.q, 27),
    (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831),
      (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143),
        (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
          (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
            (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
              (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081),
                (.l20, 0), (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0),
                  (.q, 222894539591)] [(.r12, 0), (.r13, 4), (.r12, 0), (.r13, 8), (.r12, 0),
                    (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0),
                      (.r12, 0), (.r2, 0)]

private def s1616 : Sys := mkSys .sEL1_10 [(.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0),
    (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821),
      (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
        (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
          (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0),
            (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0),
              (.q, 222894539591)] [(.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0),
                (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27),
                  (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0),
                    (.r13, 8), (.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2),
                      (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1632 : Sys := mkSys .sEL1_10 [(.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
    (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
      (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0),
        (.q, 167170904685), (.l20, 0), (.q, 222894539591)] [(.r12, 0), (.r13, 6802203), (.r12, 0),
          (.r13, 3401103), (.r12, 0), (.r13, 2550821), (.r12, 0), (.r13, 425139), (.r12, 0),
            (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0),
              (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416),
                (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0),
                  (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 8),
                    (.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0),
                      (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1648 : Sys := mkSys .sEL1_10 [(.q, 167170904685), (.l20, 0),
    (.q, 222894539591)] [(.r12, 0), (.r13, 27861817451), (.r12, 0), (.r13, 20896363081), (.r12, 0),
      (.r13, 3482727183), (.r12, 0), (.r13, 2612045381), (.r12, 0), (.r13, 435340899), (.r12, 0),
        (.r13, 326505669), (.r12, 0), (.r13, 54417613), (.r12, 0), (.r13, 40813203), (.r12, 0),
          (.r13, 6802203), (.r12, 0), (.r13, 3401103), (.r12, 0), (.r13, 2550821), (.r12, 0),
            (.r13, 425139), (.r12, 0), (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0),
              (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0),
                (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52),
                  (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0),
                    (.r13, 4), (.r12, 0), (.r13, 8), (.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0),
                      (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1664 : Sys := mkSys .sARB [(.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0),
    (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0), (.q, 222894539591), (.l20, 0),
      (.q, 1337367237521)] [(.r3, 0), (.p, 2612045381), (.r3, 0), (.p, 435340899), (.r3, 0),
        (.p, 326505669), (.r3, 0), (.p, 54417613), (.r3, 0), (.p, 40813203), (.r3, 0),
          (.p, 6802203), (.r3, 0), (.p, 3401103), (.r3, 0), (.p, 2550821), (.r3, 0), (.p, 425139),
            (.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0),
              (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0),
                (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0),
                  (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 18), (.r13, 6), (.r12, 0), (.r3, 0),
                    (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s1680 : Sys := mkSys .sARB [(.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0),
    (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669),
      (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183),
        (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0), (.q, 167170904685),
          (.l20, 0), (.q, 222894539591), (.l20, 0), (.q, 1337367237521)] [(.r3, 0), (.p, 425139),
            (.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0),
              (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0),
                (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0),
                  (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 18), (.r13, 6), (.r12, 0), (.r3, 0),
                    (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s1696 : Sys := mkSys .sARB [(.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977),
    (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849),
      (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0),
        (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
          (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
            (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0),
              (.q, 167170904685), (.l20, 0), (.q, 222894539591), (.l20, 0),
                (.q, 1337367237521)] [(.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27),
                  (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 18),
                    (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s1712 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 17), (.l20, 0), (.q, 4), (.l20, 0),
    (.q, 5), (.l20, 0), (.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308),
      (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643),
        (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0),
          (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0),
            (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
              (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
                (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451),
                  (.l20, 0), (.q, 167170904685), (.l20, 0), (.q, 222894539591), (.l20, 0),
                    (.q, 1337367237521)] [(.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0),
                      (.r12, 0), (.r3, 0), (.r2, 0)]

private def s1728 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0),
    (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0),
      (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203),
        (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
          (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
            (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0), (.q, 167170904685),
              (.l20, 0), (.q, 222894539591), (.l20, 0), (.q, 1337367237521)] [(.r13, 416),
                (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0),
                  (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 17),
                    (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0),
                      (.r3, 0), (.r2, 0)]

private def s1744 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203),
    (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
      (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
        (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0),
          (.q, 222894539591), (.l20, 0), (.q, 1337367237521)] [(.r13, 2550821), (.r12, 0),
            (.r13, 425139), (.r12, 0), (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0),
              (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0),
                (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52),
                  (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0),
                    (.r13, 4), (.r12, 0), (.r13, 17), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0),
                      (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s1760 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 20896363081), (.l20, 0),
    (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0), (.q, 222894539591), (.l20, 0),
      (.q, 1337367237521)] [(.r13, 3482727183), (.r12, 0), (.r13, 2612045381), (.r12, 0),
        (.r13, 435340899), (.r12, 0), (.r13, 326505669), (.r12, 0), (.r13, 54417613), (.r12, 0),
          (.r13, 40813203), (.r12, 0), (.r13, 6802203), (.r12, 0), (.r13, 3401103), (.r12, 0),
            (.r13, 2550821), (.r12, 0), (.r13, 425139), (.r12, 0), (.r13, 318849), (.r12, 0),
              (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0),
                (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0),
                  (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11),
                    (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 17), (.r12, 0),
                      (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
                        (.r2, 0)]

private def s1776 : Sys := mkSys .sARB [(.l20, 0), (.q, 1337367237521), (.l20, 0),
    (.q, 1783156316707)] [(.p, 222894539591), (.r3, 0), (.p, 167170904685), (.r3, 0),
      (.p, 27861817451), (.r3, 0), (.p, 20896363081), (.r3, 0), (.p, 3482727183), (.r3, 0),
        (.p, 2612045381), (.r3, 0), (.p, 435340899), (.r3, 0), (.p, 326505669), (.r3, 0),
          (.p, 54417613), (.r3, 0), (.p, 40813203), (.r3, 0), (.p, 6802203), (.r3, 0),
            (.p, 3401103), (.r3, 0), (.p, 2550821), (.r3, 0), (.p, 425139), (.r3, 0), (.p, 318849),
              (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0),
                (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0),
                  (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0),
                    (.p, 4), (.r3, 0), (.p, 11), (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2),
                      (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1792 : Sys := mkSys .sARB [(.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899),
    (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081),
      (.l20, 0), (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0), (.q, 222894539591),
        (.l20, 0), (.q, 1337367237521), (.l20, 0), (.q, 1783156316707)] [(.p, 54417613), (.r3, 0),
          (.p, 40813203), (.r3, 0), (.p, 6802203), (.r3, 0), (.p, 3401103), (.r3, 0), (.p, 2550821),
            (.r3, 0), (.p, 425139), (.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0),
              (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831),
                (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27),
                  (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 11),
                    (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0),
                      (.r2, 0)]

private def s1808 : Sys := mkSys .sARB [(.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0),
    (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203),
      (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
        (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
          (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0),
            (.q, 222894539591), (.l20, 0), (.q, 1337367237521), (.l20, 0),
              (.q, 1783156316707)] [(.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977),
                (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52),
                  (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4),
                    (.r3, 0), (.p, 11), (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0),
                      (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1824 : Sys := mkSys .sARB [(.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0),
    (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0),
      (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849),
        (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0),
          (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
            (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
              (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451),
                (.l20, 0), (.q, 167170904685), (.l20, 0), (.q, 222894539591), (.l20, 0),
                  (.q, 1337367237521), (.l20, 0), (.q, 1783156316707)] [(.p, 11), (.r3, 0), (.p, 5),
                    (.r3, 0), (.p, 4), (.r3, 0), (.p, 11), (.r13, 11), (.r12, 0), (.r3, 0),
                      (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1840 : Sys := mkSys .sEL1_10 [(.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52),
    (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977),
      (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
        (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103),
          (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
            (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
              (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451),
                (.l20, 0), (.q, 167170904685), (.l20, 0), (.q, 222894539591), (.l20, 0),
                  (.q, 1337367237521), (.l20, 0), (.q, 1783156316707)] [(.r12, 0), (.r13, 5),
                    (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 10),
                      (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1856 : Sys := mkSys .sEL1_10 [(.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
    (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103),
      (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
        (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
          (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0),
            (.q, 167170904685), (.l20, 0), (.q, 222894539591), (.l20, 0), (.q, 1337367237521),
              (.l20, 0), (.q, 1783156316707)] [(.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977),
                (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0),
                  (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5),
                    (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 10),
                      (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1872 : Sys := mkSys .sEL1_10 [(.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
    (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
      (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0),
        (.q, 222894539591), (.l20, 0), (.q, 1337367237521), (.l20, 0),
          (.q, 1783156316707)] [(.r12, 0), (.r13, 40813203), (.r12, 0), (.r13, 6802203), (.r12, 0),
            (.r13, 3401103), (.r12, 0), (.r13, 2550821), (.r12, 0), (.r13, 425139), (.r12, 0),
              (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0),
                (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0),
                  (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27),
                    (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0),
                      (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2),
                        (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1888 : Sys := mkSys .sEL1_10 [(.q, 222894539591), (.l20, 0), (.q, 1337367237521),
    (.l20, 0), (.q, 1783156316707)] [(.r12, 0), (.r13, 167170904685), (.r12, 0),
      (.r13, 27861817451), (.r12, 0), (.r13, 20896363081), (.r12, 0), (.r13, 3482727183), (.r12, 0),
        (.r13, 2612045381), (.r12, 0), (.r13, 435340899), (.r12, 0), (.r13, 326505669), (.r12, 0),
          (.r13, 54417613), (.r12, 0), (.r13, 40813203), (.r12, 0), (.r13, 6802203), (.r12, 0),
            (.r13, 3401103), (.r12, 0), (.r13, 2550821), (.r12, 0), (.r13, 425139), (.r12, 0),
              (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0),
                (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0),
                  (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27),
                    (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0),
                      (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2),
                        (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]

private def s1904 : Sys := mkSys .sARB [(.q, 167170904685), (.l20, 0), (.q, 222894539591),
    (.l20, 0), (.q, 1337367237521), (.l20, 0), (.q, 1783156316707), (.l20, 0),
      (.q, 3566312633428)] [(.r3, 0), (.p, 27861817451), (.r3, 0), (.p, 20896363081), (.r3, 0),
        (.p, 3482727183), (.r3, 0), (.p, 2612045381), (.r3, 0), (.p, 435340899), (.r3, 0),
          (.p, 326505669), (.r3, 0), (.p, 54417613), (.r3, 0), (.p, 40813203), (.r3, 0),
            (.p, 6802203), (.r3, 0), (.p, 3401103), (.r3, 0), (.p, 2550821), (.r3, 0), (.p, 425139),
              (.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0),
                (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416),
                  (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11),
                    (.r3, 0), (.p, 5), (.r3, 0), (.p, 24), (.r3, 0), (.r12, 0), (.r3, 0), (.r13, 5),
                      (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s1920 : Sys := mkSys .sARB [(.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
    (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
      (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0),
        (.q, 167170904685), (.l20, 0), (.q, 222894539591), (.l20, 0), (.q, 1337367237521),
          (.l20, 0), (.q, 1783156316707), (.l20, 0), (.q, 3566312633428)] [(.r3, 0), (.p, 6802203),
            (.r3, 0), (.p, 3401103), (.r3, 0), (.p, 2550821), (.r3, 0), (.p, 425139), (.r3, 0),
              (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643),
                (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308),
                  (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5),
                    (.r3, 0), (.p, 24), (.r3, 0), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0),
                      (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s1936 : Sys := mkSys .sARB [(.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143),
    (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
      (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613),
        (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381),
          (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451),
            (.l20, 0), (.q, 167170904685), (.l20, 0), (.q, 222894539591), (.l20, 0),
              (.q, 1337367237521), (.l20, 0), (.q, 1783156316707), (.l20, 0),
                (.q, 3566312633428)] [(.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0),
                  (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0),
                    (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 24), (.r3, 0), (.r12, 0), (.r3, 0),
                      (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private def s1952 : Sys := mkSys .sARB [(.q, 5), (.l20, 0), (.q, 11), (.l20, 0), (.q, 27),
    (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831),
      (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143),
        (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
          (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
            (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
              (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081),
                (.l20, 0), (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0),
                  (.q, 222894539591), (.l20, 0), (.q, 1337367237521), (.l20, 0),
                    (.q, 1783156316707), (.l20, 0), (.q, 3566312633428)] [(.r3, 0), (.p, 24),
                      (.r3, 0), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0),
                        (.r12, 0), (.r3, 0), (.r2, 0)]

def s1956 : Sys := mkSys .sARB [(.l01, 0), (.q, 24), (.l20, 0), (.q, 5), (.l20, 0), (.q, 11),
    (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0),
      (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0),
        (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821),
          (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
            (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
              (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081),
                (.l20, 0), (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0),
                  (.q, 222894539591), (.l20, 0), (.q, 1337367237521), (.l20, 0),
                    (.q, 1783156316707), (.l20, 0), (.q, 3566312633428)] [(.p, 0), (.r3, 0),
                      (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

end BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH

open Nat BusyBeaver

namespace BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

end BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH

