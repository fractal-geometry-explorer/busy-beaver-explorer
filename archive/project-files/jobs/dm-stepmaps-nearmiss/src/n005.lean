notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive Sep3 where
  | s0
  | s1
  | s2
deriving DecidableEq,  Repr



inductive SegMode where
  | mAL
  | mCR0
  | mCR000
  | mFR10
deriving DecidableEq,  Repr



def lWord : ℕ × Sep3 → List (Fin 2)
  | (0, .s0) => [1, 0]
  | (0, .s1) => [1, 0, 0]
  | (0, .s2) => [1, 0, 0, 0]
  | (d + 1, b) => 1 :: lWord (d, b)



def oWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | o + 1 => 1 :: oWord o



def rWord : ℕ × ℕ → List (Fin 2)
  | (0, o) => oWord o
  | (z + 1, o) => 0 :: rWord (z, o)


def bumpL : List (ℕ × Sep3) → List (ℕ × Sep3)
  | [] => [(0, .s0)]
  | (d, b) :: L => (d + 1, b) :: L


def push100L : List (ℕ × Sep3) → List (ℕ × Sep3)
  | [] => [(0, .s0)]
  | p :: L => (0, .s1) :: p :: L


def push1000L : List (ℕ × Sep3) → List (ℕ × Sep3)
  | [] => [(0, .s0)]
  | p :: L => (0, .s2) :: p :: L


def push0R : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (z, o) :: R => (z + 1, o) :: R


def push1R : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (0, o) :: R => (0, o + 1) :: R
  | (z + 1, o) :: R => (0, 0) :: (z, o) :: R


def push0RN : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, R => R
  | d + 1, R => push0RN d (push0R R)



def peel01 : List (ℕ × ℕ) → List (ℕ × Sep3) → List (ℕ × Sep3) × List (ℕ × ℕ)
  | (0, 1) :: Rt, L => peel01 Rt ((1, .s0) :: L)
  | R, L => (L, R)


abbrev SegState := SegMode × List (ℕ × Sep3) × List (ℕ × ℕ)


def modeOf (s : SegState) : SegMode := s.1


def isSep0 : Sep3 → Bool
  | .s0 => true
  | _ => false


def lead1s0Or2 : List (ℕ × Sep3) → Bool
  | [] => false
  | (0, _) :: _ => false
  | (1, .s0) :: Lt => lead1s0Or2 Lt
  | (1, _) :: _ => false
  | (2, _) :: _ => true
  | (_ + 3, _) :: _ => false


def lead1s0Before2 : List (ℕ × Sep3) → Bool
  | (1, .s0) :: Lt => lead1s0Or2 Lt
  | _ => false


def lTail22 : List (ℕ × Sep3) → Bool
  | [] => true
  | (d, b) :: Lt => decide (d ≤ 2) && (isSep0 b || !lead1s0Or2 Lt) && lTail22 Lt


def allZLe2 : List (ℕ × ℕ) → Bool
  | [] => true
  | (z, _) :: Rt => decide (z ≤ 2) && allZLe2 Rt


def rBounded4 : List (ℕ × ℕ) → Bool
  | [] => true
  | (z, _) :: Rt => decide (z ≤ 4) && allZLe2 Rt


def lHeadLe1Ok : List (ℕ × Sep3) → Bool
  | [] => true
  | (d, b) :: Lt =>
    decide (d ≤ 1) && lTail22 Lt && (isSep0 b || !lead1s0Or2 Lt) && !lead1s0Before2 ((d, b) :: Lt)


def lALOk : List (ℕ × Sep3) → Bool
  | [] => true
  | (d0, b0) :: Lt =>
    decide (d0 ≤ 4) && lTail22 Lt && (isSep0 b0 || !lead1s0Or2 Lt) &&
      !lead1s0Before2 ((d0, b0) :: Lt)


def validSegB : SegMode → List (ℕ × Sep3) → List (ℕ × ℕ) → Bool
  | .mAL, L, R =>
    match R with
    | [] => false
    | (z0, _) :: Rt => decide (z0 = 0) && allZLe2 Rt && lALOk L
  | .mCR0, L, R =>
    rBounded4 R &&
    match L with
    | [] => true
    | (d0, b0) :: Lt =>
      lTail22 Lt && (isSep0 b0 || !lead1s0Or2 Lt) &&
      (if d0 = 3 then
        match R with
        | [] => false
        | (z0, _) :: _ => decide (z0 ≠ 1)
      else
        decide (d0 ≤ 2) && !(decide (d0 = 0) && isSep0 b0 && lead1s0Or2 Lt))
  | .mCR000, L, R => rBounded4 R && lHeadLe1Ok L
  | .mFR10, L, R => allZLe2 R && lHeadLe1Ok L


def stepB (mC : SegMode) (L : List (ℕ × Sep3)) : List (ℕ × ℕ) → Option SegState
  | [] => some (mC, L, [])
  | (0, _) :: _ => none
  | (z + 1, o) :: R => some (mC, L, (z, o) :: R)


def stepCCommon (L₁ L₂ : List (ℕ × Sep3)) : List (ℕ × ℕ) → Option SegState
  | [] => some (.mAL, L₁, [(0, 0)])
  | (0, o) :: R => some (.mAL, L₁, (0, o) :: R)
  | (1, 0) :: R => some (.mFR10, L₂, R)
  | (1, 1) :: R => some (.mCR000, L₂, R)
  | (1, _ + 2) :: _ => none
  | (z + 2, o) :: R => some (.mAL, L₁, (0, 0) :: (z, o) :: R)


def stepMacro : SegMode → List (ℕ × Sep3) → List (ℕ × ℕ) → Option SegState
  | .mAL, [], R => stepB .mCR0 [(0, .s0)] R
  | .mAL, (d, .s0) :: L, R => stepB .mCR0 (bumpL L) (push0RN (d + 1) R)
  | .mAL, (d, .s1) :: L, R => stepB .mCR0 ((0, .s0) :: L) (push0RN (d + 1) R)
  | .mAL, (d, .s2) :: L, R => stepB .mCR0 (push100L L) (push0RN (d + 1) R)
  | .mCR0, L, R => stepCCommon (bumpL L) ((0, .s0) :: L) R
  | .mCR000, L, R => stepCCommon (push100L L) (push1000L L) R
  | .mFR10, L, [] => some (.mAL, (0, .s0) :: L, [(0, 0)])
  | .mFR10, L, (0, 0) :: R => some (.mCR000, L, push0R R)
  | .mFR10, L, (0, 1) :: R => some (.mFR10, (peel01 R ((1, .s0) :: L)).1, (peel01 R ((1, .s0) :: L)).2)
  | .mFR10, L, (0, 2) :: R => stepB .mCR000 ((1, .s0) :: L) (push0R R)
  | .mFR10, _, (0, _ + 3) :: _ => none
  | .mFR10, L, (z + 1, o) :: R => some (.mAL, (0, .s0) :: L, push1R ((z, o) :: R))


def s₀ : SegState := (.mCR0, [(0, .s0)], [])




abbrev NMBIG : ℕ := 1000000000000000000

class NMDist (α : Type) where
  d : α → ℕ → ℕ
  v : α → ℕ

instance : NMDist ℕ := ⟨fun v n => if v ≥ n then v - n else n - v, fun v => v⟩

instance {k : ℕ} : NMDist (Fin k) := ⟨fun v n => if v.val ≥ n then v.val - n else n - v.val, fun v => v.val⟩

def nmMin (a b : ℕ × List ℕ) : ℕ × List ℕ := if b.1 < a.1 then b else a

def nmR_stepMacro_10 : SegMode → List (ℕ × Sep3) → List (ℕ × ℕ) → ℕ × List ℕ
  | .mFR10, _, (nmv2, nmv1) :: _ => ((3 - nmv1) + (NMDist.d nmv2 0), [0, nmv1, (NMDist.v nmv2)])
  | _, _, _ => (NMBIG, [])

mutual
partial def nm_stepMacro (nma0 : SegMode) (nma1 : List (ℕ × Sep3)) (nma2 : List (ℕ × ℕ)) : ℕ × List ℕ := (nmR_stepMacro_10 nma0 nma1 nma2)
end

def nmCap (d : ℕ) : ℕ := if d < 63 then d else 63

def nmDec (i : ℕ) : ℕ := Nat.log2 i

def nmBump (xs : List (List ℕ × ℕ)) (k : List ℕ) : List (List ℕ × ℕ) :=
  match xs.find? (fun p => p.1 == k) with
  | some _ => xs.map (fun p => if p.1 == k then (p.1, p.2 + 1) else p)
  | none => if xs.length < 64 then xs ++ [(k, 1)] else xs

partial def nmLoop (s : SegState) (i N : ℕ) (hist : Array ℕ) (firsts : Array ℕ) (samp : List (List ℕ × ℕ)) : IO Unit := do
  if i ≥ N then
    IO.println s!"END {i} {hist} {firsts}"
    IO.println s!"SAMP {samp}"
    return
  let r := nm_stepMacro s.1 s.2.1 s.2.2
  let d := nmCap r.1
  let samp := if d ≤ 2 then nmBump samp (d :: r.2) else samp
  let k := (nmDec (i+1)) * 64 + d
  let hist := hist.set! k (hist[k]! + 1)
  let firsts := if firsts[d]! == 0 then firsts.set! d (i+1) else firsts
  if i % 67108864 == 0 && i > 0 then
    IO.println s!"PROG {i} {hist} {firsts}"
    (← IO.getStdout).flush
  match stepMacro s.1 s.2.1 s.2.2 with
  | none => do
    IO.println s!"HALT {i+1} {hist} {firsts}"
    IO.println s!"SAMP {samp}"
  | some s' => nmLoop s' (i+1) N hist firsts samp

def main (args : List String) : IO Unit := do
  let n := (args.headD "1000").toNat!
  nmLoop s₀ 0 n (Array.replicate (64*64) 0) (Array.replicate 64 0) []
