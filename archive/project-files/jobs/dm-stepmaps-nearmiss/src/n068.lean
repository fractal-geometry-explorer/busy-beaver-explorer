notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | mAR
  | mB
  | mCR
  | mDR
  | mFR
  | mAL
  | mCL
  | mFL
deriving DecidableEq,  Repr



def oWord : ℕ → List (Fin 2)
  | 0 => [1]
  | m + 1 => 1 :: oWord m



def lWord : ℕ → List (Fin 2)
  | 0 => [0]
  | m + 1 => oWord m



def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k


abbrev SegState := SegMode × List ℕ × List ℕ


def modeOf (s : SegState) : SegMode := s.1



def dfaStep (q : Fin 38) (b : Fin 2) : Fin 38 :=
  match q.val, b.val with
  | 0, 0 => 0 | 0, _ => 16
  | 1, 0 => 0 | 1, _ => 17
  | 2, 0 => 1 | 2, _ => 18
  | 3, 0 => 2 | 3, _ => 19
  | 4, 0 => 37 | 4, _ => 18
  | 5, 0 => 2 | 5, _ => 20
  | 6, 0 => 4 | 6, _ => 22
  | 7, 0 => 2 | 7, _ => 19
  | 8, 0 => 5 | 8, _ => 23
  | 9, 0 => 5 | 9, _ => 23
  | 10, 0 => 5 | 10, _ => 21
  | 11, 0 => 6 | 11, _ => 24
  | 12, 0 => 6 | 12, _ => 24
  | 13, 0 => 7 | 13, _ => 25
  | 14, 0 => 3 | 14, _ => 26
  | 15, 0 => 3 | 15, _ => 26
  | 16, 0 => 8 | 16, _ => 27
  | 17, 0 => 8 | 17, _ => 27
  | 18, 0 => 8 | 18, _ => 28
  | 19, 0 => 8 | 19, _ => 29
  | 20, 0 => 9 | 20, _ => 29
  | 21, 0 => 10 | 21, _ => 30
  | 22, 0 => 37 | 22, _ => 29
  | 23, 0 => 10 | 23, _ => 30
  | 24, 0 => 9 | 24, _ => 31
  | 25, 0 => 8 | 25, _ => 29
  | 26, 0 => 8 | 26, _ => 29
  | 27, 0 => 11 | 27, _ => 32
  | 28, 0 => 11 | 28, _ => 32
  | 29, 0 => 12 | 29, _ => 32
  | 30, 0 => 12 | 30, _ => 33
  | 31, 0 => 12 | 31, _ => 32
  | 32, 0 => 13 | 32, _ => 34
  | 33, 0 => 13 | 33, _ => 34
  | 34, 0 => 14 | 34, _ => 35
  | 35, 0 => 15 | 35, _ => 36
  | 36, 0 => 15 | 36, _ => 36
  | _, _ => 37


def dfaWord : List (Fin 2) → Fin 38 → Fin 38
  | [], q => q
  | b :: bs, q => dfaStep (dfaWord bs q) b


def dfaL : List ℕ → Fin 38
  | [] => 0
  | n :: L => dfaWord (lWord n) (dfaL L)



def dfaStepR (q : Fin 16) (b : Fin 2) : Fin 16 :=
  match q.val, b.val with
  | 0, 0 => 0 | 0, _ => 1
  | 1, 0 => 2 | 1, _ => 3
  | 2, 0 => 4 | 2, _ => 5
  | 3, 0 => 6 | 3, _ => 7
  | 4, 0 => 8 | 4, _ => 9
  | 5, 0 => 10 | 5, _ => 11
  | 6, 0 => 12 | 6, _ => 13
  | 7, 0 => 14 | 7, _ => 15
  | 8, 0 => 0 | 8, _ => 1
  | 9, 0 => 2 | 9, _ => 3
  | 10, 0 => 4 | 10, _ => 5
  | 11, 0 => 6 | 11, _ => 7
  | 12, 0 => 8 | 12, _ => 9
  | 13, 0 => 10 | 13, _ => 11
  | 14, 0 => 12 | 14, _ => 13
  | _, 0 => 14 | _, _ => 15


def dfaWordR : List (Fin 2) → Fin 16 → Fin 16
  | [], q => q
  | b :: bs, q => dfaStepR (dfaWordR bs q) b


def dfaR : List ℕ → Fin 16
  | [] => 0
  | k :: R => dfaWordR (zWord k) (dfaR R)



def validMask (m : SegMode) (qR : Fin 16) : ℕ :=
  match m, qR.val with
  | .mAR, 0 => 0x1c00000000
  | .mAR, 1 => 0x1fb8000000
  | .mAR, 2 => 0x1c00000000
  | .mAR, 3 => 0x1f00000000
  | .mAR, 4 => 0x1c00000000
  | .mAR, 5 => 0x1fffff0000
  | .mAR, 6 => 0x1c00000000
  | .mAR, 7 => 0x1f00000000
  | .mAR, 8 => 0x1c00000000
  | .mAR, 9 => 0x1fb8000000
  | .mAR, 10 => 0x1c00000000
  | .mAR, 11 => 0x1f00000000
  | .mAR, 12 => 0x1c00000000
  | .mAR, 13 => 0x1ffeff0000
  | .mAR, 14 => 0x1c00000000
  | .mAR, _ => 0x1f00000000
  | .mB, 0 => 0x180001801f
  | .mB, 1 => 0x18000080ef
  | .mB, 2 => 0x180000801f
  | .mB, 3 => 0x180000ff2f
  | .mB, 4 => 0x180000801f
  | .mB, 5 => 0x18000080ef
  | .mB, 6 => 0x180000801f
  | .mB, 7 => 0x1fffbfc72f
  | .mB, 8 => 0x180000801f
  | .mB, 9 => 0x18000080ef
  | .mB, 10 => 0x180000801f
  | .mB, 11 => 0x180000ff2f
  | .mB, 12 => 0x180000801f
  | .mB, 13 => 0x18000080ef
  | .mB, 14 => 0x180000801f
  | .mB, _ => 0x1c07bfc72f
  | .mCR, 0 => 0x100c0f0000
  | .mCR, 1 => 0x10040f0000
  | .mCR, 2 => 0x10040f0000
  | .mCR, 3 => 0x10040f0000
  | .mCR, 4 => 0x10040f0000
  | .mCR, 5 => 0x10040f0000
  | .mCR, 6 => 0x10040f0000
  | .mCR, 7 => 0x10040f0000
  | .mCR, 8 => 0x100c0f0000
  | .mCR, 9 => 0x10040f0000
  | .mCR, 10 => 0x10040f0000
  | .mCR, 11 => 0x10040f0000
  | .mCR, 12 => 0x10040f0000
  | .mCR, 13 => 0x10040f0000
  | .mCR, 14 => 0x10040f0000
  | .mCR, _ => 0x10040f0000
  | .mDR, 0 => 0x8900
  | .mDR, 1 => 0x8100
  | .mDR, 2 => 0xc19f
  | .mDR, 3 => 0x8100
  | .mDR, 4 => 0x8900
  | .mDR, 5 => 0x8100
  | .mDR, 6 => 0xc19f
  | .mDR, 7 => 0x8100
  | .mDR, 8 => 0x8900
  | .mDR, 9 => 0x8100
  | .mDR, 10 => 0xffff
  | .mDR, 11 => 0x8100
  | .mDR, 12 => 0x8900
  | .mDR, 13 => 0x8100
  | .mDR, 14 => 0xc19f
  | .mDR, _ => 0x8100
  | .mFR, 0 => 0x1d00000000
  | .mFR, 1 => 0x1c04800000
  | .mFR, 2 => 0x1ff8000000
  | .mFR, 3 => 0x1c1e8f0000
  | .mFR, 4 => 0x1d00000000
  | .mFR, 5 => 0x1c04800000
  | .mFR, 6 => 0x1f78000000
  | .mFR, 7 => 0x1fffbf0000
  | .mFR, 8 => 0x1d00000000
  | .mFR, 9 => 0x1c04800000
  | .mFR, 10 => 0x1ff8000000
  | .mFR, 11 => 0x1c1e8f0000
  | .mFR, 12 => 0x1d00000000
  | .mFR, 13 => 0x1c04800000
  | .mFR, 14 => 0x1f78000000
  | .mFR, _ => 0x1c068f0000
  | .mAL, 0 => 0x0
  | .mAL, 1 => 0x4800000
  | .mAL, 2 => 0x0
  | .mAL, 3 => 0x181e8f0000
  | .mAL, 4 => 0x0
  | .mAL, 5 => 0x4800000
  | .mAL, 6 => 0x0
  | .mAL, 7 => 0x1fffbfffef
  | .mAL, 8 => 0x0
  | .mAL, 9 => 0x4800000
  | .mAL, 10 => 0x0
  | .mAL, 11 => 0x181e8f0000
  | .mAL, 12 => 0x0
  | .mAL, 13 => 0x4800000
  | .mAL, 14 => 0x0
  | .mAL, _ => 0x1c068fe0ef
  | .mCL, 0 => 0x1c04800000
  | .mCL, 1 => 0x0
  | .mCL, 2 => 0x1ffe8fc09f
  | .mCL, 3 => 0x0
  | .mCL, 4 => 0x1c04800000
  | .mCL, 5 => 0x0
  | .mCL, 6 => 0x1fffbfc09f
  | .mCL, 7 => 0x0
  | .mCL, 8 => 0x1c04800000
  | .mCL, 9 => 0x0
  | .mCL, 10 => 0x1fffffffff
  | .mCL, 11 => 0x0
  | .mCL, 12 => 0x1c04800000
  | .mCL, 13 => 0x0
  | .mCL, 14 => 0x1c068fc09f
  | .mCL, _ => 0x0
  | .mFL, 0 => 0x0
  | .mFL, 1 => 0x1f040fc300
  | .mFL, 2 => 0x0
  | .mFL, 3 => 0x10040f0000
  | .mFL, 4 => 0x0
  | .mFL, 5 => 0x1fffffffff
  | .mFL, 6 => 0x0
  | .mFL, 7 => 0x10040f0000
  | .mFL, 8 => 0x0
  | .mFL, 9 => 0x1f040fc300
  | .mFL, 10 => 0x0
  | .mFL, 11 => 0x10040f0000
  | .mFL, 12 => 0x0
  | .mFL, 13 => 0x1fffffffbf
  | .mFL, 14 => 0x0
  | .mFL, _ => 0x10040f0000


def validPair (m : SegMode) (qL : Fin 38) (qR : Fin 16) : Bool :=
  Nat.testBit (validMask m qR) qL.val



def badPat : List (Fin 2) := [0, 0, 0, 0, 1, 1, 0]


def encLen : List ℕ → ℕ
  | [] => 0
  | n :: L => (lWord n).length + encLen L


def push0R : List ℕ → List ℕ
  | [] => []
  | r :: R => (r + 1) :: R


def sweepL : Bool → ℕ → List ℕ → List ℕ → SegState
  | false, 0, L1, R => (.mFL, L1, 0 :: R)
  | true,  0, L1, R => (.mCL, L1, push0R R)
  | false, m + 1, L1, R => sweepL true m L1 (0 :: R)
  | true,  m + 1, L1, R => sweepL false m L1 (push0R R)


def stepMacro : SegMode → List ℕ → List ℕ → Option SegState
  | .mAR, L, [] => some (.mB, 1 :: L, [])
  | .mAR, L, 0 :: R1 => some (.mFR, 1 :: L, R1)
  | .mAR, L, (r + 1) :: R1 => some (.mB, 1 :: L, r :: R1)
  | .mB, L, [] => some (.mCR, 1 :: L, [])
  | .mB, L, 0 :: R1 => some (.mB, 0 :: L, R1)
  | .mB, L, (r + 1) :: R1 => some (.mCR, 1 :: L, r :: R1)
  | .mCR, L, [] => some (.mDR, 0 :: L, [])
  | .mCR, L, 0 :: R1 => some (.mFL, L, 0 :: R1)
  | .mCR, L, (r + 1) :: R1 => some (.mDR, 0 :: L, r :: R1)
  | .mFR, L, [] => some (.mAR, 1 :: L, [])
  | .mFR, L, 0 :: R1 => some (.mCL, L, push0R R1)
  | .mFR, L, (r + 1) :: R1 => some (.mAR, 1 :: L, r :: R1)
  | .mAL, [], R => some (.mB, [1], R)
  | .mAL, 0 :: L1, R => some (.mB, 1 :: L1, R)
  | .mAL, (m + 1) :: L1, R => some (.mFR, (m + 1) :: L1, R)
  | .mCL, [], R => some (.mDR, [0], R)
  | .mCL, 0 :: L1, R => some (.mDR, 0 :: L1, R)
  | .mCL, (m + 1) :: L1, R => some (sweepL false m L1 R)
  | .mFL, [], R => some (.mAR, [1], R)
  | .mFL, 0 :: L1, R => some (.mAR, 1 :: L1, R)
  | .mFL, (m + 1) :: L1, R => some (sweepL true m L1 R)
  | .mDR, [], [] => some (.mAL, [], [0, 0])
  | .mDR, 0 :: L1, [] => some (.mAL, L1, [0, 0])
  | .mDR, (_ + 1) :: _, [] => none
  | .mDR, [], (r + 1) :: R1 => some (.mAL, [], 0 :: 0 :: r :: R1)
  | .mDR, 0 :: L1, (r + 1) :: R1 => some (.mAL, L1, 0 :: 0 :: r :: R1)
  | .mDR, (_ + 1) :: _, (_ + 1) :: _ => none
  | .mDR, L, [0] => some (.mAL, 1 :: L, [0])
  | .mDR, L, 0 :: (r2 + 1) :: R2 => some (.mAL, 1 :: L, 0 :: r2 :: R2)
  | .mDR, _, 0 :: 0 :: _ => none


def s₀ : SegState := (.mB, [1], [])


def dfaOnes : ℕ → Fin 38 → Fin 38
  | 0, q => dfaStep q 1
  | m + 1, q => dfaStep (dfaOnes m q) 1


def dfaSweepR : Bool → ℕ → Fin 16 → SegMode × Fin 16
  | false, 0, qR => (.mFL, dfaStepR qR 1)
  | true,  0, qR => (.mCL, dfaStepR qR 0)
  | false, m + 1, qR => dfaSweepR true m (dfaStepR qR 1)
  | true,  m + 1, qR => dfaSweepR false m (dfaStepR qR 0)




abbrev NMBIG : ℕ := 1000000000000000000

class NMDist (α : Type) where
  d : α → ℕ → ℕ
  v : α → ℕ

instance : NMDist ℕ := ⟨fun v n => if v ≥ n then v - n else n - v, fun v => v⟩

instance {k : ℕ} : NMDist (Fin k) := ⟨fun v n => if v.val ≥ n then v.val - n else n - v.val, fun v => v.val⟩

def nmMin (a b : ℕ × List ℕ) : ℕ × List ℕ := if b.1 < a.1 then b else a

def nmR_stepMacro_23 : SegMode → List ℕ → List ℕ → ℕ × List ℕ
  | .mDR, (nmv1) :: _, nmv2 => ((1 - nmv1) + nmv2.length, [0, nmv1, nmv2.length])
  | _, _, _ => (NMBIG, [])

def nmR_stepMacro_26 : SegMode → List ℕ → List ℕ → ℕ × List ℕ
  | .mDR, (nmv1) :: _, (nmv2) :: _ => ((1 - nmv1) + (1 - nmv2), [1, nmv1, nmv2])
  | _, _, _ => (NMBIG, [])

def nmR_stepMacro_29 : SegMode → List ℕ → List ℕ → ℕ × List ℕ
  | .mDR, _, nmv1 :: nmv2 :: _ => ((NMDist.d nmv1 0) + (NMDist.d nmv2 0), [2, (NMDist.v nmv1), (NMDist.v nmv2)])
  | _, _, _ => (NMBIG, [])

mutual
partial def nm_stepMacro (nma0 : SegMode) (nma1 : List ℕ) (nma2 : List ℕ) : ℕ × List ℕ := nmMin (nmR_stepMacro_29 nma0 nma1 nma2) (nmMin (nmR_stepMacro_26 nma0 nma1 nma2) ((nmR_stepMacro_23 nma0 nma1 nma2)))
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
