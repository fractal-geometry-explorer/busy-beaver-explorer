notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | mD
  | mAR
  | mCR
  | mBR
  | mAL
  | mCL
deriving DecidableEq,  Repr



def oWord : ℕ → List (Fin 2)
  | 0 => [1]
  | m + 1 => 1 :: oWord m


def oneWord (m : ℕ) : List (Fin 2) := 0 :: oWord m



def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k


def pfxL : SegMode → List (Fin 2)
  | .mD => []
  | .mAR => []
  | .mCR => []
  | .mBR => []
  | .mAL => [0]
  | .mCL => [0]


abbrev SegState := SegMode × List ℕ × List ℕ


def modeOf (s : SegState) : SegMode := s.1


def stepF : ℕ → List ℕ → List ℕ → Option SegState
  | m, [], R => some (.mBR, [], (m + 1) :: R)
  | _, 0 :: _, _ => none
  | m, 1 :: L, R => stepF (m + 2) L R
  | m, 2 :: L, R => some (.mCR, L, (m + 1) :: R)
  | m, (k + 3) :: L, R => some (.mBR, k :: L, (m + 1) :: R)


def stepMacro : SegMode → List ℕ → List ℕ → Option SegState
  | .mD, [], R => some (.mAR, [], 0 :: R)
  | .mD, 0 :: L, R => some (.mAL, L, 0 :: R)
  | .mD, 1 :: L, R => stepF 1 L (0 :: R)
  | .mD, (k + 2) :: L, R => some (.mAR, k :: L, 0 :: R)
  | .mAR, [], R => some (.mBR, [], 0 :: R)
  | .mAR, 0 :: L, R => some (.mCR, L, 0 :: R)
  | .mAR, (k + 1) :: L, R => some (.mBR, k :: L, 0 :: R)
  | .mCR, [], [] => some (.mAR, [], [])
  | .mCR, [], 0 :: R => some (.mD, [], R)
  | .mCR, [], (m + 1) :: R => some (.mAR, [], (m + 1) :: R)
  | .mCR, 0 :: L, [] => some (.mBR, L, [0])
  | .mCR, 0 :: L, m :: R => some (.mBR, L, (m + 1) :: R)
  | .mCR, (k + 1) :: L, [] => some (.mAR, k :: L, [])
  | .mCR, (k + 1) :: L, 0 :: R => some (.mD, (k + 2) :: L, R)
  | .mCR, (k + 1) :: L, (m + 1) :: R => some (.mAR, k :: L, (m + 1) :: R)
  | .mBR, 0 :: L, R => some (.mD, L, R)
  | .mBR, [], [] => some (.mAR, [1], [])
  | .mBR, [], 0 :: R => some (.mAL, [2], R)
  | .mBR, [], 1 :: R => some (.mCR, [3], R)
  | .mBR, [], (m + 2) :: R => some (.mBR, [1], (m + 1) :: R)
  | .mBR, (k + 1) :: L, [] => some (.mAR, 1 :: k :: L, [])
  | .mBR, (k + 1) :: L, 0 :: R => some (.mAL, 2 :: k :: L, R)
  | .mBR, (k + 1) :: L, 1 :: R => some (.mCR, 3 :: k :: L, R)
  | .mBR, (k + 1) :: L, (m + 2) :: R => some (.mBR, 1 :: k :: L, (m + 1) :: R)
  | .mAL, L, [] => some (.mCL, 0 :: L, [])
  | .mAL, L, m :: R => some (.mCL, (m + 1) :: L, R)
  | .mCL, [], [] => some (.mAR, [], [])
  | .mCL, k :: L, [] => some (.mAR, (k + 1) :: L, [])
  | .mCL, [], 0 :: R => some (.mAL, [], R)
  | .mCL, k :: L, 0 :: R => some (.mAL, (k + 2) :: L, R)
  | .mCL, [], 1 :: R => some (.mCR, [], R)
  | .mCL, k :: L, 1 :: R => some (.mCR, (k + 3) :: L, R)
  | .mCL, [], (m + 2) :: R => some (.mBR, [], (m + 1) :: R)
  | .mCL, k :: L, (m + 2) :: R => some (.mBR, (k + 1) :: L, (m + 1) :: R)


def s₀ : SegState := (.mD, [], [])




abbrev NMBIG : ℕ := 1000000000000000000

class NMDist (α : Type) where
  d : α → ℕ → ℕ
  v : α → ℕ

instance : NMDist ℕ := ⟨fun v n => if v ≥ n then v - n else n - v, fun v => v⟩

instance {k : ℕ} : NMDist (Fin k) := ⟨fun v n => if v.val ≥ n then v.val - n else n - v.val, fun v => v.val⟩

def nmMin (a b : ℕ × List ℕ) : ℕ × List ℕ := if b.1 < a.1 then b else a

def nmR_stepF_1 : ℕ → List ℕ → List ℕ → ℕ × List ℕ
  | _, nmv1 :: _, _ => ((NMDist.d nmv1 0), [0, (NMDist.v nmv1)])
  | _, _, _ => (NMBIG, [])

mutual
partial def nmP_stepF : ℕ → List ℕ → List ℕ → ℕ × List ℕ
  | m, [], R => (NMBIG, [])
  | _, 0 :: _, _ => (NMBIG, [])
  | m, 1 :: L, R => nm_stepF (m + 2) L R
  | m, 2 :: L, R => (NMBIG, [])
  | m, (k + 3) :: L, R => (NMBIG, [])

partial def nm_stepF (nma0 : ℕ) (nma1 : List ℕ) (nma2 : List ℕ) : ℕ × List ℕ := nmMin (nmP_stepF nma0 nma1 nma2) ((nmR_stepF_1 nma0 nma1 nma2))

partial def nmP_stepMacro : SegMode → List ℕ → List ℕ → ℕ × List ℕ
  | .mD, [], R => (NMBIG, [])
  | .mD, 0 :: L, R => (NMBIG, [])
  | .mD, 1 :: L, R => nm_stepF 1 L (0 :: R)
  | .mD, (k + 2) :: L, R => (NMBIG, [])
  | .mAR, [], R => (NMBIG, [])
  | .mAR, 0 :: L, R => (NMBIG, [])
  | .mAR, (k + 1) :: L, R => (NMBIG, [])
  | .mCR, [], [] => (NMBIG, [])
  | .mCR, [], 0 :: R => (NMBIG, [])
  | .mCR, [], (m + 1) :: R => (NMBIG, [])
  | .mCR, 0 :: L, [] => (NMBIG, [])
  | .mCR, 0 :: L, m :: R => (NMBIG, [])
  | .mCR, (k + 1) :: L, [] => (NMBIG, [])
  | .mCR, (k + 1) :: L, 0 :: R => (NMBIG, [])
  | .mCR, (k + 1) :: L, (m + 1) :: R => (NMBIG, [])
  | .mBR, 0 :: L, R => (NMBIG, [])
  | .mBR, [], [] => (NMBIG, [])
  | .mBR, [], 0 :: R => (NMBIG, [])
  | .mBR, [], 1 :: R => (NMBIG, [])
  | .mBR, [], (m + 2) :: R => (NMBIG, [])
  | .mBR, (k + 1) :: L, [] => (NMBIG, [])
  | .mBR, (k + 1) :: L, 0 :: R => (NMBIG, [])
  | .mBR, (k + 1) :: L, 1 :: R => (NMBIG, [])
  | .mBR, (k + 1) :: L, (m + 2) :: R => (NMBIG, [])
  | .mAL, L, [] => (NMBIG, [])
  | .mAL, L, m :: R => (NMBIG, [])
  | .mCL, [], [] => (NMBIG, [])
  | .mCL, k :: L, [] => (NMBIG, [])
  | .mCL, [], 0 :: R => (NMBIG, [])
  | .mCL, k :: L, 0 :: R => (NMBIG, [])
  | .mCL, [], 1 :: R => (NMBIG, [])
  | .mCL, k :: L, 1 :: R => (NMBIG, [])
  | .mCL, [], (m + 2) :: R => (NMBIG, [])
  | .mCL, k :: L, (m + 2) :: R => (NMBIG, [])

partial def nm_stepMacro (nma0 : SegMode) (nma1 : List ℕ) (nma2 : List ℕ) : ℕ × List ℕ := (nmP_stepMacro nma0 nma1 nma2)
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
