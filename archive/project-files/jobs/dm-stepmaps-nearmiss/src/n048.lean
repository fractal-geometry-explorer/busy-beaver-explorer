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


def pfxR : SegMode → List (Fin 2)
  | .mD => []
  | .mAR => []
  | .mCR => []
  | .mBR => []
  | .mAL => [0]
  | .mCL => [0]


abbrev SegState := SegMode × List ℕ × List ℕ


def modeOf (s : SegState) : SegMode := s.1


def stepMacro : SegMode → List ℕ → List ℕ → Option SegState
  | .mD, L, [] => some (.mAR, 0 :: L, [])
  | .mD, L, 0 :: R => some (.mAL, 0 :: L, R)
  | .mD, L, [1] => some (.mBR, 2 :: 0 :: L, [])
  | .mD, _, 1 :: 0 :: _ => none
  | .mD, L, [1, 1] => some (.mAR, L, [0])
  | .mD, L, 1 :: 1 :: k :: R => some (.mCL, 1 :: 0 :: L, k :: R)
  | .mD, L, 1 :: 2 :: R => some (.mCR, 2 :: 0 :: L, R)
  | .mD, L, 1 :: (k + 3) :: R => some (.mBR, 2 :: 0 :: L, k :: R)
  | .mD, L, (k + 2) :: R => some (.mAR, 0 :: L, k :: R)
  | .mAR, L, [] => some (.mBR, 0 :: L, [])
  | .mAR, L, 0 :: R => some (.mCR, 0 :: L, R)
  | .mAR, L, (k + 1) :: R => some (.mBR, 0 :: L, k :: R)
  | .mCR, [], [] => some (.mAR, [], [])
  | .mCR, 0 :: L, [] => some (.mD, L, [])
  | .mCR, (m + 1) :: L, [] => some (.mAR, (m + 1) :: L, [])
  | .mCR, [], 0 :: R => some (.mBR, [0], R)
  | .mCR, m :: L, 0 :: R => some (.mBR, (m + 1) :: L, R)
  | .mCR, [], (k + 1) :: R => some (.mAR, [], k :: R)
  | .mCR, 0 :: L, (k + 1) :: R => some (.mD, L, (k + 2) :: R)
  | .mCR, (m + 1) :: L, (k + 1) :: R => some (.mAR, (m + 1) :: L, k :: R)
  | .mBR, L, 0 :: R => some (.mD, L, R)
  | .mBR, [], [] => some (.mAR, [], [1])
  | .mBR, 0 :: L, [] => some (.mAL, L, [2])
  | .mBR, 1 :: L, [] => some (.mCR, L, [3])
  | .mBR, (m + 2) :: L, [] => some (.mBR, (m + 1) :: L, [1])
  | .mBR, [], (k + 1) :: R => some (.mAR, [], 1 :: k :: R)
  | .mBR, 0 :: L, (k + 1) :: R => some (.mAL, L, 2 :: k :: R)
  | .mBR, 1 :: L, (k + 1) :: R => some (.mCR, L, 3 :: k :: R)
  | .mBR, (m + 2) :: L, (k + 1) :: R => some (.mBR, (m + 1) :: L, 1 :: k :: R)
  | .mAL, [], R => some (.mCL, [], 0 :: R)
  | .mAL, m :: L, R => some (.mCL, L, (m + 1) :: R)
  | .mCL, [], [] => some (.mAR, [], [])
  | .mCL, [], k :: R => some (.mAR, [], (k + 1) :: R)
  | .mCL, 0 :: L, [] => some (.mAL, L, [])
  | .mCL, 0 :: L, k :: R => some (.mAL, L, (k + 2) :: R)
  | .mCL, 1 :: L, [] => some (.mCR, L, [])
  | .mCL, 1 :: L, k :: R => some (.mCR, L, (k + 3) :: R)
  | .mCL, (m + 2) :: L, [] => some (.mBR, (m + 1) :: L, [])
  | .mCL, (m + 2) :: L, k :: R => some (.mBR, (m + 1) :: L, (k + 1) :: R)


def s₀ : SegState := (.mBR, [], [])




abbrev NMBIG : ℕ := 1000000000000000000

class NMDist (α : Type) where
  d : α → ℕ → ℕ
  v : α → ℕ

instance : NMDist ℕ := ⟨fun v n => if v ≥ n then v - n else n - v, fun v => v⟩

instance {k : ℕ} : NMDist (Fin k) := ⟨fun v n => if v.val ≥ n then v.val - n else n - v.val, fun v => v.val⟩

def nmMin (a b : ℕ × List ℕ) : ℕ × List ℕ := if b.1 < a.1 then b else a

def nmR_stepMacro_3 : SegMode → List ℕ → List ℕ → ℕ × List ℕ
  | .mD, _, nmv1 :: nmv2 :: _ => ((NMDist.d nmv1 1) + (NMDist.d nmv2 0), [0, (NMDist.v nmv1), (NMDist.v nmv2)])
  | _, _, _ => (NMBIG, [])

mutual
partial def nm_stepMacro (nma0 : SegMode) (nma1 : List ℕ) (nma2 : List ℕ) : ℕ × List ℕ := (nmR_stepMacro_3 nma0 nma1 nma2)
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
