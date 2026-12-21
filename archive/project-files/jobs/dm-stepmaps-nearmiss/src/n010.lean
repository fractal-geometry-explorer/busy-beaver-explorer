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



inductive TokR where
  | L2
  | L3
  | L3b
deriving DecidableEq,  Repr



def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k


def wordR : TokR → List (Fin 2)
  | .L2 => [0, 1]
  | .L3 => [0, 1, 1]
  | .L3b => [0, 0, 1]


def pfxL : SegMode → List (Fin 2)
  | .mD => []
  | .mAR => []
  | .mCR => []
  | .mBR => []
  | .mAL => [0]
  | .mCL => [0, 0]


abbrev SegState := SegMode × List ℕ × List TokR


def modeOf (s : SegState) : SegMode := s.1


def stepF : List ℕ → List TokR → Option SegState
  | [], R => some (.mAR, [], .L3b :: R)
  | 0 :: _, _ => none
  | 1 :: L, R => some (.mAL, L, .L3b :: R)
  | 2 :: L, R => stepF L (.L3b :: R)
  | (k + 3) :: L, R => some (.mAR, k :: L, .L3b :: R)

def stepMacro : SegMode → List ℕ → List TokR → Option SegState
  | .mD, [], R => some (.mAR, [], .L2 :: R)
  | .mD, 0 :: L, R => some (.mAL, L, .L2 :: R)
  | .mD, 1 :: L, R => stepF L (.L2 :: R)
  | .mD, (k + 2) :: L, R => some (.mAR, k :: L, .L2 :: R)
  | .mAR, [], R => some (.mAL, [2], R)
  | .mAR, 0 :: L, R => some (.mCR, L, R)
  | .mAR, 1 :: L, R => some (.mD, L, .L2 :: R)
  | .mAR, (k + 2) :: L, R => some (.mAL, 2 :: k :: L, R)
  | .mCR, [], R => some (.mAR, [], .L2 :: R)
  | .mCR, 0 :: L, R => some (.mBR, L, R)
  | .mCR, (k + 1) :: L, R => some (.mAR, k :: L, .L2 :: R)
  | .mBR, [], R => some (.mAR, [2], R)
  | .mBR, 0 :: L, R => some (.mD, L, .L3 :: R)
  | .mBR, (k + 1) :: L, R => some (.mAR, 2 :: k :: L, R)
  | .mAL, L, [] => some (.mAR, 1 :: L, [])
  | .mAL, L, .L2 :: R => some (.mCL, 0 :: L, R)
  | .mAL, L, .L3 :: R => some (.mCL, 1 :: L, R)
  | .mAL, L, .L3b :: R => some (.mAL, 2 :: L, R)
  | .mCL, [], [] => some (.mAR, [], [])
  | .mCL, k :: L, [] => some (.mAR, (k + 2) :: L, [])
  | .mCL, [], .L2 :: R => some (.mAL, [], R)
  | .mCL, k :: L, .L2 :: R => some (.mAL, (k + 3) :: L, R)
  | .mCL, [], .L3 :: R => some (.mAR, [], R)
  | .mCL, k :: L, .L3 :: R => some (.mAR, (k + 3) :: L, R)
  | .mCL, [], .L3b :: R => some (.mBR, [], R)
  | .mCL, k :: L, .L3b :: R => some (.mBR, (k + 1) :: L, R)


def s₀ : SegState := (.mD, [], [])




abbrev NMBIG : ℕ := 1000000000000000000

class NMDist (α : Type) where
  d : α → ℕ → ℕ
  v : α → ℕ

instance : NMDist ℕ := ⟨fun v n => if v ≥ n then v - n else n - v, fun v => v⟩

instance {k : ℕ} : NMDist (Fin k) := ⟨fun v n => if v.val ≥ n then v.val - n else n - v.val, fun v => v.val⟩

def nmMin (a b : ℕ × List ℕ) : ℕ × List ℕ := if b.1 < a.1 then b else a

def nmR_stepF_1 : List ℕ → List TokR → ℕ × List ℕ
  | nmv1 :: _, _ => ((NMDist.d nmv1 0), [0, (NMDist.v nmv1)])
  | _, _ => (NMBIG, [])

mutual
partial def nmP_stepF : List ℕ → List TokR → ℕ × List ℕ
  | [], R => (NMBIG, [])
  | 0 :: _, _ => (NMBIG, [])
  | 1 :: L, R => (NMBIG, [])
  | 2 :: L, R => nm_stepF L (.L3b :: R)
  | (k + 3) :: L, R => (NMBIG, [])

partial def nm_stepF (nma0 : List ℕ) (nma1 : List TokR) : ℕ × List ℕ := nmMin (nmP_stepF nma0 nma1) ((nmR_stepF_1 nma0 nma1))

partial def nmP_stepMacro : SegMode → List ℕ → List TokR → ℕ × List ℕ
  | .mD, [], R => (NMBIG, [])
  | .mD, 0 :: L, R => (NMBIG, [])
  | .mD, 1 :: L, R => nm_stepF L (.L2 :: R)
  | .mD, (k + 2) :: L, R => (NMBIG, [])
  | .mAR, [], R => (NMBIG, [])
  | .mAR, 0 :: L, R => (NMBIG, [])
  | .mAR, 1 :: L, R => (NMBIG, [])
  | .mAR, (k + 2) :: L, R => (NMBIG, [])
  | .mCR, [], R => (NMBIG, [])
  | .mCR, 0 :: L, R => (NMBIG, [])
  | .mCR, (k + 1) :: L, R => (NMBIG, [])
  | .mBR, [], R => (NMBIG, [])
  | .mBR, 0 :: L, R => (NMBIG, [])
  | .mBR, (k + 1) :: L, R => (NMBIG, [])
  | .mAL, L, [] => (NMBIG, [])
  | .mAL, L, .L2 :: R => (NMBIG, [])
  | .mAL, L, .L3 :: R => (NMBIG, [])
  | .mAL, L, .L3b :: R => (NMBIG, [])
  | .mCL, [], [] => (NMBIG, [])
  | .mCL, k :: L, [] => (NMBIG, [])
  | .mCL, [], .L2 :: R => (NMBIG, [])
  | .mCL, k :: L, .L2 :: R => (NMBIG, [])
  | .mCL, [], .L3 :: R => (NMBIG, [])
  | .mCL, k :: L, .L3 :: R => (NMBIG, [])
  | .mCL, [], .L3b :: R => (NMBIG, [])
  | .mCL, k :: L, .L3b :: R => (NMBIG, [])

partial def nm_stepMacro (nma0 : SegMode) (nma1 : List ℕ) (nma2 : List TokR) : ℕ × List ℕ := (nmP_stepMacro nma0 nma1 nma2)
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
