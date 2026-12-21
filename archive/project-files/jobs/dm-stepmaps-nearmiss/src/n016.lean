notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | mD
  | mER
  | mAR
  | mCR
  | mBR
  | mAL
  | mCL
deriving DecidableEq,  Repr



def oWord : ℕ → List (Fin 2)
  | 0 => [1]
  | m + 1 => 1 :: oWord m


def wWord : ℕ → List (Fin 2)
  | 0 => [0]
  | m + 1 => 0 :: oWord m



def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k


def pfxL : SegMode → List (Fin 2)
  | .mD => []
  | .mER => []
  | .mAR => []
  | .mCR => []
  | .mBR => []
  | .mAL => [0]
  | .mCL => [0]


abbrev SegState := SegMode × List ℕ × List ℕ


def modeOf (s : SegState) : SegMode := s.1



def noAdjZero : List ℕ → Bool
  | 0 :: 0 :: _ => false
  | _ :: L => noAdjZero L
  | [] => true



def headNonzero : List ℕ → Bool
  | 0 :: _ => false
  | _ => true



def validMode : SegMode → List ℕ → Bool
  | .mER, W => headNonzero W
  | _, _ => true



def stepMacro : SegMode → List ℕ → List ℕ → Option SegState
  | .mD, [], R => some (.mAR, [], 1 :: R)
  | .mD, 0 :: L, R => some (.mAL, L, R)
  | .mD, [1], R => some (.mER, [], 2 :: R)
  | .mD, 1 :: 0 :: _, _ => none
  | .mD, 1 :: (k + 1) :: L, R => some (.mER, k :: L, 2 :: R)
  | .mD, (k + 2) :: L, R => some (.mAR, k :: L, 1 :: R)
  | .mER, [], R => some (.mAR, [], 0 :: R)
  | .mER, [0], R => some (.mER, [], 1 :: R)
  | .mER, 0 :: 0 :: _, _ => none
  | .mER, 0 :: (k + 1) :: L, R => some (.mER, k :: L, 1 :: R)
  | .mER, (k + 1) :: L, R => some (.mAR, k :: L, 0 :: R)
  | .mAR, [], R => some (.mBR, [], R)
  | .mAR, 0 :: L, R => some (.mCR, L, 0 :: R)
  | .mAR, (k + 1) :: L, R => some (.mBR, k :: L, R)
  | .mCR, [], [] => some (.mAR, [], [1])
  | .mCR, [], n :: R => some (.mAR, [], (n + 1) :: R)
  | .mCR, 0 :: L, R => some (.mCL, L, R)
  | .mCR, (k + 1) :: L, [] => some (.mAR, k :: L, [1])
  | .mCR, (k + 1) :: L, n :: R => some (.mAR, k :: L, (n + 1) :: R)
  | .mBR, [], R => some (.mCL, [0], R)
  | .mBR, 0 :: L, R => some (.mD, L, 1 :: R)
  | .mBR, (k + 1) :: L, R => some (.mCL, 0 :: k :: L, R)
  | .mAL, L, [] => some (.mCL, 0 :: L, [])
  | .mAL, L, 0 :: R => some (.mCL, 0 :: L, R)
  | .mAL, L, (m + 1) :: R => some (.mCL, (m + 1) :: L, R)
  | .mCL, [], [] => some (.mAR, [], [1])
  | .mCL, k :: L, [] => some (.mAR, (k + 1) :: L, [1])
  | .mCL, [], [0] => some (.mAR, [], [1])
  | .mCL, k :: L, [0] => some (.mAR, (k + 1) :: L, [1])
  | .mCL, [], 0 :: n :: R => some (.mAR, [], (n + 1) :: R)
  | .mCL, k :: L, 0 :: n :: R => some (.mAR, (k + 1) :: L, (n + 1) :: R)
  | .mCL, [], 1 :: R => some (.mAL, [], R)
  | .mCL, k :: L, 1 :: R => some (.mAL, (k + 2) :: L, R)
  | .mCL, [], 2 :: R => some (.mCR, [], 0 :: R)
  | .mCL, k :: L, 2 :: R => some (.mCR, (k + 3) :: L, 0 :: R)
  | .mCL, [], (m + 3) :: R => some (.mBR, [], (m + 2) :: R)
  | .mCL, k :: L, (m + 3) :: R => some (.mBR, (k + 1) :: L, (m + 2) :: R)


def s₀ : SegState := (.mAR, [0], [1])



def fuseAR (L R : List ℕ) : Option SegState :=
  match R with
  | 0 :: R' =>
    match L with
    | [0] => some (.mAR, [], 1 :: 0 :: R')
    | [0, 0] => some (.mAR, [], 1 :: R')
    | 0 :: 0 :: k :: L' => some (.mAR, (k + 1) :: L', 1 :: R')
    | 0 :: (k + 1) :: L' => some (.mAR, k :: L', 1 :: 0 :: R')
    | _ => stepMacro .mAR L R
  | _ => stepMacro .mAR L R



def fuseCL (L R : List ℕ) : Option SegState :=
  match R with
  | 2 :: 0 :: R' =>
    match L with
    | [] => some (.mAR, [], 1 :: 0 :: R')
    | k :: L' => some (.mAR, (k + 2) :: L', 1 :: 0 :: R')
  | _ => stepMacro .mCL L R



def stepMacroV (m : SegMode) (L R : List ℕ) : Option SegState :=
  match m with
  | .mAR => fuseAR L R
  | .mCL => fuseCL L R
  | _ => stepMacro m L R




abbrev NMBIG : ℕ := 1000000000000000000

class NMDist (α : Type) where
  d : α → ℕ → ℕ
  v : α → ℕ

instance : NMDist ℕ := ⟨fun v n => if v ≥ n then v - n else n - v, fun v => v⟩

instance {k : ℕ} : NMDist (Fin k) := ⟨fun v n => if v.val ≥ n then v.val - n else n - v.val, fun v => v.val⟩

def nmMin (a b : ℕ × List ℕ) : ℕ × List ℕ := if b.1 < a.1 then b else a

def nmR_stepMacro_3 : SegMode → List ℕ → List ℕ → ℕ × List ℕ
  | .mD, nmv1 :: nmv2 :: _, _ => ((NMDist.d nmv1 1) + (NMDist.d nmv2 0), [0, (NMDist.v nmv1), (NMDist.v nmv2)])
  | _, _, _ => (NMBIG, [])

def nmR_stepMacro_8 : SegMode → List ℕ → List ℕ → ℕ × List ℕ
  | .mER, nmv1 :: nmv2 :: _, _ => ((NMDist.d nmv1 0) + (NMDist.d nmv2 0), [1, (NMDist.v nmv1), (NMDist.v nmv2)])
  | _, _, _ => (NMBIG, [])

mutual
partial def nm_stepMacro (nma0 : SegMode) (nma1 : List ℕ) (nma2 : List ℕ) : ℕ × List ℕ := nmMin (nmR_stepMacro_8 nma0 nma1 nma2) ((nmR_stepMacro_3 nma0 nma1 nma2))

partial def nmP_stepMacroV (m : SegMode) (L R : List ℕ) : ℕ × List ℕ :=
  match m with
  | .mAR => (NMBIG, [])
  | .mCL => (NMBIG, [])
  | _ => nm_stepMacro m L R

partial def nm_stepMacroV (m : SegMode) (L R : List ℕ) : ℕ × List ℕ := (nmP_stepMacroV m L R)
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
