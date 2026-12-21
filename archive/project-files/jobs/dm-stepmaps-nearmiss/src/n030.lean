notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | mBR
  | mFR
  | mCL
  | mEL0
  | mEL1
deriving DecidableEq,  Repr



def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k



def oWord : ℕ → List (Fin 2)
  | 0 => [1]
  | m + 1 => 1 :: oWord m


def oneWord (m : ℕ) : List (Fin 2) := 0 :: oWord m


def push0L : List ℕ → List ℕ
  | [] => []
  | k :: L => (k + 1) :: L


def bumpR : List ℕ → List ℕ
  | [] => [0]
  | m :: R => (m + 1) :: R


abbrev SegState := SegMode × List ℕ × List ℕ


def modeOf (s : SegState) : SegMode := s.1


def stepBR : List ℕ → List ℕ → SegState
  | L, [] => (.mCL, L, [0])
  | L, 0 :: R => (.mFR, 0 :: L, bumpR R)
  | L, 1 :: R => stepBR (0 :: push0L (push0L L)) R
  | L, (m + 2) :: R => (.mFR, push0L L, (m + 1) :: R)


def stepMacro : SegMode → List ℕ → List ℕ → Option SegState
  | .mBR, L, R => some (stepBR L R)
  | .mFR, L, [] => some (.mEL1, L, [0])
  | .mFR, L, 0 :: R => some (.mBR, 0 :: push0L L, R)
  | .mFR, L, (m + 1) :: R => some (.mCL, push0L L, m :: R)
  | .mCL, [], R => some (.mEL1, [], 0 :: R)
  | .mCL, [0], R => some (.mEL0, [], bumpR R)
  | .mCL, 0 :: 0 :: _, _ => none
  | .mCL, 0 :: (k + 1) :: L, R => some (.mEL0, k :: L, bumpR R)
  | .mCL, 1 :: L, R => some (.mBR, 0 :: push0L L, R)
  | .mCL, (k + 2) :: L, R => some (.mEL1, k :: L, 0 :: R)
  | .mEL0, [], R => some (.mEL1, [0], bumpR R)
  | .mEL0, 0 :: L, R => some (.mCL, L, 0 :: R)
  | .mEL0, (k + 1) :: L, R => some (.mEL1, 0 :: k :: L, bumpR R)
  | .mEL1, [], R => some (.mFR, [0], R)
  | .mEL1, 0 :: L, R => some (.mCL, L, bumpR R)
  | .mEL1, (k + 1) :: L, R => some (.mFR, 0 :: k :: L, R)


def s₀ : SegState := (.mEL1, [], [0])




abbrev NMBIG : ℕ := 1000000000000000000

class NMDist (α : Type) where
  d : α → ℕ → ℕ
  v : α → ℕ

instance : NMDist ℕ := ⟨fun v n => if v ≥ n then v - n else n - v, fun v => v⟩

instance {k : ℕ} : NMDist (Fin k) := ⟨fun v n => if v.val ≥ n then v.val - n else n - v.val, fun v => v.val⟩

def nmMin (a b : ℕ × List ℕ) : ℕ × List ℕ := if b.1 < a.1 then b else a

def nmR_stepMacro_6 : SegMode → List ℕ → List ℕ → ℕ × List ℕ
  | .mCL, nmv1 :: nmv2 :: _, _ => ((NMDist.d nmv1 0) + (NMDist.d nmv2 0), [0, (NMDist.v nmv1), (NMDist.v nmv2)])
  | _, _, _ => (NMBIG, [])

mutual
partial def nm_stepMacro (nma0 : SegMode) (nma1 : List ℕ) (nma2 : List ℕ) : ℕ × List ℕ := (nmR_stepMacro_6 nma0 nma1 nma2)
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
