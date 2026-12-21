notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | mCL
  | mDL
  | mDR
  | mER
deriving DecidableEq,  Repr



def lWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | k + 1 => 1 :: lWord k



def oWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | o + 1 => 1 :: oWord o



def rWord : ℕ × ℕ → List (Fin 2)
  | (0, o) => oWord o
  | (z + 1, o) => 0 :: rWord (z, o)


def bumpL : List ℕ → List ℕ
  | [] => [0]
  | k :: L => (k + 1) :: L


def push0R : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (z, o) :: R => (z + 1, o) :: R


def push1R : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (0, o) :: R => (0, o + 1) :: R
  | (z + 1, o) :: R => (0, 0) :: (z, o) :: R


abbrev SegState := SegMode × List ℕ × List (ℕ × ℕ)


def modeOf (s : SegState) : SegMode := s.1


def stepER : List ℕ → List (ℕ × ℕ) → Option SegState
  | L, [] => some (.mDL, bumpL (bumpL (bumpL L)), [(0, 0)])
  | L, (0, 0) :: R => some (.mDR, bumpL L, push0R R)
  | L, (0, o + 1) :: R => some (.mDR, bumpL L, (0, o) :: R)
  | L, (1, 0) :: R => some (.mDR, 0 :: bumpL L, R)
  | _, (1, _ + 1) :: _ => none
  | L, (2, 0) :: R => stepER (0 :: bumpL (bumpL L)) R
  | L, (2, 1) :: R => some (.mDL, 0 :: bumpL (bumpL L), push0R R)
  | L, (2, o + 2) :: R => some (.mDL, 0 :: bumpL (bumpL L), (0, o) :: R)
  | L, (3, 0) :: R => some (.mCL, bumpL (bumpL (bumpL (bumpL L))), push0R R)
  | L, (3, o + 1) :: R => some (.mCL, bumpL (bumpL (bumpL (bumpL L))), (0, o) :: R)
  | L, (z + 4, o) :: R => some (.mDL, bumpL (bumpL (bumpL L)), push1R ((z, o) :: R))


def stepMacro : SegMode → List ℕ → List (ℕ × ℕ) → Option SegState
  | .mCL, [], R => some (.mDL, [], push1R R)
  | .mCL, 0 :: L, R => some (.mCL, bumpL (bumpL L), R)
  | .mCL, 1 :: L, R => some (.mER, bumpL L, (0, 0) :: R)
  | .mCL, (k + 2) :: L, R => some (.mDL, k :: L, (0, 0) :: R)
  | .mDL, [], R => some (.mER, [0], R)
  | .mDL, [0], R => some (.mCL, [], push0R R)
  | .mDL, 0 :: k' :: L, R => some (.mDL, k' :: L, (0, 0) :: R)
  | .mDL, (k + 1) :: L, R => some (.mCL, k :: L, push0R R)
  | .mDR, L, [] => some (.mER, bumpL L, [])
  | .mDR, L, (0, 0) :: R => some (.mCL, L, push0R (push0R R))
  | .mDR, L, (0, o + 1) :: R => some (.mCL, L, (1, o) :: R)
  | .mDR, L, (z + 1, o) :: R => some (.mER, bumpL L, (z, o) :: R)
  | .mER, L, R => stepER L R


def s₀ : SegState := (.mDL, [1], [(0, 0)])




abbrev NMBIG : ℕ := 1000000000000000000

class NMDist (α : Type) where
  d : α → ℕ → ℕ
  v : α → ℕ

instance : NMDist ℕ := ⟨fun v n => if v ≥ n then v - n else n - v, fun v => v⟩

instance {k : ℕ} : NMDist (Fin k) := ⟨fun v n => if v.val ≥ n then v.val - n else n - v.val, fun v => v.val⟩

def nmMin (a b : ℕ × List ℕ) : ℕ × List ℕ := if b.1 < a.1 then b else a

def nmR_stepER_4 : List ℕ → List (ℕ × ℕ) → ℕ × List ℕ
  | _, (nmv2, nmv1) :: _ => ((1 - nmv1) + (NMDist.d nmv2 1), [0, nmv1, (NMDist.v nmv2)])
  | _, _ => (NMBIG, [])

mutual
partial def nmP_stepER : List ℕ → List (ℕ × ℕ) → ℕ × List ℕ
  | L, [] => (NMBIG, [])
  | L, (0, 0) :: R => (NMBIG, [])
  | L, (0, o + 1) :: R => (NMBIG, [])
  | L, (1, 0) :: R => (NMBIG, [])
  | _, (1, _ + 1) :: _ => (NMBIG, [])
  | L, (2, 0) :: R => nm_stepER (0 :: bumpL (bumpL L)) R
  | L, (2, 1) :: R => (NMBIG, [])
  | L, (2, o + 2) :: R => (NMBIG, [])
  | L, (3, 0) :: R => (NMBIG, [])
  | L, (3, o + 1) :: R => (NMBIG, [])
  | L, (z + 4, o) :: R => (NMBIG, [])

partial def nm_stepER (nma0 : List ℕ) (nma1 : List (ℕ × ℕ)) : ℕ × List ℕ := nmMin (nmP_stepER nma0 nma1) ((nmR_stepER_4 nma0 nma1))

partial def nmP_stepMacro : SegMode → List ℕ → List (ℕ × ℕ) → ℕ × List ℕ
  | .mCL, [], R => (NMBIG, [])
  | .mCL, 0 :: L, R => (NMBIG, [])
  | .mCL, 1 :: L, R => (NMBIG, [])
  | .mCL, (k + 2) :: L, R => (NMBIG, [])
  | .mDL, [], R => (NMBIG, [])
  | .mDL, [0], R => (NMBIG, [])
  | .mDL, 0 :: k' :: L, R => (NMBIG, [])
  | .mDL, (k + 1) :: L, R => (NMBIG, [])
  | .mDR, L, [] => (NMBIG, [])
  | .mDR, L, (0, 0) :: R => (NMBIG, [])
  | .mDR, L, (0, o + 1) :: R => (NMBIG, [])
  | .mDR, L, (z + 1, o) :: R => (NMBIG, [])
  | .mER, L, R => nm_stepER L R

partial def nm_stepMacro (nma0 : SegMode) (nma1 : List ℕ) (nma2 : List (ℕ × ℕ)) : ℕ × List ℕ := (nmP_stepMacro nma0 nma1 nma2)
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
