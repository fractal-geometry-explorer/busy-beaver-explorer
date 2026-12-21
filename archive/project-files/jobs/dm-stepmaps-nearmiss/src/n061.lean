notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | mE
  | mC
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



def dfaStep : Fin 8 → Fin 2 → Fin 8
  | 0, 0 => 0 | 0, 1 => 1
  | 1, 0 => 2 | 1, 1 => 3
  | 2, 0 => 4 | 2, 1 => 5
  | 3, 0 => 4 | 3, 1 => 3
  | 4, 0 => 6 | 4, 1 => 3
  | 5, 0 => 7 | 5, 1 => 2
  | 6, 0 => 4 | 6, 1 => 1
  | 7, _ => 7


def dfaWord : List (Fin 2) → Fin 8 → Fin 8
  | [], q => q
  | b :: bs, q => dfaStep (dfaWord bs q) b


def dfaL : List ℕ → Fin 8
  | [] => 0
  | n :: L => dfaWord (lWord n) (dfaL L)



def validState : SegMode → Fin 8 → Bool
  | .mC, 2 | .mC, 3 | .mC, 6 => true
  | .mC, _ => false
  | .mE, 7 => false
  | .mE, _ => true



def badPat : List (Fin 2) := [0, 1, 0, 1, 0, 0, 1, 1]


def encLen : List ℕ → ℕ
  | [] => 0
  | n :: L => (lWord n).length + encLen L


def stepMacro : SegMode → List ℕ → List ℕ → Option SegState
  | .mE, [], R => some (.mC, [2], R)
  | .mE, (m + 1) :: L, [] => some (.mE, L, [])
  | .mE, (m + 1) :: L, k :: R => some (.mE, L, (m + k + 1) :: R)
  | .mE, [0], R => some (.mC, [2], R)
  | .mE, 0 :: 0 :: L, R => some (.mC, 2 :: L, R)
  | .mE, 0 :: 1 :: L, R => some (.mE, L, 0 :: 0 :: R)
  | .mE, 0 :: (m + 2) :: L, R => some (.mE, (m + 1) :: L, 0 :: 0 :: R)
  | .mC, L, [] => some (.mE, 0 :: L, [0, 0])
  | .mC, L, [0] => some (.mC, 0 :: 0 :: L, [])
  | .mC, L, 0 :: 0 :: R => some (.mC, 1 :: 0 :: L, R)
  | .mC, L, 0 :: (r + 1) :: R => some (.mC, 0 :: 0 :: L, r :: R)
  | .mC, _, [1] => none
  | .mC, L, [1, 0] => some (.mC, 0 :: 1 :: 0 :: 0 :: L, [])
  | .mC, L, 1 :: 0 :: 0 :: R => some (.mC, 2 :: 0 :: 0 :: L, R)
  | .mC, L, 1 :: 0 :: (r + 1) :: R => some (.mC, 0 :: 1 :: 0 :: 0 :: L, r :: R)
  | .mC, _, 1 :: (_ + 1) :: _ => none
  | .mC, L, [2] => some (.mE, 0 :: L, [])
  | .mC, L, 2 :: k :: R => some (.mE, 0 :: L, (k + 2) :: R)
  | .mC, L, (k + 3) :: R => some (.mE, 0 :: L, 0 :: 0 :: k :: R)


def s₀ : SegState := (.mC, [0, 1], [])


def dfaOnes : ℕ → Fin 8 → Fin 8
  | 0, q => dfaStep q 1
  | m + 1, q => dfaStep (dfaOnes m q) 1




abbrev NMBIG : ℕ := 1000000000000000000

class NMDist (α : Type) where
  d : α → ℕ → ℕ
  v : α → ℕ

instance : NMDist ℕ := ⟨fun v n => if v ≥ n then v - n else n - v, fun v => v⟩

instance {k : ℕ} : NMDist (Fin k) := ⟨fun v n => if v.val ≥ n then v.val - n else n - v.val, fun v => v.val⟩

def nmMin (a b : ℕ × List ℕ) : ℕ × List ℕ := if b.1 < a.1 then b else a

def nmR_stepMacro_11 : SegMode → List ℕ → List ℕ → ℕ × List ℕ
  | .mC, _, [nmv1] => ((NMDist.d nmv1 1), [0, (NMDist.v nmv1)])
  | _, _, _ => (NMBIG, [])

def nmR_stepMacro_15 : SegMode → List ℕ → List ℕ → ℕ × List ℕ
  | .mC, _, nmv2 :: (nmv1) :: _ => ((1 - nmv1) + (NMDist.d nmv2 1), [1, nmv1, (NMDist.v nmv2)])
  | _, _, _ => (NMBIG, [])

mutual
partial def nm_stepMacro (nma0 : SegMode) (nma1 : List ℕ) (nma2 : List ℕ) : ℕ × List ℕ := nmMin (nmR_stepMacro_15 nma0 nma1 nma2) ((nmR_stepMacro_11 nma0 nma1 nma2))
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
