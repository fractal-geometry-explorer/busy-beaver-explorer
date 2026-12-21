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



partial def loop (s : SegState) (i : Nat) (deadline lastRep : Nat) : IO Unit := do
  if i % 65536 == 0 then
    let now ← IO.monoMsNow
    if now ≥ deadline then
      IO.println s!"END {i} {(reprStr s).length}"
      return
    if now ≥ lastRep + 60000 then
      IO.println s!"PROG {i} {(reprStr s).length}"
      (← IO.getStdout).flush
      match stepMacro s.1 s.2.1 s.2.2 with
      | none => IO.println s!"HALT {i}"
      | some s' => loop s' (i+1) deadline now
      return
  match stepMacro s.1 s.2.1 s.2.2 with
  | none => IO.println s!"HALT {i} {(reprStr s).length}"
  | some s' => loop s' (i+1) deadline lastRep

def main (args : List String) : IO Unit := do
  let secs := (args.headD "60").toNat!
  let now ← IO.monoMsNow
  loop s₀ 0 (now + secs*1000) now
