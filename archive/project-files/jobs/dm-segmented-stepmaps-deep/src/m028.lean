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


def stepF : ℕ → List ℕ → List ℕ → Option SegState
  | m, L, [] => some (.mBR, (m + 1) :: L, [])
  | _, _, 0 :: _ => none
  | m, L, 1 :: R => stepF (m + 2) L R
  | m, L, 2 :: R => some (.mCR, (m + 1) :: L, R)
  | m, L, (k + 3) :: R => some (.mBR, (m + 1) :: L, k :: R)


def stepMacro : SegMode → List ℕ → List ℕ → Option SegState
  | .mD, L, [] => some (.mAR, 0 :: L, [])
  | .mD, L, 0 :: R => some (.mAL, 0 :: L, R)
  | .mD, L, 1 :: R => stepF 1 (0 :: L) R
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


def s₀ : SegState := (.mAR, [], [])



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
