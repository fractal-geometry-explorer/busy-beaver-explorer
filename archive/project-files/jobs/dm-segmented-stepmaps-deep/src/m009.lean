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


def stepMacro : SegMode → List ℕ → List ℕ → Option SegState
  | .mD, [], R => some (.mAR, [], 0 :: R)
  | .mD, 0 :: L, R => some (.mAL, L, 0 :: R)
  | .mD, [1], R => some (.mBR, [], 1 :: 0 :: R)
  | .mD, 1 :: 0 :: L, R => some (.mCL, L, 0 :: 0 :: R)
  | .mD, 1 :: 1 :: L, R => some (.mCR, L, 1 :: 0 :: R)
  | .mD, 1 :: (k + 2) :: L, R => some (.mBR, k :: L, 1 :: 0 :: R)
  | .mD, (k + 2) :: L, R => some (.mAR, k :: L, 0 :: R)
  | .mAR, [], R => some (.mBR, [], 0 :: R)
  | .mAR, 0 :: L, R => some (.mCR, L, 0 :: R)
  | .mAR, (k + 1) :: L, R => some (.mBR, k :: L, 0 :: R)
  | .mCR, [], R => some (.mAR, [], R)
  | .mCR, 0 :: L, [] => some (.mBR, L, [0])
  | .mCR, 0 :: L, m :: R => some (.mBR, L, (m + 1) :: R)
  | .mCR, (k + 1) :: L, R => some (.mAR, k :: L, R)
  | .mBR, [], R => some (.mCL, [0], R)
  | .mBR, 0 :: L, R => some (.mD, L, R)
  | .mBR, (k + 1) :: L, R => some (.mCL, 0 :: k :: L, R)
  | .mAL, L, [] => some (.mCL, 0 :: L, [])
  | .mAL, L, m :: R => some (.mCL, (m + 1) :: L, R)
  | .mCL, [], [] => some (.mAR, [], [])
  | .mCL, k :: L, [] => some (.mAR, (k + 1) :: L, [])
  | .mCL, [], 0 :: R => some (.mAL, [], R)
  | .mCL, k :: L, 0 :: R => some (.mAL, (k + 2) :: L, R)
  | .mCL, [], 1 :: R => some (.mCR, [], R)
  | .mCL, k :: L, 1 :: R => some (.mCR, (k + 3) :: L, R)
  | .mCL, _, (_ + 2) :: _ => none


def s₀ : SegState := (.mAR, [0], [])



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
