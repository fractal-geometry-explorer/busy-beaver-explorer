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



inductive TokL where
  | L2
  | L5
deriving DecidableEq,  Repr


def wordL : TokL → List (Fin 2)
  | .L2 => [0, 1]
  | .L5 => [0, 1, 1, 0, 1]



def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k


def pfxR : SegMode → List (Fin 2)
  | .mD => []
  | .mAR => []
  | .mCR => []
  | .mBR => []
  | .mAL => [0]
  | .mCL => [0, 0, 1]


abbrev SegState := SegMode × List TokL × List ℕ


def modeOf (s : SegState) : SegMode := s.1


def stepAL : List TokL → List ℕ → SegState
  | [], R => (.mD, [.L2], R)
  | .L2 :: L, R => (.mCL, L, R)
  | .L5 :: L, R => stepAL L (4 :: R)


def stepMacro : SegMode → List TokL → List ℕ → Option SegState
  | .mD, L, [] => some (.mAR, L, [])
  | .mD, L, 0 :: R => some (.mAL, .L2 :: L, R)
  | .mD, L, [1] => some (.mD, .L2 :: L, [0])
  | .mD, _, 1 :: 0 :: _ => none
  | .mD, L, [1, 1] => some (.mD, L, [0])
  | .mD, L, 1 :: 1 :: k :: R => some (.mD, L, 0 :: (k + 3) :: R)
  | .mD, L, 1 :: (k + 2) :: R => some (.mD, .L2 :: L, 0 :: (k + 1) :: R)
  | .mD, L, (k + 2) :: R => some (.mAR, L, k :: R)
  | .mAR, L, [] => some (.mAL, .L2 :: L, [2])
  | .mAR, L, 0 :: R => some (.mCR, L, R)
  | .mAR, L, 1 :: R => some (.mD, .L2 :: .L2 :: L, R)
  | .mAR, L, (k + 2) :: R => some (.mAL, .L2 :: L, 2 :: k :: R)
  | .mCR, L, [] => some (.mAR, .L2 :: L, [])
  | .mCR, L, 0 :: R => some (.mBR, L, R)
  | .mCR, L, (k + 1) :: R => some (.mAR, .L2 :: L, k :: R)
  | .mBR, L, [] => some (.mAR, L, [2])
  | .mBR, L, 0 :: R => some (.mD, .L5 :: L, R)
  | .mBR, L, (k + 1) :: R => some (.mAR, L, 2 :: k :: R)
  | .mAL, L, R => some (stepAL L R)
  | .mCL, [], R => some (.mAL, [], 2 :: 0 :: R)
  | .mCL, .L2 :: L, R => some (.mAL, L, 3 :: R)
  | .mCL, .L5 :: L, R => some (.mAR, L, 3 :: R)


def s₀ : SegState := (.mD, [.L2], [])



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
