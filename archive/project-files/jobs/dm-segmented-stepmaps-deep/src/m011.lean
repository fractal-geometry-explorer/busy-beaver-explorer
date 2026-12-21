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


def stepAL : List ℕ → List TokR → SegState
  | L, [] => (.mAR, 1 :: L, [])
  | L, .L2 :: R => (.mCL, 0 :: L, R)
  | L, .L3 :: R => (.mCL, 1 :: L, R)
  | L, .L3b :: R => stepAL (2 :: L) R


def stepMacro : SegMode → List ℕ → List TokR → Option SegState
  | .mD, [], R => some (.mAR, [], .L2 :: R)
  | .mD, 0 :: L, R => some (.mAL, L, .L2 :: R)
  | .mD, [1], R => some (.mCR, [0, 0], .L2 :: R)
  | .mD, 1 :: 0 :: _, _ => none
  | .mD, [1, 1], R => some (.mAR, [], .L3b :: .L2 :: R)
  | .mD, [1, 1, 0], R => some (.mCR, [], .L2 :: R)
  | .mD, 1 :: 1 :: 0 :: k :: L, R => some (.mCR, (k + 2) :: L, .L2 :: R)
  | .mD, 1 :: 1 :: (k + 1) :: L, R => some (.mAR, k :: L, .L3b :: .L2 :: R)
  | .mD, 1 :: 2 :: L, R => some (.mD, L, .L3b :: .L2 :: R)
  | .mD, 1 :: (k + 3) :: L, R => some (.mCR, 0 :: 0 :: k :: L, .L2 :: R)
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
  | .mAL, L, R => some (stepAL L R)
  | .mCL, [], [] => some (.mAR, [], [])
  | .mCL, k :: L, [] => some (.mAR, (k + 2) :: L, [])
  | .mCL, [], .L2 :: R => some (.mAL, [], R)
  | .mCL, k :: L, .L2 :: R => some (.mAL, (k + 3) :: L, R)
  | .mCL, [], .L3 :: R => some (.mAR, [], R)
  | .mCL, k :: L, .L3 :: R => some (.mAR, (k + 3) :: L, R)
  | .mCL, [], .L3b :: R => some (.mBR, [], R)
  | .mCL, k :: L, .L3b :: R => some (.mBR, (k + 1) :: L, R)


def s₀ : SegState := (.mD, [], [])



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
