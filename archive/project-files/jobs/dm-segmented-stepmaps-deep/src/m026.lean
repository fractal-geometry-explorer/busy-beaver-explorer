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


def pfxR : SegMode → List (Fin 2)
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
  | .mD, L, [] => some (.mAR, 1 :: L, [])
  | .mD, L, 0 :: R => some (.mAL, L, R)
  | .mD, L, [1] => some (.mER, 2 :: L, [])
  | .mD, _, 1 :: 0 :: _ => none
  | .mD, L, 1 :: (k + 1) :: R => some (.mER, 2 :: L, k :: R)
  | .mD, L, (k + 2) :: R => some (.mAR, 1 :: L, k :: R)
  | .mER, L, [] => some (.mAR, 0 :: L, [])
  | .mER, L, [0] => some (.mER, 1 :: L, [])
  | .mER, _, 0 :: 0 :: _ => none
  | .mER, L, 0 :: (k + 1) :: R => some (.mER, 1 :: L, k :: R)
  | .mER, L, (k + 1) :: R => some (.mAR, 0 :: L, k :: R)
  | .mAR, L, [] => some (.mBR, L, [])
  | .mAR, L, 0 :: R => some (.mCR, 0 :: L, R)
  | .mAR, L, (k + 1) :: R => some (.mBR, L, k :: R)
  | .mCR, [], [] => some (.mAR, [1], [])
  | .mCR, n :: L, [] => some (.mAR, (n + 1) :: L, [])
  | .mCR, L, 0 :: R => some (.mCL, L, R)
  | .mCR, [], (k + 1) :: R => some (.mAR, [1], k :: R)
  | .mCR, n :: L, (k + 1) :: R => some (.mAR, (n + 1) :: L, k :: R)
  | .mBR, L, [] => some (.mCL, L, [0])
  | .mBR, L, 0 :: R => some (.mD, 1 :: L, R)
  | .mBR, L, (k + 1) :: R => some (.mCL, L, 0 :: k :: R)
  | .mAL, [], R => some (.mCL, [], 0 :: R)
  | .mAL, 0 :: L, R => some (.mCL, L, 0 :: R)
  | .mAL, (m + 1) :: L, R => some (.mCL, L, (m + 1) :: R)
  | .mCL, [], [] => some (.mAR, [1], [])
  | .mCL, [], k :: R => some (.mAR, [1], (k + 1) :: R)
  | .mCL, [0], [] => some (.mAR, [1], [])
  | .mCL, [0], k :: R => some (.mAR, [1], (k + 1) :: R)
  | .mCL, 0 :: n :: L, [] => some (.mAR, (n + 1) :: L, [])
  | .mCL, 0 :: n :: L, k :: R => some (.mAR, (n + 1) :: L, (k + 1) :: R)
  | .mCL, 1 :: L, [] => some (.mAL, L, [])
  | .mCL, 1 :: L, k :: R => some (.mAL, L, (k + 2) :: R)
  | .mCL, 2 :: L, [] => some (.mCR, 0 :: L, [])
  | .mCL, 2 :: L, k :: R => some (.mCR, 0 :: L, (k + 3) :: R)
  | .mCL, (m + 3) :: L, [] => some (.mBR, (m + 2) :: L, [])
  | .mCL, (m + 3) :: L, k :: R => some (.mBR, (m + 2) :: L, (k + 1) :: R)


def s₀ : SegState := (.mAR, [1], [])



def fuseAR : List ℕ → List ℕ → Option SegState
  | 0 :: L, [0] => some (.mAR, 1 :: 0 :: L, [])
  | 0 :: L, [0, 0] => some (.mAR, 1 :: L, [])
  | 0 :: L, 0 :: 0 :: k :: R => some (.mAR, 1 :: L, (k + 1) :: R)
  | 0 :: L, 0 :: (k + 1) :: R => some (.mAR, 1 :: 0 :: L, k :: R)
  | L, R => stepMacro .mAR L R



def fuseCL : List ℕ → List ℕ → Option SegState
  | 2 :: 0 :: L, [] => some (.mAR, 1 :: 0 :: L, [])
  | 2 :: 0 :: L, k :: R => some (.mAR, 1 :: 0 :: L, (k + 2) :: R)
  | L, R => stepMacro .mCL L R




def stepMacroV (m : SegMode) (L R : List ℕ) : Option SegState :=
  match m with
  | .mAR => fuseAR L R
  | .mCL => fuseCL L R
  | _ => stepMacro m L R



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
