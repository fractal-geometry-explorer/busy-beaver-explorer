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
