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
