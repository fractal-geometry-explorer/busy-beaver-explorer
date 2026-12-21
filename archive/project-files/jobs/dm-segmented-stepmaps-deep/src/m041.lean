notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | mAB
  | mAR
  | mBL
  | mDR
  | mDL
  | mDB
deriving DecidableEq,  Repr



abbrev OddBotStack := Option (List ℕ × ℕ)



def rWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | d + 1 => 1 :: rWord d



def oddWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | a + 1 => 1 :: 1 :: oddWord a



def bumpRun : List ℕ → List ℕ
  | [] => [0]
  | d :: R => (d + 1) :: R


def sweepOddDL : ℕ → List ℕ → List ℕ
  | 0, R => bumpRun R
  | a + 1, R => sweepOddDL a (bumpRun (bumpRun R))


def dropBot : ℕ → OddBotStack
  | 0 => none
  | b + 1 => some ([], b)


def bump2OddBot : OddBotStack → OddBotStack
  | none => some ([], 1)
  | some ([], b) => some ([], b + 2)
  | some (a :: as, b) => some ((a + 1) :: as, b)


def push0OddBot : OddBotStack → OddBotStack
  | none => some ([], 0)
  | some (as, b) => some (0 :: as, b)


abbrev SegState := SegMode × OddBotStack × List ℕ


def modeOf (s : SegState) : SegMode := s.1


def s₀ : SegState := (.mDR, some ([], 0), [0, 1])


def sweepAB : List ℕ → OddBotStack → SegState
  | [], none => (.mDR, (some ([], 0)), [0, 1])
  | [], some ([], b) => (.mDR, dropBot b, [0, 0])
  | [], some (0 :: as, b) => (.mDB, some (as, b), [0, 0])
  | [], some ((a + 1) :: as, b) => (.mDR, some (a :: as, b), [1, 0])
  | 0 :: R, O => sweepAB R (bump2OddBot O)
  | (d + 1) :: R, O => (.mBL, bump2OddBot O, d :: R)


def stepMacro : SegState → Option SegState
  | (.mAB, O, R) => some (sweepAB R O)
  | (.mAR, O, []) =>
    match O with
    | none => some (.mDR, (some ([], 0)), [0, 1])
    | some ([], b) => some (.mDR, dropBot b, [0, 0])
    | some (0 :: as, b) => some (.mDB, some (as, b), [0, 0])
    | some ((a + 1) :: as, b) => some (.mDR, some (a :: as, b), [1, 0])
  | (.mAR, none, 0 :: R) => some (.mBL, none, R)
  | (.mAR, some ([], 0), 0 :: R) => some (.mAB, none, bumpRun (bumpRun (bumpRun R)))
  | (.mAR, some ([], b + 1), 0 :: R) =>
    some (.mAR, dropBot b, bumpRun (bumpRun (bumpRun (bumpRun R))))
  | (.mAR, some (0 :: as, b), 0 :: R) =>
    some (.mAB, some (as, b), bumpRun (bumpRun (bumpRun R)))
  | (.mAR, some ((a + 1) :: as, b), 0 :: R) =>
    some (.mAR, some (a :: as, b), bumpRun (bumpRun (bumpRun (bumpRun R))))
  | (.mAR, O, 1 :: R) => some (.mAB, push0OddBot O, R)
  | (.mAR, O, (d + 2) :: R) => some (.mBL, push0OddBot O, d :: R)
  | (.mBL, none, _) => none
  | (.mBL, some p, R) => some (.mAR, some p, R)
  | (.mDR, O, []) =>
    match O with
    | none => some (.mAB, none, [0])
    | some ([], 0) => none
    | some ([], 1) => some (.mDR, (some ([], 0)), [0, 1])
    | some ([], b + 2) => some (.mDR, dropBot b, [0, 0])
    | some (0 :: [], 0) => some (.mAB, none, [2])
    | some (0 :: [], b + 1) => some (.mAR, dropBot b, [3])
    | some (0 :: 0 :: as, b) => some (.mAB, some (as, b), [2])
    | some (0 :: (a + 1) :: as, b) => some (.mAR, some (a :: as, b), [3])
    | some (1 :: as, b) => some (.mDB, some (as, b), [0, 0])
    | some ((a + 2) :: as, b) => some (.mDR, some (a :: as, b), [1, 0])
  | (.mDR, O, d :: R) => some (.mDL, O, d :: R)
  | (.mDL, none, R) => some (.mAB, none, (0 :: R))
  | (.mDL, some ([], 0), R) => some (.mDB, none, bumpRun R)
  | (.mDL, some ([], b + 1), R) => some (.mDR, dropBot b, bumpRun (bumpRun R))
  | (.mDL, some (a :: as, b), R) => some (.mDB, some (as, b), sweepOddDL a R)
  | (.mDB, none, R) => some (.mAB, none, (0 :: R))
  | (.mDB, some ([], 0), _) => none
  | (.mDB, some ([], 1), R) => some (.mDR, (some ([], 0)), 0 :: 1 :: R)
  | (.mDB, some ([], b + 2), R) => some (.mDR, dropBot b, 0 :: 0 :: R)
  | (.mDB, some (0 :: [], 0), R) => some (.mAB, none, 2 :: R)
  | (.mDB, some (0 :: [], b + 1), R) => some (.mAR, dropBot b, 3 :: R)
  | (.mDB, some (0 :: 0 :: as, b), R) => some (.mAB, some (as, b), 2 :: R)
  | (.mDB, some (0 :: (a + 1) :: as, b), R) => some (.mAR, some (a :: as, b), 3 :: R)
  | (.mDB, some (1 :: as, b), R) => some (.mDB, some (as, b), 0 :: 0 :: R)
  | (.mDB, some ((a + 2) :: as, b), R) => some (.mDR, some (a :: as, b), 1 :: 0 :: R)



partial def loop (s : SegState) (i : Nat) (deadline lastRep : Nat) : IO Unit := do
  if i % 65536 == 0 then
    let now ← IO.monoMsNow
    if now ≥ deadline then
      IO.println s!"END {i} {(reprStr s).length}"
      return
    if now ≥ lastRep + 60000 then
      IO.println s!"PROG {i} {(reprStr s).length}"
      (← IO.getStdout).flush
      match stepMacro s with
      | none => IO.println s!"HALT {i}"
      | some s' => loop s' (i+1) deadline now
      return
  match stepMacro s with
  | none => IO.println s!"HALT {i} {(reprStr s).length}"
  | some s' => loop s' (i+1) deadline lastRep

def main (args : List String) : IO Unit := do
  let secs := (args.headD "60").toNat!
  let now ← IO.monoMsNow
  loop s₀ 0 (now + secs*1000) now
