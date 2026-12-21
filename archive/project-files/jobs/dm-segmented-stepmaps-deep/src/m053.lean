notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | mDL
  | mBL
  | mAR
deriving DecidableEq,  Repr



def onesWord : ℕ → List (Fin 2)
  | 0 => [1]
  | d + 1 => 1 :: onesWord d



def sWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | d + 1 => 1 :: sWord d



def rBlockAux : ℕ → ℕ → List (Fin 2)
  | 0, a => 0 :: onesWord a
  | z + 1, a => 0 :: rBlockAux z a



def rBlockWord (p : ℕ × ℕ) : List (Fin 2) :=
  rBlockAux p.1 p.2



abbrev SegState := SegMode × ℕ × List (ℕ × ℕ) × List ℕ


def modeOf (s : SegState) : SegMode := s.1



def s₀ : SegState := (.mAR, 3, [], [0])


def splitZeros : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | 0 :: xs =>
    let sr := splitZeros xs
    (0 :: sr.1, sr.2)
  | (d + 1) :: xs => ([], (d + 1) :: xs)


def fpumpOut (zf0 k : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (zf0 + 2 * k, [0])
  | 0 :: _ => (zf0 + 2 * k, [0])
  | (d + 1) :: Lt => (zf0 + 2 * k + 1, d :: Lt)



def fpumpOutAR00 (k : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (2 * k + 1, [0])
  | 0 :: _ => (2 * k + 1, [0])
  | (d + 1) :: Lt => (2 * k + 2, d :: Lt)


def stepDL (r1 : ℕ) (Rs : List (ℕ × ℕ)) : List ℕ → Option SegState
  | [] => some (.mAR, r1 + 1, Rs, [0])
  | [0] => none
  | 0 :: (d1 + 1) :: Lt => some (.mDL, r1 + 3, Rs, d1 :: Lt)
  | [0, 0] => some (.mDL, r1 + 3, Rs, [])
  | [0, 0, 0] => some (.mDL, r1 + 4, Rs, [])
  | 0 :: 0 :: 0 :: d3 :: Lt => some (.mAR, r1 + 5, Rs, (d3 + 1) :: Lt)
  | 0 :: 0 :: 1 :: Lt =>
    let sr := splitZeros Lt
    let out := fpumpOut 1 sr.1.length sr.2
    some (.mAR, 1, (out.1, r1 + 3) :: Rs, out.2)
  | 0 :: 0 :: (d2 + 2) :: Lt => some (.mAR, 1, (0, r1 + 3) :: Rs, d2 :: Lt)
  | (d0 + 1) :: Lt => some (.mBL, r1 + 1, Rs, d0 :: Lt)



def stepBL : ℕ → List (ℕ × ℕ) → List ℕ → Option SegState
  | r6 + 6, Rs, L =>
    match L with
    | [] => none
    | [0] => some (.mAR, 1, (2, r6 + 4) :: Rs, [0])
    | 0 :: d1 :: Lt => some (.mAR, 1, (1, r6 + 4) :: Rs, d1 :: Lt)
    | [1] => some (.mAR, 1, (0, r6 + 5) :: Rs, [0])
    | 1 :: d1 :: Lt => some (.mAR, 1, (0, r6 + 5) :: Rs, (d1 + 1) :: Lt)
    | 2 :: Lt =>
      let sr := splitZeros (0 :: Lt)
      let out := fpumpOut 0 sr.1.length sr.2
      some (.mAR, 1, (out.1, r6 + 5) :: Rs, out.2)
    | (d0 + 3) :: Lt => some (.mAR, 1, (1, r6 + 5) :: Rs, d0 :: Lt)
  | _, _, _ => none



def stepAR : ℕ → List (ℕ × ℕ) → List ℕ → Option SegState
  | 0, _, _ => none
  | _, _, [] => none
  | r1' + 2, Rs, d0 :: Lt => some (.mAR, r1' + 1, Rs, (d0 + 1) :: Lt)
  | 1, [], d0 :: Lt => some (.mDL, 2, [], 0 :: d0 :: Lt)
  | 1, (0, a1) :: Rs2, d0 :: Lt => some (.mAR, a1 + 1, Rs2, 0 :: d0 :: Lt)
  | 1, (1, 0) :: _, _ :: _ => none
  | 1, (1, a_u + 1) :: Rs2, (d0' + 1) :: Lt =>
    some (.mDL, 2, (0, a_u) :: Rs2, 0 :: d0' :: Lt)
  | 1, (1, a_u + 1) :: Rs2, 0 :: Lt =>
    let sr := splitZeros Lt
    let out := fpumpOutAR00 sr.1.length sr.2
    some (.mDL, 2, (out.1, a_u) :: Rs2, 0 :: out.2)
  | 1, (2, a1) :: Rs2, d0 :: Lt => some (.mDL, a1 + 3, Rs2, 0 :: d0 :: Lt)
  | 1, (z + 3, a1) :: Rs2, d0 :: Lt => some (.mDL, 2, (z, a1) :: Rs2, 0 :: d0 :: Lt)


def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mDL => stepDL s.2.1 s.2.2.1 s.2.2.2
  | .mBL => stepBL s.2.1 s.2.2.1 s.2.2.2
  | .mAR => stepAR s.2.1 s.2.2.1 s.2.2.2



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
