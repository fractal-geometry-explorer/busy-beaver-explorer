notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | mAR
  | mDR
  | mCL
deriving DecidableEq,  Repr



def onesWord : ℕ → List (Fin 2)
  | 0 => [1]
  | d + 1 => 1 :: onesWord d



def sWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | d + 1 => 1 :: sWord d



def lBlockAux : ℕ → ℕ → List (Fin 2)
  | 0, a => 0 :: onesWord a
  | z + 1, a => 0 :: lBlockAux z a



def lBlockWord (p : ℕ × ℕ) : List (Fin 2) :=
  lBlockAux p.1 p.2



abbrev SegState := SegMode × ℕ × List (ℕ × ℕ) × List ℕ


def modeOf (s : SegState) : SegMode := s.1



def s₀ : SegState := (.mAR, 2, [], [0, 0])


def splitZeros : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | 0 :: xs =>
    let sr := splitZeros xs
    (0 :: sr.1, sr.2)
  | (d + 1) :: xs => ([], (d + 1) :: xs)


def fpumpOut (zf0 k : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (zf0 + 2 * k, [0])
  | 0 :: _ => (zf0 + 2 * k, [0])
  | (d + 1) :: Rt => (zf0 + 2 * k + 1, d :: Rt)



def fpumpOutCL00 (k : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (2 * k + 1, [0])
  | 0 :: _ => (2 * k + 1, [0])
  | (d + 1) :: Rt => (2 * k + 2, d :: Rt)


def stepAR (l1 : ℕ) (Ls : List (ℕ × ℕ)) : List ℕ → Option SegState
  | [] => some (.mCL, l1 + 1, Ls, [0])
  | [0] => none
  | 0 :: (d1 + 1) :: Rt => some (.mAR, l1 + 3, Ls, d1 :: Rt)
  | [0, 0] => some (.mAR, l1 + 3, Ls, [])
  | [0, 0, 0] => some (.mAR, l1 + 4, Ls, [])
  | 0 :: 0 :: 0 :: d3 :: Rt => some (.mCL, l1 + 5, Ls, (d3 + 1) :: Rt)
  | 0 :: 0 :: 1 :: Rt =>
    let sr := splitZeros Rt
    let out := fpumpOut 1 sr.1.length sr.2
    some (.mCL, 1, (out.1, l1 + 3) :: Ls, out.2)
  | 0 :: 0 :: (d2 + 2) :: Rt => some (.mCL, 1, (0, l1 + 3) :: Ls, d2 :: Rt)
  | (d0 + 1) :: Rt => some (.mDR, l1 + 1, Ls, d0 :: Rt)



def stepDR : ℕ → List (ℕ × ℕ) → List ℕ → Option SegState
  | l6 + 6, Ls, R =>
    match R with
    | [] => none
    | [0] => some (.mCL, 1, (2, l6 + 4) :: Ls, [0])
    | 0 :: d1 :: Rt => some (.mCL, 1, (1, l6 + 4) :: Ls, d1 :: Rt)
    | [1] => some (.mCL, 1, (0, l6 + 5) :: Ls, [0])
    | 1 :: d1 :: Rt => some (.mCL, 1, (0, l6 + 5) :: Ls, (d1 + 1) :: Rt)
    | 2 :: Rt =>
      let sr := splitZeros (0 :: Rt)
      let out := fpumpOut 0 sr.1.length sr.2
      some (.mCL, 1, (out.1, l6 + 5) :: Ls, out.2)
    | (d0 + 3) :: Rt => some (.mCL, 1, (1, l6 + 5) :: Ls, d0 :: Rt)
  | _, _, _ => none



def stepCL : ℕ → List (ℕ × ℕ) → List ℕ → Option SegState
  | 0, _, _ => none
  | _, _, [] => none
  | l1' + 2, Ls, d0 :: Rt => some (.mCL, l1' + 1, Ls, (d0 + 1) :: Rt)
  | 1, [], d0 :: Rt => some (.mAR, 2, [], 0 :: d0 :: Rt)
  | 1, (0, a1) :: Ls2, d0 :: Rt => some (.mCL, a1 + 1, Ls2, 0 :: d0 :: Rt)
  | 1, (1, 0) :: _, _ :: _ => none
  | 1, (1, a_u + 1) :: Ls2, (d0' + 1) :: Rt =>
    some (.mAR, 2, (0, a_u) :: Ls2, 0 :: d0' :: Rt)
  | 1, (1, a_u + 1) :: Ls2, 0 :: Rt =>
    let sr := splitZeros Rt
    let out := fpumpOutCL00 sr.1.length sr.2
    some (.mAR, 2, (out.1, a_u) :: Ls2, 0 :: out.2)
  | 1, (2, a1) :: Ls2, d0 :: Rt => some (.mAR, a1 + 3, Ls2, 0 :: d0 :: Rt)
  | 1, (z + 3, a1) :: Ls2, d0 :: Rt => some (.mAR, 2, (z, a1) :: Ls2, 0 :: d0 :: Rt)


def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mAR => stepAR s.2.1 s.2.2.1 s.2.2.2
  | .mDR => stepDR s.2.1 s.2.2.1 s.2.2.2
  | .mCL => stepCL s.2.1 s.2.2.1 s.2.2.2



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
