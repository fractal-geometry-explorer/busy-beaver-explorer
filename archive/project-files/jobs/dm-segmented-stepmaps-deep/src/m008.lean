notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | mEL
  | mAL
  | mBL0
deriving DecidableEq,  Repr



def onesWord : ℕ → List (Fin 2)
  | 0 => [1]
  | a + 1 => 1 :: onesWord a



def blockAux : ℕ → ℕ → List (Fin 2)
  | 0, a => 0 :: onesWord a
  | z + 1, a => 0 :: blockAux z a



def blockWord (p : ℕ × ℕ) : List (Fin 2) :=
  blockAux p.1 p.2



abbrev SegState := SegMode × ℕ × List (ℕ × ℕ) × ℕ × List (ℕ × ℕ)


def modeOf (s : SegState) : SegMode := s.1



def s₀ : SegState := (.mEL, 2, [], 3, [])


def rep20 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, acc => acc
  | k + 1, acc => (2, 0) :: rep20 k acc


def split11 : List (ℕ × ℕ) → List (ℕ × ℕ) × List (ℕ × ℕ)
  | [] => ([], [])
  | (0, a) :: xs => ([], (0, a) :: xs)
  | (1, 0) :: xs => ([], (1, 0) :: xs)
  | (1, 1) :: xs =>
    let sr := split11 xs
    ((1, 1) :: sr.1, sr.2)
  | (1, a + 2) :: xs => ([], (1, a + 2) :: xs)
  | (z + 2, a) :: xs => ([], (z + 2, a) :: xs)


def pushRC0 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 2)]
  | (0, ar) :: Rs2 => (0, ar + 3) :: Rs2
  | (zr + 1, ar) :: Rs2 => (0, 2) :: (zr, ar) :: Rs2



def stepR1 : List (ℕ × ℕ) → ℕ × List (ℕ × ℕ)
  | [] => (3, [])
  | (0, ar) :: Rs2 => (ar + 4, Rs2)
  | (zr + 1, ar) :: Rs2 => (3, (zr, ar) :: Rs2)



def stepEL : ℕ → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → Option SegState
  | _, _, 0, _ => none
  | 0, [], r1, Rs => some (.mAL, 0, [], 0, (0, r1 + 2) :: Rs)
  | 0, (0, _) :: _, _, _ => none
  | 0, (1, a) :: rest, r1, Rs => some (.mEL, a, rest, r1 + 3, Rs)
  | 0, (2, a) :: rest, r1, Rs => some (.mEL, a + 1, rest, r1 + 3, Rs)
  | 0, (3, a) :: rest, r1, Rs => some (.mAL, a + 1, rest, 0, (0, r1 + 2) :: Rs)
  | 0, (z + 4, a) :: rest, r1, Rs => some (.mAL, 0, (z, a) :: rest, 0, (0, r1 + 2) :: Rs)
  | 1, [], 1, Rs => some (.mAL, 0, [], 0, pushRC0 Rs)
  | 1, (0, a) :: rest, 1, Rs => some (.mAL, a + 1, rest, 0, pushRC0 Rs)
  | 1, (z + 1, a) :: rest, 1, Rs => some (.mAL, 0, (z, a) :: rest, 0, pushRC0 Rs)
  | 1, Ls, 2, Rs => some (.mAL, 0, Ls, 0, pushRC0 Rs)
  | 1, [], _ + 3, Rs => some (.mAL, 0, [], 0, pushRC0 Rs)
  | 1, (z, a) :: rest, r3 + 3, Rs => some (.mAL, 0, (z + r3 + 1, a) :: rest, 0, pushRC0 Rs)
  | l2 + 2, Ls, 1, Rs =>
    let outR := stepR1 Rs
    some (.mEL, l2 + 1, Ls, outR.1, outR.2)
  | l2 + 2, Ls, 2, Rs => some (.mAL, l2 + 1, Ls, 0, pushRC0 Rs)
  | l2 + 2, Ls, r3 + 3, Rs => some (.mAL, 0, (r3, l2) :: Ls, 0, pushRC0 Rs)



def popZeroL : List (ℕ × ℕ) → ℕ × List (ℕ × ℕ)
  | [] => (0, [])
  | (0, al) :: rest => (al + 1, rest)
  | (zl + 1, al) :: rest => (0, (zl, al) :: rest)



def pushR00 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (zr, ar) :: Rs2 => (0, 0) :: (zr + 2, ar) :: Rs2



def stepAL : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Option SegState
  | l3 + 3, Ls, [] => some (.mEL, l3, Ls, 1, [])
  | l3 + 3, Ls, (zr, ar) :: Rs2 => some (.mEL, l3, Ls, 1, (zr + 2, ar) :: Rs2)
  | 1, [], Rs => some (.mBL0, 0, [], 0, Rs)
  | 1, (_, al) :: rest, [] => some (.mAL, al + 2, rest, 0, [])
  | 1, (zl, al) :: rest, (zr, ar) :: Rs2 =>
    some (.mAL, al + 2, rest, 0, (zr + zl + 1, ar) :: Rs2)
  | 2, [], Rs => some (.mAL, 0, [], 0, pushR00 Rs)
  | 2, (0, al) :: rest, [] => some (.mEL, al + 1, rest, 1, [])
  | 2, (0, al) :: rest, (zr, ar) :: Rs2 =>
    some (.mEL, al + 1, rest, 1, (zr + 2, ar) :: Rs2)
  | 2, (1, 1) :: Lt, (zr, ar) :: Rs2 =>
    let sr := split11 Lt
    some (.mAL, 2, sr.2, 0, (0, 0) :: rep20 sr.1.length ((zr + 2, ar) :: Rs2))
  | 2, (1, al) :: rest, Rs => some (.mAL, al + 1, rest, 0, pushR00 Rs)
  | 2, (zl + 2, al) :: rest, Rs => some (.mAL, 0, (zl, al) :: rest, 0, pushR00 Rs)
  | 0, Ls, [] =>
    let p := popZeroL Ls
    some (.mAL, p.1 + 2, p.2, 0, [])
  | 0, Ls, (zr + 1, ar) :: Rs2 =>
    let p := popZeroL Ls
    some (.mAL, p.1 + 2, p.2, 0, (zr, ar) :: Rs2)
  | 0, _, (0, 1) :: _ => none
  | 0, Ls, (0, ar2 + 2) :: Rs2 =>
    let p := popZeroL Ls
    some (.mEL, p.1 + 3, p.2, ar2 + 2, Rs2)
  | 0, Ls, [(0, 0)] =>
    let p := popZeroL Ls
    some (.mEL, p.1 + 3, p.2, 1, [])
  | 0, Ls, (0, 0) :: (0, ar2) :: Rs3 =>
    let p := popZeroL Ls
    some (.mEL, p.1 + 3, p.2, ar2 + 2, Rs3)
  | 0, Ls, (0, 0) :: (zr2 + 1, ar2) :: Rs3 =>
    let p := popZeroL Ls
    some (.mEL, p.1 + 3, p.2, 1, (zr2, ar2) :: Rs3)



def stepBL0 : List (ℕ × ℕ) → Option SegState
  | [] => some (.mBL0, 0, [], 0, [])
  | (zr, ar) :: Rs2 => some (.mBL0, 0, [], 0, (zr + 1, ar) :: Rs2)


def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mEL => stepEL s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
  | .mAL => stepAL s.2.1 s.2.2.1 s.2.2.2.2
  | .mBL0 => stepBL0 s.2.2.2.2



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
