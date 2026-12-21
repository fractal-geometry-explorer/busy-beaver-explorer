notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | mAR
  | mBR
  | mCL
  | mDL
  | mAL
  | mEL
deriving DecidableEq,  Repr



def oneBlocks : ℕ → List ℕ → List ℕ
  | 0, Ls => Ls
  | k + 1, Ls => 1 :: oneBlocks k Ls



def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | z + 1 => 0 :: zWord z



abbrev SegState := SegMode × ℕ × List ℕ × List ℕ


def modeOf (s : SegState) : SegMode := s.1



def okAfterTwo : List ℕ → Bool
  | [] => true
  | 0 :: _ => true
  | 1 :: _ => true
  | (_ + 2) :: _ => false



def validLs : List ℕ → Bool
  | [] => true
  | 0 :: rest => validLs rest
  | 1 :: rest => validLs rest
  | 2 :: rest => okAfterTwo rest && validLs rest
  | (_ + 3) :: _ => false



def goodNext : List ℕ → Bool
  | 0 :: _ => true
  | 2 :: _ => true
  | _ => false



def okAfterZero : List ℕ → Bool
  | 2 :: rest => goodNext rest
  | _ => true



def validRsBody : List ℕ → Bool
  | [] => true
  | 0 :: rest => okAfterZero rest && validRsBody rest
  | 1 :: rest => validRsBody rest
  | 2 :: rest => validRsBody rest
  | (_ + 3) :: rest => goodNext rest && validRsBody rest



def validRsWeak : List ℕ → Bool
  | [] => true
  | 0 :: rest => validRsBody rest
  | 1 :: rest => validRsBody rest
  | 2 :: rest => validRsBody rest
  | (_ + 3) :: rest => goodNext rest && validRsBody rest



def symCap : ℕ → Fin 5
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | _ + 3 => 4



def headL : List ℕ → Fin 5 × Fin 5
  | [] => (0, 0)
  | [a] => (symCap a, 0)
  | a :: b :: _ => (symCap a, symCap b)



def headR : List ℕ → Fin 5 × Fin 5 × Fin 5
  | [] => (0, 0, 0)
  | [a] => (symCap a, 0, 0)
  | [a, b] => (symCap a, symCap b, 0)
  | a :: b :: c :: _ => (symCap a, symCap b, symCap c)



def gnSym : Fin 5 → Bool
  | 1 => true
  | 3 => true
  | _ => false



def validBodySym3 (zr : Fin 5 × Fin 5 × Fin 5) : Bool :=
  let (r0, r1, r2) := zr
  (!(r0 == 4) || gnSym r1) &&
  (!(r0 == 1 && r1 == 3) || gnSym r2) &&
  (!(r1 == 4) || gnSym r2)



def validHead (m : SegMode) (kZero : Bool) (zl : Fin 5 × Fin 5) (zr : Fin 5 × Fin 5 × Fin 5) : Bool :=
  let (l0, l1) := zl
  let (r0, r1, r2) := zr
  match m with
  | .mAR =>
      (l0 == 2 || l0 == 3) &&
      validBodySym3 zr &&
      !(kZero && l0 == 3 && r0 == 1 && r1 == 2 && !gnSym r2)
  | .mBR =>
      kZero &&
      !(zl == (1, 3)) &&
      (!(r0 == 1) ||
        (!(zl == (0, 0) || zl == (2, 3) || l0 == 3) &&
         (!(r1 == 1 && r2 == 2) || l0 == 1))) &&
      (!(r0 == 3 && !gnSym r1) || !(zl == (1, 0) || zl == (1, 2))) &&
      (gnSym r0 || !(zl == (2, 1)))
  | .mCL =>
      kZero &&
      validBodySym3 zr &&
      (!(r0 == 1) || r1 == 1) &&
      (!(r0 == 3 && !gnSym r1 && l0 == 1) || l1 == 1) &&
      (gnSym r0 || !(zl == (2, 1)))
  | .mDL =>
      kZero &&
      r0 == 1 &&
      (!(r1 == 4) || gnSym r2) &&
      (!(r1 == 3 && !gnSym r2) || l0 == 1) &&
      (!(r1 == 1 && r2 == 2) || (l0 == 1 && l1 == 1))
  | .mAL =>
      kZero &&
      (!(r0 == 3 && !gnSym r1) || l0 == 2) &&
      (!(r0 == 2 && !gnSym r1) || !(zl == (1, 0) || zl == (1, 1) || zl == (1, 3))) &&
      (!(r0 == 1 && !gnSym r1) || !(zl == (1, 1)))
  | .mEL =>
      kZero &&
      r0 == 2 &&
      (!(r1 == 4) || gnSym r2) &&
      (!(r1 == 1 && r2 == 2) || l0 == 1)



def s₀ : SegState := (.mBR, 0, [0], [])


def popBitZ : List ℕ → Bool × List ℕ
  | [] => (false, [])
  | 0 :: Zs' => (true, Zs')
  | (z + 1) :: Zs' => (false, z :: Zs')



def pushZeroZ : List ℕ → List ℕ
  | [] => []
  | z :: Zs' => (z + 1) :: Zs'


def stepAR (k : ℕ) (Ls Rs : List ℕ) : SegState :=
  let p1 := popBitZ Rs
  cond p1.1
    (.mAL, 0, oneBlocks k Ls, pushZeroZ p1.2)
    (let p2 := popBitZ p1.2
     cond p2.1
       (.mAR, k + 1, Ls, p2.2)
       (.mCL, 0, 0 :: oneBlocks k Ls, p1.2))


def stepBR (Ls Rs : List ℕ) : SegState :=
  let p1 := popBitZ Rs
  cond p1.1
    (.mAR, 0, pushZeroZ Ls, p1.2)
    (.mCL, 0, Ls, Rs)


def stepCL (Ls Rs : List ℕ) : SegState :=
  let p1 := popBitZ Ls
  cond p1.1
    (.mDL, 0, p1.2, 0 :: Rs)
    (.mAL, 0, p1.2, 0 :: Rs)


def stepDL (Ls Rs : List ℕ) : SegState :=
  let p1 := popBitZ Ls
  cond p1.1
    (.mEL, 0, p1.2, pushZeroZ Rs)
    (.mCL, 0, p1.2, 0 :: Rs)


def stepALoop : List ℕ → List ℕ → SegState
  | [], Rs => (.mBR, 0, [0], Rs)
  | 0 :: Ls', Rs => stepALoop Ls' (pushZeroZ Rs)
  | (z + 1) :: Ls', Rs => (.mBR, 0, 0 :: z :: Ls', Rs)


def stepEL (Ls Rs : List ℕ) : Option SegState :=
  let p1 := popBitZ Ls
  cond p1.1
    (let p2 := popBitZ p1.2
     cond p2.1
       none
       (some (.mBR, 0, p1.2, pushZeroZ Rs)))
    (let pr := popBitZ Rs
     cond pr.1
       none
       (some (.mBR, 0, 1 :: p1.2, pr.2)))


def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mAR => some (stepAR s.2.1 s.2.2.1 s.2.2.2)
  | .mBR => some (stepBR s.2.2.1 s.2.2.2)
  | .mCL => some (stepCL s.2.2.1 s.2.2.2)
  | .mDL => some (stepDL s.2.2.1 s.2.2.2)
  | .mAL => some (stepALoop s.2.2.1 s.2.2.2)
  | .mEL => stepEL s.2.2.1 s.2.2.2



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
