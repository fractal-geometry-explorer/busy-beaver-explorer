notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | mAR
  | mBR
  | mDL
  | mEL0
  | mEL1
  | mEL2
deriving DecidableEq,  Repr



def zeroBlocks : ℕ → List ℕ → List ℕ
  | 0, Zs => Zs
  | k + 1, Zs => 0 :: zeroBlocks k Zs



def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | z + 1 => 0 :: zWord z



abbrev SegState := SegMode × ℕ × List ℕ × List ℕ


def modeOf (s : SegState) : SegMode := s.1



def s₀ : SegState := (.mAR, 0, [1], [2, 1])


def popBitZ : List ℕ → Fin 2 × List ℕ
  | [] => (0, [])
  | 0 :: Zs' => (1, Zs')
  | (z + 1) :: Zs' => (0, z :: Zs')



def pushZeroZ : List ℕ → List ℕ
  | [] => []
  | z :: Zs' => (z + 1) :: Zs'


def dispatchEL : List ℕ → List ℕ → SegState
  | 0 :: Ls', Rs => (.mEL0, 1, Ls', Rs)
  | 1 :: Ls', Rs => (.mEL1, 0, 1 :: Ls', Rs)
  | Ls, Rs => (.mEL2, 0, Ls, Rs)


def dispatchDL1 : List ℕ → List ℕ → SegState
  | 0 :: L', Rs => (.mDL, 2, L', Rs)
  | L', Rs => (.mDL, 1, L', Rs)


def finishDRight (L_c R_d : List ℕ) : SegState :=
  let pR := popBitZ R_d
  if pR.1 = 0 then
    dispatchEL L_c (1 :: pR.2)
  else
    let R_d2 := pushZeroZ (pushZeroZ pR.2)
    let pL1 := popBitZ L_c
    let pL2 := popBitZ pL1.2
    if pL2.1 = 1 then
      dispatchEL pL2.2 (1 :: R_d2)
    else
      (.mAR, 0, 1 :: pL2.2, R_d2)


def runCRight (L_c R_after_1 : List ℕ) : SegState :=
  let L1 := pushZeroZ L_c
  let p1 := popBitZ R_after_1
  if p1.1 = 1 then
    let L2 := pushZeroZ L1
    let p2 := popBitZ p1.2
    finishDRight L2 p2.2
  else
    finishDRight L1 p1.2


def stepAR (Ls Rs : List ℕ) : SegState :=
  (.mBR, 1, Ls, (popBitZ Rs).2)


def stepBR (Ls Rs : List ℕ) : SegState :=
  runCRight (pushZeroZ Ls) (popBitZ Rs).2


def stepDLoop : List ℕ → ℕ → List ℕ → SegState
  | [], r, Rtail => (.mAR, 0, [1], (r + 1) :: Rtail)
  | 0 :: Z', r, Rtail => stepDLoop Z' (r + 1) Rtail
  | 1 :: Z', r, Rtail => dispatchEL Z' (1 :: (r + 1) :: Rtail)
  | (z + 2) :: Z', r, Rtail => (.mAR, 0, 1 :: z :: Z', (r + 1) :: Rtail)


def stepDL (k : ℕ) (Ls : List ℕ) : List ℕ → Option SegState
  | (r0 + 1) :: Rtail => some (stepDLoop (zeroBlocks k Ls) r0 Rtail)
  | _ => none


def stepEL0 : ℕ → List ℕ → List ℕ → Option SegState
  | 1, Ls, 1 :: Rtail =>
    let p1 := popBitZ Ls
    if p1.1 = 1 then
      none
    else
      let p2 := popBitZ p1.2
      if p2.1 = 0 then
        some (.mDL, 1, p2.2, 3 :: Rtail)
      else
        some (runCRight (pushZeroZ p2.2) (2 :: Rtail))
  | _, _, _ => none


def stepEL1 : List ℕ → List ℕ → Option SegState
  | 1 :: Lt, (r + 1) :: Rtail => some (dispatchEL (pushZeroZ Lt) ((r + 2) :: Rtail))
  | _, _ => none


def stepEL2 (Ls Rs : List ℕ) : SegState :=
  let p1 := popBitZ Ls
  let p2 := popBitZ p1.2
  let p3 := popBitZ p2.2
  if p3.1 = 0 then
    dispatchDL1 p3.2 (1 :: Rs)
  else
    runCRight (pushZeroZ p3.2) (0 :: Rs)


def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mAR => some (stepAR s.2.2.1 s.2.2.2)
  | .mBR => some (stepBR s.2.2.1 s.2.2.2)
  | .mDL => stepDL s.2.1 s.2.2.1 s.2.2.2
  | .mEL0 => stepEL0 s.2.1 s.2.2.1 s.2.2.2
  | .mEL1 => stepEL1 s.2.2.1 s.2.2.2
  | .mEL2 => some (stepEL2 s.2.2.1 s.2.2.2)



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
