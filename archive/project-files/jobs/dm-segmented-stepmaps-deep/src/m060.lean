notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | mAR
  | mBR
  | mDL
  | mAL
  | mEL
deriving DecidableEq,  Repr



def zeroBlocks : ℕ → List ℕ → List ℕ
  | 0, Rs => Rs
  | k + 1, Rs => 0 :: zeroBlocks k Rs



def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | z + 1 => 0 :: zWord z



abbrev SegState := SegMode × ℕ × List ℕ × List ℕ


def modeOf (s : SegState) : SegMode := s.1



def s₀ : SegState := (.mBR, 0, [0], [])


def popBitZ : List ℕ → Fin 2 × List ℕ
  | [] => (0, [])
  | 0 :: Zs' => (1, Zs')
  | (z + 1) :: Zs' => (0, z :: Zs')


def stepAR (Ls Rs : List ℕ) : SegState :=
  if (popBitZ Rs).1 = 1 then
    (.mAL, 0, (popBitZ Ls).2, 1 :: (popBitZ Rs).2)
  else
    (.mBR, 0, 0 :: Ls, (popBitZ Rs).2)


def stepBR (L_tail Rs : List ℕ) : Option SegState :=
  let p1 := popBitZ Rs
  if p1.1 = 1 then
    some (.mAR, 0, 1 :: L_tail, p1.2)
  else
    let R1 := p1.2
    let p2 := popBitZ R1
    if p2.1 = 1 then
      let R2 := p2.2
      let p3 := popBitZ R2
      if p3.1 = 1 then
        none
      else
        some (.mAR, 0, 2 :: L_tail, R2)
    else
      let R2 := p2.2
      let p3 := popBitZ R2
      if p3.1 = 1 then
        some (.mBR, 0, 0 :: 1 :: L_tail, 0 :: p3.2)
      else
        some (.mDL, 1, 2 :: L_tail, p3.2)



def stepBRFull : List ℕ → List ℕ → Option SegState
  | 0 :: Lt, Rs => stepBR Lt Rs
  | _, _ => none


def stepDL (k : ℕ) (Ls Rs : List ℕ) : SegState :=
  if (popBitZ Ls).1 = 1 then
    (.mAL, 0, (popBitZ Ls).2, zeroBlocks (k + 1) Rs)
  else
    (.mDL, k + 1, (popBitZ Ls).2, Rs)


def stepAL (Ls Rs : List ℕ) : SegState :=
  if (popBitZ Ls).1 = 1 then
    (.mEL, 0, (popBitZ Ls).2, 0 :: Rs)
  else
    (.mBR, 0, 0 :: (popBitZ Ls).2, Rs)


def stepELoop : List ℕ → ℕ → List ℕ → SegState
  | [], r, Rtail => (.mAL, 0, [], (r + 1) :: Rtail)
  | 0 :: Ls', r, Rtail => stepELoop Ls' (r + 1) Rtail
  | (z + 1) :: Ls', r, Rtail => (.mAL, 0, z :: Ls', (r + 1) :: Rtail)


def stepEL (Ls : List ℕ) : List ℕ → Option SegState
  | r :: Rtail => some (stepELoop Ls r Rtail)
  | [] => none


def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mAR => some (stepAR s.2.2.1 s.2.2.2)
  | .mBR => stepBRFull s.2.2.1 s.2.2.2
  | .mDL => some (stepDL s.2.1 s.2.2.1 s.2.2.2)
  | .mAL => some (stepAL s.2.2.1 s.2.2.2)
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
