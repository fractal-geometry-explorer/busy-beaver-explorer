notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | mAL
  | mDL
  | mDR00
  | mEL
  | mER000
  | mFR00
deriving DecidableEq,  Repr



inductive LBlock where
  | z1 (d : ℕ)
  | z2 (d : ℕ)
deriving DecidableEq,  Repr



inductive RBlock where
  | mk (z o : ℕ)
deriving DecidableEq,  Repr



def onesWord : ℕ → List (Fin 2)
  | 0 => [1]
  | d + 1 => 1 :: onesWord d



def oZeroWord : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | o + 1 => 1 :: oZeroWord o



def rBlockAux : ℕ → ℕ → List (Fin 2)
  | 0, o => oZeroWord o
  | z + 1, o => 0 :: rBlockAux z o



def lBlockWord : LBlock → List (Fin 2)
  | .z1 d => 0 :: onesWord d
  | .z2 d => 0 :: 0 :: onesWord d



def rBlockWord : RBlock → List (Fin 2)
  | .mk z o => rBlockAux z o



abbrev SegState := SegMode × ℕ × List LBlock × List RBlock


def modeOf (s : SegState) : SegMode := s.1



def s₀ : SegState := (.mDR00, 1, [], [])


def push10L : ℕ → List LBlock → ℕ × List LBlock
  | 0, _ => (1, [])
  | d + 1, Ls => (1, .z1 d :: Ls)



def push100L : ℕ → List LBlock → ℕ × List LBlock
  | 0, _ => (1, [])
  | d + 1, Ls => (1, .z2 d :: Ls)



def push0R : List RBlock → List RBlock
  | [] => []
  | .mk z o :: Rs => .mk (z + 1) o :: Rs



def push1R : List RBlock → List RBlock
  | [] => [.mk 0 0]
  | .mk 0 o :: Rs => .mk 0 (o + 1) :: Rs
  | .mk (z + 1) o :: Rs => .mk 0 0 :: .mk z o :: Rs


def push0RN : ℕ → List RBlock → List RBlock
  | 0, Rs => Rs
  | n + 1, Rs => push0RN n (push0R Rs)


def push1RN : ℕ → List RBlock → List RBlock
  | 0, Rs => Rs
  | n + 1, Rs => push1RN n (push1R Rs)


def stepB (l1 : ℕ) (Ls : List LBlock) : List RBlock → Option SegState
  | [] => some (.mDR00, l1, Ls, [])
  | .mk 0 _ :: _ => none
  | .mk 1 0 :: rest => some (.mFR00, l1, Ls, push0R rest)
  | .mk 1 (o + 1) :: rest => some (.mFR00, l1, Ls, .mk 0 o :: rest)
  | .mk (z + 2) o :: rest => some (.mDR00, l1, Ls, .mk z o :: rest)


def stepAL1Sweep : List LBlock → ℕ → List RBlock → SegState
  | [], o, Rs' => (.mDR00, 1, [], .mk 0 0 :: .mk 0 o :: Rs')
  | .z1 d2 :: Ls', o, Rs' => (.mDR00, d2 + 2, Ls', .mk 0 0 :: .mk 0 o :: Rs')
  | .z2 0 :: Ls', o, Rs' => stepAL1Sweep Ls' (o + 3) Rs'
  | .z2 (d2 + 1) :: Ls', o, Rs' => (.mDR00, 1, .z1 (d2 + 1) :: Ls', .mk 0 0 :: .mk 0 o :: Rs')


def stepALAfterDrain (Ls : List LBlock) (R1 : List RBlock) : Option SegState :=
  match Ls with
  | [] => stepB 1 [] R1
  | .z1 d2 :: Ls' => stepB (d2 + 2) Ls' R1
  | .z2 d2 :: Ls' => stepB 1 (.z1 d2 :: Ls') R1



def stepAL (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) : Option SegState :=
  match l1 with
  | 0 => stepB 1 [] Rs
  | 1 =>
    match Rs with
    | .mk 1 0 :: .mk 0 o :: Rs' => some (stepAL1Sweep Ls o Rs')
    | _ => stepALAfterDrain Ls (push0R Rs)
  | d + 2 => stepALAfterDrain Ls (push0RN (d + 2) Rs)


def stepEL (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) : Option SegState :=
  match l1 with
  | 0 => some (.mAL, 0, [], push0R Rs)
  | d + 1 =>
    let R1 := push0R (push1RN (d + 1) Rs)
    match Ls with
    | [] => some (.mAL, 0, [], R1)
    | .z1 d2 :: Ls' => some (.mAL, d2 + 1, Ls', R1)
    | .z2 d2 :: Ls' => stepB (d2 + 2) Ls' R1


def stepDL (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) : Option SegState :=
  match l1 with
  | 0 => some (.mDL, 0, [], push1R Rs)
  | 1 =>
    let R2 := push0R (push0R Rs)
    match Ls with
    | [] => some (.mAL, 0, [], R2)
    | .z1 d2 :: Ls' => some (.mAL, d2 + 1, Ls', R2)
    | .z2 d2 :: Ls' => stepB (d2 + 2) Ls' R2
  | d + 2 => some (.mEL, d + 1, Ls, push0R Rs)


def stepDR00 (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) : Option SegState :=
  match Rs with
  | [] => some (.mDL, l1, Ls, [.mk 0 2])
  | .mk 0 0 :: rest => stepB (l1 + 1) Ls (push0R (push0R (push0R rest)))
  | .mk 0 (o + 1) :: rest => stepB (l1 + 1) Ls (push0R (push0R (.mk 0 o :: rest)))
  | .mk (z + 1) o :: rest => some (.mDL, l1, Ls, push1R (push1R (push1R (.mk z o :: rest))))


def stepER000 (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) : Option SegState :=
  match Rs with
  | [] =>
    let p := push100L l1 Ls
    stepB p.1 p.2 []
  | .mk 0 0 :: rest =>
    let p := push10L l1 Ls
    stepB p.1 p.2 (push0R (push1R (push0R rest)))
  | .mk 0 (o + 1) :: rest =>
    let p := push10L l1 Ls
    stepB p.1 p.2 (push0R (push1R (.mk 0 o :: rest)))
  | .mk (z + 1) o :: rest =>
    let p := push100L l1 Ls
    stepB p.1 p.2 (.mk (z + 1) o :: rest)


def stepFR00 (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) : Option SegState :=
  match Rs with
  | [] =>
    let p := push100L l1 Ls
    stepB (p.1 + 1) p.2 []
  | .mk 0 0 :: rest => some (.mER000, l1, Ls, push0R rest)
  | .mk 0 (o + 1) :: rest => some (.mER000, l1, Ls, .mk 0 o :: rest)
  | .mk 1 0 :: rest =>
    let p := push100L l1 Ls
    some (.mAL, p.1, p.2, push0R (push0R rest))
  | .mk 1 (o + 1) :: rest =>
    let p := push100L l1 Ls
    some (.mAL, p.1, p.2, push0R (.mk 0 o :: rest))
  | .mk (z + 2) o :: rest =>
    let p := push100L l1 Ls
    stepB (p.1 + 1) p.2 (.mk z o :: rest)


def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mAL => stepAL s.2.1 s.2.2.1 s.2.2.2
  | .mDL => stepDL s.2.1 s.2.2.1 s.2.2.2
  | .mDR00 => stepDR00 s.2.1 s.2.2.1 s.2.2.2
  | .mEL => stepEL s.2.1 s.2.2.1 s.2.2.2
  | .mER000 => stepER000 s.2.1 s.2.2.1 s.2.2.2
  | .mFR00 => stepFR00 s.2.1 s.2.2.1 s.2.2.2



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
