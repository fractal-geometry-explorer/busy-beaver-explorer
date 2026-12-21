notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | mB
  | mC
deriving DecidableEq,  Repr



inductive LBlock where
  | s01
  | mk (z o : ℕ)
deriving DecidableEq,  Repr



inductive RBlock where
  | mk (c : ℕ)
deriving DecidableEq,  Repr



def onesWord : ℕ → List (Fin 2)
  | 0 => [1]
  | c + 1 => 1 :: onesWord c



def lOnesWord : ℕ → List (Fin 2)
  | 0 => [1, 1]
  | o + 1 => 1 :: lOnesWord o



def lBlockAux : ℕ → ℕ → List (Fin 2)
  | 0, o => 0 :: lOnesWord o
  | z + 1, o => 0 :: lBlockAux z o



def lBlockWord : LBlock → List (Fin 2)
  | .s01 => [0, 1]
  | .mk z o => lBlockAux z o



def rBlockWord : RBlock → List (Fin 2)
  | .mk c => 0 :: onesWord c



abbrev SegState := SegMode × ℕ × List LBlock × ℕ × List RBlock


def modeOf (s : SegState) : SegMode := s.1


def s₀ : SegState := (.mB, 0, [], 0, [])


def push01L : ℕ → List LBlock → List LBlock
  | 0, Ls => .s01 :: Ls
  | d + 1, Ls => .mk 0 d :: Ls


def popZeroL : List LBlock → ℕ × List LBlock
  | [] => (0, [])
  | .s01 :: Ls' => (1, Ls')
  | .mk 0 o :: Ls' => (o + 2, Ls')
  | .mk (z + 1) o :: Ls' => (0, .mk z o :: Ls')


def stepEF : List RBlock → ℕ → ℕ → List LBlock → ℕ → Option SegState
  | [], z, o, Ls, 0 => none
  | [], z, o, Ls, c + 1 => some (.mB, 0, .mk (z + 1) o :: Ls, c, [])
  | .mk c' :: Rs', z, o, Ls, 0 => stepEF Rs' (z + 2) o Ls c'
  | .mk c' :: Rs', z, o, Ls, c + 1 => some (.mB, 0, .mk (z + 1) o :: Ls, c, .mk c' :: Rs')


def drainB (d : ℕ) (Ls : List LBlock) : ℕ → ℕ × List LBlock × Fin 3
  | 0 => (d, Ls, 0)
  | 1 => (d, Ls, 1)
  | 2 => (d, Ls, 2)
  | r1 + 3 => drainB 0 (.mk 0 d :: Ls) r1


def stepBSweep : List RBlock → ℕ → List LBlock → ℕ → Option SegState
  | [], d, Ls, r1 =>
    let q := drainB d Ls r1
    match q.2.2 with
    | ⟨0, _⟩ => some (.mC, q.1, q.2.1, 1, [])
    | ⟨1, _⟩ => some (.mC, 0, push01L q.1 q.2.1, 1, [])
    | ⟨2, _⟩ => none
  | .mk c :: Rs', d, Ls, r1 =>
    let q := drainB d Ls r1
    match q.2.2 with
    | ⟨0, _⟩ => some (.mC, q.1, q.2.1, c + 2, Rs')
    | ⟨1, _⟩ => stepBSweep Rs' 0 (push01L q.1 q.2.1) (c + 1)
    | ⟨2, _⟩ => stepEF Rs' 1 q.1 q.2.1 c


def drainC : ℕ → ℕ → List RBlock → Fin 2 × ℕ × List RBlock
  | 0, r1, Rs => (0, r1, Rs)
  | 1, r1, Rs => (1, r1, Rs)
  | d + 2, r1, Rs => drainC d 0 (.mk r1 :: Rs)


def stepC (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) : SegState :=
  let q := drainC d r1 Rs
  let p := popZeroL Ls
  match q.1 with
  | ⟨1, _⟩ => (.mB, p.1, p.2, 0, .mk q.2.1 :: q.2.2)
  | ⟨0, _⟩ =>
    match p.1 with
    | k + 1 => (.mC, k, p.2, q.2.1 + 2, q.2.2)
    | 0 =>
      let p2 := popZeroL p.2
      (.mB, p2.1, p2.2, q.2.1 + 2, q.2.2)


def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mB => stepBSweep s.2.2.2.2 s.2.1 s.2.2.1 s.2.2.2.1
  | .mC => some (stepC s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)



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
