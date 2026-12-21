notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | mC11
  | mC10
  | mF
  | mA
deriving DecidableEq,  Repr



inductive LBlock where
  | s1 (c : ℕ)
  | s2 (c : ℕ)
deriving DecidableEq,  Repr



inductive RBlock where
  | mk (z o : ℕ)
deriving DecidableEq,  Repr



def onesWord : ℕ → List (Fin 2)
  | 0 => [1]
  | c + 1 => 1 :: onesWord c



def lBlockWord : LBlock → List (Fin 2)
  | .s1 c => 0 :: onesWord c
  | .s2 c => 0 :: 0 :: onesWord c



def rOnesWord : ℕ → List (Fin 2)
  | 0 => [1, 1]
  | o + 1 => 1 :: rOnesWord o



def rBlockAux : ℕ → ℕ → List (Fin 2)
  | 0, o => 0 :: rOnesWord o
  | z + 1, o => 0 :: rBlockAux z o



def rBlockWord : RBlock → List (Fin 2)
  | .mk z o => rBlockAux z o



abbrev SegState := SegMode × ℕ × List LBlock × ℕ × List RBlock


def modeOf (s : SegState) : SegMode := s.1


def s₀ : SegState := (.mC11, 0, [], 0, [])


def cToLBase (is10 : Bool) (d : ℕ) (Ls : List LBlock) : ℕ × List LBlock :=
  match is10 with
  | false => (d + 1, Ls)
  | true => (0, .s1 (d + 1) :: Ls)


def push0L (is10 : Bool) (d : ℕ) (Ls : List LBlock) : List LBlock :=
  match is10 with
  | false => .s1 d :: Ls
  | true => .s2 (d + 1) :: Ls


def drainMod3 (is10 : Bool) (d : ℕ) (Ls : List LBlock) : ℕ → Bool × ℕ × List LBlock × Fin 3
  | 0 => (is10, d, Ls, 0)
  | 1 => (is10, d, Ls, 1)
  | 2 => (is10, d, Ls, 2)
  | r1 + 3 =>
    let p := cToLBase is10 d Ls
    drainMod3 true p.1 p.2 r1


def stepCSweep : List RBlock → Bool → ℕ → List LBlock → ℕ → Option SegState
  | [], is10, d, Ls, r1 =>
    let q := drainMod3 is10 d Ls r1
    let p := cToLBase q.1 q.2.1 q.2.2.1
    match q.2.2.2 with
    | ⟨0, _⟩ => some (.mF, p.1, p.2, 1, [])
    | ⟨1, _⟩ => some (.mC11, 0, .s1 (p.1 + 1) :: p.2, 0, [])
    | ⟨2, _⟩ => some (.mF, p.1 + 2, p.2, 1, [])
  | .mk z o :: Rs', is10, d, Ls, r1 =>
    let q := drainMod3 is10 d Ls r1
    let p := cToLBase q.1 q.2.1 q.2.2.1
    match q.2.2.2, z with
    | ⟨0, _⟩, 0 => stepCSweep Rs' false 0 (push0L q.1 q.2.1 q.2.2.1) (o + 1)
    | ⟨0, _⟩, 1 => some (.mF, p.1, p.2, o + 3, Rs')
    | ⟨0, _⟩, k + 2 => some (.mF, p.1, p.2, 1, .mk k o :: Rs')
    | ⟨1, _⟩, 0 => stepCSweep Rs' false (p.1 + 2) p.2 (o + 1)
    | ⟨1, _⟩, 1 => none
    | ⟨1, _⟩, 2 => stepCSweep Rs' false 0 (.s1 (p.1 + 1) :: p.2) (o + 2)
    | ⟨1, _⟩, k + 3 => some (.mC11, 0, .s1 (p.1 + 1) :: p.2, 0, .mk k o :: Rs')
    | ⟨2, _⟩, 0 => stepCSweep Rs' false 0 (.s1 (p.1 + 1) :: p.2) (o + 1)
    | ⟨2, _⟩, 1 => some (.mF, p.1 + 2, p.2, o + 3, Rs')
    | ⟨2, _⟩, k + 2 => some (.mF, p.1 + 2, p.2, 1, .mk k o :: Rs')


def stepF : ℕ → List LBlock → ℕ → List RBlock → SegState
  | d + 1, Ls, r1, Rs => (.mA, d, Ls, r1 + 2, Rs)
  | 0, [], r1, Rs => (.mF, 0, [], r1 + 1, Rs)
  | 0, .s1 c :: Ls', r1, Rs => (.mA, c, Ls', r1 + 3, Rs)
  | 0, .s2 c :: Ls', r1, Rs => (.mA, c, Ls', r1 + 4, Rs)


def popZeroL : List LBlock → ℕ × List LBlock
  | [] => (0, [])
  | .s1 c :: Ls' => (c + 1, Ls')
  | .s2 c :: Ls' => (0, .s1 c :: Ls')


def stepA : ℕ → List LBlock → ℕ → List RBlock → SegState
  | d + 1, Ls, 0, [] => (.mA, d, Ls, 0, [])
  | d + 1, Ls, 0, .mk z o :: Rs' => (.mA, d, Ls, 0, .mk (z + 1) o :: Rs')
  | d + 1, Ls, 1, Rs => (.mA, d, Ls, 0, Rs)
  | d + 1, Ls, o + 2, Rs => (.mA, d, Ls, 0, .mk 0 o :: Rs)
  | 0, Ls, 0, [] =>
    let p := popZeroL Ls
    (.mC11, p.1, p.2, 0, [])
  | 0, Ls, 0, .mk 0 o :: Rs' =>
    let p := popZeroL Ls
    (.mC11, 0, .s1 p.1 :: p.2, o + 1, Rs')
  | 0, Ls, 0, .mk 1 o :: Rs' =>
    let p := popZeroL Ls
    (.mA, p.1, p.2, o + 5, Rs')
  | 0, Ls, 0, .mk (k + 2) o :: Rs' =>
    let p := popZeroL Ls
    (.mA, p.1, p.2, 3, .mk k o :: Rs')
  | 0, Ls, 1, Rs => (.mC11, 0, Ls, 0, Rs)
  | 0, Ls, o + 2, Rs =>
    let p := popZeroL Ls
    (.mC11, p.1, p.2, o + 2, Rs)


def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mC11 => stepCSweep s.2.2.2.2 false s.2.1 s.2.2.1 s.2.2.2.1
  | .mC10 => stepCSweep s.2.2.2.2 true s.2.1 s.2.2.1 s.2.2.2.1
  | .mF => some (stepF s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
  | .mA => some (stepA s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)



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
