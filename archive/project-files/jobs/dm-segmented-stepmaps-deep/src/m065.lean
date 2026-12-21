notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | mA
  | mF
deriving DecidableEq,  Repr



def onesWord2 : ℕ → List (Fin 2)
  | 0 => [1, 1]
  | a + 1 => 1 :: onesWord2 a



def lBlockAux : ℕ → ℕ → List (Fin 2)
  | 0, a => 0 :: onesWord2 a
  | z + 1, a => 0 :: lBlockAux z a



def lBlockWord (p : ℕ × ℕ) : List (Fin 2) :=
  lBlockAux p.1 p.2



def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | z + 1 => 0 :: zWord z



abbrev SegState := SegMode × ℕ × List (ℕ × ℕ) × List ℕ


def modeOf (s : SegState) : SegMode := s.1



def s₀ : SegState := (.mA, 1, [], [0, 1])


def push00 : ℕ → List (ℕ × ℕ) → ℕ × List (ℕ × ℕ)
  | k2 + 2, Ls => (0, (1, k2) :: Ls)
  | _, (z, a) :: Ls' => (0, (z + 2, a) :: Ls')
  | _, [] => (0, [])


def sweepDOut : List ℕ → Bool → ℕ → List (ℕ × ℕ) → ℕ × List (ℕ × ℕ) × List ℕ
  | [], false, k, Ls => (k + 2, Ls, [])
  | [], true, k, Ls => (k, Ls, [])
  | 0 :: Zs', false, k, Ls => sweepDOut Zs' true k Ls
  | 0 :: Zs', true, k, Ls =>
    let q := push00 k Ls
    sweepDOut Zs' false q.1 q.2
  | 1 :: Zs', false, k, Ls => sweepDOut Zs' false (k + 2) Ls
  | 2 :: Zs', false, k, Ls => sweepDOut Zs' false 0 ((0, k) :: Ls)
  | 3 :: Zs', false, k, Ls => sweepDOut Zs' false 0 ((1, k) :: Ls)
  | (d + 4) :: Zs', false, k, Ls => (k + 2, Ls, d :: Zs')
  | (d + 1) :: Zs', true, k, Ls => (k, Ls, d :: Zs')


def stepAToEOut (k1 : ℕ) (Ls : List (ℕ × ℕ)) : List ℕ → ℕ × List (ℕ × ℕ) × List ℕ
  | [] => sweepDOut [] true (k1 + 2) Ls
  | 0 :: Zs' => sweepDOut Zs' false (k1 + 2) Ls
  | 1 :: Zs' => sweepDOut Zs' false 0 ((0, k1) :: Ls)
  | (d + 2) :: Zs' => sweepDOut (d :: Zs') true (k1 + 2) Ls


def stepA : ℕ → List (ℕ × ℕ) → List ℕ → Option SegState
  | 0, _, _ => none
  | k1 + 1, Ls, Zs =>
    let out := stepAToEOut k1 Ls Zs
    match out.1 with
    | 0 => none
    | kF + 1 => some (.mF, kF, out.2.1, 0 :: 1 :: out.2.2)


def popLs : List (ℕ × ℕ) → ℕ × List (ℕ × ℕ)
  | [] => (1, [])
  | (0, a) :: Ls' => (a + 3, Ls')
  | (z + 1, a) :: Ls' => (1, (z, a) :: Ls')


def stepF (k : ℕ) (Ls : List (ℕ × ℕ)) : List ℕ → Option SegState
  | z :: Zs' => some (.mA, (popLs Ls).1, (popLs Ls).2, (z + k) :: Zs')
  | [] => none


def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mA => stepA s.2.1 s.2.2.1 s.2.2.2
  | .mF => stepF s.2.1 s.2.2.1 s.2.2.2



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
