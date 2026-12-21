notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | mE
  | mC
deriving DecidableEq,  Repr



def oWord : ℕ → List (Fin 2)
  | 0 => [1]
  | m + 1 => 1 :: oWord m



def lWord : ℕ → List (Fin 2)
  | 0 => [0]
  | m + 1 => oWord m



def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k


abbrev SegState := SegMode × List ℕ × List ℕ


def modeOf (s : SegState) : SegMode := s.1



def dfaStep : Fin 8 → Fin 2 → Fin 8
  | 0, 0 => 0 | 0, 1 => 1
  | 1, 0 => 2 | 1, 1 => 3
  | 2, 0 => 4 | 2, 1 => 5
  | 3, 0 => 4 | 3, 1 => 3
  | 4, 0 => 6 | 4, 1 => 3
  | 5, 0 => 7 | 5, 1 => 2
  | 6, 0 => 4 | 6, 1 => 1
  | 7, _ => 7


def dfaWord : List (Fin 2) → Fin 8 → Fin 8
  | [], q => q
  | b :: bs, q => dfaStep (dfaWord bs q) b


def dfaL : List ℕ → Fin 8
  | [] => 0
  | n :: L => dfaWord (lWord n) (dfaL L)



def validState : SegMode → Fin 8 → Bool
  | .mC, 2 | .mC, 3 | .mC, 6 => true
  | .mC, _ => false
  | .mE, 7 => false
  | .mE, _ => true



def badPat : List (Fin 2) := [0, 1, 0, 1, 0, 0, 1, 1]


def encLen : List ℕ → ℕ
  | [] => 0
  | n :: L => (lWord n).length + encLen L


def stepMacro : SegMode → List ℕ → List ℕ → Option SegState
  | .mE, [], R => some (.mC, [2], R)
  | .mE, (m + 1) :: L, [] => some (.mE, L, [])
  | .mE, (m + 1) :: L, k :: R => some (.mE, L, (m + k + 1) :: R)
  | .mE, [0], R => some (.mC, [2], R)
  | .mE, 0 :: 0 :: L, R => some (.mC, 2 :: L, R)
  | .mE, 0 :: 1 :: L, R => some (.mE, L, 0 :: 0 :: R)
  | .mE, 0 :: (m + 2) :: L, R => some (.mE, (m + 1) :: L, 0 :: 0 :: R)
  | .mC, L, [] => some (.mE, 0 :: L, [0, 0])
  | .mC, L, [0] => some (.mC, 0 :: 0 :: L, [])
  | .mC, L, 0 :: 0 :: R => some (.mC, 1 :: 0 :: L, R)
  | .mC, L, 0 :: (r + 1) :: R => some (.mC, 0 :: 0 :: L, r :: R)
  | .mC, _, [1] => none
  | .mC, L, [1, 0] => some (.mC, 0 :: 1 :: 0 :: 0 :: L, [])
  | .mC, L, 1 :: 0 :: 0 :: R => some (.mC, 2 :: 0 :: 0 :: L, R)
  | .mC, L, 1 :: 0 :: (r + 1) :: R => some (.mC, 0 :: 1 :: 0 :: 0 :: L, r :: R)
  | .mC, _, 1 :: (_ + 1) :: _ => none
  | .mC, L, [2] => some (.mE, 0 :: L, [])
  | .mC, L, 2 :: k :: R => some (.mE, 0 :: L, (k + 2) :: R)
  | .mC, L, (k + 3) :: R => some (.mE, 0 :: L, 0 :: 0 :: k :: R)


def s₀ : SegState := (.mC, [0, 1], [])


def dfaOnes : ℕ → Fin 8 → Fin 8
  | 0, q => dfaStep q 1
  | m + 1, q => dfaStep (dfaOnes m q) 1



partial def loop (s : SegState) (i : Nat) (deadline lastRep : Nat) : IO Unit := do
  if i % 65536 == 0 then
    let now ← IO.monoMsNow
    if now ≥ deadline then
      IO.println s!"END {i} {(reprStr s).length}"
      return
    if now ≥ lastRep + 60000 then
      IO.println s!"PROG {i} {(reprStr s).length}"
      (← IO.getStdout).flush
      match stepMacro s.1 s.2.1 s.2.2 with
      | none => IO.println s!"HALT {i}"
      | some s' => loop s' (i+1) deadline now
      return
  match stepMacro s.1 s.2.1 s.2.2 with
  | none => IO.println s!"HALT {i} {(reprStr s).length}"
  | some s' => loop s' (i+1) deadline lastRep

def main (args : List String) : IO Unit := do
  let secs := (args.headD "60").toNat!
  let now ← IO.monoMsNow
  loop s₀ 0 (now + secs*1000) now
