notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | mA
  | mD
deriving DecidableEq,  Repr



def oWord : ℕ → List (Fin 2)
  | 0 => [1]
  | m + 1 => 1 :: oWord m



def rWord : ℕ → List (Fin 2)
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


def dfaR : List ℕ → Fin 8
  | [] => 0
  | n :: R => dfaWord (rWord n) (dfaR R)



def validState : SegMode → Fin 8 → Bool
  | .mD, 2 | .mD, 3 | .mD, 6 => true
  | .mD, _ => false
  | .mA, 7 => false
  | .mA, _ => true



def badPat : List (Fin 2) := [0, 1, 0, 1, 0, 0, 1, 1]


def encLen : List ℕ → ℕ
  | [] => 0
  | n :: R => (rWord n).length + encLen R


def stepMacro : SegMode → List ℕ → List ℕ → Option SegState
  | .mA, L, [] => some (.mD, L, [2])
  | .mA, [], (m + 1) :: R => some (.mA, [], R)
  | .mA, k :: L, (m + 1) :: R => some (.mA, (m + k + 1) :: L, R)
  | .mA, L, [0] => some (.mD, L, [2])
  | .mA, L, 0 :: 0 :: R => some (.mD, L, 2 :: R)
  | .mA, L, 0 :: 1 :: R => some (.mA, 0 :: 0 :: L, R)
  | .mA, L, 0 :: (m + 2) :: R => some (.mA, 0 :: 0 :: L, (m + 1) :: R)
  | .mD, [], R => some (.mA, [0, 0], 0 :: R)
  | .mD, [0], R => some (.mD, [], 0 :: 0 :: R)
  | .mD, 0 :: 0 :: L, R => some (.mD, L, 1 :: 0 :: R)
  | .mD, 0 :: (r + 1) :: L, R => some (.mD, r :: L, 0 :: 0 :: R)
  | .mD, [1], _ => none
  | .mD, [1, 0], R => some (.mD, [], 0 :: 1 :: 0 :: 0 :: R)
  | .mD, 1 :: 0 :: 0 :: L, R => some (.mD, L, 2 :: 0 :: 0 :: R)
  | .mD, 1 :: 0 :: (r + 1) :: L, R => some (.mD, r :: L, 0 :: 1 :: 0 :: 0 :: R)
  | .mD, 1 :: (_ + 1) :: _, _ => none
  | .mD, [2], R => some (.mA, [], 0 :: R)
  | .mD, 2 :: k :: L, R => some (.mA, (k + 2) :: L, 0 :: R)
  | .mD, (k + 3) :: L, R => some (.mA, 0 :: 0 :: k :: L, 0 :: R)


def s₀ : SegState := (.mD, [], [2])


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
