notation "ℕ" => Nat
instance : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
inductive SegMode where
  | BR
  | D0
  | CL
  | AL
  | C0
deriving DecidableEq,  Repr


def ones : ℕ → List (Fin 2)
  | 0 => []
  | n + 1 => 1 :: ones n


def sepLWord (b : ℕ) : List (Fin 2) :=
  1 :: 0 :: match b % 4 with
    | 0 => []
    | 1 => [0]
    | 2 => [0, 0]
    | _ => [0, 0, 0]


def lWord (a b : ℕ) : List (Fin 2) :=
  ones a ++ sepLWord b


def sepRWord (b : ℕ) : List (Fin 2) :=
  1 :: 0 :: match b % 2 with
    | 0 => []
    | _ => [0]


def rWord : ℕ → ℕ → List (Fin 2)
  | 0, _ => [1, 0, 0]
  | 1, _ => [1, 1, 0, 0]
  | d + 2, b => 1 :: 1 :: (ones d ++ sepRWord b)


abbrev SegState := SegMode × List (ℕ × ℕ) × List (ℕ × ℕ)


def modeOf (s : SegState) : SegMode := s.1


def topOnes : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, _) :: _ => a + 1


def sepZeroL (b : ℕ) : List (Fin 2) :=
  0 :: match b % 4 with
    | 0 => []
    | 1 => [0]
    | 2 => [0, 0]
    | _ => [0, 0, 0]


def restWordsL : List (ℕ × ℕ) → List (List (Fin 2))
  | [] => []
  | (_, b) :: Lt => sepZeroL b :: Lt.map (fun p => lWord p.1 p.2)


def badPat : List (Fin 2) := [0, 0, 0, 1]


def bumpHeadL : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 1)]
  | (a, b) :: L => (a + 1, b) :: L


def bumpHeadLN : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, L => bumpHeadL L
  | d + 1, L => bumpHeadLN d (bumpHeadL L)


def decSepL (r : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if r = 0 then bumpHeadL L else (0, r - 1) :: L


def bumpHeadR : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 1)]
  | (0, _) :: R => (1, 1) :: R
  | (1, _) :: R => (2, 1) :: R
  | (d + 2, b) :: R => (d + 3, b) :: R


def badPatL : List (Fin 2) := [0, 0, 0, 0, 0, 1]


def stepMacro : SegMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Option SegState
  | .BR, [], _ => none
  | .BR, L, [] => some (.AL, bumpHeadL L, [])
  | .BR, _, (0, _) :: _ => none
  | .BR, L, (1, _) :: R' => some (.AL, (2, 0) :: L, R')
  | .BR, L, (2, b) :: R' =>
      if b % 2 = 0 then some (.BR, (1, 0) :: bumpHeadL L, R')
      else some (.BR, bumpHeadL L, (1, 1) :: R')
  | .BR, L, (d + 3, b) :: R' => some (.BR, bumpHeadLN d L, (2, b) :: R')
  | .D0, _, [] => none
  | .D0, _, [(0, _)] => none
  | .D0, _, (0, _) :: (0, _) :: _ => none
  | .D0, L, (0, _) :: (1, _) :: R'' =>
      some (.D0, (0, 2) :: L, bumpHeadR (bumpHeadR (bumpHeadR R'')))
  | .D0, L, (0, _) :: (2, b₂) :: R'' =>
      if b₂ % 2 = 0 then some (.BR, (1, 0) :: (0, 3) :: L, R'')
      else some (.BR, (0, 3) :: L, (1, 1) :: R'')
  | .D0, L, (0, _) :: (d₂ + 3, b₂) :: R'' =>
      some (.BR, (0, 3) :: L, (d₂ + 2, b₂) :: R'')
  | .D0, _, (1, _) :: _ => none
  | .D0, L, (2, b) :: R' =>
      if b % 2 = 0 then some (.BR, (1, 2) :: L, R')
      else some (.AL, (2, 2) :: L, R')
  | .D0, L, (3, b) :: R' =>
      if b % 2 = 0 then some (.BR, (1, 0) :: (0, 1) :: L, R')
      else some (.BR, (0, 1) :: L, (1, 1) :: R')
  | .D0, L, (d + 4, b) :: R' => some (.BR, (0, 1) :: L, (d + 2, b) :: R')
  | .CL, [], _ => none
  | .CL, (0, b) :: L', R => some (.BR, decSepL (b % 4) L', bumpHeadR R)
  | .CL, (a + 1, b) :: L', R => some (.AL, (a, b) :: L', bumpHeadR R)
  | .AL, [], _ => none
  | .AL, (0, b) :: L', R =>
      if b % 4 = 0 then some (.C0, L', bumpHeadR R)
      else some (.D0, decSepL (b % 4 - 1) L', bumpHeadR R)
  | .AL, (a + 1, b) :: L', R => some (.CL, (a, b) :: L', bumpHeadR R)
  | .C0, [], R => some (.D0, [(0, 1)], R)
  | .C0, [(0, b)], R =>
      if b % 4 = 0 then some (.BR, [(1, 0), (0, 1)], R)
      else some (.BR, (1, 0) :: decSepL (b % 4 - 1) [], R)
  | .C0, (0, b) :: (0, b') :: L'', R =>
      if b % 4 = 0 then
        if b' % 4 = 0 then some (.C0, L'', (2, 0) :: R)
        else some (.D0, decSepL (b' % 4 - 1) L'', (2, 0) :: R)
      else some (.BR, (1, 0) :: decSepL (b % 4 - 1) ((0, b') :: L''), R)
  | .C0, (0, b) :: (a' + 1, b') :: L'', R =>
      if b % 4 = 0 then some (.CL, (a', b') :: L'', (2, 0) :: R)
      else some (.BR, (1, 0) :: decSepL (b % 4 - 1) ((a' + 1, b') :: L''), R)
  | .C0, (1, b) :: L', R =>
      if b % 4 = 0 then some (.C0, L', (0, 1) :: R)
      else some (.D0, decSepL (b % 4 - 1) L', (0, 1) :: R)
  | .C0, (a + 2, b) :: L', R => some (.CL, (a, b) :: L', (0, 1) :: R)


def s₀ : SegState := (.BR, [(0, 1)], [])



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
