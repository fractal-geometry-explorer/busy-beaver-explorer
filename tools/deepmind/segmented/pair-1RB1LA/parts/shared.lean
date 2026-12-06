
/-! ## Shared states and the successor map `next`

DeepMind's proof describes the machine by three modes on a state `(w, z)` (two binary counters) and
proves, by case analysis, that every valid state reaches another valid state or a halt. Its lemmas give
the next configuration only existentially. `next` below writes that case analysis out as a function;
each clause names the configuration that DeepMind's matching lemma reaches. Nothing here mentions a
machine, so both machines of the pair use the same `next`. -/

inductive SegMode where
  | mode0
  | mode1
  | mode2
deriving DecidableEq, Repr

abbrev SegState := SegMode × List Bool × List Bool

@[simp]
def evalSegCfg : SegMode → List Bool → List Bool → Cfg (Fin 2) (Fin 6)
  | .mode0, w, z => Conf w (rdata z)
  | .mode1, w, z => Conf w ([0] +> rdata z)
  | .mode2, w, z => Conf w ([0, 0] +> rdata z)

@[simp]
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

/-- DeepMind's `ValidSeg` (the three conditions of its invariant `Inv`). -/
def ValidSeg (s : SegState) : Prop :=
  true ∈ s.2.2 ∧
  s.2.1.length ≥ s.2.2.length + 1 ∧
  rem s.2.1 ≥ 2 ^ s.2.2.length

theorem vmk {m : SegMode} {w z : List Bool} (h1 : true ∈ z) (h2 : w.length ≥ z.length + 1)
    (h3 : rem w ≥ 2 ^ z.length) : ValidSeg (m, w, z) := by
  unfold ValidSeg; exact ⟨h1, h2, h3⟩

/-- `splitT z = (k, s)` when `z = false^k ++ true :: s` (the first `true` of `z`). -/
def splitT : List Bool → Nat × List Bool
  | [] => (0, [])
  | true :: s => (0, s)
  | false :: z => ((splitT z).1 + 1, (splitT z).2)

theorem splitT_eq (k : Nat) (s : List Bool) :
    splitT (List.replicate k false ++ (true :: s)) = (k, s) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, splitT, ih]

/-- `step_default_to_mode0`. -/
def nToMode0 (w : List Bool) : SegState := (.mode0, incB w, [true])

/-- `ones3_1100_step`. -/
def nOnes (K : Nat) (w2 s : List Bool) : SegState :=
  if K % 2 = 0 then
    if true ∈ s then (.mode2, List.replicate (3 * (K / 2)) true ++ (false :: w2), s)
    else nToMode0 (List.replicate (3 * (K / 2)) true ++ (false :: w2))
  else
    if true ∈ s then (.mode1, List.replicate (3 * (K / 2) + 2) false ++ (true :: w2), s)
    else nToMode0 (List.replicate (3 * (K / 2) + 2) false ++ (true :: w2))

/-- `step_one_rdata_true`. -/
def nOneT (w0 s' : List Bool) : SegState :=
  if true ∈ s' then (.mode2, false :: w0, s') else nToMode0 (false :: w0)

/-- `step_one_rdata_false`. -/
def nOneF (k0 : Nat) (w0 s' : List Bool) : SegState :=
  nOnes (k0 + 1) (iterInc (2 ^ (k0 + 2) - 2) w0) s'

/-- `mode1_step`. -/
def nMode1 (w z : List Bool) : SegState :=
  nOnes (splitT z).1 (iterInc (2 ^ ((splitT z).1 + 1) - 1) w) (splitT z).2

def nMode2Even (w0 : List Bool) : Nat → List Bool → SegState
  | 0, s' => nOneT w0 s'
  | k0 + 1, s' => nOneF k0 w0 s'

def nMode2Body (k : Nat) (wi z1 : List Bool) : SegState :=
  if k % 2 = 0 then
    nMode2Even (List.replicate (3 * (k / 2) + 1) false ++ (true :: wi)) (splitT z1).1 (splitT z1).2
  else (.mode0, List.replicate (3 * (k / 2 + 1)) false ++ (true :: wi), z1)

/-- `mode2_step`. -/
def nMode2 (w z : List Bool) : SegState :=
  nMode2Body (splitT z).1 (iterInc (2 ^ ((splitT z).1 + 1) - 1) w) (incB ((splitT z).2 ++ [false]))

def nMode0Body (L : Nat) : Nat × List Bool → Option SegState
  | (0, s') => some (nOneT (List.replicate L false) s')
  | (_ + 1, []) => none
  | (k0 + 1, b :: t) => some (nOneF k0 (List.replicate L false) (b :: t))

/-- `mode0_cryptid_step`; `none` is DeepMind's halting case `mode2_overflow_halts`. -/
def nMode0 (w z : List Bool) : Option SegState :=
  nMode0Body w.length (splitT (iterInc (rem w + 1)
    ((z ++ List.replicate (w.length - z.length) false) ++ [false])))

/-- The successor map shared by both machines. -/
def next : SegState → Option SegState
  | (.mode0, w, z) => nMode0 w z
  | (.mode1, w, z) => some (nMode1 w z)
  | (.mode2, w, z) => some (nMode2 w z)

/-- The first valid state (DeepMind's `init_inv_mode0`). -/
def s0 : SegState := (.mode0, [false, false], [true])

theorem valid_s0 : ValidSeg s0 := vmk (by decide) (by decide) (by decide)

