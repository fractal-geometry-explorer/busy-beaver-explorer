import Start

/-!
# Kernel pieces for the run from blank tape in state B

`rl` writes a list of cells in runs of `110` and `100`: the configurations of the run, which have up to 12,000
cells, take a few hundred characters each.  `chunk` turns one kernel evaluation of the list simulator into
a statement about `steps`.
-/

namespace H112769

open TM

/-- The `n` binary digits of `b`, lowest first. -/
def dec : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, b => (b % 2 == 1) :: dec n (b / 2)

/-- Length and value (lowest cell first) of a list of cells in runs: `(0, n)` is `(110)^n`, `(1, n)` is `(100)^n`,
`(2, b)` is the one cell `b`. -/
def rlnv : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | (0, n) :: t => match rlnv t with
    | (L, v) => (3 * n + L, 3 * ((8 ^ n - 1) / 7) + 2 ^ (3 * n) * v)
  | (1, n) :: t => match rlnv t with
    | (L, v) => (3 * n + L, (8 ^ n - 1) / 7 + 2 ^ (3 * n) * v)
  | (_, b) :: t => match rlnv t with
    | (L, v) => (1 + L, b + 2 * v)

/-- The list of cells itself (decoded from the number, so that the kernel works on a plain list). -/
def rl (ts : List (Nat × Nat)) : List Bool := match rlnv ts with
  | (L, v) => dec L v

/-- A configuration given by two lists, as a configuration of the machine. -/
def lc (l r : List Bool) (q : St) : Cfg St := FCfg.toCfg (⟨l, r, q⟩ : FCfg St)

/-- One kernel run of the list simulator, read as a statement about `steps`. -/
theorem chunk {n : Nat} {l r l' r' : List Bool} {q q' : St}
    (h : (fsteps n (⟨l, r, q⟩ : FCfg St)).map (fun c => (trim c.l, trim c.r, c.st)) = some (l', r', q')) :
    steps n (lc l r q) = some (lc l' r' q') := by
  cases e : fsteps n (⟨l, r, q⟩ : FCfg St) with
  | none => rw [e] at h; cases h
  | some c =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hl, hr, hs⟩ := h
    have e' : TM.fsteps trans n (⟨l, r, q⟩ : FCfg St) = some c := e
    have h2 := FCfg.steps_eq trans n (⟨l, r, q⟩ : FCfg St)
    rw [e'] at h2
    simp only [lc]
    refine h2.trans ?_
    obtain ⟨cl, cr, cs⟩ := c
    simp only [Option.map_some, FCfg.toCfg] at hl hr hs ⊢
    rw [← app_trim cl, ← app_trim cr, hl, hr, hs]

/-- A clean phase of `k` sweeps, on list configurations. -/
theorem phase_lc (p x k y : Nat) (R : List Bool) :
    steps (pst p x k) (lc [] (lfront p (llv x (3 * k + y) R)) .C) =
      some (lc [] (lfront p (llv (x + 4 * k) y R)) .C) := by
  have h := phase p x k y (app R blank)
  simp only [lc, FCfg.toCfg, app_lfront, app_llv]
  simp only [cfg] at h
  exact h

/-- `phase_lc` with the step count and the two levels given as numbers. -/
theorem phase_lc' (p x k y Y X N : Nat) (R : List Bool) (hY : Y = 3 * k + y) (hX : X = x + 4 * k)
    (hN : N = pst p x k) :
    steps N (lc [] (lfront p (llv x Y R)) .C) = some (lc [] (lfront p (llv X y R)) .C) := by
  subst hY hX hN; exact phase_lc p x k y R

/-- Two runs one after the other, with the total given as a number. -/
theorem seq' {m n N : Nat} {c c' c'' : Cfg St} (h1 : steps m c = some c') (h2 : steps n c' = some c'')
    (hN : m + n = N) : steps N c = some c'' := hN ▸ steps_seq trans h1 h2

end H112769
