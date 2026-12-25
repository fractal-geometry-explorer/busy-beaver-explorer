import HaltIff

/-!
# 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC: a halt needs `E>0 1 1 1 0` first

By `halts_iff_crit` the machine halts if and only if the run reaches `E>0 1 0`: a single 1 between two 0s, in front of the
head.  `halts_needs_three`: before that the run must reach `E>0 1 1 1 0` (`Three`), a 0 in front of a block of exactly
three 1s.  This is the only step that leaves a single 1 between two 0s to the right of the head: from there
`A>` and `F>` turn the first two 1s into the left end of the block and a 0.  `Solid` is the invariant; it is kept by every
step from a configuration that is not `Three`.  Written by hand; kernel only.
-/

namespace H175438

open TM

/-- State E on a 0 in front of exactly three 1s. -/
def Three (c : Config) : Prop :=
  c.st = .E ∧ c.r 0 = false ∧ c.r 1 = true ∧ c.r 2 = true ∧ c.r 3 = true ∧ c.r 4 = false

/-- No single 1 between two 0s from cell `k` on (cell 0 is the head's). -/
def NoSingle (k : Nat) (r : Nat → Bool) : Prop :=
  ∀ i, k ≤ i → r i = false → r (i + 1) = true → r (i + 2) = true

/-- What holds, state by state, as long as no `Three` has occurred. -/
def Solid (c : Config) : Prop :=
  match c.st with
  | .A => NoSingle 1 c.r ∧ (c.r 0 = true → c.r 1 = true ∧ (c.r 2 = true → c.r 3 = true))
  | .B => NoSingle 0 c.r
  | .C => NoSingle 1 c.r ∧ (c.l 0 = true → (c.r 0 = false → c.r 1 = true) ∧ (c.r 0 = true → c.r 1 = true → c.r 2 = true))
  | .D => NoSingle 0 c.r
  | .E => NoSingle 0 c.r
  | .F => NoSingle 0 c.r ∧ c.l 0 = true ∧ (c.r 1 = true → c.r 2 = true)

theorem noSingle_tail {k : Nat} {r : Nat → Bool} (h : NoSingle (k + 1) r) : NoSingle k (tail r) :=
  fun i hi => h (i + 1) (by omega)

theorem noSingle_mono {k m : Nat} {r : Nat → Bool} (h : NoSingle k r) (hk : k ≤ m) : NoSingle m r :=
  fun i hi => h i (by omega)

/-- Two cells `a b` in front of what follows the head's old cell. -/
theorem noSingle_cons {a b : Bool} {r : Nat → Bool} (h : NoSingle 1 r) (hb : b = false → r 1 = true → r 2 = true) :
    NoSingle 1 (cons a (cons b (tail r))) := by
  intro i hi
  match i, hi with
  | 1, _ => simpa [cons, tail] using hb
  | j + 2, _ => simpa [cons, tail] using h (j + 1) (by omega)

theorem noSingle_zero {r : Nat → Bool} (h : NoSingle 1 r) (h0 : r 0 = false → r 1 = true → r 2 = true) : NoSingle 0 r := by
  intro i _
  match i with
  | 0 => exact h0
  | j + 1 => exact h (j + 1) (by omega)

theorem solid_init : Solid init :=
  ⟨fun i _ _ h => by simp [init, blankCfg, blank] at h, fun h => by simp [init, blankCfg, blank] at h⟩

/-- One step keeps `Solid`, unless the configuration is `Three`. -/
theorem solid_step (c c' : Config) (hs : Solid c) (hc : ¬ Three c) (h : step c = some c') : Solid c' := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases h0 : r 0 <;> simp only [Solid] at hs <;>
    simp [step, TM.step, trans, h0] at h <;> subst h <;> simp only [Solid]
  case A.false => exact noSingle_tail hs.1
  case A.true => exact ⟨noSingle_tail hs.1, by simp [cons], by simpa [tail] using (hs.2 h0).2⟩
  case B.false => exact ⟨noSingle_mono (noSingle_tail (noSingle_mono hs (by omega))) (by omega : 0 ≤ 1), by simp [cons]⟩
  case B.true => exact noSingle_tail (noSingle_mono hs (by omega))
  case C.false =>
    refine ⟨noSingle_cons hs.1 (by simp), fun _ => ⟨by simp [cons], ?_⟩⟩
    intro hl _
    exact (hs.2 (by simpa [cons] using hl)).1 h0
  case C.true =>
    refine ⟨noSingle_cons hs.1 (by simp), ?_⟩
    intro hl
    exact ⟨by simp [cons], (hs.2 (by simpa [cons] using hl)).2 h0⟩
  case D.false =>
    exact noSingle_zero (noSingle_cons (noSingle_mono hs (by omega)) (fun _ => hs 0 (by omega) h0)) (by simp [cons])
  case D.true => exact noSingle_tail (noSingle_mono hs (by omega))
  case E.false =>
    refine ⟨noSingle_tail (noSingle_mono hs (by omega)), fun h1 => ?_⟩
    have h1' : r 1 = true := h1
    have h2 : r 2 = true := hs 0 (by omega) h0 h1'
    refine ⟨h2, fun h3 => ?_⟩
    have h3' : r 3 = true := h3
    cases h4 : r 4 with
    | true => exact h4
    | false => exact absurd ⟨rfl, h0, h1', h2, h3', h4⟩ hc
  case E.true => exact noSingle_tail (noSingle_mono hs (by omega))
  case F.true =>
    exact ⟨noSingle_cons (noSingle_mono hs.1 (by omega)) (fun _ => hs.2.2), fun _ => ⟨by simp [cons, hs.2.1], by simp [cons]⟩⟩

/-- Along the run from blank tape: `Solid` holds, or a `Three` has occurred before. -/
theorem solid_or_three (n : Nat) : ∀ c, steps n init = some c →
    Solid c ∨ ∃ m c0, m < n ∧ steps m init = some c0 ∧ Three c0 := by
  induction n with
  | zero => intro c h; simp [steps, TM.steps] at h; subst h; exact Or.inl solid_init
  | succ n ih =>
    intro c h
    obtain ⟨c1, h1⟩ := steps_le trans (a := n) (b := 1) h
    have h' : TM.step trans c1 = some c := by rw [← steps_snoc n init c1 h1]; exact h
    rcases ih c1 h1 with hs | ⟨m, c0, hm, hx⟩
    · by_cases hc : Three c1
      · exact Or.inr ⟨n, c1, by omega, h1, hc⟩
      · exact Or.inl (solid_step c1 c hs hc h')
    · exact Or.inr ⟨m, c0, by omega, hx⟩

/-- If the machine halts from blank tape, the run reaches `E>0 1 1 1 0`, and later `E>0 1 0`. -/
theorem halts_needs_three (h : HaltsFromBlank) :
    ∃ m n c0 c, m < n ∧ steps m init = some c0 ∧ Three c0 ∧ steps n init = some c ∧ Crit c := by
  obtain ⟨n, c, hn, hc⟩ := halts_iff_crit.mp h
  rcases solid_or_three n c hn with hs | ⟨m, c0, hm, h0, h3⟩
  · exfalso
    obtain ⟨l, r, s⟩ := c
    obtain ⟨rfl, h0, h1, h2⟩ := hc
    have := hs 0 (by omega) h0 h1
    simp_all
  · exact ⟨m, n, c0, c, hm, h0, h3, hn, hc⟩

end H175438

#print axioms H175438.halts_needs_three
