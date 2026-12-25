import Fast
import SafetyCheck

/-!
# A regular list is safe until the next reset

A reset is a frame `.a L p []` with `p` odd and at least 7: state A reads a 0, and nothing but `p` ones is right of it.
The list `L` is regular (`Reg`) if its nonzero gaps are 3 mod 4 with multiples of 4 gaps 0 between them, before the first
and after the last; one more gap 0 is allowed at the far left end.

* `safe`: from a reset with a regular list the machine cannot halt before it passes the next reset.
* `regular_can_halt`: it can halt after the next reset; an example is the single gap 7 with 7 ones.
* `halt_needs_irregular`: if the machine halts from blank tape, it first passes a reset whose list is not regular,
  more than 2^83 steps after the start.

The proof is a closed tape language: the set of `SafetyCheck.lean` contains the resets with a regular list, and a step
from it stays in it, or leads to the next reset, or to a frame `.a (g + 6 :: L) 3 []`, from which the machine runs for
ever (`loop_not_halts`).

Hand-written.
-/

namespace H5088

open TM Cert

/-! ## What the automaton states stand for -/

theorem nxR0 : nx tR 0 false = 0 := by decide +kernel
theorem nxL0 : nx tL 0 false = 0 := by decide +kernel

theorem Rd.ltR {t : Tape} {s : Nat} (h : Rd tR t s) : s < nR := by
  induction h with
  | blank => decide
  | cons x _ ih =>
    have := allEdges_spec rights ih x
    simp only [rightOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1

theorem Rd.ltL {t : Tape} {s : Nat} (h : Rd tL t s) : s < nL := by
  induction h with
  | blank => decide
  | cons x _ ih =>
    have := allEdges_spec lefts ih x
    simp only [leftOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1

theorem onesCls_succ (p : Nat) : onesCls (onesCls p + 1) = onesCls (p + 1) := by
  unfold onesCls
  split <;> split <;> (try split) <;> omega

theorem onesCls_ne (p : Nat) : onesCls p ≠ 9 := by
  unfold onesCls
  split <;> omega

/-- A right state with a class of ones is reached only by tapes of ones, of that class. -/
theorem rd_ones {t : Tape} {s : Nat} (h : Rd tR t s) :
    (s = 0 → t = blank) ∧ (nib onesR s ≠ 9 → ∃ p, t = rep p [true] blank ∧ nib onesR s = onesCls p) := by
  induction h with
  | blank => exact ⟨fun _ => rfl, fun _ => ⟨0, rfl, by decide +kernel⟩⟩
  | @cons t s x h ih =>
    have := allEdges_spec rights h.ltR x
    simp only [rightOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    have h1 := this.1.1.2
    have h0 : nib onesR 0 = 0 := by decide +kernel
    have key : nib onesR (nx tR s x) ≠ 9 → ∃ p, cons x t = rep p [true] blank ∧ nib onesR (nx tR s x) = onesCls p := by
      intro hn
      rcases h1 with h1 | h1
      · exact absurd h1 hn
      · cases x with
        | true =>
          simp only [ite_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h1
          obtain ⟨p, hp, hc⟩ := ih.2 h1.1
          exact ⟨p + 1, by rw [hp]; rfl, by rw [h1.2, hc, onesCls_succ]⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at h1
          refine ⟨0, ?_, by rw [h1.2]; exact h0⟩
          rw [ih.1 h1.1]; exact cons_false_blank
    refine ⟨fun hs => ?_, key⟩
    obtain ⟨p, hp, hc⟩ := key (by rw [hs, h0]; decide)
    rw [hs, h0] at hc
    have : p = 0 := by unfold onesCls at hc; split at hc <;> omega
    rw [hp, this]; rfl

/-- The right tape of a reset, or of a frame `.a L 3 []`. -/
theorem rd_goal {t : Tape} {r : Nat} (h : Rd tR t r) :
    (resets.testBit r = true → ∃ p, 7 ≤ p ∧ p % 2 = 1 ∧ t = cons false (rep p [true] blank)) ∧
    (threes.testBit r = true → t = cons false (rep 3 [true] blank)) := by
  cases h with
  | blank =>
    exact ⟨fun h => absurd h (by decide +kernel), fun h => absurd h (by decide +kernel)⟩
  | @cons t s x h =>
    have := allEdges_spec rights h.ltR x
    simp only [rightOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at this
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · rcases this.1.2 with h1 | ⟨hx, h1⟩
      · rw [hr] at h1; cases h1
      · obtain ⟨p, hp, hc⟩ := (rd_ones h).2 (by rw [h1]; decide)
        rw [h1] at hc
        refine ⟨p, ?_, ?_, by rw [hx, hp]⟩ <;> (unfold onesCls at hc; split at hc <;> omega)
    · rcases this.2 with h1 | ⟨hx, h1⟩
      · rw [hr] at h1; cases h1
      · obtain ⟨p, hp, hc⟩ := (rd_ones h).2 (by rw [h1]; decide)
        rw [h1] at hc
        have : p = 3 := by unfold onesCls at hc; split at hc <;> omega
        rw [hx, hp, this]

/-- Every left tape is a list of gaps, and `gapL` bounds the nearest one. -/
theorem rd_gaps {t : Tape} {s : Nat} (h : Rd tL t s) :
    (s = 0 ∧ t = blank) ∨ (s ≠ 0 ∧ ∃ g L, t = ltape (g :: L) ∧ nib gapL s ≤ g) := by
  induction h with
  | blank => exact Or.inl ⟨rfl, rfl⟩
  | @cons t s x h ih =>
    have := allEdges_spec lefts h.ltL x
    simp only [leftOk, Bool.and_eq_true] at this
    have h1 := this.2
    cases x with
    | true =>
      simp only [ite_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h1
      right
      refine ⟨h1.1, 0, ?_⟩
      rcases ih with ⟨_, ht⟩ | ⟨_, g, L, ht, _⟩
      · exact ⟨[], by rw [ht]; rfl, by omega⟩
      · exact ⟨g :: L, by rw [ht]; rfl, by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
        decide_eq_true_eq] at h1
      rcases ih with ⟨hs, ht⟩ | ⟨hs, g, L, ht, hg⟩
      · left
        rcases h1 with h1 | h1
        · exact ⟨h1.2, by rw [ht]; exact cons_false_blank⟩
        · exact absurd hs h1.1.1
      · right
        rcases h1 with h1 | h1
        · exact absurd h1.1 hs
        · exact ⟨h1.1.2, g + 1, L, by rw [ht]; rfl, by omega⟩

theorem loops_gap : allBelow nL (fun l => !loops.testBit l || (l != 0 && decide (6 ≤ nib gapL l))) = true := by
  decide +kernel

/-! ## The endless loop -/

theorem loop_run (g : Nat) (L : List Nat) :
    ∃ t, 1 ≤ t ∧ steps t (Fr.a ((g + 6) :: L) 3 []).cfg = some (Fr.a (6 :: 0 :: (g + 2) :: L) 3 []).cfg := by
  obtain ⟨t, h⟩ : ∃ t, run 10 (Fr.a ((g + 6) :: L) 3 []) = some (Fr.a (6 :: 0 :: (g + 2) :: L) 3 [], t) := ⟨_, rfl⟩
  have := run_sound 10 h
  exact ⟨t, by omega, this.2⟩

theorem loop_far : ∀ (n g : Nat) (L : List Nat), ∃ m, n ≤ m ∧ ∃ c, steps m (Fr.a ((g + 6) :: L) 3 []).cfg = some c
  | 0, _, _ => ⟨0, Nat.le_refl 0, _, rfl⟩
  | n + 1, g, L => by
    obtain ⟨t, ht, h1⟩ := loop_run g L
    obtain ⟨m, hm, c, h2⟩ := loop_far n 0 (0 :: (g + 2) :: L)
    exact ⟨t + m, by omega, c, steps_seq trans h1 h2⟩

/-- A gap of at least 6 next to the head with three ones after it: the machine never halts. -/
theorem loop_not_halts (g : Nat) (L : List Nat) : ¬ TM.Halts trans (Fr.a ((g + 6) :: L) 3 []).cfg :=
  not_halts_of_forall trans (forall_of_unbounded trans (fun m => ∃ c, steps m (Fr.a ((g + 6) :: L) 3 []).cfg = some c)
    (fun n => loop_far n g L) (fun _ h => h))

/-! ## The set is closed -/

/-- The configurations the set stands for. -/
def Inv (c : Config) : Prop := ∃ l r, isLive c.st l r = true ∧ Rd tL c.l l ∧ Rd tR c.r r

/-- A reset. -/
def IsReset (c : Config) : Prop := ∃ L p, 7 ≤ p ∧ p % 2 = 1 ∧ c = (Fr.a L p []).cfg

theorem land {q : St} {l r : Nat} {L R : Tape} (h : (isLive q l r || isGoal q l r) = true) (hl : Rd tL L l)
    (hr : Rd tR R r) : Inv ⟨L, R, q⟩ ∨ IsReset ⟨L, R, q⟩ ∨ ¬ TM.Halts trans ⟨L, R, q⟩ := by
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl ⟨l, r, h, hl, hr⟩
  right
  simp only [isGoal, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, h | ⟨h3, hL⟩⟩ := h
  · left
    obtain ⟨p, h7, h2, hp⟩ := (rd_goal hr).1 h
    rcases rd_gaps hl with ⟨_, ht⟩ | ⟨_, g, L', ht, _⟩
    · exact ⟨[], p, h7, h2, by rw [hp, ht]; rfl⟩
    · exact ⟨g :: L', p, h7, h2, by rw [hp, ht]; rfl⟩
  · right
    have h6 := allBelow_spec loops_gap l hl.ltL
    rw [hL] at h6
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h6
    rcases rd_gaps hl with ⟨h0, _⟩ | ⟨_, g, L', ht, hg⟩
    · exact absurd h0 h6.1
    · have := loop_not_halts (g - 6) L'
      rw [show g - 6 + 6 = g by omega] at this
      rw [(rd_goal hr).2 h3, ht]
      exact this

theorem row_bit {q : St} {l r : Nat} (hl : l < nL) :
    ((live >>> ((stNum q * nR + r) * nL)) % 2 ^ nL).testBit l = isLive q l r := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hl, isLive]

/-- No halt in the set, and every step stays in it, or reaches a reset or the endless loop. -/
theorem inv_step {c : Config} (h : Inv c) :
    ∃ c', step c = some c' ∧ (Inv c' ∨ IsReset c' ∨ ¬ TM.Halts trans c') := by
  obtain ⟨L, R, q⟩ := c
  obtain ⟨l, r, hm, hl, hr⟩ := h
  simp only at hm hl hr
  obtain ⟨r', hr', hR⟩ := hr.pop nxR0
  have h1 := allEdges_spec (rows q) hR.ltR (R 0)
  have hb := row_bit (q := q) (r := r) hl.ltL
  rw [hm] at hb
  unfold rowOk at h1
  rw [hr'] at h1
  generalize (live >>> ((stNum q * nR + r) * nL)) % 2 ^ nL = row at h1 hb
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with h0 | h1
  · rw [h0] at hb; simp at hb
  show ∃ c', TM.step trans _ = some c' ∧ _
  unfold TM.step
  simp only
  cases ht : trans q (R 0) with
  | none => rw [ht] at h1; cases h1
  | some t =>
    obtain ⟨w, d, q'⟩ := t
    rw [ht] at h1
    cases d with
    | R =>
      have h2 := allBelow_spec h1 l hl.ltL
      simp only [hb, Bool.not_true, Bool.false_or] at h2
      exact ⟨_, rfl, land h2 (.cons w hl) hR⟩
    | L =>
      obtain ⟨l', hl', hL⟩ := hl.pop nxL0
      have h2 := allEdges_spec h1 hL.ltL (L 0)
      simp only [hl', hb, Bool.not_true, Bool.false_or] at h2
      exact ⟨_, rfl, land h2 hL (.cons (L 0) (.cons w hR))⟩

theorem inv_safe : ∀ (n : Nat) {c c' : Config}, Inv c → steps n c = some c' → step c' = none →
    ∃ m d, 0 < m ∧ m ≤ n ∧ steps m c = some d ∧ IsReset d
  | 0, c, c', h, hn, hs => by
    obtain ⟨d, hd, _⟩ := inv_step h
    cases hn
    rw [hs] at hd; cases hd
  | n + 1, c, c', h, hn, hs => by
    obtain ⟨d, hd, h1⟩ := inv_step h
    have hn' : steps n d = some c' := by rw [← hn]; exact (steps_succ_of_step trans n hd).symm
    rcases h1 with h1 | h1 | h1
    · obtain ⟨m, e, hm, hmn, he, hr⟩ := inv_safe n h1 hn' hs
      exact ⟨m + 1, e, by omega, by omega, by rw [← he]; exact steps_succ_of_step trans m hd, hr⟩
    · exact ⟨1, d, by omega, by omega, steps_succ_of_step trans 0 hd, h1⟩
    · exact absurd ⟨n, c', hn', hs⟩ h1

/-! ## Regular lists -/

/-- The regular lists of gaps, nearest first. -/
inductive Reg : List Nat → Prop
  /-- the far left end -/
  | nil : Reg []
  /-- the far left end with one more gap 0 -/
  | bit : Reg [0]
  | zeros {L : List Nat} : Reg L → Reg (0 :: 0 :: 0 :: 0 :: L)
  | gap {L : List Nat} (d : Nat) : Reg L → Reg ((4 * d + 3) :: L)

theorem regOk_spec {s : Nat} (hs : s < nL) : regOk s = true := allBelow_spec regOks s hs

theorem reg_gap {t : Tape} {s : Nat} (h : Rd tL t s) (hs : regs.testBit s = true) :
    ∀ d, ∃ s', Rd tL (rep (4 * d + 3) [false] (cons true t)) s' ∧ regs3.testBit s' = true
  | 0 => by
    have h1 := regOk_spec h.ltL
    simp only [regOk, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    exact ⟨_, .cons false (.cons false (.cons false (.cons true h))), h1.1.1.1.1.1.2⟩
  | d + 1 => by
    obtain ⟨s', h', hs'⟩ := reg_gap h hs d
    have h1 := regOk_spec h'.ltL
    simp only [regOk, hs', Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    exact ⟨_, .cons false (.cons false (.cons false (.cons false h'))), h1.2.1⟩

theorem Reg.rd {L : List Nat} (h : Reg L) : ∃ s, Rd tL (ltape L) s ∧ regs.testBit s = true := by
  induction h with
  | nil => exact ⟨0, .blank, by decide +kernel⟩
  | bit => exact ⟨_, .cons true .blank, by decide +kernel⟩
  | zeros _ ih =>
    obtain ⟨s, h, hs⟩ := ih
    have h1 := regOk_spec h.ltL
    simp only [regOk, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    exact ⟨_, .cons true (.cons true (.cons true (.cons true h))), h1.1.1.1.1.1.1⟩
  | gap d _ ih =>
    obtain ⟨s, h, hs⟩ := ih
    obtain ⟨s', h', hs'⟩ := reg_gap h hs d
    have h1 := regOk_spec h'.ltL
    simp only [regOk, hs', Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    exact ⟨s', h', h1.2.2⟩

theorem rd_ev : ∀ p, Rd tR (rep p [true] blank) (ev p)
  | 0 => .blank
  | p + 1 => .cons true (rd_ev p)

theorem ev_odd : ∀ d, ev (2 * d + 7) = ev 7 ∨ ev (2 * d + 7) = ev 9 ∨ ev (2 * d + 7) = ev 11 ∨ ev (2 * d + 7) = ev 13
  | 0 => Or.inl rfl
  | d + 1 => by
    have e : ev (2 * (d + 1) + 7) = nx tR (nx tR (ev (2 * d + 7)) true) true := rfl
    have h15 : nx tR (nx tR (ev 13) true) true = ev 11 := by decide +kernel
    rw [e]
    rcases ev_odd d with h | h | h | h <;> rw [h]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl h15))

theorem Reg.inv {L : List Nat} (h : Reg L) {p : Nat} (h7 : 7 ≤ p) (h2 : p % 2 = 1) : Inv (Fr.a L p []).cfg := by
  obtain ⟨s, hl, hs⟩ := h.rd
  have h1 := regOk_spec hl.ltL
  simp only [regOk, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  refine ⟨s, _, ?_, hl, .cons false (rd_ev p)⟩
  show isLive .A s (nx tR (ev p) false) = true
  rcases ev_odd ((p - 7) / 2) with h | h | h | h <;> rw [show 2 * ((p - 7) / 2) + 7 = p by omega] at h <;> rw [h]
  · exact h1.1.1.1.1.2
  · exact h1.1.1.1.2
  · exact h1.1.1.2
  · exact h1.1.2

/-- **Regular lists are safe.**  If the machine halts `n` steps after a reset with a regular list, it passes another
reset on the way. -/
theorem safe {L : List Nat} (hL : Reg L) {p : Nat} (h7 : 7 ≤ p) (h2 : p % 2 = 1) {n : Nat} {c : Config}
    (hn : steps n (Fr.a L p []).cfg = some c) (hs : step c = none) :
    ∃ m L' p', 0 < m ∧ m ≤ n ∧ 7 ≤ p' ∧ p' % 2 = 1 ∧ steps m (Fr.a L p []).cfg = some (Fr.a L' p' []).cfg := by
  obtain ⟨m, d, h0, hm, hd, L', p', h7', h2', rfl⟩ := inv_safe n (hL.inv h7 h2) hn hs
  exact ⟨m, L', p', h0, hm, h7', h2', hd⟩

theorem steps_from : ∀ (a : Nat) {b : Nat} {c d : Config}, steps a c = some d → steps (a + b) c = steps b d
  | 0, b, c, d, h => by cases h; rw [Nat.zero_add]
  | a + 1, b, c, d, h => by
    cases hs : step c with
    | none =>
      have : steps (a + 1) c = none := by show TM.steps trans (a + 1) c = none; simp [TM.steps, show TM.step trans c = none from hs]
      rw [this] at h; cases h
    | some e =>
      have h1 : steps (a + 1) c = steps a e := steps_succ_of_step trans a hs
      have h2 : steps (a + b + 1) c = steps (a + b) e := steps_succ_of_step trans (a + b) hs
      rw [show a + 1 + b = a + b + 1 by omega, h2]
      exact steps_from a (by rw [← h1]; exact h)

/-- A halt after a reset with a regular list needs a later reset whose list is not regular. -/
theorem irregular_of_halt : ∀ (n : Nat) {L : List Nat} {p : Nat} {c : Config}, Reg L → 7 ≤ p → p % 2 = 1 →
    steps n (Fr.a L p []).cfg = some c → step c = none →
    ∃ m L' p', 0 < m ∧ m ≤ n ∧ 7 ≤ p' ∧ p' % 2 = 1 ∧ steps m (Fr.a L p []).cfg = some (Fr.a L' p' []).cfg ∧ ¬ Reg L' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L p c hL h7 h2 hn hs
    obtain ⟨m, L', p', h0, hm, h7', h2', hd⟩ := safe hL h7 h2 hn hs
    by_cases hr : Reg L'
    · have hn' : steps (n - m) (Fr.a L' p' []).cfg = some c := by
        rw [← steps_from m hd, show m + (n - m) = n by omega]; exact hn
      obtain ⟨m', L'', p'', g0, gm, g7, g2, gd, gr⟩ := ih (n - m) (by omega) hr h7' h2' hn' hs
      exact ⟨m + m', L'', p'', by omega, by omega, g7, g2, steps_seq trans hd gd, gr⟩
    · exact ⟨m, L', p', h0, hm, h7', h2', hd, hr⟩

/-- `safe` cannot be extended to the reset after the next one: from the reset with the single gap 7 and 7 ones the
machine halts. -/
theorem regular_can_halt : Reg [7] ∧ TM.Halts trans (Fr.a [7] 7 []).cfg :=
  ⟨.gap 1 .nil, run_none 200 (by decide +kernel)⟩

/-! ## The run from blank tape -/

/-- The test for `Reg`. -/
def regB : List Nat → Bool
  | [] => true
  | [0] => true
  | 0 :: 0 :: 0 :: 0 :: L => regB L
  | g :: L => g % 4 == 3 && regB L

theorem reg_of_regB (L : List Nat) (h : regB L = true) : Reg L := by
  induction L using regB.induct with
  | case1 => exact .nil
  | case2 => exact .bit
  | case3 L ih => exact .zeros (ih (by simpa only [regB] using h))
  | case4 g L h1 h2 ih =>
    rw [regB] at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have := Reg.gap (g / 4) (ih h.2)
      rwa [show 4 * (g / 4) + 3 = g by omega] at this
    · exact h1
    · exact h2

/-- The frame after `k` moves of the simulator, and a number of steps that is at most the true one. -/
def goFr : Nat → Fr → Nat → Option (Fr × Nat)
  | 0, f, t => some (f, t)
  | k + 1, f, t =>
    match jump f with
    | some (g, n) => goFr k g (t + n)
    | none =>
      match mstep f with
      | some (g, n) => goFr k g (t + (n + 1))
      | none => none

theorem goFr_sound : ∀ (k : Nat) {f g : Fr} {t t' : Nat}, goFr k f t = some (g, t') → ∃ n, t' = t + n ∧ Reach n f g
  | 0, f, g, t, t', h => by cases h; exact ⟨0, rfl, .refl f⟩
  | k + 1, f, g, t, t', h => by
    unfold goFr at h
    split at h
    · rename_i g' n hj
      obtain ⟨n', h1, h2⟩ := goFr_sound k h
      exact ⟨n + n', by omega, (jump_sound hj).trans h2⟩
    · split at h
      · rename_i g' n hs
        obtain ⟨n', h1, h2⟩ := goFr_sound k h
        exact ⟨n + 1 + n', by omega, Reach.trans ⟨n + 1, Nat.le_refl _, mstep_sound hs⟩ h2⟩
      · cases h

/-- After `k` moves the simulator is at a reset with a regular list, at least `T` steps after the start. -/
def regularAt (k T : Nat) : Bool :=
  match goFr k f0 0 with
  | some (.a L p [], t) => decide (T ≤ t) && decide (7 ≤ p) && p % 2 == 1 && regB L
  | _ => false

theorem irregular_after {k T : Nat} (hk : regularAt k T = true) (h : HaltsFromBlank) :
    ∃ n L p, T < n ∧ 7 ≤ p ∧ p % 2 = 1 ∧ steps n init = some (Fr.a L p []).cfg ∧ ¬ Reg L := by
  obtain ⟨n, c, hn, hs⟩ := h
  unfold regularAt at hk
  split at hk
  · rename_i L₀ p₀ t hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
    obtain ⟨⟨⟨hT, h7⟩, h2⟩, hL⟩ := hk
    obtain ⟨n₀, e₀, t₀, ht, h0⟩ := goFr_sound k hg
    rw [f0_cfg] at h0
    have hlt : t₀ ≤ n := by
      refine Nat.le_of_not_lt fun hlt => ?_
      have h1 := steps_from n (b := t₀ - n) hn
      rw [show n + (t₀ - n) = t₀ by omega, h0, show t₀ - n = (t₀ - n - 1) + 1 by omega] at h1
      simp [TM.steps, show TM.step trans c = none from hs] at h1
    have hn' : steps (n - t₀) (Fr.a L₀ p₀ []).cfg = some c := by
      rw [← steps_from t₀ h0, show t₀ + (n - t₀) = n by omega]; exact hn
    obtain ⟨m, L, p, hm, _, h7, h2, hd, hr⟩ := irregular_of_halt _ (reg_of_regB _ hL) h7 h2 hn' hs
    exact ⟨t₀ + m, L, p, by omega, h7, h2, steps_seq trans h0 hd, hr⟩
  · cases hk

/-- **A halt needs an irregular reset.**  If the machine halts from blank tape, it first passes a reset whose list of
gaps is not regular, more than `2^83` steps after the start (the simulator is at a regular reset after 13,917 moves). -/
theorem halt_needs_irregular (h : HaltsFromBlank) :
    ∃ n L p, 2 ^ 83 < n ∧ 7 ≤ p ∧ p % 2 = 1 ∧ steps n init = some (Fr.a L p []).cfg ∧ ¬ Reg L :=
  irregular_after (k := 13917) (by decide +kernel) h

/-- The same from a later regular reset, by compiled code. -/
theorem halt_needs_irregular_native (h : HaltsFromBlank) :
    ∃ n L p, 2 ^ 455 < n ∧ 7 ≤ p ∧ p % 2 = 1 ∧ steps n init = some (Fr.a L p []).cfg ∧ ¬ Reg L :=
  irregular_after (k := 256438) (by native_decide) h

end H5088
