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

The proof is a closed tape language: the set `certReset` of `SafetyCheck.lean` contains the resets with a regular list, and a step
from it stays in it, or leads to the next reset, or to a frame `.a (g + 6 :: L) 3 []`, from which the machine runs for
ever (`loop_not_halts`).  The lemmas up to `Inv.safe` hold for every checked certificate; `Digits.lean` uses them again.

Hand-written.
-/

namespace H5088

open TM Cert

variable {C : Cert}

/-! ## What the automaton states stand for -/

theorem nxR0 (hC : C.check = true) : nx C.tR 0 false = 0 := by
  have := zero hC
  simp only [zeroOk, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.1.1.1.1.1.1.2

theorem nxL0 (hC : C.check = true) : nx C.tL 0 false = 0 := by
  have := zero hC
  simp only [zeroOk, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.1.1.1.1.1.1.1

theorem ones0 (hC : C.check = true) : nib C.onesR 0 = 0 := by
  have := zero hC
  simp only [zeroOk, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.1.1.1.1.1.2

theorem tag0 (hC : C.check = true) : nib C.tagL 0 = 0 := by
  have := zero hC
  simp only [zeroOk, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.1.1.1.1.2

theorem Rd.ltR (hC : C.check = true) {t : Tape} {s : Nat} (h : Rd C.tR t s) : s < C.nR := by
  induction h with
  | blank =>
    have := zero hC
    simp only [zeroOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1.2
  | cons x _ ih =>
    have := allEdges_spec (rights hC) ih x
    simp only [rightOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1

theorem Rd.ltL (hC : C.check = true) {t : Tape} {s : Nat} (h : Rd C.tL t s) : s < C.nL := by
  induction h with
  | blank =>
    have := zero hC
    simp only [zeroOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1.1.2
  | cons x _ ih =>
    have := allEdges_spec (lefts hC) ih x
    simp only [leftOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1

theorem onesCls_succ (p : Nat) : onesCls (onesCls p + 1) = onesCls (p + 1) := by
  unfold onesCls
  split <;> split <;> (try split) <;> omega

theorem onesCls_ne (p : Nat) : onesCls p ≠ 9 := by
  unfold onesCls
  split <;> omega

/-- A right state with a class of ones is reached only by tapes of ones, of that class. -/
theorem rd_ones (hC : C.check = true) {t : Tape} {s : Nat} (h : Rd C.tR t s) :
    (s = 0 → t = blank) ∧ (nib C.onesR s ≠ 9 → ∃ p, t = rep p [true] blank ∧ nib C.onesR s = onesCls p) := by
  induction h with
  | blank => exact ⟨fun _ => rfl, fun _ => ⟨0, rfl, by rw [ones0 hC]; rfl⟩⟩
  | @cons t s x h ih =>
    have := allEdges_spec (rights hC) (h.ltR hC) x
    simp only [rightOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    have h1 := this.1.1.2
    have h0 := ones0 hC
    have key : nib C.onesR (nx C.tR s x) ≠ 9 → ∃ p, cons x t = rep p [true] blank ∧ nib C.onesR (nx C.tR s x) = onesCls p := by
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
theorem rd_goal (hC : C.check = true) {t : Tape} {r : Nat} (h : Rd C.tR t r) :
    (C.resets.testBit r = true → ∃ p, 7 ≤ p ∧ p % 2 = 1 ∧ t = cons false (rep p [true] blank)) ∧
    (C.threes.testBit r = true → t = cons false (rep 3 [true] blank)) := by
  cases h with
  | blank =>
    have := zero hC
    simp only [zeroOk, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact ⟨fun h => absurd h (by rw [this.1.1.2]; decide), fun h => absurd h (by rw [this.1.2]; decide)⟩
  | @cons t s x h =>
    have := allEdges_spec (rights hC) (h.ltR hC) x
    simp only [rightOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at this
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · rcases this.1.2 with h1 | ⟨hx, h1⟩
      · rw [hr] at h1; cases h1
      · obtain ⟨p, hp, hc⟩ := (rd_ones hC h).2 (by rw [h1]; decide)
        rw [h1] at hc
        refine ⟨p, ?_, ?_, by rw [hx, hp]⟩ <;> (unfold onesCls at hc; split at hc <;> omega)
    · rcases this.2 with h1 | ⟨hx, h1⟩
      · rw [hr] at h1; cases h1
      · obtain ⟨p, hp, hc⟩ := (rd_ones hC h).2 (by rw [h1]; decide)
        rw [h1] at hc
        have : p = 3 := by unfold onesCls at hc; split at hc <;> omega
        rw [hx, hp, this]

/-- The regular lists of gaps, nearest first. -/
inductive Reg : List Nat → Prop
  /-- the far left end -/
  | nil : Reg []
  /-- the far left end with one more gap 0 -/
  | bit : Reg [0]
  | zeros {L : List Nat} : Reg L → Reg (0 :: 0 :: 0 :: 0 :: L)
  | gap {L : List Nat} (d : Nat) : Reg L → Reg ((4 * d + 3) :: L)

theorem reg_zeros : ∀ (n : Nat), n % 4 < 2 → Reg (zeros n [])
  | 0, _ => .nil
  | 1, _ => .bit
  | 2, h => absurd h (by decide)
  | 3, h => absurd h (by decide)
  | n + 4, h => .zeros (reg_zeros n (by omega))

/-- What the tag `t` says about a list (`Cert.tagStep`). -/
def Tag (t : Nat) (L : List Nat) : Prop :=
  if t < 4 then ∃ n, n % 4 = t ∧ L = zeros n []
  else if t < 8 then ∃ M, Reg M ∧ L = zeros (t - 4) M
  else if t < 12 then ∃ g M, g % 4 = t - 8 ∧ Reg M ∧ L = (g + 1) :: M
  else True

theorem Tag.reg {t : Nat} {L : List Nat} (h : Tag t L) (ht : regTag t = true) : Reg L := by
  simp only [regTag, Bool.or_eq_true, beq_iff_eq] at ht
  rcases ht with ((rfl | rfl) | rfl) | rfl
  · obtain ⟨n, hn, rfl⟩ := h; exact reg_zeros n (by omega)
  · obtain ⟨n, hn, rfl⟩ := h; exact reg_zeros n (by omega)
  · obtain ⟨M, hM, rfl⟩ := h; exact hM
  · obtain ⟨g, M, hg, hM, rfl⟩ := h
    have := Reg.gap (g / 4) hM
    rwa [show 4 * (g / 4) + 3 = g + 1 by omega] at this

theorem Tag.push {t : Nat} {L : List Nat} (h : Tag t L) : Tag (tagStep t true) (0 :: L) := by
  unfold tagStep
  simp only [ite_true]
  split
  · rename_i h4
    simp only [Tag, h4, ite_true] at h
    obtain ⟨n, hn, rfl⟩ := h
    simp only [Tag, show (t + 1) % 4 < 4 by omega, ite_true]
    exact ⟨n + 1, by omega, rfl⟩
  · split
    · rename_i h4 h8
      simp only [Tag, h4, h8, ite_true, ite_false] at h
      obtain ⟨M, hM, rfl⟩ := h
      simp only [Tag, show ¬ 4 + (t + 1) % 4 < 4 by omega, show 4 + (t + 1) % 4 < 8 by omega, ite_true, ite_false]
      by_cases h7 : t = 7
      · subst h7; exact ⟨_, .zeros hM, rfl⟩
      · exact ⟨M, hM, by rw [show 4 + (t + 1) % 4 - 4 = (t - 4) + 1 by omega]; rfl⟩
    · split
      · rename_i h10
        have : t = 10 := by simpa using h10
        subst this
        exact ⟨L, h.reg rfl, rfl⟩
      · trivial

theorem Tag.grow {t g : Nat} {L : List Nat} (h : Tag t (g :: L)) : Tag (tagStep t false) ((g + 1) :: L) := by
  unfold tagStep
  simp only [Bool.false_eq_true, ite_false]
  split
  · rename_i h1
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    show ∃ g' M, g' % 4 = 0 ∧ Reg M ∧ (g + 1) :: L = (g' + 1) :: M
    rcases h1 with (rfl | rfl) | rfl
    · obtain ⟨n, hn, e⟩ := h
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      cases e
      exact ⟨0, _, rfl, reg_zeros n (by omega), rfl⟩
    · obtain ⟨n, hn, e⟩ := h
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      cases e
      exact ⟨0, _, rfl, reg_zeros n (by omega), rfl⟩
    · obtain ⟨M, hM, e⟩ := h
      cases e
      exact ⟨0, _, rfl, hM, rfl⟩
  · split
    · rename_i _ h8
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h8
      simp only [Tag, show ¬ t < 4 by omega, show ¬ t < 8 by omega, h8.2, ite_true, ite_false] at h
      obtain ⟨g', M, hg, hM, e⟩ := h
      cases e
      simp only [Tag, show ¬ 8 + (t + 1) % 4 < 4 by omega, show ¬ 8 + (t + 1) % 4 < 8 by omega,
        show 8 + (t + 1) % 4 < 12 by omega, ite_true, ite_false]
      exact ⟨g' + 1, L, by omega, hM, rfl⟩
    · trivial

/-- Every left tape is a list of gaps, `gapL` bounds the nearest one, and the tag is right. -/
theorem rd_gaps (hC : C.check = true) {t : Tape} {s : Nat} (h : Rd C.tL t s) :
    (s = 0 ∧ t = blank) ∨ (s ≠ 0 ∧ ∃ g L, t = ltape (g :: L) ∧ nib C.gapL s ≤ g ∧ Tag (nib C.tagL s) (g :: L)) := by
  induction h with
  | blank => exact Or.inl ⟨rfl, rfl⟩
  | @cons t s x h ih =>
    have := allEdges_spec (lefts hC) (h.ltL hC) x
    simp only [leftOk, Bool.and_eq_true] at this
    have h1 := this.1.2
    have h2 := this.2
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at h2
    cases x with
    | true =>
      simp only [ite_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h1
      right
      refine ⟨h1.1, 0, ?_⟩
      have key : ∀ M, Tag (nib C.tagL s) M → Tag (nib C.tagL (nx C.tL s true)) (0 :: M) := by
        intro M hM
        rcases h2 with (h2 | h2) | h2
        · rw [h2]; trivial
        · cases h2.2
        · rw [h2]; exact hM.push
      rcases ih with ⟨hs, ht⟩ | ⟨_, g, L, ht, _, hT⟩
      · exact ⟨[], by rw [ht]; rfl, by omega, key [] (by rw [hs, tag0 hC]; exact ⟨0, rfl, rfl⟩)⟩
      · exact ⟨g :: L, by rw [ht]; rfl, by omega, key _ hT⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
        decide_eq_true_eq] at h1
      rcases ih with ⟨hs, ht⟩ | ⟨hs, g, L, ht, hg, hT⟩
      · left
        rcases h1 with h1 | h1
        · exact ⟨h1.2, by rw [ht]; exact cons_false_blank⟩
        · exact absurd hs h1.1.1
      · right
        rcases h1 with h1 | h1
        · exact absurd h1.1 hs
        · refine ⟨h1.1.2, g + 1, L, by rw [ht]; rfl, by omega, ?_⟩
          rcases h2 with (h2 | h2) | h2
          · rw [h2]; trivial
          · exact absurd h2.1 hs
          · rw [h2]; exact hT.grow

theorem loops_gap (hC : C.check = true) {l : Nat} (hl : l < C.nL) (h : C.loops.testBit l = true) :
    l ≠ 0 ∧ 6 ≤ nib C.gapL l := by
  have := zero hC
  simp only [zeroOk, Bool.and_eq_true] at this
  have := allBelow_spec this.2 l hl
  rw [h] at this
  simpa using this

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
def Inv (C : Cert) (c : Config) : Prop := ∃ l r, C.isLive c.st l r = true ∧ Rd C.tL c.l l ∧ Rd C.tR c.r r

/-- A reset, with a regular list if `strict`. -/
def IsReset (strict : Bool) (c : Config) : Prop :=
  ∃ L p, 7 ≤ p ∧ p % 2 = 1 ∧ (strict = true → Reg L) ∧ c = (Fr.a L p []).cfg

theorem land (hC : C.check = true) {q : St} {l r : Nat} {L R : Tape} (h : (C.isLive q l r || C.isGoal q l r) = true)
    (hl : Rd C.tL L l) (hr : Rd C.tR R r) :
    Inv C ⟨L, R, q⟩ ∨ IsReset C.strict ⟨L, R, q⟩ ∨ ¬ TM.Halts trans ⟨L, R, q⟩ := by
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl ⟨l, r, h, hl, hr⟩
  right
  simp only [isGoal, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨rfl, ⟨h, ht⟩ | ⟨h3, hL⟩⟩ := h
  · left
    obtain ⟨p, h7, h2, hp⟩ := (rd_goal hC hr).1 h
    rcases rd_gaps hC hl with ⟨_, e⟩ | ⟨_, g, L', e, _, hT⟩
    · exact ⟨[], p, h7, h2, fun _ => .nil, by rw [hp, e]; rfl⟩
    · refine ⟨g :: L', p, h7, h2, fun hs => ?_, by rw [hp, e]; rfl⟩
      rcases ht with ht | ht
      · rw [hs] at ht; cases ht
      · exact hT.reg ht
  · right
    have h6 := loops_gap hC (hl.ltL hC) hL
    rcases rd_gaps hC hl with ⟨h0, _⟩ | ⟨_, g, L', ht, hg, _⟩
    · exact absurd h0 h6.1
    · have := loop_not_halts (g - 6) L'
      rw [show g - 6 + 6 = g by omega] at this
      rw [(rd_goal hC hr).2 h3, ht]
      exact this

theorem row_bit {q : St} {l r : Nat} (hl : l < C.nL) :
    ((C.live >>> ((stNum q * C.nR + r) * C.nL)) % 2 ^ C.nL).testBit l = C.isLive q l r := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hl, isLive]

/-- No halt in the set, and every step stays in it, or reaches a reset or the endless loop. -/
theorem inv_step (hC : C.check = true) {c : Config} (h : Inv C c) :
    ∃ c', step c = some c' ∧ (Inv C c' ∨ IsReset C.strict c' ∨ ¬ TM.Halts trans c') := by
  obtain ⟨L, R, q⟩ := c
  obtain ⟨l, r, hm, hl, hr⟩ := h
  simp only at hm hl hr
  obtain ⟨r', hr', hR⟩ := hr.pop (nxR0 hC)
  have h1 := allEdges_spec (rows hC q) (hR.ltR hC) (R 0)
  have hb := row_bit (q := q) (r := r) (hl.ltL hC)
  rw [hm] at hb
  unfold rowOk at h1
  rw [hr'] at h1
  generalize (C.live >>> ((stNum q * C.nR + r) * C.nL)) % 2 ^ C.nL = row at h1 hb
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
      have h2 := allBelow_spec h1 l (hl.ltL hC)
      simp only [hb, Bool.not_true, Bool.false_or] at h2
      exact ⟨_, rfl, land hC h2 (.cons w hl) hR⟩
    | L =>
      obtain ⟨l', hl', hL⟩ := hl.pop (nxL0 hC)
      have h2 := allEdges_spec h1 (hL.ltL hC) (L 0)
      simp only [hl', hb, Bool.not_true, Bool.false_or] at h2
      exact ⟨_, rfl, land hC h2 hL (.cons (L 0) (.cons w hR))⟩

theorem Inv.safe (hC : C.check = true) : ∀ (n : Nat) {c c' : Config}, Inv C c → steps n c = some c' → step c' = none →
    ∃ m d, 0 < m ∧ m ≤ n ∧ steps m c = some d ∧ IsReset C.strict d
  | 0, c, c', h, hn, hs => by
    obtain ⟨d, hd, _⟩ := inv_step hC h
    cases hn
    rw [hs] at hd; cases hd
  | n + 1, c, c', h, hn, hs => by
    obtain ⟨d, hd, h1⟩ := inv_step hC h
    have hn' : steps n d = some c' := by rw [← hn]; exact (steps_succ_of_step trans n hd).symm
    rcases h1 with h1 | h1 | h1
    · obtain ⟨m, e, hm, hmn, he, hr⟩ := Inv.safe hC n h1 hn' hs
      exact ⟨m + 1, e, by omega, by omega, by rw [← he]; exact steps_succ_of_step trans m hd, hr⟩
    · exact ⟨1, d, by omega, by omega, steps_succ_of_step trans 0 hd, h1⟩
    · exact absurd ⟨n, c', hn', hs⟩ h1

/-! ## Regular lists -/

/-- The right state after `p` ones. -/
def ev (T : Nat) : Nat → Nat
  | 0 => 0
  | p + 1 => nx T (ev T p) true

/-- The left states of the regular lists: closed under four gaps 0 and under a gap `4d + 3`, and in the set together
with every odd `p ≥ 7`. -/
def regOk (s : Nat) : Bool :=
  let z s := nx certReset.tL s false
  let o s := nx certReset.tL s true
  let live p := certReset.isLive .A s (nx certReset.tR (ev certReset.tR p) false)
  (!regs.testBit s || (regs.testBit (o (o (o (o s)))) && regs3.testBit (z (z (z (o s)))) &&
    live 7 && live 9 && live 11 && live 13)) &&
  (!regs3.testBit s || (regs3.testBit (z (z (z (z s)))) && regs.testBit s))

theorem regOks : allBelow certReset.nL regOk = true := by decide +kernel

theorem regOk_spec {s : Nat} (hs : s < certReset.nL) : regOk s = true := allBelow_spec regOks s hs

theorem reg_gap {t : Tape} {s : Nat} (h : Rd certReset.tL t s) (hs : regs.testBit s = true) :
    ∀ d, ∃ s', Rd certReset.tL (rep (4 * d + 3) [false] (cons true t)) s' ∧ regs3.testBit s' = true
  | 0 => by
    have h1 := regOk_spec (h.ltL certReset_check)
    simp only [regOk, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    exact ⟨_, .cons false (.cons false (.cons false (.cons true h))), h1.1.1.1.1.1.2⟩
  | d + 1 => by
    obtain ⟨s', h', hs'⟩ := reg_gap h hs d
    have h1 := regOk_spec (h'.ltL certReset_check)
    simp only [regOk, hs', Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    exact ⟨_, .cons false (.cons false (.cons false (.cons false h'))), h1.2.1⟩

theorem Reg.rd {L : List Nat} (h : Reg L) : ∃ s, Rd certReset.tL (ltape L) s ∧ regs.testBit s = true := by
  induction h with
  | nil => exact ⟨0, .blank, by decide +kernel⟩
  | bit => exact ⟨_, .cons true .blank, by decide +kernel⟩
  | zeros _ ih =>
    obtain ⟨s, h, hs⟩ := ih
    have h1 := regOk_spec (h.ltL certReset_check)
    simp only [regOk, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    exact ⟨_, .cons true (.cons true (.cons true (.cons true h))), h1.1.1.1.1.1.1⟩
  | gap d _ ih =>
    obtain ⟨s, h, hs⟩ := ih
    obtain ⟨s', h', hs'⟩ := reg_gap h hs d
    have h1 := regOk_spec (h'.ltL certReset_check)
    simp only [regOk, hs', Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    exact ⟨s', h', h1.2.2⟩

theorem rd_ev : ∀ p, Rd certReset.tR (rep p [true] blank) (ev certReset.tR p)
  | 0 => .blank
  | p + 1 => .cons true (rd_ev p)

theorem ev_odd : ∀ d, ev certReset.tR (2 * d + 7) = ev certReset.tR 7 ∨ ev certReset.tR (2 * d + 7) = ev certReset.tR 9 ∨ ev certReset.tR (2 * d + 7) = ev certReset.tR 11 ∨ ev certReset.tR (2 * d + 7) = ev certReset.tR 13
  | 0 => Or.inl rfl
  | d + 1 => by
    have e : ev certReset.tR (2 * (d + 1) + 7) = nx certReset.tR (nx certReset.tR (ev certReset.tR (2 * d + 7)) true) true := rfl
    have h15 : nx certReset.tR (nx certReset.tR (ev certReset.tR 13) true) true = ev certReset.tR 11 := by decide +kernel
    rw [e]
    rcases ev_odd d with h | h | h | h <;> rw [h]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl h15))

theorem Reg.inv {L : List Nat} (h : Reg L) {p : Nat} (h7 : 7 ≤ p) (h2 : p % 2 = 1) : Inv certReset (Fr.a L p []).cfg := by
  obtain ⟨s, hl, hs⟩ := h.rd
  have h1 := regOk_spec (hl.ltL certReset_check)
  simp only [regOk, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  refine ⟨s, _, ?_, hl, .cons false (rd_ev p)⟩
  show certReset.isLive .A s (nx certReset.tR (ev certReset.tR p) false) = true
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
  obtain ⟨m, d, h0, hm, hd, L', p', h7', h2', _, rfl⟩ := (hL.inv h7 h2).safe certReset_check n hn hs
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
