import Block

/-!
# The clean-up of 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC: E-sends on any number end clean or with `2 1`

After a B-overflow transient the block holds a number `u` (lowest digit first) followed by zero digits, and the
window then makes only E-sends (`py/cleanup_closure.py` checks that all its A-sends come first).  With `esend` of
`Block.lean`, one or two E-sends take the lowest digit off: `u ↦ u / 3` (digit 0: no send; digit 1: two sends,
through h) or `u / 3 + 4` (digit 2: one send).  This map reaches 0 or its fixed point 5 (digits `2 1`) from every
`u`, so (`cleanup`): **E-sends take the block either to all zeros or to the pair `2 1` behind zeros**, which then
moves up one word per E-send (`travel`).  Kernel only.
-/

namespace H154101

open TM

/-- One E-send turns the block tape `c` into `c'`, whatever the tape left of it. -/
def ESend (c c' : Tape) : Prop :=
  ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, c, .E⟩ = some (onL L c' q)

/-- Any number of E-sends. -/
inductive ESends : Tape → Tape → Prop
  | refl (c : Tape) : ESends c c
  | step {c c' c'' : Tape} : ESend c c' → ESends c' c'' → ESends c c''

theorem ESends.trans {a b c : Tape} (h1 : ESends a b) (h2 : ESends b c) : ESends a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)

theorem blk_num_zero (n : Nat) (R : Tape) : blk (num n 0) R = rep n zw R := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [num_succ, Nat.zero_mod, Nat.zero_div, blk_cons, rep_succ, ih]; rfl

/-- A zero digit after the number can be counted as one more digit of it. -/
theorem blk_num_ext (n : Nat) : ∀ (v : Nat) (T : Tape), v < 3 ^ n → blk (num n v) (app zw T) = blk (num (n + 1) v) T := by
  induction n with
  | zero => intro v T h; have : v = 0 := by simp at h; omega
            subst this; rfl
  | succ n ih =>
    intro v T h
    have hp : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [num_succ, num_succ (n + 1), blk_cons, blk_cons, ih (v / 3) T (by omega)]

/-- The block: `a` zero digits, the number `u` in `n` digits, `K` more zero digits, then `R`. -/
def B (a n u K : Nat) (R : Tape) : Tape := rep a zw (blk (num n u) (rep K zw R))

/-- The pair `2 1` behind `a` zeros (the travelling pattern). -/
def P (a K : Nat) (R : Tape) : Tape := rep a zw (app (wd 2) (app (wd 1) (rep K zw R)))

/-- **The pair travels**: one E-send moves `2 1` up by one word. -/
theorem travel (a K : Nat) (R : Tape) : ESend (P a (K + 1) R) (P (a + 1) K R) := by
  intro L
  have h := esend a 2 1 .two L (rep K zw R) (by decide)
  have e1 : rep a zw (app (low .two) (blk (num 2 1) (rep K zw R))) = P a (K + 1) R := by
    simp only [P, low, num_succ, blk_cons, rep_succ]; rfl
  have e2 : rep a zw (app (lowAfter .two) (blk (num 2 (1 + gain .two)) (rep K zw R))) = P (a + 1) K R := by
    simp only [P, lowAfter, gain, num_succ, blk_cons]
    rw [← rep_app_comm]; rfl
  rw [e1, e2] at h; exact h

/-- The map on the number above the zeros. -/
def T3 (u : Nat) : Nat := if u % 3 = 2 then u / 3 + 4 else u / 3

/-- One step of the clean-up: the lowest digit is taken off (with 0, 1 or 2 E-sends) and one zero digit is borrowed
from the `K` above. -/
theorem one_step (a n u K : Nat) (R : Tape) (hn : 2 ≤ n) (hu : u < 3 ^ n) :
    ESends (B a n u (K + 1) R) (B (a + 1) n (T3 u) K R) ∧ T3 u < 3 ^ n := by
  have hp : 3 ^ n = 3 * 3 ^ (n - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have h9 : 3 ≤ 3 ^ (n - 1) := by
    calc 3 = 3 ^ 1 := rfl
      _ ≤ 3 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have ex : B a n u (K + 1) R = rep a zw (app (wd (u % 3)) (blk (num n (u / 3)) (rep K zw R))) := by
    simp only [B, rep_succ]; rw [blk_num_ext n u _ hu, num_succ, blk_cons]
  have hb : u / 3 + 4 < 3 ^ n := by omega
  refine ⟨?_, ?_⟩
  · rw [ex]
    rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with h0 | h0 | h0
    · have : T3 u = u / 3 := by simp [T3, h0]
      rw [this, h0]
      have e : rep a zw (app (wd 0) (blk (num n (u / 3)) (rep K zw R))) = B (a + 1) n (u / 3) K R := by
        simp only [B]; rw [← rep_app_comm]; rfl
      rw [e]; exact .refl _
    · have : T3 u = u / 3 := by simp [T3, h0]
      rw [this, h0]
      have s1 : ESend (rep a zw (app (wd 1) (blk (num n (u / 3)) (rep K zw R))))
          (rep a zw (app hw (blk (num n (u / 3)) (rep K zw R)))) := by
        intro L
        have h := esend a n (u / 3) .one L (rep K zw R) hb
        simpa [low, lowAfter, gain] using h
      have s2 : ESend (rep a zw (app hw (blk (num n (u / 3)) (rep K zw R)))) (B (a + 1) n (u / 3) K R) := by
        intro L
        have h := esend a n (u / 3) .half L (rep K zw R) hb
        have e : rep a zw (app zw (blk (num n (u / 3)) (rep K zw R))) = B (a + 1) n (u / 3) K R := by
          simp only [B]; rw [← rep_app_comm]
        simp only [low, lowAfter, gain, Nat.add_zero] at h
        rw [e] at h; exact h
      exact .step s1 (.step s2 (.refl _))
    · have : T3 u = u / 3 + 4 := by simp [T3, h0]
      rw [this, h0]
      have s1 : ESend (rep a zw (app (wd 2) (blk (num n (u / 3)) (rep K zw R)))) (B (a + 1) n (u / 3 + 4) K R) := by
        intro L
        have h := esend a n (u / 3) .two L (rep K zw R) hb
        have e : rep a zw (app zw (blk (num n (u / 3 + 4)) (rep K zw R))) = B (a + 1) n (u / 3 + 4) K R := by
          simp only [B]; rw [← rep_app_comm]
        simp only [low, lowAfter, gain] at h
        rw [e] at h; exact h
      exact .step s1 (.refl _)
  · unfold T3; split <;> omega

/-- A rank that `T3` lowers until 0 or 5. -/
def rk (u : Nat) : Nat :=
  if 7 ≤ u then u else
  match u with
  | 0 => 0 | 5 => 0 | 1 => 1 | 3 => 2 | 4 => 2 | 2 => 3 | _ => 4

theorem rk_lt (u : Nat) (h0 : u ≠ 0) (h5 : u ≠ 5) : rk (T3 u) < rk u := by
  unfold T3
  by_cases h7 : 7 ≤ u
  · have hr : rk u = u := by simp [rk, h7]
    rw [hr]
    split
    · by_cases h' : 7 ≤ u / 3 + 4
      · simp only [rk, h', ↓reduceIte]; omega
      · have : u / 3 + 4 ≤ 6 := by omega
        unfold rk; simp only [h', ↓reduceIte]; split <;> omega
    · by_cases h' : 7 ≤ u / 3
      · simp only [rk, h', ↓reduceIte]; omega
      · unfold rk; simp only [h', ↓reduceIte]; split <;> omega
  · have : u ≤ 6 := by omega
    rcases (by omega : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 6) with rfl | rfl | rfl | rfl | rfl <;> decide

theorem rk_le (u : Nat) : rk u ≤ u + 4 := by
  unfold rk; split
  · omega
  · split <;> omega

/-- **The clean-up**: from any number `u` (with at least `rk u` zero digits above it), E-sends take the block to all
zeros or to the travelling pair `2 1`. -/
theorem cleanup_rk (r : Nat) : ∀ (u a n K : Nat) (R : Tape), rk u = r → 2 ≤ n → u < 3 ^ n → rk u ≤ K →
    ESends (B a n u K R) (rep (a + n + K) zw R) ∨
    ∃ a' K', a' + 2 + K' = a + n + K ∧ ESends (B a n u K R) (P a' K' R) := by
  induction r using Nat.strongRecOn with
  | _ r ih =>
  intro u a n K R hr0 hn hu hK
  by_cases h0 : u = 0
  · subst h0
    left
    have : B a n 0 K R = rep (a + n + K) zw R := by
      simp only [B, blk_num_zero]
      rw [rep_add, rep_add]
    rw [this]; exact .refl _
  by_cases h5 : u = 5
  · subst h5
    right
    refine ⟨a, n - 2 + K, by omega, ?_⟩
    have : B a n 5 K R = P a (n - 2 + K) R := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have e5 : (5 : Nat) / 3 / 3 = 0 := rfl
      simp only [B, P, num_succ, blk_cons, e5, blk_num_zero, Nat.add_sub_cancel]
      rw [rep_add]
    rw [this]; exact .refl _
  have hr := rk_lt u h0 h5
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  obtain ⟨hs, hT⟩ := one_step a n u K' R hn hu
  have hsum : a + 1 + n + K' = a + n + (K' + 1) := by omega
  rcases ih (rk (T3 u)) (by omega) (T3 u) (a + 1) n K' R rfl hn hT (by omega) with h | ⟨a', K'', he, h⟩
  · left; rw [← hsum]; exact hs.trans h
  · right; exact ⟨a', K'', by omega, hs.trans h⟩

theorem cleanup (u a n K : Nat) (R : Tape) (hn : 2 ≤ n) (hu : u < 3 ^ n) (hK : rk u ≤ K) :
    ESends (B a n u K R) (rep (a + n + K) zw R) ∨
    ∃ a' K', a' + 2 + K' = a + n + K ∧ ESends (B a n u K R) (P a' K' R) :=
  cleanup_rk (rk u) u a n K R rfl hn hu hK

end H154101
