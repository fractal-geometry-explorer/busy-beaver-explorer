import Machine

/-!
# The tape of 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE as gaps and blocks, and its exponential jumps

The tape is read as two lists of numbers.

* Left of the head, a list `L` of gaps, nearest first: the gap `g` is `g` cells 0 and then a single 1 (`ltape`).
* Right of the head, a list `R` of blocks, nearest first: the block `b` is `b` cells 1 and then a single 0 (`rtape`).

Four kinds of frames are enough: `.b L R` (state B on the first cell of the blocks), `.e L R`, `.c L R` and `.d L R` (state E,
C or D on the first cell of the gaps; `.c` has one more 0 right of the head, `.d` a 1 and a 0).  `rule_*` are the moves
between them.  The machine halts only in state D in front of a gap 0.

A *call* of a word `s` (`Call`) enters it from the left in state B and comes back in state E, for every tape on the left.
An odd block `2 c + 1` is the digit `c`:

* `call_free`: `(b + 2) s` becomes `1 b s` in one call, without looking at `s`;
* `call_digit`: `1 (2 c + 1) s` becomes `(2 c + 3) s'` in one call, where `s'` is `s` after `2^c` calls.

So `2 k` calls of `1 (2 c + 1) s` are `k * 2^c` calls of `s` (`calls_pass`).  In front of a digit the head counts:

* `exit`: B behind a gap `2 c + 2` makes `2^c` calls of the word and leaves the digit `c + 1` in its place;
* `climb`: E in front of a gap turns it into a larger digit, two cells of the gap for every step up (`climb_inf`: on blank
  tape);
* `desc_one`: if the word can only answer `2^m` of the `2^c` calls, they leave one gap for the digit of `2^m`.

`Reach n f g` says that the machine goes from frame `f` to frame `g` in at least `n` steps.  Hand-written.
-/

namespace H131953

open TM

def ltape : List Nat → Tape
  | [] => blank
  | g :: L => rep g [false] (cons true (ltape L))

def rtape : List Nat → Tape
  | [] => blank
  | b :: R => rep b [true] (cons false (rtape R))

/-- What the head does in a frame: B on the first cell of the blocks, or E, C or D on the first cell of the gaps. -/
inductive K where
  | b | e | c | d
  deriving DecidableEq, Repr

/-- A frame; right of the head in state C stands a 0 before the blocks, in state D a 1 and a 0. -/
structure Fr where
  k : K
  L : List Nat
  R : List Nat

namespace Fr
abbrev b (L R : List Nat) : Fr := ⟨.b, L, R⟩
abbrev e (L R : List Nat) : Fr := ⟨.e, L, R⟩
abbrev c (L R : List Nat) : Fr := ⟨.c, L, R⟩
abbrev d (L R : List Nat) : Fr := ⟨.d, L, R⟩
end Fr

def Fr.cfg : Fr → Config
  | ⟨.b, L, R⟩ => ⟨ltape L, rtape R, .B⟩
  | ⟨.e, L, R⟩ => ⟨TM.tail (ltape L), cons (ltape L 0) (rtape R), .E⟩
  | ⟨.c, L, R⟩ => ⟨TM.tail (ltape L), cons (ltape L 0) (cons false (rtape R)), .C⟩
  | ⟨.d, L, R⟩ => ⟨TM.tail (ltape L), cons (ltape L 0) (cons true (cons false (rtape R))), .D⟩

/-- The first block, 0 beyond the last one. -/
def hd : List Nat → Nat
  | [] => 0
  | b :: _ => b

theorem rtape_hd (R : List Nat) : rtape R = rep (hd R) [true] (cons false (rtape R.tail)) := by
  cases R with
  | nil => exact cons_false_blank.symm
  | cons b R => rfl

theorem ltape_nil : ltape [] = cons false (cons false (ltape [])) := by
  show blank = cons false (cons false blank)
  rw [cons_false_blank, cons_false_blank]

/-- The machine runs from `f` to `g` in at least `n` steps. -/
def Reach (n : Nat) (f g : Fr) : Prop := ∃ t, n ≤ t ∧ steps t f.cfg = some g.cfg

theorem Reach.refl (f : Fr) : Reach 0 f f := ⟨0, Nat.le_refl 0, rfl⟩

theorem Reach.trans {a b : Nat} {f g h : Fr} (h₁ : Reach a f g) (h₂ : Reach b g h) : Reach (a + b) f h := by
  obtain ⟨s, hs, h1⟩ := h₁
  obtain ⟨t, ht, h2⟩ := h₂
  exact ⟨s + t, by omega, steps_seq _ h1 h2⟩

theorem Reach.mono {a b : Nat} {f g : Fr} (h : Reach a f g) (hb : b ≤ a) : Reach b f g := by
  obtain ⟨t, ht, h1⟩ := h
  exact ⟨t, Nat.le_trans hb ht, h1⟩

/-! ## The rules -/

/-- A sweeps right over ones and turns them into zeros. -/
theorem sweep (b : Nat) (L R : Tape) :
    steps b ⟨L, rep b [true] R, .A⟩ = some ⟨rep b [false] L, R, .A⟩ := by
  have h := cross_r trans (s := 1) (q := .A) (u := []) (w := [true]) (v := [false]) (fun _ _ => rfl) b L R
  rwa [Nat.mul_one] at h

/-- A on the first of `b` ones: they become a gap, and B is behind it. -/
theorem sweepB (b : Nat) (L : Tape) (R : List Nat) :
    steps (b + 1) ⟨L, rep b [true] (cons false (rtape R)), .A⟩ = some ⟨cons true (rep b [false] L), rtape R, .B⟩ :=
  steps_seq trans (sweep b L _) (b := 1) rfl

theorem zeros_cons (n : Nat) (Y : Tape) : rep n [false] (cons false Y) = cons false (rep n [false] Y) :=
  rep_app_comm n [false] Y

theorem rule_b0 (L R : List Nat) : Reach 1 (.b L (0 :: R)) (.c L R) := ⟨1, Nat.le_refl _, rfl⟩

theorem rule_b_nil (L : List Nat) : Reach 1 (.b L []) (.c L []) := by
  refine ⟨1, Nat.le_refl _, ?_⟩
  show steps 1 ⟨ltape L, blank, .B⟩ = _
  conv => lhs; rw [← cons_false_blank]
  rfl

theorem rule_free (L R : List Nat) (b : Nat) : Reach 1 (.b L ((b + 2) :: R)) (.e L (1 :: b :: R)) :=
  ⟨3, by omega, rfl⟩

theorem rule_b1 (L R : List Nat) : Reach 1 (.b L (1 :: R)) (.b (0 :: (hd R + 1) :: L) R.tail) := by
  refine ⟨4 + (hd R + 1), by omega, ?_⟩
  have h1 : steps 4 (Fr.b L (1 :: R)).cfg = some ⟨cons false (cons true (ltape L)), rtape R, .A⟩ := rfl
  rw [rtape_hd R] at h1
  have h2 := sweepB (hd R) (cons false (cons true (ltape L))) R.tail
  rw [zeros_cons] at h2
  exact steps_seq trans h1 h2

theorem rule_c_nil (R : List Nat) : Reach 1 (.c [] R) (.e [] (1 :: R)) := ⟨1, Nat.le_refl _, by
  show steps 1 ⟨TM.tail (ltape []), cons (ltape [] 0) _, .C⟩ = _
  rw [ltape_nil]; rfl⟩

theorem rule_c_gap (g : Nat) (L R : List Nat) : Reach 1 (.c ((g + 1) :: L) R) (.e (g :: L) (1 :: R)) :=
  ⟨1, Nat.le_refl _, rfl⟩

theorem rule_c0 (L R : List Nat) : Reach 1 (.c (0 :: L) R) (.d L R) := ⟨1, Nat.le_refl _, rfl⟩

theorem rule_d_nil (R : List Nat) : Reach 1 (.d [] R) (.e [] (0 :: 1 :: R)) := ⟨1, Nat.le_refl _, by
  show steps 1 ⟨TM.tail (ltape []), cons (ltape [] 0) _, .D⟩ = _
  rw [ltape_nil]; rfl⟩

theorem rule_d_gap (g : Nat) (L R : List Nat) : Reach 1 (.d ((g + 1) :: L) R) (.e (g :: L) (0 :: 1 :: R)) :=
  ⟨1, Nat.le_refl _, rfl⟩

theorem rule_e0 (L R : List Nat) : Reach 1 (.e (0 :: L) R) (.c L R) := ⟨1, Nat.le_refl _, rfl⟩

theorem rule_e1 (b : Nat) (L R : List Nat) : Reach 1 (.e (1 :: L) (b :: R)) (.e L ((b + 2) :: R)) := ⟨2, by omega, rfl⟩

theorem rule_e1_nil (L : List Nat) : Reach 1 (.e (1 :: L) []) (.e L [2]) := by
  refine ⟨2, by omega, ?_⟩
  show steps 2 ⟨cons true (ltape L), cons false blank, .E⟩ = _
  conv => lhs; rw [← cons_false_blank]
  rfl

theorem rule_e (g : Nat) (L R : List Nat) :
    Reach 1 (.e ((g + 2) :: L) R) (.b (0 :: (hd R + 1) :: g :: L) R.tail) := by
  refine ⟨3 + (hd R + 1), by omega, ?_⟩
  have h1 : steps 3 (Fr.e ((g + 2) :: L) R).cfg = some ⟨cons false (cons true (ltape (g :: L))), rtape R, .A⟩ := rfl
  rw [rtape_hd R] at h1
  have h2 := sweepB (hd R) (cons false (cons true (ltape (g :: L)))) R.tail
  rw [zeros_cons] at h2
  exact steps_seq trans h1 h2

theorem rule_e_nil (R : List Nat) : Reach 1 (.e [] R) (.b [0, hd R + 1] R.tail) := by
  refine ⟨3 + (hd R + 1), by omega, ?_⟩
  have h1 : steps 3 (Fr.e [] R).cfg = some ⟨cons false (cons true (ltape [])), rtape R, .A⟩ := by
    show steps 3 ⟨TM.tail (ltape []), cons (ltape [] 0) _, .E⟩ = _
    conv => lhs; rw [ltape_nil]
    rfl
  rw [rtape_hd R] at h1
  have h2 := sweepB (hd R) (cons false (cons true (ltape []))) R.tail
  rw [zeros_cons] at h2
  exact steps_seq trans h1 h2

/-! ## Calls -/

/-- One call of the word `s`, for every tape on the left. -/
def Call (s s' : List Nat) : Prop := ∀ L, Reach 1 (.b L s) (.e L s')

/-- `n` calls. -/
inductive Calls : Nat → List Nat → List Nat → Prop
  | zero (U : List Nat) : Calls 0 U U
  | succ {n : Nat} {U V W : List Nat} : Call U V → Calls n V W → Calls (n + 1) U W

theorem Calls.add {m n : Nat} {U V W : List Nat} (h₁ : Calls m U V) (h₂ : Calls n V W) : Calls (m + n) U W := by
  induction h₁ with
  | zero U => rwa [Nat.zero_add]
  | succ h _ ih => rw [Nat.add_right_comm]; exact .succ h (ih h₂)

theorem Calls.split : ∀ (m : Nat) {n : Nat} {U W : List Nat}, Calls (m + n) U W → ∃ V, Calls m U V ∧ Calls n V W
  | 0, n, U, W, h => ⟨U, .zero U, by rwa [Nat.zero_add] at h⟩
  | m + 1, n, U, W, h => by
    rw [Nat.add_right_comm] at h
    cases h with
    | succ h₁ h₂ =>
      obtain ⟨V, h3, h4⟩ := Calls.split m h₂
      exact ⟨V, .succ h₁ h3, h4⟩

theorem Calls.cast {m n : Nat} {U V : List Nat} (h : Calls m U V) (e : m = n) : Calls n U V := e ▸ h

theorem call_free (b : Nat) (s : List Nat) : Call ((b + 2) :: s) (1 :: b :: s) := fun L => rule_free L s b

theorem pow_pos2 (a : Nat) : 1 ≤ 2 ^ a := Nat.two_pow_pos a

/-- B behind a gap `2 c + 2`: `2^c` calls, and the gap has become the digit `c + 1`. -/
def Exit (c : Nat) : Prop := ∀ (L U V : List Nat), Calls (2 ^ c) U V →
  Reach (2 ^ c) (.b (0 :: (2 * c + 2) :: L) U) (.e L ((2 * c + 3) :: V))

/-- E in front of a gap, the digits below `c + m` known: the digit goes up by `m`. -/
theorem climb_of : ∀ (m c g : Nat) (L U V : List Nat), (∀ j, j < c + m → Exit j) → Calls (2 ^ (c + m) - 2 ^ c) U V →
    Reach (2 ^ (c + m) - 2 ^ c) (.e ((g + 2 * m) :: L) ((2 * c + 1) :: U)) (.e (g :: L) ((2 * (c + m) + 1) :: V))
  | 0, c, g, L, U, V, _, h => by
    have h : Calls 0 U V := h.cast (by simp)
    cases h
    exact (Reach.refl _).mono (by simp)
  | m + 1, c, g, L, U, V, hE, h => by
    have hp : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by rw [Nat.pow_succ]; omega
    have hle : 2 ^ (c + 1) ≤ 2 ^ (c + 1 + m) := Nat.pow_le_pow_right (by omega) (by omega)
    have := pow_pos2 c
    rw [show c + (m + 1) = c + 1 + m by omega] at h ⊢
    obtain ⟨W, h1, h2⟩ := Calls.split (2 ^ c) (n := 2 ^ (c + 1 + m) - 2 ^ (c + 1)) (h.cast (by omega))
    have h3 := rule_e (g + 2 * m) L ((2 * c + 1) :: U)
    have h4 := hE c (by omega) ((g + 2 * m) :: L) U W h1
    have h5 := climb_of m (c + 1) g L W V (fun j hj => hE j (by omega)) h2
    exact ((h3.trans h4).trans h5).mono (by omega)

/-- The digit `c` asks for `2^c` calls.  After the first `2^m`, `m < c`, there is a new gap and the head asks for `2^m`. -/
theorem desc_of {m c : Nat} (hm : m < c) (hE : ∀ j, j < m → Exit j) (L U V : List Nat) (h : Calls (2 ^ m) U V) :
    Reach (2 ^ m) (.b (0 :: (2 * c + 2) :: L) U) (.e ((2 * (c - m) + 1) :: L) ((2 * m + 1) :: V)) := by
  have hp := pow_pos2 m
  obtain ⟨W, h1, h2⟩ := Calls.split 1 (n := 2 ^ (0 + m) - 2 ^ 0) (h.cast (by simp; omega))
  cases h1 with
  | succ t z =>
    cases z
    have h3 := t (0 :: (2 * c + 2) :: L)
    have h4 := rule_e0 ((2 * c + 2) :: L) W
    have h5 := rule_c_gap (2 * c + 1) L W
    have h6 := climb_of m 0 (2 * (c - m) + 1) L W V (fun j hj => hE j (by omega)) h2
    rw [Nat.zero_add, show 2 * (c - m) + 1 + 2 * m = 2 * c + 1 by omega] at h6
    exact (((h3.trans h4).trans h5).trans h6).mono (by simp; omega)

theorem exit (c : Nat) : Exit c := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro L U V h
    cases c with
    | zero =>
      have h : Calls 1 U V := h
      cases h with
      | succ t z =>
        cases z
        exact ((((t _).trans (rule_e0 _ _)).trans (rule_c_gap 1 L V)).trans (rule_e1 1 L V)).mono (by simp)
    | succ c =>
      have hp : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by rw [Nat.pow_succ]; omega
      obtain ⟨W, h1, h2⟩ := Calls.split (2 ^ c) (h.cast hp)
      have h3 := desc_of (Nat.lt_succ_self c) (fun j hj => ih j (by omega)) L U W h1
      rw [show 2 * (c + 1 - c) + 1 = 1 + 2 by omega] at h3
      have h4 := rule_e 1 L ((2 * c + 1) :: W)
      have h5 := ih c (by omega) (1 :: L) W V h2
      have h6 := rule_e1 (2 * c + 3) L V
      exact (((h3.trans h4).trans h5).trans h6).mono (by omega)

theorem climb (m c g : Nat) (L U V : List Nat) (h : Calls (2 ^ (c + m) - 2 ^ c) U V) :
    Reach (2 ^ (c + m) - 2 ^ c) (.e ((g + 2 * m) :: L) ((2 * c + 1) :: U)) (.e (g :: L) ((2 * (c + m) + 1) :: V)) :=
  climb_of m c g L U V (fun j _ => exit j) h

/-- The digit goes up on blank tape. -/
theorem climb_inf : ∀ (m c : Nat) (U V : List Nat), Calls (2 ^ (c + m) - 2 ^ c) U V →
    Reach (2 ^ (c + m) - 2 ^ c) (.e [] ((2 * c + 1) :: U)) (.e [] ((2 * (c + m) + 1) :: V))
  | 0, c, U, V, h => by
    have h : Calls 0 U V := h.cast (by simp)
    cases h
    exact (Reach.refl _).mono (by simp)
  | m + 1, c, U, V, h => by
    have hp : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by rw [Nat.pow_succ]; omega
    have hle : 2 ^ (c + 1) ≤ 2 ^ (c + 1 + m) := Nat.pow_le_pow_right (by omega) (by omega)
    have := pow_pos2 c
    rw [show c + (m + 1) = c + 1 + m by omega] at h ⊢
    obtain ⟨W, h1, h2⟩ := Calls.split (2 ^ c) (n := 2 ^ (c + 1 + m) - 2 ^ (c + 1)) (h.cast (by omega))
    exact (((rule_e_nil _).trans (exit c [] U W h1)).trans (climb_inf m (c + 1) W V h2)).mono (by omega)

/-- `desc_of` up to the next call: the new gap is `2 (c - m) - 1`. -/
theorem desc_one {m c : Nat} (hm : m < c) (L U V : List Nat) (h : Calls (2 ^ m) U V) :
    Reach (2 ^ m) (.b (0 :: (2 * c + 2) :: L) U) (.b (0 :: (2 * m + 2) :: (2 * (c - m) - 1) :: L) V) := by
  have h1 := desc_of hm (fun j _ => exit j) L U V h
  have h2 := rule_e (2 * (c - m) - 1) L ((2 * m + 1) :: V)
  rw [show 2 * (c - m) - 1 + 2 = 2 * (c - m) + 1 by omega] at h2
  exact (h1.trans h2).mono (by omega)

/-- A digit in second place. -/
theorem call_digit (c : Nat) (s s' : List Nat) (h : Calls (2 ^ c) s s') :
    Call (1 :: (2 * c + 1) :: s) ((2 * c + 3) :: s') := fun L =>
  ((rule_b1 L ((2 * c + 1) :: s)).trans (exit c L s s' h)).mono (Nat.le_add_right 1 _)

/-- `2 k` calls of `1 (2 c + 1) s` are `k * 2^c` calls of `s`. -/
theorem calls_pass (c : Nat) : ∀ (k : Nat) (s s' : List Nat), Calls (k * 2 ^ c) s s' →
    Calls (2 * k) (1 :: (2 * c + 1) :: s) (1 :: (2 * c + 1) :: s')
  | 0, s, s', h => by
    have h : Calls 0 s s' := h.cast (by simp)
    cases h
    exact .zero _
  | k + 1, s, s', h => by
    obtain ⟨w, h1, h2⟩ := Calls.split (2 ^ c) (n := k * 2 ^ c) (h.cast (by rw [Nat.succ_mul, Nat.add_comm]))
    exact .succ (call_digit c s w h1) (.succ (call_free _ _) (calls_pass c k w s' h2))

end H131953
