import Rules

/-!
# The two-stack counter of 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---

Written by hand.  Left of the head the tape is a stack of blocks `(a, m) = 0 0 (1 0)^a 1^m`; state `B` reads the
tape to its right.  First part: exact rules for every tape around them, with their step counts.  They cover every
reading that `c/rulesim.cpp` uses (`10`, `001`, `010`, `11`, `000`), and `B` on `0 1 1` is the halt.  Second part: the
regular tape, where the right side is a word in `G = 1 0 1 0 1 0 1 1` and `Z = 0 0 0 0`; there a parity law shows
that the counter always carries correctly, so no halt can happen until the regular stack is used up.
-/

namespace H103399

open TM

/-- The block `0 0 (1 0)^a 1^m` left of the head (nearest cell first), in front of `L`. -/
def blk (a m : Nat) (L : Tape) : Tape := rep m [true] (rep a [false, true] (cons false (cons false L)))

/-- `B` at the start of `R`, the last block being the fresh block `(j, 1)` on top of `M`. -/
def S (j : Nat) (M R : Tape) : Config := ⟨blk j 1 M, R, .B⟩

/-- `A` on the last 1 of a nonempty block `(a, m + 1)`. -/
def enter (a m : Nat) (L R : Tape) : Config :=
  ⟨rep m [true] (rep a [false, true] (cons false (cons false L))), cons true R, .A⟩

theorem blk_one_eq (j : Nat) (M : Tape) :
    blk j 1 M = rep j [true, false] (cons true (cons false (cons false M))) :=
  rep_rotate j [true] [false, true] [true, false] rfl _

theorem rep1_comm (m : Nat) (b : Bool) (L : Tape) : rep m [b] (cons b L) = cons b (rep m [b] L) :=
  rep_app_comm m [b] L

/-- One more 1 under a block makes the block below one longer. -/
theorem cons_blk (a m : Nat) (L : Tape) : cons true (blk a m L) = blk a (m + 1) L := rfl

/-! ## Reading -/

theorem read_10 (j : Nat) (M R : Tape) : steps 2 (S j M (app [true, false] R)) = some (S (j + 1) M R) := by
  have h : ∀ L R : Tape, steps 2 ⟨L, app [true, false] R, .B⟩ = some ⟨app [true, false] L, R, .B⟩ := fun _ _ => rfl
  unfold S; rw [h, blk_one_eq, blk_one_eq]; rfl

theorem read_001 (j : Nat) (M R : Tape) :
    steps 4 (S j M (app [false, false, true] R)) = some (S (j + 1) M (cons true R)) := by
  have h : ∀ L R : Tape, steps 4 ⟨L, app [false, false, true] R, .B⟩ = some ⟨app [true, false] L, cons true R, .B⟩ :=
    fun _ _ => rfl
  unfold S; rw [h, blk_one_eq, blk_one_eq]; rfl

/-- `0 1 0` opens a new block `(0, 1)`, whatever is on the left. -/
theorem read_010 (L R : Tape) : steps 5 ⟨L, app [false, true, false] R, .B⟩ = some (S 0 L R) := rfl

/-- The halt: `B` on `0 1 1`. -/
theorem halt_011 (L R : Tape) : Halts trans ⟨L, app [false, true, true] R, .B⟩ := ⟨2, _, rfl, rfl⟩

/-! ## `A` crosses a block from the right -/

theorem ones_l (m : Nat) (L R : Tape) :
    steps (m + 1) (⟨rep m [true] (cons false L), cons true R, .A⟩) =
      some ⟨L, cons false (rep m [false] (cons true R)), .E⟩ := by
  cases m with
  | zero => rfl
  | succ m =>
    have c0 : ∀ L R : Tape, steps 1 ⟨app [true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [false] R), .E⟩ :=
      fun _ _ => rfl
    have h0 : steps 1 ⟨rep (m + 1) [true] (cons false L), cons true R, .A⟩ =
        some ⟨rep m [true] (cons false L), app [true] (cons true R), .E⟩ := rfl
    have h1 := cross_l trans c0 m (cons false L) (cons true R)
    have h2 : steps 1 ⟨cons false L, app [true] (rep m [false] (cons true R)), .E⟩ =
        some ⟨L, cons false (rep (m + 1) [false] (cons true R)), .E⟩ := rfl
    exact steps_congr trans (a := 1 + (m * 1 + 1)) (by omega) (steps_seq trans h0 (steps_seq trans h1 h2))

/-- Crossing `(a + 1, m + 1)`: the block below grows by one, `(a, 1)` is left, `0^m 1` is written on the right. -/
theorem enter_succ (a m : Nat) (L R : Tape) :
    steps (m + 4 * a + 10) (enter (a + 1) m L R) = some (S a (cons true L) (rep m [false] (cons true R))) := by
  have h1 := ones_l m (cons true (rep a [false, true] (cons false (cons false L)))) R
  have e1 : cons true (rep a [false, true] (cons false (cons false L))) = rep (a + 1) [true, false] (cons false L) := by
    have := rep_rotate a [true] [false, true] [true, false] rfl (cons false (cons false L))
    simp only [app_cons, app_nil] at this
    rw [this]; exact rep_app_comm a [true, false] (cons false L)
  rw [e1] at h1
  have h2 := shift_l_E_01 (a + 1) (cons false L) (rep m [false] (cons true R))
  have h3 : ∀ X : Tape, steps 7 ⟨cons false L, cons false (rep (a + 1) [true, false] X), .E⟩ =
      some ⟨app [true, false, false, true] L, rep a [true, false] X, .B⟩ := fun _ => rfl
  have h4 := shift_r_B_10 a (app [true, false, false, true] L) (rep m [false] (cons true R))
  have e4 : rep a [true, false] (app [true, false, false, true] L) = blk a 1 (cons true L) := (blk_one_eq a _).symm
  rw [e4] at h4
  have he : enter (a + 1) m L R =
      ⟨rep m [true] (cons false (rep (a + 1) [true, false] (cons false L))), cons true R, .A⟩ := by rw [← e1]; rfl
  rw [he]
  exact steps_congr trans (a := (m + 1) + (2 * (a + 1) + (7 + 2 * a))) (by omega) (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans (h3 (rep m [false] (cons true R))) h4)))

/-- Crossing `(0, m + 1)`: the block disappears and the block below, one longer, is left open. -/
theorem enter_zero (m : Nat) (L R : Tape) :
    steps (m + 3) (enter 0 m L R) = some ⟨cons true L, rep (m + 1) [false] (cons true R), .B⟩ := by
  have h1 := ones_l m (cons false L) R
  have h2 : ∀ X : Tape, steps 2 ⟨cons false L, cons false X, .E⟩ = some ⟨cons true L, cons false X, .B⟩ := fun _ => rfl
  exact steps_congr trans (by omega) (steps_seq trans h1 (h2 _))

/-! ## Turning -/

/-- `1 1`: the block below grows by one, one 1 is eaten. -/
theorem read_11 (j : Nat) (M R : Tape) :
    steps (4 * j + 11) (S j M (app [true, true] R)) = some (S j (cons true M) (cons true R)) := by
  have h : ∀ L R : Tape, steps 3 ⟨cons true L, app [true, true] R, .B⟩ = some ⟨L, app [true, false, true] R, .A⟩ :=
    fun _ _ => rfl
  cases j with
  | zero => rfl
  | succ j =>
    have h1 := h (rep (j + 1) [false, true] (cons false (cons false M))) R
    have h2 := enter_succ j 0 M (app [false, true] R)
    exact steps_congr trans (by omega) (steps_seq trans h1 (steps_seq trans h2 (read_10 j _ (cons true R))))

/-- `0 0 0` with a block `(j + 2, 1)`: a new block `(j, 3)` is pushed. -/
theorem push (j : Nat) (M R : Tape) :
    steps (4 * j + 48) (S (j + 2) M (app [false, false, false] R)) = some (S 0 (blk j 3 (cons true M)) (cons true R)) := by
  have h1 : steps 10 (S (j + 2) M (app [false, false, false] R)) = some (enter (j + 1) 1 M (app [false, true, true, true] R)) :=
    rfl
  have h2 := enter_succ j 1 M (app [false, true, true, true] R)
  have h3 := read_010 (blk j 1 (cons true M)) (app [true, true, true] R)
  have h4 := read_11 0 (blk j 1 (cons true M)) (cons true R)
  have h5 := read_11 0 (blk j 2 (cons true M)) R
  exact steps_congr trans (by omega) (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 h5))))

/-- `0 0 0` with `(1, 1)` on `(a + 1, m)`: the carry. It writes `0^m G`. -/
theorem carry (a m : Nat) (L R : Tape) :
    steps (m + 4 * a + 37) (S 1 (blk (a + 1) m L) (app [false, false, false] R)) =
      some (S a (cons true L) (rep m [false] (app [true, false, true, false, true, false, true, true] R))) := by
  have h1 : steps 27 (S 1 (blk (a + 1) m L) (app [false, false, false] R)) =
      some (enter (a + 1) m L (app [false, true, false, true, false, true, true] R)) := rfl
  exact steps_congr trans (by omega) (steps_seq trans h1 (enter_succ a m L _))

/-- The same carry when the block below is `(0, m)`: the next block is left open. -/
theorem carry_open (m : Nat) (L R : Tape) :
    steps (m + 30) (S 1 (blk 0 m L) (app [false, false, false] R)) =
      some ⟨cons true L, rep (m + 1) [false] (app [true, false, true, false, true, false, true, true] R), .B⟩ := by
  have h1 : steps 27 (S 1 (blk 0 m L) (app [false, false, false] R)) =
      some (enter 0 m L (app [false, true, false, true, false, true, true] R)) := rfl
  exact steps_congr trans (by omega) (steps_seq trans h1 (enter_zero m L _))

/-- `0 0 0` with `(0, 1)` on `(a + 1, m + 1)`: writes `0^m 1010111`. -/
theorem carry_zero (a m : Nat) (L R : Tape) :
    steps (m + 4 * a + 22) (S 0 (blk (a + 1) (m + 1) L) (app [false, false, false] R)) =
      some (S a (cons true L) (rep m [false] (app [true, false, true, false, true, true, true] R))) := by
  have h1 : steps 12 (S 0 (blk (a + 1) (m + 1) L) (app [false, false, false] R)) =
      some (enter (a + 1) m L (app [false, true, false, true, true, true] R)) := rfl
  exact steps_congr trans (by omega) (steps_seq trans h1 (enter_succ a m L _))

/-- `0 0 0` with an open block `(a + 1, m + 2)`: writes `0^m 1^5`, the only word that starts with two 1s. -/
theorem open_block (a m : Nat) (L R : Tape) :
    steps (m + 4 * a + 16) ⟨blk (a + 1) (m + 2) L, app [false, false, false] R, .B⟩ =
      some (S a (cons true L) (rep m [false] (app [true, true, true, true, true] R))) := by
  have h1 : steps 6 ⟨blk (a + 1) (m + 2) L, app [false, false, false] R, .B⟩ =
      some (enter (a + 1) m L (app [true, true, true, true] R)) := rfl
  exact steps_congr trans (by omega) (steps_seq trans h1 (enter_succ a m L _))

/-- The same with an open block `(0, m + 2)`: writes `0^(m + 1) 1^5` and leaves the next block open. -/
theorem open_block_zero (m : Nat) (L R : Tape) :
    steps (m + 9) ⟨blk 0 (m + 2) L, app [false, false, false] R, .B⟩ =
      some ⟨cons true L, rep (m + 1) [false] (app [true, true, true, true, true] R), .B⟩ := by
  have h1 : steps 6 ⟨blk 0 (m + 2) L, app [false, false, false] R, .B⟩ =
      some (enter 0 m L (app [true, true, true, true] R)) := rfl
  exact steps_congr trans (by omega) (steps_seq trans h1 (enter_zero m L _))

/-! ## The regular tape -/

/-- `G = 1 0 1 0 1 0 1 1`. -/
def G (R : Tape) : Tape := app [true, false, true, false, true, false, true, true] R
/-- `Z = 0 0 0 0`. -/
def Z (R : Tape) : Tape := app [false, false, false, false] R

/-- The regular configurations: counter `k` on top of `M`, reading the word `w`. -/
def T (k : Nat) (M w : Tape) : Config := S (3 * k) M (cons true w)

/-- Reading `G`: the counter goes up by one and the block below by two. -/
theorem T_G (k : Nat) (M w : Tape) :
    steps (24 * k + 40) (T k M (G w)) = some (T (k + 1) (cons true (cons true M)) w) := by
  have h1 := read_11 (3 * k) M (app [false, true, false, true, false, true, true] w)
  have h2 := read_10 (3 * k) (cons true M) (app [true, false, true, false, true, true] w)
  have h3 := read_10 (3 * k + 1) (cons true M) (app [true, false, true, true] w)
  have h4 := read_10 (3 * k + 2) (cons true M) (app [true, true] w)
  have h5 := read_11 (3 * k + 3) (cons true M) w
  exact steps_congr trans (by omega)
    (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 h5))))

/-- Reading `Z` with counter `k + 1`: the counter is stored in a new block and starts again at 0. -/
theorem T_Z (k : Nat) (M w : Tape) :
    steps (12 * k + 58) (T (k + 1) M (Z w)) = some (T 0 (blk (3 * k + 2) 3 (cons true M)) w) := by
  have h1 := read_10 (3 * (k + 1)) M (app [false, false, false] w)
  have h2 := push (3 * k + 2) M w
  exact steps_congr trans (by omega) (steps_seq trans h1 h2)

/-- `Z^n` in front of a word. -/
def Zs : Nat → Tape → Tape
  | 0, w => w
  | n + 1, w => Z (Zs n w)

theorem rep_zero_cells (i : Nat) (w : Tape) : cons false (rep (4 * i + 3) [false] w) = Zs (i + 1) w := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show _ = Z (Zs (i + 1) w)
    rw [← ih]; rfl

/-- Reading `Z` with counter 0: the carry takes the stored counter back and writes `Z^(i+1) G`.  The run meets the
run from the new regular configuration two steps after its start. -/
theorem T_carry (y i : Nat) (L w : Tape) :
    steps (4 * i + 12 * y + 46) (T 0 (blk (3 * y + 2) (4 * i + 3) L) (Z w)) =
      steps 2 (T y (cons true L) (Zs (i + 1) (G w))) := by
  have h1 := read_10 0 (blk (3 * y + 2) (4 * i + 3) L) (app [false, false, false] w)
  have h2 := carry (3 * y + 1) (4 * i + 3) L w
  have h3 := read_10 (3 * y) (cons true L) (rep (4 * i + 3) [false] (G w))
  have e : cons true (Zs (i + 1) (G w)) = app [true, false] (rep (4 * i + 3) [false] (G w)) := by
    rw [← rep_zero_cells]; rfl
  unfold T; rw [e, h3]
  exact steps_congr trans (by omega) (steps_seq trans h1 h2)

/-! ### The parity law

A regular configuration as numbers: the counter `k`, the length `q` of the 1-run of the block below, the stack of
stored pairs `(y, q)` (`y` belongs to the block above, `q` to the block it sits on) and the word still to be read. -/

inductive Tok | g | z

def word : List Tok → Tape → Tape
  | [], w => w
  | .g :: t, w => G (word t w)
  | .z :: t, w => Z (word t w)

/-- What is below the open run: the stored counter `y` of the block the run belongs to, then the next block. -/
def under : List (Nat × Nat) → Tape → Tape
  | [], L => L
  | (y, q) :: s, L => blk (3 * y + 2) 0 (rep q [true] (under s L))

/-- The regular configuration with counter `k`, open run `1^q`, stack `s`, rest of the tape `L`, word `t` then `w`. -/
def reg (k q : Nat) (s : List (Nat × Nat)) (t : List Tok) (L w : Tape) : Config :=
  T k (rep q [true] (under s L)) (word t w)

/-- The parity law: `q + 1 + 2 k` is a multiple of 4, and so is `q' + 2 + 2 y` for every stored pair. -/
def Good (k q : Nat) (s : List (Nat × Nat)) : Prop :=
  (q + 1 + 2 * k) % 4 = 0 ∧ ∀ p ∈ s, (p.2 + 2 + 2 * p.1) % 4 = 0

theorem reg_g (k q : Nat) (s : List (Nat × Nat)) (t : List Tok) (L w : Tape) :
    steps (24 * k + 40) (reg k q s (.g :: t) L w) = some (reg (k + 1) (q + 2) s t L w) := T_G k _ _

theorem reg_z (k q : Nat) (s : List (Nat × Nat)) (t : List Tok) (L w : Tape) :
    steps (12 * k + 58) (reg (k + 1) q s (.z :: t) L w) = some (reg 0 3 ((k, q + 1) :: s) t L w) := T_Z k _ _

theorem word_zs (n : Nat) (t : List Tok) (w : Tape) : word (List.replicate n .z ++ t) w = Zs n (word t w) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Z ih

theorem reg_carry (i y q : Nat) (s : List (Nat × Nat)) (t : List Tok) (L w : Tape) :
    steps (4 * i + 12 * y + 46) (reg 0 (4 * i + 3) ((y, q) :: s) (.z :: t) L w) =
      steps 2 (reg y (q + 1) s (List.replicate (i + 1) .z ++ .g :: t) L w) := by
  unfold reg; rw [word_zs]
  exact T_carry y i (rep q [true] (under s L)) (word t w)

theorem good_g {k q : Nat} {s : List (Nat × Nat)} (h : Good k q s) : Good (k + 1) (q + 2) s :=
  ⟨by have := h.1; omega, h.2⟩

theorem good_z {k q : Nat} {s : List (Nat × Nat)} (h : Good (k + 1) q s) : Good 0 3 ((k, q + 1) :: s) := by
  refine ⟨rfl, fun p hp => ?_⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · have := h.1; show (q + 1 + 2 + 2 * k) % 4 = 0; omega
  · exact h.2 p hp

theorem good_carry {q y q' : Nat} {s : List (Nat × Nat)} (h : Good 0 q ((y, q') :: s)) :
    q % 4 = 3 ∧ Good y (q' + 1) s := by
  have h1 := h.1
  have h2 : (q' + 2 + 2 * y) % 4 = 0 := h.2 (y, q') (List.mem_cons_self ..)
  exact ⟨by omega, by omega, fun p hp => h.2 p (List.mem_cons_of_mem _ hp)⟩

theorem steps_rest {m j : Nat} {c d e : Config} (h : steps m c = some d) (h' : steps (m + j) c = some e) :
    steps j d = some e := by
  induction m generalizing c with
  | zero => cases h; rwa [Nat.zero_add] at h'
  | succ m ih =>
    rw [show m + 1 + j = (m + j) + 1 by omega] at h'
    cases hs : TM.step trans c with
    | none => simp [TM.steps, hs] at h
    | some x =>
      exact ih ((steps_succ_of_step trans _ hs).symm.trans h) ((steps_succ_of_step trans _ hs).symm.trans h')

/-- Two configurations whose runs meet halt together. -/
theorem halts_of_meet {m n : Nat} {c c' d : Config} (h : steps m c = some d) (h' : steps n c' = some d) :
    Halts trans c ↔ Halts trans c' := by
  have key : ∀ {m n : Nat} {c c' d : Config}, steps m c = some d → steps n c' = some d →
      Halts trans c → Halts trans c' := by
    intro m n c c' d h h' ⟨k, e, hk, he⟩
    by_cases hmk : m ≤ k
    · refine ⟨n + (k - m), e, steps_seq trans h' ?_, he⟩
      obtain ⟨j, rfl⟩ : ∃ j, k = m + j := ⟨k - m, by omega⟩
      rw [show m + j - m = j by omega]
      exact steps_rest h hk
    · exfalso
      obtain ⟨j, rfl⟩ : ∃ j, m = k + (j + 1) := ⟨m - k - 1, by omega⟩
      have := steps_halt trans hk he j
      rw [show TM.steps trans (k + (j + 1)) c = some d from h] at this
      cases this
  exact ⟨key h h', key h' h⟩

/-- One rule of the regular counter keeps the parity law, and the new configuration halts if and only if the old one
does.  It applies to every good configuration except a carry out of the last block (`k = 0`, empty stack, `Z` next). -/
theorem regular (k q : Nat) (s : List (Nat × Nat)) (a : Tok) (t : List Tok) (L w : Tape) (h : Good k q s)
    (hs : k ≠ 0 ∨ s ≠ [] ∨ a = .g) :
    ∃ (k' q' : Nat) (s' : List (Nat × Nat)) (t' : List Tok), Good k' q' s' ∧
      (Halts trans (reg k q s (a :: t) L w) ↔ Halts trans (reg k' q' s' t' L w)) := by
  cases a with
  | g => exact ⟨k + 1, q + 2, s, t, good_g h, halts_of_meet (n := 0) (reg_g k q s t L w) rfl⟩
  | z =>
    cases k with
    | succ k => exact ⟨0, 3, _, t, good_z h, halts_of_meet (n := 0) (reg_z k q s t L w) rfl⟩
    | zero =>
      cases s with
      | nil => rcases hs with h | h | h <;> simp at h
      | cons p s =>
        obtain ⟨y, q'⟩ := p
        obtain ⟨h1, h2⟩ := good_carry h
        obtain ⟨i, rfl⟩ : ∃ i, q = 4 * i + 3 := ⟨q / 4, by omega⟩
        have e := reg_carry i y q' s t L w
        refine ⟨y, q' + 1, s, List.replicate (i + 1) .z ++ .g :: t, h2, ?_⟩
        have e2 : ∃ d, steps 2 (reg y (q' + 1) s (List.replicate (i + 1) .z ++ .g :: t) L w) = some d := by
          unfold reg T; rw [word_zs, ← rep_zero_cells]
          exact ⟨_, read_10 _ _ _⟩
        obtain ⟨d, hd⟩ := e2
        exact halts_of_meet (e.trans hd) hd

/-! ### The regular counter as one map on words

`Pow n t t'` says that `t'` is `t` after `n` applications of the map `τ (G^a Z t) = Z^a G τ^a(t)`. -/

inductive Pow : Nat → List Tok → List Tok → Prop
  | zero (t : List Tok) : Pow 0 t t
  | succ {n a : Nat} {t t' u : List Tok} : Pow a t t' → Pow n (List.replicate a .z ++ .g :: t') u →
      Pow (n + 1) (List.replicate a .g ++ .z :: t) u

theorem halts_gs (a k q : Nat) (s : List (Nat × Nat)) (t : List Tok) (L w : Tape) :
    Halts trans (reg k q s (List.replicate a .g ++ t) L w) ↔ Halts trans (reg (k + a) (q + 2 * a) s t L w) := by
  induction a generalizing k q with
  | zero => exact Iff.rfl
  | succ a ih =>
    have h : steps (24 * k + 40) (reg k q s (List.replicate (a + 1) .g ++ t) L w) =
        some (reg (k + 1) (q + 2) s (List.replicate a .g ++ t) L w) := by
      rw [List.replicate_succ, List.cons_append]; exact reg_g k q s _ L w
    have h0 := halts_of_meet h (n := 0) (c' := reg (k + 1) (q + 2) s (List.replicate a .g ++ t) L w) rfl
    rw [h0, ih, show k + 1 + a = k + (a + 1) by omega, show q + 2 + 2 * a = q + 2 * (a + 1) by omega]

theorem halts_carry (i y q : Nat) (s : List (Nat × Nat)) (t : List Tok) (L w : Tape) :
    Halts trans (reg 0 (4 * i + 3) ((y, q) :: s) (.z :: t) L w) ↔
      Halts trans (reg y (q + 1) s (List.replicate (i + 1) .z ++ .g :: t) L w) := by
  have e2 : ∃ d, steps 2 (reg y (q + 1) s (List.replicate (i + 1) .z ++ .g :: t) L w) = some d := by
    unfold reg T; rw [word_zs, ← rep_zero_cells]
    exact ⟨_, read_10 _ _ _⟩
  obtain ⟨d, hd⟩ := e2
  exact halts_of_meet ((reg_carry i y q s t L w).trans hd) hd

/-- Counting `n` down to 0 on the letter `Z` applies `τ` to the rest of the word `n` times and makes the open run
`2 n` longer; every nested counter that is pushed and popped on the way is accounted for. -/
theorem halts_pow {n : Nat} {t u : List Tok} (h : Pow n t u) (q : Nat) (s : List (Nat × Nat)) (L w : Tape) :
    Halts trans (reg n q s (.z :: t) L w) ↔ Halts trans (reg 0 (q + 2 * n) s (.z :: u) L w) := by
  induction h generalizing q s with
  | zero t => exact Iff.rfl
  | @succ n a t t' u _ _ ih1 ih2 =>
    refine (halts_of_meet (n := 0) (reg_z n q s _ L w) rfl).trans ?_
    rw [halts_gs, Nat.zero_add, ih1, show 3 + 2 * a + 2 * a = 4 * a + 3 by omega, halts_carry]
    refine (ih2 (q + 1 + 1) s).trans ?_
    rw [show q + 1 + 1 + 2 * n = q + 2 * (n + 1) by omega]

end H103399
