import Drain

/-!
# 1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA: a halt needs a tail as long as the main run

With `|T|` the number of cells of the tail:

* `round_bound`: if m ≥ |T| + 68, the round ends in the next round, with 3 m' ≥ 4 (m - |T| - 68) and
  3 (|T'| + 68) ≤ 4 (|T| + 68).  So the tail grows by a factor of at most 4/3, like the main run itself;
* `halts_needs_long_tail`: if the machine halts from blank tape, some round of the run has m < |T| + 68;
* `rounds_bound`: so the quotient m / (|T| + 68) drops by at most 1 in a round, and a large quotient rules out a halt for
  that many rounds, in each of which m grows by about 4/3;
* `no_halt_of_ratio`: no halt in the next 2^j steps, if m ≥ (3 j + 1) (|T| + 68).
-/

namespace H30875

open TM

/-! ## The sweep over the tail -/

/-- The first `A> 1 0` is reached, over at least `k - 1` blocks, and the words are at most `c` cells longer than before. -/
def Sweeps (k : Nat) (L R : List Bool) (q : St) (c : Nat) : Prop :=
  ∃ k' P X, Go k L R q k' (true :: P) (true :: false :: X) .A ∧ nz (true :: P) = true ∧ k ≤ k' + 1 ∧
    P.length + 1 + X.length ≤ L.length + R.length + c

theorem Sweeps.pre {k c c' : Nat} {L R L' R' : List Bool} {q q' : St} (h : Go k L R q k L' R' q') (hs : Sweeps k L' R' q' c)
    (hl : L'.length + R'.length + c ≤ L.length + R.length + c') : Sweeps k L R q c' := by
  obtain ⟨k', P, X, h1, h2, h3, h4⟩ := hs
  exact ⟨k', P, X, h.trans h1, h2, h3, by omega⟩

/-- B reads a 0 (or blank tape, `Z = []`) after `01`: the way back of `ex`. -/
theorem sweep_B2 (k : Nat) (Q Z R : List Bool) (h : nz (true :: false :: true :: Q) = true) (hk : 1 ≤ k)
    (hZ : Z = false :: R ∨ Z = [] ∧ R = []) : Sweeps k (true :: false :: true :: Q) Z .B 2 := by
  obtain ⟨X', h1, h2, h3, w, hw⟩ := ex_go _ (false :: true :: Q) (Nat.le_refl _) h k (true :: R) hk (Or.inr ⟨_, rfl⟩)
  have hu := exU_le _ (false :: true :: Q) (Nat.le_refl _)
  have h0 : Go k (true :: false :: true :: Q) Z .B k (false :: true :: Q) (true :: true :: R) .C := by
    rcases hZ with rfl | ⟨rfl, rfl⟩ <;> exact Go.of 1 (fun _ => rfl)
  have hl : R.length ≤ Z.length := by
    rcases hZ with rfl | ⟨rfl, rfl⟩ <;> simp
  rw [hw] at h1 h2 h3
  refine ⟨_, w, X', h0.trans h1, h3, by omega, ?_⟩
  simp only [List.length_cons] at h2 ⊢; omega

theorem sweep_D_nil (k : Nat) (Q : List Bool) (h : nz (false :: true :: Q) = true) (hk : 1 ≤ k) :
    Sweeps k (false :: true :: Q) [] .D 3 :=
  Sweeps.pre (Go.of 3 (fun _ => rfl)) (sweep_B2 k Q [] [] h hk (Or.inr ⟨rfl, rfl⟩)) (by simp)

theorem sweep_B1_nil (k : Nat) (Q : List Bool) (h : nz (true :: true :: false :: true :: Q) = true) (hk : 1 ≤ k) :
    Sweeps k (true :: true :: false :: true :: Q) [] .B 4 :=
  Sweeps.pre (Go.of 11 (fun _ => rfl)) (sweep_D_nil k (false :: true :: true :: Q) h hk) (by simp)

theorem sweep_A_nil (k : Nat) (Q : List Bool) (h : nz (true :: false :: true :: Q) = true) (hk : 1 ≤ k) :
    Sweeps k (true :: false :: true :: Q) [] .A 5 :=
  Sweeps.pre (Go.of 1 (fun _ => rfl)) (sweep_B1_nil k Q h hk) (by simp)

theorem Sweeps.mono {k c c' : Nat} {L R : List Bool} {q : St} (h : Sweeps k L R q c) (hc : c ≤ c') : Sweeps k L R q c' := by
  obtain ⟨k', P, X, h1, h2, h3, h4⟩ := h
  exact ⟨k', P, X, h1, h2, h3, by omega⟩

/-- **The sweep.**  Four situations at the moment the head comes to a new cell, for every rest `R` of the tail that does
not end in a 1. -/
theorem sweep (k : Nat) (hk : 1 ≤ k) : ∀ (n : Nat) (R : List Bool), R.length ≤ n → R.getLastD false = false →
    ∀ Q, nz Q = true → nz (false :: true :: Q) = true →
    Sweeps k (true :: false :: true :: Q) R .A 5 ∧ Sweeps k (true :: true :: false :: true :: Q) R .B 5 ∧
      Sweeps k (true :: false :: true :: Q) R .B 5 ∧ Sweeps k (false :: true :: Q) R .D 5 := by
  intro n
  induction n with
  | zero =>
    intro R hR _ Q _ h
    cases R with
    | cons _ _ => cases hR
    | nil =>
      exact ⟨sweep_A_nil k Q h hk, (sweep_B1_nil k Q h hk).mono (by omega),
        (sweep_B2 k Q [] [] h hk (Or.inr ⟨rfl, rfl⟩)).mono (by omega), (sweep_D_nil k Q h hk).mono (by omega)⟩
  | succ n ih =>
    intro R hR hlast Q hQ h
    have hd : nz (false :: true :: false :: true :: true :: Q) = true := hQ
    have hq2 : nz (false :: true :: Q) = true := h
    match R, hR, hlast with
    | [], _, _ =>
      exact ⟨sweep_A_nil k Q h hk, (sweep_B1_nil k Q h hk).mono (by omega),
        (sweep_B2 k Q [] [] h hk (Or.inr ⟨rfl, rfl⟩)).mono (by omega), (sweep_D_nil k Q h hk).mono (by omega)⟩
    | false :: R, hR, hlast =>
      have hl : R.getLastD false = false := by cases R with | nil => rfl | cons _ _ => exact hlast
      have i := ih R (by simp at hR; omega) hl
      refine ⟨Sweeps.pre (Go.of 1 (fun _ => rfl)) (i Q hQ h).2.1 (by simp; omega), ?_,
        (sweep_B2 k Q _ R h hk (Or.inl rfl)).mono (by omega),
        Sweeps.pre (Go.of 3 (fun _ => rfl)) (i Q hQ h).2.2.1 (by simp; omega)⟩
      exact Sweeps.pre (Go.of 11 (fun _ => rfl)) (i (false :: true :: true :: Q) hQ hd).2.2.2 (by simp; omega)
    | [true], _, hlast => cases hlast
    | true :: b :: R, hR, hlast =>
      have hl : (b :: R).getLastD false = false := hlast
      have i := ih (b :: R) (by simp at hR ⊢; omega) hl
      refine ⟨?_, Sweeps.pre (Go.of 1 (fun _ => rfl)) (i (true :: false :: true :: Q) h h).2.2.2 (by simp; omega),
        Sweeps.pre (Go.of 1 (fun _ => rfl)) (i (false :: true :: Q) h h).2.2.2 (by simp; omega),
        Sweeps.pre (Go.of 1 (fun _ => rfl)) (i Q hQ h).1 (by simp; omega)⟩
      cases b with
      | false => exact ⟨k, false :: true :: Q, R, ⟨0, fun _ => rfl⟩, h, by omega, by simp; omega⟩
      | true =>
        have hl2 : R.getLastD false = false := by cases R with | nil => cases hl | cons _ _ => exact hl
        exact Sweeps.pre (Go.of 8 (fun _ => rfl)) (ih R (by simp at hR; omega) hl2 (false :: true :: true :: Q) hQ hd).2.2.2
          (by simp; omega)

/-! ## A zero more at the end of the tail -/

/-- The same word, or one 0 longer. -/
def Pad (R S : List Bool) : Prop := S = R ∨ S = R ++ [false]

theorem Pad.cons {R S : List Bool} (h : Pad R S) (c : Bool) : Pad (c :: R) (c :: S) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem Pad.head {R S : List Bool} (h : Pad R S) : S.headD false = R.headD false := by
  rcases h with rfl | rfl
  · rfl
  · cases R <;> rfl

theorem Pad.tail {R S : List Bool} (h : Pad R S) : Pad R.tail S.tail := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · cases R with
    | nil => exact Or.inl rfl
    | cons c R => exact Or.inr rfl

theorem Pad.len {R S : List Bool} (h : Pad R S) : R.length ≤ S.length := by
  rcases h with rfl | rfl <;> simp

/-- The same outcome, up to such a 0. -/
inductive PadRes : Res → Res → Prop where
  | out : PadRes .out .out
  | halt : PadRes .halt .halt
  | short {L R S q} : Pad R S → PadRes (.short L R q) (.short L S q)
  | done {J R S} : Pad R S → PadRes (.done J R) (.done J S)

theorem run_pad : ∀ f k L R S q, Pad R S → PadRes (run f k L R q) (run f k L S q) := by
  intro f
  induction f with
  | zero => intro k L R S q _; exact .out
  | succ f ih =>
    intro k L R S q h
    unfold run
    rw [h.head]
    have t := h.tail
    revert t
    generalize R.headD false = b
    generalize R.tail = Q
    generalize S.tail = Q'
    intro t
    cases q <;> cases b <;> simp only [] <;>
      first
        | exact ih k _ _ _ _ t
        | exact .halt
        | (cases L with
            | cons c L' => exact ih k L' _ _ _ ((t.cons _).cons _)
            | nil =>
              first
                | (cases k with
                    | zero => exact .short ((t.cons _).cons _)
                    | succ k => exact ih k _ _ _ _ ((t.cons _).cons _))
                | exact ih k _ _ _ _ (t.cons _))
        | (rw [t.head]
           by_cases h : (!Q.headD false && (blk L).isSome) = true
           · rw [ite_eq_left h, ite_eq_left h]; exact .done t.tail
           · rw [ite_eq_right h, ite_eq_right h]
             cases L with
             | cons c L' => exact ih k L' _ _ _ ((t.cons _).cons _)
             | nil => exact ih k _ _ _ _ (t.cons _))

/-! ## One round -/

theorem ones_length (r : Nat) (T : List Bool) : (ones r T).length = r + T.length := by
  induction r with
  | zero => exact (Nat.zero_add _).symm
  | succ r ih => rw [ones, List.length_cons, ih]; omega

theorem Ftab_le (L : List Bool) : Ftab L ≤ 18 := by
  have h : ∀ i, i < 256 → table.getD i 0 ≤ 18 := by decide +kernel
  by_cases hi : code (L.drop (L.length - 7)) < 256
  · exact h _ hi
  · rw [Ftab, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_trans (by decide +kernel) (Nat.le_of_not_lt hi))]
    exact Nat.zero_le _

/-- **The middle of a round**, for `|T| + 59 ≤ 9 (m / 3)`: the blocks last, at least `m / 3 - (|T| + 41) / 9` of them are
left, and the word `R` on the right has at most `(4 |T| + 68) / 3` cells. -/
theorem middle_bound (f m : Nat) (T : List Bool) (h : T.length + 59 ≤ 9 * (m / 3)) :
    middle f m T = .out ∨ ∃ J R, middle f m T = .done J R ∧ 9 * (m / 3) ≤ 9 * J + T.length + 41 ∧
      3 * R.length ≤ 4 * T.length + 68 := by
  have hp := run_pad f (m / 3) [true, false, true, false] (ones (m % 3) T) (ones (m % 3) T ++ [false]) .A (Or.inr rfl)
  have hR : (ones (m % 3) T ++ [false]).length = m % 3 + T.length + 1 := by
    rw [List.length_append, ones_length]; rfl
  obtain ⟨k', P, X, h1, h2, h3, h4⟩ := (sweep (m / 3) (by omega) _ (ones (m % 3) T ++ [false]) (Nat.le_refl _) (by simp)
    [false] rfl rfl).1
  obtain ⟨n, hn⟩ := h1
  rw [hR] at h4
  simp only [List.length_cons, List.length_nil] at h4
  have hm : meas (true :: P) ≤ P.length + 1 + 20 := by
    have a := Ftab_le (true :: P)
    have b := Gtop_le (true :: P)
    rw [meas, List.length_cons]; omega
  have key : run f (m / 3) [true, false, true, false] (ones (m % 3) T ++ [false]) .A = .out ∨ ∃ J R,
      run f (m / 3) [true, false, true, false] (ones (m % 3) T ++ [false]) .A = .done J R ∧
        9 * (m / 3) ≤ 9 * J + T.length + 41 ∧ 3 * R.length ≤ 4 * T.length + 68 := by
    rcases run_split hn f with h | ⟨g, _, h⟩
    · exact Or.inl h
    · rw [h]
      rcases drain_bound g k' P X h2 (by omega) with h | ⟨J, R, h5, h6, h7⟩
      · exact Or.inl h
      · exact Or.inr ⟨J, R, h5, by omega, by omega⟩
  rw [middle]
  rcases key with h | ⟨J, R, h5, h6, h7⟩
  · rw [h] at hp
    generalize run f (m / 3) [true, false, true, false] (ones (m % 3) T) .A = r at hp ⊢
    cases hp; exact Or.inl rfl
  · rw [h5] at hp
    generalize run f (m / 3) [true, false, true, false] (ones (m % 3) T) .A = r at hp ⊢
    cases hp with
    | done hpad => exact Or.inr ⟨J, _, rfl, h6, by have := hpad.len; omega⟩

theorem strip_len : ∀ (R : List Bool) (a : Nat), (strip a R).2.length ≤ R.length
  | [], _ => Nat.le_refl _
  | false :: _, _ => Nat.le_refl _
  | true :: R, a => Nat.le_trans (strip_len R (a + 1)) (Nat.le_succ _)

/-- **One round.**  With m ≥ |T| + 68 the round does not halt, the main run grows by about 4/3 and the tail by at most
about 4/3. -/
theorem round_bound (f m : Nat) (T : List Bool) (h : T.length + 68 ≤ m) :
    round f m T = .out ∨ ∃ m' T', round f m T = .ok m' T' ∧ 4 * m ≤ 3 * m' + 4 * (T.length + 68) ∧
      3 * (T'.length + 68) ≤ 4 * (T.length + 68) := by
  rw [round]
  rcases middle_bound f m T (by omega) with h | ⟨J, R, h1, h2, h3⟩
  · rw [h]; exact Or.inl rfl
  · rw [h1]
    refine Or.inr ⟨_, _, rfl, ?_, ?_⟩
    · omega
    · have := strip_len R 0; omega

theorem round_ne_halt {f m : Nat} {T : List Bool} (h : T.length + 68 ≤ m) : round f m T ≠ .halt := by
  rcases round_bound f m T h with h | ⟨m', T', h, _⟩ <;> rw [h] <;> intro e <;> cases e

/-- **Where it can halt.**  If the machine halts from blank tape, then some round of the run starts with a tail `T` that is
as long as its main run `m`, up to 68 cells. -/
theorem halts_needs_long_tail (h : HaltsFromBlank) :
    ∃ f n m T, rounds f n 11 T₀ = .ok m T ∧ m < T.length + 68 := by
  obtain ⟨f, n, hn⟩ := halts_iff.1 h
  suffices H : ∀ n m T, rounds f n m T = .halt →
      ∃ i m' T', rounds f i m T = .ok m' T' ∧ round f m' T' = .halt by
    obtain ⟨i, m, T, h1, h2⟩ := H n 11 T₀ hn
    exact ⟨f, i, m, T, h1, Nat.lt_of_not_le fun h => round_ne_halt h h2⟩
  intro n
  induction n with
  | zero => intro m T h; cases h
  | succ n ih =>
    intro m T h
    rw [rounds] at h
    cases hr : round f m T with
    | halt => exact ⟨0, m, T, rfl, hr⟩
    | out => rw [hr] at h; cases h
    | ok m₁ T₁ =>
      rw [hr] at h
      obtain ⟨i, m', T', h1, h2⟩ := ih m₁ T₁ h
      exact ⟨i + 1, m', T', by rw [rounds, hr]; exact h1, h2⟩

/-! ## Many rounds -/

/-- **The quotient m / (|T| + 68) drops by at most 1 in a round.**  If it is at least N + 1, the next N rounds do not
halt, and m grows by almost (4/3)^N. -/
theorem rounds_bound (f : Nat) : ∀ N m T, (N + 1) * (T.length + 68) ≤ m →
    rounds f N m T = .out ∨ ∃ m' T', rounds f N m T = .ok m' T' ∧ T'.length + 68 ≤ m' ∧
      4 ^ N * m ≤ 3 ^ N * m' + 4 ^ N * (N * (T.length + 68)) := by
  intro N
  induction N with
  | zero => intro m T h; exact Or.inr ⟨m, T, rfl, by omega, by omega⟩
  | succ N ih =>
    intro m T h
    generalize hz : T.length + 68 = z at h
    have e1 : (N + 1 + 1) * z = N * z + z + z := by rw [Nat.add_mul, Nat.add_mul]; omega
    rw [e1] at h
    rcases round_bound f m T (by omega) with h1 | ⟨m₁, T₁, h1, h2, h3⟩
    · left; rw [rounds, h1]; rfl
    · rw [hz] at h2 h3
      generalize hz₁ : T₁.length + 68 = z₁ at h3
      have e2 : 3 * (N * z₁) ≤ 4 * (N * z) := by
        rw [Nat.mul_left_comm, Nat.mul_left_comm 4]; exact Nat.mul_le_mul_left _ h3
      have h4 : (N + 1) * z₁ ≤ m₁ := by rw [Nat.add_mul]; omega
      rw [rounds, h1]
      show rounds f N m₁ T₁ = .out ∨ _
      rcases ih m₁ T₁ (by rw [hz₁]; exact h4) with h5 | ⟨m', T', h5, h6, h7⟩
      · exact Or.inl h5
      · refine Or.inr ⟨m', T', h5, h6, ?_⟩
        rw [hz₁] at h7
        have e3 : 4 ^ N * (3 * m₁) ≤ 3 * (3 ^ N * m') + 4 ^ N * (4 * (N * z)) := by
          have a : 4 ^ N * (3 * m₁) = 3 * (4 ^ N * m₁) := Nat.mul_left_comm _ _ _
          have b : 3 * (4 ^ N * (N * z₁)) = 4 ^ N * (3 * (N * z₁)) := Nat.mul_left_comm _ _ _
          have c := Nat.mul_le_mul_left (4 ^ N) e2
          omega
        have e4 := Nat.mul_le_mul_left (4 ^ N) h2
        rw [Nat.mul_add] at e4
        have a : 4 ^ (N + 1) * m = 4 ^ N * (4 * m) := by rw [Nat.pow_succ, Nat.mul_assoc]
        have b : 3 ^ (N + 1) * m' = 3 * (3 ^ N * m') := by rw [Nat.pow_succ, Nat.mul_comm (3 ^ N) 3, Nat.mul_assoc]
        have c : 4 ^ (N + 1) * ((N + 1) * z) = 4 ^ N * (4 * (N * z)) + 4 ^ N * (4 * z) := by
          rw [Nat.pow_succ, Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add]
        rw [a, b, c]; omega

/-- If the map gives no result with `f` steps in hand, the machine makes `f` steps. -/
theorem rounds_out (f : Nat) : ∀ n m T, rounds f n m T = .out → ∃ d, steps f (S m T) = some d := by
  intro n
  induction n with
  | zero => intro m T h; cases h
  | succ n ih =>
    intro m T h
    have hs := round_spec f m T
    rw [rounds] at h
    cases hr : round f m T with
    | halt => rw [hr] at h; cases h
    | out =>
      rw [hr] at hs
      obtain ⟨d, hd⟩ := hs
      exact steps_le trans hd
    | ok m₁ T₁ =>
      rw [hr] at h
      obtain ⟨d, hd⟩ := ih m₁ T₁ h
      exact ReachGe.runs trans (((round_pos hr).trans trans (ReachGe.of_steps trans hd)).mono trans (by omega))

/-- With m ≥ |T| + 68 there are at least m steps to come. -/
theorem steps_ge (m : Nat) (T : List Bool) (h : T.length + 68 ≤ m) : ∃ d, steps m (S m T) = some d := by
  rcases middle_bound m m T (by omega) with h1 | ⟨J, R, h1, h2, _⟩
  · exact rounds_out m 1 m T (by rw [rounds, round, h1]; rfl)
  · have h3 := run_spec m (m / 3) [true, false, true, false] (ones (m % 3) T) .A
    rw [middle] at h1
    rw [h1] at h3
    refine ReachGe.runs trans ((((to_middle m T).trans trans h3).trans trans (finish J R)).mono trans ?_)
    have a : 5 ≤ J := by omega
    have b := Nat.mul_le_mul_right J a
    rw [Nat.pow_two]; omega

/-- **No halt for 2^j steps** from the start of a round with m ≥ (3 j + 1) (|T| + 68). -/
theorem no_halt_of_ratio (j m : Nat) (T : List Bool) (h : (3 * j + 1) * (T.length + 68) ≤ m) :
    ∃ d, steps (2 ^ j) (S m T) = some d := by
  rcases rounds_bound (2 ^ j) (3 * j) m T h with h1 | ⟨m', T', h1, h2, h3⟩
  · exact rounds_out _ _ _ _ h1
  · have hs := rounds_spec (2 ^ j) (3 * j) m T
    rw [h1] at hs
    refine ReachGe.runs trans ((hs.trans trans (ReachGe.of_steps trans (steps_ge m' T' h2).choose_spec)).mono trans ?_)
    -- 2^j ≤ m', since 4^(3j) ≤ 3^(3j) m' and 3^(3j) 2^j ≤ 4^(3j)
    have e1 : 4 ^ (3 * j) ≤ 3 ^ (3 * j) * m' := by
      rw [Nat.add_mul, Nat.one_mul] at h
      have a := Nat.mul_le_mul_left (4 ^ (3 * j)) h
      rw [Nat.mul_add] at a
      have b : 4 ^ (3 * j) * 1 ≤ 4 ^ (3 * j) * (T.length + 68) := Nat.mul_le_mul_left _ (by omega)
      omega
    have e2 : 3 ^ (3 * j) * 2 ^ j ≤ 4 ^ (3 * j) := by
      rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by decide) _
    exact Nat.le_trans (Nat.le_of_mul_le_mul_left (Nat.le_trans e2 e1) (Nat.pow_pos (by decide))) (Nat.le_add_left _ _)

/-- 2^t rounds are passed, and the quotient is then at least 3 j + 1. -/
def ratioOK (f t j : Nat) : Bool :=
  match fast f t 11 T₀ with
  | .ok m T => decide ((3 * j + 1) * (T.length + 68) ≤ m)
  | _ => false

theorem no_halt_of_ratioOK {f t j : Nat} (h : ratioOK f t j = true) : ∃ d, steps (2 ^ j) init = some d := by
  rw [ratioOK] at h
  cases hf : fast f t 11 T₀ with
  | halt => rw [hf] at h; cases h
  | out => rw [hf] at h; cases h
  | ok m T =>
    rw [hf] at h
    have h₁ := rounds_spec f (2 ^ t) 11 T₀
    rw [cores_rounds f _ _ _ _ _ (fast_sound f t _ _ _ _ hf)] at h₁
    obtain ⟨d, hd⟩ := no_halt_of_ratio j m T (of_decide_eq_true h)
    exact ReachGe.runs trans ((((ReachGe.of_steps trans blank_start).trans trans h₁).trans trans
      (ReachGe.of_steps trans hd)).mono trans (Nat.le_add_left _ _))

/-- The exponent in `no_halt_kernel`. -/
def j₀ : Nat := 10 ^ 30

/-- **No halt in the first 2^(10^30) steps**, by Lean's kernel alone (256 rounds, then the bound). -/
theorem no_halt_kernel : ∃ d, steps (2 ^ j₀) init = some d :=
  no_halt_of_ratioOK (f := 10000) (t := 8) (j := j₀) (by decide +kernel)

end H30875
