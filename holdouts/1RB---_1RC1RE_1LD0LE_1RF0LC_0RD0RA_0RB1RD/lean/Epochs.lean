import StackTime

/-!
# Whole epochs, and leaps over 2^d of them

An epoch starts at a stack `(x, 3) :: P`: a counter of `x` ones above a word `P` (a short list of levels).  `epoch P x`
is the next such stack.  What happens to `P` depends only on `x mod 3`, and the counter grows by ten for every three
ones: `epoch_shift`.  So `3^k * z` more ones at the start give `10^k * z` more after `k` epochs (`iter_shift`), and
`leap` makes `2^d` epochs by splitting the counter as `y + 3^k * z`, with `k` half of the epochs, and working on `y`.
`leap_spec`: that is `2^d` times `epoch`.

`halt_after`: if the machine reaches an epoch start and `leap` ends with a counter of more than `3 * 10^B` ones, a halt
comes after more than `10^(2B)` steps, since the trips of the next epoch alone take that long.
-/

namespace H47099

open TM

/-! ## A carry with more units on level 1 -/

theorem descend_regs : ∀ (s : List Lv) (m : Nat) (rs : List Nat) (bt : Bot) (out : List Nat),
    descend m s rs = some (bt, out) → ∃ pre, out = pre ++ rs ∧ ∀ rs', descend m s rs' = some (bt, pre ++ rs') := by
  intro s
  induction s with
  | nil =>
    intro m rs bt out h
    match m, h with
    | b + 1, h =>
      simp only [descend, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[b], rfl, fun _ => rfl⟩
  | cons l s ih =>
    intro m rs bt out h
    obtain ⟨n, c⟩ := l
    match m, h with
    | b + 1, h =>
      simp only [descend] at h ⊢
      by_cases h2 : n = 2
      · simp only [h2, ite_true] at h ⊢
        by_cases hc : c = 0
        · simp [hc] at h
        · simp only [hc, ite_false] at h ⊢
          obtain ⟨pre, rfl, hp⟩ := ih c (b :: rs) bt out h
          exact ⟨pre ++ [b], by simp, fun rs' => by rw [hp]; simp⟩
      · by_cases h0 : n = 0
        · simp only [h0, show (0 : Nat) ≠ 2 by decide, ite_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨[b], rfl, fun _ => ⟨rfl, rfl⟩⟩
        · by_cases h3 : 3 ≤ n
          · simp only [h2, h0, h3, ite_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h ⊢
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨[b], rfl, fun _ => ⟨rfl, rfl⟩⟩
          · simp [h2, h0, h3] at h

/-- The region of level 1 is the last one, and only it feels the size of level 1. -/
theorem descend_shift (s : List Lv) (b w : Nat) (bt : Bot) (out : List Nat) (h : descend (b + 1) s [] = some (bt, out)) :
    ∃ pre, out = pre ++ [b] ∧ descend (b + w + 1) s [] = some (bt, pre ++ [b + w]) := by
  match s with
  | [] =>
    simp only [descend, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, rfl, rfl⟩
  | (n, c) :: s =>
    simp only [descend] at h ⊢
    by_cases h2 : n = 2
    · simp only [h2, ite_true] at h ⊢
      by_cases hc : c = 0
      · simp [hc] at h
      · simp only [hc, ite_false] at h ⊢
        obtain ⟨pre, rfl, hp⟩ := descend_regs s c [b] bt out h
        exact ⟨pre, rfl, hp _⟩
    · by_cases h0 : n = 0
      · simp only [h0, show (0 : Nat) ≠ 2 by decide, ite_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], rfl, rfl, rfl⟩
      · by_cases h3 : 3 ≤ n
        · simp only [h2, h0, h3, ite_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨[], rfl, rfl, rfl⟩
        · simp [h2, h0, h3] at h

theorem retAll_shift (b w : Nat) : ∀ (rs : List Nat) (done : List Lv) (i : Nat) (s' : List Lv),
    retAll done i (rs ++ [b]) = some s' →
    ∃ x P, s' = (x, 3) :: P ∧ retAll done i (rs ++ [b + w]) = some ((x + 2 * w, 3) :: P) := by
  intro rs
  induction rs with
  | nil =>
    intro done i s' h
    simp only [List.nil_append, retAll] at h ⊢
    by_cases hb : 5 ≤ b
    · simp only [hb, ite_true, Option.some.injEq] at h
      subst h
      refine ⟨_, _, rfl, ?_⟩
      rw [ite_eq_left (by omega), show 2 * (b + w - 5) + 6 = 2 * (b - 5) + 6 + 2 * w by omega]
    · simp [hb] at h
  | cons r rs ih =>
    intro done i s' h
    match rs, ih, h with
    | [], ih, h =>
      simp only [List.cons_append, List.nil_append, retAll] at h ⊢
      by_cases hr : 5 ≤ r
      · simp only [hr, ite_true] at h ⊢
        exact ih _ _ _ h
      · simp [hr] at h
    | r' :: rs, ih, h =>
      simp only [List.cons_append, retAll] at h ⊢
      by_cases hr : 5 ≤ r
      · simp only [hr, ite_true] at h ⊢
        exact ih _ _ _ h
      · simp [hr] at h

/-- `w` more units on level 1 give `2 w` more ones, and change nothing else. -/
theorem carry_shift (a w : Nat) (s s' : List Lv) (h : carry a s = some s') :
    ∃ x P, s' = (x, 3) :: P ∧ carry (a + w) s = some ((x + 2 * w, 3) :: P) := by
  unfold carry at h ⊢
  split at h
  · cases h
  · rename_i bt rs hd
    obtain ⟨pre, rfl, hd'⟩ := descend_shift s (a + 5) w bt rs hd
    rw [show a + w + 6 = a + 5 + w + 1 by omega, hd']
    split at h
    · cases h
    · rename_i done i rs' hb
      match pre, hb with
      | [], hb =>
        match bt, hb with
        | .trip n c t, hb =>
          simp only [List.nil_append, bot, show 4 ≤ a + 5 by omega, show 4 ≤ a + 5 + w by omega, ite_true,
            Option.some.injEq, Prod.mk.injEq] at hb ⊢
          obtain ⟨rfl, rfl, rfl⟩ := hb
          simp only [retAll, Option.some.injEq] at h ⊢
          exact ⟨_, _, h.symm, by rw [show 2 * (a + 5 + w - 3) + 6 = 2 * (a + 5 - 3) + 6 + 2 * w by omega]⟩
        | .zero c t, hb =>
          simp only [List.nil_append, bot, show 5 ≤ a + 5 by omega, show 5 ≤ a + 5 + w by omega, ite_true,
            Option.some.injEq, Prod.mk.injEq] at hb ⊢
          obtain ⟨rfl, rfl, rfl⟩ := hb
          simp only [retAll, Option.some.injEq] at h ⊢
          exact ⟨_, _, h.symm, by rw [show 2 * (a + 5 + w - 5) + 6 = 2 * (a + 5 - 5) + 6 + 2 * w by omega]⟩
      | r :: pre, hb =>
        have e : bot bt (r :: pre ++ [a + 5 + w]) = some (done, i, pre ++ [a + 5 + w]) ∧ rs' = pre ++ [a + 5] := by
          match bt, hb with
          | .trip n c t, hb =>
            simp only [List.cons_append, bot] at hb ⊢
            by_cases hr : 4 ≤ r
            · simp only [hr, ite_true, Option.some.injEq, Prod.mk.injEq] at hb ⊢
              exact ⟨⟨hb.1, hb.2.1, trivial⟩, hb.2.2.symm⟩
            · simp [hr] at hb
          | .zero c t, hb =>
            simp only [List.cons_append, bot] at hb ⊢
            by_cases hr : 5 ≤ r
            · simp only [hr, ite_true, Option.some.injEq, Prod.mk.injEq] at hb ⊢
              exact ⟨⟨hb.1, hb.2.1, trivial⟩, hb.2.2.symm⟩
            · simp [hr] at hb
        simp only [e.1]
        rw [e.2] at h
        exact retAll_shift (a + 5) w pre done i s' h

/-! ## The epoch map -/

/-- An epoch start: the word `P` below, the counter `x`. -/
abbrev Ep := List Lv × Nat

/-- The end of an epoch, level 1 having `r` ones and `M` units: `r = 0` rebuilds it, `r = 2` is a carry. -/
def finish : Nat → Nat → List Lv → Option Ep
  | 0, m + 4, s =>
    match glue (2 * m + 14) 3 s with
    | (x, _) :: P => some (P, x)
    | [] => none
  | 2, a + 7, s =>
    match carry a s with
    | some ((x, _) :: P) => some (P, x)
    | _ => none
  | _, _, _ => none

/-- From the stack `(n, M) :: s`: all trips of level 1, and the end of the epoch.  A single 1 left over makes level 1 part
of level 2, whose trips follow. -/
def settle : Nat → Nat → List Lv → Option Ep
  | n, M, [] => if n % 3 = 1 then finish 0 (M + 5 * (n / 3) + 1) [] else finish (n % 3) (M + 5 * (n / 3)) []
  | n, M, (n', m') :: s =>
    if n % 3 = 1 then settle n' (m' + (M + 5 * (n / 3)) + 1) s else finish (n % 3) (M + 5 * (n / 3)) ((n', m') :: s)

/-- One epoch. -/
def epoch (e : Ep) : Option Ep := settle e.2 3 e.1

/-- `k` epochs. -/
def iter : Nat → Ep → Option Ep
  | 0, e => some e
  | k + 1, e => (epoch e).bind (iter k)

/-- The stack at an epoch start. -/
def ES (e : Ep) : Config := SC ((e.2, 3) :: e.1)

/-! ### It is what the machine does -/

/-- `c` reaches `c'` (in any number of steps, zero included). -/
def Rch (c c' : Config) : Prop := ∃ n, steps n c = some c'

theorem Rch.trans {a b c : Config} (h₁ : Rch a b) (h₂ : Rch b c) : Rch a c :=
  let ⟨_, h⟩ := h₁; let ⟨_, h'⟩ := h₂; ⟨_, steps_seq H47099.trans h h'⟩

theorem Rch.of_plus {a b : Config} (h : Plus H47099.trans a b) : Rch a b := let ⟨n, h⟩ := h; ⟨n + 1, h⟩

theorem glue_three (k : Nat) (s : List Lv) : ∃ x P, glue k 3 s = (x, 3) :: P := by
  match s with
  | [] => exact ⟨_, _, rfl⟩
  | (n, 0) :: a => exact ⟨_, _, rfl⟩
  | (n, m + 1) :: a => exact ⟨_, _, rfl⟩

theorem finish_sound (r M : Nat) (s : List Lv) (e : Ep) (h : finish r M s = some e) : Rch (SC ((r, M) :: s)) (ES e) := by
  unfold finish at h
  split at h
  · rename_i m
    obtain ⟨x, P, hg⟩ := glue_three (2 * m + 14) s
    rw [hg] at h
    cases h
    exact Rch.of_plus (phi_sound _ _ (by rw [← hg]; rfl))
  · rename_i a
    split at h
    · rename_i x u P hc
      obtain ⟨x', P', he, _⟩ := carry_shift a 0 s _ hc
      cases he
      cases h
      exact Rch.of_plus (phi_sound _ _ hc)
    · cases h
  · cases h

theorem trips_rch (n M : Nat) (s : List Lv) (hM : 1 ≤ M) :
    Rch (SC ((n, M) :: s)) (SC ((n % 3, M + 5 * (n / 3)) :: s)) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rcases Nat.lt_or_ge n 3 with hn | hn
  · exact ⟨0, by rw [Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn]; rfl⟩
  · have h := trips (n / 3 - 1) (n % 3) m s
    rw [show 3 * (n / 3 - 1) + n % 3 + 3 = n by omega, show m + 6 + 5 * (n / 3 - 1) = m + 1 + 5 * (n / 3) by omega] at h
    exact Rch.of_plus h

theorem settle_sound : ∀ (s : List Lv) (n M : Nat) (e : Ep), 1 ≤ M → settle n M s = some e →
    Rch (SC ((n, M) :: s)) (ES e) := by
  intro s
  induction s with
  | nil =>
    intro n M e hM h
    refine (trips_rch n M [] hM).trans ?_
    simp only [settle] at h
    split at h
    · rename_i h1
      rw [h1, ← SC_bump]
      exact finish_sound _ _ _ _ h
    · exact finish_sound _ _ _ _ h
  | cons l s ih =>
    intro n M e hM h
    obtain ⟨n', m'⟩ := l
    refine (trips_rch n M _ hM).trans ?_
    simp only [settle] at h
    split at h
    · rename_i h1
      rw [h1, ← SC_bump]
      exact ih n' _ e (by omega) h
    · exact finish_sound _ _ _ _ h

theorem epoch_sound (e e' : Ep) (h : epoch e = some e') : Rch (ES e) (ES e') := settle_sound _ _ _ _ (by omega) h

theorem iter_sound : ∀ (k : Nat) (e e' : Ep), iter k e = some e' → Rch (ES e) (ES e') := by
  intro k
  induction k with
  | zero => intro e e' h; cases h; exact ⟨0, rfl⟩
  | succ k ih =>
    intro e e' h
    simp only [iter] at h
    cases h1 : epoch e with
    | none => rw [h1] at h; cases h
    | some e₁ => rw [h1] at h; exact (epoch_sound e e₁ h1).trans (ih e₁ e' h)

/-! ### Three more ones give ten more -/

theorem finish_shift (r M w : Nat) (s P : List Lv) (x : Nat) (h : finish r M s = some (P, x)) :
    finish r (M + w) s = some (P, x + 2 * w) := by
  unfold finish at h
  split at h
  · rename_i m
    rw [show m + 4 + w = m + w + 4 by omega]
    match s, h with
    | [], h =>
      simp only [glue, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [finish, glue, Option.some.injEq, Prod.mk.injEq, true_and]; omega
    | (n, 0) :: a, h =>
      simp only [glue, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [finish, glue, Option.some.injEq, Prod.mk.injEq, true_and]; omega
    | (n, m' + 1) :: a, h =>
      simp only [glue, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [finish, glue, Option.some.injEq, Prod.mk.injEq, true_and]; omega
  · rename_i a
    rw [show a + 7 + w = a + w + 7 by omega]
    split at h
    · rename_i x' u P' hc
      obtain ⟨x₁, P₁, he, hc'⟩ := carry_shift a w s _ hc
      cases he
      cases h
      simp only [finish, hc']
    · cases h
  · cases h

theorem settle_shift : ∀ (s : List Lv) (n M w : Nat) (P : List Lv) (x : Nat), settle n M s = some (P, x) →
    settle n (M + w) s = some (P, x + 2 * w) := by
  intro s
  induction s with
  | nil =>
    intro n M w P x h
    simp only [settle] at h ⊢
    split at h
    · rename_i h1; rw [ite_eq_left h1, show M + w + 5 * (n / 3) + 1 = M + 5 * (n / 3) + 1 + w by omega]; exact finish_shift _ _ w _ _ _ h
    · rename_i h1; rw [ite_eq_right h1, show M + w + 5 * (n / 3) = M + 5 * (n / 3) + w by omega]; exact finish_shift _ _ w _ _ _ h
  | cons l s ih =>
    intro n M w P x h
    obtain ⟨n', m'⟩ := l
    simp only [settle] at h ⊢
    split at h
    · rename_i h1; rw [ite_eq_left h1, show m' + (M + w + 5 * (n / 3)) + 1 = m' + (M + 5 * (n / 3)) + 1 + w by omega]; exact ih _ _ w _ _ h
    · rename_i h1; rw [ite_eq_right h1, show M + w + 5 * (n / 3) = M + 5 * (n / 3) + w by omega]; exact finish_shift _ _ w _ _ _ h

theorem settle_three (s : List Lv) (n M z : Nat) : settle (n + 3 * z) M s = settle n (M + 5 * z) s := by
  cases s with
  | nil =>
    simp only [settle]
    rw [show (n + 3 * z) % 3 = n % 3 by omega, show M + 5 * ((n + 3 * z) / 3) = M + 5 * z + 5 * (n / 3) by omega]
  | cons l s =>
    obtain ⟨n', m'⟩ := l
    simp only [settle]
    rw [show (n + 3 * z) % 3 = n % 3 by omega, show M + 5 * ((n + 3 * z) / 3) = M + 5 * z + 5 * (n / 3) by omega]

theorem epoch_shift (P P' : List Lv) (x x' z : Nat) (h : epoch (P, x) = some (P', x')) :
    epoch (P, x + 3 * z) = some (P', x' + 10 * z) := by
  show settle (x + 3 * z) 3 P = _
  rw [settle_three, settle_shift P x 3 (5 * z) P' x' h, show 2 * (5 * z) = 10 * z by omega]

theorem iter_shift : ∀ (k : Nat) (P P' : List Lv) (x x' z : Nat), iter k (P, x) = some (P', x') →
    iter k (P, x + 3 ^ k * z) = some (P', x' + 10 ^ k * z) := by
  intro k
  induction k with
  | zero =>
    intro P P' x x' z h
    cases h
    simp [iter]
  | succ k ih =>
    intro P P' x x' z h
    simp only [iter] at h ⊢
    cases h1 : epoch (P, x) with
    | none => rw [h1] at h; cases h
    | some e₁ =>
      obtain ⟨P₁, x₁⟩ := e₁
      rw [h1] at h
      rw [show 3 ^ (k + 1) * z = 3 * (3 ^ k * z) by rw [Nat.pow_succ, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc],
        epoch_shift P P₁ x x₁ _ h1]
      show iter k (P₁, x₁ + 10 * (3 ^ k * z)) = _
      rw [show 10 * (3 ^ k * z) = 3 ^ k * (10 * z) by rw [Nat.mul_left_comm], ih P₁ P' x₁ x' (10 * z) h,
        show 10 ^ k * (10 * z) = 10 ^ (k + 1) * z by rw [Nat.pow_succ, Nat.mul_assoc]]

theorem iter_add : ∀ (j k : Nat) (e e₁ e₂ : Ep), iter j e = some e₁ → iter k e₁ = some e₂ → iter (j + k) e = some e₂ := by
  intro j
  induction j with
  | zero => intro k e e₁ e₂ h h'; cases h; rw [Nat.zero_add]; exact h'
  | succ j ih =>
    intro k e e₁ e₂ h h'
    rw [show j + 1 + k = (j + k) + 1 by omega]
    simp only [iter] at h ⊢
    cases h1 : epoch e with
    | none => rw [h1] at h; cases h
    | some e₀ => rw [h1] at h; exact ih k e₀ e₁ e₂ h h'

/-! ## Leaps -/

/-- `f` on a counter with the multiple `t * z` taken off, which comes back as `u * z`.  At least 100 ones are left. -/
def split (t u : Nat) (f : Ep → Option Ep) (e : Ep) : Option Ep :=
  if e.2 < t + 100 then f e
  else
    let z := (e.2 - 100) / t
    match f (e.1, e.2 - t * z) with
    | some (P, y) => some (P, y + u * z)
    | none => none

/-- `2^d` epochs, with the powers `(3^(2^(d-1)), 10^(2^(d-1)))`, ..., `(3, 10)` given. -/
def leap : List (Nat × Nat) → Ep → Option Ep
  | [], e => epoch e
  | (t, u) :: ps, e =>
    match split t u (leap ps) e with
    | some e₁ => split t u (leap ps) e₁
    | none => none

def powers : Nat → List (Nat × Nat)
  | 0 => []
  | d + 1 =>
    match powers d with
    | [] => [(3, 10)]
    | (t, u) :: ps => (t * t, u * u) :: (t, u) :: ps

theorem powers_succ (d : Nat) : powers (d + 1) = (3 ^ 2 ^ d, 10 ^ 2 ^ d) :: powers d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h : powers (d + 1 + 1) = match powers (d + 1) with
      | [] => [(3, 10)]
      | (t, u) :: ps => (t * t, u * u) :: (t, u) :: ps := rfl
    rw [h, ih]
    simp only [← Nat.pow_add, show 2 ^ d + 2 ^ d = 2 ^ (d + 1) by rw [Nat.pow_succ]; omega]

theorem split_spec (k : Nat) (f : Ep → Option Ep) (hf : ∀ e e', f e = some e' → iter k e = some e') (e e' : Ep)
    (h : split (3 ^ k) (10 ^ k) f e = some e') : iter k e = some e' := by
  unfold split at h
  split at h
  · exact hf _ _ h
  · rename_i hlt
    obtain ⟨P, x⟩ := e
    simp only at h hlt
    split at h
    · rename_i P' y hy
      cases h
      have hs := iter_shift k P P' _ y ((x - 100) / 3 ^ k) (hf _ _ hy)
      have hle : 3 ^ k * ((x - 100) / 3 ^ k) ≤ x - 100 := Nat.mul_div_le _ _
      rwa [Nat.sub_add_cancel (by omega)] at hs
    · cases h

theorem leap_spec : ∀ (d : Nat) (e e' : Ep), leap (powers d) e = some e' → iter (2 ^ d) e = some e' := by
  intro d
  induction d with
  | zero =>
    intro e e' h
    have h : epoch e = some e' := h
    simp [iter, h]
  | succ d ih =>
    intro e e' h
    rw [powers_succ] at h
    simp only [leap] at h
    split at h
    · rename_i e₁ h1
      have a := iter_add _ _ _ _ _ (split_spec _ _ ih _ _ h1) (split_spec _ _ ih _ _ h)
      rwa [show 2 ^ d + 2 ^ d = 2 ^ (d + 1) by rw [Nat.pow_succ]; omega] at a
    · cases h

/-! ## Time -/

/-- `k + 1` trips take at least `15 k (k + 1)` steps. -/
theorem trips_time (k : Nat) : ∀ (n m : Nat) (s : List Lv),
    PlusGe (15 * (k * (k + 1))) (SC ((3 * k + n + 3, m + 1) :: s)) (SC ((n, m + 6 + 5 * k) :: s)) := by
  induction k with
  | zero =>
    intro n m s
    exact PlusGe.of_steps (trip1 n m s) (by rw [show 3 * 0 + n + 3 = n + 3 by omega]) rfl (by omega) (by omega)
  | succ k ih =>
    intro n m s
    have h1 := ih (n + 3) m s
    rw [show 3 * k + (n + 3) + 3 = 3 * (k + 1) + n + 3 by omega, show m + 6 + 5 * k = m + 5 + 5 * k + 1 by omega] at h1
    have h2 : PlusGe (6 * (m + 5 + 5 * k) + 45) (SC ((n + 3, m + 5 + 5 * k + 1) :: s)) (SC ((n, m + 6 + 5 * (k + 1)) :: s)) :=
      PlusGe.of_steps (trip1 n (m + 5 + 5 * k) s) rfl
        (by rw [show m + 5 + 5 * k + 6 = m + 6 + 5 * (k + 1) by omega]) (Nat.le_refl _) (by omega)
    obtain ⟨t, ht, h0, hs⟩ := h1.trans h2
    refine ⟨t, Nat.le_trans ?_ ht, h0, hs⟩
    have e1 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by rw [Nat.mul_comm, Nat.add_mul]; simp only [Nat.add_mul]; omega
    omega

/-- The evaluated check: `2^d` epochs from the counter `x` on an empty word succeed, and end with at least
`3 * 10^B + 3` ones. -/
def far (d x B : Nat) : Bool :=
  match leap (powers d) ([], x) with
  | some (_, y) => decide (3 * 10 ^ B + 3 ≤ y)
  | none => false

/-- **Halting time by leaps.** -/
theorem halt_after {c₀ : Config} {t₀ x d B : Nat} (h₀ : steps t₀ c₀ = some (SC [(x, 3)])) (h : far d x B = true)
    {N : Nat} {ch : Config} (hN : steps N c₀ = some ch) (hh : step ch = none) : 10 ^ (2 * B) < N := by
  unfold far at h
  split at h
  · rename_i P y hl
    have hy := of_decide_eq_true h
    obtain ⟨t₁, h₁⟩ := iter_sound _ _ _ (leap_spec d _ _ hl)
    have hk := trips_time (y / 3 - 1) (y % 3) 2 P
    rw [show 3 * (y / 3 - 1) + y % 3 + 3 = y by omega] at hk
    obtain ⟨t₂, ht₂, _, h₂⟩ := hk
    have hc := steps_seq trans (steps_seq trans h₀ h₁) h₂
    have hB : 10 ^ B ≤ y / 3 - 1 := by omega
    have hsq : 10 ^ (2 * B) ≤ (y / 3 - 1) * (y / 3 - 1 + 1) := by
      rw [show 2 * B = B + B by omega, Nat.pow_add]
      exact Nat.mul_le_mul hB (by omega)
    have hpos : 0 < 10 ^ (2 * B) := Nat.pow_pos (by decide)
    rcases Nat.lt_or_ge N (t₀ + t₁ + t₂) with hlt | hge
    · have e := steps_halt H47099.trans hN hh (t₀ + t₁ + t₂ - N - 1)
      rw [show N + (t₀ + t₁ + t₂ - N - 1 + 1) = t₀ + t₁ + t₂ by omega, hc] at e
      cases e
    · omega
  · cases h

/-! ## The four machines -/

theorem steps_via {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) (f : Config → Cfg Q)
    (hf : ∀ c, TM.step δ (f c) = (step c).map f) (n : Nat) (c : Config) : TM.steps δ n (f c) = (steps n c).map f := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [TM.steps, hf c]
    cases h : step c with
    | none => rw [show TM.step H47099.trans c = none from h]; rfl
    | some c' => rw [show TM.step H47099.trans c = some c' from h]; exact ih c'

/-- `halt_after` for a machine `δ` that runs as this table does, through `f`. -/
theorem halt_via {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) (f : Config → Cfg Q)
    (hf : ∀ c, TM.step δ (f c) = (step c).map f) {c₀ : Config} {t₀ x d B : Nat}
    (h₀ : steps t₀ c₀ = some (SC [(x, 3)])) (h : far d x B = true) {N : Nat} {ch : Cfg Q}
    (hN : TM.steps δ N (f c₀) = some ch) (hh : TM.step δ ch = none) : 10 ^ (2 * B) < N := by
  rw [steps_via δ f hf] at hN
  rcases hs : steps N c₀ with _ | e
  · rw [hs] at hN; cases hN
  · rw [hs] at hN
    cases hN
    rw [hf e] at hh
    rcases he : step e with _ | e'
    · exact halt_after h₀ h hs he
    · rw [he] at hh; cases hh

/-- 1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD: its first epoch starts with 8 ones. -/
theorem time78977 {d B : Nat} (h : far d 8 B = true) {N : Nat} {ch : Cfg H78977.St}
    (hN : TM.steps H78977.trans N (blankCfg .A) = some ch) (hh : TM.step H78977.trans ch = none) : 10 ^ (2 * B) < N :=
  halt_via H78977.trans (renameCfg to78977) (step_renameCfg trans H78977.trans to78977 iso78977) blankF h hN hh

/-- 1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---: its first epoch starts with 4 ones. -/
theorem time47099 {d B : Nat} (h : far d 4 B = true) {N : Nat} {ch : Config}
    (hN : steps N (blankCfg .A) = some ch) (hh : step ch = none) : 10 ^ (2 * B) < N :=
  halt_after blankA h hN hh

/-- 1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---: its first epoch starts with 28 ones. -/
theorem time116343 {d B : Nat} (h : far d 28 B = true) {N : Nat} {ch : Cfg H116343.St}
    (hN : TM.steps H116343.trans N (blankCfg .A) = some ch) (hh : TM.step H116343.trans ch = none) :
    10 ^ (2 * B) < N := by
  obtain ⟨n, hn⟩ := phi_sound [(0, 11)] [(28, 3)] rfl
  exact halt_via H116343.trans (renameCfg to116343) (step_renameCfg trans H116343.trans to116343 iso116343)
    (steps_seq trans blankC hn) h hN hh

/-- 1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---: its first epoch starts with 12 ones. -/
theorem time145615 {d B : Nat} (h : far d 12 B = true) {N : Nat} {ch : Cfg H145615.St}
    (hN : TM.steps H145615.trans N (blankCfg .A) = some ch) (hh : TM.step H145615.trans ch = none) :
    10 ^ (2 * B) < N := by
  have e : (blankCfg .A : Cfg H145615.St) = mirrorCfg to145615 (blankCfg .D) := by rw [mirrorCfg_blank]; rfl
  rw [e] at hN
  exact halt_via H145615.trans (mirrorCfg to145615) (step_mirrorCfg trans H145615.trans to145615 iso145615) blankD h hN hh

end H47099
