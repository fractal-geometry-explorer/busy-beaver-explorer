import Blocks

/-!
# A whole block of zeros in one jump

Every block of zeros is born with a fresh head block on it, `(q, r) = (1, 0)`, and as long as it lasts the block rules only look at it and at
the blocks to its right.  So its life is the beginning of one fixed run T, a fresh head block on an endless block of zeros.

Here T is run once with a *bottom* `H c` in place of the zeros, where `c` counts the zeros used so far, and some of its states are kept in a
log.  A state of the log holds for every block of more than `c` zeros and every word on its left (`Life`), so a new block of zeros jumps
to the last state of the log that it can reach (`jump`).  T uses its own log for the blocks born inside it.

Every state is stored together with the proof that it is reached, so `Outer.steps_of` turns a computed run into a number of steps without
a halt.
-/

set_option autoImplicit false

namespace H10442

open TM

/-! ## Words with a bottom -/

/-- Blocks as in `Blk`, nearest first, with a bottom `H c`: what is left of a block of zeros after `c` of them. -/
inductive B where
  | O
  | P (n : Nat)
  | Z (n : Nat)
  | H (c : Nat)

/-- The word when the bottom belongs to a block of `s` zeros in front of the word `w`. -/
def word (s : Nat) (w : List Blk) : List B → List Blk
  | [] => []
  | .O :: L => .O :: word s w L
  | .P n :: L => .P n :: word s w L
  | .Z n :: L => .Z n :: word s w L
  | .H c :: _ => .Z (s - c) :: w

/-- The bottom has zeros left. -/
def Fit (s : Nat) : List B → Prop
  | [] => True
  | .O :: L => Fit s L
  | .P _ :: L => Fit s L
  | .Z _ :: L => Fit s L
  | .H c :: _ => c < s

/-! ## Runs with a number of steps -/

/-- The machine goes from `c` to `d` in at least `n` steps. -/
def Run (n : Nat) (c d : Config) : Prop := ∃ k, n ≤ k ∧ steps k c = some d

theorem Run.refl (c : Config) : Run 0 c c := ⟨0, Nat.le_refl _, rfl⟩

theorem Run.trans {n m : Nat} {a b c : Config} (h : Run n a b) (k : Run m b c) : Run (n + m) a c := by
  obtain ⟨i, hi, h⟩ := h
  obtain ⟨j, hj, k⟩ := k
  exact ⟨i + j, by omega, steps_seq H10442.trans h k⟩

theorem Run.weaken {n m : Nat} {a b : Config} (h : Run n a b) (hm : m ≤ n) : Run m a b := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨i, by omega, h⟩

theorem Move.run {c d : BC} (h : Move c d) : Run 0 (enc c) (enc d) := by
  obtain ⟨n, _, h⟩ := h.reaches
  exact ⟨n, Nat.zero_le _, h⟩

/-! ## Many rounds at once -/

theorem x_rounds (w : List Blk) : ∀ (k a q r : Nat), Run (k * k) (enc ⟨.P (a + 2 * k) :: w, q, r + 2 * k⟩) (enc ⟨.P a :: w, q + 3 * k, r⟩) := by
  intro k
  suffices ∀ a q r, Run (k * k + 6 * k * q) (enc ⟨.P (a + 2 * k) :: w, q, r + 2 * k⟩) (enc ⟨.P a :: w, q + 3 * k, r⟩) from
    fun a q r => (this a q r).weaken (Nat.le_add_right _ _)
  induction k with
  | zero => intro a q r; exact (Run.refl _).weaken (by simp)
  | succ k ih =>
    intro a q r
    have h1 : Run (6 * q + 18) (enc ⟨.P (a + 2 * k + 2) :: w, q, r + 2 * k + 2⟩) (enc ⟨.P (a + 2 * k) :: w, q + 3, r + 2 * k⟩) :=
      ⟨6 * q + 18, Nat.le_refl _, by
        simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using
          H10442.x_round (a + 2 * k) q (dec w) (rep (r + 2 * k) [true] blank)⟩
    have h2 := h1.trans (ih a (q + 3) r)
    rw [show q + 3 * (k + 1) = q + 3 + 3 * k by omega]
    refine Run.weaken h2 ?_
    have e1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by rw [Nat.succ_mul, Nat.mul_succ]; omega
    have e2 : 6 * (k + 1) * q = 6 * k * q + 6 * q := by rw [show 6 * (k + 1) = 6 * k + 6 by omega, Nat.add_mul]
    have e3 : 6 * k * (q + 3) = 6 * k * q + 18 * k := by rw [Nat.mul_add]; omega
    omega

theorem z_rounds (w : List Blk) : ∀ (k a q r : Nat),
    Run (k * k) (enc ⟨.Z (a + 1 + 2 * k) :: w, q, r + 2 * k⟩) (enc ⟨.Z (a + 1) :: w, q + 2 * k, r⟩) := by
  intro k
  suffices ∀ a q r, Run (k * k + 6 * k * q) (enc ⟨.Z (a + 1 + 2 * k) :: w, q, r + 2 * k⟩) (enc ⟨.Z (a + 1) :: w, q + 2 * k, r⟩) from
    fun a q r => (this a q r).weaken (Nat.le_add_right _ _)
  induction k with
  | zero => intro a q r; exact (Run.refl _).weaken (by simp)
  | succ k ih =>
    intro a q r
    have h1 : Run (6 * q + 10) (enc ⟨.Z (a + 2 * k + 3) :: w, q, r + 2 * k + 2⟩) (enc ⟨.Z (a + 2 * k + 1) :: w, q + 2, r + 2 * k⟩) :=
      ⟨6 * q + 10, Nat.le_refl _, by
        simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using
          H10442.z_round q (rep (a + 2 * k) [false] (dec w)) (rep (r + 2 * k) [true] blank)⟩
    rw [show a + 2 * k + 1 = a + 1 + 2 * k by omega] at h1
    have h2 := h1.trans (ih a (q + 2) r)
    rw [show q + 2 * (k + 1) = q + 2 + 2 * k by omega, show a + 1 + 2 * (k + 1) = a + 2 * k + 3 by omega]
    refine Run.weaken h2 ?_
    have e1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by rw [Nat.succ_mul, Nat.mul_succ]; omega
    have e2 : 6 * (k + 1) * q = 6 * k * q + 6 * q := by rw [show 6 * (k + 1) = 6 * k + 6 by omega, Nat.add_mul]
    have e3 : 6 * k * (q + 2) = 6 * k * q + 12 * k := by rw [Nat.mul_add]; omega
    omega

theorem b_rounds : ∀ (k q r : Nat), Run (k * k) (enc ⟨[], q, r + 2 * k⟩) (enc ⟨[], q + 2 * k, r⟩) := by
  intro k
  suffices ∀ q r, Run (k * k + 6 * k * q) (enc ⟨[], q, r + 2 * k⟩) (enc ⟨[], q + 2 * k, r⟩) from
    fun q r => (this q r).weaken (Nat.le_add_right _ _)
  induction k with
  | zero => intro q r; exact (Run.refl _).weaken (by simp)
  | succ k ih =>
    intro q r
    have h1 : Run (6 * q + 10) (enc ⟨[], q, r + 2 * k + 2⟩) (enc ⟨[], q + 2, r + 2 * k⟩) :=
      ⟨6 * q + 10, Nat.le_refl _, by
        simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using
          H10442.b_round q (rep (r + 2 * k) [true] blank)⟩
    have h2 := h1.trans (ih (q + 2) r)
    rw [show q + 2 * (k + 1) = q + 2 + 2 * k by omega]
    refine Run.weaken h2 ?_
    have e1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by rw [Nat.succ_mul, Nat.mul_succ]; omega
    have e2 : 6 * (k + 1) * q = 6 * k * q + 6 * q := by rw [show 6 * (k + 1) = 6 * k + 6 by omega, Nat.add_mul]
    have e3 : 6 * k * (q + 2) = 6 * k * q + 12 * k := by rw [Nat.mul_add]; omega
    omega

/-- A head block `(1, 2u - 2)` on a long block of `01`: each time its ones are used up it restarts three times as big. -/
theorem x_chain (w : List Blk) : ∀ (k m a u : Nat), 0 < u → m + (k + 1) + u = a + 3 ^ (k + 1) * u →
    Run ((3 ^ k * u - 1) * (3 ^ k * u - 1)) (enc ⟨.P m :: w, 1, 2 * u - 2⟩) (enc ⟨.P a :: w, 1, 2 * (3 ^ (k + 1) * u) - 2⟩) := by
  have one (m a u : Nat) (hu : 0 < u) (h : m + 1 + u = a + 3 * u) :
      Run ((u - 1) * (u - 1)) (enc ⟨.P m :: w, 1, 2 * u - 2⟩) (enc ⟨.P a :: w, 1, 2 * (3 * u) - 2⟩) := by
    have h1 := x_rounds w (u - 1) (a + 1) 1 0
    rw [show a + 1 + 2 * (u - 1) = m by omega, show 0 + 2 * (u - 1) = 2 * u - 2 by omega] at h1
    have h2 := (Move.x_restart a (1 + 3 * (u - 1)) w).run
    rw [show 2 * (1 + 3 * (u - 1)) + 2 = 2 * (3 * u) - 2 by omega] at h2
    exact h1.trans h2
  intro k
  induction k with
  | zero => intro m a u hu h; simpa using one m a u hu (by simpa using h)
  | succ k ih =>
    intro m a u hu h
    have e : 3 ^ (k + 1 + 1) * u = 3 ^ (k + 1) * (3 * u) := by rw [Nat.pow_succ, Nat.mul_assoc]
    have e' : 3 ^ (k + 1) * u = 3 ^ k * (3 * u) := by rw [Nat.pow_succ, Nat.mul_assoc]
    have big : (k + 1) + 3 * u ≤ 3 ^ (k + 1) * (3 * u) := by
      have h3 : k + 2 ≤ 3 ^ (k + 1) := Nat.lt_pow_self (by omega)
      have := Nat.mul_le_mul_right (3 * u) h3
      have h4 : (k + 1) * 1 ≤ (k + 1) * (3 * u) := Nat.mul_le_mul_left _ (by omega)
      rw [show k + 2 = k + 1 + 1 by omega, Nat.add_mul (k + 1)] at this
      omega
    rw [e] at h ⊢
    rw [e']
    have h1 := one m (m + 1 + u - 3 * u) u hu (by omega)
    have h2 := ih (m + 1 + u - 3 * u) a (3 * u) (by omega) (by omega)
    exact (h1.trans h2).weaken (Nat.le_add_left _ _)

/-! ## Words in normal form -/

/-- `(01)^n` in front of `L`. -/
def cP (n : Nat) (L : List B) : List B :=
  if n = 0 then L else match L with
  | .P m :: L' => .P (n + m) :: L'
  | L => .P n :: L

/-- `0^n` in front of `L`. -/
def cZ (n : Nat) (L : List B) : List B :=
  if n = 0 then L else match L with
  | .Z m :: L' => .Z (n + m) :: L'
  | L => .Z n :: L

/-- A single 1 in front of `L`: after a zero it makes a pair `01`. -/
def cO : List B → List B
  | .Z (k + 1) :: L => .P 1 :: cZ k L
  | .H c :: _ => [.P 1, .H (c + 1)]
  | L => .O :: L

/-- `L` without its first `n` zeros. -/
def takeZ (n : Nat) : List B → Option (List B)
  | .Z m :: L => if n ≤ m then some (cZ (m - n) L) else none
  | .H c :: _ => some [.H (c + n)]
  | _ => none

section
variable (s : Nat) (w : List Blk)

@[simp] theorem dec_cP (n : Nat) (L : List B) : dec (word s w (cP n L)) = rep n [true, false] (dec (word s w L)) := by
  unfold cP
  split
  · subst_vars; rfl
  · split
    · simp only [word, dec, rep_rep]
    · rfl

@[simp] theorem dec_cZ (n : Nat) (L : List B) : dec (word s w (cZ n L)) = rep n [false] (dec (word s w L)) := by
  unfold cZ
  split
  · subst_vars; rfl
  · split
    · simp only [word, dec, rep_rep]
    · rfl

@[simp] theorem fit_cP (n : Nat) (L : List B) : Fit s (cP n L) = Fit s L := by
  unfold cP
  split
  · rfl
  · split <;> rfl

@[simp] theorem fit_cZ (n : Nat) (L : List B) : Fit s (cZ n L) = Fit s L := by
  unfold cZ
  split
  · rfl
  · split <;> rfl

theorem fit_cO {L : List B} (h : Fit s (cO L)) : Fit s L := by
  unfold cO at h
  split at h
  · simpa [Fit] using h
  · simp only [Fit] at h ⊢; omega
  · exact h

theorem dec_cO {L : List B} (h : Fit s (cO L)) : dec (word s w (cO L)) = cons true (dec (word s w L)) := by
  unfold cO at h ⊢
  split at h
  · simp [word, dec, rep_succ]
  · rename_i c _
    simp only [Fit] at h
    simp only [word, dec]
    rw [show s - c = s - (c + 1) + 1 by omega]
    simp [rep_succ]
  · rfl

theorem takeZ_fit {n : Nat} {L L' : List B} (e : takeZ n L = some L') (h : Fit s L') : Fit s L := by
  unfold takeZ at e
  split at e
  · split at e <;> simp at e
    subst e; simpa [Fit] using h
  · simp at e; subst e; simp only [Fit] at h ⊢; omega
  · cases e

theorem takeZ_dec {n : Nat} {L L' : List B} (e : takeZ n L = some L') (h : Fit s L') :
    dec (word s w L) = rep n [false] (dec (word s w L')) := by
  unfold takeZ at e
  split at e
  · split at e <;> simp at e
    subst e
    simp only [word, dec, dec_cZ, rep_rep]
    congr 1; omega
  · simp at e; subst e; simp only [Fit] at h
    simp only [word, dec, rep_rep]
    congr 1; omega
  · cases e

end

/-! ## One step -/

/-- A state: the blocks, the head block `(q, r)`, and a lower bound for the steps so far. -/
structure Sit where
  L : List B
  q : Nat
  r : Nat
  t : Nat

/-- `y` follows from `x`, whatever the bottom is. -/
def Next (x y : Sit) : Prop := ∀ s w, Fit s y.L →
  Fit s x.L ∧ ∃ n, y.t = x.t + n ∧ Run n (enc ⟨word s w x.L, x.q, x.r⟩) (enc ⟨word s w y.L, y.q, y.r⟩)

/-- One block rule on a word in normal form, or as many rounds as the head block and the block in front of it allow. -/
def move : Sit → Option Sit
  -- plant
  | ⟨L, q, 1, t⟩ => some ⟨cP q (cO L), 1, 0, t⟩
  -- restarts
  | ⟨[], q, 0, t⟩ => some ⟨[], 1, 2 * q + 5, t⟩
  | ⟨[.O], q, 0, t⟩ => some ⟨[], 1, 2 * q + 2, t⟩
  | ⟨.P (m + 1) :: L, q, 0, t⟩ => some ⟨cP m L, 1, 2 * q + 2, t⟩
  | ⟨L, q, 0, t⟩ => (takeZ 5 L).map fun L' => ⟨L', 1, 2 * q + 5, t⟩
  -- rounds, and the merges with a single 0 in front
  | ⟨[], q, r, t⟩ => let k := r / 2; some ⟨[], q + 2 * k, r - 2 * k, t + k * k⟩
  | ⟨.H c :: _, q, r, t⟩ => let k := r / 2; some ⟨[.H (c + 2 * k)], q + 2 * k, r - 2 * k, t + k * k⟩
  | ⟨.P (m + 2) :: L, q, r, t⟩ =>
    let k := min ((m + 2) / 2) (r / 2); some ⟨cP (m + 2 - 2 * k) L, q + 3 * k, r - 2 * k, t + k * k⟩
  | ⟨.Z (m + 3) :: L, q, r, t⟩ =>
    let k := min ((m + 2) / 2) (r / 2); some ⟨.Z (m + 3 - 2 * k) :: L, q + 2 * k, r - 2 * k, t + k * k⟩
  | ⟨.Z 2 :: .P (m + 1) :: L, q, r + 2, t⟩ => some ⟨.P (m + 1) :: L, q + 2, r, t⟩
  | ⟨.Z 2 :: .O :: L, q, r + 2, t⟩ => some ⟨.O :: L, q + 2, r, t⟩
  | ⟨[.Z 1, .P b, .O], q, r + 2, t⟩ => some ⟨[], b + q + 3, r, t⟩
  | ⟨.Z 1 :: .P b :: .O :: .P (c + 2) :: L, q, r + 2, t⟩ => some ⟨cP c L, b + q + 4, r, t⟩
  | ⟨.Z 1 :: .P b :: L, q, r + 2, t⟩ => (takeZ 1 L).map fun L' => ⟨L', b + q + 2, r, t⟩
  -- merges with a single 01 in front
  | ⟨[.P 1, .O], q, r + 2, t⟩ => some ⟨[], q + 3, r, t⟩
  | ⟨[.P 1, .O, .P b, .O], q, r + 2, t⟩ => some ⟨[], b + q + 4, r, t⟩
  | ⟨.P 1 :: .O :: .P b :: .O :: .P (c + 2) :: L, q, r + 2, t⟩ => some ⟨cP c L, b + q + 5, r, t⟩
  | ⟨.P 1 :: .O :: .P b :: L, q, r + 2, t⟩ => (takeZ 1 L).map fun L' => ⟨L', b + q + 3, r, t⟩
  -- spawns
  | ⟨[.O], q, r + 2, t⟩ =>
    if q % 2 = 0 then some ⟨[.Z 1, .P (q + 3), .O], 1, r + 1, t⟩
    else if r = 0 then none else some ⟨[.Z (r + 1), .P (q + 4), .O], 1, 0, t⟩
  | ⟨.O :: .P (a + 1) :: L, q, r + 3, t⟩ =>
    if q % 2 = 0 then some ⟨cZ (r + 2) (cP (q + 1) (cO (cP a L))), 1, 0, t⟩
    else some ⟨cZ 1 (cP q (cO (cP a L))), 1, r + 2, t⟩
  | ⟨.P 1 :: L, q, r + 3, t⟩ => (takeZ 8 L).map fun L' =>
    if q % 2 = 0 then ⟨cZ 1 (cP (q + 4) L'), 1, r + 2, t⟩ else ⟨cZ (r + 2) (cP (q + 5) L'), 1, 0, t⟩
  | _ => none

/-- A block rule, up to rewriting the two words. -/
theorem Move.next {W W' w w' : List Blk} {q r q' r' : Nat} (h : Move ⟨W, q, r⟩ ⟨W', q', r'⟩) (e : dec w = dec W) (e' : dec w' = dec W') :
    ∃ n, 0 = n ∧ Run n (enc ⟨w, q, r⟩) (enc ⟨w', q', r'⟩) :=
  ⟨0, rfl, by have := h.run; simpa only [enc, e, e'] using this⟩

theorem next_of {x y : Sit} (ht : y.t = x.t) (hf : ∀ s, Fit s y.L → Fit s x.L)
    (h : ∀ s w, Fit s y.L → ∃ W W', Move ⟨W, x.q, x.r⟩ ⟨W', y.q, y.r⟩ ∧ dec (word s w x.L) = dec W ∧ dec (word s w y.L) = dec W') : Next x y := by
  intro s w f
  obtain ⟨W, W', m, e, e'⟩ := h s w f
  refine ⟨hf s f, 0, by omega, ?_⟩
  have := m.run
  simpa only [enc, e, e'] using this

theorem move_next {x y : Sit} (h : move x = some y) : Next x y := by
  unfold move at h
  split at h
  · -- plant
    cases h
    exact next_of rfl (fun s f => fit_cO s (by simpa using f))
      fun s w f => ⟨_, _, .plant _ _, rfl, by simp only [dec_cP, dec, dec_cO s w (by simpa using f)]⟩
  · cases h; exact next_of rfl (fun _ f => f) fun s w _ => ⟨_, _, .b_restart _, rfl, rfl⟩
  · cases h; exact next_of rfl (fun _ f => f) fun s w _ => ⟨_, _, .end_restart _, rfl, rfl⟩
  · cases h
    exact next_of rfl (fun s f => by simpa [Fit] using f) fun s w _ => ⟨_, _, .x_restart _ _ _, rfl, by simp only [dec_cP, dec]⟩
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨L', e, rfl⟩ := h
    exact next_of rfl (fun s f => takeZ_fit s e f)
      fun s w f => ⟨_, _, .z_restart 0 _ (word s w L'), by simp only [takeZ_dec s w e f, dec, Nat.zero_add], rfl⟩
  · -- rounds
    rename_i q r t _ _
    cases h
    intro s w f
    refine ⟨f, _, rfl, ?_⟩
    have := b_rounds (r / 2) q (r - 2 * (r / 2))
    rwa [show r - 2 * (r / 2) + 2 * (r / 2) = r by omega] at this
  · rename_i c _ q r t _ _
    cases h
    intro s w f
    simp only [Fit] at f
    refine ⟨by simp only [Fit]; omega, _, rfl, ?_⟩
    have := z_rounds w (r / 2) (s - (c + 2 * (r / 2)) - 1) q (r - 2 * (r / 2))
    rwa [show r - 2 * (r / 2) + 2 * (r / 2) = r by omega,
      show s - (c + 2 * (r / 2)) - 1 + 1 + 2 * (r / 2) = s - c by omega,
      show s - (c + 2 * (r / 2)) - 1 + 1 = s - (c + 2 * (r / 2)) by omega] at this
  · rename_i m L q r t _ _
    cases h
    intro s w f
    refine ⟨by simpa [Fit] using f, _, rfl, ?_⟩
    generalize hk : min ((m + 2) / 2) (r / 2) = k
    have := x_rounds (word s w L) k (m + 2 - 2 * k) q (r - 2 * k)
    rw [show m + 2 - 2 * k + 2 * k = m + 2 by omega, show r - 2 * k + 2 * k = r by omega] at this
    simpa only [enc, dec_cP, dec, word] using this
  · rename_i m L q r t _ _
    cases h
    intro s w f
    refine ⟨by simpa [Fit] using f, _, rfl, ?_⟩
    generalize hk : min ((m + 2) / 2) (r / 2) = k
    have := z_rounds (word s w L) k (m + 2 - 2 * k) q (r - 2 * k)
    rw [show m + 2 - 2 * k + 1 + 2 * k = m + 3 by omega, show r - 2 * k + 2 * k = r by omega,
      show m + 2 - 2 * k + 1 = m + 3 - 2 * k by omega] at this
    exact this
  · cases h
    exact next_of rfl (fun _ f => f) fun s w _ => ⟨_, _, .z_round2 _ _ _ _ (by simp only [word, dec, rep_succ, app_cons]; rfl), rfl, rfl⟩
  · cases h
    exact next_of rfl (fun _ f => f) fun s w _ => ⟨_, _, .z_round2 _ _ _ _ (by simp only [word, dec]; rfl), rfl, rfl⟩
  · cases h; exact next_of rfl (fun _ f => f) fun s w _ => ⟨_, _, .merge_end_pz _ _ _, rfl, rfl⟩
  · cases h
    exact next_of rfl (fun s f => by simpa [Fit] using f) fun s w _ => ⟨_, _, .merge_ppz _ _ _ _ _, rfl, by simp only [dec_cP, dec]⟩
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨L', e, rfl⟩ := h
    exact next_of rfl (fun s f => by simp only [Fit]; exact takeZ_fit s e f)
      fun s w f => ⟨_, _, .merge_zpz _ 0 _ _ (word s w L'), by simp only [word, dec, takeZ_dec s w e f, Nat.zero_add], rfl⟩
  · cases h; exact next_of rfl (fun _ f => f) fun s w _ => ⟨_, _, .merge_end_p1 _ _, rfl, rfl⟩
  · cases h; exact next_of rfl (fun _ f => f) fun s w _ => ⟨_, _, .merge_end_pp1 _ _ _, rfl, rfl⟩
  · cases h
    exact next_of rfl (fun s f => by simpa [Fit] using f) fun s w _ => ⟨_, _, .merge_pp1 _ _ _ _ _, rfl, by simp only [dec_cP, dec]⟩
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨L', e, rfl⟩ := h
    exact next_of rfl (fun s f => by simp only [Fit]; exact takeZ_fit s e f)
      fun s w f => ⟨_, _, .merge_zp1 _ 0 _ _ (word s w L'), by simp only [word, dec, takeZ_dec s w e f, Nat.zero_add], rfl⟩
  · -- spawns at the left end
    rename_i q r t
    split at h
    · cases h
      obtain ⟨x, rfl⟩ : ∃ x, q = 2 * x := ⟨q / 2, by omega⟩
      exact next_of rfl (fun _ f => f) fun s w _ => ⟨_, _, .spawn_end_even x r, rfl, rfl⟩
    · split at h
      · cases h
      · cases h
        obtain ⟨x, rfl⟩ : ∃ x, q = 2 * x + 1 := ⟨q / 2, by omega⟩
        obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        exact next_of rfl (fun _ f => f) fun s w _ => ⟨_, _, .spawn_end_odd x r, rfl, rfl⟩
  · -- spawns at a separator
    rename_i a L q r t
    split at h
    · cases h
      obtain ⟨x, rfl⟩ : ∃ x, q = 2 * x := ⟨q / 2, by omega⟩
      refine next_of rfl (fun s f => ?_) fun s w f => ⟨_, _, .spawn_p_even a x r (word s w L), rfl, ?_⟩
      · have := fit_cO (L := cP a L) s (by simpa using f); simpa [Fit] using this
      · simp only [dec_cZ, dec_cP, dec, dec_cO s w (by simpa using f)]
    · cases h
      obtain ⟨x, rfl⟩ : ∃ x, q = 2 * x + 1 := ⟨q / 2, by omega⟩
      refine next_of rfl (fun s f => ?_) fun s w f => ⟨_, _, .spawn_p_odd a x r (word s w L), rfl, ?_⟩
      · have := fit_cO (L := cP a L) s (by simpa using f); simpa [Fit] using this
      · simp only [dec_cZ, dec_cP, dec, dec_cO s w (by simpa using f)]
  · -- spawns before 01
    rename_i L q r t _ _ _ _
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨L', e, h⟩ := h
    split at h
    · subst h
      obtain ⟨x, rfl⟩ : ∃ x, q = 2 * x := ⟨q / 2, by omega⟩
      exact next_of rfl (fun s f => by simp only [Fit]; exact takeZ_fit s e (by simpa using f)) fun s w f =>
        ⟨_, _, .spawn_zp_even 0 x r (word s w L'), by simp only [word, dec, takeZ_dec s w e (by simpa using f), Nat.zero_add],
          by simp only [dec_cZ, dec_cP, dec, rep_zero]⟩
    · subst h
      obtain ⟨x, rfl⟩ : ∃ x, q = 2 * x + 1 := ⟨q / 2, by omega⟩
      exact next_of rfl (fun s f => by simp only [Fit]; exact takeZ_fit s e (by simpa using f)) fun s w f =>
        ⟨_, _, .spawn_zp_odd 0 x r (word s w L'), by simp only [word, dec, takeZ_dec s w e (by simpa using f), Nat.zero_add],
          by simp only [dec_cZ, dec_cP, dec, rep_zero]⟩
  · cases h

/-- `k + 1` restarts on a long block of `01`, if it is long enough. -/
def chainTry (m u t : Nat) (L : List B) (k : Nat) : Option Sit :=
  let p := 3 ^ k * u
  if 0 < u ∧ 3 * p ≤ m + (k + 1) + u then some ⟨cP (m + (k + 1) + u - 3 * p) L, 1, 2 * (3 * p) - 2, t + (p - 1) * (p - 1)⟩ else none

/-- As many restarts as a long block of `01` allows (or nearly). -/
def chain : Sit → Option Sit
  | ⟨.P m :: L, 1, r, t⟩ =>
    if r % 2 = 0 then
      let u := r / 2 + 1
      let k := ((m + u).log2 - u.log2 + 1) * 53 / 84
      match chainTry m u t L (k - 1) with
      | some y => some y
      | none => match chainTry m u t L (k - 2) with
        | some y => some y
        | none => chainTry m u t L (k - 3)
    else none
  | _ => none

theorem chainTry_next {m u r t k : Nat} {L : List B} {y : Sit} (hr : r = 2 * u - 2) (h : chainTry m u t L k = some y) :
    Next ⟨.P m :: L, 1, r, t⟩ y := by
  unfold chainTry at h
  simp only at h
  split at h
  · rename_i hc
    cases h
    subst hr
    intro s w f
    refine ⟨by simpa [Fit] using f, _, rfl, ?_⟩
    have e : 3 ^ (k + 1) * u = 3 * (3 ^ k * u) := by rw [Nat.pow_succ, Nat.mul_comm (3 ^ k), Nat.mul_assoc]
    have := x_chain (word s w L) k m (m + (k + 1) + u - 3 * (3 ^ k * u)) u hc.1 (by omega)
    rw [e] at this
    simpa only [enc, dec_cP, dec, word] using this
  · cases h

theorem chain_next {x y : Sit} (h : chain x = some y) : Next x y := by
  unfold chain at h
  split at h
  · simp only at h
    split at h
    · split at h
      · rename_i e
        cases h; exact chainTry_next (by omega) e
      · split at h
        · rename_i e
          cases h; exact chainTry_next (by omega) e
        · exact chainTry_next (by omega) h
    · cases h
  · cases h

/-- The next step: a chain of restarts, or one rule. -/
def next (x : Sit) : Option Sit :=
  match chain x with
  | some y => some y
  | none => move x

theorem next_next {x y : Sit} (h : next x = some y) : Next x y := by
  unfold next at h
  split at h
  · rename_i e
    cases h; exact chain_next e
  · exact move_next h

/-! ## The log of T -/

/-- A state in the life of a block of zeros: right for every block with zeros left in it, and every word on its left.
Its steps are not counted. -/
def Life (e : Sit) : Prop := ∀ s w, Fit s e.L → Run 0 (enc ⟨.Z s :: w, 1, 0⟩) (enc ⟨word s w e.L, e.q, e.r⟩)

/-- A state of a run that is right: here of the life of a block. -/
abbrev Good := { e : Sit // Life e }

/-- `L` for a block of `s` zeros in front of the word `M`. -/
def splice (s : Nat) (M : List B) : List B → Option (List B)
  | [] => none
  | .H c :: _ => if c < s then some (.Z (s - c) :: M) else none
  | b :: L => (splice s M L).map (b :: ·)

theorem splice_ok {s : Nat} {M : List B} : ∀ {L N : List B}, splice s M L = some N →
    Fit s L ∧ (∀ s₀, Fit s₀ N → Fit s₀ M) ∧ ∀ s₀ w, word s₀ w N = word s (word s₀ w M) L
  | [], N, h => by cases h
  | .H c :: L, N, h => by
    simp only [splice] at h
    split at h
    · cases h; exact ⟨by assumption, fun _ f => f, fun _ _ => rfl⟩
    · cases h
  | .O :: L, N, h => by
    simp only [splice, Option.map_eq_some_iff] at h
    obtain ⟨N, h, rfl⟩ := h
    obtain ⟨a, b, c⟩ := splice_ok h
    exact ⟨a, b, fun s₀ w => by simp only [word, c]⟩
  | .P n :: L, N, h => by
    simp only [splice, Option.map_eq_some_iff] at h
    obtain ⟨N, h, rfl⟩ := h
    obtain ⟨a, b, c⟩ := splice_ok h
    exact ⟨a, b, fun s₀ w => by simp only [word, c]⟩
  | .Z n :: L, N, h => by
    simp only [splice, Option.map_eq_some_iff] at h
    obtain ⟨N, h, rfl⟩ := h
    obtain ⟨a, b, c⟩ := splice_ok h
    exact ⟨a, b, fun s₀ w => by simp only [word, c]⟩

/-- A fresh block of zeros jumps to the state `e` of its life. -/
def jumpTo (e : Sit) : Sit → Option Sit
  | ⟨.Z s :: M, 1, 0, t⟩ => (splice s M e.L).map fun N => ⟨N, e.q, e.r, t⟩
  | _ => none

theorem jumpTo_next {e x y : Sit} (he : Life e) (h : jumpTo e x = some y) : Next x y := by
  unfold jumpTo at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨N, h, rfl⟩ := h
    obtain ⟨a, b, c⟩ := splice_ok h
    intro s₀ w f
    exact ⟨b s₀ f, _, rfl, by simpa only [c, word] using he _ (word s₀ w _) a⟩
  · cases h

/-- The zeros used, when the bottom is among the first `n` blocks. -/
def peek : Nat → List B → Option Nat
  | _, .H c :: _ => some c
  | n + 1, _ :: L => peek n L
  | _, _ => none

/-- The run T: its state now, the zeros it has used, and its log with the zeros used at each state. -/
structure TRun where
  now : Good
  used : Nat
  keys : Array Nat
  log : Array Good

/-- The number of keys below `s`, between `lo` and `hi`. -/
def search (a : Array Nat) (s : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo < hi then
      let m := (lo + hi) / 2
      if a.getD m 0 < s then search a s f (m + 1) hi else search a s f lo m
    else lo

/-- The state of the log where a fresh block of zeros in front should go, with the state itself. -/
def jump (T : TRun) (x : Sit) : Sit :=
  match x with
  | ⟨.Z s :: _, 1, 0, _⟩ =>
    if T.used < s then x else
    match T.log[search T.keys s 64 0 T.keys.size - 1]? with
    | some e => (jumpTo e.1 x).getD x
    | none => x
  | _ => x

theorem Next.refl (x : Sit) : Next x x := fun _ _ f => ⟨f, 0, rfl, Run.refl _⟩

theorem Next.trans {x y z : Sit} (h : Next x y) (k : Next y z) : Next x z := by
  intro s w f
  obtain ⟨f, n, hn, k⟩ := k s w f
  obtain ⟨f, m, hm, h⟩ := h s w f
  exact ⟨f, m + n, by omega, h.trans k⟩

theorem jump_next (T : TRun) (x : Sit) : Next x (jump T x) := by
  unfold jump
  split
  · split
    · exact .refl _
    · split
      · rename_i e _
        cases h : jumpTo e.1 _ with
        | none => exact .refl _
        | some y => exact jumpTo_next e.2 h
      · exact .refl _
  · exact .refl _

theorem Life.next {x y : Sit} (h : Life x) (k : Next x y) : Life y := by
  intro s w f
  obtain ⟨f, n, hn, k⟩ := k s w f
  exact ((h s w f).trans k).weaken (Nat.zero_le _)

/-- T at its beginning. -/
def TRun.start : TRun := ⟨⟨⟨[.H 0], 1, 0, 0⟩, fun _ _ _ => Run.refl _⟩, 0, #[], #[]⟩

/-- One rule of T, and the jump of the block of zeros it makes.  The state before goes into the log if zeros of the bottom are used. -/
def TRun.tick (T : TRun) : TRun :=
  match h : next T.now.1 with
  | none => T
  | some y =>
    let now : Good := ⟨{ jump T y with t := 0 }, (T.now.2.next ((next_next h).trans (jump_next T y)) : Life (jump T y))⟩
    match peek 5 T.now.1.L, peek 8 y.L with
    | some _, some c => if c = T.used then { T with now } else ⟨now, c, T.keys.push T.used, T.log.push T.now⟩
    | _, _ => { T with now }

/-! ## The run of the machine -/

/-- `x` is reached from `c₀`. -/
def Reached (c₀ : Config) (x : Sit) : Prop := Fit 0 x.L → Run x.t c₀ (enc ⟨word 0 [] x.L, x.q, x.r⟩)

/-- A run from `c₀`: its state now, and T. -/
structure Outer (c₀ : Config) where
  now : { x : Sit // Reached c₀ x }
  T : TRun

/-- One rule and a jump, or one step of T when the block of zeros to jump over is longer than what the log of T covers. -/
def Outer.tick {c₀ : Config} (o : Outer c₀) : Outer c₀ :=
  match h : next o.now.1 with
  | none => o
  | some y =>
    let wait : Bool := match y with
      | ⟨.Z s :: _, 1, 0, _⟩ => o.T.used < s
      | _ => false
    if wait then { o with T := o.T.tick } else
      { o with now := ⟨jump o.T y, fun f => by
          obtain ⟨f, n, hn, k⟩ := ((next_next h).trans (jump_next o.T y)) 0 [] f
          rw [hn]
          exact (o.now.2 f).trans k⟩ }

def Outer.ticks {c₀ : Config} : Nat → Outer c₀ → Outer c₀
  | 0, o => o
  | n + 1, o => Outer.ticks n o.tick

/-- The word has no bottom. -/
def closed : List B → Bool
  | [] => true
  | .H _ :: _ => false
  | _ :: L => closed L

theorem closed_fit {s : Nat} : ∀ {L : List B}, closed L = true → Fit s L
  | [], _ => trivial
  | .O :: L, h => closed_fit (L := L) h
  | .P _ :: L, h => closed_fit (L := L) h
  | .Z _ :: L, h => closed_fit (L := L) h

/-- The run from the round start `$ 1 (01)^p | (1, 0)`. -/
def Outer.start {c₀ : Config} {p : Nat} (h : Run 0 c₀ (enc ⟨[.P p, .O], 1, 0⟩)) : Outer c₀ :=
  ⟨⟨⟨[.P p, .O], 1, 0, 0⟩, fun _ => h⟩, .start⟩

/-- At least `N` steps have been made. -/
def Outer.made {c₀ : Config} (o : Outer c₀) (N : Nat) : Bool := closed o.now.1.L && decide (N ≤ o.now.1.t)

theorem Outer.steps_of {c₀ : Config} {N : Nat} (o : Outer c₀) (h : o.made N = true) : ∃ c, steps N c₀ = some c := by
  simp only [made, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, hk, e⟩ := o.now.2 (closed_fit h.1)
  obtain ⟨i, rfl⟩ : ∃ i, k = N + i := ⟨k - N, by omega⟩
  exact steps_le trans e

/-! ## The three starts -/

theorem at_A : Run 0 init (enc ⟨[.P 3, .O], 1, 0⟩) := ⟨39, Nat.zero_le _, start_steps⟩
theorem at_C : Run 0 (blankCfg .C) (enc ⟨[.P 7, .O], 1, 0⟩) := ⟨126, Nat.zero_le _, startC_steps⟩
theorem at_E : Run 0 (blankCfg .E) (enc ⟨[.P 5, .O], 1, 0⟩) := ⟨76, Nat.zero_le _, startE_steps⟩

end H10442
