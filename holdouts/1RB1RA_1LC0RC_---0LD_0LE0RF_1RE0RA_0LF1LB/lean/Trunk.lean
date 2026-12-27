import Window

/-!
# 1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB: from one single tape to the next, fast and with a count of steps

`run` follows the block map of `Blocks.lean` to the next single tape.  A glide and the 3 : 1 cut that comes after it are one step.  It counts the
steps of the cuts: `k` rounds of the cut take at least 10 k^2 steps (`bounce_steps`), and `k * k` is added up in units of 2^32, so that the numbers stay
small.  All other steps are left out.

`walk` goes on from single tape to single tape until it meets the one of the given size.  `far` does this for the parts between given sizes at the same time
and adds up: `far_runs`.
-/

namespace H36498

open TM

/-! ## Counting steps -/

/-- The machine comes from one configuration to another in `k` steps or more. -/
def RchN (k : Nat) (c d : Config) : Prop := ∃ n, k ≤ n ∧ steps n c = some d

theorem Rch.count {c d : Config} : Rch c d → RchN 0 c d
  | ⟨n, h⟩ => ⟨n, Nat.zero_le _, h⟩

theorem RchN.seq {j k : Nat} {c d e : Config} : RchN j c d → RchN k d e → RchN (j + k) c e
  | ⟨_, hj, h⟩, ⟨_, hk, h'⟩ => ⟨_, Nat.add_le_add hj hk, TM.steps_seq _ h h'⟩

theorem RchN.less {j k : Nat} {c d : Config} (h : j ≤ k) : RchN k c d → RchN j c d
  | ⟨n, hk, hn⟩ => ⟨n, Nat.le_trans h hk, hn⟩

theorem glide_5 (L R : Tape) :
    steps 5 ⟨cons true L, cons false (cons false R), .D⟩ = some ⟨L, cons false (cons false (cons true R)), .D⟩ := rfl

theorem glide_steps (L R : List Nat) : ∀ x m, RchN (5 * x) (BF.cfg ⟨.D, x :: L, 0 :: 0 :: m :: R⟩)
    (BF.cfg ⟨.D, 0 :: L, 0 :: 0 :: (m + x) :: R⟩)
  | 0, _ => (Rch.refl _).count
  | x + 1, m => by
    have h : RchN 5 (BF.cfg ⟨.D, (x + 1) :: L, 0 :: 0 :: m :: R⟩) (BF.cfg ⟨.D, x :: L, 0 :: 0 :: (m + 1) :: R⟩) :=
      ⟨5, Nat.le_refl _, glide_5 _ _⟩
    rw [show m + (x + 1) = m + 1 + x by omega]
    exact (h.seq (glide_steps L R x (m + 1))).less (by omega)

theorem glide_to (l r : List Nat) (m : Nat) :
    Rch (BF.cfg ⟨.D, l, 0 :: 0 :: m :: r⟩) (BF.cfg ⟨.D, 0 :: tl l, 0 :: 0 :: (m + hd l) :: r⟩) := by
  have h := glide (tl l) r (hd l) m
  rwa [cfg_l] at h

/-- After a glide the head goes round at the left. -/
theorem to_E (l r : List Nat) (m : Nat) :
    Rch (BF.cfg ⟨.D, l, 0 :: 0 :: m :: r⟩) (BF.cfg ⟨.E, (hd (tl l) + 3) :: tl (tl l), (m + hd l) :: r⟩) := by
  have h2 : Rch (BF.cfg ⟨.D, 0 :: tl l, 0 :: 0 :: (m + hd l) :: r⟩) (BF.cfg ⟨.E, (2 + hd (tl l)) :: tl (tl l), 0 :: (m + hd l) :: r⟩) :=
    Rch.next rfl
  have h3 : Rch (BF.cfg ⟨.E, (2 + hd (tl l)) :: tl (tl l), 0 :: (m + hd l) :: r⟩)
      (BF.cfg ⟨.E, (2 + hd (tl l) + 1) :: hd (tl (tl l)) :: tl (tl (tl l)), (m + hd l) :: r⟩) := by
    have := Rch.next (p := ⟨.E, (2 + hd (tl l)) :: tl (tl l), 0 :: (m + hd l) :: r⟩) rfl
    exact this
  refine (glide_to l r m).seq (h2.seq (h3.seq (Rch.of_eq ?_)))
  rw [show 2 + hd (tl l) + 1 = hd (tl l) + 3 by omega]
  simp only [BF.cfg, blk, ← blk_ht]

theorem turn_E (a b : Nat) (L R : List Nat) :
    Rch (BF.cfg ⟨.E, a :: L, (b + 1) :: R⟩) (BF.cfg ⟨.B, (b + 1) :: a :: L, R⟩) := by
  have h : Rch (BF.cfg ⟨.E, a :: L, (b + 1) :: R⟩) (BF.cfg ⟨.B, (b + 1) :: a :: hd L :: tl L, hd R :: tl R⟩) := Rch.next rfl
  refine h.seq (Rch.of_eq ?_)
  simp only [BF.cfg, blk, ← blk_ht]

theorem bounce1_steps (L R : List Nat) (p n m : Nat) : RchN (5 * (n + 2)) (BF.cfg ⟨.E, p :: L, (n + 8) :: 0 :: m :: R⟩)
    (BF.cfg ⟨.E, (p + 3) :: L, (n + 4) :: 0 :: (m + 1) :: R⟩) := by
  have h1 : Rch (BF.cfg ⟨.E, p :: L, (n + 8) :: 0 :: m :: R⟩)
      (BF.cfg ⟨.B, (n + 2 + 6) :: p :: hd L :: tl L, 0 :: m :: R⟩) := Rch.next rfl
  have h2 : Rch (BF.cfg ⟨.B, (n + 2 + 6) :: p :: hd L :: tl L, 0 :: m :: R⟩)
      (BF.cfg ⟨.D, (n + 2) :: p :: hd L :: tl L, 0 :: 0 :: 2 :: 0 :: (1 + m) :: R⟩) := Rch.next rfl
  have h3 := glide_steps (p :: hd L :: tl L) (0 :: (1 + m) :: R) (n + 2) 2
  have h4 : Rch (BF.cfg ⟨.D, 0 :: p :: hd L :: tl L, 0 :: 0 :: (2 + (n + 2)) :: 0 :: (1 + m) :: R⟩)
      (BF.cfg ⟨.E, (2 + p) :: hd L :: tl L, 0 :: (2 + (n + 2)) :: 0 :: (1 + m) :: R⟩) := Rch.next rfl
  have h5 : Rch (BF.cfg ⟨.E, (2 + p) :: hd L :: tl L, 0 :: (2 + (n + 2)) :: 0 :: (1 + m) :: R⟩)
      (BF.cfg ⟨.E, (2 + p + 1) :: hd L :: tl L, (2 + (n + 2)) :: 0 :: (1 + m) :: R⟩) := Rch.next rfl
  have h6 : BF.cfg ⟨.E, (2 + p + 1) :: hd L :: tl L, (2 + (n + 2)) :: 0 :: (1 + m) :: R⟩
      = BF.cfg ⟨.E, (p + 3) :: L, (n + 4) :: 0 :: (m + 1) :: R⟩ := by
    simp only [BF.cfg, blk, ← blk_ht]
    rw [show 2 + p + 1 = p + 3 by omega, show 2 + (n + 2) = n + 4 by omega, Nat.add_comm 1 m]
  exact (((h1.seq h2).count.seq h3).seq (h4.seq (h5.seq (Rch.of_eq h6))).count).less (by omega)

theorem bounce_steps (L R : List Nat) : ∀ k p n m, RchN (10 * (k * k)) (BF.cfg ⟨.E, p :: L, (n + 4 + 4 * k) :: 0 :: m :: R⟩)
    (BF.cfg ⟨.E, (p + 3 * k) :: L, (n + 4) :: 0 :: (m + k) :: R⟩)
  | 0, _, _, _ => (Rch.refl _).count
  | k + 1, p, n, m => by
    have h1 := bounce1_steps L R p (n + 4 * k) m
    have h2 := bounce_steps L R k (p + 3) n (m + 1)
    rw [show n + 4 + 4 * (k + 1) = n + 4 * k + 8 by omega, show p + 3 * (k + 1) = p + 3 + 3 * k by omega,
      show m + (k + 1) = m + 1 + k by omega]
    rw [show n + 4 * k + 4 = n + 4 + 4 * k by omega] at h1
    refine (h1.seq h2).less ?_
    rw [show (k + 1) * (k + 1) = k * k + 2 * k + 1 by simp only [Nat.add_mul, Nat.mul_add]; omega]
    omega

/-! ## From single tape to single tape -/

/-- Follows the block map to the next single tape: its size, and `c` plus the steps in units of 10 * 2^32.  Size 0: it halts or the fuel is used up. -/
def run : Nat → St → List Nat → List Nat → Nat → Nat × Nat
  | 0, _, _, _, c => (0, c)
  | f + 1, .D, l, 0 :: 0 :: m :: r, c =>
    let M := m + hd l
    if zeros (tl l) && zeros r then (M, c)
    else if 8 ≤ M ∧ hd r = 0 then
      let k := M / 4 - 1
      run f .B ((M % 4 + 4) :: (hd (tl l) + 3 + 3 * k) :: tl (tl l)) (0 :: (hd (tl r) + k) :: tl (tl r)) (c + k / 65536 * (k / 65536))
    else if 0 < M then run f .B (M :: (hd (tl l) + 3) :: tl (tl l)) r c
    else match next ⟨.D, l, 0 :: 0 :: m :: r⟩ with
      | none => (0, c)
      | some g => run f g.q g.l g.r c
  | f + 1, .B, a :: p :: l, 0 :: m :: r, c =>
    if 12 ≤ a then
      let k := a / 4 - 2
      run f .B ((a % 4 + 4) :: (p + 3 + 3 * k) :: l) (0 :: (m + 1 + k) :: r) (c + k / 65536 * (k / 65536))
    else if 6 ≤ a then run f .B ((a - 4) :: (p + 3) :: l) (0 :: (m + 1) :: r) c
    else if a = 5 then run f .D (p :: l) (0 :: 0 :: (m + 5) :: r) c
    else if a = 4 then run f .B ((m + 1) :: (p + 5) :: l) r c
    else if a = 3 then run f .B (p :: l) (0 :: 1 :: 0 :: (m + 1) :: r) c
    else if a = 2 then run f .F (p :: l) (0 :: 0 :: 0 :: (m + 1) :: r) c
    else match next ⟨.B, a :: p :: l, 0 :: m :: r⟩ with
      | none => (0, c)
      | some g => run f g.q g.l g.r c
  | f + 1, .B, a :: p :: l, b :: r, c =>
    if 1 ≤ a ∧ 2 ≤ b then run f .B ((a + b - 2) :: (p + 3) :: l) r c
    else match next ⟨.B, a :: p :: l, b :: r⟩ with
      | none => (0, c)
      | some g => run f g.q g.l g.r c
  | f + 1, .F, a :: p :: l, 0 :: r, c =>
    if 3 ≤ a then run f .B ((a - 2) :: (p + 3) :: l) r c
    else match next ⟨.F, a :: p :: l, 0 :: r⟩ with
      | none => (0, c)
      | some g => run f g.q g.l g.r c
  | f + 1, q, l, r, c =>
    match next ⟨q, l, r⟩ with
    | none => (0, c)
    | some g => run f g.q g.l g.r c

/-- One unit of the count. -/
abbrev U : Nat := 10 * 4294967296

theorem unit_le (k : Nat) : U * (k / 65536 * (k / 65536)) ≤ 10 * (k * k) := by
  have h : k / 65536 * 65536 ≤ k := Nat.div_mul_le_self k 65536
  have h2 := Nat.mul_le_mul h h
  rw [show k / 65536 * 65536 * (k / 65536 * 65536) = 4294967296 * (k / 65536 * (k / 65536)) by
    rw [Nat.mul_mul_mul_comm, Nat.mul_comm]] at h2
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 10 h2

/-- The cut: a glide, the turn at the left, `k` rounds, and the turn at the right. -/
theorem cut_steps (l r : List Nat) (m : Nat) (h8 : 8 ≤ m + hd l) (hr : hd r = 0) :
    RchN (10 * (((m + hd l) / 4 - 1) * ((m + hd l) / 4 - 1))) (BF.cfg ⟨.D, l, 0 :: 0 :: m :: r⟩)
      (BF.cfg ⟨.B, ((m + hd l) % 4 + 4) :: (hd (tl l) + 3 + 3 * ((m + hd l) / 4 - 1)) :: tl (tl l),
        0 :: (hd (tl r) + ((m + hd l) / 4 - 1)) :: tl (tl r)⟩) := by
  have h1 := to_E l r m
  generalize hM : m + hd l = M at *
  have h2 := bounce_steps (tl (tl l)) (tl (tl r)) (M / 4 - 1) (hd (tl l) + 3) (M % 4) (hd (tl r))
  rw [show M % 4 + 4 + 4 * (M / 4 - 1) = M by omega] at h2
  have e : BF.cfg ⟨.E, (hd (tl l) + 3) :: tl (tl l), M :: r⟩ = BF.cfg ⟨.E, (hd (tl l) + 3) :: tl (tl l), M :: 0 :: hd (tl r) :: tl (tl r)⟩ := by
    simp only [BF.cfg, blk]
    rw [← blk_ht (tl r), blk_ht r, hr]
  have h3 := (Rch.of_eq e).count.seq h2
  have h4 := turn_E (hd (tl l) + 3 + 3 * (M / 4 - 1)) (M % 4 + 3) (tl (tl l)) (0 :: (hd (tl r) + (M / 4 - 1)) :: tl (tl r))
  exact ((h1.count.seq h3).seq h4.count).less (by omega)

/-- Two lists that differ by blocks written out by `hd` and `tl` stand for the same tape. -/
theorem B_next {l r : List Nat} {a p m : Nat} {g g' : BF} (h : next ⟨.B, a :: p :: l, 0 :: m :: r⟩ = some g)
    (e : g.cfg = g'.cfg := by simp only [BF.cfg, hd, tl, blk, ← blk_ht, Nat.add_comm, Nat.add_sub_cancel, Nat.add_sub_cancel_left]) :
    Rch (BF.cfg ⟨.B, a :: p :: l, 0 :: m :: r⟩) g'.cfg :=
  (Rch.next h).seq (Rch.of_eq e)

theorem B_D (l r : List Nat) (a p m : Nat) (h : 6 ≤ a) :
    Rch (BF.cfg ⟨.B, a :: p :: l, 0 :: m :: r⟩) (BF.cfg ⟨.D, (a - 6) :: p :: l, 0 :: 0 :: 2 :: 0 :: (m + 1) :: r⟩) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact B_next rfl

theorem B_4 (l r : List Nat) (p m : Nat) :
    Rch (BF.cfg ⟨.B, 4 :: p :: l, 0 :: m :: r⟩) (BF.cfg ⟨.B, (m + 1) :: (p + 5) :: l, r⟩) := by
  have h1 : Rch (BF.cfg ⟨.B, 4 :: p :: l, 0 :: m :: r⟩) (BF.cfg ⟨.A, 0 :: (p + 5) :: l, m :: r⟩) := B_next rfl
  have h2 : Rch (BF.cfg ⟨.A, 0 :: (p + 5) :: l, m :: r⟩) (BF.cfg ⟨.B, (0 + m + 1) :: (p + 5) :: l, hd r :: tl r⟩) := Rch.next rfl
  refine h1.seq (h2.seq (Rch.of_eq ?_))
  simp only [BF.cfg, blk, ← blk_ht, Nat.zero_add]

theorem cut_B (l r : List Nat) (a p m : Nat) (h : 12 ≤ a) :
    RchN (10 * ((a / 4 - 2) * (a / 4 - 2))) (BF.cfg ⟨.B, a :: p :: l, 0 :: m :: r⟩)
      (BF.cfg ⟨.B, (a % 4 + 4) :: (p + 3 + 3 * (a / 4 - 2)) :: l, 0 :: (m + 1 + (a / 4 - 2)) :: r⟩) := by
  have h1 := B_D l r a p m (by omega)
  have h2 := cut_steps ((a - 6) :: p :: l) (0 :: (m + 1) :: r) 2 (by show 8 ≤ 2 + (a - 6); omega) rfl
  simp only [hd, tl] at h2
  rw [show (2 + (a - 6)) / 4 - 1 = a / 4 - 2 by omega, show (2 + (a - 6)) % 4 = a % 4 by omega] at h2
  exact (h1.count.seq h2).less (by omega)

theorem B_join (l r : List Nat) (a p b : Nat) (h : 1 ≤ a ∧ 2 ≤ b) :
    Rch (BF.cfg ⟨.B, a :: p :: l, b :: r⟩) (BF.cfg ⟨.B, (a + b - 2) :: (p + 3) :: l, r⟩) := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le' h.1
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' h.2
  have h1 : Rch (BF.cfg ⟨.B, (x + 1) :: p :: l, (y + 2) :: r⟩) (BF.cfg ⟨.B, (x + y + 1) :: (3 + p) :: l, hd r :: tl r⟩) :=
    Rch.next (by rcases x with _ | _ | _ | _ | _ | _ | x <;> rfl)
  refine h1.seq (Rch.of_eq ?_)
  rw [show x + 1 + (y + 2) - 2 = x + y + 1 by omega, Nat.add_comm 3 p]
  simp only [BF.cfg, blk, ← blk_ht]

theorem F_turn (l r : List Nat) (a p : Nat) (h : 3 ≤ a) :
    Rch (BF.cfg ⟨.F, a :: p :: l, 0 :: r⟩) (BF.cfg ⟨.B, (a - 2) :: (p + 3) :: l, r⟩) := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le' h
  have h1 : Rch (BF.cfg ⟨.F, (x + 3) :: p :: l, 0 :: r⟩) (BF.cfg ⟨.B, (x + 1) :: (3 + p) :: l, hd r :: tl r⟩) := Rch.next rfl
  refine h1.seq (Rch.of_eq ?_)
  rw [show x + 3 - 2 = x + 1 by omega, Nat.add_comm 3 p]
  simp only [BF.cfg, blk, ← blk_ht]

theorem run_sound : ∀ f q l r c n c', run f q l r c = (n, c') → n ≠ 0 →
    ∃ d, c' = c + d ∧ RchN (U * d) (BF.cfg ⟨q, l, r⟩) (one n).cfg
  | 0, _, _, _, _, _, _, h, h0 => by cases h; exact absurd rfl h0
  | f + 1, q, l, r, c, n, c', h, h0 => by
    have base : ∀ {o : Option BF}, next ⟨q, l, r⟩ = o → (match o with
        | none => (0, c)
        | some g => run f g.q g.l g.r c) = (n, c') → ∃ d, c' = c + d ∧ RchN (U * d) (BF.cfg ⟨q, l, r⟩) (one n).cfg := by
      intro o ho h
      cases o with
      | none => cases h; exact absurd rfl h0
      | some g =>
        obtain ⟨d, e, hd⟩ := run_sound f _ _ _ _ _ _ h h0
        exact ⟨d, e, ((Rch.next ho).count.seq hd).less (by omega)⟩
    by_cases hs : ∃ m r', q = .D ∧ r = 0 :: 0 :: m :: r'
    · obtain ⟨m, r, rfl, rfl⟩ := hs
      rw [run] at h
      dsimp only at h
      split at h
      · next hz =>
        cases h
        refine ⟨0, rfl, ?_⟩
        simp only [Bool.and_eq_true] at hz
        have h1 := (glide_to l r m).count
        have e : BF.cfg ⟨.D, 0 :: tl l, 0 :: 0 :: (m + hd l) :: r⟩ = (one (m + hd l)).cfg := by
          simp only [BF.cfg, one, blk, blk_zeros _ hz.1, blk_zeros _ hz.2]
          exact cfg_eq cons_false_blank rfl
        rw [e] at h1
        exact h1
      · split at h
        · next h8 =>
          obtain ⟨d, e, hd⟩ := run_sound f _ _ _ _ _ _ h h0
          refine ⟨_, by rw [e, Nat.add_assoc], ((cut_steps l r m h8.1 h8.2).seq hd).less ?_⟩
          rw [Nat.mul_add]
          exact Nat.add_le_add_right (unit_le _) _
        · split at h
          · next hp =>
            obtain ⟨d, e, hd'⟩ := run_sound f _ _ _ _ _ _ h h0
            have h1 := to_E l r m
            have h4 := turn_E (hd (tl l) + 3) (m + hd l - 1) (tl (tl l)) r
            rw [show m + hd l - 1 + 1 = m + hd l by omega] at h4
            exact ⟨d, e, ((h1.seq h4).count.seq hd').less (by omega)⟩
          · exact base rfl h
    by_cases hb : ∃ a p l' m r', q = .B ∧ l = a :: p :: l' ∧ r = 0 :: m :: r'
    · obtain ⟨a, p, l, m, r, rfl, rfl, rfl⟩ := hb
      have go : ∀ {q' l' r'}, Rch (BF.cfg ⟨.B, a :: p :: l, 0 :: m :: r⟩) (BF.cfg ⟨q', l', r'⟩) → run f q' l' r' c = (n, c') →
          ∃ d, c' = c + d ∧ RchN (U * d) (BF.cfg ⟨.B, a :: p :: l, 0 :: m :: r⟩) (one n).cfg := by
        intro q' l' r' h1 h
        obtain ⟨d, e, hd⟩ := run_sound f _ _ _ _ _ _ h h0
        exact ⟨d, e, (h1.count.seq hd).less (by omega)⟩
      rw [run] at h
      dsimp only at h
      split at h
      · next h12 =>
        obtain ⟨d, e, hd⟩ := run_sound f _ _ _ _ _ _ h h0
        refine ⟨_, by rw [e, Nat.add_assoc], ((cut_B l r a p m h12).seq hd).less ?_⟩
        rw [Nat.mul_add]
        exact Nat.add_le_add_right (unit_le _) _
      split at h
      · next _ h6 =>
        refine go ?_ h
        have h1 := B_D l r a p m h6
        have h2 := to_E ((a - 6) :: p :: l) (0 :: (m + 1) :: r) 2
        have h3 := turn_E (p + 3) (a - 5) l (0 :: (m + 1) :: r)
        rw [show a - 5 + 1 = 2 + (a - 6) by omega] at h3
        rw [show a - 4 = 2 + (a - 6) by omega]
        exact h1.seq (h2.seq h3)
      split at h
      · next _ _ h5 => subst h5; exact go (B_next rfl) h
      split at h
      · next _ _ _ h4 => subst h4; exact go (B_4 l r p m) h
      split at h
      · next _ _ _ _ h3 => subst h3; exact go (B_next rfl) h
      split at h
      · next _ _ _ _ _ h2 => subst h2; exact go (B_next rfl) h
      · exact base rfl h
    by_cases hb2 : ∃ a p l' b r', q = .B ∧ l = a :: p :: l' ∧ r = b :: r'
    · obtain ⟨a, p, l, b, r, rfl, rfl, rfl⟩ := hb2
      rw [run] at h
      · split at h
        · next hab =>
          obtain ⟨d, e, hd⟩ := run_sound f _ _ _ _ _ _ h h0
          exact ⟨d, e, ((B_join l r a p b hab).count.seq hd).less (by omega)⟩
        · exact base rfl h
      · intro m r' h1 h2; subst h1 h2; exact hb ⟨a, p, l, m, r', rfl, rfl, rfl⟩
    by_cases hf : ∃ a p l' r', q = .F ∧ l = a :: p :: l' ∧ r = 0 :: r'
    · obtain ⟨a, p, l, r, rfl, rfl, rfl⟩ := hf
      rw [run] at h
      split at h
      · next ha =>
        obtain ⟨d, e, hd⟩ := run_sound f _ _ _ _ _ _ h h0
        exact ⟨d, e, ((F_turn l r a p ha).count.seq hd).less (by omega)⟩
      · exact base rfl h
    · rw [run] at h
      · exact base rfl h
      · intro m r' h1 h2; exact hs ⟨m, r', h1, h2⟩
      · intro a p l' m r' h1 h2 h3; exact hb ⟨a, p, l', m, r', h1, h2, h3⟩
      · intro a p l' b r' h1 h2 h3; exact hb2 ⟨a, p, l', b, r', h1, h2, h3⟩
      · intro a p l' r' h1 h2 h3; exact hf ⟨a, p, l', r', h1, h2, h3⟩

theorem one_start (n : Nat) : Rch (one n).cfg (BF.cfg ⟨.E, [3], [n]⟩) := by
  have h1 : Rch (one n).cfg (BF.cfg ⟨.E, [2], [0, n]⟩) := Rch.next rfl
  have h2 : Rch (BF.cfg ⟨.E, [2], [0, n]⟩) (BF.cfg ⟨.E, [3, 0], [n]⟩) := Rch.next rfl
  refine h1.seq (h2.seq (Rch.of_eq ?_))
  simp only [BF.cfg, blk, rep_zero, cons_false_blank]

/-- From single tape to single tape, until one has size `b`: the count, or `none` if none has. -/
def walk (b : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | f + 1, n, c =>
    if b ≤ n then if n = b then some c else none
    else match run 1000000 .E [3] [n] c with
      | (n', c') => if n' = 0 then none else walk b f n' c'

theorem walk_sound (b : Nat) : ∀ f n c c', walk b f n c = some c' → ∃ d, c' = c + d ∧ RchN (U * d) (one n).cfg (one b).cfg
  | 0, _, _, _, h => by cases h
  | f + 1, n, c, c', h => by
    unfold walk at h
    split at h
    · split at h
      · next hb => cases h; exact ⟨0, rfl, hb ▸ (Rch.refl _).count⟩
      · cases h
    · split at h
      next n' c1 hr =>
      split at h
      · cases h
      · next h0 =>
        obtain ⟨d, e, hd⟩ := run_sound _ _ _ _ _ _ _ hr h0
        obtain ⟨d', e', hd'⟩ := walk_sound b f _ _ _ h
        refine ⟨d + d', by omega, (((one_start n).count.seq hd).seq hd').less ?_⟩
        rw [Nat.mul_add]; omega

/-! ## The parts at the same time -/

/-- The parts between the given sizes, each as a task: the sum of their counts, or `none` if one part misses its end. -/
def parts : List Nat → List (Task (Option Nat))
  | a :: b :: t => Task.spawn (fun _ => walk b b a 0) :: parts (b :: t)
  | _ => []

def total : List (Task (Option Nat)) → Option Nat
  | [] => some 0
  | t :: ts => match t.get, total ts with
    | some a, some b => some (a + b)
    | _, _ => none

theorem parts_sound : ∀ (a : Nat) (t : List Nat) (k : Nat), total (parts (a :: t)) = some k → ∃ b, RchN (U * k) (one a).cfg (one b).cfg
  | a, [], k, h => by cases h; exact ⟨a, (Rch.refl _).count⟩
  | a, b :: t, k, h => by
    simp only [parts, total] at h
    split at h
    · next x y hx hy =>
      cases h
      obtain ⟨d, e, hd⟩ := walk_sound b _ _ _ _ hx
      obtain ⟨b', hb⟩ := parts_sound b t y hy
      refine ⟨b', (hd.seq hb).less ?_⟩
      rw [Nat.mul_add, show x = d by omega]; exact Nat.le_refl _
    · cases h

/-- Steps from blank tape, in units of 10 * 2^32, through the single tapes of 94 and of the given sizes. -/
def far (t : List Nat) : Nat := (total (parts (94 :: t))).getD 0

/-- **What the parts give.** -/
theorem far_runs {t : List Nat} {K : Nat} (h : decide (K ≤ U * far t) = true) : ∃ c, steps K init = some c := by
  have h := of_decide_eq_true h
  have : ∃ c, RchN (U * far t) init c := by
    unfold far
    cases e : total (parts (94 :: t)) with
    | none => exact ⟨_, (Rch.refl _).count.less (Nat.le_refl _)⟩
    | some k =>
      obtain ⟨b, hb⟩ := parts_sound 94 t k e
      exact ⟨_, (start_94.count.seq hb).less (by simp only [Option.getD_some]; omega)⟩
  obtain ⟨c, n, hn, hc⟩ := this
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans h hn)
  exact steps_le trans hc

#print axioms far_runs

end H36498
