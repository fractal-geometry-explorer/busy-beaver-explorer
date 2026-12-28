import Runs

/-!
# One round on runs of digits, and the bound

`next` computes the state at the next time the left counter is 0, or says `none`.  Every size it needs is checked, so nothing is assumed about the orbit.
-/

namespace H65140

namespace RoundMap

open TM

/-- The blocks that go over to the left counter at the start of a round: the left counter `ks`, the block of `i + 1` digits, and behind it the
digits `q` with the top digit, `W + 1` in all.  The result is the left counter and the digits when a new gap appears. -/
def lead : Nat → Bool → Nat → Runs → Nat → Runs → Nat → Option (Nat × Runs × Runs × Nat)
  | 0, _, _, _, _, _, _ => none
  | f + 1, first, len, ks, i, q, W =>
    match sub 1000000 false ks (if first then [(false, 1), (true, i)] else [(true, i + 1)]) with
    | none => none
    | some k1 =>
      let s := (3 * i + 1) / 2
      let ks := mc true s (mc false 1 k1)
      if i % 2 = 0 then (if 1 ≤ W then some (len + 1 + s, ks, q, W) else none) else
        match drop q with
        | none => none
        | some (j, q) => if j + 1 ≤ W then lead f false (len + 1 + s) ks j q (W - 1 - j) else none

theorem split_top {q j m W : Nat} (h : (2 * q + 1) * 2 ^ j = m + 2 ^ (j + 1 + W)) (hm : m < 2 ^ (j + 1 + W)) :
    ∃ m', m' < 2 ^ W ∧ q = m' + 2 ^ W ∧ m = (2 * m' + 1) * 2 ^ j := by
  have hp := Nat.two_pow_pos j
  have e : 2 ^ (j + 1 + W) = (2 * 2 ^ W) * 2 ^ j := by rw [← pow_succ', ← Nat.pow_add]; congr 1; omega
  rw [e] at h hm
  have h1 : 2 * 2 ^ W ≤ 2 * q + 1 := Nat.le_of_mul_le_mul_right (by omega : (2 * 2 ^ W) * 2 ^ j ≤ (2 * q + 1) * 2 ^ j) hp
  have h2 : 2 * q + 1 < 2 * (2 * 2 ^ W) := Nat.lt_of_mul_lt_mul_right
    (by rw [Nat.mul_assoc 2 (2 * 2 ^ W)]; omega : (2 * q + 1) * 2 ^ j < (2 * (2 * 2 ^ W)) * 2 ^ j)
  refine ⟨q - 2 ^ W, by omega, by omega, ?_⟩
  have : (2 * (q - 2 ^ W) + 1) * 2 ^ j + (2 * 2 ^ W) * 2 ^ j = (2 * q + 1) * 2 ^ j := by rw [← Nat.add_mul]; congr 1; omega
  omega

theorem lead_spec (T : Tape) : ∀ (f : Nat) (first : Bool) (len : Nat) (ks : Runs) (i : Nat) (q : Runs) (W m : Nat) {l : Nat} {k2 q2 : Runs}
    {W2 : Nat}, dlen ks = len → val q = m + 2 ^ W → m < 2 ^ W → dlen q = W + 1 → lead f first len ks i q W = some (l, k2, q2, W2) →
    ∃ m2, dlen k2 = l ∧ val q2 = m2 + 2 ^ W2 ∧ m2 < 2 ^ W2 ∧ dlen q2 = W2 + 1 ∧ 1 ≤ W2 ∧
      ReachN 0 (BC len (val ks) (Ew i (if first then 1 else 0) (cons true (Dg W m T))))
        (BC l (val k2) (cons true (cons false (Ew (W2 - 1) m2 T))))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | f + 1, first, len, ks, i, q, W, m, l, k2, q2, W2, hl, hq, hm, hd, h => by
    unfold lead at h
    split at h
    · cases h
    · rename_i k1 hs
      obtain ⟨s1, s2⟩ := sub_spec _ _ _ _ _ hs
      have hp := Nat.two_pow_pos i
      have hp1 := pow_succ' i
      have hk := val_lt ks
      rw [hl] at hk
      have ed : val (if first then [(false, 1), (true, i)] else [(true, i + 1)]) = 2 ^ (i + 1) - 1 - (if first then 1 else 0) := by
        cases first <;> simp [val] <;> omega
      rw [ed] at s1
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at s1
      obtain ⟨a1, a2⟩ := mc_spec false 1 k1
      obtain ⟨b1, b2⟩ := mc_spec true ((3 * i + 1) / 2) (mc false 1 k1)
      have hps := Nat.two_pow_pos ((3 * i + 1) / 2)
      have ek : val (mc true ((3 * i + 1) / 2) (mc false 1 k1))
          = (2 * (val ks - (2 ^ (i + 1) - 1 - (if first then 1 else 0))) + 1) * 2 ^ ((3 * i + 1) / 2) - 1 := by
        rw [b1, a1, show val ks - (2 ^ (i + 1) - 1 - (if first then 1 else 0)) = val k1 by omega, Nat.add_mul, Nat.one_mul,
          Nat.mul_comm (2 * val k1)]
        simp only [Bool.cond_true, Bool.cond_false, Nat.pow_one, Nat.zero_add]
        omega
      have el : dlen (mc true ((3 * i + 1) / 2) (mc false 1 k1)) = len + 1 + (3 * i + 1) / 2 := by rw [b2, a2, s2]; omega
      cases W with
      | zero =>
        simp only at h
        split at h
        · simp at h
        · split at h
          · cases h
          · simp at h
      | succ W =>
        have h1 := block T len (val ks) i (if first then 1 else 0) W m hk (by split <;> omega) (by omega)
        rw [← ek] at h1
        simp only at h
        split at h
        · rename_i hi
          rw [if_pos (by omega)] at h
          cases h
          rw [hi, BEq.rfl, Bool.cond_true] at h1
          exact ⟨m, el, hq, hm, hd, by omega, h1⟩
        · rename_i hi
          split at h
          · cases h
          · rename_i j q1 hdr
            obtain ⟨d1, d2⟩ := drop_spec q hdr
            split at h
            · rename_i hj
              obtain ⟨W', rfl⟩ : ∃ w, W = j + w := ⟨W - j, by omega⟩
              rw [show j + W' + 1 - 1 - j = W' by omega] at h
              rw [show j + W' + 1 = j + 1 + W' by omega] at hq hm
              obtain ⟨m', c1, c2, rfl⟩ := split_top (d1.symm.trans hq) hm
              rw [show i % 2 = 1 by omega, show ((1 : Nat) == 0) = false from rfl, Bool.cond_false, block_odd] at h1
              obtain ⟨m2, e1, e2, e3, e4, e5, e6⟩ := lead_spec T f false _ _ j q1 W' m' el c2 c1 (by omega) h
              exact ⟨m2, e1, e2, e3, e4, e5, h1.trans' e6⟩
            · cases h

/-- The state when the left counter is 0: the kind of the top digit, the digits of the left counter, and the right one plus 1, with `B` digits. -/
structure S where
  t : Top
  L : Nat
  B : Nat
  x : Runs

/-- The machine gets to the state.  (If the right counter plus 1 is a power of 2, the state is not of this form, and nothing is said.) -/
def S.Ok (s : S) : Prop :=
  2 ≤ s.B ∧ dlen s.x = s.B ∧ 2 ^ s.B ≤ 2 * val s.x ∧ ∀ y, val s.x = y + 2 ^ (s.B - 1) → 1 ≤ y → y < 2 ^ (s.B - 1) →
    ReachN (if s.t = .z then val s.x - 2 else 0) init (St3 s.t s.L (s.B - 2) (y - 1))

/-- Is the last run one of at least two digits 1? -/
def top2 : Runs → Bool
  | [] => false
  | [(c, n)] => c && decide (2 ≤ n)
  | _ :: b :: r => top2 (b :: r)

theorem top2_spec : ∀ l : Runs, top2 l = true → 3 * 2 ^ dlen l ≤ 4 * val l
  | [], h => by cases h
  | [(c, n)], h => by
    simp only [top2, Bool.and_eq_true, decide_eq_true_eq] at h
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) h.2
    simp only [val, dlen, h.1, Bool.cond_true, Nat.add_zero, Nat.mul_zero]
    omega
  | (c, n) :: b :: r, h => by
    have h1 := Nat.mul_le_mul_left (2 ^ n) (top2_spec (b :: r) h)
    rw [val.eq_2, dlen.eq_2, Nat.pow_add, Nat.mul_add, Nat.mul_left_comm 4, Nat.mul_left_comm 3]
    omega

/-- The block of `N` ones goes over to a left counter `k` of `l` digits, and a long count follows. -/
def tripS (l : Nat) (k : Runs) (N : Nat) : Option S :=
  let s := (N + 1) / 2
  let x := if N % 2 = 0 then mc true 1 (mc false (s - 1) (mc true 1 k)) else mc false s (mc true 1 k)
  let r := trim x
  let B := l + 1 + s - r.2
  if 1 ≤ s ∧ 2 ≤ B then some ⟨.z, l + 1 + s, B, r.1⟩ else none

/-- The new right counter plus 1, when the left counter ran out before a push. -/
def lowS (t : Top) (l b : Nat) (u k : Runs) (up : Bool) : Option S :=
  if b ≤ l then
    match sub 1000000 false (snoc (snoc u false (l - b)) true 1) (flip k) with
    | none => none
    | some y =>
      let r := trim y
      let B := l + 1 - r.2
      if b + 1 = B ∨ up ∧ b < B then some ⟨t, l, B, r.1⟩ else none
  else none

/-- One round. -/
def next (s : S) : Option S :=
  match drop s.x with
  | none => none
  | some (i, q) =>
    if i + 3 ≤ s.B then
      match lead 1000 true s.L [(true, s.L)] i q (s.B - i - 2) with
      | none => none
      | some (l, k, q, W) =>
        match drop q with
        | none => none
        | some (j, q1) =>
          if j + 1 ≤ W then
            let b := W + 2
            let u := mc true 1 q
            match s.t with
            | .z => lowS .p1 l b u k true
            | .p1 =>
              match (if b + 1 ≤ l then sub 1000000 false (snoc (snoc u false 1) true (l - b - 1)) (flip k) else none) with
              | some k => tripS l k (3 * (W + 1))
              | none => lowS .p0 l b u k false
            | .p0 =>
              if j + 2 ≤ W ∧ top2 q1 ∧ b ≤ l then
                match sub 1000000 false (snoc u true (l - b)) (flip k) with
                | some k => tripS l k (3 * (W - 1) + 2)
                | none => none
              else none
          else none
    else none

theorem tripS_ok {R : Tape} {N l : Nat} {k : Runs} {s : S} {n : Nat} (H : Hits R N blank) (hk : dlen k = l)
    (hr : ReachN n init (BC l (val k) R)) (h : tripS l k N = some s) : s.Ok := by
  unfold tripS at h
  simp only at h
  generalize hx : (if N % 2 = 0 then mc true 1 (mc false ((N + 1) / 2 - 1) (mc true 1 k)) else mc false ((N + 1) / 2) (mc true 1 k)) = x at h
  split at h
  case isFalse => cases h
  rename_i hB
  cases h
  obtain ⟨h1, h2, h9⟩ := trim_spec x
  have hv : val x = (2 * val k + 1) * 2 ^ ((N + 1) / 2) + (if N % 2 = 0 then 1 else 0) ∧ dlen x = l + 1 + (N + 1) / 2 := by
    subst hx
    obtain ⟨a1, a2⟩ := mc_spec true 1 k
    split
    · obtain ⟨b1, b2⟩ := mc_spec false ((N + 1) / 2 - 1) (mc true 1 k)
      obtain ⟨c1, c2⟩ := mc_spec true 1 (mc false ((N + 1) / 2 - 1) (mc true 1 k))
      have e : 2 ^ ((N + 1) / 2) = 2 * 2 ^ ((N + 1) / 2 - 1) := by rw [← pow_succ']; congr 1; omega
      refine ⟨?_, by omega⟩
      rw [c1, b1, a1, e]
      simp only [Bool.cond_true, Bool.cond_false, Nat.pow_one]
      grind
    · obtain ⟨b1, b2⟩ := mc_spec false ((N + 1) / 2) (mc true 1 k)
      refine ⟨?_, by omega⟩
      rw [b1, a1]
      simp only [Bool.cond_true, Bool.cond_false, Nat.pow_one]
      grind
  have hlt := val_lt k
  rw [hk] at hlt
  have h9 := h9 (by intro h; rw [h] at h2; simp only [dlen] at h2; omega)
  rw [show dlen (trim x).1 = l + 1 + (N + 1) / 2 - (trim x).2 by omega] at h9
  refine ⟨hB.2, by simp only; omega, h9, ?_⟩
  simp only [ite_true]
  intro y hy h3 h4
  rw [h1, hv.1] at hy
  rw [h1, hv.1]
  generalize l + 1 + (N + 1) / 2 - (trim x).2 = B at *
  have e : B - 1 = B - 2 + 1 := by omega
  rw [e] at hy h4
  have h5 := trip H l (val k) (B - 2) (y - 1) hlt (by omega) (by split <;> simp_all <;> omega)
  exact (hr.trans' h5).mono (by split <;> simp_all <;> omega)

theorem lowS_val {t : Top} {l b : Nat} {u k : Runs} {up : Bool} {s : S} (hu : dlen u = b) (hk : dlen k = l)
    (h : lowS t l b u k up = some s) :
    s.t = t ∧ s.L = l ∧ dlen s.x = s.B ∧ val s.x = val u + val k + 1 ∧ b + 1 ≤ s.B ∧ 2 ^ s.B ≤ 2 * val s.x ∧ (up = false → s.B = b + 1) := by
  unfold lowS at h
  split at h
  case isFalse => cases h
  rename_i hb
  split at h
  · cases h
  · rename_i y hs
    simp only at h
    split at h
    case isFalse => cases h
    rename_i hB
    cases h
    obtain ⟨h1, h2, h9⟩ := trim_spec y
    obtain ⟨s1, s2⟩ := sub_spec _ _ _ _ _ hs
    obtain ⟨a1, a2⟩ := snoc_spec false (l - b) u
    obtain ⟨b1, b2⟩ := snoc_spec true 1 (snoc u false (l - b))
    obtain ⟨f1, _⟩ := flip_spec k
    rw [hk] at f1
    rw [b1, a1, a2, hu, show b + (l - b) = l by omega] at s1
    simp only [Bool.cond_true, Bool.cond_false, Nat.mul_zero, Nat.pow_one, Bool.false_eq_true, ite_false, Nat.add_zero,
      show 2 - 1 = 1 from rfl, Nat.mul_one] at s1
    have h9 := h9 (by intro h; rw [h] at h2; simp only [dlen] at h2; omega)
    rw [show dlen (trim y).1 = l + 1 - (trim y).2 by omega] at h9
    refine ⟨rfl, rfl, by simp only; omega, by rw [h1]; omega, by simp only; omega, h9, ?_⟩
    intro hup
    subst hup
    simp only [Bool.false_eq_true, false_and, or_false] at hB
    exact hB.symm

theorem ones_top {a c l : Nat} (h : a + c = l) : 2 ^ a * (2 ^ c - 1) + 2 ^ a = 2 ^ l := by
  have := Nat.two_pow_pos c
  rw [← h, Nat.pow_add]
  generalize 2 ^ c = C at *
  obtain ⟨C, rfl⟩ : ∃ n, C = n + 1 := ⟨C - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.mul_succ]

theorem next_ok {s s' : S} (h0 : s.Ok) (h : next s = some s') : s'.Ok := by
  obtain ⟨t, L, B, x⟩ := s
  obtain ⟨hB, hd, hx, hr⟩ := h0
  simp only at hB hd hx hr
  unfold next at h
  simp only at h
  split at h
  · cases h
  rename_i i q hq
  split at h
  case isFalse => cases h
  rename_i hi
  split at h
  · cases h
  rename_i l k q2 W hl
  split at h
  · cases h
  rename_i j q1 hq1
  split at h
  case isFalse => cases h
  rename_i hj
  obtain ⟨d1, d2⟩ := drop_spec x hq
  obtain ⟨W0, rfl⟩ : ∃ w, B = i + 1 + w + 1 := ⟨B - i - 2, by omega⟩
  rw [show i + 1 + W0 + 1 - i - 2 = W0 by omega] at hl
  rw [show i + 1 + W0 + 1 - 1 = i + 1 + W0 by omega, show i + 1 + W0 + 1 - 2 = i + W0 by omega] at hr
  have hlt := val_lt x
  rw [hd, pow_succ'] at hlt
  rw [pow_succ'] at hx
  obtain ⟨m0, c1, c2, c3⟩ := split_top (q := val q) (j := i) (m := val x - 2 ^ (i + 1 + W0)) (W := W0) (by omega) (by omega)
  have hpi := Nat.two_pow_pos i
  have hy : 1 ≤ val x - 2 ^ (i + 1 + W0) := by rw [c3]; exact Nat.mul_pos (by omega) hpi
  have r1 := hr (val x - 2 ^ (i + 1 + W0)) (by omega) hy (by omega)
  rw [c3] at r1
  have r2 := (r1.trans' (round_start t L i W0 m0 c1)).mono (Nat.zero_le _)
  obtain ⟨m, e1, e2, e3, e4, e5, e6⟩ := lead_spec (E t) 1000 true L [(true, L)] i q W0 m0 rfl c2 c1 (by omega) hl
  rw [show val [(true, L)] = 2 ^ L - 1 by simp [val]] at e6
  have r3 := r2.trans' e6
  obtain ⟨g1, g2⟩ := drop_spec q2 hq1
  obtain ⟨W1, rfl⟩ : ∃ w, W = j + 1 + w := ⟨W - j - 1, by omega⟩
  obtain ⟨m1, f1, f2, rfl⟩ := split_top (g1.symm.trans e2) e3
  have hk := val_lt k
  rw [e1] at hk
  obtain ⟨u1, u2⟩ := mc_spec true 1 q2
  simp only [Bool.cond_true, Nat.pow_one] at u1
  have ep : 2 ^ (j + W1 + 2) = 2 * 2 ^ (j + 1 + W1) := by rw [← pow_succ']; congr 1; omega
  have eb : 2 ^ (j + 1 + W1 + 2) = 2 * 2 ^ (j + W1 + 2) := by rw [← pow_succ']; congr 1; omega
  rw [show j + 1 + W1 - 1 = j + W1 by omega] at r3
  have key : 2 ^ (j + 1 + W1 + 2) ≤ val (mc true 1 q2) + val k + 1 → ∃ H J k', H + J = j + W1 ∧
      (1 ≤ W1 → 2 ^ (W1 - 1) ≤ m1 → 1 ≤ J) ∧ k' + 2 ^ (j + 1 + W1 + 2) = val (mc true 1 q2) + val k + 1 ∧ k' < 2 ^ l ∧
      ReachN 0 init (BC l k' (GF H J (2 ^ J - 1) (E t))) := by
    intro hh
    have hm1 := Nat.mul_le_mul_left 2 (Nat.le_of_lt e3)
    obtain ⟨H, J, k', a1, a2, a3, a4⟩ := gap_round (E t) l (val k) j W1 m1 hk f1 (by omega)
    exact ⟨H, J, k', a1, a2, by omega, by omega, r3.trans' a4⟩
  have low : ∀ {t' : Top} {up : Bool}, lowS t' l (j + 1 + W1 + 2) (mc true 1 q2) k up = some s' → t' ≠ .z →
      (∀ H J k' y, H + J = j + W1 → 1 ≤ k' → k' < 2 ^ l → ReachN 0 init (BC l k' (GF H J (2 ^ J - 1) (E t))) →
        k' + 2 ^ (j + 1 + W1 + 2) = y + 2 ^ (s'.B - 1) → 1 ≤ y → y < 2 ^ (s'.B - 1) → (up = false → s'.B = j + 1 + W1 + 2 + 1) →
        ReachN 0 init (St3 t' l (s'.B - 2) (y - 1))) → s'.Ok := by
    intro t' up hlow hz hall
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := lowS_val (by omega) e1 hlow
    refine ⟨by omega, p3, p6, ?_⟩
    intro y hy1 hy2 hy3
    have hle : 2 ^ (j + 1 + W1 + 2) ≤ 2 ^ (s'.B - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨H, J, k', a1, _, a3, a4, a5⟩ := key (by omega)
    rw [p1, p2, if_neg hz]
    exact hall H J k' y a1 (by omega) a4 a5 (by omega) hy2 hy3 p7
  cases t with
  | z =>
    simp only at h
    refine low h (by simp) ?_
    intro H J k' y a1 a2 a3 a4 a5 a6 a7 _
    have h1 := top_z H J l k' a3 a2
    have hB1 : s'.B - 1 = s'.B - 2 + 1 := by
      have : 2 ≤ s'.B := by obtain ⟨_, _, _, _, p5, _⟩ := lowS_val (by omega) e1 h; omega
      omega
    rw [hB1] at a5 a7
    have h2 := climb l (s'.B - 2) (y - 1) (by omega) (k' - 1) (H + J + 2) (by omega)
      (by rw [show H + J + 2 + 1 = j + 1 + W1 + 2 by omega]; omega)
    exact ((a4.trans' h1).trans' h2).mono (Nat.zero_le _)
  | p1 =>
    simp only at h
    split at h
    · rename_i k3 hk3
      split at hk3
      case isFalse => cases hk3
      rename_i hb
      obtain ⟨s1, s2⟩ := sub_spec _ _ _ _ _ hk3
      obtain ⟨a1, a2⟩ := snoc_spec false 1 (mc true 1 q2)
      obtain ⟨b1, b2⟩ := snoc_spec true (l - (j + 1 + W1 + 2) - 1) (snoc (mc true 1 q2) false 1)
      obtain ⟨g1, _⟩ := flip_spec k
      have hp := Nat.two_pow_pos (l - (j + 1 + W1 + 2) - 1)
      have e : 2 ^ (j + 1 + W1 + 2 + 1) * (2 ^ (l - (j + 1 + W1 + 2) - 1) - 1) + 2 ^ (j + 1 + W1 + 2 + 1) = 2 ^ l :=
        ones_top (by omega)
      rw [e1] at g1
      rw [b1, a1, a2, show dlen (mc true 1 q2) = j + 1 + W1 + 2 by omega] at s1
      simp only [Bool.cond_true, Bool.cond_false, Nat.mul_zero, Bool.false_eq_true, ite_false, Nat.add_zero] at s1
      have e8 := pow_succ' (j + 1 + W1 + 2)
      obtain ⟨H, J, k', a1, _, a3, a4, a5⟩ := key (by omega)
      have h1 := top_p1 H J l k' a4 (by omega)
      have h2 := fill l (k' - 1) (H + J + 2) 0 (E .p0) (by omega) (Nat.two_pow_pos _)
        (by rw [show H + J + 2 + 1 = j + 1 + W1 + 2 by omega]; omega)
      rw [show H + J + 2 + 1 = j + 1 + W1 + 2 by omega, show k' - 1 - (2 ^ (j + 1 + W1 + 2) - 1 - 0) = val k3 by omega] at h2
      have h3 := full_p0 (H + J + 2)
      rw [show 3 * (H + J + 2) = 3 * (j + 1 + W1 + 1) by omega] at h3
      exact tripS_ok h3 (by rw [s2, b2, a2]; omega) ((a5.trans' h1).trans' h2) h
    · refine low h (by simp) ?_
      intro H J k' y a1 a2 a3 a4 a5 a6 a7 a8
      have h1 := top_p1 H J l k' a3 a2
      have a8 := a8 rfl
      rw [a8, show j + 1 + W1 + 2 + 1 - 1 = j + 1 + W1 + 2 by omega] at a5 a7
      rw [a8]
      have h2 := drain l (k' - 1) (H + J + 2) 0 (E .p0) (by omega)
        (by rw [show H + J + 2 + 1 = j + 1 + W1 + 2 by omega]; omega)
      rw [show H + J + 2 = j + 1 + W1 + 2 + 1 - 2 by omega, Nat.zero_add, show k' - 1 = y - 1 by omega] at h2
      rw [show H + J + 2 = j + 1 + W1 + 2 + 1 - 2 by omega, show k' - 1 = y - 1 by omega] at h1
      exact ((a4.trans' h1).trans' h2).mono (Nat.zero_le _)
  | p0 =>
    simp only at h
    split at h
    case isFalse => cases h
    rename_i hc
    obtain ⟨hc1, hc2, hc3⟩ := hc
    split at h
    · rename_i k3 hk3
      obtain ⟨s1, s2⟩ := sub_spec _ _ _ _ _ hk3
      obtain ⟨b1, b2⟩ := snoc_spec true (l - (j + 1 + W1 + 2)) (mc true 1 q2)
      obtain ⟨g1, _⟩ := flip_spec k
      have hp := Nat.two_pow_pos (l - (j + 1 + W1 + 2))
      have e : 2 ^ (j + 1 + W1 + 2) * (2 ^ (l - (j + 1 + W1 + 2)) - 1) + 2 ^ (j + 1 + W1 + 2) = 2 ^ l :=
        ones_top (by omega)
      rw [e1] at g1
      rw [b1, show dlen (mc true 1 q2) = j + 1 + W1 + 2 by omega] at s1
      simp only [Bool.cond_true, Bool.false_eq_true, ite_false, Nat.add_zero] at s1
      obtain ⟨H, J, k', a1, a2, a3, a4, a5⟩ := key (by omega)
      have ht := top2_spec q1 hc2
      have hW1 : 2 ^ W1 = 2 * 2 ^ (W1 - 1) := by rw [← pow_succ']; congr 1; omega
      rw [show dlen q1 = W1 + 1 by omega, pow_succ', f2] at ht
      have h3 := top_p0 H J (a2 (by omega) (by omega))
      rw [show 3 * (H + J) + 2 = 3 * (j + 1 + W1 - 1) + 2 by omega] at h3
      rw [show k' = val k3 by omega] at a5
      exact tripS_ok h3 (by rw [s2, b2]; omega) a5 h
    · cases h


/-- The first state: 17 digits on the left, `v = 112064` on the right. -/
def s0 : S := ⟨.z, 17, 17, [(true, 1), (false, 5), (true, 3), (false, 1), (true, 1), (false, 1), (true, 2), (false, 1), (true, 2)]⟩

/-- After 3,002 steps from blank tape there are 112,063 counts left until the left counter is 0. -/
theorem start : steps 3002 init = some (BC 17 112063 (cons true blank)) := by
  have h : TM.fsteps trans 3002 (FCfg.blank .A) = some (⟨[false, true, false, true, false, true, false, true, false, true, false, true,
      false, true, true, true, false, true, false, true, true, true, false, true, true, true, false, true, false, true, true, true, false,
      true, false, true, true], [true], .B⟩ : FCfg St) := by
    decide +kernel
  show TM.steps trans 3002 (FCfg.blank St.A).toCfg = _
  rw [FCfg.steps_eq, h]
  rfl

theorem s0_ok : s0.Ok := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro y hy _ _
  obtain rfl : y = 46529 := by
    have : val s0.x = 112065 := by decide
    rw [this] at hy
    have : 2 ^ (s0.B - 1) = 65536 := by decide
    omega
  have h1 := drain 17 112063 16 1 blank (by decide) (by decide)
  rw [show Ew 16 1 blank = cons true blank by rw [Ew_one, rep_three, rep_false_blank],
    show 1 + 112063 = 46528 + 2 ^ (15 + 1) by decide, Ew_top 15 46528 (by decide)] at h1
  exact ((show ReachN 0 init _ from ⟨3002, by decide, start⟩).trans' h1).mono (by decide)

def many : Nat → S → Option S
  | 0, s => some s
  | k + 1, s => match next s with
    | some s => many k s
    | none => none

theorem many_ok : ∀ (k : Nat) (s s' : S), s.Ok → many k s = some s' → s'.Ok
  | 0, _, _, h, e => by cases e; exact h
  | k + 1, s, s', h, e => by
    unfold many at e
    split at e
    · rename_i s1 h1
      exact many_ok k s1 s' (next_ok h h1) e
    · cases e

/-- `k` rounds lead to a state with a digit 1 in its place on top, and more than `4 * 10^d` digits on the right. -/
def far (k d : Nat) : Bool :=
  match many k s0 with
  | some s => decide (s.t = .z) && decide (4 * 10 ^ d + 2 ≤ s.B) && (match drop s.x with | some (i, _) => decide (i + 2 ≤ s.B) | none => false)
  | none => false

/-- The bound.  `e` is a variable of its own, so that nobody writes `10 ^ e` out. -/
theorem runs_of_far {k d : Nat} (h : far k d = true) (e : Nat) (he : e = 10 ^ d) (n : Nat) (hn : n ≤ 10 ^ e) :
    ∃ c, steps n init = some c := by
  unfold far at h
  split at h
  · rename_i s hs
    obtain ⟨hB, hd, hx, hr⟩ := many_ok k s0 s s0_ok hs
    split at h
    · rename_i i q hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      rw [← he] at h2
      obtain ⟨d1, d2⟩ := drop_spec s.x hq
      obtain ⟨W, hW⟩ : ∃ w, s.B = i + 1 + w + 1 := ⟨s.B - i - 2, by omega⟩
      have hlt := val_lt s.x
      rw [hd, hW, pow_succ'] at hlt
      rw [hW, pow_succ'] at hx
      obtain ⟨m, c1, c2, c3⟩ := split_top (q := val q) (j := i) (m := val s.x - 2 ^ (i + 1 + W)) (W := W) (by omega) (by omega)
      have hy : 1 ≤ val s.x - 2 ^ (i + 1 + W) := by rw [c3]; exact Nat.mul_pos (by omega) (Nat.two_pow_pos i)
      have hb : s.B - 1 = i + 1 + W := by omega
      obtain ⟨t, ht, hr⟩ := hr (val s.x - 2 ^ (i + 1 + W)) (by rw [hb]; omega) hy (by rw [hb]; omega)
      rw [if_pos h1] at ht
      have p1 : 2 ^ (4 * e + 1) ≤ 2 ^ (i + 1 + W) := Nat.pow_le_pow_right (by omega) (by omega)
      have p2 : 10 ^ e ≤ 2 ^ (4 * e) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by omega) e
      rw [pow_succ'] at p1
      have p3 := Nat.two_pow_pos (4 * e)
      rw [show t = n + (t - n) by omega] at hr
      exact steps_le trans hr
    · simp at h
  · cases h

end RoundMap

end H65140
