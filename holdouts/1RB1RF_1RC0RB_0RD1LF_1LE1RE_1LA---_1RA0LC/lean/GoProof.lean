import Carry
import GoRules
import GoRun

namespace H131324

open TM

/-! ## The tapes the numbers stand for -/

/-- `n` pairs on the left with `Z` below. -/
abbrev PL (n : Nat) (Z : Tape) : Tape := rep n [false, true] Z
abbrev PR (n : Nat) (Z : Tape) : Tape := rep n [true, false] Z
abbrev II (n : Nat) (Z : Tape) : Tape := rep n [true, true] Z

/-- A separator on the left. -/
def sp (c : Nat) (Z : Tape) : Tape :=
  match c with
  | 0 => cons false Z
  | j + 1 => cons true (II j Z)

def lz : Lefts → Tape
  | [] => blank
  | (c, n) :: L => sp c (PL n (lz L))

def rz : Rights → Tape
  | [] => blank
  | (b, s) :: R => cons b (PR s (rz R))

def cF (L : Lefts) (p r : Nat) (R : Rights) : Config := ⟨PL p (lz L), cons false (PR r (rz R)), .D⟩
def cM (L : Tape) (p m r : Nat) (R : Tape) : Config :=
  ⟨II m (PL p L), cons true (cons false (cons false (PR r R))), .C⟩

/-! ## Normal forms: ones and pairs are gathered in one block -/

theorem i_in (n : Nat) (Z : Tape) : cons true (II n Z) = II n (cons true Z) :=
  rep_rotate n [true] [true, true] [true, true] rfl Z
theorem i_out (n : Nat) (Z : Tape) : II n (cons true (cons true Z)) = II (n + 1) Z := rep_app_comm n [true, true] Z
theorem i_add (a b : Nat) (Z : Tape) : II a (II b Z) = II (a + b) Z := (rep_add a b _ Z).symm
theorem r_add (a b : Nat) (Z : Tape) : PR a (PR b Z) = PR (a + b) Z := (rep_add a b _ Z).symm
theorem l_add (a b : Nat) (Z : Tape) : PL a (PL b Z) = PL (a + b) Z := (rep_add a b _ Z).symm
theorem r_one (Z : Tape) : cons true (cons false Z) = PR 1 Z := rfl
theorem l_one (Z : Tape) : cons false (cons true Z) = PL 1 Z := rfl
theorem r_shift (n : Nat) (Z : Tape) : cons true (rep n [false, true] (cons false Z)) = PR (n + 1) Z := by
  have h := rep_rotate n [true] [false, true] [true, false] rfl (cons false Z)
  exact h.trans (rep_app_comm n [true, false] Z)
theorem r_last : cons true blank = PR 1 blank := by
  show _ = cons true (cons false blank); rw [cons_false_blank]

theorem Ge.eq {a b b' : Config} {n m : Nat} (h : steps n a = some b) (e : b = b') (hm : m ≤ n) :
    ReachGe trans a b' m := ⟨n, hm, e ▸ h⟩

/-! ## The pieces -/

theorem g_cy (L R : Tape) (p m r : Nat) : ReachGe trans (cM L (p + 2) m (r + 2) R) (cM L p (m + 4) r R) (8 * m + 28) :=
  Ge.eq (q_cy m p r L R) (by simp only [cM, i_in, i_out]) (Nat.le_refl _)

theorem g_cycles (L R : Tape) (t : Nat) : ∀ p m r, ReachGe trans (cM L (p + 2 * t) m (r + 2 * t) R)
    (cM L p (m + 4 * t) r R) (t * (8 * m + 16 * t)) := by
  induction t with
  | zero => intro p m r; exact (ReachGe.refl trans _).mono trans (by simp)
  | succ t ih =>
    intro p m r
    have h := (g_cy L R (p + 2 * t) m (r + 2 * t)).trans trans (ih p (m + 4) r)
    rw [show m + 4 + 4 * t = m + 4 * (t + 1) by omega] at h
    refine h.mono trans ?_
    have e1 : t * (8 * (m + 4) + 16 * t) = 8 * (t * m) + 32 * t + 16 * (t * t) := by
      simp only [Nat.mul_add, Nat.mul_left_comm t]; omega
    have e2 : (t + 1) * (8 * m + 16 * (t + 1)) = 8 * (t * m) + 16 * (t * t) + 16 * t + 8 * m + 16 * t + 16 := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm t, Nat.one_mul]; omega
    omega

/-! ## Results of a piece -/

def Res.cfg : Res → Config
  | .frame L p r R _ => cF L p r R
  | .stuck L p r R _ => cF L p r R
  | .mid L p m r R _ => cM (lz L) p m r (rz R)

def Res.acc : Res → Nat
  | .frame _ _ _ _ a => a
  | .stuck _ _ _ _ a => a
  | .mid _ _ _ _ _ a => a

/-- The result is reached from `c₀`, in at least the steps it counts. -/
def Ok (c₀ : Config) (x : Res) : Prop := ReachGe trans c₀ x.cfg x.acc

theorem Ok.step {c₀ c c' : Config} {a : Nat} (h : ReachGe trans c₀ c a) (g : Reach c c') : ReachGe trans c₀ c' a :=
  let ⟨n, hn⟩ := g
  h.trans trans ⟨n, Nat.zero_le _, hn⟩

theorem Ok.steps {c₀ c c' c'' : Config} {a n : Nat} (h : ReachGe trans c₀ c a) (g : steps n c = some c')
    (e : c' = c'') : ReachGe trans c₀ c'' a := Ok.step h ⟨n, e ▸ g⟩

theorem carry_spec (c₀ : Config) (acc : Nat) (x : Res) (R : Rights) : ∀ (L : Lefts) (k ones : Nat),
    ReachGe trans c₀ (if ones = 0 then C (lz L) k (rz R) else A (lz L) k ones (rz R)) acc →
    carry L k ones acc R = some x → Ok c₀ x := by
  induction R with
  | nil =>
    intro L k ones h e
    unfold carry at e
    split at e
    · rename_i h0
      rw [ite_eq_left h0] at h
      split at e
      · rename_i hk
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
        cases e
        exact Ok.step h (go_C_blank (lz L) k)
      · cases e
    · rename_i h0
      rw [ite_eq_right h0] at h
      split at e
      · rename_i hk
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        obtain ⟨n, rfl⟩ : ∃ j, ones = j + 5 := ⟨ones - 5, by omega⟩
        cases e
        have := Ok.step h (go_A_blank (lz L) k n)
        rw [show k + n + 7 = k + 1 + (n + 5) + 1 by omega] at this
        exact this
      · cases e
  | cons y R ih =>
    intro L k ones h e
    obtain ⟨b, s⟩ := y
    unfold carry at e
    split at e
    · cases e
    rename_i hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    split at e
    · rename_i h0
      rw [ite_eq_left h0] at h
      cases b with
      | true =>
        simp only [ite_true] at e
        split at e
        · obtain ⟨s, rfl⟩ : ∃ j, s = j + 2 := ⟨s - 2, by omega⟩
          refine ih _ _ _ ?_ e
          exact Ok.step h (go_C_one (lz L) (rz R) k s)
        · cases e
      | false =>
        simp only [Bool.false_eq_true, ite_false] at e
        split at e
        · obtain ⟨s, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
          refine ih _ _ _ ?_ e
          exact Ok.step h (go_C_zero (lz L) (rz R) k s)
        · cases e
    · rename_i h0
      rw [ite_eq_right h0] at h
      split at e
      · cases e
      obtain ⟨n, rfl⟩ : ∃ j, ones = j + 3 := ⟨ones - 3, by omega⟩
      cases b with
      | true =>
        simp only [ite_true] at e
        split at e
        · obtain ⟨s, rfl⟩ : ∃ j, s = j + 4 := ⟨s - 4, by omega⟩
          refine ih _ _ _ ?_ e
          exact Ok.step h (go_A_one (lz L) (rz R) k n s)
        · cases e
      | false =>
        simp only [Bool.false_eq_true, ite_false] at e
        split at e
        · obtain ⟨s, rfl⟩ : ∃ j, s = j + 3 := ⟨s - 3, by omega⟩
          refine ih _ _ _ ?_ e
          exact Ok.step h (go_A_zero (lz L) (rz R) k n s)
        · cases e

theorem d_eq {Z X Y : Tape} (h : X = Y) : (⟨Z, cons false X, .D⟩ : Config) = ⟨Z, cons false Y, .D⟩ := by rw [h]

theorem n_eq {w : List Bool} {Z : Tape} {a b : Nat} (h : a = b) : rep a w Z = rep b w Z := by rw [h]

theorem leftUp_spec (c₀ : Config) (L : Lefts) (p m r : Nat) (R : Rights) (acc : Nat) (x : Res) (hp : p < 2) (hr : 2 ≤ r)
    (h : ReachGe trans c₀ (cM (lz L) p (m + 1) r (rz R)) acc) (e : leftUp L p (m + 1) r R acc = some x) : Ok c₀ x := by
  obtain ⟨r, rfl⟩ : ∃ j, r = j + 2 := ⟨r - 2, by omega⟩
  have key0 : ∀ Z : Tape, ReachGe trans c₀ (cM (cons false (cons false Z)) p (m + 1) (r + 2) (rz R)) acc →
      (p = 0 → ReachGe trans c₀ ⟨cons false Z, cons false (PR (m + 1 + 2) (rz ((true, r + 2 - 1) :: R))), .D⟩ acc) ∧
      (p ≠ 0 → ReachGe trans c₀ ⟨cons false Z, cons false (PR (m + 1 + 4) (rz ((false, r + 2 - 2) :: R))), .D⟩ acc) := by
    intro Z h
    constructor
    · intro hp0
      subst hp0
      refine Ok.steps h (q_go0e r m Z (rz R)) (d_eq ?_)
      show PR 1 (PR (m + 1) (PR 1 (cons true (PR 1 (PR r (rz R)))))) = PR (m + 1 + 2) (cons true (PR (r + 1) (rz R)))
      simp only [r_add]
      rw [Nat.add_comm 1 r]; exact n_eq (by omega)
    · intro hp0
      obtain rfl : p = 1 := by omega
      refine Ok.steps h (q_go0o r m Z (rz R)) (d_eq ?_)
      show PR 2 (cons true (PL (m + 1) (cons false (PR 1 (cons false (PR r (rz R))))))) = PR (m + 1 + 4) (cons false (PR r (rz R)))
      rw [r_shift]; simp only [r_add]
      exact n_eq (by omega)
  have key1 : ∀ (Z : Tape) (j : Nat), ReachGe trans c₀ (cM (cons true (II j (cons false Z))) p (m + 1) (r + 2) (rz R)) acc →
      (p = 0 → ReachGe trans c₀ ⟨cons false Z, cons false (PR (m + 1 + j + 1) (rz ((false, r + 2) :: R))), .D⟩ acc) ∧
      (p ≠ 0 → ReachGe trans c₀ ⟨cons false Z, cons false (PR (m + 1 + j + 3) (rz ((true, r + 2 - 1) :: R))), .D⟩ acc) := by
    intro Z j h
    constructor
    · intro hp0
      subst hp0
      refine Ok.steps h (q_go1e j (r + 2) m Z (rz R)) (d_eq ?_)
      show cons true (PL j (PL (m + 1) (cons false (cons false (PR (r + 2) (rz R)))))) = PR (m + 1 + j + 1) (cons false (PR (r + 2) (rz R)))
      rw [l_add, r_shift]
      exact n_eq (by omega)
    · intro hp0
      obtain rfl : p = 1 := by omega
      refine Ok.steps h (q_go1o j r m Z (rz R)) (d_eq ?_)
      show cons true (PL j (cons false (PR 1 (PR (m + 1) (PR 1 (cons true (PR 1 (PR r (rz R))))))))) = PR (m + 1 + j + 3) (cons true (PR (r + 1) (rz R)))
      rw [r_shift]; simp only [r_add]
      rw [Nat.add_comm 1 r]; exact n_eq (by omega)
  match L, h, e with
  | [], h, e =>
    have b2 : lz [] = cons false (cons false blank) := by rw [cons_false_blank, cons_false_blank]; rfl
    rw [b2] at h
    have k := key0 blank h
    rw [cons_false_blank] at k
    simp only [leftUp] at e
    split at e
    · rename_i h0; cases e; exact k.1 h0
    · rename_i h0
      split at e
      · cases e; exact k.2 h0
      · cases e
  | (0, 0) :: _, _, e => cases e
  | (_ + 1, 0) :: _, _, e => cases e
  | (0, n + 1) :: L, h, e =>
    have k := key0 (cons true (PL n (lz L))) h
    simp only [leftUp] at e
    split at e
    · rename_i h0; cases e; exact k.1 h0
    · rename_i h0
      split at e
      · cases e; exact k.2 h0
      · cases e
  | (j + 1, n + 1) :: L, h, e =>
    have k := key1 (cons true (PL n (lz L))) j h
    simp only [leftUp] at e
    split at e
    · rename_i h0; cases e; exact k.1 h0
    · rename_i h0; cases e; exact k.2 h0

theorem pr_last (n : Nat) : PR n (cons true blank) = PR (n + 1) blank := by rw [r_last, r_add]

theorem m_eq {Z R : Tape} {m m' p p' r r' : Nat} (hm : m = m') (hp : p = p') (hr : r = r') :
    (⟨II m (PL p Z), cons true (cons false (cons false (PR r R))), .C⟩ : Config) = cM Z p' m' r' R := by
  subst hm hp hr; rfl

theorem rightUp_spec (c₀ : Config) (L : Lefts) (p m r : Nat) (R : Rights) (acc : Nat)
    (x : (Nat × Nat × Nat × Rights) ⊕ Res) (hr : r < 2)
    (h : ReachGe trans c₀ (cM (lz L) p (m + 1) r (rz R)) acc) (e : rightUp L p (m + 1) r R acc = some x) :
    (∃ p' m' r' R', x = .inl (p', m', r', R') ∧ 0 < m' ∧ ReachGe trans c₀ (cM (lz L) p' m' r' (rz R')) acc) ∨
    (∃ y, x = .inr y ∧ Ok c₀ y) := by
  rcases R with _ | ⟨⟨b, s⟩, R'⟩
  · simp only [rightUp] at e
    split at e
    · cases e
    obtain ⟨p, rfl⟩ : ∃ j, p = j + 2 := ⟨p - 2, by omega⟩
    cases e
    refine .inr ⟨_, rfl, ?_⟩
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · have h' : ReachGe trans c₀ ⟨II (m + 1) (PL (p + 2) (lz L)), cons true blank, .C⟩ acc := by
        have := h
        simp only [cM, rep_zero, rz, cons_false_blank] at this
        exact this
      refine Ok.steps h' (q_en0 m p (lz L)) (d_eq ?_)
      show PR 1 (cons true (PL (m + 1) (cons false (PR 1 (cons true blank))))) = PR (m + 1 + 4) blank
      rw [r_shift, pr_last, r_add, r_add]; exact n_eq (by omega)
    · have h' : ReachGe trans c₀ ⟨II (m + 1) (PL (p + 2) (lz L)), cons true (cons false (cons false (cons true blank))), .C⟩ acc := by
        have := h
        simp only [cM, rep_succ, rep_zero, rz, app_cons, app_nil, cons_false_blank] at this
        exact this
      refine Ok.steps h' (q_en1 m p (lz L)) (d_eq ?_)
      show PR 1 (cons true (PL (m + 1) (cons false (PR 4 (cons true blank))))) = PR (m + 1 + 7) blank
      rw [r_shift, pr_last, r_add, r_add]; exact n_eq (by omega)
  rcases b with _ | _
  · simp only [rightUp] at e
    split at e
    · cases e
    rename_i hc
    obtain ⟨p, rfl⟩ : ∃ j, p = j + 3 := ⟨p - 3, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
    rcases R' with _ | ⟨⟨b, u⟩, R''⟩
    · simp only at e
      split at e
      · rename_i h0
        subst h0
        cases e
        refine .inr ⟨_, rfl, ?_⟩
        refine Ok.steps h (q_en00 m p s (lz L)) (d_eq ?_)
        show PR 3 (PR (m + 1) (PR 2 (PR s (PR 1 (cons true blank))))) = PR (m + 1 + (s + 1) + 6) blank
        rw [pr_last]; simp only [r_add]; exact n_eq (by omega)
      · rename_i h0
        obtain rfl : r = 1 := by omega
        cases e
        refine .inl ⟨_, _, _, _, rfl, by omega, ?_⟩
        refine Ok.steps h (q_on m (p + 1) s (lz L)) ?_
        have e : cons true (cons false (rep s [true, false] (cons true (cons false (cons true blank))))) =
            PR (s + 3) blank := by
          show PR 1 (PR s (PR 1 (cons true blank))) = _
          rw [pr_last]; simp only [r_add]; exact n_eq (by omega)
        rw [e]
        simp only [i_in, i_out]
        exact m_eq (by omega) (by omega) (by omega)
    · simp only at e
      split at e
      · cases e
      obtain ⟨u, rfl⟩ : ∃ j, u = j + 3 := ⟨u - 3, by omega⟩
      split at e
      · rename_i h0
        subst h0
        cases b
        · simp only [Bool.false_eq_true, ite_false] at e
          cases e
          refine .inl ⟨_, _, _, _, rfl, by omega, ?_⟩
          refine Ok.steps h (q_ab000 (m + 1) p s u (lz L) (rz R'')) ?_
          simp only [i_in, i_out, i_add]
          exact m_eq (by omega) (by omega) (by omega)
        · simp only [ite_true] at e
          cases e
          refine .inl ⟨_, _, _, _, rfl, by omega, ?_⟩
          refine Ok.steps h (q_ab001 (m + 1) p s u (lz L) (rz R'')) ?_
          simp only [i_in, i_out, i_add]
          exact m_eq (by omega) (by omega) (by omega)
      · rename_i h0
        obtain rfl : r = 1 := by omega
        cases b
        · simp only [Bool.false_eq_true, ite_false] at e
          cases e
          refine .inl ⟨_, _, _, _, rfl, by omega, ?_⟩
          refine Ok.steps h (q_ab100 (m + 1) p s u (lz L) (rz R'')) ?_
          simp only [i_in, i_out, i_add]
          exact m_eq (by omega) (by omega) (by omega)
        · simp only [ite_true] at e
          cases e
          refine .inl ⟨_, _, _, _, rfl, by omega, ?_⟩
          refine Ok.steps h (q_ab101 (m + 1) p s u (lz L) (rz R'')) ?_
          simp only [i_in, i_out, i_add]
          exact m_eq (by omega) (by omega) (by omega)
  · simp only [rightUp] at e
    split at e
    · rename_i h0
      subst h0
      split at e
      · rename_i hc
        obtain ⟨p, rfl⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
        obtain ⟨s, rfl⟩ : ∃ j, s = j + 2 := ⟨s - 2, by omega⟩
        cases ec : carry ((m + 1 + 3, p + 1 - 1) :: L) (s + 2 - 1) 0 acc R' with
        | none => rw [ec] at e; cases e
        | some y =>
          rw [ec] at e
          cases e
          refine .inr ⟨y, rfl, carry_spec c₀ acc y R' _ _ _ ?_ ec⟩
          refine Ok.steps h (q_toC (m + 1) p s (lz L) (rz R')) ?_
          show _ = C (sp (m + 1 + 3) (PL p (lz L))) (s + 1) (rz R')
          simp only [C, sp, i_in, i_out]
      · cases e
    · rename_i h0
      obtain rfl : r = 1 := by omega
      rcases R' with _ | ⟨⟨b, u⟩, R''⟩
      · simp only at e
        split at e
        · rename_i hc
          obtain ⟨p, rfl⟩ : ∃ j, p = j + 4 := ⟨p - 4, by omega⟩
          obtain ⟨s, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
          cases e
          refine .inr ⟨_, rfl, ?_⟩
          refine Ok.steps h (q_en11 m p s (lz L)) (d_eq ?_)
          show PR 4 (cons true (PL (m + 1) (cons false (PR 1 (PR (s + 1) (PR 1 (cons true blank))))))) = PR (m + 1 + (s + 1) + 8) blank
          rw [r_shift, pr_last]; simp only [r_add]; exact n_eq (by omega)
        · cases e
      · simp only at e
        split at e
        · rename_i hc
          obtain ⟨p, rfl⟩ : ∃ j, p = j + 5 := ⟨p - 5, by omega⟩
          obtain ⟨s, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
          obtain ⟨u, rfl⟩ : ∃ j, u = j + 3 := ⟨u - 3, by omega⟩
          cases b
          · simp only [Bool.false_eq_true, ite_false] at e
            cases e
            refine .inl ⟨_, _, _, _, rfl, by omega, ?_⟩
            refine Ok.steps h (q_ab110 (m + 1) p s u (lz L) (rz R'')) ?_
            simp only [i_in, i_out, i_add]
            exact m_eq (by omega) (by omega) (by omega)
          · simp only [ite_true] at e
            cases e
            refine .inl ⟨_, _, _, _, rfl, by omega, ?_⟩
            refine Ok.steps h (q_ab111 (m + 1) (p + 1) s u (lz L) (rz R'')) ?_
            simp only [i_in, i_out, i_add]
            exact m_eq (by omega) (by omega) (by omega)
        · cases e

theorem inner_spec (c₀ : Config) (L : Lefts) (fuel : Nat) : ∀ (p m r : Nat) (R : Rights) (acc : Nat), 0 < m →
    ReachGe trans c₀ (cM (lz L) p m r (rz R)) acc → Ok c₀ (inner L fuel p m r R acc) := by
  induction fuel with
  | zero => intro p m r R acc _ h; exact h
  | succ fuel ih =>
    intro p m r R acc hm h
    unfold inner
    have ht : 2 * (min p r / 2) ≤ p ∧ 2 * (min p r / 2) ≤ r ∧
        (p - 2 * (min p r / 2) < 2 ∨ r - 2 * (min p r / 2) < 2) := by omega
    generalize min p r / 2 = t at ht ⊢
    obtain ⟨h1, h2, h3⟩ := ht
    have h' : ReachGe trans c₀ (cM (lz L) (p - 2 * t) (m + 4 * t) (r - 2 * t) (rz R))
        (if t < 100000 then acc else acc + t * (8 * m + 16 * t)) := by
      have g := g_cycles (lz L) (rz R) t (p - 2 * t) m (r - 2 * t)
      rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] at g
      have := h.trans trans g
      split
      · exact this.mono trans (Nat.le_add_right _ _)
      · exact this
    simp only
    generalize (if t < 100000 then acc else acc + t * (8 * m + 16 * t)) = acc' at h' ⊢
    obtain ⟨m', hm'⟩ : ∃ j, m + 4 * t = j + 1 := ⟨m + 4 * t - 1, by omega⟩
    rw [hm'] at h' ⊢
    split
    · rename_i hr
      cases e : rightUp L (p - 2 * t) (m' + 1) (r - 2 * t) R acc' with
      | none => exact h'
      | some x =>
        rcases rightUp_spec c₀ L _ m' _ R acc' x hr h' e with ⟨p1, m1, r1, R1, rfl, h4, h5⟩ | ⟨y, rfl, hy⟩
        · exact ih _ _ _ _ _ h4 h5
        · exact hy
    · rename_i hr
      cases e : leftUp L (p - 2 * t) (m' + 1) (r - 2 * t) R acc' with
      | none => exact h'
      | some x => exact leftUp_spec c₀ L _ m' _ R acc' x (by omega) (by omega) h' e

theorem next_spec (c₀ : Config) (L : Lefts) (p r : Nat) (R : Rights) (acc : Nat)
    (h : ReachGe trans c₀ (cF L p r R) acc) : Ok c₀ (next L p r R acc) := by
  unfold next
  split
  · rename_i hc
    obtain ⟨p, rfl⟩ : ∃ j, p = j + 2 := ⟨p - 2, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
    exact inner_spec c₀ L _ _ _ _ _ _ (by omega) (Ok.steps h (frame p r (lz L) (rz R)) rfl)
  · split
    · split
      · rename_i hc
        obtain ⟨rfl, hr⟩ := hc
        obtain ⟨r, rfl⟩ : ∃ j, r = j + 2 := ⟨r - 2, by omega⟩
        cases e : carry [] (r + 2) 0 acc R with
        | none => exact h
        | some x =>
          exact carry_spec c₀ acc x R [] (r + 2) 0 (Ok.step h (go_start r (rz R))) e
      · exact h
    · exact h

/-! ## The tapes no rule covers -/

theorem den_cells (a b : Bool) (n : Nat) (s : Side) : den (putCells a b n s) = rep n [b] (den s) := by
  unfold putCells
  split
  · rename_i h; subst h; rfl
  rename_i hn
  obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  split
  · cases b with
    | false =>
      simp only [Bool.false_eq_true, ite_false, den_nil]
      have : ∀ k, rep k [false] blank = blank := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [rep_succ, ih]; exact cons_false_blank
      exact (this _).symm
    | true =>
      cases a with
      | true =>
        simp only [ite_true, den_rcons, den_cons, den_nil, Nat.add_sub_cancel]
        show rep n [true] (cons true (cons false blank)) = _
        rw [cons_false_blank]
        exact rep_app_comm n [true] blank
      | false => rfl
  · rename_i c k s'
    split
    · rename_i h; subst h
      rw [den_cons, den_cons, rep_add]
    · rename_i hbc
      split
      · rename_i h; subst h
        obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
        rw [den_rcons, den_rconsM, den_rcons, den_cons, Nat.add_sub_cancel]
        exact rep_app_comm n [b] (cons (!b) (rep k [!b] (den s')))
      · rfl
  · rfl

theorem den_putWord (a : Bool) (w : List Bool) (s : Side) : den (putWord a w s) = app w (den s) := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [putWord, den_cells, ih]; rfl

theorem den_putWords (a : Bool) (w : List Bool) (n : Nat) (s : Side) : den (putWords a w n s) = rep n w (den s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [putWords, den_putWord, ih]; rfl

theorem den_putRun (a : Bool) (w : List Bool) (n : Nat) (s : Side) : den (putRun a w n s) = rep n w (den s) := by
  unfold putRun
  split
  · exact den_rconsM w n s
  split
  · rename_i h
    obtain ⟨rfl, hn⟩ := h
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [den_cells, den_rconsM, den_cells, Nat.add_sub_cancel, ← rep_app_comm n [!a, a]]
    exact rep_rotate n [!a] [a, !a] [!a, a] rfl (cons a (den s))
  split
  · exact den_cells a _ n s
  · split
    · rename_i h; subst h
      rw [den_cells]; exact (rep_double n [_] (den s)).symm
    · exact den_putWords a _ n s
  · exact den_putWords a _ n s

theorem den_tidy (a : Bool) (s : Side) : den (tidy a s) = den s := by
  induction s with
  | nil => rfl
  | cons x s ih => obtain ⟨w, n⟩ := x; rw [tidy, den_putRun, ih]; rfl

theorem ones_two (k : Nat) (Z : Tape) (h : k % 2 = 1) : rep k [true] Z = sp (k / 2 + 1) Z := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  rw [show (2 * j + 1) / 2 = j by omega, rep_succ, ← rep_double j [true] Z]
  rfl

theorem readLefts_spec : ∀ (s : Side) (L : Lefts), readLefts s = some L → den s = lz L := by
  intro s
  induction s using readLefts.induct with
  | case1 => intro L h; cases h; rfl
  | case2 n s ih =>
    intro L h
    rw [readLefts] at h
    cases e : readLefts s with
    | none => rw [e] at h; cases h
    | some L' => rw [e] at h; cases h; rw [den_cons, den_cons, ih L' e]; rfl
  | case3 k n s hk ih =>
    intro L h
    rw [readLefts, ite_eq_left hk] at h
    cases e : readLefts s with
    | none => rw [e] at h; cases h
    | some L' => rw [e] at h; cases h; rw [den_cons, den_cons, ih L' e, ones_two k _ hk]; rfl
  | case4 k n s hk => intro L h; rw [readLefts, ite_eq_right hk] at h; cases h
  | case5 s h1 h2 h3 => intro L h; rw [readLefts] at h; cases h; all_goals assumption

theorem readLeft_spec (s : Side) (p : Nat) (L : Lefts) (h : readLeft s = some (p, L)) : den s = PL p (lz L) := by
  unfold readLeft at h
  split at h
  · cases h; rfl
  · rename_i q s
    cases e : readLefts s with
    | none => rw [e] at h; cases h
    | some L' => rw [e] at h; cases h; rw [den_cons, readLefts_spec s _ e]
  · cases h

theorem readRights_spec : ∀ (s : Side) (R : Rights), readRights s = some R → den s = rz R := by
  intro s
  induction s using readRights.induct with
  | case1 => intro L h; cases h; rfl
  | case2 b n s ih =>
    intro L h
    rw [readRights] at h
    cases e : readRights s with
    | none => rw [e] at h; cases h
    | some L' => rw [e] at h; cases h; rw [den_cons, den_cons, ih L' e]; rfl
  | case3 s h1 h2 => intro L h; rw [readRights] at h; cases h; all_goals assumption

theorem readRight_spec (s : Side) (r : Nat) (R : Rights) (h : readRight s = some (r, R)) : den s = PR r (rz R) := by
  unfold readRight at h
  split at h
  · rename_i q s
    cases e : readRights s with
    | none => rw [e] at h; cases h
    | some L' => rw [e] at h; cases h; rw [den_cons, readRights_spec s _ e]
  · cases h

theorem readFrame_spec (c : RCfg St) (acc : Nat) (x : Res) (h : readFrame c acc = some x) :
    x.cfg = c.toCfg ∧ x.acc = acc := by
  unfold readFrame at h
  split at h
  · rename_i hc
    split at h
    · rename_i p L r R e1 e2
      cases h
      refine ⟨?_, rfl⟩
      have h1 := readLeft_spec _ _ _ e1
      have h2 := readRight_spec _ _ _ e2
      rw [den_tidy] at h1 h2
      obtain ⟨l, r', q⟩ := c
      show cF L p r R = ⟨den l, den r', q⟩
      rw [den_pop r', hc.2, h1, h2]
      have := hc.1
      simp only at this
      rw [this]; rfl
    · cases h
  · cases h

theorem no_jump : JumpOK trans (fun _ => none) := by intro c c' n h; cases h

theorem bridge_spec (c₀ : Config) (fuel : Nat) : ∀ (c : RCfg St) (acc : Nat) (x : Res), ReachGe trans c₀ c.toCfg acc →
    bridge fuel c acc = some x → Ok c₀ x := by
  induction fuel with
  | zero => intro c acc x _ e; cases e
  | succ fuel ih =>
    intro c acc x h e
    unfold bridge at e
    split at e
    · cases e
    · rename_i c' n em
      have h' : ReachGe trans c₀ c'.toCfg acc :=
        (h.trans trans (move_some trans words no_jump em)).mono trans (Nat.le_add_right _ _)
      split at e
      · rename_i y er
        cases e
        obtain ⟨h1, h2⟩ := readFrame_spec c' acc _ er
        unfold Ok
        rw [h1, h2]; exact h'
      · exact ih c' acc x h' e

theorem den_lefts (L : Lefts) : den (writeLefts L) = lz L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨c, n⟩ := x
    cases c with
    | zero => rw [writeLefts, den_cons, den_rcons, ih]; rfl
    | succ j => rw [writeLefts, den_cons, den_rcons, den_rcons, ih]; rfl

theorem den_rights (R : Rights) : den (writeRights R) = rz R := by
  induction R with
  | nil => rfl
  | cons x R ih => obtain ⟨b, n⟩ := x; rw [writeRights, den_cons, den_rcons, ih]; rfl

theorem go_spec (c₀ : Config) (target : Nat) (fuel : Nat) : ∀ (L : Lefts) (p r : Nat) (R : Rights) (acc : Nat),
    ReachGe trans c₀ (cF L p r R) acc → go target fuel L p r R acc = true → ∃ d, steps target c₀ = some d := by
  induction fuel with
  | zero => intro L p r R acc _ e; cases e
  | succ fuel ih =>
    intro L p r R acc h e
    have hx := next_spec c₀ L p r R acc h
    have fin : ∀ (L : Lefts) (p r : Nat) (R : Rights) (acc : Nat), ReachGe trans c₀ (cF L p r R) acc →
        (if target ≤ acc then true else go target fuel L p r R acc) = true → ∃ d, steps target c₀ = some d := by
      intro L p r R acc h e
      split at e
      · rename_i ht; exact (h.mono trans ht).runs trans
      · exact ih L p r R acc h e
    unfold go at e
    simp only at e
    split at e
    · rename_i en
      rw [en] at hx
      exact fin _ _ _ _ _ hx e
    · rename_i L p r R acc en
      rw [en] at hx
      split at e
      · rename_i eb
        refine fin _ _ _ _ _ (bridge_spec c₀ _ _ _ _ ?_ eb) e
        show ReachGe trans c₀ ⟨den _, den _, .D⟩ _
        rw [den_cons, den_rcons, den_rcons, den_lefts, den_rights]
        exact hx
      · cases e
    · rename_i L p m r R acc en
      rw [en] at hx
      split at e
      · rename_i eb
        refine fin _ _ _ _ _ (bridge_spec c₀ _ _ _ _ ?_ eb) e
        show ReachGe trans c₀ ⟨den _, den _, .C⟩ _
        rw [den_rcons, den_rcons, den_pushCells, den_rcons, den_lefts, den_rights]
        exact hx
      · cases e

/-- The first frame, `D> 0 (10)^2` on blank tape. -/
theorem first : ∃ n, steps n init = some (cF [] 0 2 []) := by
  have b3 : cons false (cons false (cons false blank)) = blank := by simp only [cons_false_blank]
  have e : init = ⟨cons false (cons false (cons false blank)),
      cons false (cons false (cons false (cons false (cons false blank)))), .A⟩ := by
    rw [b3, cons_false_blank, cons_false_blank]; rfl
  refine ⟨10, ?_⟩
  rw [e]
  have h : steps 10 ⟨cons false (cons false (cons false blank)),
      cons false (cons false (cons false (cons false (cons false blank)))), .A⟩ =
      some ⟨cons false (cons false (cons false blank)), cons false (PR 2 blank), .D⟩ := rfl
  rw [h, b3]; rfl

/-- What `go` computes is a bound for the run from blank tape. -/
theorem go_blank (target fuel : Nat) (h : go target fuel [] 0 2 [] 0 = true) : ∃ d, steps target init = some d := by
  obtain ⟨n, hn⟩ := first
  exact go_spec init target fuel _ _ _ _ _ ⟨n, Nat.zero_le _, hn⟩ h

end H131324
