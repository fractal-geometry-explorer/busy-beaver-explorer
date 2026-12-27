import Defect

/-! # The front of the tape: lanes, a front that grows, doublers that never retreat

Machine: 1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF, words and rules as in `Defect.lean`.

* `Lane w`: `w` is made of `L` and `I L`, that is doublers with single digits `I` between them.
* `cross`: the defect always crosses a lane. Each `I L` becomes `L I`: every digit moves one word away from the head.
* `lane_step`: a lane in front of `L` or `I` comes back unchanged after a round, with one more `L` in front of it.
* `lead`: the tape of round `k ≥ 13` starts with at least `(k + 7) / 2` words `L`.
* `nonhalt_of_need_lead`: so it is enough that the rest `r` of the tape of round `k` has `nx r ≤ 2 ^ ((k + 7) / 2)`.
* `lc_mono`: among the first `j` words of the tape the number of `L`s never drops from round to round.
-/

namespace D17826

open Z36869 (T bits pre enc Clean Good Mark clean_nil clean_cons clean_tail clean_head good_cons good_mark Dig dig_clean)
open TM (cons tail blank)

/-! ## Lanes -/

inductive Lane : List T → Prop
  | nil : Lane []
  | dbl {w} : Lane w → Lane (.L :: w)
  | dig {w} : Lane w → Lane (.I :: .L :: w)

/-- Every single digit moves one word to the right. -/
def mv : List T → List T
  | .I :: .L :: w => .L :: .I :: mv w
  | t :: w => t :: mv w
  | [] => []

/-- The visits that are left of `n` when the defect has crossed. -/
def left : Nat → List T → Nat
  | n, .I :: .L :: w => left (n - 2) w
  | n, _ :: w => left (2 * n) w
  | n, [] => n

theorem lane_app {w w'} (h : Lane w) (h' : Lane w') : Lane (w ++ w') := by
  induction h with
  | nil => exact h'
  | dbl _ ih => exact .dbl ih
  | dig _ ih => exact .dig ih

theorem lane_rep (m : Nat) : Lane (List.replicate m .L) := by
  induction m with
  | zero => exact .nil
  | succ m ih => exact .dbl ih

/-- Moving the digits of a lane is the same as putting `L` in front and taking the last `L` away. -/
theorem mv_lane {w} (h : Lane w) : T.L :: w = mv w ++ [.L] := by
  induction h with
  | nil => rfl
  | dbl _ ih => simp only [mv, List.cons_append, ← ih]
  | dig _ ih => simp only [mv, List.cons_append, ← ih]

/-- Two visits take the defect over `I L`. -/
theorem unit (r : List T) : TVn 2 (.x :: .I :: .L :: r) (.L :: .I :: .x :: r) :=
  .succ (.xI (.oL r)) (.succ (.aL (.xO r) (.aO _)) (.zero _))

theorem TVn.det {n w a b} (h1 : TVn n w a) (h2 : TVn n w b) : a = b := by
  induction h1 with
  | zero => exact h2.zero_inv.symm
  | succ h _ ih =>
    obtain ⟨c, hc, h2⟩ := h2.succ_inv
    cases D17826.det h hc; exact ih h2

theorem TVn.split {m n w r} (h : TVn (m + n) w r) : ∃ a, TVn m w a ∧ TVn n a r := by
  induction m generalizing w with
  | zero => exact ⟨w, .zero w, by simpa using h⟩
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega] at h
    obtain ⟨b, hb, h⟩ := h.succ_inv
    obtain ⟨a, h1, h2⟩ := ih h
    exact ⟨a, .succ hb h1, h2⟩

/-- An even number of visits on `I r` leaves the digit. -/
theorem even_I : ∀ n {r q}, TVn (2 * n) (.I :: r) q → ∃ q', q = .I :: q' ∧ TVn n r q'
  | 0, r, q, h => ⟨r, h.zero_inv, .zero r⟩
  | n + 1, r, q, h => by
    obtain ⟨a, b, ha, hb, h⟩ := TVn.two_inv (n := 2 * n) h
    cases ha with
    | aI h1 => cases hb with
      | aO _ =>
        obtain ⟨q', e, h'⟩ := even_I n h
        exact ⟨q', e, .succ h1 h'⟩

theorem x_L {n r q} (h : TVn (n + 1) (.x :: .L :: r) q) : ∃ q', q = .L :: q' ∧ TVn (2 * (n + 1)) (.x :: r) q' := by
  obtain ⟨a, ha, h⟩ := h.succ_inv
  cases ha with
  | xL h1 h2 =>
    obtain ⟨q', e, h'⟩ := tvn_L n h
    exact ⟨q', e, .succ h1 (.succ h2 h')⟩

theorem x_IL {n r q} (h : TVn (n + 2) (.x :: .I :: .L :: r) q) : ∃ q', q = .L :: .I :: q' ∧ TVn n (.x :: r) q' := by
  rw [Nat.add_comm] at h
  obtain ⟨a, ha, h⟩ := h.split
  cases TVn.det ha (unit r)
  obtain ⟨q1, rfl, h1⟩ := tvn_L n h
  obtain ⟨q2, rfl, h2⟩ := even_I n h1
  exact ⟨q2, rfl, h2⟩

/-- There are enough visits to cross. -/
def Enough : Nat → List T → Prop
  | n, .I :: .L :: w => 3 ≤ n ∧ Enough (n - 2) w
  | n, _ :: w => 1 ≤ n ∧ Enough (2 * n) w
  | n, [] => 1 ≤ n

theorem enough_of {w} (h : Lane w) : ∀ n, 2 * w.length + 1 ≤ n → Enough n w ∧ n ≤ left n w + w.length := by
  induction h with
  | nil => intro n hn; exact ⟨by simpa [Enough] using hn, by simp [left]⟩
  | dbl _ ih =>
    intro n hn; simp only [List.length_cons] at hn ⊢
    obtain ⟨h1, h2⟩ := ih (2 * n) (by omega)
    exact ⟨⟨by omega, h1⟩, by simp only [left]; omega⟩
  | dig _ ih =>
    intro n hn; simp only [List.length_cons] at hn ⊢
    obtain ⟨h1, h2⟩ := ih (n - 2) (by omega)
    exact ⟨⟨by omega, h1⟩, by simp only [left]; omega⟩

theorem left_even {w} (h : Lane w) : ∀ n, n % 2 = 0 → left n w % 2 = 0 := by
  induction h with
  | nil => intro n hn; exact hn
  | dbl _ ih => intro n _; exact ih _ (by omega)
  | dig _ ih => intro n hn; exact ih _ (by omega)

/-- **The defect always crosses a lane**, whatever stands behind it. -/
theorem cross {w} (h : Lane w) : ∀ {n r q}, Enough n w → TVn n (.x :: (w ++ r)) q →
    ∃ q', q = mv w ++ q' ∧ TVn (left n w) (.x :: r) q' := by
  induction h with
  | nil => intro n r q _ hq; exact ⟨q, rfl, hq⟩
  | dbl _ ih =>
    intro n r q he hq
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := he.1; omega⟩
    obtain ⟨q1, rfl, h1⟩ := x_L hq
    obtain ⟨q2, rfl, h2⟩ := ih he.2 h1
    exact ⟨q2, rfl, h2⟩
  | dig _ ih =>
    intro n r q he hq
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have := he.1; omega⟩
    obtain ⟨q1, rfl, h1⟩ := x_IL hq
    obtain ⟨q2, rfl, h2⟩ := ih he.2 h1
    exact ⟨q2, rfl, h2⟩

/-! ## What stands behind a lane -/

theorem hit_L {n r q} (h : TVn (n + 1) (.x :: .L :: r) q) : ∃ q', q = .L :: q' :=
  let ⟨q', e, _⟩ := x_L h; ⟨q', e⟩

theorem hit_I {n r q} (h : TVn (n + 1) (.x :: .I :: r) q) : ∃ q', q = .L :: q' := by
  obtain ⟨a, ha, h⟩ := h.succ_inv
  cases ha with
  | xI _ => obtain ⟨q', e, _⟩ := tvn_L n h; exact ⟨q', e⟩

theorem odd_O {n r q} (h : TVn (2 * n + 1) (.O :: r) q) : ∃ q', q = .I :: q' := by
  obtain ⟨a, ha, h⟩ := h.succ_inv
  cases ha with
  | aO _ => obtain ⟨q', e, _⟩ := even_I n h; exact ⟨q', e⟩

theorem hit_O {n r q} (h : TVn (2 * n + 2) (.x :: .O :: r) q) : ∃ q', q = .I :: q' := by
  obtain ⟨a, ha, h⟩ := h.succ_inv
  cases ha with
  | xO _ => exact odd_O h

theorem hit_end {n q} (h : TVn (2 * n + 2) [.x] q) : ∃ q', q = .I :: q' := by
  obtain ⟨a, ha, h⟩ := h.succ_inv
  cases ha with
  | xEnd h1 => cases h1 with
    | aI _ => exact odd_O h

/-- **A round on a lane.** With enough visits, a lane in front of `L` or `I` comes back with one more `L` in front. -/
theorem lane_step {w r a t} (h : Lane w) (he : Enough 1 w) (hl : 1 ≤ left 1 w) (ht : t = .L ∨ t = .I)
    (ha : TV (.x :: (w ++ t :: r)) a) : ∃ q, a = .L :: w ++ q := by
  obtain ⟨q, rfl, hq⟩ := cross h he (TVn.one ha)
  obtain ⟨n, hn⟩ : ∃ m, left 1 w = m + 1 := ⟨left 1 w - 1, by omega⟩
  rw [hn] at hq
  obtain ⟨q', rfl⟩ : ∃ q', q = .L :: q' := by
    rcases ht with rfl | rfl
    · exact hit_L hq
    · exact hit_I hq
  exact ⟨q', by rw [mv_lane h]; simp⟩

/-! ## The front grows -/

abbrev Ls (m : Nat) : List T := List.replicate m .L

theorem left_Ls : ∀ m n, left n (Ls m) = 2 ^ m * n
  | 0, n => by simp [left]
  | m + 1, n => by
    show left (2 * n) (Ls m) = _
    rw [left_Ls m, Nat.pow_succ, Nat.mul_assoc]

theorem enough_Ls : ∀ m n, 1 ≤ n → Enough n (Ls m)
  | 0, _, h => h
  | m + 1, n, h => ⟨h, enough_Ls m (2 * n) (by omega)⟩

/-- One round on `L^m r`, `m ≥ 1`: in front of `L` or `I` a new `L`; otherwise the word behind `L^m` becomes `I`. -/
theorem front {m r a} (hm : 1 ≤ m) (hr : Clean r) (ha : TV (.x :: (Ls m ++ r)) a) :
    (∃ q, a = Ls (m + 1) ++ q) ∨ ((r = [] ∨ ∃ r', r = .O :: r') ∧ ∃ q, a = Ls m ++ .I :: q) := by
  have hE := enough_Ls m 1 (Nat.le_refl 1)
  have hL : left 1 (Ls m) = 2 ^ m := by rw [left_Ls]; omega
  have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have key : (r = [] ∨ ∃ r', r = .O :: r') → ∃ q, a = Ls m ++ .I :: q := by
    intro h
    obtain ⟨q, rfl, hq⟩ := cross (lane_rep m) hE (TVn.one ha)
    obtain ⟨k, hk⟩ : ∃ k, left 1 (Ls m) = 2 * k + 2 := by
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      exact ⟨2 ^ j - 1, by rw [hL, Nat.pow_succ]; omega⟩
    rw [hk] at hq
    obtain ⟨q', rfl⟩ : ∃ q', q = .I :: q' := by
      rcases h with rfl | ⟨r', rfl⟩
      · exact hit_end hq
      · exact hit_O hq
    have e : mv (Ls m) = Ls m := by
      have := mv_lane (lane_rep m)
      have e2 : T.L :: Ls m = Ls m ++ [.L] := by
        rw [← List.replicate_succ, List.replicate_succ']
      rw [e2] at this
      exact (List.append_cancel_right this).symm
    exact ⟨q', by rw [e]⟩
  cases r with
  | nil => exact .inr ⟨.inl rfl, key (.inl rfl)⟩
  | cons t r =>
    rcases clean_head hr with rfl | rfl | rfl
    · exact .inl (lane_step (lane_rep m) hE (by rw [hL]; exact hp) (.inl rfl) ha)
    · exact .inr ⟨.inr ⟨r, rfl⟩, key (.inr ⟨r, rfl⟩)⟩
    · exact .inl (lane_step (lane_rep m) hE (by rw [hL]; exact hp) (.inr rfl) ha)

/-! ### The same words after re-reading the cells -/

theorem cons_inj {b c : Bool} {s t : TM.Tape} (h : cons b s = cons c t) : b = c ∧ s = t :=
  ⟨congrFun h 0, funext fun i => congrFun h (i + 1)⟩

theorem enc4 (w : List T) : enc (.L :: w) = cons true (cons false (cons true (cons false (enc w)))) := by
  simp only [enc, bits, pre, zc]
theorem enc3 (w : List T) : enc (.I :: w) = cons true (cons false (cons false (enc w))) := by
  simp only [enc, bits, pre, zc]
theorem enc0 (w : List T) : enc (.O :: w) = cons false (cons false (cons false (enc w))) := by
  simp only [enc, bits, pre, zc]

theorem same_L {a b} (h : Same (.L :: a) b) (hb : Clean b) : ∃ c, b = .L :: c ∧ Same a c := by
  unfold Same at h
  rw [enc4] at h
  match b, hb with
  | [], _ => exact absurd (congrFun h 0) (by simp [enc_nil, cons, blank])
  | .O :: b, _ => rw [enc0] at h; exact absurd (cons_inj h).1 (by simp)
  | .I :: b, _ =>
    rw [enc3] at h
    exact absurd (cons_inj (cons_inj (cons_inj h).2).2).1 (by simp)
  | .L :: b, _ =>
    rw [enc4] at h
    exact ⟨b, rfl, (cons_inj (cons_inj (cons_inj (cons_inj h).2).2).2).2⟩
  | .x :: _, h | .one :: _, h | .z :: _, h => have := clean_head h; simp at this

theorem same_I {a b} (h : Same (.I :: a) b) (hb : Clean b) : ∃ c, b = .I :: c := by
  unfold Same at h
  rw [enc3] at h
  match b, hb with
  | [], _ => exact absurd (congrFun h 0) (by simp [enc_nil, cons, blank])
  | .O :: b, _ => rw [enc0] at h; exact absurd (cons_inj h).1 (by simp)
  | .L :: b, _ =>
    rw [enc4] at h
    exact absurd (cons_inj (cons_inj (cons_inj h).2).2).1 (by simp)
  | .I :: b, _ => exact ⟨b, rfl⟩
  | .x :: _, h | .one :: _, h | .z :: _, h => have := clean_head h; simp at this

theorem same_Ls : ∀ m {a b}, Same (Ls m ++ a) b → Clean b → ∃ c, b = Ls m ++ c ∧ Same a c ∧ Clean c
  | 0, _, b, h, hb => ⟨b, rfl, h, hb⟩
  | m + 1, _, _, h, hb => by
    obtain ⟨c, rfl, hs⟩ := same_L h hb
    obtain ⟨d, rfl, h1, h2⟩ := same_Ls m hs (clean_tail hb)
    exact ⟨d, rfl, h1, h2⟩

/-! ### Every round -/

/-- `RN k W`: `x W` is the tape at the start of round `k`, with every defect from round 13 on gone when its round ends. -/
inductive RN : Nat → List T → Prop
  | base : RN 13 a13
  | next {k W a b} : RN k W → TV (.x :: W) a → Same a b → Clean b → b.getLast? ≠ some .O → RN (k + 1) b

theorem rn_of {W} (h : R W) : ∃ k, RN k W := by
  induction h with
  | base => exact ⟨13, .base⟩
  | next _ h1 h2 h3 h4 ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, .next hk h1 h2 h3 h4⟩

theorem rn_clean {k W} (h : RN k W) : Clean W := by
  cases h with
  | base => exact a13_clean
  | next _ _ _ h _ => exact h

theorem lead_aux {k W} (h : RN k W) : ∃ m r, W = Ls m ++ r ∧ 1 ≤ m ∧
    (k + 7 ≤ 2 * m ∨ (k + 7 ≤ 2 * m + 1 ∧ ∃ r', r = .I :: r')) := by
  induction h with
  | base => exact ⟨10, _, rfl, by omega, .inl (by omega)⟩
  | @next k W a b hW ha hs hb _ ih =>
    obtain ⟨m, r, rfl, hm, hk⟩ := ih
    have hr : Clean r := fun t ht => rn_clean hW t (List.mem_append_right _ ht)
    rcases front hm hr ha with ⟨q, rfl⟩ | ⟨hO, q, rfl⟩
    · obtain ⟨c, rfl, _, _⟩ := same_Ls (m + 1) hs hb
      refine ⟨m + 1, c, rfl, by omega, .inl ?_⟩
      rcases hk with hk | ⟨hk, _⟩ <;> omega
    · obtain ⟨c, rfl, h1, h2⟩ := same_Ls m hs hb
      refine ⟨m, c, rfl, hm, .inr ⟨?_, same_I h1 h2⟩⟩
      rcases hk with hk | ⟨_, r', rfl⟩
      · omega
      · rcases hO with h | ⟨_, h⟩ <;> cases h

/-- **The front grows by an `L` at least every second round.** -/
theorem lead {k W} (h : RN k W) : ∃ r, W = Ls ((k + 7) / 2) ++ r := by
  obtain ⟨m, r, rfl, _, hk⟩ := lead_aux h
  have : (k + 7) / 2 ≤ m := by rcases hk with hk | ⟨hk, _⟩ <;> omega
  refine ⟨Ls (m - (k + 7) / 2) ++ r, ?_⟩
  rw [← List.append_assoc, List.replicate_append_replicate]
  congr 2; omega

theorem nx_Ls : ∀ m r, nx r ≤ 2 ^ m → nx (Ls m ++ r) ≤ 1
  | 0, r, h => by simpa using h
  | m + 1, r, h => by
    have : ∀ j r n, nx r ≤ n * 2 ^ j → nx (Ls j ++ r) ≤ n := by
      intro j
      induction j with
      | zero => intro r n h; simpa using h
      | succ j ih =>
        intro r n h
        have := ih r (2 * n) (by rw [Nat.pow_succ] at h; calc
          nx r ≤ n * (2 ^ j * 2) := h
          _ = 2 * n * 2 ^ j := by rw [Nat.mul_comm (2 ^ j) 2, ← Nat.mul_assoc, Nat.mul_comm n 2])
        show (nx (Ls j ++ r) + 1) / 2 ≤ n
        omega
    exact this (m + 1) r 1 (by omega)

/-- **The machine never halts if in every round `k ≥ 13` the defect needs at most `2 ^ ((k + 7) / 2)` visits on what
stands behind the first `(k + 7) / 2` words.** -/
theorem nonhalt_of_need_lead (H : ∀ k r, RN k (Ls ((k + 7) / 2) ++ r) → nx r ≤ 2 ^ ((k + 7) / 2)) :
    ¬ H17826.HaltsFromBlank :=
  nonhalt_of_need fun W hW => by
    obtain ⟨k, hk⟩ := rn_of hW
    obtain ⟨r, rfl⟩ := lead hk
    exact nx_Ls _ _ (H k r hk)

/-! ## Doublers never retreat -/

/-- The number of `L`s among the first `j` words; a defect is not a word, and `one` in front of position `j` counts -1. -/
def lc : Nat → List T → Int
  | 0, _ => 0
  | _ + 1, [] => 0
  | j + 1, .L :: w => 1 + lc j w
  | j + 1, .O :: w => lc j w
  | j + 1, .I :: w => lc j w
  | j + 1, .x :: w => lc (j + 1) w
  | j + 1, .z :: w => lc (j + 1) w - 1
  | j + 1, .one :: w => lc (j + 1) w - 1

theorem lc_nil (j : Nat) : lc j [] = 0 := by cases j <;> rfl
theorem lc_one (j : Nat) (w) : lc j w - 1 ≤ lc j (.one :: w) := by cases j <;> simp [lc]
theorem lc_x (j : Nat) (w) : lc j (.x :: w) = lc j w := by cases j <;> simp [lc]
theorem lc_L (j : Nat) (w) : lc j (.L :: w) ≤ 1 + lc (j - 1) w := by cases j <;> simp [lc]

/-- One visit: among the first `j` words no `L` is lost. -/
theorem lc_visit {w a} (h : TV w a) : ∀ j, lc j w ≤ lc j a := by
  induction h with
  | aL _ _ h1 h2 => intro j; cases j with
    | zero => simp [lc]
    | succ j => have := h1 j; have := h2 j; simp only [lc]; omega
  | aO w => intro j; cases j <;> simp [lc]
  | aI _ h1 => intro j; cases j with
    | zero => simp [lc]
    | succ j => have := h1 j; simp only [lc]; omega
  | aNil => intro j; cases j <;> simp [lc, lc_nil]
  | az w => intro j; cases j <;> simp [lc]
  | xO w => intro j; cases j <;> simp [lc, lc_x]
  | @xI w a _ h1 => intro j; cases j with
    | zero => simp [lc]
    | succ j => have := h1 j; have := lc_one j w; simp only [lc]; omega
  | @xL w a b _ _ h1 h2 => intro j; cases j with
    | zero => simp [lc]
    | succ j => have := h1 j; have := h2 j; have := lc_x j w; simp only [lc]; omega
  | xEnd _ h1 => intro j; have := h1 j; cases j <;> simp_all [lc, lc_nil]
  | oO w => intro j; cases j with
    | zero => simp [lc]
    | succ j => have := lc_one j w; simp only [lc]; omega
  | oL w => intro j; cases j with
    | zero => simp [lc]
    | succ j => simp only [lc]; omega
  | @oIO w a b _ _ h1 h2 => intro j; match j with
    | 0 => simp [lc]
    | 1 => simp [lc]
    | j + 2 => have := h1 j; have := h2 j; simp only [lc]; omega
  | @oII w a _ h1 => intro j; match j with
    | 0 => simp [lc]
    | 1 => simp [lc]
    | j + 2 => have := h1 j; have := lc_one j w; simp only [lc]; omega
  | @oIL w a b _ _ h1 h2 => intro j; match j with
    | 0 => simp [lc]
    | 1 => simp [lc]
    | j + 2 => have := h1 j; have := h2 j; have := lc_x j w; simp only [lc]; omega
  | @oIEnd a b _ _ h1 h2 => intro j; match j with
    | 0 => simp [lc]
    | 1 => simp [lc]
    | j + 2 => have := h1 j; have := h2 j; have := lc_nil j; simp only [lc]; omega
  | oEnd _ h1 => intro j; have := h1 j; cases j <;> simp_all [lc, lc_nil] <;> omega

/-- **From the start of a round to its end no `L` is lost among the first `j` words, for every `j`.** -/
theorem lc_mono {W a} (h : TV (.x :: W) a) (j : Nat) : lc j W ≤ lc j a := by
  have := lc_visit h j; rwa [lc_x] at this

end D17826
#print axioms D17826.cross
#print axioms D17826.lane_step
#print axioms D17826.nonhalt_of_need_lead
#print axioms D17826.lc_mono
