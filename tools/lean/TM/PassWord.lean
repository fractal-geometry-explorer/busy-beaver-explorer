import TM.Basic

/-!
# Rounds of nested visits on a word, with a lower bound for the steps

Some machines (`1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---` and relatives) run in rounds, and a round is one *visit* to the
word `1 0 w`.  Visits obey a few rules (`Law`): a visit to `0 s` writes a 1; a visit to `1 a 0 s` writes `000` and makes
one visit to `s`; a visit to `1 0 1 0 s` makes two visits to `s`; a visit to `1 0 1 1 s` rewrites these four cells.  So
`n` visits to three cells `000` send `n / 2` visits on, and `1010` sends `2 n` visits on.  `fast` passes over the whole word
once with the number of visits kept as `2^e - c`, where `c` stays small, and gives up on anything else.

Main theorem: `rounds_sound`: if `k` rounds give a word and the exponent `M`, the machine makes at least `2^M` steps.
-/

namespace TM.PassWord

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

/-- The rules of visits. `V c s s'`: a visit to the stream `s` turns it into `s'` and takes at least `c` steps. -/
structure Law (V : Nat → Tape → Tape → Prop) (j : List Bool) : Prop where
  zero : ∀ s, V 1 (cons false s) (cons true s)
  one : ∀ a c s s', V c s s' → V (c + 1) (cons true (cons a (cons false s))) (cons false (cons false (cons false s')))
  two : ∀ a b s s₁ s', V a s s₁ → V b s₁ s' →
    V (a + b + 1) (cons true (cons false (cons true (cons false s)))) (cons true (cons false (cons true (cons false s'))))
  junk : ∀ s, V 1 (cons true (cons false (cons true (cons true s)))) (app j s)

/-- `n` visits in a row, each of at least one step, together at least `c` steps. -/
def Vs (V : Nat → Tape → Tape → Prop) : Nat → Nat → Tape → Tape → Prop
  | 0, c, s, s' => c = 0 ∧ s' = s
  | n + 1, c, s, s' => ∃ a b s₁, 1 ≤ a ∧ c = a + b ∧ V a s s₁ ∧ Vs V n b s₁ s'

section
variable {V : Nat → Tape → Tape → Prop} {j : List Bool}

theorem Vs.le {n c : Nat} {s s' : Tape} (h : Vs V n c s s') : n ≤ c := by
  induction n generalizing c s with
  | zero => omega
  | succ n ih => obtain ⟨a, b, _, h1, rfl, _, h2⟩ := h; have := ih h2; omega

/-- What `n` visits to `000 s` leave in the first cell. -/
def bit (n : Nat) : Bool := n % 2 == 1

theorem vs_digit (L : Law V j) : ∀ (n : Nat) {c : Nat} {s s' : Tape}, Vs V (n / 2) c s s' →
    ∃ d, c ≤ d ∧ Vs V n d (cons false (cons false (cons false s))) (cons (bit n) (cons false (cons false s')))
  | 0, c, s, s', h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨0, Nat.le_refl _, rfl, rfl⟩
  | 1, c, s, s', h => by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨1, by omega, 1, 0, _, by omega, rfl, L.zero _, rfl, rfl⟩
  | n + 2, c, s, s', h => by
    rw [show (n + 2) / 2 = n / 2 + 1 by omega] at h
    obtain ⟨a, b, s₁, h1, rfl, h2, h3⟩ := h
    obtain ⟨d, hd, h4⟩ := vs_digit L n h3
    rw [show bit (n + 2) = bit n by simp [bit, Nat.add_mod_right]]
    exact ⟨1 + (a + 1 + d), by omega, 1, _, _, by omega, rfl, L.zero _, _, _, _, by omega, rfl, L.one _ _ _ _ h2, h4⟩

theorem vs_one (L : Law V j) (n : Nat) {a : Bool} {c : Nat} {s s' : Tape} (h : Vs V (n / 2 + 1) c s s') :
    ∃ d, c ≤ d ∧ Vs V (n + 1) d (cons true (cons a (cons false s))) (cons (bit n) (cons false (cons false s'))) := by
  obtain ⟨p, q, s₁, h1, rfl, h2, h3⟩ := h
  obtain ⟨d, hd, h4⟩ := vs_digit L n h3
  exact ⟨p + 1 + d, by omega, _, _, _, by omega, rfl, L.one _ _ _ _ h2, h4⟩

theorem vs_two (L : Law V j) : ∀ (n : Nat) {c : Nat} {s s' : Tape}, Vs V (2 * n) c s s' →
    ∃ d, c ≤ d ∧ Vs V n d (cons true (cons false (cons true (cons false s)))) (cons true (cons false (cons true (cons false s'))))
  | 0, c, s, s', h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨0, Nat.le_refl _, rfl, rfl⟩
  | n + 1, c, s, s', h => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega] at h
    obtain ⟨a, _, s₁, h1, rfl, h2, b, d, s₂, h3, rfl, h4, h5⟩ := h
    obtain ⟨e, he, h6⟩ := vs_two L n h5
    exact ⟨a + b + 1 + e, by omega, _, _, _, by omega, rfl, L.two _ _ _ _ _ h2 h4, h6⟩
end

/-- `n` visits to the cells `w` and blank tape; `acc` collects the cells passed, last first. -/
def plain (j : List Bool) : Nat → Nat → List Bool → List Bool → Option (List Bool)
  | 0, _, _, _ => none
  | _ + 1, 0, w, acc => some (acc.reverseAux w)
  | f + 1, n + 1, w, acc =>
    match w with
    | false :: s => plain j f n (true :: s) acc
    | true :: _ :: false :: s => plain j f (n / 2 + 1) s (false :: false :: bit n :: acc)
    | true :: false :: true :: false :: s => plain j f (2 * (n + 1)) s (false :: true :: false :: true :: acc)
    | true :: false :: true :: true :: s => plain j f n (j ++ s) acc
    | true :: true :: true :: _ => none
    | [] => plain j f n [true] acc
    | [true] => plain j f (n + 1) [true, false, false] acc
    | [true, a] => plain j f (n + 1) [true, a, false] acc
    | [true, false, true] => plain j f (n + 1) [true, false, true, false] acc

/-- The same for `2^e - c` visits; `M` is the largest `e` seen with `c = 0`. -/
def fast (j : List Bool) : Nat → Nat → Nat → List Bool → List Bool → Nat → Option (List Bool × Nat)
  | 0, _, _, _, _, _ => none
  | f + 1, e, c, w, acc, M =>
    if c = 0 ∨ c.log2 < e then
      match w with
      | false :: s => fast j f e (c + 1) (true :: s) acc M
      | true :: _ :: false :: s => fast j f (e - 1) (c / 2) s (false :: false :: bit (if e = 0 then 0 else c + 1) :: acc) M
      | true :: false :: true :: false :: s =>
        fast j f (e + 1) (2 * c) s (false :: true :: false :: true :: acc) (if c = 0 then max M e else M)
      | w => match plain j f (2 ^ e - c) w acc with | some v => some (v, M) | none => none
    else match plain j f (2 ^ e - c) w acc with | some v => some (v, M) | none => none

section
variable {V : Nat → Tape → Tape → Prop} {j : List Bool}

/-- `n` visits to `w` turn `acc` (last cell first) and `w` into the cells `v`. -/
def Does (V : Nat → Tape → Tape → Prop) (n c : Nat) (w acc v : List Bool) : Prop :=
  ∃ s, Vs V n c (app w blank) s ∧ app v blank = app acc.reverse s

theorem app_false (w : List Bool) (k : Nat) : app (w ++ List.replicate k false) blank = app w blank := by
  rw [← app_app]; congr 1
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, app_cons, ih, cons_false_blank]

theorem Does.pad {n c : Nat} {w acc v : List Bool} (k : Nat) (h : Does V n c (w ++ List.replicate k false) acc v) :
    Does V n c w acc v := by
  obtain ⟨s, h1, h2⟩ := h; rw [app_false] at h1; exact ⟨s, h1, h2⟩

theorem Does.zero (L : Law V j) {n c : Nat} {s acc v : List Bool} (h : Does V n c (true :: s) acc v) :
    Does V (n + 1) (1 + c) (false :: s) acc v := by
  obtain ⟨t, h1, h2⟩ := h; exact ⟨t, ⟨1, c, _, by omega, rfl, L.zero _, h1⟩, h2⟩

theorem Does.junk (L : Law V j) {n c : Nat} {s acc v : List Bool} (h : Does V n c (j ++ s) acc v) :
    Does V (n + 1) (1 + c) (true :: false :: true :: true :: s) acc v := by
  obtain ⟨t, h1, h2⟩ := h; rw [← app_app] at h1; exact ⟨t, ⟨1, c, _, by omega, rfl, L.junk _, h1⟩, h2⟩

theorem Does.one (L : Law V j) {n c : Nat} {a : Bool} {s acc v : List Bool}
    (h : Does V (n / 2 + 1) c s (false :: false :: bit n :: acc) v) :
    ∃ d, c ≤ d ∧ Does V (n + 1) d (true :: a :: false :: s) acc v := by
  obtain ⟨t, h1, h2⟩ := h
  obtain ⟨d, hd, h3⟩ := vs_one L n (a := a) h1
  exact ⟨d, hd, _, h3, by rw [h2]; simp [← app_app]⟩

theorem Does.two (L : Law V j) {n c : Nat} {s acc v : List Bool}
    (h : Does V (2 * n) c s (false :: true :: false :: true :: acc) v) :
    ∃ d, c ≤ d ∧ Does V n d (true :: false :: true :: false :: s) acc v := by
  obtain ⟨t, h1, h2⟩ := h
  obtain ⟨d, hd, h3⟩ := vs_two L n h1
  exact ⟨d, hd, _, h3, by rw [h2]; simp [← app_app]⟩

theorem plain_sound (L : Law V j) (f n : Nat) (w acc v : List Bool) (h : plain j f n w acc = some v) :
    ∃ c, Does V n c w acc v := by
  fun_induction plain j f n w acc with
  | case1 => cases h
  | case2 f w acc =>
    simp only [Option.some.injEq] at h
    exact ⟨0, _, ⟨rfl, rfl⟩, by rw [← h, List.reverseAux_eq, app_app]⟩
  | case3 f n acc s ih => obtain ⟨c, h⟩ := ih h; exact ⟨_, h.zero L⟩
  | case4 f n acc a s ih => obtain ⟨c, h⟩ := ih h; obtain ⟨d, _, h⟩ := h.one L (a := a); exact ⟨d, h⟩
  | case5 f n acc s ih => obtain ⟨c, h⟩ := ih h; obtain ⟨d, _, h⟩ := h.two L; exact ⟨d, h⟩
  | case6 f n acc s ih => obtain ⟨c, h⟩ := ih h; exact ⟨_, h.junk L⟩
  | case7 => cases h
  | case8 f n acc ih => obtain ⟨c, h⟩ := ih h; exact ⟨_, (h.zero L).pad 1⟩
  | case9 f n acc ih => obtain ⟨c, h⟩ := ih h; exact ⟨_, h.pad 2⟩
  | case10 f n acc a ih => obtain ⟨c, h⟩ := ih h; exact ⟨_, h.pad 1⟩
  | case11 f n acc ih => obtain ⟨c, h⟩ := ih h; exact ⟨_, h.pad 1⟩

theorem lt_pow {c e : Nat} (h : c = 0 ∨ c.log2 < e) : c < 2 ^ e := by
  rcases h with rfl | h
  · exact Nat.two_pow_pos e
  · exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) h)

theorem fast_sound (L : Law V j) (f e c : Nat) (w acc : List Bool) (M : Nat) (v : List Bool) (M' : Nat)
    (h : fast j f e c w acc M = some (v, M')) :
    ∃ d, Does V (2 ^ e - c) d w acc v ∧ (M' = M ∨ 2 ^ M' ≤ d) := by
  fun_induction fast j f e c w acc M with
  | case1 => cases h
  | case2 f e c acc M hc s ih =>
    have hc := lt_pow hc
    obtain ⟨d, h1, h2⟩ := ih h
    refine ⟨1 + d, ?_, by omega⟩
    rw [show 2 ^ e - c = 2 ^ e - (c + 1) + 1 by omega]; exact h1.zero L
  | case3 f e c acc M hc a s ih =>
    have hc := lt_pow hc
    obtain ⟨d, h1, h2⟩ := ih h
    cases e with
    | zero =>
      obtain rfl : c = 0 := by omega
      obtain ⟨d', hd, h3⟩ := Does.one L (n := 0) (a := a) h1
      exact ⟨d', h3, by omega⟩
    | succ g =>
    simp only [Nat.succ_ne_zero, ite_false] at h1
    rw [Nat.pow_succ] at hc ⊢
    rw [Nat.add_sub_cancel] at h1
    rw [show 2 ^ g - c / 2 = (2 ^ g * 2 - c - 1) / 2 + 1 by omega,
      show bit (c + 1) = bit (2 ^ g * 2 - c - 1) by unfold bit; congr 1; omega] at h1
    obtain ⟨d', hd, h3⟩ := h1.one L (a := a)
    rw [show 2 ^ g * 2 - c - 1 + 1 = 2 ^ g * 2 - c by omega] at h3
    exact ⟨d', h3, by omega⟩
  | case4 f e c acc M hc s ih =>
    have hc := lt_pow hc
    obtain ⟨d, h1, h2⟩ := ih h
    rw [Nat.pow_succ, show 2 ^ e * 2 - 2 * c = 2 * (2 ^ e - c) by omega] at h1
    obtain ⟨d', hd, h3⟩ := h1.two L
    refine ⟨d', h3, ?_⟩
    rcases h2 with h2 | h2
    · split at h2
      · next h0 =>
        rcases Nat.le_total M e with hm | hm
        · right
          obtain ⟨_, hv, _⟩ := h3
          have := hv.le
          rw [h2, Nat.max_eq_right hm]; omega
        · left; rw [h2, Nat.max_eq_left hm]
      · exact .inl h2
    · right; omega
  | case5 f e c w acc M hc _ _ _ u hu =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨d, hd⟩ := plain_sound L _ _ _ _ _ hu
    exact ⟨d, hd, .inl rfl⟩
  | case6 => cases h
  | case7 f e c w acc M hc u hu =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨d, hd⟩ := plain_sound L _ _ _ _ _ hu
    exact ⟨d, hd, .inl rfl⟩
  | case8 => cases h

/-- `k` rounds from the word `w`; `M` collects the largest exponent. -/
def rounds (j : List Bool) (f : Nat) : Nat → List Bool → Nat → Option (List Bool × Nat)
  | 0, w, M => some (w, M)
  | k + 1, w, M =>
    match fast j f 0 0 (true :: false :: w) [] M with
    | some (w, M) => rounds j f k w M
    | none => none

theorem rounds_sound (L : Law V j) (cfg : Tape → Cfg Q)
    (hr : ∀ c s s', V c (cons true (cons false s)) s' → ∃ n, c ≤ n ∧ steps δ n (cfg s) = some (cfg s'))
    (f k : Nat) (w : List Bool) (M : Nat) (v : List Bool) (M' : Nat) (h : rounds j f k w M = some (v, M')) :
    ∃ n, steps δ n (cfg (app w blank)) = some (cfg (app v blank)) ∧ (M' = M ∨ 2 ^ M' ≤ n) := by
  induction k generalizing w M with
  | zero =>
    simp only [rounds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, rfl, .inl rfl⟩
  | succ k ih =>
    rw [rounds] at h
    split at h
    · next w₁ M₁ e =>
      obtain ⟨c, ⟨s, h1, h2⟩, h3⟩ := fast_sound L _ _ _ _ _ _ _ _ e
      obtain ⟨a, b, s₁, _, rfl, hv, rfl, rfl⟩ := h1
      obtain ⟨n, hn, e1⟩ := hr _ _ _ hv
      obtain ⟨m, e2, h4⟩ := ih _ _ h
      rw [h2] at e2
      refine ⟨n + m, steps_seq δ e1 e2, ?_⟩
      rcases h4 with rfl | h4
      · rcases h3 with h3 | h3
        · exact .inl h3
        · right; omega
      · right; omega
    · cases h
end
end TM.PassWord
