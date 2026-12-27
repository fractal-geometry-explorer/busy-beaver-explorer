import Overflow

/-!
# A fast simulator that puts calls off

Between two overflows the stack only grows, and by `Overflow.lean` all that matters of it is its room `c`.  So `run`
keeps the number `c` and, for every digit, only the number of calls that were made while it was on top (`Lz`).  The
digits are worked out at the next overflow, in one pass down the stack (`fin`): a digit 0 or 1 hands on half of its
calls, a digit 2 three times as many.  The largest number of calls that one digit got is a lower bound for the steps
since the last overflow, and `run` adds these up.

`runs_of_run`: if `run T f 0 [] [] 0` is true, the machine makes `T` steps from blank tape.  `LazyRun.lean` has the
bounds.  The part on whole calls (`Calls`, `calls`) is taken from the simulator of
1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB, whose stack is the same.  Hand-written, kernel only.
-/

namespace H11545

open TM

/-! ## Many calls in a row -/

/-- `b` is reached from `a` in at least `n` steps. -/
def RN (n : Nat) (a b : Config) : Prop := ∃ t, n ≤ t ∧ steps t a = some b

theorem RN.trans {m n : Nat} {a b c : Config} (h₁ : RN m a b) (h₂ : RN n b c) : RN (m + n) a c := by
  obtain ⟨s, hs, h1⟩ := h₁
  obtain ⟨t, ht, h2⟩ := h₂
  exact ⟨s + t, by omega, steps_seq H11545.trans h1 h2⟩

theorem RN.mono {m n : Nat} {a b : Config} (h : RN n a b) (hm : m ≤ n) : RN m a b := by
  obtain ⟨t, ht, h1⟩ := h
  exact ⟨t, Nat.le_trans hm ht, h1⟩

theorem Reach.rn {a b : Config} (h : Reach a b) : RN 1 a b := by
  obtain ⟨n, h⟩ := h
  exact ⟨n + 1, by omega, h⟩

/-- One call on `s` comes back with the stack `t`, whatever the stream is, after at least `n` steps. -/
def Call (n : Nat) (s t : List Dig) : Prop := ∀ W, RN n (Cl s W) (Rd t W)

/-- `k` calls in a row, at least `n` steps in all. -/
inductive Calls : Nat → Nat → List Dig → List Dig → Prop
  | zero (s) : Calls 0 0 s s
  | succ {k a b s t u} : Call a s t → Calls k b t u → Calls (k + 1) (a + b) s u

def bit (d : Nat) : Dig := if d % 2 = 0 then .d0 else .d1

theorem call_d0 (s : List Dig) : Call 1 (.d0 :: s) (.d1 :: s) := fun W => (cl0 s W).rn

theorem call_d1 {a : Nat} {s t : List Dig} (h : Call a s t) : Call (a + 1) (.d1 :: s) (.d0 :: t) := fun W =>
  ((((cl1 s W).trans (rd0 s _)).rn.trans (h _)).trans (rd1010 t W).rn).mono (by omega)

theorem call_d2 {a b c : Nat} {s t u v : List Dig} (h₁ : Call a s t) (h₂ : Call b t u) (h₃ : Call c u v) :
    Call (a + (b + c) + 1) (.d2 :: s) (.d2 :: v) := fun W =>
  (((((((cl2 s W).rn.trans (h₁ _)).trans (rd0 t _).rn).trans (h₂ _)).trans ((rd110 u _).trans (rd0 u _)).rn).trans
    (h₃ _)).trans (rd100 v W).rn).mono (by omega)

/-- `k` calls on a digit 0 or 1. -/
theorem calls_bit : ∀ (k d b : Nat) (s t : List Dig), d < 2 → Calls ((d + k) / 2) b s t →
    ∃ n, b ≤ n ∧ k ≤ n ∧ Calls k n (bit d :: s) (bit (d + k) :: t)
  | 0, d, b, s, t, hd, h => by
    rw [show (d + 0) / 2 = 0 by omega] at h
    cases h
    exact ⟨0, Nat.le_refl 0, Nat.le_refl 0, .zero _⟩
  | k + 1, d, b, s, t, hd, h => by
    obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    · rw [show 0 + (k + 1) = 1 + k by omega] at h ⊢
      obtain ⟨n, h1, h2, h3⟩ := calls_bit k 1 b s t (by omega) h
      exact ⟨1 + n, by omega, by omega, .succ (call_d0 s) h3⟩
    · rw [show (1 + (k + 1)) / 2 = (0 + k) / 2 + 1 by omega] at h
      cases h with
      | succ hc hr =>
        obtain ⟨n, h1, h2, h3⟩ := calls_bit k 0 _ _ t (by omega) hr
        have e : bit (0 + k) = bit (1 + (k + 1)) := by
          unfold bit; rw [show (1 + (k + 1)) % 2 = (0 + k) % 2 by omega]
        rw [e] at h3
        exact ⟨_, by omega, by omega, .succ (call_d1 hc) h3⟩

/-- `k` calls on a digit 2. -/
theorem calls_two : ∀ (k b : Nat) (s t : List Dig), Calls (3 * k) b s t →
    ∃ n, b ≤ n ∧ k ≤ n ∧ Calls k n (.d2 :: s) (.d2 :: t)
  | 0, b, s, t, h => by
    cases h
    exact ⟨0, Nat.le_refl 0, Nat.le_refl 0, .zero _⟩
  | k + 1, b, s, t, h => by
    rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega] at h
    cases h with
    | succ h1 h =>
      cases h with
      | succ h2 h =>
        cases h with
        | succ h3 h =>
          obtain ⟨n, h4, h5, h6⟩ := calls_two k _ _ t h
          exact ⟨_, by omega, by omega, .succ (call_d2 h1 h2 h3) h6⟩

/-- `k` calls: the new stack and a lower bound for the steps, or `none` if a call would overflow. -/
def calls : Nat → List Dig → Option (List Dig × Nat)
  | 0, s => some (s, 0)
  | _ + 1, [] => none
  | k + 1, .d0 :: s =>
    match calls ((k + 1) / 2) s with
    | some (t, b) => some (bit (k + 1) :: t, max b (k + 1))
    | none => none
  | k + 1, .d1 :: s =>
    match calls ((k + 2) / 2) s with
    | some (t, b) => some (bit (k + 2) :: t, max b (k + 1))
    | none => none
  | k + 1, .d2 :: s =>
    match calls (3 * (k + 1)) s with
    | some (t, b) => some (.d2 :: t, max b (k + 1))
    | none => none

theorem calls_sound : ∀ (s : List Dig) (k n : Nat) (t : List Dig), calls k s = some (t, n) →
    ∃ m, n ≤ m ∧ Calls k m s t := by
  intro s
  induction s with
  | nil =>
    intro k n t h
    cases k with
    | zero => cases h; exact ⟨0, Nat.le_refl 0, .zero _⟩
    | succ k => cases h
  | cons d s ih =>
    intro k n t h
    cases k with
    | zero => cases h; exact ⟨0, Nat.le_refl 0, .zero _⟩
    | succ k =>
      cases d <;> unfold calls at h <;> split at h <;> cases h <;> rename_i t b e <;>
        obtain ⟨m, hm, h1⟩ := ih _ _ _ e
      · obtain ⟨n, h2, h3, h4⟩ := calls_bit (k + 1) 0 m s t (by omega) (by rwa [Nat.zero_add])
        rw [Nat.zero_add] at h4
        exact ⟨n, by omega, h4⟩
      · obtain ⟨n, h2, h3, h4⟩ := calls_bit (k + 1) 1 m s t (by omega)
          (by rwa [show 1 + (k + 1) = k + 2 by omega])
        rw [show 1 + (k + 1) = k + 2 by omega] at h4
        exact ⟨n, by omega, h4⟩
      · obtain ⟨n, h2, h3, h4⟩ := calls_two (k + 1) m s t h1
        exact ⟨n, by omega, h4⟩

theorem call_sound {s t : List Dig} {n : Nat} (h : calls 1 s = some (t, n)) : Call n s t := by
  obtain ⟨m, hm, h1⟩ := calls_sound s 1 n t h
  cases h1 with
  | succ h2 h3 => cases h3; exact fun W => (h2 W).mono hm

/-! ## The simulator -/

/-- The stream as a tape, nearest bit first, blank beyond the list. -/
def str : List Bool → Tape
  | [] => blank
  | b :: w => cons b (str w)

theorem str_eta (w : List Bool) : str w = cons (w.headD false) (str w.tail) := by
  cases w with
  | nil => exact cons_false_blank.symm
  | cons b w => rfl

/-- A digit pushed on the stack, the calls made while it was on top, and the room of the stack below when it was pushed. -/
abbrev Lz := List (Dig × Nat × Nat)

/-- The overflow, in one pass down the stack: the stream at the bottom, and the largest number of calls that a digit got.
`K` calls are owed to the digits. -/
def fin : Nat → Lz → List Bool → Nat → List Bool × Nat
  | _, [], w, R => (w, R)
  | K, (.d0, k, _) :: r, w, R => fin ((k + K) / 2) r (true :: false :: true :: false :: w) (max R (k + K))
  | K, (.d1, k, _) :: r, w, R => fin ((1 + (k + K)) / 2) r (true :: false :: true :: false :: w) (max R (k + K))
  | K, (.d2, k, c) :: r, w, R =>
    match c - 3 * (k + K) with
    | 0 => fin (3 * (k + K)) r (false :: true :: false :: w) (max R (k + K))
    | 1 => fin (3 * (k + K) + 1) r (true :: true :: false :: w) (max R (k + K))
    | _ => fin (3 * (k + K) + 2) r (true :: false :: false :: w) (max R (k + K))

/-- One more call for the digit on top. -/
def one : Lz → Lz
  | [] => []
  | (d, k, c) :: r => (d, k + 1, c) :: r

/-- `T`: the goal; `f`: fuel; `c`: room on the stack; `t`: steps counted so far. -/
def run (T : Nat) : Nat → Nat → Lz → List Bool → Nat → Bool
  | 0, _, _, _, _ => false
  | f + 1, c, l, w, t =>
    let w₁ := w.tail
    let w₂ := w₁.tail
    let w₃ := w₂.tail
    let w₄ := w₃.tail
    if w.headD false = false then
      if c = 0 then
        let x := fin 0 l (true :: w₁) 0
        if T ≤ t + x.2 then true else run T f 0 [] (true :: false :: x.1) (t + x.2)
      else run T f (c - 1) (one l) (true :: w₁) t
    else if w₁.headD false = false then
      if w₂.headD false = false then run T f (c / 3) ((.d2, 0, c) :: l) w₃ t
      else if w₃.headD false = false then run T f (2 * c + 1) ((.d0, 0, c) :: l) w₄ t
      else if w₄.headD false = false then run T f (2 * c) ((.d1, 0, c) :: l) (false :: w₄.tail) t
      else false
    else if w₂.headD false = false then run T f c l (false :: false :: false :: w₃) t
    else if w₃.headD false = false then run T f (2 * c) ((.d1, 0, c) :: l) w₄ t
    else if w₄.headD false = false then run T f c l (false :: false :: true :: false :: false :: w₄.tail) t
    else false

/-! ## Proof -/

/-- `calls` on a digit 0 or 1, in one formula. -/
theorem calls_bit_eq (d k : Nat) (s : List Dig) (hd : d < 2) (hk : 0 < k) : calls k (bit d :: s) =
    match calls ((d + k) / 2) s with
    | some (t, b) => some (bit (d + k) :: t, max b k)
    | none => none := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · rw [Nat.zero_add]; rfl
  · rw [show 1 + (k + 1) = k + 2 by omega]; rfl

theorem calls_two_eq (k : Nat) (s : List Dig) (hk : 0 < k) : calls k (.d2 :: s) =
    match calls (3 * k) s with
    | some (t, b) => some (.d2 :: t, max b k)
    | none => none := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rfl

theorem calls_zero (s : List Dig) : calls 0 s = some (s, 0) := by cases s <;> rfl

theorem dig_cases (d : Dig) : (∃ e, e < 2 ∧ d = bit e) ∨ d = .d2 := by
  cases d
  · exact .inl ⟨0, by omega, rfl⟩
  · exact .inl ⟨1, by omega, rfl⟩
  · exact .inr rfl

theorem cap_bit (e : Nat) (h : e < 2) (s : List Dig) : cap (bit e :: s) = 2 * cap s + 1 - e := by
  obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
  · rfl
  · rfl

/-- With room for `k` calls, `calls k` answers, and uses up `k` of the room. -/
theorem calls_room : ∀ (s : List Dig) (k : Nat), k ≤ cap s → ∃ t n, calls k s = some (t, n) ∧ cap t + k = cap s := by
  intro s
  induction s with
  | nil => intro k h; obtain rfl : k = 0 := by simpa [cap] using h
           exact ⟨[], 0, rfl, rfl⟩
  | cons d s ih =>
    intro k h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨_, _, calls_zero _, rfl⟩
    rcases dig_cases d with ⟨e, he, rfl⟩ | rfl
    · rw [cap_bit e he] at h ⊢
      obtain ⟨t, n, h1, h2⟩ := ih ((e + k) / 2) (by omega)
      refine ⟨_, _, by rw [calls_bit_eq e k s he hk, h1], ?_⟩
      have h3 : bit (e + k) = bit ((e + k) % 2) := by unfold bit; rw [Nat.mod_mod]
      rw [h3, cap_bit _ (by omega)]; omega
    · simp only [cap] at h ⊢
      obtain ⟨t, n, h1, h2⟩ := ih (3 * k) (by omega)
      refine ⟨_, _, by rw [calls_two_eq k s hk, h1], ?_⟩
      simp only [cap]; omega

/-- `k` calls use up `k` of the room. -/
theorem calls_cap : ∀ (s : List Dig) (k : Nat) (t : List Dig) (n : Nat), calls k s = some (t, n) → cap t + k = cap s := by
  intro s
  induction s with
  | nil => intro k t n h; cases k <;> cases h; rfl
  | cons d s ih =>
    intro k t n h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [calls_zero] at h; cases h; rfl
    rcases dig_cases d with ⟨e, he, rfl⟩ | rfl
    · rw [calls_bit_eq e k s he hk] at h
      split at h
      · rename_i t₁ b h1
        cases h
        have h2 := ih _ _ _ h1
        have h3 : bit (e + k) = bit ((e + k) % 2) := by unfold bit; rw [Nat.mod_mod]
        rw [h3, cap_bit _ (by omega), cap_bit e he]; omega
      · cases h
    · rw [calls_two_eq k s hk] at h
      split at h
      · rename_i t₁ b h1
        cases h
        have h2 := ih _ _ _ h1
        simp only [cap]; omega
      · cases h

/-- `a` calls and then `b` calls are `a + b` calls. -/
theorem calls_add : ∀ (s : List Dig) (a b : Nat) (t u : List Dig) (x y : Nat), calls a s = some (t, x) →
    calls b t = some (u, y) → ∃ z, z ≤ x + y ∧ calls (a + b) s = some (u, z) := by
  intro s
  induction s with
  | nil =>
    intro a b t u x y h1 h2
    cases a with
    | succ a => cases h1
    | zero => cases h1; exact ⟨y, by omega, by rw [Nat.zero_add]; exact h2⟩
  | cons d s ih =>
    intro a b t u x y h1 h2
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [calls_zero] at h1; cases h1; exact ⟨y, by omega, by rw [Nat.zero_add]; exact h2⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [calls_zero] at h2; cases h2; exact ⟨x, by omega, h1⟩
    rcases dig_cases d with ⟨e, he, rfl⟩ | rfl
    · rw [calls_bit_eq e a s he ha] at h1
      split at h1
      · rename_i t1 b1 e1
        cases h1
        have h3 : bit (e + a) = bit ((e + a) % 2) := by unfold bit; rw [Nat.mod_mod]
        rw [h3, calls_bit_eq _ b t1 (by omega) hb] at h2
        split at h2
        · rename_i t2 b2 e2
          cases h2
          obtain ⟨z, hz, h4⟩ := ih _ _ _ _ _ _ e1 e2
          rw [show (e + a) / 2 + ((e + a) % 2 + b) / 2 = (e + (a + b)) / 2 by omega] at h4
          refine ⟨max z (a + b), by omega, ?_⟩
          rw [calls_bit_eq e (a + b) s he (by omega), h4]
          have h5 : bit (e + (a + b)) = bit ((e + a) % 2 + b) := by
            unfold bit; rw [show (e + (a + b)) % 2 = ((e + a) % 2 + b) % 2 by omega]
          rw [h5]
        · cases h2
      · cases h1
    · rw [calls_two_eq a s ha] at h1
      split at h1
      · rename_i t1 b1 e1
        cases h1
        rw [calls_two_eq b t1 hb] at h2
        split at h2
        · rename_i t2 b2 e2
          cases h2
          obtain ⟨z, hz, h4⟩ := ih _ _ _ _ _ _ e1 e2
          rw [← Nat.mul_add] at h4
          exact ⟨max z (a + b), by omega, by rw [calls_two_eq (a + b) s (by omega), h4]⟩
        · cases h2
      · cases h1

/-- `l` stands for the stack `s`; the calls made on it took at least as many steps as any digit got calls, and those
are at most `n`. -/
inductive Rep : Lz → List Dig → Nat → Prop
  | nil : Rep [] [] 0
  | cons {d k r s₁ s n b} : Rep r s₁ n → calls k (d :: s₁) = some (s, b) → Rep ((d, k, cap s₁) :: r) s (n + b)

theorem Rep.push {l : Lz} {s : List Dig} {n : Nat} (h : Rep l s n) (d : Dig) : Rep ((d, 0, cap s) :: l) (d :: s) n :=
  .cons h (calls_zero _)

/-- One more call.  The bound grows by at most the steps `m` of the call. -/
theorem Rep.one {l : Lz} {s t : List Dig} {n m : Nat} (h : Rep l s n) (hc : calls 1 s = some (t, m)) :
    ∃ n', n' ≤ n + m ∧ Rep (one l) t n' := by
  cases h with
  | nil => cases hc
  | cons h h1 =>
    obtain ⟨z, hz, h2⟩ := calls_add _ _ _ _ _ _ _ h1 hc
    exact ⟨_, by omega, .cons h h2⟩

/-- The pass down the stack is right: `t` is the stack after the `K` calls owed, and it has no room. -/
theorem fin_sound : ∀ (l : Lz) (s t : List Dig) (n K b : Nat) (w : List Bool) (R : Nat), Rep l s n →
    calls K s = some (t, b) → cap t = 0 →
    ∃ m, RN m (Cl t (str w)) (Cl [] (str (fin K l w R).1)) ∧ (fin K l w R).2 ≤ max R (n + b + m) := by
  intro l
  induction l with
  | nil =>
    intro s t n K b w R h hc h0
    cases h
    cases K with
    | succ K => cases hc
    | zero => cases hc; exact ⟨0, ⟨0, Nat.le_refl 0, rfl⟩, by show R ≤ _; omega⟩
  | cons e r ih =>
    intro s t n K b w R h hc h0
    cases h with
    | @cons d k _ s₁ _ n₁ b₁ h h1 =>
    obtain ⟨z, hz, h2⟩ := calls_add _ _ _ _ _ _ _ h1 hc
    have bitcase : ∀ e, e < 2 → d = bit e →
        ∃ t₁ b₂, calls ((e + (k + K)) / 2) s₁ = some (t₁, b₂) ∧ cap t₁ = 0 ∧ t = .d1 :: t₁ ∧ b₂ ≤ z ∧ k + K ≤ z := by
      intro e he hd
      subst hd
      rcases Nat.eq_zero_or_pos (k + K) with h3 | h3
      · rw [h3, calls_zero] at h2
        cases h2
        rw [cap_bit e he] at h0
        obtain rfl : e = 1 := by omega
        exact ⟨s₁, 0, by rw [h3]; exact calls_zero _, by omega, rfl, by omega, by omega⟩
      · rw [calls_bit_eq e _ s₁ he h3] at h2
        split at h2
        · rename_i t₁ b₂ h4
          cases h2
          have h5 : bit (e + (k + K)) = bit ((e + (k + K)) % 2) := by unfold bit; rw [Nat.mod_mod]
          rw [h5, cap_bit _ (by omega)] at h0
          refine ⟨t₁, b₂, h4, by omega, ?_, by omega, by omega⟩
          rw [h5, show (e + (k + K)) % 2 = 1 by omega]; rfl
        · cases h2
    have fromd1 : ∀ e, e < 2 → d = bit e →
        ∃ m, RN m (Cl t (str w)) (Cl [] (str (fin ((e + (k + K)) / 2) r (true :: false :: true :: false :: w) (max R (k + K))).1)) ∧
          (fin ((e + (k + K)) / 2) r (true :: false :: true :: false :: w) (max R (k + K))).2 ≤ max R (n₁ + b₁ + b + m) := by
      intro e he hd
      obtain ⟨t₁, b₂, h3, h4, rfl, h5, h6⟩ := bitcase e he hd
      obtain ⟨m, h7, h8⟩ := ih s₁ t₁ n₁ _ b₂ (true :: false :: true :: false :: w) (max R (k + K)) h h3 h4
      exact ⟨m, (((cl1 t₁ (str w)).trans (rd0 t₁ _)).rn.trans h7).mono (by omega), by omega⟩
    cases d with
    | d0 => have := fromd1 0 (by omega) rfl; rw [Nat.zero_add] at this; exact this
    | d1 => exact fromd1 1 (by omega) rfl
    | d2 =>
      obtain ⟨t₁, b₂, h3, rfl, h5, h6⟩ : ∃ t₁ b₂, calls (3 * (k + K)) s₁ = some (t₁, b₂) ∧ t = .d2 :: t₁ ∧ b₂ ≤ z ∧ k + K ≤ z := by
        rcases Nat.eq_zero_or_pos (k + K) with h3 | h3
        · rw [h3, calls_zero] at h2
          cases h2
          exact ⟨s₁, 0, by rw [h3]; exact calls_zero _, rfl, by omega, by omega⟩
        · rw [calls_two_eq _ s₁ h3] at h2
          split at h2
          · rename_i t₁ b₂ h4
            cases h2
            exact ⟨t₁, b₂, h4, rfl, by omega, by omega⟩
          · cases h2
      simp only [cap] at h0
      have hr := calls_cap _ _ _ _ h3
      have c0 := cl2 t₁ (str w)
      show ∃ m, RN m _ (Cl [] (str (fin K ((.d2, k, cap s₁) :: r) w R).1)) ∧ (fin K ((.d2, k, cap s₁) :: r) w R).2 ≤ _
      unfold fin
      rcases (by omega : cap t₁ = 0 ∨ cap t₁ = 1 ∨ cap t₁ = 2) with g | g | g
      · rw [show cap s₁ - 3 * (k + K) = 0 by omega]
        obtain ⟨m, h7, h8⟩ := ih s₁ t₁ n₁ _ b₂ (false :: true :: false :: w) (max R (k + K)) h h3 g
        exact ⟨m, (c0.rn.trans h7).mono (by omega), Nat.le_trans h8 (by omega)⟩
      · rw [show cap s₁ - 3 * (k + K) = 1 by omega]
        obtain ⟨t₂, a₂, q1, q2⟩ := calls_room t₁ 1 (by omega)
        obtain ⟨z₂, hz₂, q3⟩ := calls_add _ _ _ _ _ _ _ h3 q1
        obtain ⟨m, h7, h8⟩ := ih s₁ t₂ n₁ _ z₂ (true :: true :: false :: w) (max R (k + K)) h q3 (by omega)
        exact ⟨a₂ + m, (((c0.rn.trans (call_sound q1 _)).trans (rd0 t₂ _).rn).trans h7).mono (by omega), Nat.le_trans h8 (by omega)⟩
      · rw [show cap s₁ - 3 * (k + K) = 2 by omega]
        obtain ⟨t₂, a₂, q1, q2⟩ := calls_room t₁ 1 (by omega)
        obtain ⟨t₃, a₃, p1, p2⟩ := calls_room t₂ 1 (by omega)
        obtain ⟨z₂, hz₂, q3⟩ := calls_add _ _ _ _ _ _ _ h3 q1
        obtain ⟨z₃, hz₃, p3⟩ := calls_add _ _ _ _ _ _ _ q3 p1
        obtain ⟨m, h7, h8⟩ := ih s₁ t₃ n₁ _ z₃ (true :: false :: false :: w) (max R (k + K)) h p3 (by omega)
        exact ⟨a₂ + a₃ + m, (((((c0.rn.trans (call_sound q1 _)).trans (rd0 t₂ _).rn).trans (call_sound p1 _)).trans
          ((rd110 t₃ _).trans (rd0 t₃ _)).rn).trans h7).mono (by omega), Nat.le_trans h8 (by omega)⟩

/-- `run` is right: from a state it stands for, reached `t` steps and one phase after the start, the goal is reached. -/
theorem run_sound (T : Nat) : ∀ (f c : Nat) (l : Lz) (w : List Bool) (t n m : Nat) (s : List Dig) (a : Config),
    run T f c l w t = true → Rep l s n → cap s = c → n ≤ m → RN (t + m) a (Rd s (str w)) → ∃ d, RN T a d := by
  intro f
  induction f with
  | zero => intro c l w t n m s a h; cases h
  | succ f ih =>
    intro c l w t n m s a h hr hc hn ha
    unfold run at h
    dsimp only at h
    rw [str_eta w] at ha
    split at h
    · rename_i h1
      rw [h1] at ha
      have ha := ha.trans (rd0 s _).rn
      split at h
      · rename_i h0
        obtain ⟨j, h2, h3⟩ := fin_sound l s s n 0 0 (true :: w.tail) 0 hr (calls_zero s) (by omega)
        have ha := ha.trans h2
        split at h
        · exact ⟨_, ha.mono (by omega)⟩
        · exact ih 0 [] _ _ 0 0 [] a h .nil rfl (Nat.le_refl 0) ((ha.trans (clnil _).rn).mono (by omega))
      · rename_i h0
        obtain ⟨s', b, h2, h3⟩ := calls_room s 1 (by omega)
        obtain ⟨n', h4, h5⟩ := hr.one h2
        exact ih _ _ _ _ n' (m + b) s' a h h5 (by omega) (by omega) ((ha.trans (call_sound h2 _)).mono (by omega))
    · rename_i h1
      rw [Bool.not_eq_false] at h1
      rw [h1, str_eta w.tail] at ha
      split at h
      · rename_i h2
        rw [h2, str_eta w.tail.tail] at ha
        split at h
        · rename_i h3
          rw [h3] at ha
          subst hc
          exact ih _ _ _ _ n m _ a h (hr.push .d2) rfl hn ((ha.trans (rd100 s _).rn).mono (by omega))
        · rename_i h3
          rw [Bool.not_eq_false] at h3
          rw [h3, str_eta w.tail.tail.tail] at ha
          split at h
          · rename_i h4
            rw [h4] at ha
            subst hc
            exact ih _ _ _ _ n m _ a h (hr.push .d0) rfl hn ((ha.trans (rd1010 s _).rn).mono (by omega))
          · rename_i h4
            rw [Bool.not_eq_false] at h4
            rw [h4, str_eta w.tail.tail.tail.tail] at ha
            split at h
            · rename_i h5
              rw [h5] at ha
              subst hc
              exact ih _ _ _ _ n m _ a h (hr.push .d1) rfl hn ((ha.trans (rd10110 s _).rn).mono (by omega))
            · cases h
      · rename_i h2
        rw [Bool.not_eq_false] at h2
        rw [h2, str_eta w.tail.tail] at ha
        split at h
        · rename_i h3
          rw [h3] at ha
          exact ih _ _ _ _ n m _ a h hr hc hn ((ha.trans (rd110 s _).rn).mono (by omega))
        · rename_i h3
          rw [Bool.not_eq_false] at h3
          rw [h3, str_eta w.tail.tail.tail] at ha
          split at h
          · rename_i h4
            rw [h4] at ha
            subst hc
            exact ih _ _ _ _ n m _ a h (hr.push .d1) rfl hn ((ha.trans (rd1110 s _).rn).mono (by omega))
          · rename_i h4
            rw [Bool.not_eq_false] at h4
            rw [h4, str_eta w.tail.tail.tail.tail] at ha
            split at h
            · rename_i h5
              rw [h5] at ha
              exact ih _ _ _ _ n m _ a h hr hc hn ((ha.trans (rd11110 s _).rn).mono (by omega))
            · cases h

/-- **If `run` reaches the goal `T`, the machine makes `T` steps from blank tape.** -/
theorem runs_of_run {T f : Nat} (h : run T f 0 [] [] 0 = true) : ∃ c, steps T init = some c := by
  obtain ⟨d, t, h1, h2⟩ := run_sound T f 0 [] [] 0 0 0 [] init h .nil rfl (Nat.le_refl 0) ⟨11, by omega, start'⟩
  rw [show t = T + (t - T) by omega] at h2
  exact steps_le trans h2

end H11545
