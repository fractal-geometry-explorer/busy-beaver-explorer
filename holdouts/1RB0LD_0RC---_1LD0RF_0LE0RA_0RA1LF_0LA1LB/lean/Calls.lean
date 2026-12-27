import Overflow

/-!
# Whole calls in one go, for 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB

`Overflow.lean` shows that a call on a stack with room only changes the digits of the stack.  Here `k` calls in a row
are made by one pass over the digits (`calls`): on a digit 0 or 1 they add `k` and send the carries down, on a digit 2 they
send `3 k` calls down.  The number `n` that comes with the new stack is a proved lower bound for the machine steps, the
largest number of calls that any digit got.

A call that overflows is made in one pass down the stack (`over`).  `far` is a simulator built on both.  `runs_of_far` turns a run of it from blank tape into a bound without a halt; `CallsRun.lean` has the
bounds.  Hand-written.
-/

namespace D1_0RA

open TM

/-- `b` is reached from `a` in at least `n` steps. -/
def RN (n : Nat) (a b : Config) : Prop := ∃ t, n ≤ t ∧ steps t a = some b

theorem RN.trans {m n : Nat} {a b c : Config} (h₁ : RN m a b) (h₂ : RN n b c) : RN (m + n) a c := by
  obtain ⟨s, hs, h1⟩ := h₁
  obtain ⟨t, ht, h2⟩ := h₂
  exact ⟨s + t, by omega, steps_seq D1_0RA.trans h1 h2⟩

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
  (((((((cl2 s W).rn.trans (h₁ _)).trans (rd0 t _).rn).trans (h₂ _)).trans ((rd11 u _).trans (rd0 u _)).rn).trans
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

inductive Sim where
  /-- State A on the stream. -/
  | r (s : List Dig) (w : List Bool)
  /-- State C on the stack. -/
  | l (s : List Dig) (w : List Bool)

def Sim.cfg : Sim → Config
  | .r s w => Rd s (str w)
  | .l s w => Cl s (str w)

/-- A call on a stack without room, all the way to the bottom: the stream there.  Below a digit 2 there may be room for
one or two calls, which come back first.  The first argument is fuel. -/
def over : Nat → List Dig → List Bool → Option (List Bool)
  | _, [], w => some w
  | f + 1, .d1 :: s, w => over f s (true :: false :: true :: false :: w)
  | f + 1, .d2 :: s, w =>
    match calls 2 s with
    | some (u, _) => over f u (true :: false :: false :: w)
    | none =>
      match calls 1 s with
      | some (t, _) => over f t (true :: true :: false :: w)
      | none => over f s (false :: true :: false :: w)
  | _, _, _ => none

/-- A call, in one go. -/
def doCall (s : List Dig) (w : List Bool) : Sim × Nat :=
  match calls 1 s with
  | some (t, n) => (.r t w, n)
  | none =>
    match over s.length s w with
    | some x => (.l [] x, 0)
    | none => (.l s w, 0)

/-- One move and a lower bound for its steps; `none` at a halt. -/
def move : Sim → Option (Sim × Nat)
  | .r s w =>
    let w₁ := w.tail
    let w₂ := w₁.tail
    let w₃ := w₂.tail
    let w₄ := w₃.tail
    if w.headD false = false then some (doCall s (true :: w₁))
    else if w₁.headD false = true then some (.r s (false :: false :: w₂), 1)
    else if w₂.headD false = false then some (.r (.d2 :: s) w₃, 1)
    else if w₃.headD false = false then some (.r (.d0 :: s) w₄, 1)
    else if w₄.headD false = false then some (.r (.d1 :: s) (false :: w₄.tail), 1)
    else none
  | .l [] w => some (.r [] (true :: false :: w), 1)
  | .l (.d0 :: s) w => some (.r (.d1 :: s) w, 1)
  | .l (.d1 :: s) w => some (.r s (false :: false :: true :: false :: w), 1)
  | .l (.d2 :: s) w => some (.l s (false :: true :: false :: w), 1)

theorem over_sound : ∀ (f : Nat) (s : List Dig) (w x : List Bool), over f s w = some x →
    RN 0 (Cl s (str w)) (Cl [] (str x)) := by
  intro f
  induction f with
  | zero =>
    intro s w x h
    cases s with
    | nil => cases h; exact ⟨0, Nat.le_refl 0, rfl⟩
    | cons d s => cases d <;> simp [over] at h
  | succ f ih =>
    intro s w x h
    cases s with
    | nil => cases h; exact ⟨0, Nat.le_refl 0, rfl⟩
    | cons d s =>
      cases d with
      | d0 => simp [over] at h
      | d1 => exact (((cl1 s _).trans (rd0 s _)).rn.trans (ih _ _ _ h)).mono (by omega)
      | d2 =>
        unfold over at h
        split at h
        · rename_i u n hc
          obtain ⟨m, _, h1⟩ := calls_sound _ _ _ _ hc
          cases h1 with
          | succ h2 h1 =>
            cases h1 with
            | succ h3 h1 =>
              cases h1
              exact ((((((cl2 s _).rn.trans (h2 _)).trans (rd0 _ _).rn).trans (h3 _)).trans
                ((rd11 u _).trans (rd0 u _)).rn).trans (ih _ _ _ h)).mono (by omega)
        · split at h
          · rename_i t n hc
            exact ((((cl2 s _).rn.trans (call_sound hc _)).trans (rd0 t _).rn).trans (ih _ _ _ h)).mono (by omega)
          · exact ((cl2 s _).rn.trans (ih _ _ _ h)).mono (by omega)

theorem doCall_sound (s : List Dig) (w : List Bool) : RN (doCall s w).2 (Cl s (str w)) (doCall s w).1.cfg := by
  unfold doCall
  split
  · rename_i t n h
    exact call_sound h _
  · split
    · rename_i x h
      exact over_sound _ _ _ _ h
    · exact ⟨0, Nat.le_refl 0, rfl⟩

theorem move_sound {x y : Sim} {n : Nat} (h : move x = some (y, n)) : RN n x.cfg y.cfg := by
  unfold move at h
  split at h
  · rename_i s w
    dsimp only at h
    show RN n (Rd s (str w)) y.cfg
    rw [str_eta w]
    split at h
    · rename_i h1
      have e : doCall s (true :: w.tail) = (y, n) := Option.some.inj h
      have h2 := doCall_sound s (true :: w.tail)
      rw [e] at h2
      rw [h1]
      exact ((rd0 s _).rn.trans h2).mono (by omega)
    · rename_i h1
      rw [Bool.not_eq_false] at h1
      rw [h1, str_eta w.tail]
      split at h
      · rename_i h2
        cases h
        rw [h2]
        exact (rd11 s _).rn
      · rename_i h2
        rw [Bool.not_eq_true] at h2
        rw [h2, str_eta w.tail.tail]
        split at h
        · rename_i h3
          cases h
          rw [h3]
          exact (rd100 s _).rn
        · rename_i h3
          rw [Bool.not_eq_false] at h3
          rw [h3, str_eta w.tail.tail.tail]
          split at h
          · rename_i h4
            cases h
            rw [h4]
            exact (rd1010 s _).rn
          · rename_i h4
            rw [Bool.not_eq_false] at h4
            rw [h4, str_eta w.tail.tail.tail.tail]
            split at h
            · rename_i h5
              cases h
              rw [h5]
              exact (rd10110 s _).rn
            · cases h
  · cases h; exact (clnil _).rn
  · cases h; exact (cl0 _ _).rn
  · cases h; exact (cl1 _ _).rn
  · cases h; exact (cl2 _ _).rn

/-- Do `k` moves count at least `T` steps, `t` of them done? -/
def far (T : Nat) : Nat → Sim → Nat → Bool
  | 0, _, _ => false
  | k + 1, x, t =>
    match move x with
    | none => false
    | some (y, n) => if T ≤ t + n then true else far T k y (t + n)

theorem far_sound (T : Nat) : ∀ (k : Nat) (x : Sim) (t : Nat), far T k x t = true →
    ∃ c n, T ≤ t + n ∧ RN n x.cfg c
  | 0, x, t, h => by cases h
  | k + 1, x, t, h => by
    unfold far at h
    split at h
    · cases h
    · rename_i y n hm
      have h1 := move_sound hm
      split at h
      · rename_i hT
        exact ⟨_, n, hT, h1⟩
      · obtain ⟨c, m, h2, h3⟩ := far_sound T k y _ h
        exact ⟨c, n + m, by omega, h1.trans h3⟩

theorem runs_of_far {T k : Nat} (h : far T k (.r [] []) 0 = true) : ∃ c, steps T init = some c := by
  obtain ⟨c, n, h1, t, h2, h3⟩ := far_sound T k _ 0 h
  have h4 := steps_seq trans start h3
  rw [show 6 + t = T + (6 + t - T) by omega] at h4
  exact steps_le trans h4

end D1_0RA
