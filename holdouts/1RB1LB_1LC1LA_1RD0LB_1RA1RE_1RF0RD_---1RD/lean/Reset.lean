import Epoch

/-!
# 1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD: the reset, for every tail

When the counter of an epoch runs out, the tape is `111011 (01)^N`, reversed, then the head in state D, then a list `b` of
cells (`W N [] b .D`).  The run that follows is a run of the machine on the right of that wall `(01)^N` alone:

* when the head leaves it to the left in state B, on a 1, it crosses the wall, turns at the left end and comes back in
  state D with two more a's in the wall (`exit_b`, `4 N + 21 + 2 N` steps);
* when it leaves it in state C, on a 1, the next epoch begins, with a counter of `N - 1` a's (`exit_c`);
* it leaves in no other way, for any tail (`safe`: an invariant with six classes of left words and three cells to the
  right of the head, checked by the kernel).

So a reset is the function `rrun` on the tail alone, an epoch is a map of `(Y, T)` (`emap`), and the machine halts from
blank tape iff that map reaches a halt from `(5, T0)` (`halts_iff`).
-/

namespace H89641

open TM

/-- The left end `0^inf 110111`, read from the wall outwards. -/
def E : Tape := app [true, true, true, false, true, true] blank

/-- `0^inf 110111 (10)^N`, then the word `a` (reversed), then the head on the first cell of `b`. -/
def W (N : Nat) (a b : List Bool) (q : St) : Config := ⟨app a (rep N [false, true] E), app b blank, q⟩

/-- The start of an epoch: the counter holds Y a's, then the tail T. -/
def S (Y : Nat) (T : List Bool) : Config := c0 0 Y (app T blank)

/-! ## The run on the right of the wall -/

inductive ROut where
  | out (i : Nat) (T : List Bool)
  | halt
  | fuel
  | stuck
  deriving DecidableEq, Repr

/-- `f` steps of the machine on the right of the wall; `i` counts the exits in state B. -/
def rrun : Nat → St → List Bool → List Bool → Nat → ROut
  | 0, _, _, _, _ => .fuel
  | f + 1, q, a, b, i =>
    match trans q (b.headD false) with
    | none => .halt
    | some (w, .R, p) => rrun f p (w :: a) b.tail i
    | some (w, .L, p) =>
      match a with
      | x :: a' => rrun f p a' (x :: w :: b.tail) i
      | [] =>
        match q, b with
        | .B, true :: t => rrun f .D [] t (i + 1)
        | .C, true :: true :: t => .out i t
        | _, _ => .stuck

/-! ## Safety: the two exits are the only ones -/

/-- The class of a left word, read from the wall. -/
def δ : Nat → Bool → Option Nat
  | 0, true => some 1
  | 1, false => some 2
  | 1, true => some 3
  | 2, true => some 4
  | 4, false => some 2
  | 4, true => some 5
  | 5, true => some 2
  | _, _ => none

def cls : List Bool → Option Nat
  | [] => some 0
  | x :: a => (cls a).bind (δ · x)

/-- For each class, the states and next three cells that occur. -/
def P : Nat → List (St × Bool × Bool × Bool)
  | 0 => [(.B, true, true, true), (.C, true, true, false), (.C, true, true, true), (.D, true, true, false), (.D, true, true, true)]
  | 1 => [(.A, false, true, false), (.A, false, true, true), (.A, true, true, false), (.A, true, true, true), (.B, false, false, true), (.B, false, true, true), (.E, true, false, false), (.E, true, false, true), (.E, true, true, false), (.E, true, true, true)]
  | 2 => [(.A, true, true, true), (.B, true, false, true), (.B, true, true, false), (.B, true, true, true), (.C, true, true, false), (.C, true, true, true), (.D, false, false, false), (.D, false, false, true), (.D, false, true, false), (.D, false, true, true), (.D, true, false, false), (.D, true, false, true), (.D, true, true, false), (.D, true, true, true)]
  | 3 => [(.B, true, false, false), (.B, true, false, true), (.B, true, true, false), (.B, true, true, true)]
  | 4 => [(.A, false, false, false), (.A, false, false, true), (.A, false, true, false), (.A, false, true, true), (.A, true, false, false), (.A, true, false, true), (.A, true, true, false), (.A, true, true, true), (.B, false, false, true), (.B, false, true, true), (.B, true, true, true), (.C, true, true, false), (.C, true, true, true), (.E, false, false, false), (.E, false, false, true), (.E, false, true, false), (.E, false, true, true), (.E, true, false, false), (.E, true, false, true), (.E, true, true, false), (.E, true, true, true)]
  | 5 => [(.A, true, true, false), (.A, true, true, true), (.B, false, false, false), (.B, false, false, true), (.B, false, true, false), (.B, false, true, true), (.B, true, false, false), (.B, true, false, true), (.B, true, true, false), (.B, true, true, true), (.F, false, false, false), (.F, false, false, true), (.F, false, true, false), (.F, false, true, true), (.F, true, false, false), (.F, true, false, true), (.F, true, true, false), (.F, true, true, true)]
  | _ => []

/-- One step from class `s` stays in the table, or is one of the two exits. -/
def good (s : Nat) (e : St × Bool × Bool × Bool) : Bool :=
  match e with
  | (q, x, y, z) =>
    match trans q x with
    | none => true
    | some (w, .R, p) =>
      match δ s w with
      | none => false
      | some s' => (P s').contains (p, y, z, false) && (P s').contains (p, y, z, true)
    | some (w, .L, p) =>
      if s = 0 then
        (q == .B && x && (P 0).contains (.D, y, z, false) && (P 0).contains (.D, y, z, true)) || (q == .C && x && y)
      else (List.range 6).all fun s' => [false, true].all fun x' =>
        δ s' x' != some s || (P s').contains (p, x', w, y)

theorem table_good : ((List.range 6).all fun s => (P s).all (good s)) = true := by decide +kernel

theorem cls_lt : ∀ {a : List Bool} {s : Nat}, cls a = some s → s < 6
  | [], s, h => by simp only [cls, Option.some.injEq] at h; omega
  | x :: a, s, h => by
    simp only [cls, Option.bind_eq_some_iff] at h
    obtain ⟨s', _, h⟩ := h
    unfold δ at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> omega

theorem cls_zero {a : List Bool} (h : cls a = some 0) : a = [] := by
  cases a with
  | nil => rfl
  | cons x a =>
    simp only [cls, Option.bind_eq_some_iff] at h
    obtain ⟨s', _, h⟩ := h
    unfold δ at h
    split at h <;> simp at h

/-- The state and the next three cells. -/
def win (q : St) (b : List Bool) : St × Bool × Bool × Bool :=
  (q, b.headD false, b.tail.headD false, b.tail.tail.headD false)

/-- The invariant. -/
def Inv (q : St) (a b : List Bool) : Prop := ∃ s, cls a = some s ∧ (P s).contains (win q b) = true

theorem both {l : List (St × Bool × Bool × Bool)} {p : St} {y z : Bool} (v : Bool)
    (h : (l.contains (p, y, z, false) && l.contains (p, y, z, true)) = true) : l.contains (p, y, z, v) = true := by
  rw [Bool.and_eq_true] at h
  cases v
  · exact h.1
  · exact h.2

theorem inv_good {q : St} {a b : List Bool} (h : Inv q a b) : ∃ s, cls a = some s ∧ good s (win q b) = true := by
  obtain ⟨s, h1, h2⟩ := h
  have h3 := table_good
  rw [List.all_eq_true] at h3
  have h4 := h3 s (List.mem_range.mpr (cls_lt h1))
  rw [List.all_eq_true] at h4
  exact ⟨s, h1, h4 _ (List.contains_iff_mem.mp h2)⟩

theorem inv_right {q p : St} {w : Bool} {a b : List Bool} (h : Inv q a b)
    (ht : trans q (b.headD false) = some (w, .R, p)) : Inv p (w :: a) b.tail := by
  obtain ⟨s, h1, h2⟩ := inv_good h
  simp only [good, win, ht] at h2
  split at h2
  · cases h2
  · next s' hs => exact ⟨s', by simp only [cls, h1, Option.bind_some, hs], both _ h2⟩

theorem inv_left {q p : St} {w x : Bool} {a b : List Bool} (h : Inv q (x :: a) b)
    (ht : trans q (b.headD false) = some (w, .L, p)) : Inv p a (x :: w :: b.tail) := by
  obtain ⟨s, h1, h2⟩ := inv_good h
  have h0 : s ≠ 0 := by rintro rfl; cases cls_zero h1
  simp only [good, win, ht, h0, ite_false] at h2
  simp only [cls, Option.bind_eq_some_iff] at h1
  obtain ⟨s', h3, h4⟩ := h1
  rw [List.all_eq_true] at h2
  have h5 := h2 s' (List.mem_range.mpr (cls_lt h3))
  rw [List.all_eq_true] at h5
  have h6 := h5 x (by cases x <;> simp)
  simp only [h4, bne_self_eq_false, Bool.false_or] at h6
  exact ⟨s', h3, h6⟩

/-- At the wall: state B on a 1, and D may go on from the next cell; or state C on `11`. -/
theorem inv_wall {q p : St} {w : Bool} {b : List Bool} (h : Inv q [] b)
    (ht : trans q (b.headD false) = some (w, .L, p)) :
    (q = .B ∧ ∃ t, b = true :: t ∧ Inv .D [] t) ∨ (q = .C ∧ ∃ t, b = true :: true :: t) := by
  obtain ⟨s, h1, h2⟩ := inv_good h
  simp only [cls, Option.some.injEq] at h1
  subst h1
  simp only [good, win, ht, ite_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
  rcases h2 with ⟨⟨⟨hq, hx⟩, h3⟩, h4⟩ | ⟨⟨hq, hx⟩, hy⟩
  · cases b with
    | nil => cases hx
    | cons x t =>
      simp only [List.headD_cons] at hx
      subst hx
      exact Or.inl ⟨hq, t, rfl, 0, rfl, both _ (by rw [Bool.and_eq_true]; exact ⟨h3, h4⟩)⟩
  · match b, hx, hy with
    | x :: y :: t, hx, hy =>
      simp only [List.headD_cons, List.tail_cons] at hx hy
      subst hx hy
      exact Or.inr ⟨hq, t, rfl⟩

/-- **The run on the right of the wall never gets stuck.** -/
theorem safe : ∀ (f : Nat) (q : St) (a b : List Bool) (i : Nat), Inv q a b → rrun f q a b i ≠ .stuck := by
  intro f
  induction f with
  | zero => intro q a b i _ h; cases h
  | succ f ih =>
    intro q a b i hi h
    simp only [rrun] at h
    split at h
    · cases h
    · next ht => exact ih _ _ _ _ (inv_right hi ht) h
    · next w p ht =>
      cases a with
      | cons x a' => exact ih _ _ _ _ (inv_left hi ht) h
      | nil =>
        rcases inv_wall hi ht with ⟨rfl, t, rfl, h2⟩ | ⟨rfl, t, rfl⟩
        · exact ih _ _ _ _ h2 h
        · cases h

/-! ## What the run on the right means for the machine -/

theorem exit_b (N : Nat) (t : List Bool) :
    steps (N * 4 + (21 + N * 2)) (W N [] (true :: t) .B) = some (W (N + 2) [] t .D) := by
  have c1 : ∀ L R : Tape, steps 4 ⟨app [false, true] L, app [true] R, .B⟩ = some ⟨L, app [true] (app [true, true] R), .B⟩ :=
    fun _ _ => rfl
  have c2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .D⟩ = some ⟨app [] (app [false, true] L), R, .D⟩ :=
    fun _ _ => rfl
  have h1 := cross_l trans c1 N E (app t blank)
  have h2 : steps 21 ⟨E, app [true] (rep N [true, true] (app t blank)), .B⟩ =
      some ⟨rep 2 [false, true] E, rep N [true, true] (app t blank), .D⟩ := rfl
  have h3 := cross_r trans c2 N (rep 2 [false, true] E) (app t blank)
  rw [app_nil, app_nil, ← rep_add] at h3
  exact steps_seq trans h1 (steps_seq trans h2 h3)

/-- A reset ends: the next epoch starts with a counter of `N - 1`. -/
theorem exit_c (N : Nat) (t : List Bool) :
    steps ((N + 2) * 2 + 34) (W (N + 2) [] (true :: true :: t) .C) = some (S (N + 1) t) := by
  have c1 : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [true, false] R), .C⟩ :=
    fun _ _ => rfl
  have h1 := cross_l trans c1 (N + 2) E (app (true :: t) blank)
  have h2 : steps 34 ⟨E, app [true] (rep (N + 2) [true, false] (app (true :: t) blank)), .C⟩ =
      some ⟨cons true blank, app [true, false, true, false, true, false, true, true, true, true, true, true]
        (cons false (rep N [true, false] (app (true :: t) blank))), .B⟩ := rfl
  have h3 : cons false (rep N [true, false] (app (true :: t) blank)) = rep (N + 1) [false, true] (app t blank) := by
    have := rep_rotate N [false] [true, false] [false, true] rfl (cons true (app t blank))
    rw [← rep_app_comm]
    simpa [app] using this
  rw [h3] at h2
  exact steps_seq trans h1 h2

/-- A step on the right of the wall. -/
theorem step_right {N : Nat} {q p : St} {w : Bool} {a b : List Bool}
    (h : trans q (b.headD false) = some (w, .R, p)) : steps 1 (W N a b q) = some (W N (w :: a) b.tail p) := by
  simp only [steps, TM.steps, TM.step, W, app_head, h, app_tail, app_cons]

theorem step_left {N : Nat} {q p : St} {w x : Bool} {a b : List Bool}
    (h : trans q (b.headD false) = some (w, .L, p)) :
    steps 1 (W N (x :: a) b q) = some (W N a (x :: w :: b.tail) p) := by
  simp only [steps, TM.steps, TM.step, W, app_head, h, app_tail, app_cons]
  rfl

theorem step_halt {N : Nat} {q : St} {a b : List Bool} (h : trans q (b.headD false) = none) :
    step (W N a b q) = none := by
  simp only [step, TM.step, W, app_head, h]

/-- What the answer of `rrun` says about the machine, from `W N a b q`. -/
def Means (N i f : Nat) (c : Config) : ROut → Prop
  | .out i' t => i ≤ i' ∧ ∃ n, steps n c = some (W (N + 2 * (i' - i)) [] (true :: true :: t) .C)
  | .halt => Halts trans c
  | .fuel => ∃ n c', f ≤ n ∧ steps n c = some c'
  | .stuck => True

theorem means_step {N N' i i' f n : Nat} {c d : Config} {r : ROut} (hn : 1 ≤ n) (hs : steps n c = some d)
    (h : Means N' i' f d r) (hi : i ≤ i') (hN : N' = N + 2 * (i' - i)) : Means N i (f + 1) c r := by
  cases r with
  | out j t =>
    obtain ⟨h1, m, h2⟩ := h
    refine ⟨by omega, n + m, ?_⟩
    rw [show N + 2 * (j - i) = N' + 2 * (j - i') by omega]
    exact steps_seq trans hs h2
  | halt => obtain ⟨m, c', h1, h2⟩ := h; exact ⟨n + m, c', steps_seq trans hs h1, h2⟩
  | fuel => obtain ⟨m, c', h1, h2⟩ := h; exact ⟨n + m, c', by omega, steps_seq trans hs h2⟩
  | stuck => trivial

theorem rrun_means : ∀ (f N : Nat) (q : St) (a b : List Bool) (i : Nat), Means N i f (W N a b q) (rrun f q a b i) := by
  intro f
  induction f with
  | zero => intro N q a b i; exact ⟨0, _, Nat.le_refl _, rfl⟩
  | succ f ih =>
    intro N q a b i
    simp only [rrun]
    split
    · next ht => exact ⟨0, _, rfl, step_halt ht⟩
    · next ht => exact means_step (Nat.le_refl 1) (step_right ht) (ih N _ _ _ i) (Nat.le_refl _) (by omega)
    · next w p ht =>
      split
      · exact means_step (Nat.le_refl 1) (step_left ht) (ih N _ _ _ i) (Nat.le_refl _) (by omega)
      · split
        · exact means_step (by omega) (exit_b N _) (ih (N + 2) _ _ _ (i + 1)) (by omega) (by omega)
        · exact ⟨Nat.le_refl _, 0, by simp⟩
        · trivial

/-! ## The epoch as a map -/

/-- The a's at the front of a list, and the rest. -/
def strip : List Bool → Nat → Nat × List Bool
  | false :: true :: t, q => strip t (q + 1)
  | t, q => (q, t)

theorem strip_spec : ∀ (t : List Bool) (q : Nat), q ≤ (strip t q).1 ∧
    ∀ s, app t s = rep ((strip t q).1 - q) [false, true] (app (strip t q).2 s)
  | [], q => by simp [strip]
  | [x], q => by cases x <;> simp [strip]
  | true :: y :: t, q => by simp [strip]
  | false :: false :: t, q => by simp [strip]
  | false :: true :: t, q => by
    obtain ⟨h1, h2⟩ := strip_spec t (q + 1)
    simp only [strip]
    refine ⟨by omega, fun s => ?_⟩
    rw [show (strip t (q + 1)).1 - q = (strip t (q + 1)).1 - (q + 1) + 1 by omega, rep_succ, ← h2 s]
    rfl

inductive Res (α : Type) where
  | next (x : α)
  | halt
  | fuel
  deriving Repr

/-- The cells on the right of the wall when the counter has run out. -/
def front (r : Nat) (T : List Bool) : List Bool :=
  true :: true :: true :: false :: true :: true :: true :: true :: true :: true ::
    (if r = 0 then T else false :: true :: T)

/-- **An epoch**: from a counter `Y` and a tail `T` to the next. -/
def emap (f : Nat) (x : Nat × List Bool) : Res (Nat × List Bool) :=
  match rrun f .D [] (front (x.1 % 2) x.2) 0 with
  | .out i t => let r := strip t 0; .next (5 * (x.1 / 2) + 2 * i + r.1, r.2)
  | .halt => .halt
  | _ => .fuel

/-- `k` rounds, and a lower bound on their time. -/
theorem epoch_time (k : Nat) : ∀ j Y R, ∃ n, 30 * (k * k) + 60 * (j * k) ≤ n ∧
    steps n (c0 j (Y + 2 * k) R) = some (c0 (j + k) Y R) := by
  induction k with
  | zero => intro j Y R; exact ⟨0, by simp, rfl⟩
  | succ k ih =>
    intro j Y R
    obtain ⟨n, hb, hn⟩ := ih (j + 1) Y R
    rw [show j + 1 + k = j + (k + 1) by omega] at hn
    rw [show Y + 2 * (k + 1) = (Y + 2 * k) + 2 by omega]
    refine ⟨_, ?_, steps_seq trans (round_a' j _ R) (steps_seq trans (round_b' j _ R) hn)⟩
    have e₁ : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
    have e₂ : j * (k + 1) = j * k + j := Nat.mul_succ j k
    have e₃ : (j + 1) * k = j * k + k := Nat.succ_mul j k
    omega

/-- The counter runs out: `(01)^(5j+1)` on the left, and the front on the right. -/
theorem to_wall (j r : Nat) (hr : r < 2) (T : List Bool) :
    ∃ n, 30 * (j * j) ≤ n ∧ steps n (S (2 * j + r) T) = some (W (5 * j + 1) [] (front r T) .D) := by
  obtain ⟨n, hb, hn⟩ : ∃ n, 30 * (j * j) ≤ n ∧ steps n (S (2 * j + r) T) = some (c0 j r (app T blank)) := by
    obtain ⟨n, hb, hn⟩ := epoch_time j 0 r (app T blank)
    rw [Nat.zero_add, Nat.add_comm r] at hn
    exact ⟨n, by omega, hn⟩
  have h1 := round_a' j r (app T blank)
  have h2 : steps 9 (c1 j r (app T blank)) = some ⟨E, rep j [true, true, true, true, true, true, true, true, true, true]
    (rep 5 [true] (cons false (cons true (rep 5 [true] (rep r [false, true] (app T blank)))))), .D⟩ := rfl
  have e : ∀ j (s : Tape), rep j [true, true, true, true, true, true, true, true, true, true] s = rep (5 * j) [true, true] s := by
    intro j s
    induction j with
    | zero => rfl
    | succ j ih => rw [rep_succ, ih, show 5 * (j + 1) = 5 + 5 * j by omega, rep_add]; rfl
  have c2 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .D⟩ = some ⟨app [] (app [false, true] L), R, .D⟩ :=
    fun _ _ => rfl
  have h3 := cross_r trans c2 (5 * j + 1) E (app (front r T) blank)
  have e2 : rep (5 * j) [true, true] (rep 5 [true] (cons false (cons true (rep 5 [true] (rep r [false, true] (app T blank))))))
      = rep (5 * j + 1) [true, true] (app (front r T) blank) := by
    rw [rep_add]
    congr 1
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · rfl
    · rfl
  rw [e, e2] at h2
  exact ⟨_, by omega, steps_seq trans hn (steps_seq trans h1 (steps_seq trans h2 h3))⟩

theorem inv_front (r : Nat) (T : List Bool) : Inv .D [] (front r T) := ⟨0, rfl, rfl⟩

/-- **An epoch, for every tail and every counter from 2 on.** -/
theorem emap_next {f : Nat} {x y : Nat × List Bool} (hx : 2 ≤ x.1) (h : emap f x = .next y) :
    ∃ n, 30 * ((x.1 / 2) * (x.1 / 2)) ≤ n ∧ steps n (S x.1 x.2) = some (S y.1 y.2) := by
  obtain ⟨n, hb, hn⟩ := to_wall (x.1 / 2) (x.1 % 2) (Nat.mod_lt _ (by decide)) x.2
  rw [Nat.div_add_mod] at hn
  have hm := rrun_means f (5 * (x.1 / 2) + 1) .D [] (front (x.1 % 2) x.2) 0
  unfold emap at h
  split at h
  · next i t hr =>
    rw [hr] at hm
    obtain ⟨-, m, hm⟩ := hm
    simp only [Res.next.injEq] at h
    subst h
    rw [show 5 * (x.1 / 2) + 1 + 2 * (i - 0) = (5 * (x.1 / 2) + 2 * i - 1) + 2 by omega] at hm
    have hc := exit_c (5 * (x.1 / 2) + 2 * i - 1) t
    have e : S (5 * (x.1 / 2) + 2 * i - 1 + 1) t = S (5 * (x.1 / 2) + 2 * i + (strip t 0).1) (strip t 0).2 := by
      have := (strip_spec t 0).2 blank
      unfold S c0
      rw [this, Nat.sub_zero, show 5 * (x.1 / 2) + 2 * i - 1 + 1 = 5 * (x.1 / 2) + 2 * i by omega,
        rep_add (5 * (x.1 / 2) + 2 * i) (strip t 0).1]
    rw [e] at hc
    exact ⟨n + (m + _), by omega, steps_seq trans hn (steps_seq trans hm hc)⟩
  · cases h
  · cases h

theorem emap_halt {f : Nat} {x : Nat × List Bool} (h : emap f x = .halt) : Halts trans (S x.1 x.2) := by
  obtain ⟨n, _, hn⟩ := to_wall (x.1 / 2) (x.1 % 2) (Nat.mod_lt _ (by decide)) x.2
  rw [Nat.div_add_mod] at hn
  have hm := rrun_means f (5 * (x.1 / 2) + 1) .D [] (front (x.1 % 2) x.2) 0
  unfold emap at h
  split at h
  · cases h
  · next hr =>
    rw [hr] at hm
    obtain ⟨m, c', h1, h2⟩ := hm
    exact ⟨n + m, c', steps_seq trans hn h1, h2⟩
  · cases h

/-- Out of fuel means a long run, because the run on the right never gets stuck. -/
theorem emap_fuel {f : Nat} {x : Nat × List Bool} (h : emap f x = .fuel) :
    ∃ n c', f ≤ n ∧ steps n (S x.1 x.2) = some c' := by
  obtain ⟨n, _, hn⟩ := to_wall (x.1 / 2) (x.1 % 2) (Nat.mod_lt _ (by decide)) x.2
  rw [Nat.div_add_mod] at hn
  have hm := rrun_means f (5 * (x.1 / 2) + 1) .D [] (front (x.1 % 2) x.2) 0
  have hs := safe f .D [] _ 0 (inv_front (x.1 % 2) x.2)
  unfold emap at h
  cases hr : rrun f .D [] (front (x.1 % 2) x.2) 0 with
  | out i t => rw [hr] at h; cases h
  | halt => rw [hr] at h; cases h
  | stuck => exact absurd hr hs
  | fuel =>
    rw [hr] at hm
    obtain ⟨m, c', h1, h2⟩ := hm
    exact ⟨n + m, c', by omega, steps_seq trans hn h2⟩

theorem emap_ge {f : Nat} {x y : Nat × List Bool} (h : emap f x = .next y) : 5 * (x.1 / 2) ≤ y.1 := by
  unfold emap at h
  split at h
  · simp only [Res.next.injEq] at h
    subst h
    simp only
    omega
  · cases h
  · cases h

/-! ## The orbit -/

/-- `k` epochs. -/
def iter (f : Nat) (x : Nat × List Bool) : Nat → Res (Nat × List Bool)
  | 0 => .next x
  | k + 1 =>
    match iter f x k with
    | .next y => emap f y
    | r => r

theorem iter_ge {f : Nat} {x : Nat × List Bool} (hx : 2 ≤ x.1) : ∀ {k y}, iter f x k = .next y → 2 ≤ y.1 := by
  intro k
  induction k with
  | zero => intro y h; simp only [iter, Res.next.injEq] at h; subst h; exact hx
  | succ k ih =>
    intro y h
    simp only [iter] at h
    split at h
    · next z hz => have := ih hz; have := emap_ge h; omega
    · next hz => exact absurd h (hz _)

theorem iter_reach {f : Nat} {x : Nat × List Bool} (hx : 2 ≤ x.1) : ∀ {k y}, iter f x k = .next y →
    ∃ n, k ≤ n ∧ steps n (S x.1 x.2) = some (S y.1 y.2) := by
  intro k
  induction k with
  | zero => intro y h; simp only [iter, Res.next.injEq] at h; subst h; exact ⟨0, Nat.le_refl _, rfl⟩
  | succ k ih =>
    intro y h
    simp only [iter] at h
    split at h
    · next z hz =>
      obtain ⟨n, h1, h2⟩ := ih hz
      have hz2 := iter_ge hx hz
      obtain ⟨m, h3, h4⟩ := emap_next hz2 h
      have : 1 ≤ z.1 / 2 * (z.1 / 2) := Nat.mul_pos (by omega) (by omega)
      exact ⟨n + m, by omega, steps_seq trans h2 h4⟩
    · next hz => exact absurd h (hz _)

theorem iter_halt {f : Nat} {x : Nat × List Bool} (hx : 2 ≤ x.1) : ∀ {k}, iter f x k = .halt →
    Halts trans (S x.1 x.2) := by
  intro k
  induction k with
  | zero => intro h; cases h
  | succ k ih =>
    intro h
    simp only [iter] at h
    split at h
    · next z hz =>
      obtain ⟨n, _, h2⟩ := iter_reach hx hz
      obtain ⟨m, c', h3, h4⟩ := emap_halt h
      exact ⟨n + m, c', steps_seq trans h2 h3, h4⟩
    · exact ih h

/-- A run of `k` epochs that is out of fuel makes at least as many steps as the fuel. -/
theorem iter_fuel {f : Nat} {x : Nat × List Bool} (hx : 2 ≤ x.1) : ∀ {k}, iter f x k = .fuel →
    ∃ n c', f ≤ n ∧ steps n (S x.1 x.2) = some c' := by
  intro k
  induction k with
  | zero => intro h; cases h
  | succ k ih =>
    intro h
    simp only [iter] at h
    split at h
    · next z hz =>
      obtain ⟨n, _, h2⟩ := iter_reach hx hz
      obtain ⟨m, c', h3, h4⟩ := emap_fuel h
      exact ⟨n + m, c', by omega, steps_seq trans h2 h4⟩
    · exact ih h

/-- A halting run has no steps beyond its halt. -/
theorem halts_bound {H n : Nat} {c c' d : Config} (h1 : steps H c = some c') (h2 : step c' = none)
    (h3 : steps n c = some d) : n ≤ H := by
  apply Classical.byContradiction
  intro h
  have h4 := TM.steps_halt trans h1 h2 (n - H - 1)
  rw [show H + (n - H - 1 + 1) = n by omega] at h4
  have : (some d : Option Config) = none := h3.symm.trans h4
  cases this

/-- **Halting is a question about the epoch map**, from every counter from 2 on and every tail. -/
theorem halts_iff_iter {x : Nat × List Bool} (hx : 2 ≤ x.1) :
    Halts trans (S x.1 x.2) ↔ ∃ f k, iter f x k = .halt := by
  constructor
  · rintro ⟨H, c', h1, h2⟩
    refine ⟨H + 1, H + 1, ?_⟩
    cases e : iter (H + 1) x (H + 1) with
    | halt => rfl
    | next y =>
      obtain ⟨n, h3, h4⟩ := iter_reach hx e
      have := halts_bound h1 h2 h4
      omega
    | fuel =>
      obtain ⟨n, d, h3, h4⟩ := iter_fuel hx e
      have := halts_bound h1 h2 h4
      omega
  · rintro ⟨f, k, h⟩
    exact iter_halt hx h

/-! ## Tails that halt at once -/

theorem ones_pairs (m : Nat) (s : Tape) : app (List.replicate (2 * m + 1) true) s = rep m [true, true] (cons true s) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, List.replicate_succ, List.replicate_succ, app_cons, app_cons,
      ih]
    rfl

/-- An odd block of ones up to the blank half-line halts the machine, from state D at its left end. -/
theorem halts_odd_ones (m : Nat) (L : Tape) : Halts trans ⟨L, app (List.replicate (2 * m + 1) true) blank, .D⟩ := by
  have c : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .D⟩ = some ⟨app [] (app [false, true] L), R, .D⟩ :=
    fun _ _ => rfl
  have h1 := cross_r trans c m L (cons true blank)
  rw [← ones_pairs] at h1
  exact ⟨m * 2 + 2, _, steps_seq trans h1 rfl, rfl⟩

/-- **Every tail of ones halts in one epoch when its length has the parity of the counter.** -/
theorem halts_ones {Y n : Nat} (hp : n % 2 = Y % 2) : Halts trans (S Y (List.replicate n true)) := by
  obtain ⟨s, _, hs⟩ := to_wall (Y / 2) (Y % 2) (Nat.mod_lt _ (by decide)) (List.replicate n true)
  rw [Nat.div_add_mod] at hs
  suffices h : Halts trans (W (5 * (Y / 2) + 1) [] (front (Y % 2) (List.replicate n true)) .D) by
    obtain ⟨m, c', h1, h2⟩ := h
    exact ⟨s + m, c', steps_seq trans hs h1, h2⟩
  obtain h | h : Y % 2 = 0 ∨ Y % 2 = 1 := by omega
  · obtain ⟨L, hL⟩ : ∃ L, steps 5 (W (5 * (Y / 2) + 1) [] (front 0 (List.replicate n true)) .D) =
        some ⟨L, app (List.replicate (n + 5) true) blank, .D⟩ := ⟨_, rfl⟩
    rw [h]
    obtain ⟨m, c', h1, h2⟩ := halts_odd_ones (n / 2 + 2) L
    rw [show n + 5 = 2 * (n / 2 + 2) + 1 by omega] at hL
    exact ⟨5 + m, c', steps_seq trans hL h1, h2⟩
  · obtain ⟨L, hL⟩ : ∃ L, steps 12 (W (5 * (Y / 2) + 1) [] (front 1 (List.replicate n true)) .D) =
        some ⟨L, app (List.replicate n true) blank, .D⟩ := ⟨_, rfl⟩
    rw [h]
    obtain ⟨m, c', h1, h2⟩ := halts_odd_ones (n / 2) L
    rw [show 2 * (n / 2) + 1 = n by omega] at h1
    exact ⟨12 + m, c', steps_seq trans hL h1, h2⟩

/-! ## From blank tape -/

/-- The tail of the first epoch: `1^5 (01)^8 1^4 01`. -/
def T0 : List Bool := [true, true, true, true, true, false, true, false, true, false, true, false, true, false, true,
  false, true, false, true, false, true, true, true, true, true, false, true]

theorem blank_to_first : steps 495 init = some (S 5 T0) := by
  have h := blank_reaches trans (q := .A) (n := 495)
    (c := ⟨[true], [true, false, true, false, true, false, true] ++ List.replicate 5 true ++
      (List.replicate 5 [false, true]).flatten ++ T0, .B⟩) (by decide +kernel)
  exact h

theorem steps_split (m n : Nat) : ∀ {c d : Config}, steps m c = some d → steps (m + n) c = steps n d := by
  induction m with
  | zero => intro c d h; simp only [steps, TM.steps, Option.some.injEq] at h; rw [h, Nat.zero_add]
  | succ m ih =>
    intro c d h
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [steps, TM.steps] at h ⊢
    split at h
    · cases h
    · next c' hc => exact ih h

theorem halts_after {n : Nat} {c d : Config} (h : steps n c = some d) : Halts trans c ↔ Halts trans d := by
  constructor
  · rintro ⟨H, c', h1, h2⟩
    have hle := halts_bound h1 h2 h
    refine ⟨H - n, c', ?_, h2⟩
    have h3 := steps_split n (H - n) h
    rw [show n + (H - n) = H by omega] at h3
    exact h3.symm.trans h1
  · rintro ⟨H, c', h1, h2⟩
    exact ⟨n + H, c', steps_seq trans h h1, h2⟩

/-- **The reduction**: the machine halts from blank tape iff the epoch map, with enough fuel, reaches a halting epoch from
`(5, T0)`. -/
theorem halts_iff : HaltsFromBlank ↔ ∃ f k, iter f (5, T0) k = .halt :=
  (halts_after blank_to_first).trans (halts_iff_iter (x := (5, T0)) (by decide))

end H89641
