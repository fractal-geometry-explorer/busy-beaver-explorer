import ThirdsCert
import Orbit

/-! # New cells on the left are entered three at a time, so a buffer of the wrong size halts the machine

Written by hand.  From the event (11, 3) the run enters the cells left of everything it has visited only in state E, and
then takes three of them: it writes `1 1 1` in states E, F, A and turns back.  The certificate `ThirdsCert.lean`
(7,466 situations, checked by the kernel) proves it (`Inv`, `inv_mac`).

Now put the same run in front of a wall: 3m zeros on its left, then a 1.  It cannot tell the difference until it wants
new cells for the (m+1)-st time.  Then it reads the 1 in state E, which is the halting transition.  `copy_halts` says so:
if the run on free tape needs more than 3m cells on the left, the run in front of the wall halts. -/

namespace H161169.Thirds

open TM TM.Untouched

/-- The nearest `n` cells of the visited part on the left, base 3; 2 stands for a cell beyond it. -/
def lw : Nat → List Bool → Nat
  | 0, _ => 0
  | n + 1, [] => 2 + 3 * lw n []
  | n + 1, a :: w => a.toNat + 3 * lw n w

/-- The nearest `n` cells on the right, base 2. -/
def rw' : Nat → Tape → Nat
  | 0, _ => 0
  | n + 1, r => (r 0).toNat + 2 * rw' n (tail r)

/-- Drop `i` cells. -/
def drop (i : Nat) (r : Tape) : Tape := fun n => r (n + i)

theorem toNat_lt (a : Bool) : a.toNat < 2 := by cases a <;> decide
theorem bit_beq (a : Bool) (n : Nat) : ((a.toNat + 2 * n) % 2 == 1) = a := by
  cases a <;> simp <;> omega

theorem lw_lt (n : Nat) : ∀ w, lw n w < 3 ^ n := by
  induction n with
  | zero => intro w; simp [lw]
  | succ n ih =>
    intro w
    cases w with
    | nil => have := ih []; simp only [lw, Nat.pow_succ]; omega
    | cons a w => have := ih w; have := toNat_lt a; simp only [lw, Nat.pow_succ]; omega

theorem rw_lt (n : Nat) : ∀ r, rw' n r < 2 ^ n := by
  induction n with
  | zero => intro r; simp [rw']
  | succ n ih => intro r; have := ih (tail r); have := toNat_lt (r 0); simp only [rw', Nat.pow_succ]; omega

/-- A word is its first `n` cells and one more. -/
theorem lw_snoc (n : Nat) : ∀ w, ∃ y, y < 3 ∧ lw (n + 1) w = lw n w + y * 3 ^ n := by
  induction n with
  | zero =>
    intro w
    cases w with
    | nil => exact ⟨2, by decide, rfl⟩
    | cons a w => exact ⟨a.toNat, by have := toNat_lt a; omega, by simp [lw]⟩
  | succ n ih =>
    intro w
    cases w with
    | nil =>
      obtain ⟨y, hy, h⟩ := ih []
      refine ⟨y, hy, ?_⟩
      have e : lw (n + 1 + 1) [] = 2 + 3 * lw (n + 1) [] := rfl
      have e' : lw (n + 1) [] = 2 + 3 * lw n [] := rfl
      rw [e, Nat.pow_succ, ← Nat.mul_assoc]
      generalize y * 3 ^ n = z at *; omega
    | cons a w =>
      obtain ⟨y, hy, h⟩ := ih w
      refine ⟨y, hy, ?_⟩
      have e : lw (n + 1 + 1) (a :: w) = a.toNat + 3 * lw (n + 1) w := rfl
      have e' : lw (n + 1) (a :: w) = a.toNat + 3 * lw n w := rfl
      rw [e, h, e', Nat.pow_succ, ← Nat.mul_assoc]; omega

theorem rw_snoc (n : Nat) : ∀ r, rw' (n + 1) r = rw' n r + (r n).toNat * 2 ^ n := by
  induction n with
  | zero => intro r; simp [rw']
  | succ n ih =>
    intro r
    have e : rw' (n + 1 + 1) r = (r 0).toNat + 2 * rw' (n + 1) (tail r) := rfl
    have e' : rw' (n + 1) r = (r 0).toNat + 2 * rw' n (tail r) := rfl
    have e2 : tail r n = r (n + 1) := rfl
    rw [e, ih, e', e2, Nat.pow_succ, ← Nat.mul_assoc]; omega

/-- Pushing a cell. -/
theorem lw_push (x : Bool) (w : List Bool) : lw 6 (x :: w) = (x.toNat + 3 * lw 6 w) % 729 := by
  obtain ⟨y, hy, h⟩ := lw_snoc 5 w
  have := lw_lt 5 w; have := toNat_lt x
  have e : lw 6 (x :: w) = x.toNat + 3 * lw 5 w := rfl
  rw [e, h]; simp only [Nat.reducePow] at *; omega

theorem rw_push (x : Bool) (r : Tape) : rw' 5 (cons x r) = (x.toNat + 2 * rw' 5 r) % 32 := by
  have h := rw_snoc 4 r
  have := rw_lt 4 r; have := toNat_lt x; have := toNat_lt (r 4)
  have e : rw' 5 (cons x r) = x.toNat + 2 * rw' 4 r := rfl
  rw [e, h]; simp only [Nat.reducePow] at *; omega

/-- Dropping a cell. -/
theorem lw_next (a : Bool) (w : List Bool) : ∃ y, y < 3 ∧ lw 6 w = lw 6 (a :: w) / 3 + y * 243 := by
  obtain ⟨y, hy, h⟩ := lw_snoc 5 w
  have := toNat_lt a
  have e : lw 6 (a :: w) = a.toNat + 3 * lw 5 w := rfl
  refine ⟨y, hy, ?_⟩
  rw [h, e]; simp only [Nat.reducePow]; omega

theorem rw_next (r : Tape) : ∃ y, y < 2 ∧ rw' 5 (tail r) = rw' 5 r / 2 + y * 16 := by
  have h := rw_snoc 4 (tail r)
  have := toNat_lt (r 0)
  have e : rw' 5 r = (r 0).toNat + 2 * rw' 4 (tail r) := rfl
  refine ⟨_, toNat_lt (tail r 4), ?_⟩
  rw [h, e]; simp only [Nat.reducePow]; omega

/-! ## The certificate -/

/-- A situation leads only to listed situations, and the head leaves the visited cells only into state E. -/
def good (q : St) (h : Bool) (l r : Nat) : Bool :=
  match trans q h with
  | none => true
  | some (x, .R, p) => gramsL.contains l && [0, 1].all fun y =>
      let g := r / 2 + y * 16
      !gramsR.contains g || (conf p (r % 2 == 1)).mem ((x.toNat + 3 * l) % 729) g
  | some (x, .L, p) =>
    if l % 3 = 2 then
      p == .E && (gramsL.contains l && (gramsR.contains r && (gramsR.contains ((x.toNat + 2 * r) % 32) &&
        (conf .B true).mem ((1 + 3 * l) % 729) ((1 + 2 * ((x.toNat + 2 * r) % 32)) % 32))))
    else gramsR.contains r && [0, 1, 2].all fun y =>
      let g := l / 3 + y * 243
      !gramsL.contains g || (conf p (l % 3 == 1)).mem g ((x.toNat + 2 * r) % 32)

set_option maxRecDepth 100000 in
theorem cert_ok : ∀ q h, (conf q h).all (good q h) = true := by
  intro q h; cases q <;> cases h <;> decide +kernel

/-- The invariant: the visited cells `w` on the left, everything on the right, the state. -/
structure Inv (w : List Bool) (r : Tape) (s : St) : Prop where
  near : (conf s (r 0)).mem (lw 6 w) (rw' 5 (tail r)) = true
  left : ∀ i, gramsL.contains (lw 6 (w.drop (i + 1))) = true
  right : ∀ i, gramsR.contains (rw' 5 (drop (i + 2) r)) = true

/-- One step, where taking three new cells is one step (marked by the last component). -/
def mac (w : List Bool) (r : Tape) (s : St) : Option (List Bool × Tape × St × Nat) :=
  match trans s (r 0) with
  | none => none
  | some (x, .R, p) => some (x :: w, tail r, p, 0)
  | some (x, .L, p) => match w with
    | a :: w => some (w, cons a (cons x (tail r)), p, 0)
    | [] => some ([true], cons true (cons true (cons x (tail r))), .B, 1)

theorem all2 {f : Nat → Bool} (h : [0, 1].all f = true) {a : Nat} (ha : a < 2) : f a = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  match a, ha with
  | 0, _ => exact h.1
  | 1, _ => exact h.2

theorem inv_good {w : List Bool} {r : Tape} {s : St} (h : Inv w r s) :
    good s (r 0) (lw 6 w) (rw' 5 (tail r)) = true := Tree.all_mem (cert_ok s (r 0)) h.near

theorem inv_new {r : Tape} {s p : St} {x : Bool} (h : Inv [] r s) (ht : trans s (r 0) = some (x, .L, p)) : p = .E := by
  have g := inv_good h
  unfold good at g
  rw [ht] at g
  have e : lw 6 [] % 3 = 2 := by decide
  simp only [e, ite_true, Bool.and_eq_true, beq_iff_eq] at g
  exact g.1

theorem inv_mac {w w' : List Bool} {r r' : Tape} {s s' : St} {u : Nat} (h : Inv w r s)
    (hm : mac w r s = some (w', r', s', u)) : Inv w' r' s' := by
  have g := inv_good h
  unfold good at g
  unfold mac at hm
  rcases ht : trans s (r 0) with _ | ⟨x, dir, p⟩
  · rw [ht] at hm; cases hm
  · rw [ht] at hm g
    cases dir
    · cases w with
      | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
        have e : lw 6 [] % 3 = 2 := by decide
        simp only [e, ite_true, Bool.and_eq_true] at g
        obtain ⟨-, g1, g2, g3, g4⟩ := g
        refine ⟨?_, fun i => ?_, fun i => ?_⟩
        · have e1 : lw 6 [true] = (1 + 3 * lw 6 []) % 729 := lw_push true []
          have e2 : rw' 5 (cons true (cons x (tail r))) = (1 + 2 * ((x.toNat + 2 * rw' 5 (tail r)) % 32)) % 32 := by
            rw [rw_push, rw_push]; rfl
          show (conf .B true).mem (lw 6 [true]) (rw' 5 (cons true (cons x (tail r)))) = true
          rw [e1, e2]; exact g4
        · have : ([true] : List Bool).drop (i + 1) = [] := by simp
          rw [this]; exact g1
        · rcases i with _ | _ | i
          · show gramsR.contains (rw' 5 (cons x (tail r))) = true
            rw [rw_push]; exact g3
          · exact g2
          · exact h.right i
      | cons a w =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
        have ha := toNat_lt a
        have e0 : lw 6 (a :: w) % 3 = a.toNat := by
          have : lw 6 (a :: w) = a.toNat + 3 * lw 5 w := rfl
          omega
        have e1 : ¬ a.toNat = 2 := by omega
        have e2 : (a.toNat == 1) = a := by cases a <;> rfl
        simp only [e0, e1, ite_false, e2, Bool.and_eq_true] at g
        obtain ⟨y, hy, e⟩ := lw_next a w
        have hl : gramsL.contains (lw 6 w) = true := h.left 0
        have m := all3 g.2 hy
        simp only [← e, hl, Bool.not_true, Bool.false_or, ← rw_push] at m
        refine ⟨m, fun i => h.left (i + 1), fun i => ?_⟩
        rcases i with _ | i
        · exact g.1
        · exact h.right i
    · simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
      simp only [Bool.and_eq_true] at g
      obtain ⟨y, hy, e⟩ := rw_next (tail r)
      have hr : gramsR.contains (rw' 5 (tail (tail r))) = true := h.right 0
      have m := all2 g.2 hy
      have e0 : (rw' 5 (tail r) % 2 == 1) = tail r 0 := bit_beq _ (rw' 4 (tail (tail r)))
      simp only [← e, hr, Bool.not_true, Bool.false_or, ← lw_push, e0] at m
      refine ⟨m, fun i => ?_, fun i => h.right (i + 1)⟩
      rcases i with _ | i
      · exact g.1
      · exact h.left i
where
  all3 {f : Nat → Bool} (h : [0, 1, 2].all f = true) {a : Nat} (ha : a < 3) : f a = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    match a, ha with
    | 0, _ => exact h.1
    | 1, _ => exact h.2.1
    | 2, _ => exact h.2.2

/-! ## The run on a tape with 3m free cells on the left -/

/-- 3m zeros in front of T. -/
abbrev zs (m : Nat) (T : Tape) : Tape := rep m [false, false, false] T

/-- `mac` is the machine as long as there are free cells. -/
theorem mac_steps {w w' : List Bool} {r r' : Tape} {s s' : St} {u : Nat} (h : Inv w r s)
    (hm : mac w r s = some (w', r', s', u)) :
    (u = 0 ∧ ∀ T, steps 1 ⟨app w T, r, s⟩ = some ⟨app w' T, r', s'⟩) ∨
    (u = 1 ∧ (∀ T, steps 4 ⟨app w (zs 1 T), r, s⟩ = some ⟨app w' T, r', s'⟩) ∧
      (∀ T, ∃ a, steps 1 ⟨app w T, r, s⟩ = some ⟨tail T, cons (T 0) a, .E⟩) ∧
      ∀ T n c, 1 ≤ n → n < 4 → steps n ⟨app w (zs 1 T), r, s⟩ = some c → c.st ≠ .C) := by
  have new := fun (x : Bool) (p : St) (hw : w = []) => (by subst hw; exact inv_new h (x := x) (p := p) :
    trans s (r 0) = some (x, .L, p) → p = .E)
  unfold mac at hm
  rcases ht : trans s (r 0) with _ | ⟨x, dir, p⟩
  · rw [ht] at hm; cases hm
  · rw [ht] at hm
    have st : ∀ l, step ⟨l, r, s⟩ = match dir with
        | .R => some ⟨cons x l, tail r, p⟩
        | .L => some ⟨tail l, cons (l 0) (cons x (tail r)), p⟩ := by
      intro l; simp only [step, TM.step, ht]; cases dir <;> rfl
    cases dir
    · cases w with
      | nil =>
        have hp := new x p rfl ht
        subst hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
        right
        refine ⟨rfl, fun T => ?_, fun T => ⟨cons x (tail r), ?_⟩, ?_⟩
        · exact (steps_succ_of_step trans 3 (st _)).trans rfl
        · exact (steps_succ_of_step trans 0 (st _)).trans rfl
        · intro T n c h1 h4 hc
          obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          have hc := (steps_succ_of_step trans n (st _)).symm.trans hc
          match n, h4 with
          | 0, _ => cases hc; simp
          | 1, _ => cases hc; simp
          | 2, _ => cases hc; simp
      | cons a w =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
        left
        refine ⟨rfl, fun T => ?_⟩
        exact (steps_succ_of_step trans 0 (st _)).trans rfl
    · simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
      left
      refine ⟨rfl, fun T => ?_⟩
      exact (steps_succ_of_step trans 0 (st _)).trans rfl

theorem mac_none {w : List Bool} {r : Tape} {s : St} (hm : mac w r s = none) (T : Tape) : step ⟨app w T, r, s⟩ = none := by
  unfold mac at hm
  rcases ht : trans s (r 0) with _ | ⟨x, dir, p⟩
  · simp only [step, TM.step, ht]
  · rw [ht] at hm; cases dir
    · cases w <;> cases hm
    · cases hm

/-- All ones. -/
def ones : Tape := fun _ => true

/-- `t` ends in `s`. -/
def Ends (t s : Tape) : Prop := ∃ i, ∀ j, t (i + j) = s j

theorem Ends.cons {t s : Tape} (h : Ends t s) (a : Bool) : Ends (cons a t) s := by
  obtain ⟨i, h⟩ := h
  exact ⟨i + 1, fun j => by have e : i + 1 + j = (i + j) + 1 := by omega
                            rw [e]; exact h j⟩

theorem Ends.app {t s : Tape} (h : Ends t s) : ∀ w, Ends (app w t) s
  | [] => h
  | a :: w => (Ends.app h w).cons a

theorem Ends.rep {t s : Tape} (h : Ends t s) (w : List Bool) : ∀ n, Ends (rep n w t) s
  | 0 => h
  | n + 1 => (Ends.rep h w n).app w

/-- `... 0 0 0 1 1 1 ...` is not `... 1 0 1 0 1 1 1 ...`. -/
theorem ends_ne {t : Tape} (h1 : Ends t (TM.app [false, false, false] ones)) (h2 : Ends t (TM.app [true, false, true] ones)) :
    False := by
  obtain ⟨i, h1⟩ := h1
  obtain ⟨k, h2⟩ := h2
  have a1 : t (i + 1) = false := h1 1
  have a2 : t (i + 2) = false := h1 2
  have b0 : t (k + 0) = true := h2 0
  have b1 : t (k + 1) = false := h2 1
  have a3 : ∀ j, 3 ≤ j → t (i + j) = true := fun j hj => by
    obtain ⟨j, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
    exact h1 (j + 3)
  have b2 : ∀ j, 2 ≤ j → t (k + j) = true := fun j hj => by
    obtain ⟨j, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
    rw [h2 (j + 2)]
    cases j <;> rfl
  rcases Nat.lt_trichotomy (i + 2) (k + 1) with h | h | h
  · have := a3 (k + 1 - i) (by omega)
    have e : i + (k + 1 - i) = k + 1 := by omega
    rw [e, b1] at this; cases this
  · have e : i + 1 = k + 0 := by omega
    rw [e, b0] at a1; cases a1
  · have := b2 (i + 2 - k) (by omega)
    have e : k + (i + 2 - k) = i + 2 := by omega
    rw [e, a2] at this; cases this

theorem ends_ev (x q : Nat) (hx : 2 ≤ x) : Ends (ev ones x q).l (app [true, false, true] ones) := by
  obtain ⟨x, rfl⟩ : ∃ y, x = y + 2 := ⟨x - 2, by omega⟩
  show Ends (TM.rep q [false, false] (TM.rep (x + 2) [false, true] ones)) _
  rw [rep_add]
  have h : Ends (TM.app [true, false, true] ones) (TM.app [true, false, true] ones) := ⟨0, fun j => by rw [Nat.zero_add]⟩
  exact ((h.cons false).rep _ x).rep _ q

/-- **The copy halts.**  The run on 3(m + d + 1) free cells comes to an event with all of them used; then the same run in
front of a wall after 3m cells halts. -/
theorem copy_halts (x q : Nat) (hx : 2 ≤ x) (W : Tape) : ∀ (n m d : Nat) (w : List Bool) (r : Tape) (s : St), Inv w r s →
    steps n ⟨app w (zs (m + d + 1) ones), r, s⟩ = some (ev ones x q) → TM.Halts trans ⟨app w (zs m (cons true W)), r, s⟩ := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro m d w r s hI hn
  cases hm : mac w r s with
  | none => exact ⟨0, _, rfl, mac_none hm _⟩
  | some v =>
    obtain ⟨w', r', s', u⟩ := v
    have hI' := inv_mac hI hm
    by_cases h0 : n = 0
    · exfalso
      subst h0
      have hn : (⟨app w (zs (m + d + 1) ones), r, s⟩ : Config) = ev ones x q := Option.some.inj hn
      have e : app w (zs (m + d + 1) ones) = (ev ones x q).l := congrArg Cfg.l hn
      have h1 : Ends (app w (zs (m + d + 1) ones)) (app [false, false, false] ones) := by
        show Ends (app w (TM.rep (m + d + 1) _ ones)) _
        rw [rep_add]
        exact (Ends.rep ⟨0, fun j => by rw [Nat.zero_add]; rfl⟩ _ _).app _
      rw [e] at h1
      exact ends_ne h1 (ends_ev x q hx)
    · rcases mac_steps hI hm with ⟨hu, h1⟩ | ⟨hu, h4, h1, hC⟩
      · obtain ⟨n, rfl⟩ : ∃ k, n = 1 + k := ⟨n - 1, by omega⟩
        have hn' := steps_tail (h1 _) hn
        obtain ⟨a, c, ha, hc⟩ := ih n (by omega) m d w' r' s' hI' hn'
        exact ⟨1 + a, c, steps_seq trans (h1 _) ha, hc⟩
      · cases m with
        | zero =>
          obtain ⟨a, ha⟩ := h1 (cons true W)
          exact ⟨1, _, ha, rfl⟩
        | succ m =>
          have e : ∀ k T, zs (k + 1) T = zs 1 (zs k T) := fun k T => by
            rw [Nat.add_comm]; exact rep_add 1 k _ T
          have e1 : m + 1 + d + 1 = (m + d + 1) + 1 := by omega
          rw [e1, e] at hn
          by_cases h5 : n < 4
          · exact absurd rfl (hC _ n _ (by omega) h5 hn)
          · obtain ⟨n, rfl⟩ : ∃ k, n = 4 + k := ⟨n - 4, by omega⟩
            have hn' := steps_tail (h4 _) hn
            obtain ⟨a, c, ha, hc⟩ := ih n (by omega) m d w' r' s' hI' hn'
            refine ⟨4 + a, c, ?_, hc⟩
            rw [e]
            exact steps_seq trans (h4 _) ha
where
  steps_tail {a b : Nat} {c c' c'' : Config} (h : steps a c = some c') (h' : steps (a + b) c = some c'') :
      steps b c' = some c'' := by
    cases hb : steps b c' with
    | some e => exact (steps_seq trans h hb).symm.trans h'
    | none =>
      exfalso
      clear steps_tail
      induction a generalizing c with
      | zero => cases h; rw [Nat.zero_add, hb] at h'; cases h'
      | succ a ih =>
        have ea : a + 1 + b = (a + b) + 1 := by omega
        rw [ea] at h'
        cases hs : TM.step trans c with
        | none => simp [steps, TM.steps, hs] at h
        | some e =>
          have h : TM.steps trans (a + 1) c = some c' := h
          have h' : TM.steps trans (a + b + 1) c = some c'' := h'
          rw [steps_succ_of_step trans _ hs] at h h'
          exact ih h h'

end H161169.Thirds
