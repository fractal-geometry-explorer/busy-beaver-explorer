import LeftEnd
import TM.RLE

/-!
# 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---: a proved fast run

The tape at a visit of the right end is kept as a list: the last block and, from right to left, each digit with its
width and the block on its left, all as exact integers.  One round makes two moves:

* `jump`: as many trips as fit until the next carry leaves the digits whose blocks are not empty, or until a block
  runs out (`wide_jump`'s count, here with the exact place where a block runs out: `vmax`).  `n` trips take at least
  `2 * n * n` steps (`jump_spec`);
* `one`: one trip.  The common kinds are the theorems of `Wide.lean` and `LeftEnd.lean` (`quick`).  Every other trip, for
  example one over an irregular digit, runs on the tape itself with runs crossed at once (`slow`, on `TM.RLE`), and the
  tape at its end is read back as a list; every tape can be read as such a list.

`count_sound`: the steps counted by `count` are made without a halt, from blank tape in any state.
-/

namespace H18251

open TM

/-- Copies of a word. -/
abbrev W3 : List Bool := [false, true, false]
abbrev W4 : List Bool := [false, true, false, true]

/-- A digit, its width and the block on its left. -/
structure Dg where
  d : Nat
  w : Nat
  s : Nat

/-- The tape left of the last block; beyond the first block it is `L`. -/
def tp (L : Tape) : List Dg → Tape
  | [] => L
  | g :: r => Wx g.d g.w (rep g.s W3 (tp L r))

theorem tp_append (L : Tape) (a b : List Dg) : tp L (a ++ b) = tp (tp L b) a := by
  induction a with
  | nil => rfl
  | cons g a ih => simp only [List.cons_append, tp, ih]

/-! ## Steps of a trip -/

theorem app_inj (w : List Bool) {A B : Tape} (h : app w A = app w B) : A = B := by
  induction w with
  | nil => exact h
  | cons a w ih =>
    apply ih
    funext n
    exact congrFun h (n + 1)

theorem rep_inj (w : List Bool) (n : Nat) {A B : Tape} (h : rep n w A = rep n w B) : A = B := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (app_inj w h)

/-- The tape does not begin with a copy of `010`. -/
def Stop (T : Tape) : Prop := ¬ (T 1 = true ∧ T 2 = false)

theorem stop_entry (e : Nat) (T : Tape) :
    Stop (cons false (rep e W4 (cons true (cons true T)))) := by
  cases e with
  | zero => intro h; exact absurd (show true = false from h.2) (by decide)
  | succ e => intro h; exact absurd (show false = true from h.1) (by decide)

theorem stop_DLx (es : List (Nat × Nat)) : ∀ L, (L 0 = true ∨ Stop L) →
    (DLx es L 0 = true ∨ Stop (DLx es L)) := by
  induction es with
  | nil => intro L h; exact h
  | cons p es ih => obtain ⟨b, e⟩ := p; intro L _; exact ih _ (Or.inr (stop_entry e _))

theorem last_le {x x' : Nat} {T M : Tape} (hM : M 0 = true ∨ Stop M) (h : RE x T = RE x' M) : x ≤ x' := by
  apply Nat.le_of_not_lt
  intro hlt
  have h1 : rep (x + 1) W3 T = rep (x' + 1) W3 M := congrArg Cfg.l h
  rw [show x + 1 = (x' + 1) + (x - x' - 1 + 1) by omega, rep_add] at h1
  have h2 := rep_inj _ _ h1
  rw [rep_succ] at h2
  rcases hM with h0 | h0
  · have := congrFun h2 0; rw [h0] at this; exact absurd (show false = true from this) (by decide)
  · apply h0; rw [← h2]; exact ⟨rfl, rfl⟩

/-- From the right end to the window behind the last block. -/
theorem to_last (x : Nat) (T : Tape) : steps (7 + 5 * x) (RE x T) = some ⟨cons true (cons false T),
    cons false (cons false (rep x W3 (cons false (cons true blank)))), .B⟩ := by
  have h1 := start (rep x W3 T)
  rw [cons_false_blank] at h1
  exact steps_seq trans h1 (zig x T _)

theorem ge_of (x : Nat) (T : Tape) {c' : Config} (h : Reach ⟨cons true (cons false T),
    cons false (cons false (rep x W3 (cons false (cons true blank)))), .B⟩ c') : ReachGe trans (RE x T) c' (5 * x + 7) := by
  obtain ⟨m, hm⟩ := h
  exact ⟨7 + 5 * x + m, by omega, steps_seq trans (to_last x T) hm⟩

theorem finx_shift (j : Nat) : ∀ (es : List (Nat × Nat)) (k x : Nat) (L : Tape),
    Finx k es (x + j) L = rep j W3 (Finx k es x L)
  | [], k, x, L => by simp only [Finx]; rw [← rep_add]; congr 1; omega
  | (_, _) :: es, _, x, _ => finx_shift j es 2 x _

theorem less_last {x x₁ j : Nat} {T M : Tape} (hM : M 0 = true ∨ Stop M) (h : RE x₁ M = RE (x + j) T) :
    ∃ x₂, x ≤ x₂ ∧ x₁ = x₂ + j ∧ RE x T = RE x₂ M := by
  have hx := last_le hM h.symm
  refine ⟨x₁ - j, by omega, by omega, ?_⟩
  have h1 : rep (x₁ + 1) W3 M = rep (x + j + 1) W3 T := congrArg Cfg.l h
  rw [show x₁ + 1 = j + (x₁ - j + 1) by omega, show x + j + 1 = j + (x + 1) by omega, rep_add j, rep_add j] at h1
  simp only [RE, rep_inj _ _ h1]

/-- A trip crosses the last block, and it goes the same way with fewer copies there. -/
theorem trips_ge {n : Nat} {c c' : Config} (h : Tripsx n c c') : (n = 0 → c = c') ∧
    (n = 1 → ∀ x j T, c = RE (x + j) T → ∃ M, c' = ⟨rep j W3 M, blank, .F⟩ ∧
      ReachGe trans (RE x T) ⟨M, blank, .F⟩ (5 * x + 7)) := by
  induction h with
  | refl c => exact ⟨fun _ => rfl, fun h => by omega⟩
  | a es x₁ L =>
    refine ⟨fun h => by omega, fun _ x j T h => ?_⟩
    obtain ⟨x₂, hx, rfl, e⟩ := less_last (stop_DLx es (cons true L) (Or.inl rfl)) h
    refine ⟨_, by rw [finx_shift], ?_⟩
    rw [e]
    refine (ge_of x₂ _ ?_).mono trans (by omega)
    exact (descendx es _ _).trans ((Reach.of_steps (turnA L _)).trans (ascendx x₂ es 1 (cons false L)))
  | b es x₁ e L =>
    refine ⟨fun h => by omega, fun _ x j T h => ?_⟩
    have h0 : Stop (cons false (rep e W4 (rep 2 W3 L))) := by
      cases e <;> intro h <;> exact absurd (show false = true from h.1) (by decide)
    obtain ⟨x₂, hx, rfl, e₂⟩ := less_last (stop_DLx es _ (Or.inr h0)) h
    refine ⟨_, by rw [finx_shift], ?_⟩
    rw [e₂]
    refine (ge_of x₂ _ ?_).mono trans (by omega)
    have h1 := descendx es (cons false (rep e W4 (rep 2 W3 L))) (rep x₂ W3 (cons false (cons true blank)))
    have h2 := turnBx e L (RDx es (rep x₂ W3 (cons false (cons true blank))))
    have q := rep_rotate e W3 [true, false, true, false] W4 rfl
      (cons false (cons true (cons false (RDx es (rep x₂ W3 (cons false (cons true blank)))))))
    simp only [app_cons, app_nil] at q
    rw [q] at h2
    have h3 := gw_many e (cons true (cons true (cons true (cons false L))))
      (rep 2 W3 (RDx es (rep x₂ W3 (cons false (cons true blank)))))
    have r : rep e [true, false, true, false] (cons true (cons true (cons true (cons false L))))
        = cons true (rep e W4 (cons true (cons true (cons false L)))) :=
      (rep_rotate e [true] W4 [true, false, true, false] rfl _).symm
    rw [r] at h3
    exact h1.trans ((Reach.of_steps h2).trans (h3.trans (ascendx x₂ es 2 _)))
  | trans h1 h2 ih1 ih2 =>
    rename_i m n c₁ c₂ c₃
    refine ⟨fun h => (ih1.1 (by omega)).trans (ih2.1 (by omega)), fun h x j T e => ?_⟩
    rcases (by omega : (m = 0 ∧ n = 1) ∨ (m = 1 ∧ n = 0)) with ⟨a, b⟩ | ⟨a, b⟩
    · have := ih1.1 a; subst this; exact ih2.2 b x j T e
    · have := ih2.1 b; subst this; exact ih1.2 a x j T e

/-! ## The jump -/

/-- What a block has lost, in the net, while the digit on its right side counted from 0 to `v` (`2 * dr - up`). -/
def loss (v : Nat) : Nat :=
  let r := v % 16
  6 * (v >>> 4) + (2 * ((r + 2) / 4) - (r / 4 + 2) / 4)

/-- The largest `v` before which `loss` never exceeds `G`. -/
def vmax (G : Nat) : Nat :=
  if G < 2 then 1 else
    let r := (G - 2) % 6
    16 * ((G - 2) / 6) + (if r < 2 then 5 else if r = 2 then 9 else if r < 5 then 13 else 17)

theorem sh4 (v : Nat) : v >>> 4 = v / 16 := Nat.shiftRight_eq_div_pow v 4
theorem sh2 (v : Nat) : v >>> 2 = v / 4 := Nat.shiftRight_eq_div_pow v 2

theorem loss_eq (v : Nat) : loss v + (v / 4 / 4 + (v / 4 + 2) / 4) = 2 * ((v + 2) / 4) := by
  simp only [loss, sh4]
  omega

theorem vmax_ok (G v : Nat) (h : v ≤ vmax G) : loss v ≤ G := by
  have e := loss_eq v
  simp only [vmax] at h
  split at h
  · omega
  · split at h
    · omega
    · split at h
      · omega
      · split at h <;> omega

theorem loss_le (u m : Nat) (h : u ≤ 4 * m + 3) : loss u ≤ 6 * (m >>> 2) + 7 := by
  simp only [loss, sh4, sh2]
  omega

/-- The number the digits show, and the largest number the jump may go to. -/
def prep : List Dg → Nat × Nat
  | [] => (0, 0)
  | g :: r =>
    let p := prep r
    let v := 4 * p.1 + g.d
    let G := g.s - 1 + loss v
    (v, if 6 * (p.2 >>> 2) + 7 ≤ G then 4 * p.2 + 3 else min (4 * p.2 + 3) (vmax G))

/-- The digits and blocks when the number has gone from `v` to `v'`. -/
def adv : Nat → Nat → List Dg → List Dg
  | _, _, [] => []
  | v, v', g :: r => ⟨v' % 4, g.w, g.s + loss v - loss v'⟩ :: adv (v >>> 2) (v' >>> 2) r

def fD : List Dg → Nat → Nat
  | [], _ => 0
  | g :: _, 0 => g.d
  | _ :: r, i + 1 => fD r i
def fW : List Dg → Nat → Nat
  | [], _ => 0
  | g :: _, 0 => g.w
  | _ :: r, i + 1 => fW r i
def fS : List Dg → Nat → Nat
  | [], _ => 0
  | g :: _, 0 => g.s
  | _ :: r, i + 1 => fS r i

theorem STx_congr (L : Tape) : ∀ (k : Nat) (d w s d' w' s' : Nat → Nat), (∀ i, i < k → d (i + 1) = d' (i + 1)) →
    (∀ i, i < k → w (i + 1) = w' (i + 1)) → (∀ i, i < k → s (i + 1) = s' (i + 1)) → STx k d w s L = STx k d' w' s' L := by
  intro k
  induction k generalizing L with
  | zero => intros; rfl
  | succ k ih =>
    intro d w s d' w' s' h1 h2 h3
    simp only [STx]
    rw [h1 k (by omega), h2 k (by omega), h3 k (by omega)]
    exact ih _ _ _ _ _ _ _ (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega)) (fun i hi => h3 i (by omega))

theorem STx_first (L : Tape) : ∀ (k : Nat) (d w s : Nat → Nat),
    STx (k + 1) d w s L = Wx (d 1) (w 1) (rep (s 1) W3 (STx k (fun i => d (i + 1)) (fun i => w (i + 1)) (fun i => s (i + 1)) L)) := by
  intro k
  induction k generalizing L with
  | zero => intros; rfl
  | succ k ih =>
    intro d w s
    rw [STx, ih]
    rfl

theorem tp_STx (L : Tape) (l : List Dg) :
    tp L l = STx l.length (fun i => fD l (i - 1)) (fun i => fW l (i - 1)) (fun i => fS l (i - 1)) L := by
  induction l with
  | nil => rfl
  | cons g r ih =>
    rw [List.length_cons, STx_first, tp, ih]
    congr 2
    exact STx_congr L _ _ _ _ _ _ _ (fun i _ => rfl) (fun i _ => rfl) (fun i _ => rfl)

/-- The digits are below 4. -/
def Dig (l : List Dg) : Prop := ∀ g ∈ l, g.d < 4

theorem div4 (v i : Nat) : v / 4 / 4 ^ i = v / 4 ^ (i + 1) := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

theorem adv_length : ∀ (l : List Dg) (v v' : Nat), (adv v v' l).length = l.length
  | [], _, _ => rfl
  | _ :: r, _, _ => congrArg (· + 1) (adv_length r _ _)

theorem fD_adv : ∀ (l : List Dg) (v v' i : Nat), i < l.length → fD (adv v v' l) i = v' / 4 ^ i % 4
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, v', 0, _ => by simp [adv, fD]
  | _ :: r, v, v', i + 1, h => by
    rw [← div4, ← sh2 v']; exact fD_adv r _ _ i (Nat.lt_of_succ_lt_succ h)

theorem fW_adv : ∀ (l : List Dg) (v v' i : Nat), fW (adv v v' l) i = fW l i
  | [], _, _, _ => rfl
  | _ :: _, _, _, 0 => rfl
  | _ :: r, _, _, i + 1 => fW_adv r _ _ i

theorem fS_adv : ∀ (l : List Dg) (v v' i : Nat), i < l.length →
    fS (adv v v' l) i = fS l i + loss (v / 4 ^ i) - loss (v' / 4 ^ i)
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, _, 0, _ => by simp [adv, fS]
  | _ :: r, v, v', i + 1, h => by
    rw [← div4, ← div4, ← sh2 v, ← sh2 v']; exact fS_adv r _ _ i (Nat.lt_of_succ_lt_succ h)

theorem fD_prep : ∀ (l : List Dg), Dig l → ∀ i, i < l.length → fD l i = (prep l).1 / 4 ^ i % 4
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | g :: r, hd, 0, _ => by
    have := hd g (by simp)
    simp only [fD, prep, Nat.pow_zero, Nat.div_one]; omega
  | g :: r, hd, i + 1, h => by
    have h1 := hd g (by simp)
    have := fD_prep r (fun x hx => hd x (by simp [hx])) i (Nat.lt_of_succ_lt_succ h)
    rw [← div4, show (prep (g :: r)).1 / 4 = (prep r).1 by simp only [prep]; omega]
    exact this

theorem prep_lim : ∀ (l : List Dg), Dig l → ∀ v', v' ≤ (prep l).2 → v' < 4 ^ l.length ∧
    ∀ i, i < l.length → ∀ u, u ≤ v' / 4 ^ i → loss u ≤ fS l i - 1 + loss ((prep l).1 / 4 ^ i)
  | [], _, v', h => ⟨by simp only [prep] at h; simp only [List.length_nil, Nat.pow_zero]; omega,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | g :: r, hd, v', h => by
    have h1 := hd g (by simp)
    have h2 : v' ≤ 4 * (prep r).2 + 3 ∧ ∀ u, u ≤ v' → loss u ≤ g.s - 1 + loss (4 * (prep r).1 + g.d) := by
      simp only [prep] at h
      split at h
      · rename_i ht
        exact ⟨h, fun u hu => Nat.le_trans (loss_le u _ (Nat.le_trans hu h)) ht⟩
      · have h3 := Nat.le_min.mp h
        exact ⟨h3.1, fun u hu => vmax_ok _ _ (Nat.le_trans hu h3.2)⟩
    obtain ⟨a, b⟩ := prep_lim r (fun x hx => hd x (by simp [hx])) (v' / 4) (by omega)
    refine ⟨by rw [List.length_cons, Nat.pow_succ]; omega, fun i hi u hu => ?_⟩
    cases i with
    | zero =>
      simp only [Nat.pow_zero, Nat.div_one] at hu
      simp only [fS, prep, Nat.pow_zero, Nat.div_one]; exact h2.2 u hu
    | succ i =>
      rw [← div4] at hu
      have := b i (Nat.lt_of_succ_lt_succ hi) u hu
      rw [← div4, show (prep (g :: r)).1 / 4 = (prep r).1 by simp only [prep]; omega]
      exact this

/-- The last block when the number has gone from `v` to `u`. -/
def last (x v u : Nat) : Nat := x + (u + u / 4 + (u + 2) / 4) - (v + v / 4 + (v + 2) / 4)

/-- Any number of trips, with the number of steps they surely take: the last block gains a copy in each. -/
theorem many_ge (k : Nat) (w B : Nat → Nat) (x : Nat) (L : Tape) (t : Nat) : ∀ n, t + n < 4 ^ k →
    (∀ m, m ≤ n → Room k B (t + m)) → ReachGe trans (RE x (STx k (dg t) w (sz B t) L))
      (RE (last x t (t + n)) (STx k (dg (t + n)) w (sz B (t + n)) L)) (2 * (n * n)) := by
  intro n
  induction n with
  | zero =>
    intro _ _
    rw [Nat.add_zero, show last x t t = x by simp only [last]; omega]
    exact ReachGe.refl trans _
  | succ n ih =>
    intro h r
    have h1 := ih (by omega) (fun m hm => r m (by omega))
    have h2 := visx_step w B x (t + n) k L (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (r n (by omega))
      (r (n + 1) (by omega))
    let j := t + t / 4 + (t + 2) / 4
    obtain ⟨M, e, h3⟩ := (trips_ge h2).2 rfl (last x t (t + n)) j (STx k (dg (t + n)) w (sz B (t + n)) L)
      (by simp only [Visx]; congr 1; simp only [last, xl, j]; omega)
    have e1 : xl x (t + n + 1) + 1 = j + (last x t (t + (n + 1)) + 1) := by simp only [last, xl, j]; omega
    have e2 : rep (xl x (t + n + 1) + 1) W3 (STx k (dg (t + n + 1)) w (sz B (t + n + 1)) L) = rep j W3 M :=
      congrArg Cfg.l e
    rw [e1, rep_add] at e2
    rw [← rep_inj _ _ e2] at h3
    refine (h1.trans trans h3).mono trans ?_
    have : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
    simp only [last]
    omega

theorem jump_list (L : Tape) (l : List Dg) (hd : Dig l) (hs : ∀ i, i < l.length → 1 ≤ fS l i) (x v' : Nat)
    (h0 : (prep l).1 ≤ v') (h1 : v' ≤ (prep l).2) :
    ReachGe trans (RE x (tp L l)) (RE (last x (prep l).1 v') (tp L (adv (prep l).1 v' l)))
      (2 * ((v' - (prep l).1) * (v' - (prep l).1))) := by
  obtain ⟨hlt, hv⟩ := prep_lim l hd v' h1
  have hD := fD_prep l hd
  generalize (prep l).1 = v at *
  let B : Nat → Nat := fun i => fS l (i - 1) + 2 * dr v (i - 1) - up v (i - 1)
  have eL : ∀ u i, loss (u / 4 ^ i) + up u i = 2 * dr u i := by
    intro u i
    have := loss_eq (u / 4 ^ i)
    simp only [up, dr, div_succ u (i + 1), div_succ u i]
    omega
  have key := many_ge l.length (fun i => fW l (i - 1)) B x L v (v' - v) (by omega) (by
    intro m hm i hi
    have c := hv i hi _ (Nat.div_le_div_right (c := 4 ^ i) (show v + m ≤ v' by omega))
    have e1 := eL (v + m) i
    have e2 := eL v i
    have e3 := hs i hi
    show 2 * dr (v + m) i + 1 ≤ fS l i + 2 * dr v i - up v i + up (v + m) i
    omega)
  rw [show v + (v' - v) = v' by omega] at key
  have s0 : STx l.length (dg v) (fun i => fW l (i - 1)) (sz B v) L = tp L l := by
    rw [tp_STx L l]
    refine STx_congr L _ _ _ _ _ _ _ (fun i hi => (hD i hi).symm) (fun i _ => rfl) (fun i hi => ?_)
    have e2 := eL v i
    show fS l i + 2 * dr v i - up v i + up v i - 2 * dr v i = fS l i
    omega
  have s1 : STx l.length (dg v') (fun i => fW l (i - 1)) (sz B v') L = tp L (adv v v' l) := by
    rw [tp_STx L (adv v v' l), adv_length]
    refine STx_congr L _ _ _ _ _ _ _ (fun i hi => (fD_adv l v v' i hi).symm) (fun i _ => (fW_adv l v v' i).symm)
      (fun i hi => ?_)
    have e1 := eL v' i
    have e2 := eL v i
    show fS l i + 2 * dr v i - up v i + up v' i - 2 * dr v' i = fS (adv v v' l) i
    rw [fS_adv l v v' i hi]
    omega
  rw [s0, s1] at key
  exact key

/-! ## The state of the run and the jump -/

/-- The left end: blank tape, or a single 1. -/
def base (p : Bool) : Tape := if p then cons true blank else blank

/-- A visit of the right end: the left end, the last block less one copy, the digits from right to left. -/
structure V where
  p : Bool
  x : Nat
  l : List Dg

def V.cfg (c : V) : Config := RE c.x (tp (base c.p) c.l)

/-- The digits in front of the first empty block, and the rest. -/
def cut : List Dg → List Dg × List Dg
  | [] => ([], [])
  | g :: r => if 1 ≤ g.s ∧ g.d < 4 then let q := cut r; (g :: q.1, q.2) else ([], g :: r)

theorem cut_app : ∀ l, (cut l).1 ++ (cut l).2 = l
  | [] => rfl
  | g :: r => by
    unfold cut
    split
    · simp only [List.cons_append, cut_app r]
    · rfl

theorem cut_dig : ∀ l, Dig (cut l).1
  | [] => fun _ h => by simp [cut] at h
  | g :: r => by
    unfold cut
    split
    · rename_i h
      intro a ha
      rcases List.mem_cons.mp ha with e | e
      · subst e; exact h.2
      · exact cut_dig r a e
    · intro _ h; simp at h

theorem cut_pos : ∀ l i, i < (cut l).1.length → 1 ≤ fS (cut l).1 i
  | [], _, h => by simp [cut] at h
  | g :: r, i, h => by
    unfold cut at h ⊢
    split at h
    · rename_i hc
      rw [ite_eq_left hc]
      cases i with
      | zero => exact hc.1
      | succ i => exact cut_pos r i (Nat.lt_of_succ_lt_succ h)
    · simp at h

/-- As many trips at once as fit, and a number of steps they surely take. -/
def jump (c : V) : V × Nat :=
  let q := cut c.l
  let v := (prep q.1).1
  let v' := (prep q.1).2
  if v < v' then
    (⟨c.p, last c.x v v', adv v v' q.1 ++ q.2⟩, 2 * ((v' - v) * (v' - v)))
  else (c, 0)

theorem jump_spec (c : V) : ReachGe trans c.cfg (jump c).1.cfg (jump c).2 := by
  unfold jump
  simp only
  split
  · rename_i h
    have := jump_list (tp (base c.p) (cut c.l).2) (cut c.l).1 (cut_dig c.l) (cut_pos c.l) c.x _
      (Nat.le_of_lt h) (Nat.le_refl _)
    rw [← tp_append, ← tp_append, cut_app] at this
    exact this
  · exact ReachGe.refl trans _

/-! ## One trip with the proved rules -/

/-- The carried digits, for `DLd`, and the rest.  A block of one copy between a digit 1 and an even digit is read as
part of one wide digit (`runout_read`, `runout_read0`). -/
def collect (es : List (Nat × Nat × Option Nat)) : List Dg → List (Nat × Nat × Option Nat) × List Dg
  | [] => (es, [])
  | [g] => match g with
    | ⟨3, w, s + 1⟩ => ((s, w, none) :: es, [])
    | g => (es, [g])
  | g :: h :: r => match g, h with
    | ⟨3, w, s + 1⟩, h => collect ((s, w, none) :: es) (h :: r)
    | ⟨3, w, 0⟩, ⟨3, i, s + 1⟩ => collect ((s, w, some i) :: es) r
    | ⟨1, w, 1⟩, ⟨0, i, s⟩ => collect es (⟨1, i + w + 1, s⟩ :: r)
    | ⟨1, w, 1⟩, ⟨2, i, s⟩ => collect es (⟨3, i + w + 1, s⟩ :: r)
    | g, h => (es, g :: h :: r)
  termination_by l => l.length

theorem collect_spec (L : Tape) (l : List Dg) (es : List (Nat × Nat × Option Nat)) :
    DLd (collect es l).1 (tp L (collect es l).2) = DLd es (tp L l) := by
  fun_induction collect es l with
  | case1 => rfl
  | case2 => rfl
  | case3 => rfl
  | case4 es r w s h ih => rw [ih]; rfl
  | case5 es r w i s ih => rw [ih]; rfl
  | case6 es r w i s ih =>
    rw [ih]
    show DLd es (Wx 1 (i + w + 1) _) = DLd es (Wx 1 w (rep 1 W3 (Wx 0 i _)))
    rw [runout_read0]
  | case7 es r w i s ih =>
    rw [ih]
    show DLd es (Wx 3 (i + w + 1) _) = DLd es (Wx 1 w (rep 1 W3 (Wx 2 i _)))
    rw [runout_read]
  | case8 => rfl

/-- `Finx` on lists. -/
def finL : Nat → List (Nat × Nat × Option Nat) → Nat → List Dg → Nat × List Dg
  | k, [], x, l => (k + x, l)
  | k, a :: es, x, l => finL 2 es x (⟨0, (flat a).2, k + (flat a).1⟩ :: l)

theorem finL_spec (L : Tape) : ∀ (es : List (Nat × Nat × Option Nat)) (k x : Nat) (l : List Dg),
    (⟨Finx k (es.map flat) x (tp L l), blank, .F⟩ : Config) = RE (finL k es x l).1 (tp L (finL k es x l).2)
  | [], _, _, _ => rfl
  | a :: es, k, x, l => by
    rw [finL, ← finL_spec L es 2 x]
    rfl

/-- `Fin3` on lists. -/
def fin3L : Nat → Nat → List (Nat × Nat × Option Nat) → Nat → List Dg → Nat × List Dg
  | k, j, [], x, l => if (j + x) % 2 = 0 then (0, ⟨1, 0, k + x + 2⟩ :: l) else (k + x + 2, l)
  | k, j, a :: es, x, l =>
    fin3L 1 (if (j + (flat a).1) % 2 = 0 then 1 else 0) es x (⟨0, (flat a).2, k + (flat a).1 + 1⟩ :: l)

theorem fin3L_spec (L : Tape) : ∀ (es : List (Nat × Nat × Option Nat)) (k j x : Nat) (l : List Dg),
    (⟨Fin3 (es.map flat) k j x (tp L l), blank, .F⟩ : Config) = RE (fin3L k j es x l).1 (tp L (fin3L k j es x l).2)
  | [], k, j, x, l => by
    simp only [List.map_nil, Fin3, fin3L]
    split <;> rfl
  | a :: es, k, j, x, l => by
    rw [fin3L, ← fin3L_spec L es 1 _ x]
    rfl

/-- One trip, when it is of a common kind. -/
def quick (c : V) : Option V :=
  let q := collect [] c.l
  match q.2 with
  | ⟨0, w, s⟩ :: r => let f := finL 1 q.1 c.x (⟨1, w, s⟩ :: r); some ⟨c.p, f.1, f.2⟩
  | ⟨2, w, s⟩ :: r => let f := finL 1 q.1 c.x (⟨3, w, s⟩ :: r); some ⟨c.p, f.1, f.2⟩
  | ⟨1, w, s + 2⟩ :: r => let f := finL 2 q.1 c.x (⟨2, w, s⟩ :: r); some ⟨c.p, f.1, f.2⟩
  | [] => match c.p with
    | true => let f := finL 1 q.1 c.x []; some ⟨false, f.1, f.2⟩
    | false => let f := fin3L 0 0 q.1 c.x []; some ⟨true, f.1, f.2⟩
  | _ => none

theorem reach_ge {c c' : Config} (h : Reach c c') : ReachGe trans c c' 0 := by
  obtain ⟨n, h⟩ := h; exact ⟨n, Nat.zero_le _, h⟩

theorem quick_spec {c c' : V} (h : quick c = some c') : ReachGe trans c.cfg c'.cfg 0 := by
  apply reach_ge
  have e := collect_spec (base c.p) c.l []
  have key : ∀ R, (collect [] c.l).2 = R → c.cfg = RE c.x (DLd (collect [] c.l).1 (tp (base c.p) R)) := by
    intro R hR; subst hR; rw [e]; rfl
  unfold quick at h
  simp only at h
  split at h
  · rename_i w s r hr
    cases h
    rw [key _ hr]
    simp only [V.cfg]
    rw [← finL_spec]
    exact tripd_A _ _ _
  · rename_i w s r hr
    cases h
    rw [key _ hr]
    simp only [V.cfg]
    rw [← finL_spec]
    exact tripd_A _ _ _
  · rename_i w s r hr
    cases h
    rw [key _ hr]
    simp only [V.cfg]
    rw [← finL_spec]
    have := tripd_B (collect [] c.l).1 c.x w (rep s W3 (tp (base c.p) r))
    rw [← rep_add, Nat.add_comm 2 s] at this
    exact this
  · rename_i hr
    split at h
    · rename_i hp
      cases h
      rw [key _ hr, hp]
      simp only [V.cfg]
      rw [← finL_spec]
      have := tripd_A (collect [] c.l).1 c.x blank
      rw [cons_false_blank] at this
      exact this
    · rename_i hp
      cases h
      rw [key _ hr, hp]
      simp only [V.cfg]
      rw [← fin3L_spec]
      exact left_blank _ _
  · cases h

/-! ## One trip on the tape itself -/

/-- The tape of a list as runs. -/
def side (p : Bool) : List Dg → Side
  | [] => if p then [([true], 1)] else []
  | ⟨d, w, s⟩ :: r =>
    let t := (W3, s) :: side p r
    match d with
    | 0 => ([true], 1) :: (W4, w) :: t
    | 1 => ([false], 1) :: (W4, w) :: t
    | 2 => ([true], 1) :: (W4, w) :: ([true], 1) :: ([true], 1) :: ([false], 1) :: t
    | _ => ([false], 1) :: (W4, w) :: ([true], 1) :: ([true], 1) :: ([false], 1) :: t

theorem den_side (p : Bool) : ∀ l, den (side p l) = tp (base p) l
  | [] => by cases p <;> rfl
  | ⟨d, w, s⟩ :: r => by
    have ih := den_side p r
    match d with
    | 0 => simp only [side, den_cons, ih]; rfl
    | 1 => simp only [side, den_cons, ih]; rfl
    | 2 => simp only [side, den_cons, ih]; rfl
    | _ + 3 => simp only [side, den_cons, ih]; rfl

def allBlank (s : Side) : Bool := s.all (fun a => a.1.all (fun b => !b))

theorem den_allBlank : ∀ s, allBlank s = true → den s = blank
  | [], _ => rfl
  | (w, n) :: s, h => by
    simp only [allBlank, List.all_cons, Bool.and_eq_true] at h
    rw [den_cons, den_allBlank s h.2]
    have hw : ∀ w : List Bool, w.all (fun b => !b) = true → app w blank = blank := by
      intro w
      induction w with
      | nil => intro _; rfl
      | cons b w ih =>
        intro h
        simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
        rw [app_cons, ih h.2, h.1, cons_false_blank]
    induction n with
    | zero => rfl
    | succ n ih => rw [rep_succ, ih, hw w h.1]

/-- A run of `010` behind `j` literal cells that continue it. -/
def turned (j : Nat) (s : Side) : Option (Nat × Side) :=
  match peelLits j s with
  | some (u, (w, n) :: s') => if u ++ w = W3 ++ u then some (n, pushCells u s') else none
  | _ => none

theorem turned_spec {j : Nat} {s : Side} {n : Nat} {s' : Side} (h : turned j s = some (n, s')) :
    den s = rep n W3 (den s') := by
  unfold turned at h
  split at h
  · rename_i u w m t e
    split at h
    · rename_i hw
      cases h
      rw [peelLits_spec j s u _ e, den_cons, den_pushCells]
      exact rep_rotate _ u _ W3 hw _
    · cases h
  · cases h

/-- The copies of `010` in front of a tape. -/
def readB : Nat → Side → Nat × Side
  | 0, s => (0, s)
  | f + 1, s =>
    match orL (turned 0 s) (fun _ => orL (turned 1 s) (fun _ => turned 2 s)) with
    | some (n, s') => let q := readB f s'; (n + q.1, q.2)
    | none =>
      let p := peel 3 s
      if p.1 = W3 then let q := readB f p.2; (1 + q.1, q.2) else (0, s)

theorem readB_spec : ∀ (f : Nat) (s : Side), den s = rep (readB f s).1 W3 (den (readB f s).2)
  | 0, _ => rfl
  | f + 1, s => by
    unfold readB
    split
    · rename_i n s' e
      have h : den s = rep n W3 (den s') := by
        rcases orL_cases e with e | e
        · exact turned_spec e
        rcases orL_cases e with e | e <;> exact turned_spec e
      rw [h, readB_spec f s', rep_add]
    · simp only
      split
      · rename_i hp
        have h := peel_spec 3 s
        rw [hp] at h
        rw [h, readB_spec f (peel 3 s).2, rep_add]
        rfl
      · rfl

/-- The copies of `0101` in front of a tape. -/
def readW : Nat → Side → Nat × Side
  | 0, s => (0, s)
  | f + 1, s =>
    let p := peel 4 s
    if p.1 = W4 then let q := readW f p.2; (q.1 + 1, q.2) else (0, s)

theorem readW_spec : ∀ (f : Nat) (s : Side), den s = rep (readW f s).1 W4 (den (readW f s).2)
  | 0, _ => rfl
  | f + 1, s => by
    unfold readW
    simp only
    split
    · rename_i hp
      have h := peel_spec 4 s
      rw [hp] at h
      rw [h, readW_spec f (peel 4 s).2]
      rfl
    · rfl

/-- Any tape read as a list of digits. -/
def readL : Nat → Side → Option (Bool × List Dg)
  | 0, _ => none
  | f + 1, s =>
    if allBlank s then some (false, []) else
    let c := pop s
    if c.1 = true ∧ allBlank c.2 = true then some (true, []) else
    let w := readW f c.2
    let u := peel 3 w.2
    let two := decide (u.1 = [true, true, false])
    let b := readB f (if two then u.2 else w.2)
    match readL f b.2 with
    | some (p, l) => some (p, ⟨(if c.1 then 0 else 1) + (if two then 2 else 0), w.1, b.1⟩ :: l)
    | none => none

theorem readL_spec : ∀ (f : Nat) (s : Side) (p : Bool) (l : List Dg), readL f s = some (p, l) →
    den s = tp (base p) l
  | 0, _, _, _, h => by cases h
  | f + 1, s, p, l, h => by
    unfold readL at h
    split at h
    · rename_i hb; cases h; exact den_allBlank s hb
    · simp only at h
      split at h
      · rename_i hb
        cases h
        rw [den_pop s, hb.1, den_allBlank _ hb.2]; rfl
      · split at h
        · rename_i p' l' e
          cases h
          have ih := readL_spec f _ _ _ e
          rw [den_pop s, readW_spec f (pop s).2, tp, ← ih, ← readB_spec]
          by_cases ht : (peel 3 (readW f (pop s).2).2).1 = [true, true, false]
          · have h3 := peel_spec 3 (readW f (pop s).2).2
            rw [ht] at h3
            simp only [ht, decide_true, ite_true]
            rw [h3]
            cases (pop s).1 <;> rfl
          · simp only [ht, decide_false, Bool.false_eq_true, ite_false]
            cases (pop s).1 <;> rfl
        · cases h

/-- The words folded into runs. -/
def ws : List (List Bool) := [[false, true, false], [true, false, false], [false, false, true]]

/-- The cells `011011` on the left of the head in the sweep from the left end. -/
abbrev W6 : List Bool := [true, true, false, true, true, false]

/-- The sweep from the left end passes an even number of copies at once (`win_two`). -/
def sweepJ (c : RCfg St) : Option (RCfg St × Nat) :=
  match c.st, c.r with
  | .C, (w, n) :: r =>
    let p := peel 6 c.l
    if p.1 = W6 ∧ w = W3 ∧ 2 ≤ n then some (⟨pushCells W6 (rconsM W3 (2 * (n / 2)) p.2), rcons W3 (n % 2) r, .C⟩, 0)
    else none
  | _, _ => none

theorem sweepJ_ok : JumpOK trans sweepJ := by
  intro c c' m h
  obtain ⟨l, r, q⟩ := c
  unfold sweepJ at h
  simp only at h
  split at h
  · rename_i w n r'
    split at h
    · rename_i hc
      obtain ⟨h1, h2, _⟩ := hc
      cases h
      subst h2
      apply reach_ge
      have e := peel_spec 6 l
      rw [h1] at e
      have key := win_two (n / 2) 0 (den (peel 6 l).2) (rep (n % 2) W3 (den r'))
      rw [← rep_add, show 2 * (n / 2) + n % 2 = n by omega, Nat.zero_add] at key
      unfold RCfg.toCfg
      simp only [den_cons, den_pushCells, den_rconsM, den_rcons]
      rw [e]
      exact key
    · cases h
  · cases h

/-- On from `c` to the next visit of the right end, read back as a list. -/
def slow (f : Nat) : Nat → RCfg St → Option V
  | 0, _ => none
  | n + 1, c =>
    match move trans ws sweepJ c with
    | none => none
    | some (c', _) =>
      if c'.st = .F ∧ allBlank c'.r = true then
        let b := readB f c'.l
        match b.1, readL f b.2 with
        | x + 1, some (p, l) => some ⟨p, x, l⟩
        | _, _ => slow f n c'
      else slow f n c'

theorem slow_spec (f : Nat) : ∀ (n : Nat) (c : RCfg St) (d : V), slow f n c = some d →
    ReachGe trans c.toCfg d.cfg 0
  | 0, _, _, h => by cases h
  | n + 1, c, d, h => by
    unfold slow at h
    split at h
    · cases h
    · rename_i c' m e
      have h1 := (move_some trans ws sweepJ_ok e).mono trans (Nat.zero_le _)
      split at h
      · rename_i hc
        simp only at h
        split at h
        · rename_i x p l hx hl
          cases h
          have e1 := readB_spec f c'.l
          rw [hx, readL_spec f _ _ _ hl] at e1
          obtain ⟨l', r', q'⟩ := c'
          have e2 := hc.1
          simp only at e2 e1 hc
          subst e2
          have : (⟨l', r', .F⟩ : RCfg St).toCfg = V.cfg ⟨p, x, l⟩ := by
            unfold RCfg.toCfg V.cfg RE
            simp only
            rw [e1, den_allBlank r' hc.2]
          rw [← this]; exact h1
        · exact h1.trans trans (slow_spec f n c' d h)
      · exact h1.trans trans (slow_spec f n c' d h)

/-- One trip. -/
def one (f : Nat) (c : V) : Option V :=
  orL (quick c) fun _ => slow f f ⟨(W3, c.x + 1) :: side c.p c.l, [], .F⟩

theorem one_spec {f : Nat} {c d : V} (h : one f c = some d) : ReachGe trans c.cfg d.cfg 0 := by
  rcases orL_cases h with h | h
  · exact quick_spec h
  · have := slow_spec f f _ _ h
    unfold RCfg.toCfg at this
    simp only [den_cons, den_side] at this
    exact this

/-! ## The run -/

/-- `n` rounds; the steps counted. -/
def go (f : Nat) : Nat → V → Nat → Nat
  | 0, _, a => a
  | n + 1, c, a =>
    let j := jump c
    match one f j.1 with
    | none => a + j.2
    | some d => go f n d (a + j.2)

theorem go_spec (f : Nat) {c₀ : Config} : ∀ (n : Nat) (c : V) (a : Nat), ReachGe trans c₀ c.cfg a →
    ∃ d, ReachGe trans c₀ d (go f n c a)
  | 0, c, _, h => ⟨c.cfg, h⟩
  | n + 1, c, a, h => by
    have h1 := h.trans trans (jump_spec c)
    unfold go
    simp only
    split
    · exact ⟨_, h1⟩
    · rename_i d e
      exact go_spec f n d _ (h1.trans trans (one_spec e))

/-- The steps that `n` rounds from blank tape in state `q` surely take; `f` bounds the work of one slow trip. -/
def count (f : Nat) (q : St) (n : Nat) : Nat :=
  match slow f f ⟨[], [], q⟩ with
  | none => 0
  | some c => go f n c 0

theorem count_sound (f : Nat) (q : St) (n : Nat) {N : Nat} (H : N ≤ count f q n) :
    ∃ c, steps N (blankCfg q) = some c := by
  unfold count at H
  split at H
  · obtain rfl : N = 0 := Nat.le_zero.mp H; exact ⟨_, rfl⟩
  · rename_i c e
    obtain ⟨d, h⟩ := go_spec f n c 0 (slow_spec f f _ _ e)
    exact (h.mono trans H).runs trans

/-! ## The other two holdouts with this table -/

/-- A renamed table makes the same steps. -/
theorem steps_rename {δ' : St → Bool → Option (Bool × Dir × St)} (g : St → St)
    (hδ : ∀ q b, δ' (g q) b = (trans q b).map (fun t => (t.1, t.2.1, g t.2.2))) (n : Nat) :
    ∀ c : Config, TM.steps δ' n (renameCfg g c) = (steps n c).map (renameCfg g) := by
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
    intro c
    simp only [TM.steps, step_renameCfg trans δ' g hδ c]
    cases TM.step trans c with
    | none => rfl
    | some d => exact ih d

/-- The table of 1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF. -/
def sib1 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .R, .D)
  | .B, false => some (false, .L, .C)
  | .B, true => some (false, .L, .F)
  | .C, false => some (true, .R, .D)
  | .C, true => some (true, .L, .B)
  | .D, false => some (false, .R, .E)
  | .D, true => none
  | .E, false => some (true, .R, .A)
  | .E, true => some (false, .L, .C)
  | .F, false => some (false, .L, .A)
  | .F, true => some (true, .L, .F)

/-- Its state for each state of `trans`: it starts in `B`. -/
def ren1 : St → St
  | .A => .E | .B => .A | .C => .B | .D => .C | .E => .F | .F => .D

/-- The table of 1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF. -/
def sib2 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .L, .E)
  | .B, false => some (false, .R, .C)
  | .B, true => none
  | .C, false => some (true, .R, .D)
  | .C, true => some (false, .L, .A)
  | .D, false => some (true, .R, .E)
  | .D, true => some (false, .R, .B)
  | .E, false => some (false, .L, .A)
  | .E, true => some (false, .L, .F)
  | .F, false => some (false, .L, .D)
  | .F, true => some (true, .L, .F)

/-- Its state for each state of `trans`: it starts in `D`. -/
def ren2 : St → St
  | .A => .C | .B => .D | .C => .E | .D => .A | .E => .F | .F => .B

/-- 1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF. -/
theorem count_sound1 (f n : Nat) {N : Nat} (H : N ≤ count f .B n) :
    ∃ c, TM.steps sib1 N (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := count_sound f .B n H
  have h := steps_rename (δ' := sib1) ren1 (by intro q b; cases q <;> cases b <;> rfl) N (blankCfg .B)
  rw [hc] at h; exact ⟨_, h⟩

/-- 1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF. -/
theorem count_sound2 (f n : Nat) {N : Nat} (H : N ≤ count f .D n) :
    ∃ c, TM.steps sib2 N (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := count_sound f .D n H
  have h := steps_rename (δ' := sib2) ren2 (by intro q b; cases q <;> cases b <;> rfl) N (blankCfg .D)
  rw [hc] at h; exact ⟨_, h⟩

end H18251
