import ListProg

/-!
# The list program with a step count

`popT`, `outT`, `nextT` are `pop`, `out`, `next` of `ListProg.lean` with one more number, which counts the steps the
machine makes meanwhile: 5 for a cell crossed on the way back, 16 for two cells taken off a run in an even place, and so
on, taken from the lemmas of `ListProg.lean`.  `nextT_sound` proves that the count is exact, for every stack and every
list.  `farT n p t` makes `n` steps of the list program and gives up at the last stop (first block 4, no other blocks);
`no_halt_of_farT` turns its answer `t` into a statement about the machine: no halt within the first `t` steps.
`ListFar.lean` evaluates it with compiled code.
-/

namespace H174142

open TM

abbrev Stop := List Nat × Nat × List Nat

/-- `x` reaches `y` in exactly `n` steps. -/
def In (n : Nat) (x y : Config) : Prop := steps n x = some y

theorem In.trans {a b : Nat} {x y z : Config} (h : In a x y) (h' : In b y z) : In (a + b) x z :=
  steps_seq H174142.trans h h'

theorem In.cast {a b : Nat} {x y : Config} (h : In a x y) (e : a = b) : In b x y := e ▸ h

/-! ## The way back -/

/-- `pop` with the step count `t`. -/
def popT (c : Nat) (n : Nat) (xs : List Nat) (t : Nat) : List Nat → Stop × Nat
  | [] => (([1], n + c + 1, xs), t + 5 * c + 6)
  | [d] => if d % 2 = 0 then (([1], n + c + d + 1, xs), t + 5 * c + 8 * d + 6)
      else (([1], 3, (n + c + d - 1) :: xs), t + 5 * c + 8 * (d - 1) + 9)
  | d :: e :: s => if d % 2 = 0 then (((e + 1) :: s, n + c + d + 1, xs), t + 5 * c + 8 * d + 6)
      else popT e 2 ((n + c + d - 1) :: xs) (t + 5 * c + 8 * (d - 1) + 3) s

theorem k_evenT (c d e : Nat) (s : List Nat) (n : Nat) (xs : List Nat) (h : d % 2 = 0) :
    In (5 * c + 8 * d + 6) (K c (d :: e :: s) n xs) (conf ((e + 1) :: s) (n + c + d + 1) xs) := by
  obtain ⟨j, rfl⟩ : ∃ j, d = 0 + 2 * j := ⟨d / 2, by omega⟩
  have h1 := steps_seq H174142.trans (k_cross c ((0 + 2 * j) :: e :: s) n xs) (k_twos j 0 (e :: s) xs (n + c))
  have h2 := steps_seq H174142.trans h1 (k_stop e s (n + c + 2 * j) xs)
  have e1 : n + c + (0 + 2 * j) + 1 = n + c + 2 * j + 1 := by omega
  rw [e1]
  exact In.cast h2 (by omega)

theorem k_nextT (c d e : Nat) (s : List Nat) (n : Nat) (xs : List Nat) (h : d % 2 ≠ 0) :
    In (5 * c + 8 * (d - 1) + 3) (K c (d :: e :: s) n xs) (K e s 2 ((n + c + d - 1) :: xs)) := by
  obtain ⟨j, rfl⟩ : ∃ j, d = 1 + 2 * j := ⟨d / 2, by omega⟩
  have h1 := steps_seq H174142.trans (k_cross c ((1 + 2 * j) :: e :: s) n xs) (k_twos j 1 (e :: s) xs (n + c))
  have h2 := steps_seq H174142.trans h1 (k_odd e s (n + c + 2 * j) xs)
  have e1 : n + c + (1 + 2 * j) - 1 = n + c + 2 * j := by omega
  rw [e1]
  exact In.cast h2 (by omega)

theorem k_nilT (c n : Nat) (xs : List Nat) : In (5 * c + 6) (K c [] n xs) (conf [1] (n + c + 1) xs) := by
  have h := k_evenT c 0 0 [] n xs rfl
  have e : K c [0, 0] n xs = K c [] n xs := (k_pad c [0] n xs).trans (k_pad c [] n xs)
  rw [e] at h
  exact h

/-- What a function with a step count has to satisfy: its answer is `v`, and it added exactly the steps used. -/
def Good (x : Config) (t : Nat) (v : Stop) (r : Stop × Nat) : Prop := r.1 = v ∧ ∃ k, r.2 = t + k ∧ In k x (cf v)

theorem Good.pre {x y : Config} {a t t' : Nat} {v : Stop} {r : Stop × Nat} (h : In a x y) (hr : Good y t' v r)
    (e : t' = t + a) : Good x t v r := by
  obtain ⟨h1, k, h2, h3⟩ := hr
  exact ⟨h1, a + k, by omega, h.trans h3⟩

theorem popT_sound (c n : Nat) (xs s : List Nat) : ∀ t, Good (K c s n xs) t (pop c n xs s) (popT c n xs t s) := by
  induction c, n, xs, s using pop.induct with
  | case1 c n xs => intro t; exact ⟨rfl, 5 * c + 6, by simp only [popT]; omega, k_nilT c n xs⟩
  | case2 c n xs d h =>
    intro t
    have h1 := k_evenT c d 0 [] n xs h
    rw [show K c [d, 0] n xs = K c [d] n xs from k_pad c [d] n xs] at h1
    rw [pop, popT, ite_eq_left h, ite_eq_left h]
    exact ⟨rfl, _, by simp only; omega, h1⟩
  | case3 c n xs d h =>
    intro t
    have h1 := k_nextT c d 0 [] n xs h
    rw [show K c [d, 0] n xs = K c [d] n xs from k_pad c [d] n xs] at h1
    rw [pop, popT, ite_eq_right h, ite_eq_right h]
    exact ⟨rfl, _, by simp only; omega, h1.trans (k_nilT 0 2 _)⟩
  | case4 c n xs d e s h =>
    intro t
    rw [pop, popT, ite_eq_left h, ite_eq_left h]
    exact ⟨rfl, _, by simp only; omega, k_evenT c d e s n xs h⟩
  | case5 c n xs d e s h ih =>
    intro t
    rw [pop, popT, ite_eq_right h, ite_eq_right h]
    exact (ih _).pre (k_nextT c d e s n xs h) (by omega)

/-! ## The way out -/

def backT (s : List Nat) (a : Nat) (xs : List Nat) (t : Nat) : Stop × Nat :=
  popT (hd s) (hd xs + a) xs.tail t s.tail

/-- `out` with the step count `t`. -/
def outT (s : List Nat) (t : Nat) : List Nat → Stop × Nat
  | [] => backT s 1 [] (t + 2)
  | [x] => if x % 2 = 0 then backT (ones (x / 2) s) 1 [] (t + x + 2)
      else backT (2 :: ones (x / 2) s) 1 [] (t + x + 10)
  | x :: y :: xs =>
    if x % 2 = 0 then backT (ones (x / 2) s) 1 (y :: xs) (t + x + 2)
    else outT ((y + 2) :: ones (x / 2) s) (t + x + y + 8) xs

theorem d_evenT (x : Nat) (s xs : List Nat) (t : Nat) (h : x % 2 = 0) :
    Good (D 1 s (x :: xs)) t (back (ones (x / 2) s) 1 xs) (backT (ones (x / 2) s) 1 xs (t + x + 2)) := by
  have h1 := d_pairs (x / 2) 0 xs s
  rw [show 0 + 2 * (x / 2) = x by omega] at h1
  exact (popT_sound _ _ _ _ _).pre (steps_seq H174142.trans h1 (d_turn _ xs)) (by omega)

theorem d_oddT (x y : Nat) (s xs : List Nat) (h : x % 2 ≠ 0) :
    In (x + y + 8) (D 1 s (x :: y :: xs)) (D 1 ((y + 2) :: ones (x / 2) s) xs) := by
  have h1 := d_pairs (x / 2) 1 (y :: xs) s
  rw [show 1 + 2 * (x / 2) = x by omega] at h1
  exact In.cast (steps_seq H174142.trans (steps_seq H174142.trans h1 (d_one 0 _ (y :: xs))) (c_block 2 y _ xs))
    (by omega)

theorem outT_sound (s xs : List Nat) : ∀ t, Good (D 1 s xs) t (out s xs) (outT s t xs) := by
  have hn : ∀ s t, Good (D 1 s []) t (back s 1 []) (backT s 1 [] (t + 2)) := by
    intro s t; rw [d_nil]; exact d_evenT 0 s [] t rfl
  induction s, xs using out.induct with
  | case1 s => exact hn s
  | case2 s x h => intro t; rw [out, outT, ite_eq_left h, ite_eq_left h]; exact d_evenT x s [] t h
  | case3 s x h =>
    intro t
    have h1 := d_oddT x 0 s [] h
    have e : D 1 s [x, 0] = D 1 s [x] := by
      simp only [D, T, hd, List.tail, S, rep_zero, cons_false_blank]
    rw [e] at h1
    rw [out, outT, ite_eq_right h, ite_eq_right h]
    exact (hn _ (t + (x + 0 + 8))).pre h1 rfl
  | case4 s x y xs h => intro t; rw [out, outT, ite_eq_left h, ite_eq_left h]; exact d_evenT x s (y :: xs) t h
  | case5 s x y xs h ih =>
    intro t; rw [out, outT, ite_eq_right h, ite_eq_right h]; exact (ih _).pre (d_oddT x y s xs h) (by omega)

/-! ## The list program -/

/-- `next` with the step count `t`. -/
def nextT (p : Stop) (t : Nat) : Stop × Nat :=
  if p.2.1 = 3 then backT p.1 4 p.2.2 (t + 9) else outT (0 :: 0 :: 1 :: p.1) (t + 5) ((p.2.1 - 4) :: p.2.2)

/-- **The count is exact**, for every stack, every first block from 3 on and every list of other blocks. -/
theorem nextT_sound (p : Stop) (t : Nat) (h : 3 ≤ p.2.1) : Good (cf p) t (next p) (nextT p t) := by
  obtain ⟨st, m, xs⟩ := p
  by_cases h3 : m = 3
  · subst h3
    exact (popT_sound _ _ _ _ _).pre (conf_three st xs) rfl
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 4 := ⟨m - 4, by simp at h; omega⟩
    have h1 := (outT_sound (0 :: 0 :: 1 :: st) (j :: xs) (t + 5)).pre (conf_four j st xs) rfl
    simpa [next, nextT, cf] using h1

/-- `n` steps of the list program, from the step count `t`; `none` if the last stop is met. -/
def farT : Nat → Stop → Nat → Option Nat
  | 0, _, t => some t
  | n + 1, p, t =>
    if p.2.1 = 4 ∧ p.2.2 = [] then none else
      match nextT p t with
      | (q, u) => farT n q u

theorem farT_run (n : Nat) : ∀ (p : Stop) (t u : Nat), Ok p → steps t init = some (cf p) → farT n p t = some u →
    ∃ q, steps u init = some (cf q) := by
  induction n with
  | zero => intro p t u _ hs h; simp only [farT, Option.some.injEq] at h; exact ⟨p, h ▸ hs⟩
  | succ n ih =>
    intro p t u hok hs h
    rw [farT] at h
    by_cases he : p.2.1 = 4 ∧ p.2.2 = []
    · rw [ite_eq_left he] at h; cases h
    · rw [ite_eq_right he] at h
      replace h : farT n (nextT p t).1 (nextT p t).2 = some u := h
      obtain ⟨h1, k, h2, h3⟩ := nextT_sound p t hok.1
      rw [h1, h2] at h
      exact ih _ _ u (next_ok p hok he) (steps_seq H174142.trans hs h3) h

/-- Does the list program go on for `n` stops, and are at least `b` steps made by then? -/
def far (n b : Nat) : Bool :=
  match farT n ([1], 3, []) 20 with
  | some u => Nat.ble b u
  | none => false

/-- If `far n b` is true, the machine does not halt within the first `b` steps from blank tape. -/
theorem no_halt_of_far {n b : Nat} (h : far n b = true) : ∃ c, steps b init = some c := by
  unfold far at h
  split at h
  · next u hu =>
    obtain ⟨q, hq⟩ := farT_run n _ _ u ⟨Nat.le_refl 3, fun _ hx => by cases hx⟩ start hu
    obtain ⟨d, rfl⟩ : ∃ d, u = b + d := ⟨u - b, by have := Nat.le_of_ble_eq_true h; omega⟩
    exact steps_le H174142.trans hq
  · cases h

/-- No halt in the first 20,000 steps, by the kernel alone (a check of the definitions). -/
theorem runs_kernel : ∃ c, steps 20000 init = some c := no_halt_of_far (n := 1000) (by decide +kernel)

end H174142
