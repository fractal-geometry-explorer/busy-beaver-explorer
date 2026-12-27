import Halt

/-!
# The whole machine as a list program

At every stop used here state A reads a 0, and the tape is written as two lists of numbers, the lengths of the runs
of 1s, with one 0 in front of every run (`S`): the *stack* `st` to the left (nearest run first), and to the right the
*first block* `m` and the *other blocks* `xs` (`conf st m xs`).  Lists are read as if they went on with 0s for ever.

One step (`next`) is one of two things.

* `m = 3`: the head goes left into the stack (`pop`).
* `m ≥ 4`: a sweep (`out`).  The head goes right, reading the blocks `m - 4, x₁, x₂, …` in two alternating ways: a block
  `x` in a D-place leaves `x / 2` runs of length 1 on the stack, a block `y` in a C-place leaves one run of length
  `y + 2`.  It turns at the first even block in a D-place (the blank tape at the end counts as the block 0) and comes
  back with the same `pop`.
* `pop` takes runs off the stack two at a time, `d` and then `e`, collecting them into blocks: while `d` is odd a
  block is finished and the way back goes on; at the first even `d` it stops, and `e` grows by 1.

`conf_next` proves this for every stack and every list.  `halts_iff`: the machine halts from blank tape if and only
if the list program, started from `[1], 3, []`, comes to the first block 4 with no other blocks.  Both ends of the tape and
every turn inside it are covered; nothing is assumed about the lengths of the blocks.

Everything here is checked by the kernel.
-/

namespace H174142

open TM

/-! ## Tapes as lists of runs -/

/-- One 0 and a run of 1s for every number of the list, then blank tape. -/
def S : List Nat → Tape
  | [] => blank
  | r :: s => cons false (rep r [true] (S s))

/-- The first number of a list, 0 if there is none. -/
def hd : List Nat → Nat
  | [] => 0
  | r :: _ => r

/-- `S s` without its first 0. -/
def T (s : List Nat) : Tape := rep (hd s) [true] (S s.tail)

theorem S_eq (s : List Nat) : S s = cons false (T s) := by
  cases s with
  | nil => exact cons_false_blank.symm
  | cons r s => rfl

/-- `x` reaches `y` in at least one step. -/
def To (x y : Config) : Prop := ∃ n, 0 < n ∧ steps n x = some y

theorem To.of {n : Nat} {x y : Config} (h : steps n x = some y) (hn : 0 < n := by omega) : To x y := ⟨n, hn, h⟩

theorem To.trans {x y z : Config} (h : To x y) (h' : To y z) : To x z := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, h'⟩ := h'
  exact ⟨a + b, by omega, steps_seq H174142.trans h h'⟩

/-! ## The way back -/

/-- The way back: C reads the first of two 0s in front of the block `n`; `c` 1s are next on the left. -/
def K (c : Nat) (s : List Nat) (n : Nat) (xs : List Nat) : Config :=
  ⟨rep c [true] (S s), cons false (cons false (rep n [true] (S xs))), .C⟩

/-- A reads a 0; the stack to the left, the blocks to the right. -/
def conf (st : List Nat) (m : Nat) (xs : List Nat) : Config := ⟨S st, S (m :: xs), .A⟩

/-- The way back as a function: `(stack, first block, other blocks)` at the next stop. -/
def pop (c : Nat) (n : Nat) (xs : List Nat) : List Nat → List Nat × Nat × List Nat
  | [] => ([1], n + c + 1, xs)
  | [d] => if d % 2 = 0 then ([1], n + c + d + 1, xs) else ([1], 3, (n + c + d - 1) :: xs)
  | d :: e :: s => if d % 2 = 0 then ((e + 1) :: s, n + c + d + 1, xs) else pop e 2 ((n + c + d - 1) :: xs) s

theorem k_cross (c : Nat) (s : List Nat) (n : Nat) (xs : List Nat) :
    steps (c * 5) (K c s n xs) = some (K 0 s (n + c) xs) := by
  have c0 : ∀ L R : Tape, steps 5 ⟨app [true] L, app [false, false] R, .C⟩ =
      some ⟨L, app [false, false] (app [true] R), .C⟩ := fun _ _ => rfl
  have h := cross_l H174142.trans c0 c (S s) (rep n [true] (S xs))
  rw [← rep_add, Nat.add_comm] at h
  exact h

theorem k_two (d : Nat) (s : List Nat) (n : Nat) (xs : List Nat) :
    steps 16 (K 0 ((d + 2) :: s) n xs) = some (K 0 (d :: s) (n + 2) xs) := by
  have h : ∀ L R : Tape, steps 16 ⟨app [false, true, true] L, app [false, false] R, .C⟩ =
      some ⟨app [false] L, app [false, false, true, true] R, .C⟩ := fun _ _ => rfl
  have h' := h (rep d [true] (S s)) (rep n [true] (S xs))
  have e : app [false, false, true, true] (rep n [true] (S xs)) =
      cons false (cons false (rep (n + 2) [true] (S xs))) := rfl
  rw [e] at h'
  exact h'

theorem k_twos (j d : Nat) (s : List Nat) (xs : List Nat) :
    ∀ n, steps (j * 16) (K 0 ((d + 2 * j) :: s) n xs) = some (K 0 (d :: s) (n + 2 * j) xs) := by
  induction j with
  | zero => intro n; rfl
  | succ j ih =>
    intro n
    have h := steps_seq H174142.trans (k_two (d + 2 * j) s n xs) (ih (n + 2))
    have e : n + 2 + 2 * j = n + 2 * (j + 1) := by omega
    rw [e] at h
    exact steps_congr H174142.trans (by omega) h

/-- An odd run `d`: the block is finished, and the next run `e` is met in the same way. -/
theorem k_odd (e : Nat) (s : List Nat) (n : Nat) (xs : List Nat) :
    steps 3 (K 0 (1 :: e :: s) n xs) = some (K e s 2 (n :: xs)) := rfl

/-- An empty run stops the way back; `A>0 1 1 0` then takes four more steps to the right. -/
theorem k_stop (e : Nat) (s : List Nat) (n : Nat) (xs : List Nat) :
    steps 6 (K 0 (0 :: e :: s) n xs) = some (conf ((e + 1) :: s) (n + 1) xs) := rfl

theorem S_pad (s : List Nat) : S (s ++ [0]) = S s := by
  induction s with
  | nil => exact cons_false_blank
  | cons r s ih => simp only [List.cons_append, S, ih]

/-- Two runs are always there, if need be of length 0. -/
theorem k_pad (c : Nat) (s : List Nat) (n : Nat) (xs : List Nat) : K c (s ++ [0]) n xs = K c s n xs := by
  simp only [K, S_pad]

/-- One round of the way back. -/
theorem k_even (c d e : Nat) (s : List Nat) (n : Nat) (xs : List Nat) (h : d % 2 = 0) :
    To (K c (d :: e :: s) n xs) (conf ((e + 1) :: s) (n + c + d + 1) xs) := by
  obtain ⟨j, rfl⟩ : ∃ j, d = 0 + 2 * j := ⟨d / 2, by omega⟩
  have h1 := steps_seq H174142.trans (k_cross c ((0 + 2 * j) :: e :: s) n xs) (k_twos j 0 (e :: s) xs (n + c))
  have h2 := steps_seq H174142.trans h1 (k_stop e s (n + c + 2 * j) xs)
  have e1 : n + c + (0 + 2 * j) + 1 = n + c + 2 * j + 1 := by omega
  rw [e1]
  exact To.of h2

theorem k_next (c d e : Nat) (s : List Nat) (n : Nat) (xs : List Nat) (h : d % 2 ≠ 0) :
    To (K c (d :: e :: s) n xs) (K e s 2 ((n + c + d - 1) :: xs)) := by
  obtain ⟨j, rfl⟩ : ∃ j, d = 1 + 2 * j := ⟨d / 2, by omega⟩
  have h1 := steps_seq H174142.trans (k_cross c ((1 + 2 * j) :: e :: s) n xs) (k_twos j 1 (e :: s) xs (n + c))
  have h2 := steps_seq H174142.trans h1 (k_odd e s (n + c + 2 * j) xs)
  have e1 : n + c + (1 + 2 * j) - 1 = n + c + 2 * j := by omega
  rw [e1]
  exact To.of h2

/-- The configuration of a triple. -/
def cf (p : List Nat × Nat × List Nat) : Config := conf p.1 p.2.1 p.2.2

theorem k_nil (c n : Nat) (xs : List Nat) : To (K c [] n xs) (conf [1] (n + c + 1) xs) := by
  have h := k_even c 0 0 [] n xs rfl
  have e : K c [0, 0] n xs = K c [] n xs := (k_pad c [0] n xs).trans (k_pad c [] n xs)
  rw [e] at h
  exact h

/-- **The way back**, for every stack. -/
theorem k_pop (c n : Nat) (xs s : List Nat) : To (K c s n xs) (cf (pop c n xs s)) := by
  induction c, n, xs, s using pop.induct with
  | case1 c n xs => exact k_nil c n xs
  | case2 c n xs d h =>
    have h1 := k_even c d 0 [] n xs h
    rw [show K c [d, 0] n xs = K c [d] n xs from k_pad c [d] n xs] at h1
    rw [pop, ite_eq_left h]; exact h1
  | case3 c n xs d h =>
    have h1 := k_next c d 0 [] n xs h
    rw [show K c [d, 0] n xs = K c [d] n xs from k_pad c [d] n xs] at h1
    rw [pop, ite_eq_right h]; exact h1.trans (k_nil 0 2 _)
  | case4 c n xs d e s h => rw [pop, ite_eq_left h]; exact k_even c d e s n xs h
  | case5 c n xs d e s h ih =>
    rw [pop, ite_eq_right h]; exact (k_next c d e s n xs h).trans ih

/-! ## The way out -/

/-- D at the first cell of the block `hd xs`, after a run of `r` 1s. -/
def D (r : Nat) (s xs : List Nat) : Config := ⟨rep r [true] (S s), T xs, .D⟩

/-- C at the first cell of the block `hd xs`, after a run of `r` 1s. -/
def C (r : Nat) (s xs : List Nat) : Config := ⟨rep r [true] (S s), T xs, .C⟩

/-- `j` runs of length 1 on top of a stack. -/
def ones : Nat → List Nat → List Nat
  | 0, s => s
  | j + 1, s => ones j (1 :: s)

theorem d_pair (r x : Nat) (s xs : List Nat) :
    steps 2 (D r s ((x + 2) :: xs)) = some (D 1 (r :: s) (x :: xs)) := rfl

theorem d_pairs (j x : Nat) (xs : List Nat) :
    ∀ s, steps (j * 2) (D 1 s ((x + 2 * j) :: xs)) = some (D 1 (ones j s) (x :: xs)) := by
  induction j with
  | zero => intro s; rfl
  | succ j ih =>
    intro s
    exact steps_congr H174142.trans (by omega)
      (steps_seq H174142.trans (d_pair 1 (x + 2 * j) s xs) (ih (1 :: s)))

theorem d_one (r : Nat) (s xs : List Nat) : steps 6 (D (r + 1) s (1 :: xs)) = some (C (r + 3) s xs) := by
  have h : steps 6 ⟨rep (r + 1) [true] (S s), app [true, false] (T xs), .D⟩ = some (C (r + 3) s xs) := rfl
  have e : D (r + 1) s (1 :: xs) = ⟨rep (r + 1) [true] (S s), app [true, false] (T xs), .D⟩ := by
    show (⟨_, rep 1 [true] (S xs), _⟩ : Config) = _
    rw [S_eq xs]; rfl
  rw [e]; exact h

theorem c_block (r y : Nat) (s xs : List Nat) :
    steps (y * 1 + 3) (C (r + 1) s (y :: xs)) = some (D 1 ((y + r) :: s) xs) := by
  have c0 : ∀ L R : Tape, steps 1 ⟨app [] L, app [true] R, .C⟩ = some ⟨app [] (app [true] L), R, .C⟩ :=
    fun _ _ => rfl
  have h := cross_r H174142.trans c0 y (rep (r + 1) [true] (S s)) (S xs)
  have h2 : steps 3 ⟨rep (y + r + 1) [true] (S s), cons false (T xs), .C⟩ = some (D 1 ((y + r) :: s) xs) := rfl
  rw [app_nil, app_nil, ← rep_add] at h
  rw [← S_eq] at h2
  exact steps_seq H174142.trans h h2

theorem d_turn (s xs : List Nat) :
    steps 2 (D 1 s (0 :: xs)) = some (K (hd s) s.tail (hd xs + 1) xs.tail) := by
  have h : steps 2 ⟨rep 1 [true] (cons false (T s)), cons false (T xs), .D⟩ =
      some (K (hd s) s.tail (hd xs + 1) xs.tail) := rfl
  simpa only [D, T, hd, List.tail, S_eq s, S_eq xs, rep_zero] using h

theorem d_nil (s : List Nat) : D 1 s [] = D 1 s [0] := by
  simp only [D, T, hd, List.tail, rep_zero, S]

/-- The way back that starts at a turn, with the stack `s` and the blocks `xs` after the turn. -/
def back (s : List Nat) (a : Nat) (xs : List Nat) : List Nat × Nat × List Nat :=
  pop (hd s) (hd xs + a) xs.tail s.tail

/-- The sweep: `out s xs` is the next stop, from D in front of the blocks `xs` with the stack `s`. -/
def out (s : List Nat) : List Nat → List Nat × Nat × List Nat
  | [] => back s 1 []
  | [x] => if x % 2 = 0 then back (ones (x / 2) s) 1 [] else back (2 :: ones (x / 2) s) 1 []
  | x :: y :: xs =>
    if x % 2 = 0 then back (ones (x / 2) s) 1 (y :: xs) else out ((y + 2) :: ones (x / 2) s) xs

theorem d_even (x : Nat) (s xs : List Nat) (h : x % 2 = 0) :
    To (D 1 s (x :: xs)) (cf (back (ones (x / 2) s) 1 xs)) := by
  have h1 := d_pairs (x / 2) 0 xs s
  rw [show 0 + 2 * (x / 2) = x by omega] at h1
  exact (To.of (steps_seq H174142.trans h1 (d_turn _ xs))).trans (k_pop _ _ _ _)

theorem d_odd (x y : Nat) (s xs : List Nat) (h : x % 2 ≠ 0) :
    To (D 1 s (x :: y :: xs)) (D 1 ((y + 2) :: ones (x / 2) s) xs) := by
  have h1 := d_pairs (x / 2) 1 (y :: xs) s
  rw [show 1 + 2 * (x / 2) = x by omega] at h1
  exact To.of (steps_seq H174142.trans (steps_seq H174142.trans h1 (d_one 0 _ (y :: xs))) (c_block 2 y _ xs))

theorem c_pad (r : Nat) (s : List Nat) : C r s [] = C r s [0] := by
  simp only [C, T, hd, List.tail, rep_zero, S]

/-- **The sweep**, for every stack and every list of blocks. -/
theorem d_out (s xs : List Nat) : To (D 1 s xs) (cf (out s xs)) := by
  have hn : ∀ s, To (D 1 s []) (cf (back s 1 [])) := by
    intro s; rw [d_nil]; exact d_even 0 s [] rfl
  induction s, xs using out.induct with
  | case1 s => exact hn s
  | case2 s x h => rw [out, ite_eq_left h]; exact d_even x s [] h
  | case3 s x h =>
    have h1 := d_odd x 0 s [] h
    have e : D 1 s [x, 0] = D 1 s [x] := by
      simp only [D, T, hd, List.tail, S, rep_zero, cons_false_blank]
    rw [e] at h1
    rw [out, ite_eq_right h]; exact h1.trans (hn _)
  | case4 s x y xs h => rw [out, ite_eq_left h]; exact d_even x s (y :: xs) h
  | case5 s x y xs h ih => rw [out, ite_eq_right h]; exact (d_odd x y s xs h).trans ih

/-! ## The list program -/

/-- One step of the list program (`m ≥ 3`). -/
def next (p : List Nat × Nat × List Nat) : List Nat × Nat × List Nat :=
  if p.2.1 = 3 then back p.1 4 p.2.2 else out (0 :: 0 :: 1 :: p.1) ((p.2.1 - 4) :: p.2.2)

theorem conf_three (st xs : List Nat) :
    steps 9 (conf st 3 xs) = some (K (hd st) st.tail (hd xs + 4) xs.tail) := by
  have h : steps 9 ⟨cons false (T st), app [false, true, true, true, false] (T xs), .A⟩ =
      some (K (hd st) st.tail (hd xs + 4) xs.tail) := rfl
  have e : conf st 3 xs = ⟨cons false (T st), app [false, true, true, true, false] (T xs), .A⟩ := by
    rw [← S_eq, conf, S, S_eq xs]; rfl
  rw [e]; exact h

theorem conf_four (m : Nat) (st xs : List Nat) :
    steps 5 (conf st (m + 4) xs) = some (D 1 (0 :: 0 :: 1 :: st) (m :: xs)) := rfl

/-- **One step of the list program is a run of the machine**, for every stack, every first block from 3 on and every
list of other blocks. -/
theorem conf_next (p : List Nat × Nat × List Nat) (h : 3 ≤ p.2.1) : To (cf p) (cf (next p)) := by
  obtain ⟨st, m, xs⟩ := p
  by_cases h3 : m = 3
  · subst h3
    exact (To.of (conf_three st xs)).trans (k_pop _ _ _ _)
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 4 := ⟨m - 4, by simp at h; omega⟩
    have h1 := (To.of (conf_four j st xs)).trans (d_out _ _)
    simpa [next, cf] using h1

/-! ## Where the list program ends -/

/-- What every stop has: a first block from 3 on, and no empty block. -/
def Ok (p : List Nat × Nat × List Nat) : Prop := 3 ≤ p.2.1 ∧ ∀ x ∈ p.2.2, 1 ≤ x

theorem pop_ok (c n : Nat) (xs s : List Nat) (hn : 2 ≤ n + c) (h1 : 1 ≤ n) (hx : ∀ x ∈ xs, 1 ≤ x)
    (h2 : 2 ≤ n ∨ 1 ≤ c) : Ok (pop c n xs s) := by
  induction c, n, xs, s using pop.induct with
  | case1 c n xs => exact ⟨by simp only [pop]; omega, hx⟩
  | case2 c n xs d h => rw [pop, ite_eq_left h]; exact ⟨by simp only; omega, hx⟩
  | case3 c n xs d h =>
    rw [pop, ite_eq_right h]
    refine ⟨Nat.le_refl 3, fun x hm => ?_⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · omega
    · exact hx x hm
  | case4 c n xs d e s h => rw [pop, ite_eq_left h]; exact ⟨by simp only; omega, hx⟩
  | case5 c n xs d e s h ih =>
    rw [pop, ite_eq_right h]
    refine ih (by omega) (by omega) (fun x hm => ?_) (Or.inl (Nat.le_refl 2))
    rcases List.mem_cons.1 hm with rfl | hm
    · omega
    · exact hx x hm

theorem back_ok (s : List Nat) (a : Nat) (xs : List Nat) (ha : 1 ≤ a) (hx : ∀ x ∈ xs, 1 ≤ x)
    (h : 2 ≤ a ∨ 1 ≤ hd s ∨ xs ≠ []) : Ok (back s a xs) := by
  have h2 : 2 ≤ a ∨ 1 ≤ hd s ∨ 1 ≤ hd xs := by
    cases xs with
    | nil => rcases h with h | h | h
             · exact Or.inl h
             · exact Or.inr (Or.inl h)
             · exact absurd rfl h
    | cons x xs => exact Or.inr (Or.inr (hx x (by simp)))
  exact pop_ok _ _ _ _ (by omega) (by omega) (fun x hm => hx x (List.mem_of_mem_tail hm)) (by omega)

theorem hd_ones (j : Nat) : ∀ s, 1 ≤ j ∨ 1 ≤ hd s → 1 ≤ hd (ones j s) := by
  induction j with
  | zero => intro s h; simpa [ones] using h
  | succ j ih => intro s _; exact ih (1 :: s) (Or.inr (Nat.le_refl 1))

theorem out_ok (s xs : List Nat) (hx : ∀ x ∈ xs, 1 ≤ x) (h : 1 ≤ hd s ∨ xs ≠ []) : Ok (out s xs) := by
  induction s, xs using out.induct with
  | case1 s => exact back_ok s 1 [] (Nat.le_refl 1) (by simp) (Or.inr (by simpa using h))
  | case2 s x h0 =>
    rw [out, ite_eq_left h0]
    have := hx x (by simp)
    exact back_ok _ 1 [] (Nat.le_refl 1) (by simp) (Or.inr (Or.inl (hd_ones _ _ (Or.inl (by omega)))))
  | case3 s x h0 =>
    rw [out, ite_eq_right h0]
    exact back_ok _ 1 [] (Nat.le_refl 1) (by simp) (Or.inr (Or.inl (by simp [hd])))
  | case4 s x y xs h0 =>
    rw [out, ite_eq_left h0]
    exact back_ok _ 1 _ (Nat.le_refl 1) (fun z hm => hx z (List.mem_cons_of_mem _ hm)) (Or.inr (Or.inr (by simp)))
  | case5 s x y xs h0 ih =>
    rw [out, ite_eq_right h0]
    exact ih (fun z hm => hx z (by simp [hm])) (Or.inl (by simp [hd]))

/-- Every stop leads to a stop, except the first block 4 with no other blocks. -/
theorem next_ok (p : List Nat × Nat × List Nat) (h : Ok p) (hne : ¬(p.2.1 = 4 ∧ p.2.2 = [])) : Ok (next p) := by
  obtain ⟨st, m, xs⟩ := p
  obtain ⟨hm, hx⟩ := h
  simp only at hm hx hne
  by_cases h3 : m = 3
  · rw [next, ite_eq_left h3]; exact back_ok _ 4 _ (by omega) hx (by omega)
  · rw [next, ite_eq_right h3]
    by_cases h4 : m = 4
    · subst h4
      have hxs : xs ≠ [] := fun e => hne ⟨rfl, e⟩
      cases xs with
      | nil => exact absurd rfl hxs
      | cons y xs =>
        show Ok (out _ (0 :: y :: xs))
        rw [out, ite_eq_left rfl]
        exact back_ok (0 :: 0 :: 1 :: st) 1 (y :: xs) (Nat.le_refl 1) hx (Or.inr (Or.inr hxs))
    · refine out_ok _ _ (fun z hz => ?_) (Or.inr (by simp))
      rcases List.mem_cons.1 hz with rfl | hz
      · simp only; omega
      · exact hx z hz

/-- With first block 4 and no other blocks the machine halts, whatever the stack is. -/
theorem last_halts (st : List Nat) : TM.Halts H174142.trans (conf st 4 []) := by
  have h1 := conf_next (st, 4, []) (by simp)
  have e : next (st, 4, []) = (2 :: st, 2, []) := by simp [next, out, back, pop, ones, hd]
  rw [e] at h1
  obtain ⟨n, _, h1⟩ := h1
  have h2 : ∃ c, steps 6 (conf (2 :: st) 2 []) = some c ∧ step c = none := ⟨_, rfl, rfl⟩
  obtain ⟨c, h2, h3⟩ := h2
  exact ⟨n + 6, c, steps_seq H174142.trans h1 h2, h3⟩

/-! ## A long list is no protection -/

theorem halts_of_next (p : List Nat × Nat × List Nat) (h : 3 ≤ p.2.1) (hh : TM.Halts H174142.trans (cf (next p))) :
    TM.Halts H174142.trans (cf p) := by
  obtain ⟨n, _, h1⟩ := conf_next p h
  obtain ⟨m, c, h2, h3⟩ := hh
  exact ⟨n + m, c, steps_seq H174142.trans h1 h2, h3⟩

theorem next_five (st : List Nat) : next (st, 5, []) = (1 :: 1 :: st, 4, []) := by
  simp [next, out, back, pop, hd, ones]

theorem next_six_two (st : List Nat) : next (st, 6, [2]) = (1 :: 1 :: st, 5, []) := by
  simp [next, out, back, pop, hd, ones]

theorem next_six_three (st xs : List Nat) : next (st, 6, 3 :: xs) = (1 :: 1 :: st, 6, xs) := by
  simp [next, out, back, pop, hd, ones]

/-- The first block 6, any number of blocks 3 and a last block 2: the machine halts, whatever the stack is.  Each step
moves one block to the stack.  So there are halting tapes with lists of every length, and no bound on the length of
the list alone can show that the machine never halts. -/
theorem threes_halt (k : Nat) : ∀ st, TM.Halts H174142.trans (cf (st, 6, List.replicate k 3 ++ [2])) := by
  induction k with
  | zero =>
    intro st
    have h4 : TM.Halts H174142.trans (cf (1 :: 1 :: 1 :: 1 :: st, 4, [])) := last_halts (1 :: 1 :: 1 :: 1 :: st)
    rw [← next_five] at h4
    have h5 := halts_of_next (1 :: 1 :: st, 5, []) (by show 3 ≤ 5; omega) h4
    rw [← next_six_two] at h5
    exact halts_of_next (st, 6, [2]) (by show 3 ≤ 6; omega) h5
  | succ k ih =>
    intro st
    have h := ih (1 :: 1 :: st)
    rw [← next_six_three] at h
    rw [List.replicate_succ, List.cons_append]
    exact halts_of_next (st, 6, 3 :: (List.replicate k 3 ++ [2])) (by show 3 ≤ 6; omega) h

/-! ## From blank tape -/

/-- The list program. -/
def run : Nat → List Nat × Nat × List Nat
  | 0 => ([1], 3, [])
  | k + 1 => next (run k)

theorem start : steps 20 init = some (cf (run 0)) := by
  have h : ∃ c, steps 20 init = some c ∧ c = cf (run 0) := by
    refine ⟨_, rfl, ?_⟩
    show (⟨_, _, _⟩ : Config) = ⟨_, _, _⟩
    congr 1
  obtain ⟨c, h, rfl⟩ := h
  exact h

/-- As long as the last stop has not been met, the run of the machine follows the list program. -/
theorem follow (k : Nat) (h : ∀ j, j < k → ¬((run j).2.1 = 4 ∧ (run j).2.2 = [])) :
    Ok (run k) ∧ ∃ n, k ≤ n ∧ steps n init = some (cf (run k)) := by
  induction k with
  | zero => exact ⟨⟨Nat.le_refl 3, by simp [run]⟩, 20, by omega, start⟩
  | succ k ih =>
    obtain ⟨hok, n, hn, hs⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨m, hm, hs'⟩ := conf_next (run k) hok.1
    exact ⟨next_ok _ hok (h k (by omega)), n + m, by omega, steps_seq H174142.trans hs hs'⟩

/-- **The machine halts from blank tape if and only if the list program comes to the first block 4 with no other
blocks.** -/
theorem halts_iff : HaltsFromBlank ↔ ∃ k, (run k).2.1 = 4 ∧ (run k).2.2 = [] := by
  constructor
  · intro hh
    refine Classical.byContradiction fun hno => ?_
    refine not_halts_of_forall H174142.trans (fun k => ?_) hh
    obtain ⟨_, n, hn, hs⟩ := follow k (fun j _ hj => hno ⟨j, hj⟩)
    obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
    exact steps_le H174142.trans hs
  · rintro ⟨k, hk⟩
    -- the first such k
    have main : ∀ k, ((run k).2.1 = 4 ∧ (run k).2.2 = []) → HaltsFromBlank := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        by_cases hj : ∃ j, j < k ∧ (run j).2.1 = 4 ∧ (run j).2.2 = []
        · obtain ⟨j, hj, hj'⟩ := hj
          exact ih j hj hj'
        · obtain ⟨_, n, _, hs⟩ := follow k (fun j hjk hj' => hj ⟨j, hjk, hj'⟩)
          obtain ⟨m, c, h1, h2⟩ := last_halts (run k).1
          have e : cf (run k) = conf (run k).1 4 [] := by rw [cf, hk.1, hk.2]
          rw [e] at hs
          exact ⟨n + m, c, steps_seq H174142.trans hs h1, h2⟩
    exact main k hk

/-- `k` steps of the list program from `p`, none of them the last one. -/
def goes : Nat → List Nat × Nat × List Nat → Bool
  | 0, _ => true
  | k + 1, p => !(p.2.1 == 4 && p.2.2.isEmpty) && goes k (next p)

theorem goes_run (n : Nat) : ∀ i, goes n (run i) = true → ∀ k, i ≤ k → k < i + n →
    ¬((run k).2.1 = 4 ∧ (run k).2.2 = []) := by
  induction n with
  | zero => intro i _ k h1 h2; omega
  | succ n ih =>
    intro i h k h1 h2 hk
    simp only [goes, Bool.and_eq_true] at h
    by_cases e : k = i
    · subst e
      have h' := h.1
      simp [hk.1, hk.2] at h'
    · exact ih (i + 1) h.2 k (by omega) (by omega) hk

/-- The first 5,000 steps of the list program do not end (kernel). -/
theorem run_goes_on (k : Nat) (h : k < 5000) : ¬((run k).2.1 = 4 ∧ (run k).2.2 = []) :=
  goes_run 5000 0 (by decide +kernel) k (Nat.zero_le k) (by omega)

end H174142
