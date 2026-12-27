import HaltingRow

/-!
# A token of the wrong length heals

A token is `(01)^(3w+2) 0`.  A `long` token `(01)^(3w+3) 0` is one pair longer.  It is what the odd pieces in the runs are.

* `next_long`: a visit makes the long token a good one and the next token long; the rest is not visited.
* `wall_long`: a wall right in front of a long token is the wall `J`, so nothing is odd there.
* `heals`: a wall with one token between takes the long token in, in one visit.
* **`catches`**: a wall with any number of tokens between, of every size, comes one place nearer with each visit, until it takes the long token in.
-/

namespace H124153

open TM Piece

/-- `(01)^(3w+3) 0`. -/
def long (w : Nat) : List Bool := pw (w + 1) w6 ++ [false]

theorem long_cells (w : Nat) (R : Tape) : app (long w) R = app [false, true] (app (tk w) R) := by
  have e : ∀ w, long w = [false, true] ++ tk w := by
    intro w
    induction w with
    | zero => rfl
    | succ w ih =>
      show w6 ++ long w = _
      rw [ih]
      simp [tk, pw]
  rw [e, app_app]

/-- **One visit moves the oddness on by one place**, and the rest is not visited. -/
theorem next_long (z w : Nat) (R : Tape) : Next (app (long z) (app (tk w) R)) (app (tk (z + 1)) (app (long w) R)) := by
  apply next_of_run
  have c0 : ∀ L R : Tape, steps 32 ⟨app [true, true, false] L, app w6 R, .A⟩
      = some ⟨app [true, true, false] (app [true, false, true, false, true, false] L), R, .A⟩ := fun _ _ => rfl
  have c1 : ∀ L : Tape, steps 18 ⟨app [true, true, false] (app [true, false, true, false, true, false] L), app [false] (app (tk w) R), .A⟩
      = some (lcfg (app [true, false] (app [true, false, true, false, true, false] L)) (app (long w) R) .A) := by
    intro L; rw [long_cells, token_cells]; rfl
  refine ⟨(z + 1) * 32 + 18 + (3 * (z + 1) + 1) * 2, fun L => ?_⟩
  have h0 := cross_r trans c0 (z + 1) L (app [false] (app (tk w) R))
  have h1 := c1 (rep z [true, false, true, false, true, false] L)
  rw [← rep_succ, rep_six] at h1
  rw [rep_six] at h0
  have h2 := left_pairs (3 * (z + 1) + 1) L (app (long w) R)
  rw [long, app_pw]
  exact steps_seq trans (steps_seq trans h0 h1) h2

/-- A wall right in front of a long token is the wall `J`. -/
theorem wall_long (w : Nat) (R : Tape) : app wall (app (long w) R) = wallJ (w + 1) R := by
  rw [long, app_pw, wallJ]

theorem front_long (w : Nat) (R : Tape) : Front (app (long w) R) (wallJ w R) := by
  rw [long, app_pw, wallJ, rep_succ]
  exact (turn_take _).front

/-- **A wall takes the long token in.** -/
theorem heals (x z w : Nat) (R : Tape) : Next (app wall (app (tk x) (app (long z) (app (tk w) R)))) (app (tT [x, z + 2]) (wallJ w R)) := by
  have h := trip_walls 0 x (z + 1) (next_long z w R) (.succ (front_long w R) (.zero _))
  rw [tokens_cons x [z + 2], tokens_cons (z + 2) []]
  exact h

/-- Two tokens between the wall and the long one: after a visit there is one. -/
theorem nearer (x y z w : Nat) (R : Tape) :
    Next (app wall (app (tT [x, y]) (app (long z) (app (tk w) R)))) (app (tT [x, y + 1]) (app wall (app (tk z) (app (long w) R)))) := by
  have h := trip_walls 0 x y (next_cons y (next_long z w R)) (.succ (front_step z _) (.zero _))
  simp only [tokens_cons]
  exact h

/-- More tokens between: the wall takes two, and one comes in behind. -/
theorem nearer_far (x y a z w : Nat) (l : List Nat) (R : Tape) :
    Next (app wall (app (tT (x :: y :: (a + 1) :: l)) (app (long z) (app (tk w) R))))
      (app (tT [x, y + 1]) (app wall (app (tT (a :: (l ++ [z + 1]))) (app (long w) R)))) := by
  have g := next_tokens l (next_long z w R)
  have h := trip_walls 0 x y (next_cons y (next_cons (a + 1) g)) (.succ (front_step a _) (.zero _))
  simp only [tokens_cons, cut_tokens] at h ⊢
  exact h

/-- **The wall catches up with the long token and takes it in**: any number of tokens between, of every size, the ones from the third on not empty.
`R i` is the tape from the `i`-th token `w i` behind the long one; `n + 2` visits for `n + 2` tokens between. -/
theorem catches {w : Nat → Nat} {R : Nat → Tape} (hR : ∀ i, R i = app (tk (w i)) (R (i + 1))) :
    ∀ (n : Nat) (l : List Nat), l.length = n → (∀ a ∈ l, a ≠ 0) → ∀ (x y z i : Nat), ∃ out,
      Nexts (n + 2) (app wall (app (tT (x :: y :: l)) (app (long z) (R i)))) (app (tT out) (wallJ (w (i + n + 1)) (R (i + n + 2)))) := by
  intro n
  induction n with
  | zero =>
    intro l hl _ x y z i
    obtain rfl := List.length_eq_zero_iff.mp hl
    refine ⟨[x, y + 1] ++ [z, w i + 2], ?_⟩
    have h2 := next_tokens [x, y + 1] (heals z (w i) (w (i + 1)) (R (i + 2)))
    rw [← cut_tokens, ← hR (i + 1)] at h2
    rw [hR i]
    exact .succ (nearer x y z (w i) (R (i + 1))) (.succ h2 (.zero _))
  | succ n ih =>
    intro l hl h0 x y z i
    match l, hl, h0 with
    | 0 :: _, _, h0 => exact absurd rfl (h0 0 (List.mem_cons_self ..))
    | (a + 1) :: l, hl, h0 =>
      have hl : l.length = n := Nat.succ.inj hl
      have step := nearer_far x y a z (w i) l (R (i + 1))
      rw [← hR i] at step
      have all : ∀ b ∈ l ++ [z + 1], b ≠ 0 := by
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact h0 b (List.mem_cons_of_mem _ hb)
        · rw [List.mem_singleton.mp hb]; exact Nat.succ_ne_zero _
      match e : l ++ [z + 1] with
      | [] => exact absurd e (by simp)
      | b :: t =>
        rw [e] at step all
        have ht : t.length = n := by
          have := congrArg List.length e
          simp only [List.length_append, List.length_cons, List.length_nil] at this
          omega
        obtain ⟨out, h⟩ := ih t ht (fun c hc => all c (List.mem_cons_of_mem _ hc)) a b (w i) (i + 1)
        refine ⟨[x, y + 1] ++ out, .succ step ?_⟩
        have h := nexts_tokens [x, y + 1] h
        rw [← cut_tokens] at h
        rwa [show i + (n + 1) + 1 = i + 1 + n + 1 by omega, show i + (n + 1) + 2 = i + 1 + n + 2 by omega]

/-! ## Where long tokens come from, and where the machine halts -/

/-- What a bad meeting right in front of `G w` leaves: `010 110 110 10 (10)^(3w)`. -/
def twice (w : Nat) (R : Tape) : Tape := app wallH (rep (3 * w + 1) [true, false] R)

/-- After one visit a long token is left. -/
theorem next_twice (w : Nat) (R : Tape) : Next (twice w R) (app (tk 0) (app (tT [0]) (app (long w) R))) := by
  apply next_of_run (x := 0)
  rw [tokens_cons 0 [], long_cells, token_cells w]
  exact ⟨16, fun _ => rfl⟩

/-- **Four times `110`**: a wall and one token in front of `010 (110)^4` halt the machine in this visit, whatever is on the left and on the right. -/
theorem four_halt (x : Nat) (L R : Tape) :
    Halts trans ⟨app [true, true, false] L, app wall (app (tk x) (app ([false, true, false] ++ pw 4 [true, true, false]) R)), .A⟩ := by
  rw [app_app wall]
  refine (halts_iff_of_steps' trans (wall_right x L _)).mpr ⟨89, ?_⟩
  exact ⟨_, rfl, rfl⟩

/-- **Two more `110` in one visit**: `N0 J0` in front of a wall `010 (110)^k` leaves the token 1 and `010 (110)^(k+2)`; here `R` starts with
`(110)^k`.  So `N0 J0 U` gives `010 (110)^3`, and `N0 J0 H` would give `010 (110)^4`. -/
theorem pile (R : Tape) :
    Next (ahead 0 (wallJ 0 (app [false, true, false] R))) (app (tk 1) (app wallH R)) :=
  next_crash (Z := app [true, true, false] R) (reg_J R) (.zero _)

#print axioms pile
#print axioms next_long
#print axioms heals
#print axioms catches
#print axioms next_twice
#print axioms four_halt

end H124153
