import Map

/-!
# The map GA with a count of the machine's steps

`At N c c'` says that `c` reaches `c'` in at least `N` steps.  `v_big` costs at least twice the length of the block next
to the head, so taking down a block of `K` ones two at a time, `j` times, costs at least `j * K` steps (`loop_at`):
that is the square of the block length, and nearly all the time of the machine goes there.  `go n gs bs s` makes `n`
applications of `GA` from `v gs bs` and adds up `(j / 2^16) * (K / 2^16)` over the blocks taken down, which keeps the
sum below 2^63 for the compiled run; it answers 0 if the orbit halts.  `no_halt_of_go` turns its answer `s + 1` into
a statement about the machine: no halt within the first `2^32 * s` steps.  `FarRun.lean` evaluates it.
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace H140043

open TM

/-- `c` reaches `c'` in at least `N` steps. -/
def At (N : Nat) (c c' : Config) : Prop := ∃ n, N ≤ n ∧ steps n c = some c'

theorem Reach.at {c c' : Config} : Reach c c' → At 0 c c'
  | ⟨n, h⟩ => ⟨n + 1, Nat.zero_le _, h⟩

theorem At.trans {N M : Nat} {a b c : Config} : At N a b → At M b c → At (N + M) a c
  | ⟨n, hn, h1⟩, ⟨m, hm, h2⟩ => ⟨n + m, by omega, steps_seq H140043.trans h1 h2⟩

theorem At.le {N M : Nat} {a b : Config} (h : N ≤ M) : At M a b → At N a b
  | ⟨n, hn, h1⟩ => ⟨n, by omega, h1⟩

/-- `z_to_v` takes at least `n` steps. -/
theorem z_to_v_at (n m : Nat) (L R : Tape) :
    At n ⟨L, cons false (rep (n + 1) [true] (cons false (cons false (rep (m + 1) [true] (cons false (cons false (cons false R))))))), .A⟩
      ⟨rep (m + 2) [true] (cons false (rep (n + 2) [true] (cons false (cons true L)))), cons false R, .B⟩ := by
  have h1 := bounce n L (cons false (cons false (rep (m + 1) [true] (cons false (cons false (cons false R))))))
  have h2 : steps 3 ⟨rep n [true] (cons false (cons true L)), cons false (cons false (rep (m + 1) [true] (cons false (cons false (cons false R))))), .E⟩
      = some ⟨cons false (cons true (cons true (rep n [true] (cons false (cons true L))))), rep m [true] (cons false (cons false (cons false R))), .E⟩ := rfl
  have h3 := e_run m (cons false (cons true (cons true (rep n [true] (cons false (cons true L)))))) (cons false (cons false (cons false R)))
  have h4 : steps 2 ⟨rep m [true] (cons false (cons true (cons true (rep n [true] (cons false (cons true L)))))), cons false (cons false (cons false R)), .E⟩
      = some ⟨cons true (cons true (rep m [true] (cons false (cons true (cons true (rep n [true] (cons false (cons true L)))))))), cons false R, .B⟩ := rfl
  exact ⟨_, by omega, steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4))⟩

/-- A block of `k + 4` ones next to the head: at least twice its length. -/
theorem v_big_at (k : Nat) (t bs : List Nat) :
    At (2 * (k + 4)) (Node.cfg (.v ((k + 4) :: t) bs)) (Node.cfg (.v ((bs.headD 0 + 3) :: (k + 2) :: inc 1 t) bs.tail)) := by
  have h1 : steps 10 ⟨cons true (cons true (cons true (cons true (rep k [true] (cons false (lfin t)))))), cons false (rbl bs), .B⟩
      = some ⟨rep k [true] (cons false (lfin t)), cons false (cons false (cons false (cons true
          (rep (bs.headD 0 + 1) [true] (cons false (cons false (cons false (rbl bs.tail)))))))), .F⟩ := by
    rw [← rbl_one]; rfl
  have h2 := enterF k (lfin t) (cons false (cons false (cons true
          (rep (bs.headD 0 + 1) [true] (cons false (cons false (cons false (rbl bs.tail))))))))
  have h3 := z_to_v_at k (bs.headD 0 + 1) (lfin t) (rbl bs.tail)
  have e : cons true (lfin t) = lfin (inc 1 t) := lfin_inc 1 t
  rw [e] at h3
  exact At.le (by omega) (At.trans (N := 10 + (k + 1)) ⟨_, Nat.le_refl _, steps_seq trans h1 h2⟩ h3)

theorem round_at (k : Nat) (t bs : List Nat) (hb : bs.headD 0 = 0) :
    At (2 * (k + 4)) (Node.cfg (.v ((k + 4) :: t) bs)) (Node.cfg (.v ((k + 2) :: inc 1 t) (0 :: inc 1 bs.tail))) := by
  have h1 := v_big_at k t bs
  rw [hb] at h1
  exact h1.trans (v_three ((k + 2) :: inc 1 t) bs.tail).at

theorem mul_step (j k : Nat) :
    (j + 1 + 1) * (k + 2 + 2 * (j + 1 + 1)) ≤ 2 * (k + 2 * (j + 1) + 4) + (j + 1) * (k + 2 + 2 * (j + 1)) := by
  have h1 : (j + 1 + 1) * (k + 2 + 2 * (j + 1 + 1)) = (j + 1) * (k + 2 + 2 * (j + 1)) + 2 * (j + 1) + (k + 2 + 2 * (j + 1 + 1)) := by
    rw [Nat.succ_mul (j + 1), show k + 2 + 2 * (j + 1 + 1) = k + 2 + 2 * (j + 1) + 2 by omega, Nat.mul_add (j + 1) _ 2]; omega
  omega

/-- **The transfer loop costs at least the number of rounds times the length of the block.** -/
theorem loop_at (j : Nat) : ∀ (k : Nat) (t bs : List Nat), bs.headD 0 = 0 →
    At ((j + 1) * (k + 2 + 2 * (j + 1))) (Node.cfg (.v ((k + 2 + 2 * (j + 1)) :: t) bs))
      (Node.cfg (.v ((k + 2) :: inc (j + 1) t) (0 :: inc (j + 1) bs.tail))) := by
  induction j with
  | zero => intro k t bs hb; exact At.le (by omega) (round_at k t bs hb)
  | succ j ih =>
    intro k t bs hb
    have h1 := round_at (k + 2 * (j + 1)) t bs hb
    rw [show k + 2 * (j + 1) + 2 = k + 2 + 2 * (j + 1) by omega] at h1
    have h2 := ih k (inc 1 t) (0 :: inc 1 bs.tail) rfl
    rw [inc_inc] at h2
    have e : (0 :: inc 1 bs.tail).tail = inc 1 bs.tail := rfl
    rw [e, inc_inc, Nat.add_comm 1 (j + 1)] at h2
    have h3 := At.le (mul_step j k) (h1.trans h2)
    rw [show k + 2 * (j + 1) + 4 = k + 2 + 2 * (j + 1 + 1) by omega] at h3
    exact h3

/-! ## The run -/

/-- `n` applications of `GA` from `v gs bs`; `s` counts steps in units of 2^32, rounded down; 0 if the orbit halts. -/
def go : Nat → List Nat → List Nat → Nat → Nat
  | 0, _, _, s => s + 1
  | n + 1, gs, bs, s =>
    match gs with
    | [] => 0
    | k :: t =>
      if k < 4 then
        match GA (.v (k :: t) bs) with
        | none => 0
        | some (.v g b) => go n g b s
      else if bs.headD 0 = 0 then
        go n ((2 + k % 2) :: inc (k / 2 - 1) t) (0 :: inc (k / 2 - 1) bs.tail)
          (s + ((k / 2 - 1) >>> 16) * (k >>> 16))
      else go n ((bs.headD 0 + 3) :: (k - 2) :: inc 1 t) bs.tail s

/-- The statement about a run from `v gs bs`: if the answer is not 0, the machine makes `2^32` steps for every unit. -/
theorem go_at (n : Nat) : ∀ (gs bs : List Nat) (s r : Nat), go n gs bs s = r + 1 →
    s ≤ r ∧ ∃ x : Node, At (2 ^ 32 * (r - s)) (Node.cfg (.v gs bs)) x.cfg := by
  induction n with
  | zero =>
    intro gs bs s r h
    simp only [go] at h
    exact ⟨by omega, .v gs bs, 0, by rw [show r - s = 0 by omega]; omega, rfl⟩
  | succ n ih =>
    intro gs bs s r h
    match gs, h with
    | [], h => simp [go] at h
    | k :: t, h =>
      rw [go] at h
      by_cases h4 : k < 4
      · rw [if_pos h4] at h
        have hs := GA_sem (.v (k :: t) bs)
        cases hg : GA (.v (k :: t) bs) with
        | none => simp [hg] at h
        | some y =>
          obtain ⟨g, b⟩ := y
          rw [hg] at h hs
          obtain ⟨h1, x, h2⟩ := ih g b s r h
          exact ⟨h1, x, At.le (by omega) ((Reach.at hs).trans h2)⟩
      · rw [if_neg h4] at h
        by_cases hb : bs.headD 0 = 0
        · rw [if_pos hb] at h
          obtain ⟨h1, x, h2⟩ := ih _ _ _ r h
          have h3 := loop_at (k / 2 - 2) (k % 2) t bs hb
          rw [show k % 2 + 2 + 2 * (k / 2 - 2 + 1) = k by omega, show k / 2 - 2 + 1 = k / 2 - 1 by omega,
            show k % 2 + 2 = 2 + k % 2 by omega] at h3
          refine ⟨by omega, x, At.le ?_ (h3.trans h2)⟩
          generalize k / 2 - 1 = j at *
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at *
          have e1 : 2 ^ 16 * (j / 2 ^ 16) ≤ j := Nat.mul_div_le j _
          have e2 : 2 ^ 16 * (k / 2 ^ 16) ≤ k := Nat.mul_div_le k _
          have e3 := Nat.mul_le_mul e1 e2
          rw [Nat.mul_mul_mul_comm] at e3
          generalize j / 2 ^ 16 * (k / 2 ^ 16) = u at *
          have e4 : r - s = u + (r - (s + u)) := by omega
          rw [e4, Nat.mul_add]
          have e5 : (2 : Nat) ^ 16 * 2 ^ 16 = 2 ^ 32 := by decide
          rw [e5] at e3
          omega
        · rw [if_neg hb] at h
          obtain ⟨h1, x, h2⟩ := ih _ _ _ r h
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
          exact ⟨h1, x, At.le (by omega) ((v_big_at m t bs).trans h2)⟩

/-- If `n` applications of `GA` from the start add up to more than `b` units, the machine does not halt within the first
`2^32 * b` steps from blank tape. -/
theorem no_halt_of_go (n b : Nat) (h : Nat.blt b (go n [1] [] 0) = true) : ∃ c, steps (2 ^ 32 * b) init = some c := by
  have h' : b < go n [1] [] 0 := Nat.blt_eq.mp h
  obtain ⟨r, hr⟩ : ∃ r, go n [1] [] 0 = r + 1 := ⟨go n [1] [] 0 - 1, by omega⟩
  obtain ⟨_, x, m, hm, hs⟩ := go_at n _ _ _ r hr
  have h1 := steps_seq trans blank_start hs
  have h2 : 2 ^ 32 * b ≤ 2 ^ 32 * (r - 0) := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨d, hd⟩ : ∃ d, 1 + m = 2 ^ 32 * b + d := ⟨1 + m - 2 ^ 32 * b, by omega⟩
  rw [hd] at h1
  exact steps_le trans h1

/-- The same for any number of steps up to that. -/
theorem no_halt_upto (N n b : Nat) (h : Nat.blt b (go n [1] [] 0) = true) (hN : N ≤ 2 ^ 32 * b) :
    ∃ c, steps N init = some c := by
  obtain ⟨c, hc⟩ := no_halt_of_go n b h
  obtain ⟨d, hd⟩ : ∃ d, 2 ^ 32 * b = N + d := ⟨2 ^ 32 * b - N, by omega⟩
  rw [hd] at hc
  exact steps_le trans hc

end H140043
