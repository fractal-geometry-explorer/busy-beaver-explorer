import End

/-! # The turnaround at the right end: the last pass and the refill

From `tripEnd` (nothing after the last entry) the next pass does not come back. The head crosses the entries as
before; at the last entry `a^(2r+2)` it stays at the right end (`last_head`), with that entry as the seed
`0 (110)^(2r+1) 11` of the new counter. The refill then eats the entry before, `1110 (110)^(2p+3)` as it now
reads: each step moves one `110` out of it and adds four to the counter (`refill3o`, iterated in `refill_loop`),
and the last `110` goes with the `1110` (`refill_tail`). The head ends at a boundary `1 1` in state B with the
counter, `(001)^(2r+8p+13)`, as the only entry on its right (`turnaround`). No sizes are compared.

The one-block runs are in `TripRules2.lean`. -/

namespace H29687

open TM

/-- The refill shape: `Lft 0 (110)^j 1 1 C>` at the blank right end. -/
def RS (j : Nat) (Lft : Tape) : Config :=
  ⟨cons true (cons true (rep j [false, true, true] (cons false Lft))), blank, .C⟩

theorem c_odd (m : Nat) (Y : Tape) :
    rep (2 * m + 1) [false, true, true] Y = rep m [false, true, true, false, true, true] (cons false (cons true (cons true Y))) := by
  rw [rep_add, rep_double_word]; rfl

theorem rot01 (m : Nat) (Y : Tape) :
    cons false (cons true (rep m [true, false, true, true, false, true] (cons true Y))) =
      rep m [false, true, true, false, true, true] (cons false (cons true (cons true Y))) :=
  rep_rotate m [false, true] [true, false, true, true, false, true] [false, true, true, false, true, true] rfl (cons true Y)

theorem c6_comm (m : Nat) (Z : Tape) :
    rep m [false, true, true, false, true, true] (cons false (cons true (cons true (cons false (cons true (cons true Z)))))) =
      cons false (cons true (cons true (cons false (cons true (cons true (rep m [false, true, true, false, true, true] Z)))))) :=
  rep_app_comm m [false, true, true, false, true, true] Z

theorem a6_comm (m : Nat) (Z : Tape) :
    rep m [false, false, true, false, false, true] (cons false (cons false (cons true (cons false (cons false (cons true Z)))))) =
      cons false (cons false (cons true (cons false (cons false (cons true (rep m [false, false, true, false, false, true] Z)))))) :=
  rep_app_comm m [false, false, true, false, false, true] Z

theorem c3_rot (m : Nat) (Y : Tape) :
    cons false (cons true (cons true (rep m [false, true, true, false, true, true] Y))) =
      rep m [false, true, true, false, true, true] (cons false (cons true (cons true Y))) :=
  rep_rotate m [false, true, true] [false, true, true, false, true, true] [false, true, true, false, true, true] rfl Y

/-- One refill step: the entry loses one `110`, the counter gains four. -/
theorem refill_step (m : Nat) (L : Tape) :
    steps (36 * m + 79) (RS (2 * m + 1) (app [false, true, true] (app [false, true, true] L))) =
      some (RS (2 * (m + 2) + 1) (app [false, true, true] L)) := by
  have h := refill3o m L
  unfold RS
  rw [c_odd, c_odd]
  refine h.trans ?_
  rw [rot01, c6_comm]
  rfl

/-- The refill of a whole entry but its last `110`. -/
theorem refill_loop : ∀ (k m : Nat) (L : Tape),
    ∃ n, steps n (RS (2 * m + 1) (rep (k + 1) [false, true, true] L)) =
      some (RS (2 * (m + 2 * k) + 1) (app [false, true, true] L))
  | 0, m, L => ⟨0, rfl⟩
  | k + 1, m, L => by
    have h1 := refill_step m (rep k [false, true, true] L)
    obtain ⟨n2, h2⟩ := refill_loop k (m + 2) L
    have e : m + 2 * (k + 1) = m + 2 + 2 * k := by omega
    rw [e]
    exact ⟨_, steps_seq trans h1 h2⟩

/-- The end of the refill: at the boundary, the counter is the only entry on the right. -/
theorem refill_end (m : Nat) (L : Tape) :
    steps (30 * m + 60) (RS (2 * m + 1) (app [false, true, true] (app [false, true, true, true] (app [false, true, true] L)))) =
      some ⟨cons true (cons true (cons true (cons false (cons true (cons true L))))),
        cons false (cons true (rep (2 * m + 5) [false, false, true] blank)), .B⟩ := by
  have h := refill_tail m L
  unfold RS
  rw [c_odd]
  refine h.trans ?_
  rw [show 2 * m + 5 = 3 + (2 * m + 2) by omega, rep_add, show 2 * m + 2 = 2 * (m + 1) by omega, rep_double_word]
  simp only [r0, rep_succ, app_cons, app_nil, List.cons_append, List.nil_append]
  rw [a6_comm]
  rfl

theorem gE_refill (p : Nat) (X : Tape) :
    app [false, true, true, false, true, true, false, true] (gE p X) =
      rep (2 * p + 3) [false, true, true] (app [false, true, true, true] (app [false, true, true] (cons false (cons true X)))) := by
  show cons false (cons true (cons true (cons false (cons true (cons true (cons false (cons true (rep p _ (cons true _))))))))) = _
  rw [rot01, show 2 * p + 3 = 2 + (2 * p + 1) by omega, rep_add, c_odd]
  rfl

/-- **The turnaround**: from the last entry with nothing after it, with the entry `p` before it on the left, to
the boundary with the new counter `(001)^(2r+8p+13)` as the only entry on the right. -/
theorem turnaround (p r : Nat) (X : Tape) :
    ∃ n, 0 < n ∧ steps n ⟨gE p X, UR (rep (r + 1) [false, false, true, false, false, true] blank), .D⟩ =
      some ⟨cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true X))))))),
        cons false (cons true (rep (2 * r + 8 * p + 13) [false, false, true] blank)), .B⟩ := by
  have h1 := last_head r (gE p X)
  have e1 : steps (6 * r + 14) ⟨gE p X, UR (rep (r + 1) [false, false, true, false, false, true] blank), .D⟩ =
      some (RS (2 * r + 1) (rep (2 * p + 2 + 1) [false, true, true]
        (app [false, true, true, true] (app [false, true, true] (cons false (cons true X)))))) := by
    refine h1.trans ?_
    unfold RS
    rw [c_odd, ← gE_refill, c3_rot]
    rfl
  obtain ⟨n2, h2⟩ := refill_loop (2 * p + 2) r (app [false, true, true, true] (app [false, true, true] (cons false (cons true X))))
  have h3 := refill_end (r + 2 * (2 * p + 2)) (cons false (cons true X))
  refine ⟨_, ?_, steps_seq trans (steps_seq trans e1 h2) (h3.trans ?_)⟩
  · omega
  · rw [show 2 * (r + 2 * (2 * p + 2)) + 5 = 2 * r + 8 * p + 13 by omega]

/-- The pass right from `tripEnd`: every entry but the last is crossed. -/
theorem end_pass (y q r : Nat) (ts : List Nat) (L : Tape) :
    ∃ n, steps n (tripEnd y q r ts L) = some ⟨sqr gE ts (gE q (front y L)),
      UR (rep (r + 1) [false, false, true, false, false, true] blank), .D⟩ := by
  obtain ⟨n1, h1⟩ : ∃ n, steps n (tripEnd y q r ts L) = some ⟨gE q (front y L),
      UR (sq fE ts (rep (r + 1) [false, false, true, false, false, true] blank)), .D⟩ :=
    ⟨18 * q + 18 * y + 41, by
      simp only [tripEnd, fE, gE, front, UR, app_cons, app_nil]
      exact trip_start q y L _⟩
  obtain ⟨n2, h2⟩ := seqRU fE gE UR .D entry_block ts (gE q (front y L))
    (rep (r + 1) [false, false, true, false, false, true] blank)
  exact ⟨_, steps_seq trans h1 h2⟩

theorem sqr_snoc (init : List Nat) (p : Nat) (Z : Tape) : sqr gE (init ++ [p]) Z = gE p (sqr gE init Z) := by
  simp [sqr, List.foldl_append]

/-- **From `tripEnd` to the next boundary**: the pass right and the turnaround, for a list of any length. `p` is
the entry before the last one. -/
theorem full_turn (y q r p : Nat) (init : List Nat) (L : Tape) :
    ∃ n, 0 < n ∧ steps n (tripEnd y q r (init ++ [p]) L) =
      some ⟨app [true, true, true, false, true, true, false, true] (sqr gE init (gE q (front y L))),
        cons false (cons true (rep (2 * r + 8 * p + 13) [false, false, true] blank)), .B⟩ := by
  obtain ⟨n1, h1⟩ := end_pass y q r (init ++ [p]) L
  rw [sqr_snoc] at h1
  obtain ⟨n2, p2, h2⟩ := turnaround p r (sqr gE init (gE q (front y L)))
  exact ⟨n1 + n2, by omega, steps_seq trans h1 h2⟩

end H29687
