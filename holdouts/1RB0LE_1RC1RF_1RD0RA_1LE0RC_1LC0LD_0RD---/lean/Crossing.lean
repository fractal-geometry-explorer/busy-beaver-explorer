import CoreSeps

/-!
# How the list of runs is rebuilt: whole crossings, and the start of a reorganisation

Frame of `Core.lean` (same table, renamed and mirrored; `halts_iff_core` at the end carries statements over).  At a
round start the tape is `m | x1 | ... | xk | ...` with runs `n = (01)^n` and separators `| = 00110`; a cursor that has
just entered a run of length `n` stands there in one of two modes,

    mode A:  | 1 "1" n-1            mode B:  | 1 "110" n

* `cross_run`: the cursor crosses the whole run.  `crossing md n` is (new run, next mode, rounds):

      A, n odd: 3n, B, n+1      A, n even: 3n+4, A, n+2      B, n even: 3n+4, B, n+2      B, n odd: 3n+8, A, n+3

  and every round takes one pair off the first run (the budget).
* `cross_list`: the same for a list of runs of any length, by induction.
* `end_rounds`: with no cursor, each round takes one pair off the first run and appends one unit `| 1` at the end.
* `birth_sep`, `first_even`, `first_odd`: the first run is empty; the first separator becomes a cursor, which eats the
  next run `x` and starts with the budget `2x+2` (mode B) or `2x+5` (mode A).
* `reorganisation`: all of it in one statement, from a tape without a cursor to the last run its next cursor enters.

Kernel only; step counts are existential.
-/

namespace H4608.Core

open TM

/-- The configuration at a round start: state A at the left end. -/
abbrev E (X : Tape) : TM.Cfg St := ⟨blank, X, .A⟩

/-- `d` is reached from `c`. -/
def Reach (c d : TM.Cfg St) : Prop := ∃ n, steps n c = some d

theorem Reach.refl (c : TM.Cfg St) : Reach c c := ⟨0, rfl⟩
theorem Reach.trans {a b c : TM.Cfg St} (h₁ : Reach a b) (h₂ : Reach b c) : Reach a c := by
  obtain ⟨n, h⟩ := h₁; obtain ⟨k, h'⟩ := h₂
  exact ⟨n + k, steps_seq Core.trans h h'⟩

/-- A run of `01`. -/
abbrev run (n : Nat) (X : Tape) : Tape := rep n [false, true] X

/-! ## What the head does at the cursor (`Turn a C W`): it comes back over the run `a`, which with the two pairs that
the left pass carries over then reads `W`. -/

def Turn (a : Nat) (C W : Tape) : Prop :=
  ∀ L, ∃ n Z, steps n ⟨run a L, C, .A⟩ = some ⟨L, cons true Z, .A⟩ ∧ cons false Z = W

theorem zero_rep (a : Nat) (X : Tape) : cons false (rep a [true, false] X) = run a (cons false X) :=
  rep_rotate a [false] [true, false] [false, true] rfl X

theorem turn_one (a : Nat) (R : Tape) : Turn a (cons true R) (run a (cons false R)) := fun L =>
  ⟨_, _, back_run a L R, zero_rep a R⟩

theorem turn_zero (a : Nat) (X : Tape) :
    Turn a (cons false (cons false (cons true (cons false X)))) (run (a + 2) X) := fun L =>
  ⟨_, _, steps_seq Core.trans (R2 1 (run a L) X) (steps_seq Core.trans (L1 (run a L) (cons true X))
    (back_run a L _)), by rw [zero_rep, run, run, rep_add]; rfl⟩

theorem L2_run (a : Nat) (L R : Tape) : ∃ n Z,
    steps n ⟨cons true (run (a + 2) L), cons true R, .A⟩ = some ⟨L, cons true Z, .A⟩ ∧
      cons false Z = run a (app [false, false, true, true, false] (cons false R)) := by
  refine ⟨_, _, steps_seq Core.trans (L2 (run a L) R) (back_run a L _), ?_⟩
  rw [zero_rep]; rfl

theorem turn_zerozero (a : Nat) (X : Tape) :
    Turn (a + 2) (cons false (cons false (cons false X))) (run a (P 1 X)) := by
  intro L
  obtain ⟨n, Z, h, e⟩ := L2_run a L (cons true X)
  exact ⟨_, Z, steps_seq Core.trans (R2 0 (run (a + 2) L) X) h, e⟩

/-! ## Rounds from turns -/

/-- The chain of separators and runs before the cursor. -/
abbrev Ch (xs : List Nat) (X : Tape) : Tape := sq P xs X

theorem unmap {xs : List Nat} (h : ∀ x ∈ xs, 2 ≤ x) : (xs.map (· - 2)).map (· + 2) = xs := by
  rw [List.map_map]
  calc xs.map _ = xs.map id := List.map_congr_left (fun x hx => by have := h x hx; show x - 2 + 2 = x; omega)
    _ = xs := List.map_id xs

/-- The right pass and the turn, up to the return over the chain. -/
theorem go_turn {a : Nat} {C W : Tape} (ys : List Nat) (L : Tape) (t : Turn a C W) :
    ∃ n Z, steps n ⟨L, Ch (ys.map (· + 2)) (P a C), .A⟩ = some ⟨sqr B ys (sl L), cons true Z, .A⟩ ∧
      cons false Z = W := by
  obtain ⟨n1, h1⟩ := pass_list (ys.map (· + 2)) L (P a C)
  obtain ⟨n2, h2⟩ := pass_P a (sqr gR (ys.map (· + 2)) L) C
  obtain ⟨n3, Z, h3, e⟩ := t (sl (sqr gR (ys.map (· + 2)) L))
  rw [sl_sqr] at h3
  simp only [gR, sl_sqr] at h2
  exact ⟨_, Z, steps_seq Core.trans h1 (steps_seq Core.trans h2 h3), e⟩

theorem back_chain (ys : List Nat) (W Z : Tape) (e : cons false Z = W) :
    cons false (sq G ys Z) = sq H ys W := by rw [cons_sqG, e]

theorem chain_front (ys : List Nat) (W : Tape) :
    app [false, false, true, true, false] (run 2 (sq H ys W)) = Ch (ys.map (· + 2)) (P 2 W) := app_sqH ys W

/-- A round with a first run of two or more pairs: the chain is unchanged, the first run loses a pair. -/
theorem round {a : Nat} {C W : Tape} (m : Nat) {xs : List Nat} (hx : ∀ x ∈ xs, 2 ≤ x) (t : Turn a C W) :
    Reach (E (run (m + 2) (Ch xs (P a C)))) (E (run (m + 1) (Ch xs (P 2 W)))) := by
  rw [← unmap hx]
  generalize xs.map (· - 2) = ys
  have h1 := pass_run (m + 2) blank (Ch (ys.map (· + 2)) (P a C))
  obtain ⟨n2, Z, h2, e⟩ := go_turn ys (run (m + 2) blank) t
  have e1 : sqr B ys (sl (run (m + 2) blank)) = sqr B (m :: ys) blank := by
    rw [sqr_cons]; simp only [B, run, Nat.add_comm m 2, rep_add]
  rw [e1] at h2
  obtain ⟨n3, h3⟩ := back_list (m :: ys) blank Z
  have h4 := left_end 0 (sq G (m :: ys) Z)
  simp only [rep_zero] at h4
  refine ⟨_, (steps_seq Core.trans h1 (steps_seq Core.trans h2 (steps_seq Core.trans h3 h4))).trans ?_⟩
  rw [back_chain (m :: ys) W Z e, sq_cons, ← chain_front]
  rfl

/-- The last round of a budget: the first run becomes empty. -/
theorem round_last {a : Nat} {C W : Tape} {xs : List Nat} (hx : ∀ x ∈ xs, 2 ≤ x) (t : Turn a C W) :
    Reach (E (run 1 (Ch xs (P a C)))) (E (Ch xs (P 2 W))) := by
  rw [← unmap hx]
  generalize xs.map (· - 2) = ys
  have h1 := pass_run 1 blank (Ch (ys.map (· + 2)) (P a C))
  obtain ⟨n2, Z, h2, e⟩ := go_turn ys (run 1 blank) t
  obtain ⟨n3, h3⟩ := back_list ys (sl (run 1 blank)) Z
  have h4 : steps 9 ⟨sl (run 1 blank), cons true (sq G ys Z), .A⟩ =
      some ⟨blank, app [false, false, true, true, false] (run 2 (cons false (sq G ys Z))), .A⟩ := rfl
  refine ⟨_, (steps_seq Core.trans h1 (steps_seq Core.trans h2 (steps_seq Core.trans h3 h4))).trans ?_⟩
  rw [back_chain ys W Z e, ← chain_front]

/-- The birth of a cursor: the first run is empty, the first separator becomes `1 "110"`. -/
theorem birth_sep {a : Nat} {C W : Tape} {x : Nat} {xs : List Nat} (h0 : 2 ≤ x) (hx : ∀ x ∈ xs, 2 ≤ x)
    (t : Turn a C W) :
    Reach (E (Ch (x :: xs) (P a C))) (E (run 1 (app [true, true, false] (run x (Ch xs (P 2 W)))))) := by
  have hx' : ∀ y ∈ x :: xs, 2 ≤ y := by
    intro y hy; rcases List.mem_cons.mp hy with h | h
    · omega
    · exact hx y h
  obtain ⟨z, rfl⟩ : ∃ z, x = z + 2 := ⟨x - 2, by omega⟩
  rw [← unmap hx]
  generalize xs.map (· - 2) = ys
  obtain ⟨n2, Z, h2, e⟩ := go_turn (z :: ys) blank t
  obtain ⟨n3, h3⟩ := back_list (z :: ys) (sl blank) Z
  have h4 : ∃ n, steps n ⟨sl blank, cons true (sq G (z :: ys) Z), .A⟩ =
      some ⟨blank, run 1 (app [true, true, false] (run 2 (cons false (sq G (z :: ys) Z)))), .A⟩ := ⟨9, rfl⟩
  obtain ⟨n4, h4⟩ := h4
  refine ⟨_, (steps_seq Core.trans h2 (steps_seq Core.trans h3 h4)).trans ?_⟩
  rw [back_chain (z :: ys) W Z e, sq_cons, ← chain_front]
  simp only [H, run, ← rep_add, Nat.add_comm 2 z]

/-- A round whose cursor stands in the first run. -/
theorem round_first {m : Nat} {C W : Tape} (t : Turn m C W) : Reach (E (run m C)) (E (run 1 W)) := by
  obtain ⟨n, Z, h, e⟩ := t blank
  have h1 := pass_run m blank C
  have h4 := left_end 0 Z
  simp only [rep_zero] at h4
  refine ⟨_, (steps_seq Core.trans h1 (steps_seq Core.trans h h4)).trans ?_⟩
  rw [← e]; rfl

theorem P_two (a : Nat) (X : Tape) : P 2 (run a X) = P (a + 2) X := by
  simp only [P, run, Nat.add_comm a 2, rep_add]
theorem run_run (a b : Nat) (X : Tape) : run a (run b X) = run (a + b) X := (rep_add a b _ X).symm

/-! ## Walking and crossing -/

section
variable {xs : List Nat} (hx : ∀ x ∈ xs, 2 ≤ x)
include hx

/-- Cursor 1. -/
theorem r_one (m a : Nat) (R : Tape) :
    Reach (E (run (m + 2) (Ch xs (P a (cons true R))))) (E (run (m + 1) (Ch xs (P (a + 2) (cons false R))))) := by
  rw [← P_two]; exact round m hx (turn_one a R)

/-- Cursor 0, at least one pair before the end of its run. -/
theorem r_zero (m a : Nat) (X : Tape) :
    Reach (E (run (m + 2) (Ch xs (P a (cons false (cons false (cons true (cons false X))))))))
      (E (run (m + 1) (Ch xs (P (a + 4) X)))) := by
  rw [show a + 4 = (a + 2) + 2 from rfl, ← P_two]; exact round m hx (turn_zero a X)

/-- Cursor 0 or 00 at a separator or at the end of its run: a new run starts. -/
theorem r_zerozero (m a : Nat) (X : Tape) :
    Reach (E (run (m + 2) (Ch xs (P (a + 2) (cons false (cons false (cons false X)))))))
      (E (run (m + 1) (Ch xs (P (a + 2) (P 1 X))))) := by
  have h := round m hx (turn_zerozero a X)
  rw [P_two] at h; exact h

/-- `j` double rounds:  `a "0" 2j+e  ->  a+6j "0" e`. -/
theorem walk (j : Nat) : ∀ (m a e : Nat) (X : Tape),
    Reach (E (run (m + 1 + 2 * j) (Ch xs (P a (cons false (run (2 * j + e) X))))))
      (E (run (m + 1) (Ch xs (P (a + 6 * j) (cons false (run e X)))))) := by
  induction j with
  | zero => intro m a e X; simpa using Reach.refl _
  | succ j ih =>
    intro m a e X
    have e1 : m + 1 + 2 * (j + 1) = (m + 2 * j + 1) + 2 := by omega
    have e2 : 2 * (j + 1) + e = (2 * j + e) + 2 := by omega
    have h1 := r_zero hx (m + 2 * j + 1) a (cons true (run (2 * j + e) X))
    have h2 := r_one hx (m + 2 * j) (a + 4) (run (2 * j + e) X)
    have h3 := ih m (a + 6) e X
    rw [e1, e2, show a + 6 * (j + 1) = a + 6 + 6 * j by omega]
    refine Reach.trans h1 (Reach.trans h2 ?_)
    rw [show m + 2 * j + 1 = m + 1 + 2 * j by omega]
    exact h3

/-- The end of a run, after an even rest. -/
theorem end_even (m a k : Nat) (T : Tape) :
    Reach (E (run (m + 2) (Ch xs (P (a + 2) (cons false (P k T))))))
      (E (run (m + 1) (Ch xs (P (a + 2) (P 1 (app [true, true, false] (run k T))))))) :=
  r_zerozero hx m a (app [true, true, false] (run k T))

/-- The end of a run, after an odd rest: the cursor takes one pair of the next run with it. -/
theorem end_odd (m a k : Nat) (T : Tape) :
    Reach (E (run (m + 4) (Ch xs (P a (cons false (run 1 (P (k + 1) T)))))))
      (E (run (m + 1) (Ch xs (P (a + 7) (P 1 (cons true (run k T))))))) := by
  have h1 := r_zero hx (m + 2) a (app [false, true, true, false] (run (k + 1) T))
  have h2 := r_one hx (m + 1) (a + 5) (cons false (run (k + 1) T))
  have h3 := r_zerozero hx m (a + 5) (cons true (run k T))
  refine Reach.trans h1 (Reach.trans ?_ h3)
  have e : P (a + 4) (app [false, true, true, false] (run (k + 1) T)) =
      P (a + 5) (cons true (cons false (run (k + 1) T))) := by
    simp only [P, show a + 5 = (a + 4) + 1 from rfl, rep_add (a + 4) 1]; rfl
  rw [e]; exact h2
end

/-- The two ways a cursor enters a run. -/
inductive Mode | A | B
  deriving DecidableEq, Repr

/-- A cursor that has just entered a run of length `n` (followed by `T`): `| 1 "1" n-1` or `| 1 "110" n`. -/
def ent : Mode → Nat → Tape → Tape
  | .A, n, T => P 1 (cons true (run (n - 1) T))
  | .B, n, T => P 1 (app [true, true, false] (run n T))

/-- What becomes of a run of length `n`: the new run, the mode in which the next one is entered, the rounds spent. -/
def crossing : Mode → Nat → Nat × Mode × Nat
  | .A, n => if n % 2 = 1 then (3 * n, .B, n + 1) else (3 * n + 4, .A, n + 2)
  | .B, n => if n % 2 = 1 then (3 * n + 8, .A, n + 3) else (3 * n + 4, .B, n + 2)

/-- The law of a whole crossing, with any chain of runs behind the cursor. -/
theorem cross_run {xs : List Nat} (hx : ∀ x ∈ xs, 2 ≤ x) (md : Mode) (m n k : Nat) (T : Tape) (hn : 1 ≤ n)
    (hk : 1 ≤ k) :
    Reach (E (run (m + 1 + (crossing md n).2.2) (Ch xs (ent md n (P k T)))))
      (E (run (m + 1) (Ch xs (P (crossing md n).1 (ent (crossing md n).2.1 k T))))) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  cases md
  · rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 2 := ⟨n / 2 - 1, by omega⟩
      rw [show crossing .A (2 * j + 2) = _ from ite_eq_right (by omega)]; dsimp only
      have h1 := r_one hx (m + 2 * j + 3) 1 (run (2 * j + 1) (P (k + 1) T))
      have h2 := walk hx j (m + 3) 3 1 (P (k + 1) T)
      have h3 := end_odd hx m (3 + 6 * j) k T
      rw [show m + 1 + (2 * j + 2 + 2) = m + 2 * j + 3 + 2 by omega,
        show 3 * (2 * j + 2) + 4 = 3 + 6 * j + 7 by omega]
      refine Reach.trans h1 (Reach.trans ?_ h3)
      rw [show m + 2 * j + 3 + 1 = m + 3 + 1 + 2 * j by omega]; exact h2
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
      rw [show crossing .A (2 * j + 1) = _ from ite_eq_left h]; dsimp only
      have h1 := r_one hx (m + 2 * j + 1) 1 (run (2 * j) (P (k + 1) T))
      have h2 := walk hx j (m + 1) 3 0 (P (k + 1) T)
      have h3 := end_even hx m (1 + 6 * j) (k + 1) T
      rw [show m + 1 + (2 * j + 1 + 1) = m + 2 * j + 1 + 2 by omega,
        show 3 * (2 * j + 1) = 1 + 6 * j + 2 by omega]
      refine Reach.trans h1 (Reach.trans ?_ h3)
      rw [show m + 2 * j + 1 + 1 = m + 1 + 1 + 2 * j by omega, show 1 + 6 * j + 2 = 3 + 6 * j by omega]; exact h2
  · have e : ∀ X, P 3 (cons false (app [true, false] X)) = P 4 (cons false X) := fun X => rfl
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j := ⟨n / 2, by omega⟩
      rw [show crossing .B (2 * j) = _ from ite_eq_right (by omega)]; dsimp only
      have h1 := r_one hx (m + 2 * j + 1) 1 (app [true, false] (run (2 * j) (P (k + 1) T)))
      have h2 := walk hx j (m + 1) 4 0 (P (k + 1) T)
      have h3 := end_even hx m (2 + 6 * j) (k + 1) T
      rw [e] at h1
      rw [show m + 1 + (2 * j + 2) = m + 2 * j + 1 + 2 by omega,
        show 3 * (2 * j) + 4 = 2 + 6 * j + 2 by omega]
      refine Reach.trans h1 (Reach.trans ?_ h3)
      rw [show m + 2 * j + 1 + 1 = m + 1 + 1 + 2 * j by omega, show 2 + 6 * j + 2 = 4 + 6 * j by omega]; exact h2
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
      rw [show crossing .B (2 * j + 1) = _ from ite_eq_left h]; dsimp only
      have h1 := r_one hx (m + 2 * j + 3) 1 (app [true, false] (run (2 * j + 1) (P (k + 1) T)))
      have h2 := walk hx j (m + 3) 4 1 (P (k + 1) T)
      have h3 := end_odd hx m (4 + 6 * j) k T
      rw [e] at h1
      rw [show m + 1 + (2 * j + 1 + 3) = m + 2 * j + 3 + 2 by omega,
        show 3 * (2 * j + 1) + 8 = 4 + 6 * j + 7 by omega]
      refine Reach.trans h1 (Reach.trans ?_ h3)
      rw [show m + 2 * j + 3 + 1 = m + 3 + 1 + 2 * j by omega]; exact h2

theorem two_le_crossing (md : Mode) (n : Nat) (hn : 1 ≤ n) : 2 ≤ (crossing md n).1 := by
  cases md <;> simp only [crossing] <;> split <;> simp only <;> omega

/-- The runs `n, ns` crossed one after the other, up to the entry into the last one: (new runs, mode there, its
length, rounds spent). -/
def trip : Mode → Nat → List Nat → List Nat × Mode × Nat × Nat
  | md, n, [] => ([], md, n, 0)
  | md, n, k :: ks =>
    let c := crossing md n
    let t := trip c.2.1 k ks
    (c.1 :: t.1, t.2.1, t.2.2.1, c.2.2 + t.2.2.2)

/-- A whole trip of the cursor over a list of runs of any length; `T` is whatever follows the last one. -/
theorem cross_list (ns : List Nat) : ∀ (md : Mode) (n m : Nat) (xs : List Nat) (T : Tape), (∀ x ∈ xs, 2 ≤ x) →
    1 ≤ n → (∀ x ∈ ns, 1 ≤ x) →
    Reach (E (run (m + 1 + (trip md n ns).2.2.2) (Ch xs (ent md n (Ch ns T)))))
      (E (run (m + 1) (Ch (xs ++ (trip md n ns).1) (ent (trip md n ns).2.1 (trip md n ns).2.2.1 T)))) := by
  induction ns with
  | nil => intro md n m xs T _ _ _; simpa [trip] using Reach.refl _
  | cons k ks ih =>
    intro md n m xs T hx hn hks
    have hk := hks k (List.mem_cons_self ..)
    have h1 := cross_run hx md (m + (trip (crossing md n).2.1 k ks).2.2.2) n k (Ch ks T) hn hk
    have h2 := ih (crossing md n).2.1 k m (xs ++ [(crossing md n).1]) T (by
      intro x hx'
      rcases List.mem_append.mp hx' with h | h
      · exact hx x h
      · rw [List.mem_singleton.mp h]; exact two_le_crossing md n hn) hk (fun x h => hks x (List.mem_cons_of_mem _ h))
    simp only [trip]
    rw [show m + 1 + ((crossing md n).2.2 + (trip (crossing md n).2.1 k ks).2.2.2) =
      m + (trip (crossing md n).2.1 k ks).2.2.2 + 1 + (crossing md n).2.2 by omega]
    refine Reach.trans h1 ?_
    rw [show m + (trip (crossing md n).2.1 k ks).2.2.2 + 1 = m + 1 + (trip (crossing md n).2.1 k ks).2.2.2 by omega]
    simpa only [Ch, sq_append, sq_cons, sq_nil, List.append_assoc, List.singleton_append] using h2

/-! ## The first run after a birth -/

/-- Double rounds in the first run:  `m "0" 2j+e -> m+4j "0" e`. -/
theorem first_walk (j : Nat) : ∀ (m e : Nat) (X : Tape),
    Reach (E (run m (cons false (run (2 * j + e) X)))) (E (run (m + 4 * j) (cons false (run e X)))) := by
  induction j with
  | zero => intro m e X; simpa using Reach.refl _
  | succ j ih =>
    intro m e X
    have h1 := round_first (turn_zero m (cons true (run (2 * j + e) X)))
    have h2 := round_first (turn_one (1 + (m + 2)) (run (2 * j + e) X))
    rw [run_run] at h1 h2
    rw [show 2 * (j + 1) + e = (2 * j + e) + 2 by omega, show m + 4 * (j + 1) = 1 + (1 + (m + 2)) + 4 * j by omega]
    exact Reach.trans h1 (Reach.trans h2 (ih _ e X))

theorem first_start (X : Tape) : Reach (E (run 1 (app [true, true, false] X))) (E (run 3 (cons false X))) :=
  round_first (turn_one 1 (app [true, false] X))

/-- The new cursor eats an even first run `x`: budget `2x+2`, next run entered in mode B. -/
theorem first_even (x k : Nat) (T : Tape) (h : x % 2 = 0) :
    Reach (E (run 1 (app [true, true, false] (run x (P k T))))) (E (run (2 * x + 2) (ent .B k T))) := by
  obtain ⟨j, rfl⟩ : ∃ j, x = 2 * j := ⟨x / 2, by omega⟩
  have h2 := first_walk j 3 0 (P k T)
  have h3 := round_first (turn_zerozero (1 + 4 * j) (app [true, true, false] (run k T)))
  rw [run_run] at h3
  rw [show 2 * (2 * j) + 2 = 1 + (1 + 4 * j) by omega]
  refine Reach.trans (first_start _) (Reach.trans h2 ?_)
  rw [show 3 + 4 * j = 1 + 4 * j + 2 by omega]; exact h3

/-- The new cursor eats an odd first run `x`: budget `2x+5`, next run entered in mode A. -/
theorem first_odd (x k : Nat) (T : Tape) (h : x % 2 = 1) (hk : 1 ≤ k) :
    Reach (E (run 1 (app [true, true, false] (run x (P k T))))) (E (run (2 * x + 5) (ent .A k T))) := by
  obtain ⟨j, rfl⟩ : ∃ j, x = 2 * j + 1 := ⟨x / 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h2 := first_walk j 3 1 (P (k + 1) T)
  have h3 := round_first (turn_zero (3 + 4 * j) (app [false, true, true, false] (run (k + 1) T)))
  have h4 := round_first (turn_one (4 * j + 7) (cons false (run (k + 1) T)))
  have h5 := round_first (turn_zerozero (4 * j + 6) (cons true (run k T)))
  rw [run_run] at h3 h4 h5
  have e : run (1 + (3 + 4 * j + 2)) (app [false, true, true, false] (run (k + 1) T)) =
      run (4 * j + 7) (cons true (cons false (run (k + 1) T))) := by
    simp only [run, show 4 * j + 7 = (1 + (3 + 4 * j + 2)) + 1 by omega, rep_add (1 + (3 + 4 * j + 2)) 1]; rfl
  rw [e] at h3
  rw [show 2 * (2 * j + 1) + 5 = 1 + (4 * j + 6) by omega]
  refine Reach.trans (first_start _) (Reach.trans h2 (Reach.trans h3 (Reach.trans h4 ?_)))
  rw [show 1 + (4 * j + 7) = 4 * j + 6 + 2 by omega]; exact h5

/-- The budget and the mode with which a new cursor leaves the first run `x`. -/
def budget (x : Nat) : Nat × Mode := if x % 2 = 1 then (2 * x + 5, .A) else (2 * x + 2, .B)

theorem first_run (x k : Nat) (T : Tape) (hk : 1 ≤ k) :
    Reach (E (run 1 (app [true, true, false] (run x (P k T))))) (E (run (budget x).1 (ent (budget x).2 k T))) := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [show budget x = _ from ite_eq_right (by omega)]; exact first_even x k T h
  · rw [show budget x = _ from ite_eq_left h]; exact first_odd x k T h hk

/-! ## The end of the tape -/

/-- `K` units `| 1` and then blank tape. -/
def ones (K : Nat) : Tape := sq P (List.replicate K 1) blank

/-- The way back over units `| 1` (the head carries a 1 on its left). -/
theorem back_ones (K : Nat) : ∀ (L X V : Tape), cons false X = run 1 V → ∃ n X',
    steps n ⟨cons true (sqr gR (List.replicate K 1) L), cons true X, .A⟩ = some ⟨cons true L, cons true X', .A⟩ ∧
      app [false, false, true, true, false] (cons false X') = sq P (List.replicate (K + 1) 1) V := by
  induction K with
  | zero => intro L X V h; exact ⟨0, X, rfl, by rw [h]; rfl⟩
  | succ K ih =>
    intro L X V h
    have e : sqr gR (List.replicate (K + 1) 1) L = gR 1 (sqr gR (List.replicate K 1) L) := by
      rw [sqr_eq, List.reverse_replicate, List.replicate_succ, sq_cons, sqr_eq, List.reverse_replicate]
    have h1 : steps 7 ⟨cons true (gR 1 (sqr gR (List.replicate K 1) L)), cons true X, .A⟩ =
        some ⟨cons true (sqr gR (List.replicate K 1) L),
          cons true (app [true, false, false, true, true, false] (cons false X)), .A⟩ := rfl
    obtain ⟨n, X', h2, e2⟩ := ih L (app [true, false, false, true, true, false] (cons false X)) (P 1 V) (by rw [h]; rfl)
    refine ⟨_, X', by rw [e]; exact steps_seq Core.trans h1 h2, e2.trans ?_⟩
    rw [List.replicate_succ' (n := K + 1), sq_append]; rfl

/-- At the end of the tape the head turns and leaves one more unit `| 1`. -/
theorem turn_end (a K : Nat) : Turn (a + 2) (ones K) (run a (ones (K + 1))) := by
  intro L
  obtain ⟨n1, h1⟩ := pass_list (List.replicate K 1) (run (a + 2) L) blank
  have h2 : ∀ L', steps 3 ⟨L', blank, .A⟩ = some ⟨cons true L', cons true (cons true blank), .A⟩ := by
    intro L'
    have := R2 0 L' blank
    simpa only [rep_zero, cons_false_blank] using this
  obtain ⟨n3, X', h3, e3⟩ := back_ones K (run (a + 2) L) (cons true blank) blank rfl
  obtain ⟨n4, Z, h4, e4⟩ := L2_run a L X'
  refine ⟨_, Z, steps_seq Core.trans h1 (steps_seq Core.trans (h2 _) (steps_seq Core.trans h3 h4)), ?_⟩
  rw [e4, e3]; rfl

/-- Without a cursor: `j` rounds take `j` pairs off the first run and append `j` units `| 1`. -/
theorem end_rounds {xs : List Nat} (hx : ∀ x ∈ xs, 2 ≤ x) (a : Nat) (ha : 2 ≤ a) (j : Nat) : ∀ K,
    Reach (E (run j (Ch xs (P a (ones K))))) (E (Ch xs (P a (ones (K + j))))) := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  induction j with
  | zero => intro K; exact Reach.refl _
  | succ j ih =>
    intro K
    have t := turn_end a K
    rw [show K + (j + 1) = K + 1 + j by omega]
    refine Reach.trans ?_ (ih (K + 1))
    cases j with
    | zero => have h := round_last hx t; rw [P_two] at h; exact h
    | succ j => have h := round j hx t; rw [P_two] at h; exact h

/-- **The start of a reorganisation.**  From a tape without a cursor, `M | x | k | ns... | rest... | a (| 1)^K`: the
first run is used up (`M` rounds, `M` new units `| 1`), a cursor is born, eats `x`, and crosses `k, ns...` as `trip`
says, for as many runs `ns` as its budget (`2x+2` or `2x+5`) pays for.  The runs it has not reached are unchanged. -/
theorem reorganisation (M x k a K m : Nat) (ns rest : List Nat) (h0 : 2 ≤ x) (hk : 2 ≤ k) (hn : ∀ y ∈ ns, 2 ≤ y)
    (hr : ∀ y ∈ rest, 2 ≤ y) (ha : 2 ≤ a) (hb : (budget x).1 = m + 1 + (trip (budget x).2 k ns).2.2.2) :
    let t := trip (budget x).2 k ns
    Reach (E (run M (Ch (x :: k :: (ns ++ rest)) (P a (ones K)))))
      (E (run (m + 1) (Ch t.1 (ent t.2.1 t.2.2.1 (Ch rest (P a (ones (K + M + 1)))))))) := by
  intro t
  have hkn : ∀ y ∈ k :: (ns ++ rest), 2 ≤ y := by
    intro y hy; rcases List.mem_cons.mp hy with h | h
    · omega
    · rcases List.mem_append.mp h with h | h
      · exact hn y h
      · exact hr y h
  have hxkn : ∀ y ∈ x :: k :: (ns ++ rest), 2 ≤ y := by
    intro y hy; rcases List.mem_cons.mp hy with h | h
    · omega
    · exact hkn y h
  have h1 := end_rounds hxkn a ha M K
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  have h2 := birth_sep h0 hkn (turn_end a (K + M))
  rw [P_two] at h2
  have h3 := first_run x k (Ch (ns ++ rest) (P (a + 2) (ones (K + M + 1)))) (by omega)
  have h4 := cross_list ns (budget x).2 k m [] (Ch rest (P (a + 2) (ones (K + M + 1)))) (by simp) (by omega)
    (fun y hy => by have := hn y hy; omega)
  rw [← hb] at h4
  refine Reach.trans h1 (Reach.trans h2 (Reach.trans h3 ?_))
  simpa only [Ch, sq_append, sq_nil, List.nil_append] using h4

/-- The numbers of a recorded case: at round 23,593 (step 6.48e8) the tape without a cursor starts
`4012 | 286 | 539 | 915 | ...`.  The new cursor leaves 286 with budget 574 in mode B, and the run 539 costs 542. -/
example : budget 286 = (574, .B) ∧ trip .B 539 [915] = ([1625], .A, 915, 542) := by decide

/-! ## Back to this machine -/

/-- The renaming of states that goes with the mirror. -/
def ren : St → H4608.St
  | .A => .D | .B => .E | .C => .C | .D => .A | .E => .B | .F => .F

theorem table_same (q : St) (b : Bool) :
    H4608.trans (ren q) b = (Core.trans q b).map (fun t => (t.1, t.2.1.flip, ren t.2.2)) := by
  cases q <;> cases b <;> rfl

/-- This machine halts from blank tape exactly when the core's table halts from blank tape in its state D. -/
theorem halts_iff_core : H4608.HaltsFromBlank ↔ Halts Core.trans (blankCfg .D) := by
  have h := halts_of_map Core.trans H4608.trans (mirrorCfg ren) (step_mirrorCfg Core.trans H4608.trans ren table_same)
    (blankCfg .D)
  rw [mirrorCfg_blank] at h
  exact h.symm

/-- The run from blank tape reaches the frame of this file after three steps:  `1 "11"`. -/
theorem halts_iff_first : H4608.HaltsFromBlank ↔ Halts Core.trans (E (run 1 (app [true, true] blank))) := by
  rw [halts_iff_core]
  exact halts_iff_of_steps' Core.trans (n := 3) (by
    show some (⟨blank, _, .A⟩ : TM.Cfg St) = some ⟨blank, _, .A⟩
    rfl)

end H4608.Core

#print axioms H4608.Core.reorganisation
#print axioms H4608.Core.halts_iff_first
