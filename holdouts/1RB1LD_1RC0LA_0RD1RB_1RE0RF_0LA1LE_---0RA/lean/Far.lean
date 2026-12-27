import Fast

/-!
# How far the engines run, in steps of the machine

A 1 at cell `i` of the left tape needs more than `i` steps (`lt_of_one`).  So a node of a run of `Engine.lean` or of
`Fast.lean` with a 1 far from the head stands for a long run: `long_of_reach`, `long_of_far`.
-/

set_option autoImplicit false

namespace H164391.Far

open TM

/-! ## A 1 far from the head takes long to write -/

section extent

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

/-- The left tape is blank from cell `N` on, and the right tape from cell `N + 1` on. -/
def Within (N : Nat) (c : Cfg Q) : Prop := (∀ i, N ≤ i → c.l i = false) ∧ ∀ i, N + 1 ≤ i → c.r i = false

theorem within_step {N : Nat} {c c' : Cfg Q} (h : TM.step δ c = some c') (hc : Within N c) : Within (N + 1) c' := by
  obtain ⟨h1, h2⟩ := hc
  unfold TM.step at h
  split at h
  · cases h
  · cases h
    constructor
    · intro i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact h1 j (by omega)
    · intro i hi
      exact h2 (i + 1) (by omega)
  · cases h
    constructor
    · intro i hi
      exact h1 (i + 1) (by omega)
    · intro i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      exact h2 (j + 1) (by omega)

theorem within_steps : ∀ (n N : Nat) {c c' : Cfg Q}, TM.steps δ n c = some c' → Within N c → Within (N + n) c'
  | 0, N, c, c', h, hc => by cases h; exact hc
  | n + 1, N, c, c', h, hc => by
    cases hs : TM.step δ c with
    | none => simp [TM.steps, hs] at h
    | some d =>
      rw [steps_succ_of_step _ _ hs] at h
      have := within_steps n (N + 1) h (within_step δ hs hc)
      rwa [show N + (n + 1) = N + 1 + n by omega]

/-- After `T` steps from blank tape a 1 at cell `i` of the left tape says `i < T`. -/
theorem lt_of_one {q : Q} {T i : Nat} {c : Cfg Q} (h : TM.steps δ T (blankCfg q) = some c) (h1 : c.l i = true) :
    i < T := by
  have := (within_steps δ T 0 h ⟨fun _ _ => rfl, fun _ _ => rfl⟩).1 i
  rw [h1] at this
  rcases Nat.lt_or_ge i T with hi | hi
  · exact hi
  · cases this (by omega)

end extent

/-! ## The place of a 1 in a list of items -/

theorem app_length (w : List Bool) (T : Tape) (i : Nat) : app w T (w.length + i) = T i := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons, show w.length + 1 + i = (w.length + i) + 1 by omega]
    exact ih

def size : Item → Nat
  | .bits w => w.length
  | .run kd n k => k * (word kd n).length

theorem den_size (it : Item) (xs : List Item) (T : Tape) (i : Nat) : den (it :: xs) T (size it + i) = den xs T i := by
  cases it with
  | bits w => exact app_length w _ i
  | run kd n k =>
    show pw (wt kd n) k (den xs T) (k * (word kd n).length + i) = _
    induction k generalizing i with
    | zero => simp [pw]
    | succ k ih =>
      rw [show pw (wt kd n) (k + 1) (den xs T) = app (word kd n) (pw (wt kd n) k (den xs T)) by rw [app_word]; rfl,
        show (k + 1) * (word kd n).length + i = (word kd n).length + (k * (word kd n).length + i) by
          rw [Nat.succ_mul]; omega, app_length]
      exact ih i

/-- One more than the place of the first cell of the last item that starts with a 1, or 0. -/
def deep : List Item → Nat
  | [] => 0
  | it :: xs => if deep xs = 0 then (if (pop (it :: xs)).1 then 1 else 0) else size it + deep xs

theorem deep_spec (xs : List Item) : deep xs = 0 ∨ den xs blank (deep xs - 1) = true := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons it xs ih =>
    unfold deep
    by_cases h : deep xs = 0
    · rw [ite_eq_left h]
      by_cases h1 : (pop (it :: xs)).1 = true
      · rw [ite_eq_left h1]
        right
        show den (it :: xs) blank 0 = true
        rw [pop_spec, cons_zero, h1]
      · rw [ite_eq_right h1]; exact Or.inl rfl
    · rw [ite_eq_right h]
      right
      rw [show size it + deep xs - 1 = size it + (deep xs - 1) by omega, den_size]
      exact ih.resolve_left h

theorem run_reach : ∀ (k : Nat) {n n' : Node}, run k n = some n' → ∃ T, TM.steps trans T n.cfg = some n'.cfg
  | 0, n, n', h => by cases h; exact ⟨0, rfl⟩
  | k + 1, n, n', h => by
    unfold run at h
    split at h
    · cases h
    · next m e =>
      obtain ⟨t, ht⟩ := F_sound e
      obtain ⟨T, hT⟩ := run_reach k h
      exact ⟨_, steps_seq _ ht hT⟩

/-- A node of the run with a 1 far to the left stands for a long run. -/
theorem long_of_reach {q : St} {N : Nat} {n : Node} (hn : ∃ T, TM.steps trans T (blankCfg q) = some n.cfg)
    (hd : N ≤ deep n.L) : ∃ c, TM.steps trans N (blankCfg q) = some c := by
  obtain ⟨T, hT⟩ := hn
  have : N ≤ T := by
    rcases deep_spec n.L with h1 | h1
    · omega
    · have := lt_of_one trans hT h1
      omega
  rw [show T = N + (T - N) by omega] at hT
  exact steps_le trans hT

deriving instance DecidableEq for Node

/-- The test for a run in pieces: `k` moves lead from `n` to `m`. -/
def piece (k : Nat) (n m : Node) : Bool := decide (run k n = some m)

theorem reach_piece {q : St} {k : Nat} {n m : Node} (h : piece k n m = true)
    (hn : ∃ T, TM.steps trans T (blankCfg q) = some n.cfg) : ∃ T, TM.steps trans T (blankCfg q) = some m.cfg := by
  obtain ⟨T, hT⟩ := hn
  obtain ⟨t, ht⟩ := run_reach k (of_decide_eq_true h)
  exact ⟨_, steps_seq _ hT ht⟩

/-- The empty tape in state `q`, for the engine of `Engine.lean`. -/
def start (q : St) : Node := ⟨[], [], q⟩

theorem cfg_start (q : St) : (start q).cfg = blankCfg q := rfl

/-! ## The faster engine -/

/-- The number of cells of a list of blocks `D n`. -/
def sizeA : List (Nat × Nat) → Nat
  | [] => 0
  | (d, k) :: A => k * (2 * d + 3) + sizeA A

def sizeX : List Item → Nat
  | [] => 0
  | it :: xs => size it + sizeX xs

theorem den_sizeX (xs : List Item) (T : Tape) (i : Nat) : den xs T (sizeX xs + i) = T i := by
  induction xs with
  | nil => simp [sizeX, H164391.den]
  | cons it xs ih =>
    rw [show sizeX (it :: xs) + i = size it + (sizeX xs + i) by simp only [sizeX]; omega, den_size, ih]

theorem lrep_length (n : Nat) (w : List Bool) : (lrep n w).length = n * w.length := by
  induction n with
  | zero => simp [lrep]
  | succ n ih => rw [lrep, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem fen_sizeA (A : List (Nat × Nat)) (T : Tape) (i : Nat) : Fast.fen A T (sizeA A + i) = T i := by
  induction A with
  | nil => simp [sizeA, Fast.fen]
  | cons p A ih =>
    obtain ⟨d, k⟩ := p
    have e : size (.run .D d k) = k * (2 * d + 3) := by
      simp only [size, word, List.length_append, lrep_length, List.length_cons, List.length_nil]
      congr 1; omega
    rw [show sizeA ((d, k) :: A) + i = size (.run .D d k) + (sizeA A + i) by rw [e]; simp only [sizeA]; omega]
    exact (den_size (.run .D d k) [] (Fast.fen A T) _).trans (ih)

/-- The test that is evaluated: `k` rules of `Fast.lean` from the empty tape in state `q` reach a node with a 1 at
least `N` cells to the left. -/
def far (k N : Nat) (q : St) : Bool :=
  match Fast.run k ⟨[], [], [], [], q⟩ with
  | none => false
  | some n => decide (deep n.K ≠ 0 ∧ N ≤ sizeX n.X + sizeA n.A + deep n.K)

theorem long_of_far {k N : Nat} {q : St} (h : far k N q = true) : ∃ c, TM.steps trans N (blankCfg q) = some c := by
  unfold far at h
  split at h
  · cases h
  · next n e =>
    obtain ⟨h0, hN⟩ := of_decide_eq_true h
    obtain ⟨T, hT⟩ := Fast.run_sound k e
    have h1 := (deep_spec n.K).resolve_left h0
    have h2 : n.cfg.l (sizeX n.X + (sizeA n.A + (deep n.K - 1))) = true := by
      show den n.X n.tl _ = true
      rw [den_sizeX]
      show Fast.fen n.A _ _ = true
      rw [fen_sizeA, h1]
    have h3 := lt_of_one trans (q := q) hT h2
    rw [show T = N + (T - N) by omega] at hT
    exact steps_le trans hT

end H164391.Far
