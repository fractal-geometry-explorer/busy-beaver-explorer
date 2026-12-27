import RightUp

/-!
# Nothing on the left: the pairs are carried over

The right side is a list of runs.  With only blank on the left the head carries all of them over to the left, one after
the other, and then starts a new chain at `(10)^11`.  `atC` and `atA` compute the new left side as the machine goes:

* `C Z k` is the head just after a run of `k` pairs, a `0 0 1` behind it; `A Z k n` the same with a block `0 0 1^(2n)`;
* a separator `1` becomes `0`, a separator `0` becomes `1` when another separator follows, and a last run behind a
  separator `0` is joined to the run before it.

`carry_all` is the whole journey, for any number of runs of at least 7 pairs (the first one at least 3).  For one, two and
three runs the new left side is

| right side before | left side after |
|---|---|
| `r` | `r-1` |
| `r 0 s` | `r+s+2` |
| `r 1 s` | `r+1 0 s-2` |
| `r 0 s 0 t` | `r-1 1 s+t+3` |
| `r 1 s 0 t` | `r+1 0 s+t+1` |
| `r 0 s 1 t` | `r-1 1 s+4 0 t-4` |
| `r 1 s 1 t` | `r+1 0 s 0 t-2` |
-/

namespace H131324

open TM

/-- A run of `n` pairs on the left with `Z` below it. -/
abbrev P (n : Nat) (Z : Tape) : Tape := rep n [false, true] Z

/-- A list of (separator, run) as the tape to the right of a run. -/
def right : List (Bool × Nat) → Tape
  | [] => blank
  | (b, s) :: l => cons b (rep s [true, false] (right l))

def C (Z : Tape) (k : Nat) (R : Tape) : Config := ⟨cons true (cons false (cons false (P k Z))), R, .C⟩

def A (Z : Tape) (k n : Nat) (R : Tape) : Config := ⟨rep n [true, true] (cons false (cons false (P k Z))), R, .A⟩

mutual
/-- The left side at the end of the journey (what is below its last run, and that run), from `C Z k`. -/
def atC (Z : Tape) (k : Nat) : List (Bool × Nat) → Tape × Nat
  | [] => (Z, k - 1)
  | (true, s) :: l => atC (cons false (P (k + 1) Z)) (s - 1) l
  | (false, s) :: l => atA Z k (s + 1) l
/-- The same from `A Z k n`. -/
def atA (Z : Tape) (k n : Nat) : List (Bool × Nat) → Tape × Nat
  | [] => (Z, k + n + 1)
  | (true, s) :: l => atC (cons false (P (n + 3) (cons true (P (k - 1) Z)))) (s - 3) l
  | (false, s) :: l => atA (cons true (P (k - 1) Z)) (n + 2) (s - 1) l
end

theorem start11 (X : Tape) :
    (⟨X, cons false (rep 10 [true, false] (cons true blank)), .D⟩ : Config) = F X blank 0 11 := by
  rw [last_pair, pairs_blank]
  rfl

theorem P_add (a b : Nat) (Z : Tape) : P a (P b Z) = P (a + b) Z := (rep_add a b _ Z).symm

theorem go_start (r : Nat) (R : Tape) : Reach (F blank R 0 (r + 2)) (C blank (r + 2) R) :=
  reach_of (c_start r R) (by
    show C (P 1 blank) (r + 1) R = _
    rw [C, P_add]
    rfl)

theorem go_C_one (Z R : Tape) (k s : Nat) :
    Reach (C Z (k + 1) (cons true (rep (s + 2) [true, false] R))) (C (cons false (P (k + 2) Z)) (s + 1) R) :=
  ⟨_, c_one k s Z R⟩

/-- `1 (11)^n` with ones nearer the head, as one block. -/
theorem ones_join (n : Nat) (Y : Tape) :
    cons true (rep n [true, true] (cons true (cons true (cons true Y)))) = rep (n + 2) [true, true] Y := by
  have h := rep_rotate n [true] [true, true] [true, true] rfl (cons true (cons true (cons true Y)))
  refine h.trans ?_
  show rep n [true, true] (app [true, true] (app [true, true] Y)) = _
  rw [rep_app_comm, rep_app_comm]

theorem go_C_zero (Z R : Tape) (k s : Nat) :
    Reach (C Z (k + 1) (cons false (rep (s + 1) [true, false] R))) (A Z (k + 1) (s + 2) R) :=
  reach_of (c_zero k s Z R) (by rw [ones_join]; rfl)

theorem go_C_blank (Z : Tape) (k : Nat) : Reach (C Z (k + 3) blank) (F Z blank (k + 2) 11) :=
  reach_of (c_blank k Z) (start11 _)

theorem go_A_zero (Z R : Tape) (k n t : Nat) :
    Reach (A Z (k + 1) (n + 3) (cons false (rep (t + 3) [true, false] R)))
      (A (cons true (P k Z)) (n + 5) (t + 2) R) :=
  reach_of (a_zero k n t Z R) (by
    rw [ones_join]
    show (⟨_, _, _⟩ : Config) = ⟨rep (t + 2) [true, true] (cons false (cons false (P (n + 5) (cons true (P k Z))))), _, _⟩
    rw [show P (n + 5) (cons true (P k Z)) = P 1 (P (n + 3) (P 1 (cons true (P k Z)))) by
      rw [P_add, P_add]; congr 1; omega]
    rfl)

theorem go_A_one (Z R : Tape) (k n t : Nat) :
    Reach (A Z (k + 1) (n + 3) (cons true (rep (t + 4) [true, false] R)))
      (C (cons false (P (n + 6) (cons true (P k Z)))) (t + 1) R) :=
  reach_of (a_one k n t Z R) (by
    rw [show P (n + 6) (cons true (P k Z)) = P 2 (P (n + 3) (P 1 (cons true (P k Z)))) by
      rw [P_add, P_add]; congr 1; omega]
    rfl)

theorem go_A_blank (Z : Tape) (k n : Nat) : Reach (A Z (k + 1) (n + 5) blank) (F Z blank (k + n + 7) 11) :=
  reach_of (a_blank k n Z) (by
    refine (start11 (P 1 (P (n + 5) (P (k + 1) Z)))).trans ?_
    rw [P_add, P_add, show 1 + (n + 5) + (k + 1) = k + n + 7 by omega]
    rfl)

/-- The journey from `C` and from `A`, by induction on the runs that are left. -/
theorem journey (l : List (Bool × Nat)) (hl : ∀ x ∈ l, 7 ≤ x.2) :
    (∀ Z k, 3 ≤ k → Reach (C Z k (right l)) (F (atC Z k l).1 blank (atC Z k l).2 11)) ∧
    (∀ Z k n, 1 ≤ k → 5 ≤ n → Reach (A Z k n (right l)) (F (atA Z k n l).1 blank (atA Z k n l).2 11)) := by
  induction l with
  | nil =>
    constructor
    · intro Z k hk
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      exact go_C_blank Z k
    · intro Z k n hk hn
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
      have h := go_A_blank Z k n
      rw [show k + n + 7 = k + 1 + (n + 5) + 1 by omega] at h
      exact h
  | cons x l ih =>
    obtain ⟨b, s⟩ := x
    obtain ⟨ihC, ihA⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    have hs : 7 ≤ s := hl (b, s) (List.mem_cons_self ..)
    obtain ⟨s, rfl⟩ : ∃ j, s = j + 7 := ⟨s - 7, by omega⟩
    constructor
    · intro Z k hk
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      cases b with
      | true => exact (go_C_one Z (right l) k (s + 5)).join (ihC _ (s + 6) (by omega))
      | false => exact (go_C_zero Z (right l) k (s + 6)).join (ihA _ _ (s + 8) (by omega) (by omega))
    · intro Z k n hk hn
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
      cases b with
      | true => exact (go_A_one Z (right l) k n (s + 3)).join (ihC _ (s + 4) (by omega))
      | false => exact (go_A_zero Z (right l) k n (s + 4)).join (ihA _ (n + 5) (s + 6) (by omega) (by omega))

/-- With only blank on the left all runs are carried over and a new chain starts. -/
theorem carry_all (r : Nat) (hr : 3 ≤ r) (l : List (Bool × Nat)) (hl : ∀ x ∈ l, 7 ≤ x.2) :
    Reach (F blank (right l) 0 r) (F (atC blank r l).1 blank (atC blank r l).2 11) := by
  obtain ⟨r, rfl⟩ : ∃ j, r = j + 2 := ⟨r - 2, by omega⟩
  exact (go_start r (right l)).join ((journey l hl).1 blank (r + 2) hr)

/-- The table for two and three runs, read off from `atC`. -/
example (r s t : Nat) :
    atC blank r [(false, s)] = (blank, r + (s + 1) + 1) ∧
    atC blank r [(true, s + 2)] = (cons false (P (r + 1) blank), s) ∧
    atC blank r [(false, s), (false, t + 1)] = (cons true (P (r - 1) blank), s + 1 + 2 + t + 1) ∧
    atC blank r [(true, s + 1), (false, t)] = (cons false (P (r + 1) blank), s + (t + 1) + 1) ∧
    atC blank r [(false, s), (true, t + 4)] = (cons false (P (s + 1 + 3) (cons true (P (r - 1) blank))), t) ∧
    atC blank r [(true, s + 1), (true, t + 2)] = (cons false (P (s + 1) (cons false (P (r + 1) blank))), t) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end H131324
