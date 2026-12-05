import Machine

/-! # 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD: the exact sweep map in the bulk

This is the table of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC with its states renamed (its D is A here, its C is D).
Write the tape left of the head as a list of numbers: `blk k` is the run `1^(3k+2)` followed by one `0`, and the
list is read nearest the head first.  A **round trip** starts with the head in `A` on a gap of three or more `0`s,
just right of a tail `1^(3j+1)`; it ends with the head in `A` three cells further right, just right of a tail `1`.

`Wrel S j S' n` is the recursive map of `py/sweepmap.py` (lists nearest first):

* `W(0 :: x :: Q, j) = 0^j ++ (x+2) :: Q`, in `21 + 6j` steps;
* `W((m+1) :: x :: Q, j) = 0^j ++ 1 :: S_m`, where `S_0 = W(Q, x+1)` and `S_(i+1) = W(S_i, 0)`, in the sum of the
  inner steps plus `21 + 9(m+1) + 6j`.

`round_trip` proves that whenever `Wrel S j S' n` holds, the machine really goes from the first tape to the second
in exactly `n` steps, for every tape `L` further left and `R` further right.  Everything the recursion does not
reach is part of `L`; when the recursion would need the left end of the tape, `Wrel` simply does not hold, so the
theorem says nothing there.  No halting configuration is met in a round trip covered by `Wrel`.
-/

namespace H167030

open TM

/-- One block: `1^(3k+2)` then a `0` (nearest the head first: the `0`, then the ones). -/
def blk (k : Nat) (X : Tape) : Tape := cons false (rep (3 * k + 2) [true] X)

/-- A list of blocks, nearest the head first. -/
def encR : List Nat → Tape → Tape
  | [], X => X
  | k :: S, X => blk k (encR S X)

/-- `j` zero blocks (`1^2 0` each) in front of a list. -/
def zeros (j : Nat) : List Nat := List.replicate j 0

theorem encR_zeros (j : Nat) (T : List Nat) (X : Tape) :
    encR (zeros j ++ T) X = rep j [false, true, true] (encR T X) := by
  induction j with
  | zero => rfl
  | succ j ih => show blk 0 (encR (zeros j ++ T) X) = _; rw [ih]; rfl

/-- The sum `f 0 + … + f (k-1)`. -/
def nsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => nsum f k + f k

/-- The specification of a round trip. -/
def Wspec (S : List Nat) (j : Nat) (S' : List Nat) (n : Nat) : Prop :=
  ∀ L R : Tape, steps n ⟨rep (3 * j + 1) [true] (encR S L), app [false, false, false] R, .A⟩ =
    some ⟨cons true (encR S' L), R, .A⟩

/-- The recursive map, as a relation (it is a function where it holds). -/
inductive Wrel : List Nat → Nat → List Nat → Nat → Prop
  | zero (Q : List Nat) (x j : Nat) : Wrel (0 :: x :: Q) j (zeros j ++ (x + 2) :: Q) (21 + 6 * j)
  | succ (Q : List Nat) (x m j : Nat) (S : Nat → List Nat) (n : Nat → Nat) :
      Wrel Q (x + 1) (S 0) (n 0) → (∀ i, i < m → Wrel (S i) 0 (S (i + 1)) (n (i + 1))) →
      Wrel ((m + 1) :: x :: Q) j (zeros j ++ 1 :: S m)
        (n 0 + nsum (fun i => n (i + 1)) m + 21 + 9 * (m + 1) + 6 * j)

/-! ## The pieces of a round trip -/

theorem c_ones (k : Nat) (L R : Tape) :
    steps k ⟨rep k [true] L, app [true] R, .D⟩ = some ⟨L, app [true] (rep k [true] R), .D⟩ := by
  have h := cross_l trans (s := 1) (q := St.D) (u := [true]) (w := [true]) (v := [true])
    (fun _ _ => rfl) k L R
  simpa using h

theorem c_erase (k : Nat) (L R : Tape) :
    steps (3 * k) ⟨rep k [true] L, cons false R, .D⟩ = some ⟨L, cons false (rep k [false] R), .D⟩ := by
  have h := cross_l trans (s := 3) (q := St.D) (u := [false]) (w := [true]) (v := [false])
    (fun _ _ => rfl) k L R
  exact steps_congr trans (by omega) h

theorem d_mode (k : Nat) (L R : Tape) :
    steps (3 * k) ⟨L, rep k [true, true, true] R, .A⟩ = some ⟨rep k [true, false, true] L, R, .A⟩ := by
  have h := cross_r trans (s := 3) (q := St.A) (u := []) (w := [true, true, true]) (v := [true, false, true])
    (fun _ _ => rfl) k L R
  simp only [app_nil] at h
  exact steps_congr trans (Nat.mul_comm k 3) h

theorem rep_ones_split (a b : Nat) (X : Tape) : rep (a + b) [true] X = rep a [true] (rep b [true] X) :=
  rep_add a b [true] X

theorem rep_three (X : Tape) (w : List Bool) : rep 3 w X = app w (app w (app w X)) := rfl

/-- Descent: the head fills three cells, runs left over the tail, erases the block `m` and joins the block `x` to
the tail; it stops in `D` at the start of the erased gap. -/
theorem descent (m x j : Nat) (Z R : Tape) :
    steps (15 + 9 * m + 3 * j)
      ⟨rep (3 * j + 1) [true] (blk m (blk x Z)), app [false, false, false] R, .A⟩ =
      some ⟨rep (3 * (x + 1) + 1) [true] Z, rep (3 * m + 2) [false] (rep (3 * j + 4) [true] R), .A⟩ := by
  -- D, A, B write three ones and turn left in C
  have h1 : steps 3 ⟨rep (3 * j + 1) [true] (blk m (blk x Z)), app [false, false, false] R, .A⟩ =
      some ⟨cons true (rep (3 * j + 1) [true] (blk m (blk x Z))), app [true, true] R, .D⟩ := rfl
  -- C crosses the 3j+2 ones of the tail
  have e1 : cons true (rep (3 * j + 1) [true] (blk m (blk x Z))) = rep (3 * j + 2) [true] (blk m (blk x Z)) := rfl
  have h2 := c_ones (3 * j + 2) (blk m (blk x Z)) (app [true] R)
  -- one more step onto the separator
  have h3 : steps 1 ⟨blk m (blk x Z), app [true] (rep (3 * j + 2) [true] (app [true] R)), .D⟩ =
      some ⟨rep (3 * m + 2) [true] (blk x Z),
        cons false (cons true (rep (3 * j + 2) [true] (app [true] R))), .D⟩ := rfl
  -- erase block m
  have h4 := c_erase (3 * m + 2) (blk x Z) (cons true (rep (3 * j + 2) [true] (app [true] R)))
  -- `0 C>0` becomes `1 1 D>`
  have h5 : steps 3 ⟨blk x Z, cons false (rep (3 * m + 2) [false]
        (cons true (rep (3 * j + 2) [true] (app [true] R)))), .D⟩ =
      some ⟨cons true (cons true (rep (3 * x + 2) [true] Z)), rep (3 * m + 2) [false]
        (cons true (rep (3 * j + 2) [true] (app [true] R))), .A⟩ := rfl
  have eR : cons true (rep (3 * j + 2) [true] (app [true] R)) = rep (3 * j + 4) [true] R := by
    show rep (3 * j + 2 + 1) [true] (app [true] R) = _
    rw [rep_app_comm]
  have eL : cons true (cons true (rep (3 * x + 2) [true] Z)) = rep (3 * (x + 1) + 1) [true] Z := rfl
  rw [e1] at h1
  have := steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans h1 h2) h3) h4) h5
  rw [eR, eL] at this
  exact steps_congr trans (by omega) this

/-- Finalize: two cells of gap left, then the outer tail; the head writes them, crosses the tail in `D` and
leaves block `a+1`, then `j` zero blocks, then a tail `1`. -/
theorem finalize (a j : Nat) (X R : Tape) :
    steps (6 + 3 * j) ⟨rep (3 * a + 1) [true] X, rep 2 [false] (rep (3 * j + 4) [true] R), .A⟩ =
      some ⟨cons true (encR (zeros j ++ [a + 1]) X), R, .A⟩ := by
  have eR : rep (3 * j + 4) [true] R = app [true] (rep (j + 1) [true, true, true] R) := by
    have : ∀ k, rep (3 * k) [true] R = rep k [true, true, true] R := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [show 3 * (k + 1) = 3 + 3 * k by omega, rep_add, ih]; rfl
    rw [show 3 * j + 4 = 1 + 3 * (j + 1) by omega, rep_add, this]; rfl
  rw [eR]
  have h1 : steps 3 ⟨rep (3 * a + 1) [true] X, rep 2 [false] (app [true] (rep (j + 1) [true, true, true] R)), .A⟩ =
      some ⟨cons true (cons true (cons true (rep (3 * a + 1) [true] X))), rep (j + 1) [true, true, true] R, .A⟩ := rfl
  have h2 := d_mode (j + 1) (cons true (cons true (cons true (rep (3 * a + 1) [true] X)))) R
  have h := steps_seq trans h1 h2
  have e : rep (j + 1) [true, false, true] (cons true (cons true (cons true (rep (3 * a + 1) [true] X)))) =
      cons true (encR (zeros j ++ [a + 1]) X) := by
    rw [encR_zeros]
    show rep (j + 1) [true, false, true] _ = cons true (rep j [false, true, true] (blk (a + 1) X))
    have hb : blk (a + 1) X = cons false (cons true (cons true (cons true (cons true (rep (3 * a + 1) [true] X))))) := rfl
    rw [hb]
    have : ∀ k (Y : Tape), rep (k + 1) [true, false, true] Y = cons true (rep k [false, true, true] (cons false (cons true Y))) := by
      intro k; induction k with
      | zero => intro Y; rfl
      | succ k ih => intro Y; rw [rep_succ, ih]; rfl
    rw [this]
  rw [e] at h
  exact steps_congr trans (by omega) h

theorem gap_split (r : Nat) (X : Tape) :
    rep (3 * (r + 1) + 2) [false] X = app [false, false, false] (rep (3 * r + 2) [false] X) := by
  rw [show 3 * (r + 1) + 2 = 3 + (3 * r + 2) by omega, rep_add]; rfl

/-- The round trip theorem. -/
theorem round_trip {S : List Nat} {j : Nat} {S' : List Nat} {n : Nat} (h : Wrel S j S' n) : Wspec S j S' n := by
  induction h with
  | zero Q x j =>
    intro L R
    have h1 := descent 0 x j (encR Q L) R
    have h2 := finalize (x + 1) j (encR Q L) R
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at h1
    have := steps_seq trans h1 h2
    have e : encR (zeros j ++ [x + 1 + 1]) (encR Q L) = encR (zeros j ++ (x + 2) :: Q) L := by
      rw [encR_zeros, encR_zeros]; rfl
    rw [e] at this
    exact steps_congr trans (by omega) this
  | succ Q x m j S n _ _ ih0 ihs =>
    intro L R
    -- descent
    have h1 := descent (m + 1) x j (encR Q L) R
    -- first inner call
    have h2 := ih0 L (rep (3 * m + 2) [false] (rep (3 * j + 4) [true] R))
    rw [← gap_split] at h2
    -- the chain of m further calls
    have chain : ∀ k, k ≤ m → steps (nsum (fun i => n (i + 1)) k)
        ⟨cons true (encR (S 0) L), rep (3 * m + 2) [false] (rep (3 * j + 4) [true] R), .A⟩ =
        some ⟨cons true (encR (S k) L), rep (3 * (m - k) + 2) [false] (rep (3 * j + 4) [true] R), .A⟩ := by
      intro k
      induction k with
      | zero => intro _; simp [nsum]
      | succ k ihk =>
        intro hk
        have a := ihk (by omega)
        have b := ihs k (by omega) L (rep (3 * (m - (k + 1)) + 2) [false] (rep (3 * j + 4) [true] R))
        rw [← gap_split, show m - (k + 1) + 1 = m - k by omega] at b
        exact steps_seq trans a b
    have h3 := chain m (Nat.le_refl m)
    rw [Nat.sub_self] at h3
    have h4 := finalize 0 j (encR (S m) L) R
    have := steps_seq trans (steps_seq trans (steps_seq trans h1 h2) h3) h4
    have e : encR (zeros j ++ [0 + 1]) (encR (S m) L) = encR (zeros j ++ 1 :: S m) L := by
      rw [encR_zeros, encR_zeros]; rfl
    rw [e] at this
    exact steps_congr trans (by omega) this

end H167030
