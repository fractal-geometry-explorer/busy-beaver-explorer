import LongRun

/-!
# The map on sizes: one passage past a marker as one operation

At most turns of a long run the state is `(C, 2 :: 1^x :: m :: W, 1^b :: ...)`: a marker 3, a block of `x` groups 110, the next
marker, and on the other side a block of `b` groups 110.  With `b = 4k + r`:

* `k < x` (`stop0` ... `stop3`): the block `b` is used up.  The gap `x` is cut into `5k`, `5k + 2`, `5k + 3`, `5k + 5` digits
  (for `r` = 0, 1, 2, 3), a new marker (6, 6, 3, 3) and the `x - k - 1` digits that are left; for odd `r` the next block on the
  other side loses a digit.
* `k ≥ x`, `m = 3j + 2` and `b ≥ 4x + 2j + 6` (`pass`): the gap and the marker are used up.  The other side gets the block `5x + m + 5` and,
  behind it, what is left of `b`.

`sig` is this map on runs of equal numbers.  `long_steps` runs it (and `rstep` where it does not apply).
-/

set_option autoImplicit false

namespace H41716

open TM

theorem back_three (a : Nat) (Y R : List Nat) : Go (a + 2) (.B, Y, ones a (3 :: R)) (.C, 2 :: ones a (bump Y), R) := by
  have h : Go 2 (.B, seat a Y, 3 :: R) (.C, 2 :: bump (seat a Y), R) := Go.run rfl
  rw [bump_seat] at h
  exact (b_run a Y _).trans h

theorem back_two (a : Nat) (Y R : List Nat) :
    Go (a + 5) (.B, Y, ones a (2 :: 2 :: 1 :: R)) (.C, 2 :: ones (a + 2) (bump Y), R) := by
  have h : Go 5 (.B, seat a Y, 2 :: 2 :: 1 :: R) (.C, 2 :: 1 :: 1 :: bump (seat a Y), R) := Go.run rfl
  rw [bump_seat] at h
  exact (b_run a Y _).trans h

theorem stop0 (a : Nat) (W R : List Nat) :
    Go 0 (.C, ones a (2 :: 1 :: W), 2 :: R) (.C, 2 :: ones a (5 :: W), R) :=
  ((turn2 a 1 W _).trans (back_three a _ R)).weaken (Nat.zero_le _)

theorem stop1 (a : Nat) (W R : List Nat) :
    Go 0 (.C, ones a (2 :: 1 :: W), 1 :: 2 :: 1 :: R) (.C, 2 :: ones (a + 2) (5 :: W), R) :=
  ((turn2 a 1 W _).trans (back_two a _ R)).weaken (Nat.zero_le _)

theorem stop2 (a : Nat) (W R : List Nat) :
    Go 0 (.C, ones a (2 :: 1 :: W), 1 :: 1 :: 2 :: R) (.C, 2 :: ones (a + 3) (2 :: W), R) := by
  have h := (eat2 a 1 W (2 :: R)).trans ((turn3 (a + 2) 2 W _).trans (back_three (a + 2) _ R))
  rw [show ones (a + 2) (bump (0 :: 2 :: W)) = ones (a + 3) (2 :: W) from ones_far _ _] at h
  exact h.weaken (Nat.zero_le _)

theorem stop3 (a : Nat) (W R : List Nat) :
    Go 0 (.C, ones a (2 :: 1 :: W), 1 :: 1 :: 1 :: 2 :: 1 :: R) (.C, 2 :: ones (a + 5) (2 :: W), R) := by
  have h := (eat2 a 1 W (1 :: 2 :: 1 :: R)).trans ((turn3 (a + 2) 2 W _).trans (back_two (a + 2) _ R))
  rw [show ones (a + 2 + 2) (bump (0 :: 2 :: W)) = ones (a + 5) (2 :: W) from ones_far _ _] at h
  exact h.weaken (Nat.zero_le _)

theorem wear (j a : Nat) (W R : List Nat) :
    Go 0 (.C, ones a ((3 * j) :: W), ones (2 * j) R) (.C, ones (a + 3 * j) (0 :: W), R) := by
  induction j generalizing a with
  | zero => exact Go.refl _
  | succ j ih =>
    have h := (eat3 a (3 * j) W (ones (2 * j) R)).trans (ih (a + 3))
    rw [show a + 3 + 3 * j = a + 3 * (j + 1) by omega] at h
    exact h.weaken (Nat.zero_le _)

/-- **A passage past the marker `3j + 2`** (as a digit: `3j + 3`). -/
theorem pass (j a c : Nat) (W R : List Nat) :
    Go 0 (.C, ones a (2 :: (3 * j + 2) :: c :: W), ones (2 * j + 6) R)
      (.C, 2 :: c :: W, ones (a + 3 * j + 7) (bump R)) := by
  have w := wear (j + 2) (a + 2) (c :: W) R
  rw [show a + 2 + 3 * (j + 2) = a + 3 * j + 7 + 1 by omega] at w
  have h := (eat2 a (3 * j + 2) (c :: W) (ones (2 * (j + 2)) R)).trans (w.trans (reflect (a + 3 * j + 7) c W R))
  exact h.weaken (Nat.zero_le _)

/-- A block of `n` groups 110 in front, without a look at what follows. -/
def block (n : Nat) (X : Runs) : Runs := if n = 0 then X else (1, n - 1) :: X

theorem ex_block (n : Nat) (X : Runs) : ex (block n X) = ones n (ex X) := by
  unfold block
  split
  · next h => rw [h]; rfl
  · next h => rw [ex_ones, Nat.sub_add_cancel (by omega)]

/-- The map on sizes, on runs; `none` where it does not apply. -/
def sig (L R : Runs) : Option (Runs × Runs) :=
  match L, R with
  | (2, 0) :: (1, x) :: L, (1, b) :: R =>
    let b := b + 1
    let k := b / 4
    if k ≤ x then
      match b % 4, R with
      | 0, (2, 0) :: R => some ((2, 0) :: block (5 * k) ((5, 0) :: block (x - k) L), R)
      | 1, (2, 0) :: (1, c) :: R => some ((2, 0) :: block (5 * k + 2) ((5, 0) :: block (x - k) L), block c R)
      | 2, (2, 0) :: R => some ((2, 0) :: block (5 * k + 3) ((2, 0) :: block (x - k) L), R)
      | 3, (2, 0) :: (1, c) :: R => some ((2, 0) :: block (5 * k + 5) ((2, 0) :: block (x - k) L), block c R)
      | _, _ => none
    else
      match L with
      | (m, 0) :: (c, d) :: L =>
        let u := 4 * x + (2 * (m / 3) + 10)
        if m % 3 = 2 ∧ u ≤ b then
          some ((2, 0) :: (c, d) :: L, block (5 * x + (m + 10)) (rbump (block (b - u) R)))
        else none
      | _ => none
  | _, _ => none

theorem split_ones {a b c : Nat} (X : List Nat) (h : a = b + c) : ones a X = ones b (ones c X) := by rw [ones_add, h]

theorem ex_cons (v : Nat) (X : Runs) : ex ((v, 0) :: X) = v :: ex X := rfl

theorem sig_go {L R L' R' : Runs} (h : sig L R = some (L', R')) : Go 0 (.C, ex L, ex R) (.C, ex L', ex R') := by
  unfold sig at h
  split at h
  · next x L b R =>
    simp only at h
    split at h
    · next hk =>
      have e := fun Y => eat ((b + 1) / 4) 0 (ones (x + 1 - (b + 1) / 4) (ex L)) Y
      have hx : ones (x + 1) (ex L) = ones ((b + 1) / 4) (ones (x + 1 - (b + 1) / 4) (ex L)) := split_ones _ (by omega)
      have hx' : ones (x + 1 - (b + 1) / 4) (ex L) = 1 :: ones (x - (b + 1) / 4) (ex L) := by
        rw [show x + 1 - (b + 1) / 4 = (x - (b + 1) / 4) + 1 by omega]; rfl
      have hb : ∀ Y, ones (b + 1) Y = ones (4 * ((b + 1) / 4)) (ones ((b + 1) % 4) Y) := fun Y => split_ones _ (by omega)
      rw [hx'] at e hx
      simp only [Nat.zero_add] at e
      split at h
      · next hr => cases h; simp only [ex_ones, ex_block, ex_cons, hx, hb, hr]; exact ((e _).trans (stop0 _ _ _)).weaken (Nat.zero_le _)
      · next hr => cases h; simp only [ex_ones, ex_block, ex_cons, hx, hb, hr]; exact ((e _).trans (stop1 _ _ _)).weaken (Nat.zero_le _)
      · next hr => cases h; simp only [ex_ones, ex_block, ex_cons, hx, hb, hr]; exact ((e _).trans (stop2 _ _ _)).weaken (Nat.zero_le _)
      · next hr => cases h; simp only [ex_ones, ex_block, ex_cons, hx, hb, hr]; exact ((e _).trans (stop3 _ _ _)).weaken (Nat.zero_le _)
      · cases h
    · split at h
      · next m c d L =>
        split at h
        · next hm =>
          cases h
          obtain ⟨hm, hb⟩ := hm
          generalize hj : m / 3 = j at hb ⊢
          obtain rfl : m = 3 * j + 2 := by omega
          have e := eat (x + 1) 0 (ex ((3 * j + 2, 0) :: (c, d) :: L)) (ones (2 * j + 6) (ones (b + 1 - (4 * x + (2 * j + 10))) (ex R)))
          have p := pass j (0 + 5 * (x + 1)) c (List.replicate d c ++ ex L) (ones (b + 1 - (4 * x + (2 * j + 10))) (ex R))
          have h := e.trans p
          simp only [ones_add] at h
          rw [show 4 * (x + 1) + (2 * j + 6 + (b + 1 - (4 * x + (2 * j + 10)))) = b + 1 by omega,
            show 0 + 5 * (x + 1) + 3 * j + 7 = 5 * x + (3 * j + 2 + 10) by omega] at h
          simp only [ex_two, ex_ones, ex_block, ex_rbump]
          exact h.weaken (Nat.zero_le _)
        · cases h
      · cases h
  · cases h

/-- The map on sizes where it applies, else one operation of `LongRun.lean`. -/
def fast (s : RS) : Option RS :=
  match s with
  | ⟨.C, L, R, t⟩ => match sig L R with
    | some (L', R') => some ⟨.C, L', R', t⟩
    | none => rstep ⟨.C, L, R, t⟩
  | s => rstep s

theorem fast_counts {s s' : RS} (h : fast s = some s') : Counts s s' := by
  unfold fast at h
  split at h
  · split at h
    · next e => cases h; exact ⟨0, rfl, sig_go e⟩
    · exact rstep_counts h
  · exact rstep_counts h

def frun : Nat → RS → Option RS
  | 0, s => some s
  | n + 1, s => match fast s with
    | none => none
    | some s' => frun n s'

theorem frun_counts {n : Nat} {s s' : RS} (h : frun n s = some s') : Counts s s' := by
  induction n generalizing s with
  | zero => cases h; exact ⟨0, rfl, Go.refl _⟩
  | succ n ih =>
    unfold frun at h
    split at h
    · cases h
    · next e =>
      obtain ⟨u, hu, g⟩ := fast_counts e
      obtain ⟨v, hv, g'⟩ := ih h
      exact ⟨u + v, by omega, g.trans g'⟩

def freaches (n T : Nat) : Bool :=
  match frun n first with
  | none => false
  | some s => decide (T ≤ s.t)

theorem steps_of_freaches {n T : Nat} (h : freaches n T = true) : ∃ t c, T ≤ t ∧ steps t init = some c := by
  unfold freaches at h
  split at h
  · cases h
  · next s e =>
    obtain ⟨u, hu, m, hm, g⟩ := frun_counts e
    obtain ⟨t, c, ht, hc, _⟩ := alive g
    have : T ≤ s.t := of_decide_eq_true h
    have : first.t = 0 := rfl
    exact ⟨t, c, by omega, hc⟩

/-! ## The deep carries that halt, for every mark `3j + 2` -/

/-- A tail one longer than the gap and the mark can take, and the gap of such a parity that an odd block is left: the machine halts. -/
theorem carry_halts (j x y : Nat) (L : List Nat) (ho : (x + j) % 2 = 1) (h : 5 * x + 3 * j + 8 < 4 * y) :
    Stops (Carry (4 * x + 2 * j + 7) x (3 * j + 2) y L) := by
  obtain ⟨t, g⟩ := to_mark (2 * (j + 2)) x (3 * j + 2) y L
  rw [show 4 * x + 2 * (j + 2) + 3 = 4 * x + 2 * j + 7 by omega, show 3 * j + 2 + 4 = 3 * (j + 2) by omega] at g
  refine Stops.pre g (Stops.pre (wear _ _ _ _) ?_)
  rw [show 5 * x + 2 + 3 * (j + 2) = 5 * x + 3 * j + 7 + 1 by omega]
  cases y with
  | zero => omega
  | succ y =>
    refine Stops.pre (reflect _ 1 _ _) ?_
    have := odd_halts (5 * x + 3 * j + 8) (y + 1) (by omega) h L
    rw [← ones_far (5 * x + 3 * j + 7) []] at this
    exact this

/-- The same with a tail two longer and the other parity. -/
theorem carry_halts' (j x y : Nat) (L : List Nat) (he : (x + j) % 2 = 0) (h : 5 * x + 3 * j + 7 < 4 * y) :
    Stops (Carry (4 * x + 2 * j + 8) x (3 * j + 2) y L) := by
  obtain ⟨t, g⟩ := to_mark (2 * (j + 2) + 1) x (3 * j + 2) y L
  rw [show 4 * x + (2 * (j + 2) + 1) + 3 = 4 * x + 2 * j + 8 by omega, show 3 * j + 2 + 4 = 3 * (j + 2) by omega,
    ← ones_add (2 * (j + 2)) 1] at g
  refine Stops.pre g (Stops.pre (wear _ _ _ _) ?_)
  rw [show 5 * x + 2 + 3 * (j + 2) = 5 * x + 3 * j + 7 + 1 by omega]
  cases y with
  | zero => omega
  | succ y => exact Stops.pre (reflect _ 1 _ _) (odd_halts' (5 * x + 3 * j + 7) (y + 1) (by omega) h L)

end H41716
#print axioms H41716.steps_of_freaches
#print axioms H41716.carry_halts
