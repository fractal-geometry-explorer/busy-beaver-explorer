import WholeTrip

/-!
# Many round trips at once, on big numbers

The tape is a `Nat`: bit `i` is the cell `i` places right of the blank cell the head stands on when a trip starts. All programs here
return `none` when a check fails, and are proved correct for every input.

* `nxt`: one ordinary trip, about 20 operations on the whole number.
* `cuts M B sub`: `B` trips. It leaves out the middle of every long stretch whose 0s lie in one class mod 3 (`cut_run`, `Cut.lean`), lets `sub` do the
  trips on the short tape, reads from the log of turns how many trips crossed each cut, and puts the middle back with `linN`.
* `run M k`: `B0 * RR ^ k` trips, as `RR` times `run (k - 1)` on the shortened tape.
* `tok`: a trip that meets a lone 1 before its turn. The part behind it is run cell by cell (`suf`); this happens only near the right end.
* `far`: the run from blank tape. `far_ok`: if it returns true, the machine makes `N` steps without halting.
-/

namespace H696

open TM

/-! ## Programs -/

/-- Lowest 0 of `x`. -/
def lz (x : Nat) : Nat := (x ^^^ (x + 1)).log2

/-- `1` in the bits `0, 3, ..., 3 k - 3`. -/
def msk (k : Nat) : Nat := (2 ^ (3 * k) - 1) / 7

/-- One ordinary trip: the new tape and the turn. -/
def nxt (c : Nat) : Option (Nat × Nat) :=
  let s := c >>> 1
  let x := c ||| s
  let m := x ^^^ (x + 1)
  let v := s &&& m
  if c % 2 = 0 ∧ v &&& (c ||| (s >>> 1)) = v then
    let m1 := m + 1
    some (2 * (c ^^^ (((c &&& m) ||| (3 * m1)) >>> 3) ^^^ (m + m1)), m.log2)
  else none

/-- `n` trips one by one. -/
def plain : Nat → Nat → Nat → Option (Nat × List Nat)
  | 0, _, c => some (c, [])
  | n + 1, r, c => match nxt c with
    | none => none
    | some (c', Q) => match plain n (r - 1) c' with
      | none => none
      | some (c2, l) => some (c2, (Q + r) :: l)

/-- `n` times the linear rule with shift `s` on the low `w` bits. -/
def linN (w : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, x, _, _ => x
  | f + 1, x, n, s =>
    if n = 0 then x else linN w f (if n % 2 = 1 then x ^^^ (x >>> s) ^^^ (2 ^ w - 1) else x) (n / 2) (2 * s)

def cuts (M B : Nat) (sub : Nat → Nat → Option (Nat × List Nat)) : Nat → Nat → Nat → Nat → Option (Nat × List Nat)
  | 0, _, r, c => sub r c
  | f + 1, s, r, c =>
    if c >>> s = 0 then sub r c else
    let z := s + lz (c >>> s)
    let e := lz ((c >>> z) ||| M)
    if e < 9 * B + 30 then cuts M B sub f (z + e) r c else
    let p := z + 3 * B + 6
    let len := (e - 6 * B - 12) / 3 * 3
    match cuts M B sub f (z + e - len) r ((c % 2 ^ p) ||| ((c >>> (p + len)) <<< p)) with
    | none => none
    | some (c2, l) =>
      let n := l.countP fun q => !decide (q < p + r)
      let a := z + 6
      let x := linN (len + 6 * B) n ((c >>> a) % 2 ^ (len + 6 * B)) n 3 % 2 ^ (len + 3 * B)
      some ((c2 % 2 ^ (a + B)) ||| ((x ||| ((c2 >>> (p + B)) <<< (len + 3 * B))) <<< (a + B)),
        l.map fun q => if q < p + r then q else q + len)

/-- `k` times the program `g` of `B` trips. -/
def rpt (g : Nat → Nat → Option (Nat × List Nat)) (B : Nat) : Nat → Nat → Nat → Option (Nat × List Nat)
  | 0, _, c => some (c, [])
  | k + 1, r, c => match g r c with
    | none => none
    | some (c1, l1) => match rpt g B k (r - B) c1 with
      | none => none
      | some (c2, l2) => some (c2, l1 ++ l2)

def B0 : Nat := 128
def RR : Nat := 8
/-- At most this many stretches are looked at. -/
def FC : Nat := 400

/-- `B0 * RR ^ k` trips. -/
def run' (M : Nat) : Nat → Nat → Nat → Option (Nat × List Nat)
  | 0, r, c => cuts M B0 (plain B0) FC 0 r c
  | k + 1, r, c => cuts M (B0 * RR ^ (k + 1)) (fun r c => rpt (run' (M % 2 ^ (c.log2 + 9)) k) (B0 * RR ^ k) RR r c) FC 0 r c

/-- One step on two numbers: left and right half tape. The flag says that the head moved right. -/
def stp (l r : Nat) : St → Option (Bool × Nat × Nat × St)
  | .A => if r % 2 = 0 then some (true, 2 * l + 1, r / 2, .B) else some (false, l / 2, 2 * (2 * (r / 2) + 1) + l % 2, .B)
  | .B => if r % 2 = 0 then some (false, l / 2, 2 * (2 * (r / 2) + 1) + l % 2, .C) else some (true, 2 * l, r / 2, .D)
  | .C => if r % 2 = 0 then some (false, l / 2, 2 * (2 * (r / 2)) + l % 2, .E) else some (false, l / 2, 2 * (2 * (r / 2) + 1) + l % 2, .A)
  | .D => if r % 2 = 0 then some (true, 2 * l, r / 2, .F) else some (true, 2 * l + 1, r / 2, .A)
  | .E => if r % 2 = 0 then some (false, l / 2, 2 * (2 * (r / 2) + 1) + l % 2, .E) else some (false, l / 2, 2 * (2 * (r / 2)) + l % 2, .A)
  | .F => if r % 2 = 0 then none else some (true, 2 * l, r / 2, .B)

/-- Run the rest of a tape, `d` of its cells left of the head, until the head leaves it to the left in the state for `1 1 b`. -/
def suf : Nat → Nat → Nat → Nat → St → Option (Bool × Nat)
  | 0, _, _, _, _ => none
  | f + 1, d, l, r, q => match stp l r q with
    | none => none
    | some (true, l', r', q') => suf f (d + 1) l' r' q'
    | some (false, l', r', q') => match d with
      | 0 => if q' = .E then some (true, r' / 2) else if q' = .C then some (false, r' / 2) else none
      | d + 1 => suf f d l' r' q'

/-- One trip whose sweep may meet a lone 1. -/
def tok (c : Nat) : Option (Nat × Nat) :=
  let s := c >>> 1
  let x := c ||| s
  let m := x ^^^ (x + 1)
  let v := s &&& m
  let bad := v ^^^ (v &&& (c ||| (s >>> 1)))
  let i := if bad = 0 then m.log2 else (bad ^^^ (bad - 1)).log2
  let P := 2 ^ (i + 1)
  let w := c % P
  let t := w >>> 1
  if c % 2 = 0 ∧ w < 2 ^ i ∧ (w ||| t) % 2 ^ i = 2 ^ i - 1 ∧ t &&& (w ||| (w >>> 2)) = t then
    match suf (10 * c.log2 + 10000) 0 0 (c >>> (i + 1)) .B with
    | none => none
    | some (b, S) =>
      let a := w ||| ((3 + 4 * b.toNat) <<< (i + 1))
      some (2 * ((w ^^^ (a >>> 3) ^^^ (P - 1)) % P ||| (S <<< (i + 1))), 2 * i)
  else none

/-- The largest block of trips that goes through: new tape, number of trips, lower bound for the steps. -/
def tryk (c : Nat) : Nat → Option (Nat × Nat × Nat)
  | 0 => match run' (msk (c.log2 / 3 + 9)) 0 B0 c with
    | some (c', l) => some (c', B0, cost B0 0 l)
    | none => match nxt c with
      | some (c', Q) => some (c', 1, 2 * Q + 3)
      | none => match tok c with
        | some (c', n) => some (c', 1, n)
        | none => none
  | k + 1 => match run' (msk (c.log2 / 3 + 9)) (k + 1) (B0 * RR ^ (k + 1)) c with
    | some (c', l) => some (c', B0 * RR ^ (k + 1), cost (B0 * RR ^ (k + 1)) 0 l)
    | none => tryk c k

/-- `t` trips and at least `n` steps done; stop at `N` steps. -/
def go (N : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, n => n
  | f + 1, c, t, n => if N ≤ n then n else
    match tryk c ((t / (400 * B0) + 1).log2 / 3) with
    | none => n
    | some (c', t', n') => go N f c' (t + t') (n + n')

def far (N : Nat) : Bool := decide (N ≤ go N N 0 0 0)

/-! ## Bits -/

theorem tb_two (x i : Nat) : (2 * x).testBit (i + 1) = x.testBit i := by
  rw [Nat.testBit_add_one, Nat.mul_div_cancel_left x (by omega)]

theorem tb_two0 (x : Nat) : (2 * x).testBit 0 = false := by simp

theorem tb_even {c : Nat} (h : c % 2 = 0) : c.testBit 0 = false := by
  rw [Nat.testBit_zero]; exact decide_eq_false (by omega)

/-- `x xor (x + 1)` has its 1s up to the lowest 0 of `x`. -/
theorem carry_bit : ∀ (i x : Nat), (x ^^^ (x + 1)).testBit i = true ↔ ∀ j, j < i → x.testBit j = true := by
  intro i
  induction i with
  | zero =>
    intro x
    refine ⟨fun _ j hj => absurd hj (Nat.not_lt_zero j), fun _ => ?_⟩
    rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have : (x + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (x + 1) % 2 = 0 := by omega
      simp [h, this]
  | succ i ih =>
    intro x
    rw [Nat.testBit_xor, Nat.testBit_add_one, Nat.testBit_add_one]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [show (x + 1) / 2 = x / 2 by omega, Bool.xor_self]
      refine ⟨fun h => (by cases h), fun hh => ?_⟩
      have := hh 0 (by omega); rw [tb_even h] at this; exact this
    · rw [show (x + 1) / 2 = x / 2 + 1 by omega, ← Nat.testBit_xor, ih]
      constructor
      · intro hh j hj
        match j with
        | 0 => rw [Nat.testBit_zero]; exact decide_eq_true h
        | j + 1 => rw [Nat.testBit_add_one]; exact hh j (by omega)
      · intro hh j hj; rw [← Nat.testBit_add_one]; exact hh (j + 1) (by omega)

theorem carry_ne (x : Nat) : x ^^^ (x + 1) ≠ 0 := by
  intro h; have := (carry_bit 0 x).2 (by intro j hj; omega); rw [h] at this; simp at this

theorem lz_below {x i : Nat} (h : i < lz x) : x.testBit i = true :=
  (carry_bit (lz x) x).1 (Nat.testBit_log2 (carry_ne x)) i h

theorem lz_at (x : Nat) : x.testBit (lz x) = false := by
  cases h : x.testBit (lz x) with
  | false => rfl
  | true =>
    have : (x ^^^ (x + 1)).testBit (lz x + 1) = true := (carry_bit _ x).2 (by
      intro j hj
      by_cases hl : j < lz x
      · exact lz_below hl
      · rw [show j = lz x by omega]; exact h)
    have lt : x ^^^ (x + 1) < 2 ^ (lz x + 1) := (Nat.log2_lt (carry_ne x)).1 (Nat.lt_succ_self _)
    rw [Nat.testBit_lt_two_pow lt] at this; cases this

theorem carry_eq (x : Nat) : x ^^^ (x + 1) = 2 ^ (lz x + 1) - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow_sub_one]
  by_cases h : i < lz x + 1
  · rw [decide_eq_true h]; exact (carry_bit i x).2 fun j hj => lz_below (by omega)
  · rw [decide_eq_false h]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ((Nat.log2_lt (carry_ne x)).1 (Nat.lt_succ_self _))
      (Nat.pow_le_pow_right (by omega) (by show lz x + 1 ≤ i; omega)))

theorem msk_succ (k : Nat) : msk (k + 1) = 8 * msk k + 1 := by
  have h : ∀ k, (2 ^ (3 * k) - 1) % 7 = 0 ∧ 1 ≤ 2 ^ (3 * k) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 3 * (k + 1) = 3 * k + 3 by omega, Nat.pow_add]; omega
  have := h k
  unfold msk
  rw [show 3 * (k + 1) = 3 * k + 3 by omega, Nat.pow_add]; omega

/-- `M` has its 1s only in the bits `0, 3, 6, ...`. -/
def Thirds (M : Nat) : Prop := ∀ i, M.testBit i = true → i % 3 = 0

theorem msk_thirds (k : Nat) : Thirds (msk k) := by
  induction k with
  | zero => intro i h; simp [msk] at h
  | succ k ih =>
    intro i h
    rw [msk_succ] at h
    match i with
    | 0 => rfl
    | 1 => rw [Nat.testBit_add_one, Nat.testBit_zero] at h; have := of_decide_eq_true h; omega
    | 2 => rw [Nat.testBit_add_one, Nat.testBit_add_one, Nat.testBit_zero] at h; have := of_decide_eq_true h; omega
    | i + 3 =>
      rw [Nat.testBit_add_one, Nat.testBit_add_one, Nat.testBit_add_one,
        show (8 * msk k + 1) / 2 / 2 / 2 = msk k by omega] at h
      have := ih i h; omega

theorem mod_thirds {M : Nat} (h : Thirds M) (w : Nat) : Thirds (M % 2 ^ w) := by
  intro i hi; rw [Nat.testBit_mod_two_pow] at hi; exact h i (by simp at hi; exact hi.2)

/-! ## One trip -/

theorem nxt_ok {c c' Q : Nat} (h : nxt c = some (c', Q)) : Tr c.testBit Q ∧ c'.testBit = trf c.testBit Q := by
  simp only [nxt] at h
  split at h
  case isFalse => cases h
  case isTrue hc =>
    obtain ⟨h0, h2⟩ := hc
    rw [carry_eq] at h h2
    have hQ : lz (c ||| c >>> 1) = Q := by
      have := (Prod.mk.inj (Option.some.inj h)).2
      rw [← this, ← carry_eq]; rfl
    rw [hQ] at h h2
    have hc := (Prod.mk.inj (Option.some.inj h)).1
    have at' := lz_at (c ||| c >>> 1)
    have be := fun i => @lz_below (c ||| c >>> 1) i
    rw [hQ] at at' be
    simp only [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_false_iff, Bool.or_eq_true, Nat.add_comm 1] at at' be
    have T : Tr c.testBit Q := by
      refine ⟨tb_even h0, at'.1, at'.2, ?_, ?_⟩
      · intro i hi h1; rcases be i hi with h | h
        · rw [h1] at h; cases h
        · exact h
      · intro i hi h1 h3
        have := congrArg (fun x => x.testBit i) h2
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.add_comm 1, h1, Nat.add_assoc, h3,
          Nat.reduceAdd] at this
        rw [decide_eq_true (show i < Q + 1 by omega)] at this
        simpa using this.symm
    refine ⟨T, ?_⟩
    funext k
    rw [← hc]
    match k with
    | 0 => rw [tb_two0]; rfl
    | i + 1 =>
      have p1 : 1 ≤ 2 ^ (Q + 1) := Nat.one_le_two_pow
      rw [tb_two, show 2 ^ (Q + 1) - 1 + 1 = 2 ^ (Q + 1) by omega,
        show 2 ^ (Q + 1) - 1 + 2 ^ (Q + 1) = 2 ^ (Q + 2) - 1 by rw [Nat.pow_succ 2 (Q + 1)]; omega,
        show 3 * 2 ^ (Q + 1) = (2 ^ 2 - 1) <<< (Q + 1) by rw [Nat.shiftLeft_eq]]
      simp only [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
        Nat.testBit_shiftLeft, trf, ext]
      rw [Nat.add_comm 3 i]
      by_cases h1 : i ≤ Q
      · rw [ite_eq_left h1, decide_eq_true (show i < Q + 2 by omega)]
        by_cases h3 : i + 3 ≤ Q
        · rw [ite_eq_left h3, decide_eq_true (show i + 3 < Q + 1 by omega), decide_eq_false (show ¬ i + 3 ≥ Q + 1 by omega)]
          cases c.testBit i <;> cases c.testBit (i + 3) <;> rfl
        · rw [ite_eq_right h3, decide_eq_false (show ¬ i + 3 < Q + 1 by omega), decide_eq_true (show i + 3 ≥ Q + 1 by omega)]
          by_cases h4 : i + 3 ≤ Q + 2
          · rw [decide_eq_true h4, decide_eq_true (show i + 3 - (Q + 1) < 2 by omega)]
            cases c.testBit i <;> cases c.testBit (i + 3) <;> rfl
          · rw [decide_eq_false h4, decide_eq_false (show ¬ i + 3 - (Q + 1) < 2 by omega)]
            cases c.testBit i <;> cases c.testBit (i + 3) <;> rfl
      · rw [ite_eq_right h1, decide_eq_false (show ¬ i + 3 < Q + 1 by omega), decide_eq_false (show ¬ i + 3 - (Q + 1) < 2 by omega)]
        by_cases h3 : i = Q + 1
        · rw [ite_eq_left h3, h3, at'.2, decide_eq_true (show Q + 1 < Q + 2 by omega)]; simp
        · rw [ite_eq_right h3, decide_eq_false (show ¬ i < Q + 2 by omega)]; simp

/-! ## Many trips -/

/-- `sub` does `B` trips. -/
def Does (B : Nat) (sub : Nat → Nat → Option (Nat × List Nat)) : Prop :=
  ∀ r c c' l, B ≤ r → sub r c = some (c', l) → Run B r c.testBit c'.testBit l

theorem plain_ok (n : Nat) : Does n (plain n) := by
  induction n with
  | zero =>
    intro r c c' l _ h
    simp only [plain, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]; exact Run.nil r _
  | succ n ih =>
    intro r c c' l hr h
    simp only [plain] at h
    split at h
    · cases h
    · rename_i c1 Q h1
      split at h
      · cases h
      · rename_i c2 l2 h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨t1, t2⟩ := nxt_ok h1
        have := ih (r - 1) c1 c2 l2 (by omega) h2
        rw [t2] at this
        rw [← h.1, ← h.2, show r = r - 1 + 1 by omega]
        exact Run.cons t1 this

theorem linN_ok (w : Nat) : ∀ (f x n s : Nat), n ≤ f → ∀ i, i + s * n < w → (linN w f x n s).testBit i = it s n x.testBit i := by
  intro f
  induction f with
  | zero => intro x n s hn i _; rw [show n = 0 by omega]; rfl
  | succ f ih =>
    intro x n s hn i hi
    simp only [linN]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0, h0]; rfl
    · rw [ite_eq_right h0]
      have e : 2 * s * (n / 2) + s * (n % 2) = s * n := by
        have := Nat.div_add_mod n 2
        calc 2 * s * (n / 2) + s * (n % 2) = s * (2 * (n / 2) + n % 2) := by rw [Nat.mul_add, Nat.mul_comm 2 s, Nat.mul_assoc]
          _ = s * n := by rw [this]
      rw [ih _ _ _ (by omega) i (by omega), ← it_twice]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · rw [ite_eq_right (by omega), show 2 * (n / 2) = n by omega]
      · rw [ite_eq_left h]
        have e2 : n = 2 * (n / 2) + 1 := by omega
        rw [h, Nat.mul_one] at e
        have e3 : 2 * s * (n / 2) = s * (2 * (n / 2)) := by rw [Nat.mul_comm 2 s, Nat.mul_assoc]
        conv => rhs; rw [e2, ← it_comm]
        refine it_congr (w := w - s) ?_ _ i (by omega)
        intro j hj
        simp only [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
        rw [decide_eq_true (show j < w by omega), Nat.add_comm s j]
        cases x.testBit j <;> cases x.testBit (j + s) <;> rfl

theorem it_shift (s a n : Nat) (c : Nat → Bool) (i : Nat) : it s n (fun k => c (a + k)) i = it s n c (a + i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => show (it s n _ i == it s n _ (i + s)) = _; rw [ih, ih, ← Nat.add_assoc]; rfl

theorem cuts_ok {M B : Nat} (hM : Thirds M) {sub : Nat → Nat → Option (Nat × List Nat)} (hs : Does B sub) :
    ∀ f s, Does B (cuts M B sub f s) := by
  intro f
  induction f with
  | zero => intro s; exact hs
  | succ f ih =>
    intro s r c c' l hr h
    simp only [cuts] at h
    split at h
    · exact hs r c c' l hr h
    split at h
    · exact ih _ r c c' l hr h
    rename_i he
    split at h
    · cases h
    rename_i c2 l2 h2
    generalize hz : s + lz (c >>> s) = z at h h2 he
    have hzone : ∀ i, z ≤ i → i < z + lz (c >>> z ||| M) → c.testBit i = false → i % 3 = z % 3 := by
      intro i h1 h3 h4
      have := lz_below (x := c >>> z ||| M) (i := i - z) (by omega)
      rw [Nat.testBit_or, Nat.testBit_shiftRight, show z + (i - z) = i by omega, h4, Bool.false_or] at this
      have := hM _ this; omega
    generalize lz (c >>> z ||| M) = e at h h2 he hzone
    generalize hlen : (e - 6 * B - 12) / 3 * 3 = len at h h2
    have hle : len + 6 * B + 12 ≤ e := by omega
    have hr2 := ih _ r _ c2 l2 hr h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨x', n, hn, hnB, r1, r2, r3, r4⟩ := cut_run (a := z) (p := z + 3 * B + 6) (len := len) (e := z + e) (t := z % 3) (B := B)
      (x := c.testBit) (by omega) (by omega) (by omega) hzone (by
        intro k hk
        simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
        rw [decide_eq_true hk, decide_eq_false (by omega)]; simp) (by
        intro k hk
        simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
        rw [decide_eq_false (show ¬ k < z + 3 * B + 6 by omega), decide_eq_true (show k ≥ z + 3 * B + 6 by omega)]
        simp only [Bool.false_and, Bool.false_or, Bool.true_and]
        congr 1; omega) hr2
    rw [← h.2]
    have ex : c'.testBit = x' := by
      funext k
      rw [← h.1, ← hn]
      simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      by_cases k1 : k < z + 6 + B
      · rw [decide_eq_true k1, decide_eq_false (show ¬ k ≥ z + 6 + B by omega), r2 k (by omega)]; simp
      · rw [decide_eq_false k1, decide_eq_true (show k ≥ z + 6 + B by omega)]
        by_cases k2 : k < z + 3 * B + 6 + len + B
        · rw [decide_eq_true (show k - (z + 6 + B) < len + 3 * B by omega), decide_eq_false (show ¬ k - (z + 6 + B) ≥ len + 3 * B by omega)]
          simp only [Bool.false_and, Bool.false_or, Bool.true_and, Bool.or_false]
          rw [linN_ok _ _ _ _ _ (Nat.le_refl n) _ (by omega)]
          have := r4 (k - B) (by omega) (by omega)
          rw [show k - B + B = k by omega] at this
          rw [this, show k - B = z + 6 + (k - (z + 6 + B)) by omega, ← it_shift]
          refine it_congr (w := len + 6 * B) ?_ _ _ (by omega)
          intro j hj
          rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Nat.testBit_shiftRight]; rfl
        · rw [decide_eq_false (show ¬ k - (z + 6 + B) < len + 3 * B by omega), decide_eq_true (show k - (z + 6 + B) ≥ len + 3 * B by omega)]
          simp only [Bool.false_and, Bool.false_or, Bool.true_and]
          rw [show k = k - len + len by omega, r3 (k - len) (by omega)]
          congr 1; omega
    rw [ex]; exact r1

theorem rpt_ok {B : Nat} {g : Nat → Nat → Option (Nat × List Nat)} (hg : Does B g) : ∀ k, Does (B * k) (rpt g B k) := by
  intro k
  induction k with
  | zero =>
    intro r c c' l _ h
    simp only [rpt, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]; exact Run.nil r _
  | succ k ih =>
    intro r c c' l hr h
    rw [Nat.mul_succ] at hr ⊢
    simp only [rpt] at h
    split at h
    · cases h
    · rename_i c1 l1 h1
      split at h
      · cases h
      · rename_i c2 l2 h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        have a1 := hg r c c1 l1 (by omega) h1
        have a2 := ih (r - B) c1 c2 l2 (by omega) h2
        rw [← h.1, ← h.2]
        have := Run.append (r := r - B) (B1 := B) (by rw [show B + (r - B) = r by omega]; exact a1) a2
        rw [show B + (r - B) = r by omega, Nat.add_comm B] at this
        exact this

theorem run_ok (k : Nat) : ∀ {M}, Thirds M → Does (B0 * RR ^ k) (run' M k) := by
  induction k with
  | zero =>
    intro M hM r c c' l hr h
    simp only [run'] at h
    rw [Nat.pow_zero, Nat.mul_one] at hr ⊢
    exact cuts_ok hM (plain_ok B0) FC 0 r c c' l hr h
  | succ k ih =>
    intro M hM r c c' l hr h
    simp only [run'] at h
    refine cuts_ok hM ?_ FC 0 r c c' l hr h
    intro r c c' l hr h
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hr ⊢
    exact rpt_ok (ih (mod_thirds hM _)) RR r c c' l hr h

/-! ## A trip with a lone 1 -/

/-- A left half tape: the `d` low bits of `l`, then `Y`. -/
def lt (d l : Nat) (Y : Tape) : Tape := fun i => if i < d then l.testBit i else Y (i - d)

theorem lt_push (d l : Nat) (b : Bool) (Y : Tape) : lt (d + 1) (2 * l + b.toNat) Y = cons b (lt d l Y) := by
  funext i
  match i with
  | 0 => cases b <;> simp [lt, cons]
  | i + 1 =>
    show (if i + 1 < d + 1 then _ else Y (i + 1 - (d + 1))) = if i < d then l.testBit i else Y (i - d)
    rw [Nat.testBit_add_one, show (2 * l + b.toNat) / 2 = l by cases b <;> simp <;> omega]
    simp only [Nat.add_lt_add_iff_right, Nat.add_sub_add_right]

theorem lt_tail (d l : Nat) (Y : Tape) : tail (lt (d + 1) l Y) = lt d (l / 2) Y := by
  funext i
  show (if i + 1 < d + 1 then _ else Y (i + 1 - (d + 1))) = if i < d then (l / 2).testBit i else Y (i - d)
  rw [← Nat.testBit_add_one]
  simp only [Nat.add_lt_add_iff_right, Nat.add_sub_add_right]

theorem tail_bits (r : Nat) : tail r.testBit = (r / 2).testBit := by
  funext i; show r.testBit (i + 1) = _; rw [Nat.testBit_add_one]

theorem cons_bits (r : Nat) (b : Bool) : cons b r.testBit = (2 * r + b.toNat).testBit := by
  have := lt_push 0 r b (fun i => r.testBit i)
  funext i
  match i with
  | 0 => cases b <;> simp [cons]
  | i + 1 => rw [Nat.testBit_add_one, show (2 * r + b.toNat) / 2 = r by cases b <;> simp <;> omega]; rfl

theorem left_bits (L : Tape) (r : Nat) (q : St) (b : Bool) :
    some (⟨tail L, cons (L 0) (cons b r.testBit), q⟩ : Config) = some ⟨tail L, cons (L 0) (2 * r + b.toNat).testBit, q⟩ := by
  rw [cons_bits]

/-- What `stp` says about the machine. -/
theorem stp_ok {l r : Nat} {q : St} {mv : Bool} {l' r' : Nat} {q' : St} (h : stp l r q = some (mv, l', r', q')) (L : Tape) :
    (mv = true ∧ ∃ b : Bool, l' = 2 * l + b.toNat ∧ step ⟨L, r.testBit, q⟩ = some ⟨cons b L, r'.testBit, q'⟩) ∨
    (mv = false ∧ l' = l / 2 ∧ ∃ w : Nat, r' = 2 * w + l % 2 ∧ step ⟨L, r.testBit, q⟩ = some ⟨tail L, cons (L 0) w.testBit, q'⟩) := by
  have hb : r.testBit 0 = decide (r % 2 = 1) := Nat.testBit_zero r
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;> cases q <;> simp only [stp, hr, ite_true, ite_false, reduceCtorEq, Nat.one_ne_zero, Option.some.injEq,
    Prod.mk.injEq] at h
  all_goals obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  all_goals simp only [TM.step, hb, hr, trans, Nat.zero_ne_one, decide_true, decide_false, tail_bits]
  all_goals first
    | exact Or.inl ⟨by simp, true, rfl, rfl⟩
    | exact Or.inl ⟨by simp, false, rfl, rfl⟩
    | exact Or.inr ⟨by simp, by simp, 2 * (r / 2) + 1, rfl, left_bits L (r / 2) _ true⟩
    | exact Or.inr ⟨by simp, by simp, 2 * (r / 2), rfl, left_bits L (r / 2) _ false⟩

theorem suf_ok : ∀ (f d l r : Nat) (q : St) (b : Bool) (S : Nat), suf f d l r q = some (b, S) →
    ∀ Y, ∃ n, steps n ⟨lt d l Y, r.testBit, q⟩ = some (onL Y S.testBit (sg true true b)) := by
  intro f
  induction f with
  | zero => intro d l r q b S h; cases h
  | succ f ih =>
    intro d l r q b S h Y
    simp only [suf] at h
    split at h
    · cases h
    · rename_i l' r' q' hs
      rcases stp_ok hs (lt d l Y) with ⟨_, w, e1, e2⟩ | ⟨h1, _⟩
      · obtain ⟨n, hn⟩ := ih _ _ _ _ _ _ h Y
        rw [e1, lt_push] at hn
        exact ⟨n + 1, by rw [show steps (n + 1) _ = _ from steps_succ_of_step trans n e2]; exact hn⟩
      · cases h1
    · rename_i l' r' q' hs
      rcases stp_ok hs (lt d l Y) with ⟨h1, _⟩ | ⟨_, e1, w, e3, e2⟩
      · cases h1
      · split at h
        · -- the head leaves to the left
          have e4 : r' / 2 = w := by omega
          have fin : some (onL Y w.testBit q') = some (onL Y S.testBit (sg true true b)) := by
            split at h
            · rename_i hq; simp only [Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.1, ← h.2, e4, hq]; rfl
            · split at h
              · rename_i hq; simp only [Option.some.injEq, Prod.mk.injEq] at h
                rw [← h.1, ← h.2, e4, hq]; rfl
              · cases h
          have el : lt 0 l Y = Y := by funext i; simp [lt]
          rw [el] at e2 ⊢
          exact ⟨1, by rw [show steps 1 _ = _ from steps_succ_of_step trans 0 e2]; exact fin⟩
        · rename_i d
          obtain ⟨n, hn⟩ := ih _ _ _ _ _ _ h Y
          rw [e1, ← lt_tail, e3] at hn
          have e2 : step ⟨lt (d + 1) l Y, r.testBit, q⟩ =
            some ⟨tail (lt (d + 1) l Y), cons (lt (d + 1) l Y 0) w.testBit, q'⟩ := e2
          have h0 : lt (d + 1) l Y 0 = decide (l % 2 = 1) := by simp [lt, Nat.testBit_zero]
          have hw : cons (lt (d + 1) l Y 0) w.testBit = (2 * w + l % 2).testBit := by
            rw [h0, cons_bits]; congr 2
            rcases Nat.mod_two_eq_zero_or_one l with h | h <;> simp [h]
          rw [hw] at e2
          exact ⟨n + 1, by rw [show steps (n + 1) _ = _ from steps_succ_of_step trans n e2]; exact hn⟩

theorem tok_ok {c c' m : Nat} (h : tok c = some (c', m)) : ∃ n, m ≤ n ∧ steps n (conf c.testBit) = some (conf c'.testBit) := by
  simp only [tok] at h
  generalize (if _ = 0 then _ else _ : Nat) = i at h
  split at h
  case isFalse => cases h
  case isTrue hc =>
    obtain ⟨h0, h1, h2, h3⟩ := hc
    split at h
    · cases h
    · rename_i b S hs
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      have wb : ∀ k, k ≤ i → (c % 2 ^ (i + 1)).testBit k = c.testBit k := by
        intro k hk; rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega)]; rfl
      have ci : c.testBit i = false := by rw [← wb i (Nat.le_refl i)]; exact Nat.testBit_lt_two_pow h1
      obtain ⟨n, hn, hst⟩ := steps_gen (c := c.testBit) (c' := c'.testBit) (S' := S.testBit) (b := b) (i := i) (m := 0) (tb_even h0) ci
        (by
          intro k hk hk0
          have := congrArg (fun x => x.testBit k) h2
          simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight, decide_eq_true hk] at this
          rw [Nat.add_comm 1 k, decide_eq_true (show k < i + 1 by omega), decide_eq_true (show k + 1 < i + 1 by omega), hk0] at this
          simpa using this)
        (by
          intro k hk hk0 hk2
          have := congrArg (fun x => x.testBit k) h3
          simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight] at this
          rw [Nat.add_comm 1 k, Nat.add_comm 2 k, wb k (by omega), wb (k + 1) (by omega), wb (k + 2) (by omega), hk0, hk2] at this
          simpa using this.symm)
        (by
          intro Y
          obtain ⟨n, hn⟩ := suf_ok _ _ _ _ _ _ _ hs Y
          have el : lt 0 0 Y = Y := by funext i; simp [lt]
          have er : (c >>> (i + 1)).testBit = fun k => c.testBit (k + (i + 1)) := by
            funext k; rw [Nat.testBit_shiftRight, Nat.add_comm]
          rw [el, er] at hn
          exact ⟨n, Nat.zero_le n, hn⟩)
        (by rw [← h.1]; exact tb_two0 _)
        (by
          intro k hk
          rw [← h.1, tb_two]
          simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
            Nat.testBit_two_pow_sub_one]
          rw [decide_eq_true (show k < i + 1 by omega), decide_eq_false (show ¬ k ≥ i + 1 by omega), Nat.add_comm 3 k]
          by_cases h5 : k + 3 ≤ i
          · rw [ite_eq_left h5, decide_eq_true (show k + 3 < i + 1 by omega), decide_eq_false (show ¬ k + 3 ≥ i + 1 by omega)]
            cases c.testBit k <;> cases c.testBit (k + 3) <;> rfl
          · rw [ite_eq_right h5, decide_eq_false (show ¬ k + 3 < i + 1 by omega), decide_eq_true (show k + 3 ≥ i + 1 by omega)]
            have : k + 3 = i + 1 ∨ k + 3 = i + 2 ∨ k + 3 = i + 3 := by omega
            rcases this with h6 | h6 | h6 <;> rw [h6]
            · rw [ite_eq_right (by omega), Nat.sub_self]; cases b <;> cases c.testBit k <;> rfl
            · rw [ite_eq_right (by omega), show i + 2 - (i + 1) = 1 by omega]; cases b <;> cases c.testBit k <;> rfl
            · rw [ite_eq_left rfl, show i + 3 - (i + 1) = 2 by omega]; cases b <;> cases c.testBit k <;> rfl)
        (by
          intro k
          rw [← h.1, show k + (i + 2) = k + (i + 1) + 1 by omega, tb_two]
          simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
          rw [decide_eq_false (show ¬ k + (i + 1) < i + 1 by omega), decide_eq_true (show k + (i + 1) ≥ i + 1 by omega), Nat.add_sub_cancel]
          simp)
      exact ⟨n, by omega, hst⟩

/-! ## The run -/

theorem block_ok {c c' k : Nat} {l : List Nat} (h : run' (msk (c.log2 / 3 + 9)) k (B0 * RR ^ k) c = some (c', l)) :
    ∃ n, cost (B0 * RR ^ k) 0 l ≤ n ∧ steps n (conf c.testBit) = some (conf c'.testBit) := by
  obtain ⟨n, a, b⟩ := run_steps (run_ok k (msk_thirds _) _ _ _ _ (Nat.le_refl _) h) (Nat.le_refl _) 0
  exact ⟨n, by omega, b⟩

theorem tryk_ok {c c' t m : Nat} : ∀ k, tryk c k = some (c', t, m) → ∃ n, m ≤ n ∧ steps n (conf c.testBit) = some (conf c'.testBit) := by
  intro k
  induction k with
  | zero =>
    intro h
    simp only [tryk] at h
    split at h
    · rename_i c1 l h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2.2]; exact block_ok (k := 0) h1
    split at h
    · rename_i c1 Q h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨a, b⟩ := nxt_ok h1
      rw [← h.1, ← h.2.2, b]; exact steps_tr a
    split at h
    · rename_i c1 n h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2.2]; exact tok_ok h1
    · cases h
  | succ k ih =>
    intro h
    simp only [tryk] at h
    split at h
    · rename_i c1 l h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2.2]; exact block_ok h1
    · exact ih h

theorem go_ok (N : Nat) : ∀ f c t n m, n ≤ m → steps m init = some (conf c.testBit) →
    ∃ m' x, go N f c t n ≤ m' ∧ steps m' init = some x := by
  intro f
  induction f with
  | zero => intro c t n m h1 h2; exact ⟨m, _, h1, h2⟩
  | succ f ih =>
    intro c t n m h1 h2
    simp only [go]
    split
    · exact ⟨m, _, h1, h2⟩
    split
    · exact ⟨m, _, h1, h2⟩
    · rename_i c' t' n' h
      obtain ⟨j, a, b⟩ := tryk_ok _ h
      exact ih c' _ _ (m + j) (by omega) (steps_seq trans h2 b)

/-- **If the check passes, the machine makes `N` steps from blank tape without halting.** -/
theorem far_ok {N : Nat} (h : far N = true) : ∃ c, steps N init = some c := by
  have h := of_decide_eq_true h
  have e : (0 : Nat).testBit = blank := by funext i; simp [blank]
  obtain ⟨m, x, a, b⟩ := go_ok N N 0 0 0 0 (Nat.le_refl 0) (by rw [e]; rfl)
  exact steps_le trans (b := m - N) (by rw [show N + (m - N) = m by omega]; exact b)

end H696
