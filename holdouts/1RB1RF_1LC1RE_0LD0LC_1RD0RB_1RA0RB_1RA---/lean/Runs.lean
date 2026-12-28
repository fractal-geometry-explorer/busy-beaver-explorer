import RoundMap

/-!
# Numbers written as runs of equal digits

After a few rounds the numbers of `RoundMap.lean` have so many digits that even the lengths of their runs are huge numbers.  A number is a list of
runs `(digit, length)`, lowest first (`val`, `dlen`).  A round needs only a subtraction (`sub`) and changes at both ends.  `Rounds.lean` has the round.
-/

namespace H65140

namespace RoundMap

open TM

abbrev Runs := List (Bool × Nat)

def val : Runs → Nat
  | [] => 0
  | (c, n) :: r => (bif c then 2 ^ n - 1 else 0) + 2 ^ n * val r

def dlen : Runs → Nat
  | [] => 0
  | (_, n) :: r => n + dlen r

theorem val_lt : ∀ l : Runs, val l < 2 ^ dlen l
  | [] => by simp [val, dlen]
  | (c, n) :: r => by
    have h := val_lt r
    have h2 : 2 ^ n * (val r + 1) ≤ 2 ^ n * 2 ^ dlen r := Nat.mul_le_mul_left _ h
    have := Nat.two_pow_pos n
    rw [Nat.mul_succ] at h2
    simp only [val, dlen, Nat.pow_add]
    cases c <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

/-- One more run at the low end. -/
def mc (c : Bool) (n : Nat) (l : Runs) : Runs :=
  if n = 0 then l else
    match l with
    | [] => [(c, n)]
    | (d, m) :: r => if c = d then (c, n + m) :: r else (c, n) :: (d, m) :: r

theorem mc_spec (c : Bool) (n : Nat) (l : Runs) :
    val (mc c n l) = (bif c then 2 ^ n - 1 else 0) + 2 ^ n * val l ∧ dlen (mc c n l) = n + dlen l := by
  unfold mc
  split
  · rename_i h; subst h; cases c <;> simp
  · split
    · simp [val, dlen]
    · rename_i d m r
      split
      · rename_i h; subst h
        refine ⟨?_, by simp only [dlen]; omega⟩
        have h1 := Nat.two_pow_pos n
        have h2 := Nat.two_pow_pos m
        have h3 : 2 ^ n * 2 ^ m = 2 ^ n * (2 ^ m - 1) + 2 ^ n := by rw [← Nat.mul_succ]; congr 1; omega
        simp only [val, Nat.pow_add, Nat.mul_add, Nat.mul_assoc]
        cases c <;> simp only [Bool.cond_true, Bool.cond_false, Nat.mul_zero] <;> omega
      · exact ⟨rfl, rfl⟩

/-- One more run at the top. -/
def snoc : Runs → Bool → Nat → Runs
  | [], c, n => mc c n []
  | [(d, m)], c, n => if c = d then [(d, m + n)] else if n = 0 then [(d, m)] else [(d, m), (c, n)]
  | a :: b :: r, c, n => a :: snoc (b :: r) c n

theorem snoc_spec (c : Bool) (n : Nat) : ∀ l : Runs,
    val (snoc l c n) = val l + 2 ^ dlen l * (bif c then 2 ^ n - 1 else 0) ∧ dlen (snoc l c n) = dlen l + n
  | [] => by
    have := mc_spec c n []
    simp only [snoc, val, dlen, Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at *
    exact this
  | [(d, m)] => by
    unfold snoc
    split
    · rename_i h; subst h
      have := mc_spec c m [(c, n)]
      have h1 := Nat.two_pow_pos n
      have h2 := Nat.two_pow_pos m
      have h3 : 2 ^ m * 2 ^ n = 2 ^ m * (2 ^ n - 1) + 2 ^ m := by rw [← Nat.mul_succ]; congr 1; omega
      refine ⟨?_, by simp only [dlen]; omega⟩
      simp only [val, dlen, Nat.pow_add, Nat.mul_zero, Nat.add_zero]
      cases c <;> simp only [Bool.cond_true, Bool.cond_false, Nat.mul_zero] <;> omega
    · split
      · rename_i h; subst h; cases c <;> simp [val, dlen]
      · simp [val, dlen]
  | a :: b :: r => by
    obtain ⟨h1, h2⟩ := snoc_spec c n (b :: r)
    obtain ⟨d, m⟩ := a
    rw [snoc]
    refine ⟨?_, by rw [dlen.eq_2 d m, h2, dlen.eq_2 d m]; omega⟩
    rw [val, h1, val.eq_2 d m, dlen.eq_2 d m, Nat.pow_add, Nat.mul_add, Nat.mul_assoc]
    omega

/-- All digits changed. -/
def flip : Runs → Runs
  | [] => []
  | (c, n) :: r => (!c, n) :: flip r

theorem flip_spec : ∀ l : Runs, val (flip l) + val l + 1 = 2 ^ dlen l ∧ dlen (flip l) = dlen l
  | [] => by simp [flip, val, dlen]
  | (c, n) :: r => by
    obtain ⟨h1, h2⟩ := flip_spec r
    have hp := Nat.two_pow_pos n
    refine ⟨?_, by simp only [flip, dlen, h2]⟩
    have h3 : 2 ^ n * 2 ^ dlen r = 2 ^ n * val (flip r) + 2 ^ n * val r + 2 ^ n := by rw [← h1]; grind
    simp only [flip, val, dlen, Nat.pow_add, h3]
    cases c <;> simp only [Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false] <;> omega

/-- `a - d`, minus 1 if `b`, with as many digits as `a`. -/
def sub : Nat → Bool → Runs → Runs → Option Runs
  | 0, _, _, _ => none
  | f + 1, b, a, [] =>
    if b then
      match a with
      | [] => none
      | (x, n) :: a => if n = 0 then sub f true a [] else
        if x then some (mc false 1 (mc true (n - 1) a)) else (sub f true a []).map (mc true n)
    else some a
  | f + 1, b, a, (y, n) :: d =>
    if n = 0 then sub f b a d else
      match a with
      | [] => none
      | (x, m) :: a => if m = 0 then sub f b a ((y, n) :: d) else
        let k := min m n
        let a := if m = k then a else (x, m - k) :: a
        let d := if n = k then d else (y, n - k) :: d
        if x = y then (sub f b a d).map (mc b k)
        else if x then
          if b then (sub f false a d).map fun r => mc false 1 (mc true (k - 1) r) else (sub f false a d).map (mc true k)
        else
          if b then (sub f true a d).map (mc false k) else (sub f true a d).map fun r => mc true 1 (mc false (k - 1) r)

theorem cut_spec (x : Bool) (m k : Nat) (a : Runs) (h : k ≤ m) :
    val ((x, m) :: a) = (bif x then 2 ^ k - 1 else 0) + 2 ^ k * val (if m = k then a else (x, m - k) :: a) ∧
      dlen ((x, m) :: a) = k + dlen (if m = k then a else (x, m - k) :: a) := by
  split
  · rename_i e; subst e; exact ⟨rfl, rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, m = k + j := ⟨m - k, by omega⟩
    rw [show k + j - k = j by omega]
    have h1 := Nat.two_pow_pos k
    have h2 := Nat.two_pow_pos j
    have h3 : 2 ^ k * 2 ^ j = 2 ^ k * (2 ^ j - 1) + 2 ^ k := by rw [← Nat.mul_succ]; congr 1; omega
    refine ⟨?_, by simp only [dlen]; omega⟩
    simp only [val, Nat.pow_add, Nat.mul_add, Nat.mul_assoc]
    cases x <;> simp only [Bool.cond_true, Bool.cond_false, Nat.mul_zero] <;> omega

theorem sub_spec : ∀ (f : Nat) (b : Bool) (a d r : Runs), sub f b a d = some r →
    val r + val d + (if b then 1 else 0) = val a ∧ dlen r = dlen a
  | 0, _, _, _, _, h => by cases h
  | f + 1, b, a, [], r, h => by
    unfold sub at h
    split at h
    · rename_i hb
      split at h
      · cases h
      · rename_i x n a
        split at h
        · rename_i hn; subst hn
          have := sub_spec f true a [] r h
          simp only [val, dlen, hb, ite_true, Nat.pow_zero] at *
          refine ⟨?_, by omega⟩
          cases x <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
        · split at h
          · rename_i hx
            cases h
            obtain ⟨h1, h2⟩ := mc_spec true (n - 1) a
            obtain ⟨h3, h4⟩ := mc_spec false 1 (mc true (n - 1) a)
            refine ⟨?_, by rw [h4, h2, dlen]; omega⟩
            have e : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
            have := Nat.two_pow_pos (n - 1)
            rw [h3, h1]
            simp only [val, hb, hx, Bool.cond_true, Bool.cond_false, ite_true, e, Nat.mul_assoc]
            omega
          · rename_i hx
            rw [Option.map_eq_some_iff] at h
            obtain ⟨s, h1, rfl⟩ := h
            obtain ⟨h2, h3⟩ := sub_spec f true a [] s h1
            obtain ⟨h4, h5⟩ := mc_spec true n s
            refine ⟨?_, by rw [h5, h3, dlen]⟩
            have hp := Nat.two_pow_pos n
            simp only [val, ite_true, Nat.add_zero] at h2
            rw [h4]
            simp only [val, hb, hx, Bool.cond_true, Bool.cond_false, ite_true, ← h2, Nat.mul_succ]
            omega
    · rename_i hb
      cases h
      simp [val, hb]
  | f + 1, b, a, (y, n) :: d, r, h => by
    unfold sub at h
    split at h
    · rename_i hn; subst hn
      have := sub_spec f b a d r h
      simp only [val, Nat.pow_zero] at *
      cases y <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
    · split at h
      · cases h
      · rename_i x m a
        split at h
        · rename_i hm; subst hm
          have := sub_spec f b a _ r h
          simp only [val, dlen, Nat.pow_zero] at *
          refine ⟨?_, by omega⟩
          cases x <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
        · rename_i hn hm
          obtain ⟨a1, a2⟩ := cut_spec x m (min m n) a (Nat.min_le_left _ _)
          obtain ⟨d1, d2⟩ := cut_spec y n (min m n) d (Nat.min_le_right _ _)
          have hk : 1 ≤ min m n := by omega
          rw [a1, a2, d1]
          simp only at h
          generalize min m n = k at *
          generalize (if m = k then a else (x, m - k) :: a) = A at *
          generalize (if n = k then d else (y, n - k) :: d) = D at *
          have hp := Nat.two_pow_pos k
          have e : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
          have hp1 := Nat.two_pow_pos (k - 1)
          split at h
          · rename_i hxy; subst hxy
            rw [Option.map_eq_some_iff] at h
            obtain ⟨s, h1, rfl⟩ := h
            obtain ⟨h2, h3⟩ := sub_spec f b A D s h1
            obtain ⟨h4, h5⟩ := mc_spec b k s
            refine ⟨?_, by omega⟩
            rw [h4, ← h2, Nat.mul_add, Nat.mul_add]
            cases b <;> simp <;> omega
          · split at h
            · rename_i hxy hx
              subst hx
              obtain rfl : y = false := by cases y <;> simp_all
              split at h
              · rename_i hb; subst hb
                rw [Option.map_eq_some_iff] at h
                obtain ⟨s, h1, rfl⟩ := h
                obtain ⟨h2, h3⟩ := sub_spec f false A D s h1
                obtain ⟨h4, h5⟩ := mc_spec true (k - 1) s
                obtain ⟨h6, h7⟩ := mc_spec false 1 (mc true (k - 1) s)
                refine ⟨?_, by omega⟩
                rw [h6, h4, ← h2, e]
                simp only [Nat.mul_add, Nat.mul_assoc, Bool.cond_true, Bool.cond_false, ite_true, Bool.false_eq_true, ite_false]
                omega
              · rename_i hb
                rw [Option.map_eq_some_iff] at h
                obtain ⟨s, h1, rfl⟩ := h
                obtain ⟨h2, h3⟩ := sub_spec f false A D s h1
                obtain ⟨h4, h5⟩ := mc_spec true k s
                refine ⟨?_, by omega⟩
                rw [h4, ← h2, Nat.mul_add, Nat.mul_add]
                simp [hb]; omega
            · rename_i hxy hx
              obtain rfl : x = false := by cases x <;> simp_all
              obtain rfl : y = true := by cases y <;> simp_all
              split at h
              · rename_i hb; subst hb
                rw [Option.map_eq_some_iff] at h
                obtain ⟨s, h1, rfl⟩ := h
                obtain ⟨h2, h3⟩ := sub_spec f true A D s h1
                obtain ⟨h4, h5⟩ := mc_spec false k s
                refine ⟨?_, by omega⟩
                rw [h4, ← h2, Nat.mul_add, Nat.mul_add]
                simp; omega
              · rename_i hb
                rw [Option.map_eq_some_iff] at h
                obtain ⟨s, h1, rfl⟩ := h
                obtain ⟨h2, h3⟩ := sub_spec f true A D s h1
                obtain ⟨h4, h5⟩ := mc_spec false (k - 1) s
                obtain ⟨h6, h7⟩ := mc_spec true 1 (mc false (k - 1) s)
                refine ⟨?_, by omega⟩
                rw [h6, h4, ← h2, e]
                simp only [hb, Nat.mul_add, Nat.mul_assoc, Bool.cond_true, Bool.cond_false, ite_true, Bool.false_eq_true, ite_false]
                omega

/-- The digits 0 at the low end and one digit 1 taken off. -/
def drop : Runs → Option (Nat × Runs)
  | [] => none
  | (c, n) :: r => if n = 0 then drop r else if c then some (0, mc true (n - 1) r) else (drop r).map fun p => (n + p.1, p.2)

theorem drop_spec : ∀ (l : Runs) {i : Nat} {q : Runs}, drop l = some (i, q) →
    val l = (2 * val q + 1) * 2 ^ i ∧ dlen l = i + 1 + dlen q
  | [], _, _, h => by cases h
  | (c, n) :: r, i, q, h => by
    unfold drop at h
    split at h
    · rename_i hn; subst hn
      have := drop_spec r h
      simp only [val, dlen, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
      refine ⟨?_, this.2⟩
      cases c <;> simp [this.1]
    · split at h
      · rename_i hn hc
        cases h
        obtain ⟨h1, h2⟩ := mc_spec true (n - 1) r
        have e : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
        have := Nat.two_pow_pos (n - 1)
        refine ⟨?_, by rw [h2, dlen]; omega⟩
        rw [h1]
        simp only [val, hc, Bool.cond_true, e, Nat.pow_zero, Nat.mul_one, Nat.mul_assoc]; omega
      · rename_i hn hc
        rw [Option.map_eq_some_iff] at h
        obtain ⟨⟨j, s⟩, h1, h2⟩ := h
        cases h2
        obtain ⟨h3, h4⟩ := drop_spec r h1
        refine ⟨?_, by rw [dlen]; simp only; omega⟩
        simp only [val, hc, Bool.cond_false, h3, Nat.pow_add, Nat.zero_add]; grind

/-- The digits 0 at the top taken off, and their number. -/
def trim : Runs → Runs × Nat
  | [] => ([], 0)
  | (c, n) :: r => match trim r with
    | ([], z) => if c && n != 0 then ([(c, n)], z) else ([], n + z)
    | (a :: s, z) => ((c, n) :: a :: s, z)

theorem trim_spec : ∀ l : Runs, val (trim l).1 = val l ∧ dlen (trim l).1 + (trim l).2 = dlen l ∧
    ((trim l).1 ≠ [] → 2 ^ dlen (trim l).1 ≤ 2 * val (trim l).1)
  | [] => by simp [trim, val, dlen]
  | (c, n) :: r => by
    obtain ⟨h1, h2, h3⟩ := trim_spec r
    unfold trim
    split
    · rename_i z hz
      rw [hz] at h1 h2
      simp only [val, dlen] at h1 h2
      split
      · rename_i hc
        simp only [Bool.and_eq_true, bne_iff_ne] at hc
        have e : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
        have := Nat.two_pow_pos (n - 1)
        simp only [val, dlen, ← h1, hc.1, Bool.cond_true, Nat.add_zero]
        refine ⟨trivial, by omega, fun _ => by omega⟩
      · rename_i hc
        simp only [val, dlen, ← h1]
        refine ⟨?_, by omega, by simp⟩
        cases c with
        | false => simp
        | true =>
          have : n = 0 := by simpa using hc
          subst this; simp
    · rename_i a s z hz
      rw [hz] at h1 h2 h3
      have h3 := h3 (by simp)
      simp only at h1 h2 h3
      refine ⟨by rw [val, h1, val], by rw [dlen.eq_2 c n (a :: s), dlen.eq_2 c n r]; omega, fun _ => ?_⟩
      have := Nat.mul_le_mul_left (2 ^ n) h3
      rw [val, dlen, Nat.pow_add, Nat.mul_add, Nat.mul_left_comm 2]
      omega

end RoundMap

end H65140
