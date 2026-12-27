import Bits

/-!
# What the head does at an overflow

The counter right of the head is a number `C`: `cN C` is the tape `0 0 c0 0 0 c1 0 0 c2 ...` (lowest digit first, blank
beyond).  When the count carries out of the top bit of the left string, the head comes back one or two cells out of
phase with the counter.  `jK H` is `cN H` without its first two cells; the head then stands before `jK H` (*K*) or
`0 (jK H)` (*J*).  This file has one rule for each thing that can happen, for every size:

* `overflow_true`, `overflow_false`: the overflowing count itself, by the lowest bit of the string;
* `zeros`: `z` zero digits of `H` are counted up to `1^z`;
* `absorb_even`, `absorb_odd`: the 1 after them in a K state turns the whole block into new low bits of the string;
* `carry1`: in a J state that 1 is crossed in state A, and the head turns on the next digit's first 0
  (here the machine differs from `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD`, whose A0 goes on in the counting state);
* `cross_even`, `cross_odd`: what follows when the digit after that 1 is also 1 (if it is 0, `absorb_*` applies).
-/

namespace H132322

open TM

/-! ## The counter as a number -/

/-- The counter with value `H`: cell `3 i + 2` holds bit `i`. -/
def cN (H : Nat) : Tape := fun i => i % 3 == 2 && H.testBit (i / 3)

/-- `cN H` without its first two cells. -/
def jK (H : Nat) : Tape := cons (H % 2 == 1) (cN (H / 2))

theorem cN_eq (H : Nat) : cN H = cons false (cons false (jK H)) := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => show H.testBit 0 = (H % 2 == 1); rw [Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one H with h | h <;> simp [h]
  | i + 3 =>
    show ((i + 3) % 3 == 2 && H.testBit ((i + 3) / 3)) = (i % 3 == 2 && (H / 2).testBit (i / 3))
    rw [show (i + 3) % 3 = i % 3 by omega, show (i + 3) / 3 = i / 3 + 1 by omega, Nat.testBit_succ]

theorem cN_zero : cN 0 = blank := by funext i; simp [cN, blank]

theorem jK_odd (H : Nat) : jK (2 * H + 1) = cons true (cN H) := by
  unfold jK; rw [show (2 * H + 1) / 2 = H by omega, show (2 * H + 1) % 2 = 1 by omega]; rfl

theorem jK_even (H : Nat) : jK (2 * H) = cons false (cN H) := by
  unfold jK; rw [show 2 * H / 2 = H by omega, show 2 * H % 2 = 0 by omega]; rfl

theorem ctr_cN : ∀ (l c H : Nat), c < 2 ^ l → ctr (bitsOf l c) (cN H) = cN (c + 2 ^ l * H)
  | 0, c, H, h => by simp at h; subst h; simp [bitsOf, ctr]
  | l + 1, c, H, h => by
    rw [pow_succ'] at h
    rw [bitsOf_succ, cN_eq (c + 2 ^ (l + 1) * H)]
    show cons false (cons false (cons (c % 2 == 1) (ctr (bitsOf l (c / 2)) (cN H)))) = _
    rw [ctr_cN l (c / 2) H (by omega)]
    unfold jK
    rw [pow_succ', Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega)]

/-- `z` zero digits in front, in a K state. -/
theorem jK_zeros (O : Nat) : ∀ z : Nat, jK (2 ^ z * O) = ctr (List.replicate z false) (jK O)
  | 0 => by simp [ctr]
  | z + 1 => by
    rw [pow_succ', Nat.mul_assoc, jK_even, cN_eq, jK_zeros O z]; rfl

theorem ctr_zeros_nil (z : Nat) (T : Tape) : ctr (List.replicate z false) T = rep (3 * z) [false] T := by
  have := ctr_zeros z [] T
  rw [List.append_nil] at this
  rw [this, rep_three]; rfl

/-- The same in a J state. -/
theorem jJ_zeros (O z : Nat) : cons false (jK (2 ^ z * O)) = ctr (List.replicate z false) (cons false (jK O)) := by
  rw [jK_zeros, ctr_zeros_nil, ctr_zeros_nil, rep_one_comm]

/-! ## Counts -/

/-- The tape left of the bit string in the run: `1 1`, then blank. -/
abbrev L0 : Tape := cons true (cons true blank)

/-- The head at the left end of the right side `R`, the string `bitsOf (w+1) v` left of it. -/
def X (w v : Nat) (R : Tape) : Cfg St := ⟨enc (false :: bitsOf (w + 1) v) L0, R, .E⟩

/-- `z` zero digits are counted up to `1^z`. -/
theorem zeros (w v z : Nat) (T : Tape) (hv : v + 2 * (2 ^ z - 1) < 2 ^ (w + 1)) :
    Reach (X w v (ctr (List.replicate z false) T)) (X w (v + 2 * (2 ^ z - 1)) (ctr (List.replicate z true) T)) := by
  have hp := pow_pos' z
  have h := count_many w v z 0 L0 T (2 ^ z - 1) hv (by omega)
  rw [bitsOf_zero, Nat.zero_add, bitsOf_full] at h
  exact h

/-- E crosses a counter of ones, writing `1 1 1` on each group. -/
theorem brun (l : Nat) (Y R : Tape) :
    Reach ⟨Y, ctr (List.replicate l true) R, .E⟩ ⟨rep (3 * l) [true] Y, R, .E⟩ := by
  have h := carry l [] Y R
  rw [List.append_nil] at h
  exact h

/-- **The end of a carry.**  B turns on a 0 after `n + 1` ones; C erases them and the left string is incremented. -/
theorem turn_count (n : Nat) (b1 : Bool) (hi : List Bool) (hh : false ∈ hi) (L Z : Tape) :
    Reach ⟨rep (n + 1) [true] (enc (false :: b1 :: hi) L), cons false Z, .B⟩
      ⟨enc (false :: b1 :: inc hi) L, rep (n + 1) [false] (cons true Z), .E⟩ := by
  have h1 : steps 1 ⟨rep (n + 1) [true] (enc (false :: b1 :: hi) L), cons false Z, .B⟩
      = some ⟨rep n [true] (enc (false :: b1 :: hi) L), cons true (cons true Z), .C⟩ := rfl
  refine Reach.trans' (reach_of h1) ?_
  have e : rep n [true] (enc (false :: b1 :: hi) L) = rep (n + 1) [true] (cons false (enc (b1 :: hi) L)) := by
    show rep n [true] (cons true (cons false (enc (b1 :: hi) L))) = _
    rw [rep_one_comm]; rfl
  rw [e]
  refine Reach.trans' (reach_of (erase (n + 1) (enc (b1 :: hi) L) (cons true Z))) ?_
  obtain ⟨r, hrest, e3, e4⟩ := inc_split hi hh
  rw [e4, e3]
  cases b1 with
  | false =>
    have h := walk_false r hrest L (rep (n + 1) [false] (cons true Z))
    rw [show List.replicate (r + 2) false ++ true :: hrest
        = false :: false :: (List.replicate r false ++ true :: hrest) by simp [List.replicate_succ]] at h
    exact h
  | true => exact walk_true r hrest L _

/-- `turn_count` with the left string as a number. -/
theorem turn_count_nat (n w v : Nat) (hv : v + 2 < 2 ^ (w + 1)) (L Z : Tape) :
    Reach ⟨rep (n + 1) [true] (enc (false :: bitsOf (w + 1) v) L), cons false Z, .B⟩
      ⟨enc (false :: bitsOf (w + 1) (v + 2)) L, rep (n + 1) [false] (cons true Z), .E⟩ := by
  rw [pow_succ'] at hv
  have e1 : (v + 2) % 2 = v % 2 := by omega
  have e2 : (v + 2) / 2 = v / 2 + 1 := by omega
  rw [bitsOf_succ, bitsOf_succ, e1, e2, ← bitsOf_inc w (v / 2) (by omega)]
  exact turn_count n _ _ (false_mem_bitsOf w (v / 2) (by omega)) L Z

/-- **J state, next digit 1.**  The head crosses that 1, turns two cells later, and the digits up to it become
`0^(z+1)`; the 1 the head wrote stands before the rest `Z` of the next digit. -/
theorem carry1 (z w v : Nat) (hv : v + 2 < 2 ^ (w + 1)) (Z : Tape) :
    Reach (X w v (ctr (List.replicate z true) (cons false (cons true (cons false (cons false Z))))))
      (X w (v + 2) (ctr (List.replicate (z + 1) false) (cons true Z))) := by
  refine Reach.trans' (brun z _ _) ?_
  have h1 : ∀ Y : Tape, steps 3 ⟨Y, cons false (cons true (cons false (cons false Z))), .E⟩
      = some ⟨rep 3 [true] Y, cons false Z, .B⟩ := fun _ => rfl
  refine Reach.trans' (reach_of (h1 _)) ?_
  rw [← rep_add, ctr_zeros_nil, show 3 + 3 * z = (3 * z + 2) + 1 by omega, show 3 * (z + 1) = (3 * z + 2) + 1 by omega]
  exact turn_count_nat (3 * z + 2) w v hv L0 Z

/-! ## Absorption -/

theorem rep1 (n : Nat) (b : Bool) (s : Tape) : rep (n + 1) [b] s = cons b (rep n [b] s) := rfl

theorem rot01 (n : Nat) (S : Tape) : rep n [false, true] (cons false S) = cons false (rep n [true, false] S) :=
  (rep_rotate n [false] [true, false] [false, true] rfl S).symm

/-- The shared start: E runs over the ones and reads `1 0`, B turns, the ones (with the scratch 1) are shifted right. -/
theorem absorb_start (l : Nat) (bs : List Bool) (L R : Tape) :
    Reach ⟨enc (false :: bs) L, ctr (List.replicate l true) (cons true (cons false R)), .E⟩
      ⟨cons false (cons true (cons true (enc bs L))), rep (3 * l + 1) [true] R, .B⟩ := by
  refine Reach.trans' (brun l _ _) ?_
  generalize hY : enc bs L = Y
  show Reach ⟨rep (3 * l) [true] (cons true (cons false (enc bs L))), _, .E⟩ _
  rw [hY]
  have h1 : steps 2 ⟨rep (3 * l) [true] (cons true (cons false Y)), cons true (cons false R), .E⟩
      = some ⟨rep (3 * l) [true] (cons true (cons false Y)), cons false (cons true R), .C⟩ := rfl
  refine Reach.trans' (reach_of h1) ?_
  rw [rep_one_comm, ← rep1]
  refine Reach.trans' (reach_of (shift (3 * l + 1) (cons false Y) (cons true R))) ?_
  have h2 : steps 4 ⟨cons false Y, cons false (rep (3 * l + 1) [true] (cons true R)), .C⟩
      = some ⟨cons false (cons true (cons true Y)), rep (3 * l) [true] (cons true R), .B⟩ := rfl
  refine Reach.trans' (reach_of h2) ?_
  rw [rep_one_comm, ← rep1]
  exact Reach.refl' _

/-- **Absorption of an even number `2n` of digits**: new low bits `0^(3n) 1`, and nothing of `R` is touched. -/
theorem absorb_even (n : Nat) (bs : List Bool) (L R : Tape) :
    Reach ⟨enc (false :: bs) L, ctr (List.replicate (2 * n) true) (cons true (cons false R)), .E⟩
      ⟨enc (false :: (List.replicate (3 * n) false ++ true :: bs)) L, R, .E⟩ := by
  refine Reach.trans' (absorb_start (2 * n) bs L R) ?_
  generalize hY : enc bs L = Y
  rw [show 3 * (2 * n) + 1 = 2 * (3 * n) + 1 by omega, rep_succ, show app [true] (rep (2 * (3 * n)) [true] R)
    = rep (2 * (3 * n)) [true] (cons true R) from (rep_one_comm true _ R).symm, ← rep_two]
  refine Reach.trans' (reach_of (pairs (3 * n) _ _)) ?_
  have h1 : steps 1 ⟨rep (3 * n) [false, true] (cons false (cons true (cons true Y))), cons true R, .B⟩
      = some ⟨cons true (rep (3 * n) [false, true] (cons false (cons true (cons true Y)))), R, .E⟩ := rfl
  refine Reach.trans' (reach_of h1) ?_
  rw [rot01]
  show Reach _ ⟨cons true (cons false (enc (List.replicate (3 * n) false ++ true :: bs) L)), R, .E⟩
  rw [enc_falses]
  show Reach _ ⟨cons true (cons false (rep (3 * n) [true, false] (cons true (cons true (enc bs L))))), R, .E⟩
  rw [hY]
  exact Reach.refl' _

/-- **Absorption of an odd number `2n + 1` of digits**: new low bits `1 0^(3n+1) 1`, and one 0 of the rest is used. -/
theorem absorb_odd (n : Nat) (bs : List Bool) (L R : Tape) :
    Reach ⟨enc (false :: bs) L, ctr (List.replicate (2 * n + 1) true) (cons true (cons false (cons false R))), .E⟩
      ⟨enc (false :: (true :: List.replicate (3 * n + 1) false ++ true :: bs)) L, R, .E⟩ := by
  refine Reach.trans' (absorb_start (2 * n + 1) bs L _) ?_
  generalize hY : enc bs L = Y
  rw [show 3 * (2 * n + 1) + 1 = 2 * (3 * n + 2) by omega, ← rep_two]
  refine Reach.trans' (reach_of (pairs (3 * n + 2) _ _)) ?_
  have h1 : steps 9 ⟨rep (3 * n + 2) [false, true] (cons false (cons true (cons true Y))), cons false R, .B⟩
      = some ⟨cons true (cons false (cons true (cons true (cons true
          (rep (3 * n) [false, true] (cons false (cons true (cons true Y)))))))), R, .E⟩ := rfl
  refine Reach.trans' (reach_of h1) ?_
  rw [rot01]
  show Reach _ ⟨cons true (cons false (cons true (cons true
    (enc (List.replicate (3 * n + 1) false ++ true :: bs) L)))), R, .E⟩
  rw [enc_falses]
  show Reach _ ⟨cons true (cons false (cons true (cons true (cons true (cons false
    (rep (3 * n) [true, false] (cons true (cons true (enc bs L))))))))), R, .E⟩
  rw [hY]
  exact Reach.refl' _

/-! ## Two 1s in a row -/

/-- **An even number of digits before `1 1`**: the head crosses, the block becomes low bits `1^(3n) 0`. -/
theorem cross_even (n : Nat) (bs : List Bool) (L R : Tape) :
    Reach ⟨enc (false :: bs) L, ctr (List.replicate (2 * n) true) (cons true (cons true R)), .E⟩
      ⟨enc (false :: (List.replicate (3 * n) true ++ false :: bs)) L, R, .E⟩ := by
  refine Reach.trans' (brun (2 * n) _ _) ?_
  have h1 : ∀ Y : Tape, steps 2 ⟨Y, cons true (cons true R), .E⟩ = some ⟨cons true (cons false Y), R, .E⟩ := fun _ => rfl
  refine Reach.trans' (reach_of (h1 _)) ?_
  show Reach _ ⟨cons true (cons false (enc (List.replicate (3 * n) true ++ false :: bs) L)), R, .E⟩
  rw [enc_trues, rep_two, show 2 * (3 * n) = 3 * (2 * n) by omega]
  exact Reach.refl' _

/-- C on a separator 0 behind `2m + 4` ones: the ones are shifted, rewritten as pairs, and the head comes back one cell
early. -/
theorem back_block (m : Nat) (Q Z : Tape) :
    Reach ⟨rep (2 * m + 4) [true] (cons false Q), cons false (cons false Z), .C⟩
      ⟨cons true (cons false (rep (m + 1) [true, false] (cons true (cons true Q)))), cons false Z, .E⟩ := by
  refine Reach.trans' (reach_of (shift (2 * m + 4) (cons false Q) (cons false Z))) ?_
  have h1 : steps 4 ⟨cons false Q, cons false (rep (2 * m + 4) [true] (cons false Z)), .C⟩
      = some ⟨cons false (cons true (cons true Q)), rep (2 * m + 3) [true] (cons false Z), .B⟩ := by
    show steps 4 ⟨cons false Q, cons false (cons true (rep (2 * m + 3) [true] (cons false Z))), .C⟩ = _
    rfl
  refine Reach.trans' (reach_of h1) ?_
  rw [rep1, ← rep_one_comm, show 2 * m + 2 = 2 * (m + 1) by omega, ← rep_two]
  refine Reach.trans' (reach_of (pairs (m + 1) _ _)) ?_
  have h2 : ∀ Y : Tape, steps 1 ⟨Y, cons true (cons false Z), .B⟩ = some ⟨cons true Y, cons false Z, .E⟩ := fun _ => rfl
  refine Reach.trans' (reach_of (h2 _)) ?_
  rw [rot01]
  exact Reach.refl' _

/-- **An odd number of digits before `1 1`**: the next count finds the pairs of the string shifted by one cell; it sets
them right (new low bits `0^(3n+1) 1`) and leaves the incremented counter one cell further (a K state). -/
theorem cross_odd (n : Nat) (bs ds : List Bool) (hd : false ∈ ds) (L R : Tape) :
    Reach ⟨enc (false :: bs) L, ctr (List.replicate (2 * n + 1) true) (cons true (cons true (ctr ds R))), .E⟩
      ⟨enc (false :: (List.replicate (3 * n + 1) false ++ true :: bs)) L, cons false (ctr (inc ds) R), .E⟩ := by
  refine Reach.trans' (brun (2 * n + 1) _ _) ?_
  have h1 : ∀ Y S : Tape, steps 2 ⟨Y, cons true (cons true S), .E⟩ = some ⟨cons true (cons false Y), S, .E⟩ := fun _ _ => rfl
  refine Reach.trans' (reach_of (h1 _ _)) ?_
  have e : rep (3 * (2 * n + 1)) [true] (enc (false :: bs) L)
      = enc (true :: List.replicate (3 * n + 1) true) (cons false (enc bs L)) := by
    show rep (3 * (2 * n + 1)) [true] (cons true (cons false (enc bs L))) = enc (List.replicate (3 * n + 2) true) _
    rw [rep_one_comm, ← rep1, ← List.append_nil (List.replicate (3 * n + 2) true), enc_trues, rep_two,
      show 2 * (3 * n + 2) = 3 * (2 * n + 1) + 1 by omega]; rfl
  rw [e]
  obtain ⟨t, ds', e1, e2⟩ := inc_split ds hd
  rw [e2, e1]
  refine Reach.trans' (carry t (false :: ds') _ R) ?_
  refine Reach.trans' (erase_phase t true (List.replicate (3 * n + 1) true) ds' (cons false (enc bs L)) R) ?_
  rw [← e, show enc (false :: bs) L = cons true (cons false (enc bs L)) from rfl, rep_one_comm, ← rep1,
    show 3 * (2 * n + 1) + 1 = 2 * (3 * n) + 4 by omega]
  refine Reach.trans' (back_block (3 * n) _ _) ?_
  show Reach _ ⟨cons true (cons false (enc (List.replicate (3 * n + 1) false ++ true :: bs) L)), _, .E⟩
  rw [enc_falses]
  exact Reach.refl' _

/-! ## The overflowing count -/

theorem enc_trues_L0 (m : Nat) : enc (List.replicate m true) L0 = rep (2 * m + 2) [true] blank := by
  rw [← List.append_nil (List.replicate m true), enc_trues, rep_two]
  show rep (2 * m) [true] (cons true (cons true blank)) = _
  rw [rep_one_comm, rep_one_comm]; rfl

/-- The string `1 1^m` overflows: it becomes `0^(m+1)`, and the head stands one cell before the counter. -/
theorem overflow_true (m : Nat) (ds : List Bool) (hd : false ∈ ds) (R : Tape) :
    Reach ⟨enc (false :: true :: List.replicate m true) L0, ctr ds R, .E⟩
      ⟨enc (false :: List.replicate (m + 1) false) L0, cons false (ctr (inc ds) R), .E⟩ := by
  obtain ⟨t, ds', e1, e2⟩ := inc_split ds hd
  rw [e2, e1]
  refine Reach.trans' (carry t (false :: ds') _ R) ?_
  refine Reach.trans' (erase_phase t true (List.replicate m true) ds' L0 R) ?_
  have e : enc (true :: List.replicate m true) L0 = rep (2 * m + 4) [true] (cons false blank) := by
    show enc (List.replicate (m + 1) true) L0 = _
    rw [enc_trues_L0, cons_false_blank, show 2 * (m + 1) + 2 = 2 * m + 4 by omega]
  rw [e]
  refine Reach.trans' (back_block m _ _) ?_
  show Reach _ ⟨cons true (cons false (enc (List.replicate (m + 1) false) L0)), _, .E⟩
  rw [← List.append_nil (List.replicate (m + 1) false), enc_falses]
  exact Reach.refl' _

/-- The string `0 1^m` overflows: it becomes `1 0^(m+1)`, one bit longer, and the head stands on the second cell of the
counter. -/
theorem overflow_false (m : Nat) (ds : List Bool) (hd : false ∈ ds) (R Z : Tape)
    (hZ : ctr (inc ds) R = cons false Z) :
    Reach ⟨enc (false :: false :: List.replicate m true) L0, ctr ds R, .E⟩
      ⟨enc (false :: true :: List.replicate (m + 1) false) L0, Z, .E⟩ := by
  obtain ⟨t, ds', e1, e2⟩ := inc_split ds hd
  rw [e2] at hZ
  rw [e1]
  refine Reach.trans' (carry t (false :: ds') _ R) ?_
  refine Reach.trans' (erase_phase t false (List.replicate m true) ds' L0 R) ?_
  rw [hZ]
  have e : enc (false :: List.replicate m true) L0 = cons true (cons false (rep (2 * m + 2) [true] blank)) := by
    show cons true (cons false (enc (List.replicate m true) L0)) = _
    rw [enc_trues_L0]
  rw [e]
  have h1 : steps 11 ⟨cons true (cons false (rep (2 * m + 2) [true] blank)), cons false (cons false (cons false Z)), .C⟩
      = some ⟨cons true (rep (2 * m + 2) [true] blank), cons false (cons true (cons true (cons false Z))), .C⟩ := rfl
  refine Reach.trans' (reach_of h1) ?_
  rw [← rep1, show (blank : Tape) = cons false blank from (cons_false_blank).symm]
  refine Reach.trans' (reach_of (shift (2 * m + 2 + 1) (cons false blank) (cons true (cons true (cons false Z))))) ?_
  have h2 : steps 4 ⟨cons false blank, cons false (rep (2 * m + 2 + 1) [true] (cons true (cons true (cons false Z)))), .C⟩
      = some ⟨cons false (cons true (cons true blank)),
          rep (2 * m + 2) [true] (cons true (cons true (cons false Z))), .B⟩ := rfl
  refine Reach.trans' (reach_of h2) ?_
  rw [rep_one_comm, rep_one_comm, ← rep1, ← rep1, show 2 * m + 2 + 1 + 1 = 2 * (m + 2) by omega, ← rep_two]
  refine Reach.trans' (reach_of (pairs (m + 2) _ _)) ?_
  rw [rep_succ, show app [false, true] (rep (m + 1) [false, true] (cons false (cons true (cons true blank))))
      = cons false (cons true (rep (m + 1) [false, true] (cons false (cons true (cons true blank))))) from rfl,
    rot01]
  have h3 : ∀ Q : Tape, steps 9 ⟨cons false (cons true (cons false Q)), cons false Z, .B⟩
      = some ⟨cons true (cons false (cons true (cons true Q))), Z, .E⟩ := fun _ => rfl
  refine Reach.trans' (reach_of (h3 _)) ?_
  have e5 : enc (false :: true :: List.replicate (m + 1) false) L0
      = cons true (cons false (cons true (cons true (rep (m + 1) [true, false] L0)))) := by
    show cons true (cons false (cons true (cons true (enc (List.replicate (m + 1) false) L0)))) = _
    rw [← List.append_nil (List.replicate (m + 1) false), enc_falses]; rfl
  rw [e5]
  exact Reach.refl' _

/-- **The halting tape**: E on `0 1 1`. -/
theorem halts_011 (L R : Tape) : Halts trans ⟨L, cons false (cons true (cons true R)), .E⟩ := ⟨2, _, rfl, rfl⟩

end H132322
