/-!
# Many regular steps at once for a word that counts down against a counter that counts up

Six holdouts (the family `1RB?RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_X---`) are proved to follow a map on configurations
made of a word of blocks and a counter written as gaps.  Its regular step applies `phi` twice to the word and adds one
to the counter.  Here both are read as binary numbers: a valid word is determined by its number `wn` (which a regular
step lowers by 2) and its bit count `bw`, and a counter by its value `val` (which a regular step raises by 1), its
width `kn` and what lies beyond it.  So `k` regular steps are a subtraction and an addition, followed by writing the
two numbers out again as lists (`dec`).

`far` runs any map with this regular step, jumping over the regular stretches and applying the map itself at the
others; `far_sound` says that its count is a number of steps of the map.
-/

namespace TM.WordCounter

/-! ## Numbers written as lists

The bits of a number, highest first, act on a list: a one puts a new entry `c` in front, a zero adds `p` to the first
entry. -/

/-- Add to the first entry. -/
def bmp (p : Nat) : List Nat → List Nat
  | [] => []
  | x :: V => (x + p) :: V

theorem bmp_bmp (p q : Nat) (T : List Nat) : bmp p (bmp q T) = bmp (q + p) T := by
  cases T <;> simp [bmp, Nat.add_assoc]

/-- The lowest `L` bits of `n` applied to `T`. -/
def dec (p c : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, T => T
  | L + 1, n, T => if n % 2 = 1 then c :: dec p c L (n / 2) T else bmp p (dec p c L (n / 2) T)

theorem dec_zeros (p c : Nat) (T : List Nat) : ∀ (m L n : Nat),
    dec p c (m + 1 + L) (2 ^ m * (2 * n + 1)) T = (c + p * m) :: dec p c L n T
  | 0, L, n => by
    rw [show 0 + 1 + L = L + 1 by omega]
    simp only [dec, Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.add_zero]
    rw [ite_eq_left (by omega), show (2 * n + 1) / 2 = n by omega]
  | m + 1, L, n => by
    rw [show m + 1 + 1 + L = (m + 1 + L) + 1 by omega]
    have e : 2 ^ (m + 1) * (2 * n + 1) = 2 * (2 ^ m * (2 * n + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
    simp only [dec]
    rw [e, ite_eq_right (by omega), show 2 * (2 ^ m * (2 * n + 1)) / 2 = 2 ^ m * (2 * n + 1) by omega,
      dec_zeros p c T m L n]
    simp only [bmp, Nat.mul_succ, Nat.add_assoc]

theorem dec_zero (p c : Nat) (T : List Nat) : ∀ m : Nat, dec p c m 0 T = bmp (p * m) T
  | 0 => by cases T <;> rfl
  | m + 1 => by
    simp only [dec]
    rw [ite_eq_right (by decide), show 0 / 2 = 0 from rfl, dec_zero p c T m, bmp_bmp, Nat.mul_succ]

/-! The same by halving the number, with short pieces read bit by bit from the top. -/

theorem dec_add (p c : Nat) (T : List Nat) : ∀ (h M n : Nat),
    dec p c (h + M) n T = dec p c h n (dec p c M (n / 2 ^ h) T)
  | 0, M, n => by simp [dec]
  | h + 1, M, n => by
    rw [show h + 1 + M = (h + M) + 1 by omega]
    simp only [dec]
    rw [dec_add p c T h M (n / 2), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2]

theorem dec_mod (p c : Nat) (T : List Nat) : ∀ (h n : Nat), dec p c h (n % 2 ^ h) T = dec p c h n T
  | 0, n => rfl
  | h + 1, n => by
    have e1 : n % 2 ^ (h + 1) % 2 = n % 2 :=
      Nat.mod_mod_of_dvd _ ⟨2 ^ h, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have e2 : n % 2 ^ (h + 1) / 2 = n / 2 % 2 ^ h := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ h) 2, Nat.mod_mul_right_div_self]
    simp only [dec]
    rw [e1, e2, dec_mod p c T h (n / 2)]

/-- The bits from the top, one by one. -/
def decS (p c n : Nat) : Nat → List Nat → List Nat
  | 0, T => T
  | L + 1, T => decS p c n L (if (n >>> L) % 2 = 1 then c :: T else bmp p T)

theorem decS_eq (p c n : Nat) : ∀ (L : Nat) (T : List Nat), decS p c n L T = dec p c L n T
  | 0, T => rfl
  | L + 1, T => by
    simp only [decS]
    rw [decS_eq p c n L, dec_add p c T L 1 n, Nat.shiftRight_eq_div_pow]
    simp only [dec]

/-- The same by halving. -/
def decF (p c : Nat) : Nat → Nat → Nat → List Nat → List Nat
  | 0, L, n, T => decS p c n L T
  | s + 1, L, n, T =>
    if n = 0 then bmp (p * L) T
    else if L ≤ 60 then decS p c n L T
    else decF p c s (L / 2) (n &&& (2 ^ (L / 2) - 1)) (decF p c s (L - L / 2) (n >>> (L / 2)) T)

theorem decF_eq (p c : Nat) : ∀ (s L n : Nat) (T : List Nat), decF p c s L n T = dec p c L n T
  | 0, L, n, T => decS_eq p c n L T
  | s + 1, L, n, T => by
    simp only [decF]
    split
    · rename_i h; subst h; rw [dec_zero]
    · split
      · exact decS_eq p c n L T
      · rw [decF_eq p c s, decF_eq p c s, Nat.and_two_pow_sub_one_eq_mod, dec_mod, Nat.shiftRight_eq_div_pow,
          ← dec_add, show L / 2 + (L - L / 2) = L by omega]

/-! And back: pieces `(v, l)` of `l` bits, lowest first, put together in pairs. -/

/-- The number (and its length) that a list of pieces stands for. -/
def total : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | (v, l) :: S => (v + 2 ^ l * (total S).1, l + (total S).2)

/-- Neighbours put together. -/
def pairUp : List (Nat × Nat) → List (Nat × Nat)
  | (v, l) :: (v', l') :: S => (v + v' <<< l, l + l') :: pairUp S
  | S => S

theorem total_pairUp : ∀ S : List (Nat × Nat), total (pairUp S) = total S
  | [] => rfl
  | [_] => rfl
  | (v, l) :: (v', l') :: S => by
    simp only [pairUp, total, total_pairUp S, Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_add, Nat.add_assoc,
      Nat.mul_assoc, Nat.mul_comm (2 ^ l) v']

/-- All pieces put together. -/
def sumUp : Nat → List (Nat × Nat) → Nat × Nat
  | 0, S => total S
  | s + 1, S => match S with
    | [] => (0, 0)
    | [q] => q
    | _ => sumUp s (pairUp S)

theorem sumUp_eq : ∀ (s : Nat) (S : List (Nat × Nat)), sumUp s S = total S
  | 0, S => rfl
  | s + 1, S => by
    simp only [sumUp]
    split
    · rfl
    · rename_i q; obtain ⟨v, l⟩ := q; simp [total]
    · rw [sumUp_eq s, total_pairUp]

/-! ## The word -/

/-- The word map on the reversed word (last block first). -/
def phi : List Nat → List Nat
  | b :: x :: W => List.replicate ((b - 1) / 2) 1 ++ (x + 2) :: W
  | W => W

/-- A valid word: the first block (the last of the list) even and at least 2, the others odd. -/
def goodW : List Nat → Bool
  | [] => false
  | [x] => x % 2 == 0 && 2 ≤ x
  | b :: x :: W => b % 2 == 1 && goodW (x :: W)

/-- The word's number: how many `phi` steps it lasts. -/
def wn : List Nat → Nat
  | [] => 0
  | [_] => 0
  | x :: y :: V => 2 ^ ((x - 1) / 2) * (2 * wn (y :: V) + 1)

/-- The word's bit count. -/
def bw : List Nat → Nat
  | [] => 0
  | [x] => (x - 2) / 2
  | x :: y :: V => (x - 1) / 2 + 1 + bw (y :: V)

/-- **A valid word is determined by its bit count and its number.** -/
theorem decW_enc : ∀ W : List Nat, goodW W = true → dec 2 1 (bw W) (wn W) [2] = W
  | [], h => by simp [goodW] at h
  | [x], h => by
    simp only [goodW, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [bw, wn]
    rw [dec_zero]; simp only [bmp]; congr 1; omega
  | b :: x :: W, h => by
    simp only [goodW, Bool.and_eq_true, beq_iff_eq] at h
    simp only [bw, wn]
    rw [dec_zeros, decW_enc (x :: W) h.2]; congr 1; omega

theorem goodW_ones : ∀ (m : Nat) (X : List Nat), goodW X = true → goodW (List.replicate m 1 ++ X) = true
  | 0, X, h => h
  | m + 1, X, h => by
    have ih := goodW_ones m X h
    rw [List.replicate_succ, List.cons_append]
    match e : List.replicate m 1 ++ X, ih with
    | [], ih => simp [goodW] at ih
    | y :: V, ih => simp only [goodW, ih]; rfl

theorem wn_ones : ∀ (m : Nat) (X : List Nat), X ≠ [] →
    wn (List.replicate m 1 ++ X) + 1 = 2 ^ m * (wn X + 1) ∧ bw (List.replicate m 1 ++ X) = m + bw X
  | 0, X, _ => by simp
  | m + 1, X, h => by
    obtain ⟨i1, i2⟩ := wn_ones m X h
    rw [List.replicate_succ, List.cons_append]
    match e : List.replicate m 1 ++ X with
    | [] => simp at e; exact absurd e.2 h
    | y :: V =>
      rw [e] at i1 i2
      simp only [wn, bw, i2]
      have : 2 ^ (m + 1) * (wn X + 1) = 2 * (2 ^ m * (wn X + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
      rw [this, ← i1]; simp; omega

theorem goodW_add2 (x : Nat) (V : List Nat) (h : goodW (x :: V) = true) :
    goodW ((x + 2) :: V) = true ∧ wn ((x + 2) :: V) = 2 * wn (x :: V) ∧ bw ((x + 2) :: V) = bw (x :: V) + 1 := by
  match V with
  | [] =>
    simp only [goodW, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, wn, bw] at h ⊢
    exact ⟨⟨by omega, by omega⟩, trivial, by omega⟩
  | y :: V =>
    simp only [goodW, Bool.and_eq_true, beq_iff_eq, wn, bw] at h ⊢
    refine ⟨⟨by omega, h.2⟩, ?_, by omega⟩
    rw [show (x + 2 - 1) / 2 = (x - 1) / 2 + 1 by omega, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]

/-- `phi` lowers the number by one and keeps the bit count. -/
theorem phi_spec (W : List Nat) (h : goodW W = true) (hw : 1 ≤ wn W) :
    goodW (phi W) = true ∧ wn (phi W) + 1 = wn W ∧ bw (phi W) = bw W := by
  match W with
  | [] => simp [wn] at hw
  | [_] => simp [wn] at hw
  | b :: x :: V =>
    simp only [goodW, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨a1, a2, a3⟩ := goodW_add2 x V h.2
    obtain ⟨o1, o2⟩ := wn_ones ((b - 1) / 2) ((x + 2) :: V) (by simp)
    simp only [phi]
    exact ⟨goodW_ones _ _ a1, by rw [o1, a2, wn], by rw [o2, a3, bw]; omega⟩

/-! ## The counter

A list of gaps, lowest first.  A gap `3m + 2` is `m` zeros and a one; the first gap that is not of this form ends the
counter, and its `g / 3` triples are zeros that the counter can still grow into. -/

/-- The value of the counter. -/
def val : List Nat → Nat
  | [] => 0
  | g :: G => if g % 3 = 2 then 2 ^ (g / 3) * (2 * val G + 1) else 0

/-- Its width: up to the first misaligned gap. -/
def kn : List Nat → Nat
  | [] => 0
  | g :: G => if g % 3 = 2 then g / 3 + 1 + kn G else g / 3

/-- The first misaligned gap mod 3 and the gaps after it. -/
def beyond : List Nat → Option (Nat × List Nat)
  | [] => none
  | g :: G => if g % 3 = 2 then beyond G else some (g % 3, G)

/-- Adding one; `z` gaps of 2 (ones) have been read. -/
def inc : Nat → List Nat → List Nat
  | z, [] => [3 * z + 2]
  | z, g :: G => if g = 2 then inc (z + 1) G else if 3 ≤ g then (3 * z + 2) :: (g - 3) :: G else []

/-- The counter can be raised by `k` without reaching its misaligned gap. -/
def room (C : List Nat) (k : Nat) : Prop := beyond C ≠ none → val C + k < 2 ^ kn C

theorem inc_spec : ∀ (C : List Nat) (z : Nat), room C 1 →
    val (inc z C) = 2 ^ z * (val C + 1) ∧ beyond (inc z C) = beyond C ∧
    (beyond C ≠ none → kn (inc z C) = z + kn C)
  | [], z, _ => by
    simp [inc, val, beyond, show (3 * z + 2) % 3 = 2 by omega, show (3 * z + 2) / 3 = z by omega]
  | g :: G, z, h => by
    by_cases h2 : g = 2
    · subst h2
      have hr : room G 1 := by
        intro hb
        have := h (by simpa [beyond] using hb)
        simp only [val, kn, show 2 % 3 = 2 by decide, ite_true, show 2 / 3 = 0 by decide, Nat.pow_zero, Nat.one_mul,
          Nat.zero_add, Nat.pow_add, Nat.pow_one] at this
        omega
      obtain ⟨i1, i2, i3⟩ := inc_spec G (z + 1) hr
      simp only [inc, ite_true, val, kn, beyond, show 2 % 3 = 2 by decide, show 2 / 3 = 0 by decide]
      refine ⟨?_, i2, fun hb => by rw [i3 hb]; omega⟩
      rw [i1, Nat.pow_succ, Nat.mul_assoc]; congr 1; omega
    · by_cases h3 : 3 ≤ g
      · simp only [inc, ite_eq_right h2, ite_eq_left h3, val, kn, beyond, show (3 * z + 2) % 3 = 2 by omega, ite_true,
          show (3 * z + 2) / 3 = z by omega, show (g - 3) % 3 = g % 3 by omega]
        have e : 2 ^ (g / 3) = 2 * 2 ^ ((g - 3) / 3) := by
          rw [show g / 3 = (g - 3) / 3 + 1 by omega, Nat.pow_succ]; omega
        refine ⟨?_, trivial, fun _ => ?_⟩
        · split
          · rw [e, Nat.mul_assoc]
          · simp
        · split <;> omega
      · exfalso
        have := h (by simp [beyond, show g % 3 ≠ 2 by omega])
        simp [val, kn, show g % 3 ≠ 2 by omega, show g / 3 = 0 by omega] at this

/-- What the gaps of a counter are built on: its misaligned gap without the triples, and the gaps after it. -/
def base : Option (Nat × List Nat) → List Nat
  | none => []
  | some (r, T) => r :: T

/-- **A counter is determined by its value, its width and what lies beyond** (without a misaligned gap, any width
that holds the value will do). -/
theorem decC_enc : ∀ (C : List Nat) (L : Nat), (beyond C = none → val C < 2 ^ L) → (beyond C ≠ none → L = kn C) →
    dec 3 2 L (val C) (base (beyond C)) = C
  | [], L, _, _ => by simp only [val, beyond]; rw [dec_zero]; rfl
  | g :: G, L, h1, h2 => by
    by_cases hg : g % 3 = 2
    · simp only [val, kn, beyond, ite_eq_left hg] at h1 h2 ⊢
      have hL : g / 3 + 1 ≤ L := by
        by_cases hb : beyond G = none
        · have := h1 hb
          rcases Nat.lt_or_ge (g / 3) L with h | h
          · exact h
          · have p := Nat.pow_le_pow_right (n := 2) (by decide) h
            have q := Nat.le_mul_of_pos_right (2 ^ (g / 3)) (show 0 < 2 * val G + 1 by omega)
            omega
        · have := h2 hb; omega
      obtain ⟨L', rfl⟩ : ∃ L', L = g / 3 + 1 + L' := ⟨L - (g / 3 + 1), by omega⟩
      rw [dec_zeros, decC_enc G L' ?_ (fun hb => by have := h2 hb; omega)]
      · congr 1; omega
      · intro hb
        have := h1 hb
        rw [Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.mul_assoc] at this
        have := Nat.lt_of_mul_lt_mul_left this
        omega
    · simp only [val, kn, beyond, ite_eq_right hg] at h1 h2 ⊢
      rw [dec_zero, h2 (by simp)]
      simp only [base, bmp]
      congr 1; omega

/-! ## Reading the two numbers quickly -/

/-- The pieces of a word, at least 40 bits each. -/
def piecesW : Nat → Nat → List Nat → List (Nat × Nat)
  | v, l, x :: y :: V =>
    let v' := v + 1 <<< (l + (x - 1) / 2)
    let l' := l + (x - 1) / 2 + 1
    if l' < 40 then piecesW v' l' (y :: V) else (v', l') :: piecesW 0 0 (y :: V)
  | v, l, [x] => [(v, l + (x - 2) / 2)]
  | v, l, [] => [(v, l)]

theorem piecesW_eq : ∀ (W : List Nat) (v l : Nat),
    total (piecesW v l W) = (v + 2 ^ l * wn W, l + bw W)
  | [], v, l => by simp [piecesW, total, wn, bw]
  | [x], v, l => by simp [piecesW, total, wn, bw]
  | x :: y :: V, v, l => by
    simp only [piecesW]
    split
    · rw [piecesW_eq (y :: V)]
      simp only [wn, bw, Nat.one_shiftLeft, Nat.pow_add, Nat.pow_one, Prod.mk.injEq]
      refine ⟨by grind, by omega⟩
    · simp only [total]
      rw [piecesW_eq (y :: V)]
      simp only [wn, bw, Nat.one_shiftLeft, Nat.pow_add, Nat.pow_one, Prod.mk.injEq, Nat.pow_zero, Nat.zero_add,
        Nat.one_mul]
      refine ⟨by grind, by omega⟩

/-- The pieces of a counter, and what lies beyond. -/
def piecesC : Nat → Nat → List Nat → List (Nat × Nat) × Option (Nat × List Nat)
  | v, l, [] => ([(v, l)], none)
  | v, l, g :: G =>
    if g % 3 = 2 then
      let v' := v + 1 <<< (l + g / 3)
      let l' := l + g / 3 + 1
      if l' < 40 then piecesC v' l' G else
        let r := piecesC 0 0 G
        ((v', l') :: r.1, r.2)
    else ([(v, l + g / 3)], some (g % 3, G))

theorem piecesC_eq : ∀ (C : List Nat) (v l : Nat),
    total (piecesC v l C).1 = (v + 2 ^ l * val C, l + kn C) ∧ (piecesC v l C).2 = beyond C
  | [], v, l => by simp [piecesC, total, val, kn, beyond]
  | g :: G, v, l => by
    simp only [piecesC, val, kn, beyond]
    split
    · split
      · obtain ⟨i1, i2⟩ := piecesC_eq G (v + 1 <<< (l + g / 3)) (l + g / 3 + 1)
        refine ⟨?_, i2⟩
        rw [i1]
        simp only [Nat.one_shiftLeft, Nat.pow_add, Nat.pow_one, Prod.mk.injEq]
        refine ⟨by grind, by omega⟩
      · obtain ⟨i1, i2⟩ := piecesC_eq G 0 0
        refine ⟨?_, i2⟩
        simp only [total]
        rw [i1]
        simp only [Nat.one_shiftLeft, Nat.pow_add, Nat.pow_one, Prod.mk.injEq, Nat.pow_zero, Nat.zero_add,
          Nat.one_mul]
        refine ⟨by grind, by omega⟩
    · simp [total]

/-! ## Jumps -/

/-- `k` regular steps, one at a time. -/
def reg : Nat → List Nat × List Nat → List Nat × List Nat
  | 0, c => c
  | k + 1, c => reg k (phi (phi c.1), inc 0 c.2)

/-- `k` regular steps at once. -/
def jump (W C : List Nat) (k : Nat) : List Nat × List Nat :=
  let v := val C + k
  let t := beyond C
  (dec 2 1 (bw W) (wn W - 2 * k) [2], dec 3 2 (if t.isNone then v.log2 + 1 else kn C) v (base t))

theorem reg_spec : ∀ (k : Nat) (W C : List Nat), goodW W = true → 2 * k ≤ wn W → room C k →
    goodW (reg k (W, C)).1 = true ∧ wn (reg k (W, C)).1 + 2 * k = wn W ∧ bw (reg k (W, C)).1 = bw W ∧
    val (reg k (W, C)).2 = val C + k ∧ beyond (reg k (W, C)).2 = beyond C ∧
    (beyond C ≠ none → kn (reg k (W, C)).2 = kn C)
  | 0, W, C, h, _, _ => ⟨h, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | k + 1, W, C, h, hw, hr => by
    obtain ⟨p1, p2, p3⟩ := phi_spec W h (by omega)
    obtain ⟨q1, q2, q3⟩ := phi_spec (phi W) p1 (by omega)
    obtain ⟨c1, c2, c3⟩ := inc_spec C 0 (fun hb => by have := hr hb; omega)
    simp only [Nat.pow_zero, Nat.one_mul] at c1
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := reg_spec k (phi (phi W)) (inc 0 C) q1 (by omega) (by
      intro hb
      rw [c2] at hb
      rw [c1, c3 hb, Nat.zero_add]
      have := hr hb; omega)
    simp only [reg]
    refine ⟨r1, by omega, by omega, by rw [r4, c1]; omega, by rw [r5, c2], fun hb => ?_⟩
    rw [r6 (by rw [c2]; exact hb), c3 hb, Nat.zero_add]

/-- **The jump is the `k` regular steps.** -/
theorem jump_eq (W C : List Nat) (k : Nat) (h : goodW W = true) (hw : 2 * k ≤ wn W) (hr : room C k) :
    jump W C k = reg k (W, C) := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := reg_spec k W C h hw hr
  have e1 := decW_enc _ r1
  have e2 := decC_enc (reg k (W, C)).2 (if (beyond C).isNone then (val C + k).log2 + 1 else kn C)
    (by intro hb
        rw [r5] at hb
        rw [r4, hb]; exact Nat.lt_log2_self)
    (by intro hb
        rw [r5] at hb
        rw [r6 hb]
        cases e : beyond C with
        | none => exact absurd e hb
        | some _ => rfl)
  rw [r4, r5] at e2
  rw [r3, show wn (reg k (W, C)).1 = wn W - 2 * k by omega] at e1
  simp only [jump]
  rw [e1, e2]

/-! ## Running a map with this regular step -/

/-- A configuration: the word, the counter's lowest part and its gaps (`a` stands for the gap `3a - 1`). -/
abbrev Cfg := List Nat × Nat × List Nat

/-- The counter as one list of gaps. -/
def gaps (a : Nat) (G : List Nat) : List Nat := (3 * (a - 1) + 2) :: G

/-- And back. -/
def ofGaps (W : List Nat) : List Nat → Cfg
  | [] => (W, 0, [])
  | g :: G => (W, g / 3 + 1, G)

theorem gaps_ofGaps (a : Nat) (G W : List Nat) (ha : 1 ≤ a) : ofGaps W (gaps a G) = (W, a, G) := by
  simp only [ofGaps, gaps]; rw [show (3 * (a - 1) + 2) / 3 + 1 = a by omega]

theorem inc_head : ∀ (C : List Nat) (z : Nat), room C 1 → ∃ a G, 1 ≤ a ∧ inc z C = gaps a G
  | [], z, _ => ⟨z + 1, [], by omega, rfl⟩
  | g :: G, z, h => by
    by_cases h2 : g = 2
    · subst h2
      simp only [inc, ite_true]
      refine inc_head G (z + 1) ?_
      intro hb
      have := h (by simpa [beyond] using hb)
      simp only [val, kn, show 2 % 3 = 2 by decide, ite_true, show 2 / 3 = 0 by decide, Nat.pow_zero, Nat.one_mul,
        Nat.zero_add, Nat.pow_add, Nat.pow_one] at this
      omega
    · by_cases h3 : 3 ≤ g
      · exact ⟨z + 1, (g - 3) :: G, by omega, by simp [inc, h2, h3, gaps]⟩
      · exfalso
        have := h (by simp [beyond, show g % 3 ≠ 2 by omega])
        simp [val, kn, show g % 3 ≠ 2 by omega, show g / 3 = 0 by omega] at this

/-- The map `f` takes the regular step wherever the word lasts and the counter has room. -/
def Regular (f : Cfg → Option Cfg) : Prop :=
  ∀ (W : List Nat) (a : Nat) (G : List Nat), goodW W = true → 2 ≤ wn W → 1 ≤ a → room (gaps a G) 1 →
    f (W, a, G) = some (ofGaps (phi (phi W)) (inc 0 (gaps a G)))

/-- `k` steps of a map. -/
def iter (f : Cfg → Option Cfg) : Nat → Cfg → Option Cfg
  | 0, c => some c
  | k + 1, c => (f c).bind (iter f k)

theorem iter_add (f : Cfg → Option Cfg) : ∀ (m n : Nat) (c c' : Cfg), iter f m c = some c' →
    iter f (m + n) c = iter f n c'
  | 0, n, c, c', h => by cases h; rw [Nat.zero_add]
  | m + 1, n, c, c', h => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [iter] at h ⊢
    cases e : f c with
    | none => rw [e] at h; cases h
    | some c1 => rw [e] at h; exact iter_add f m n c1 c' h

theorem iter_reg {f : Cfg → Option Cfg} (hf : Regular f) : ∀ (k : Nat) (W : List Nat) (a : Nat) (G : List Nat),
    goodW W = true → 2 * k ≤ wn W → 1 ≤ a → room (gaps a G) k →
    iter f k (W, a, G) = some (ofGaps (reg k (W, gaps a G)).1 (reg k (W, gaps a G)).2)
  | 0, W, a, G, _, _, ha, _ => by simp only [iter, reg, gaps_ofGaps a G W ha]
  | k + 1, W, a, G, h, hw, ha, hr => by
    have hr1 : room (gaps a G) 1 := fun hb => by have := hr hb; omega
    obtain ⟨p1, p2, -⟩ := phi_spec W h (by omega)
    obtain ⟨q1, q2, -⟩ := phi_spec (phi W) p1 (by omega)
    obtain ⟨c1, c2, c3⟩ := inc_spec (gaps a G) 0 hr1
    simp only [Nat.pow_zero, Nat.one_mul] at c1
    obtain ⟨a', G', ha', e⟩ := inc_head (gaps a G) 0 hr1
    simp only [iter, hf W a G h (by omega) ha hr1, Option.bind_some, reg]
    rw [e] at c1 c2 c3 ⊢
    rw [gaps_ofGaps a' G' _ ha']
    refine iter_reg hf k _ a' G' q1 (by omega) ha' ?_
    intro hb
    rw [c2] at hb
    rw [c1, c3 hb, Nat.zero_add]
    have := hr hb; omega

/-- How many regular steps can be taken: until the word is used up or the counter reaches its misaligned gap. -/
def span (W C : List Nat) : Nat :=
  match beyond C with
  | none => wn W / 2
  | some _ => min (wn W / 2) (2 ^ kn C - 1 - val C)

/-- `span` and `jump` together, computed from pieces: the number of regular steps and where they lead. -/
def leap (W : List Nat) (a : Nat) (G : List Nat) : Nat × Cfg :=
  let w := sumUp 64 (piecesW 0 0 W)
  let r := piecesC 0 0 (gaps a G)
  let c := sumUp 64 r.1
  let k := match r.2 with
    | none => w.1 >>> 1
    | some _ => min (w.1 >>> 1) (1 <<< c.2 - 1 - c.1)
  if k = 0 then (0, (W, a, G)) else
    let v := c.1 + k
    (k, ofGaps (decF 2 1 64 w.2 (w.1 - 2 * k) [2])
      (decF 3 2 64 (if r.2.isNone then v.log2 + 1 else c.2) v (base r.2)))

theorem leap_eq (W : List Nat) (a : Nat) (G : List Nat) : leap W a G =
    (span W (gaps a G), if span W (gaps a G) = 0 then (W, a, G)
      else ofGaps (jump W (gaps a G) (span W (gaps a G))).1 (jump W (gaps a G) (span W (gaps a G))).2) := by
  obtain ⟨c1, c2⟩ := piecesC_eq (gaps a G) 0 0
  have w1 := piecesW_eq W 0 0
  simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] at c1 w1
  have hk : (match beyond (gaps a G) with
      | none => wn W >>> 1
      | some _ => min (wn W >>> 1) (1 <<< kn (gaps a G) - 1 - val (gaps a G))) = span W (gaps a G) := by
    unfold span
    simp only [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, Nat.pow_one]
  simp only [leap, sumUp_eq, c1, w1, c2, hk, decF_eq, jump]
  split
  · rename_i h; rw [h]
  · rfl

/-- Run the map for `n` rounds, each a jump over the regular steps and one application of the map, and count its
steps; a round that fails ends the run. -/
@[specialize] def far (f : Cfg → Option Cfg) : Nat → Nat → Cfg → Nat × Cfg
  | 0, N, c => (N, c)
  | n + 1, N, (W, a, G) =>
    let q := if goodW W && decide (1 ≤ a) then leap W a G else (0, (W, a, G))
    match f q.2 with
    | some c2 => far f n (N + q.1 + 1) c2
    | none => (N + q.1, q.2)

/-- **The count of `far` is a number of steps of the map.** -/
theorem far_sound {f : Cfg → Option Cfg} (hf : Regular f) (s : Cfg) : ∀ (n N : Nat) (c : Cfg),
    iter f N s = some c → iter f (far f n N c).1 s = some (far f n N c).2
  | 0, N, c, h => h
  | n + 1, N, (W, a, G), h => by
    have hj : iter f (N + (if goodW W && decide (1 ≤ a) then leap W a G else (0, (W, a, G))).1) s
        = some (if goodW W && decide (1 ≤ a) then leap W a G else (0, (W, a, G))).2 := by
      by_cases hg : (goodW W && decide (1 ≤ a)) = true
      · rw [ite_eq_left hg, leap_eq]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        generalize hk : span W (gaps a G) = k
        by_cases h0 : k = 0
        · simp only [ite_eq_left h0]; rw [h0]; exact h
        · simp only [ite_eq_right h0]
          have hw : 2 * k ≤ wn W := by
            subst hk; unfold span; split <;> omega
          have hr : room (gaps a G) k := by
            intro hb
            unfold span at hk
            split at hk
            · rename_i e; exact absurd e hb
            · omega
          rw [iter_add f N k s _ h, iter_reg hf k W a G hg.1 hw hg.2 hr, jump_eq W _ k hg.1 hw hr]
      · rw [ite_eq_right hg]; exact h
    simp only [far]
    generalize (if goodW W && decide (1 ≤ a) then leap W a G else (0, (W, a, G))) = q at hj ⊢
    cases e : f q.2 with
    | none => exact hj
    | some c2 =>
      refine far_sound hf s n (N + q.1 + 1) c2 ?_
      rw [iter_add f (N + q.1) 1 s q.2 hj]
      simp [iter, e]

end TM.WordCounter
