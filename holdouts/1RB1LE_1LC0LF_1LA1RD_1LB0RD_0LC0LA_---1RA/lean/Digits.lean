import Safety

/-!
# From a moment with digits only, the next reset is regular

Between two resets there is often a moment with no nonzero gap left: `.a (zeros n []) 0 R` with only gaps 0 on the left, and
on the right only digits (blocks `4d + 1`), at least one, before the last block, a positive multiple of 4 (`Digits R`).

* `digits_safe`: from every such moment with `n % 4 < 2` the machine cannot halt before the next reset, and the list of gaps
  at that reset is regular.  There is no condition on the length or on the digits.
* `digits_then_two`: so a halt after such a moment has to pass at least two resets.

So a reset with an irregular list can follow one with a regular list only if there is no such moment between them.  The proof
is the closed tape language `certDigits` of `SafetyCheck.lean`; the lemmas are those of `Safety.lean`.

Hand-written.
-/

namespace H5088

open TM Cert

/-- Digits, at least one, before a last block that is a positive multiple of 4. -/
inductive Digits : List Nat → Prop
  | last (d e : Nat) : Digits [4 * d + 1, 4 * e + 4]
  | cons (d : Nat) {R : List Nat} : Digits R → Digits ((4 * d + 1) :: R)

/-- The left state after `n` gaps 0. -/
def zs (n : Nat) : Nat := ev certDigits.tL n

/-- The right states of such words are closed under a further digit, and in the set with the left states of the gaps 0. -/
def wordOk (s : Nat) : Bool :=
  let z s := nx certDigits.tR s false
  let o s := nx certDigits.tR s true
  (!lastR.testBit s || (lastR.testBit (o (o (o (o s)))) && openR.testBit (o (z s)))) &&
  (!openR.testBit s || (openR.testBit (o (o (o (o s)))) && wordR.testBit (z s))) &&
  (!wordR.testBit s || (openR.testBit (o s) && certDigits.isLive .A (zs 0) (z s) && certDigits.isLive .A (zs 1) (z s) &&
    certDigits.isLive .A (zs 4) (z s) && certDigits.isLive .A (zs 5) (z s) &&
    certDigits.isLive .A (zs 8) (z s) && certDigits.isLive .A (zs 9) (z s)))

theorem wordOks : allBelow certDigits.nR wordOk = true := by decide +kernel

theorem word_spec {s : Nat} {t : Tape} (h : Rd certDigits.tR t s) : wordOk s = true :=
  allBelow_spec wordOks s (h.ltR certDigits_check)

theorem last_rd : ∀ e, ∃ s, Rd certDigits.tR (rep (4 * e + 4) [true] blank) s ∧ lastR.testBit s = true
  | 0 => ⟨_, .cons true (.cons true (.cons true (.cons true .blank))), by decide +kernel⟩
  | e + 1 => by
    obtain ⟨s, h, hs⟩ := last_rd e
    have h1 := word_spec h
    simp only [wordOk, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    exact ⟨_, .cons true (.cons true (.cons true (.cons true h))), h1.1.1.1⟩

theorem open_rd {t : Tape} {s : Nat} (h : Rd certDigits.tR (cons true t) s) (hs : openR.testBit s = true) :
    ∀ d, ∃ s', Rd certDigits.tR (rep (4 * d + 1) [true] t) s' ∧ openR.testBit s' = true
  | 0 => ⟨s, h, hs⟩
  | d + 1 => by
    obtain ⟨s', h', hs'⟩ := open_rd h hs d
    have h1 := word_spec h'
    simp only [wordOk, hs', Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    exact ⟨_, .cons true (.cons true (.cons true (.cons true h'))), h1.1.2.1⟩

theorem Digits.rd {R : List Nat} (h : Digits R) : ∃ s, Rd certDigits.tR (rtape R) s ∧ wordR.testBit s = true := by
  induction h with
  | last d e =>
    obtain ⟨s, h, hs⟩ := last_rd e
    have h1 := word_spec h
    simp only [wordOk, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    obtain ⟨s', h', hs'⟩ := open_rd (.cons true (.cons false h)) h1.1.1.2 d
    have h2 := word_spec h'
    simp only [wordOk, hs', Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
    exact ⟨_, .cons false h', h2.1.2.2⟩
  | cons d _ ih =>
    obtain ⟨s, h, hs⟩ := ih
    have h1 := word_spec h
    simp only [wordOk, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    obtain ⟨s', h', hs'⟩ := open_rd (.cons true h) h1.2.1.1.1.1.1.1 d
    have h2 := word_spec h'
    simp only [wordOk, hs', Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
    exact ⟨_, .cons false h', h2.1.2.2⟩

theorem rd_zs : ∀ n, Rd certDigits.tL (ltape (zeros n [])) (zs n)
  | 0 => .blank
  | n + 1 => .cons true (rd_zs n)

theorem zs_period : ∀ n, 8 ≤ n → zs (n + 4) = zs n := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    show nx certDigits.tL (zs (k + 8 + 4)) true = nx certDigits.tL (zs (k + 8)) true
    rw [ih (by omega)]

theorem zs_cases (n : Nat) (h : n % 4 < 2) :
    zs n = zs 0 ∨ zs n = zs 1 ∨ zs n = zs 4 ∨ zs n = zs 5 ∨ zs n = zs 8 ∨ zs n = zs 9 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h12 : 12 ≤ n
    · have := ih (n - 4) (by omega) (by omega)
      rwa [← zs_period (n - 4) (by omega), show n - 4 + 4 = n by omega] at this
    · have : n = 0 ∨ n = 1 ∨ n = 4 ∨ n = 5 ∨ n = 8 ∨ n = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem Digits.inv {R : List Nat} (hR : Digits R) {n : Nat} (hn : n % 4 < 2) :
    Inv certDigits (Fr.a (zeros n []) 0 R).cfg := by
  obtain ⟨s, hr, hs⟩ := hR.rd
  have h1 := word_spec hr
  simp only [wordOk, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  refine ⟨zs n, _, ?_, rd_zs n, .cons false hr⟩
  show certDigits.isLive .A (zs n) _ = true
  obtain ⟨⟨⟨⟨⟨⟨_, a⟩, b⟩, c⟩, d⟩, e⟩, f⟩ := h1.2
  rcases zs_cases n hn with h | h | h | h | h | h <;> rw [h] <;> assumption

/-- **After a moment with digits only, the next reset is regular.**  If the machine halts `k` steps after such a moment, it
passes a reset with a regular list on the way. -/
theorem digits_safe {R : List Nat} (hR : Digits R) {n : Nat} (hn : n % 4 < 2) {k : Nat} {c : Config}
    (hk : steps k (Fr.a (zeros n []) 0 R).cfg = some c) (hs : step c = none) :
    ∃ m L p, 0 < m ∧ m ≤ k ∧ 7 ≤ p ∧ p % 2 = 1 ∧ Reg L ∧
      steps m (Fr.a (zeros n []) 0 R).cfg = some (Fr.a L p []).cfg := by
  obtain ⟨m, d, h0, hm, hd, L, p, h7, h2, hL, rfl⟩ := (hR.inv hn).safe certDigits_check k hk hs
  exact ⟨m, L, p, h0, hm, h7, h2, hL rfl, hd⟩

/-- A halt after such a moment has to pass at least two resets, and the first of them has a regular list. -/
theorem digits_then_two {R : List Nat} (hR : Digits R) {n : Nat} (hn : n % 4 < 2) {k : Nat} {c : Config}
    (hk : steps k (Fr.a (zeros n []) 0 R).cfg = some c) (hs : step c = none) :
    ∃ m L p m' L' p', m < m' ∧ m' ≤ k ∧ 7 ≤ p ∧ p % 2 = 1 ∧ Reg L ∧ 7 ≤ p' ∧ p' % 2 = 1 ∧
      steps m (Fr.a (zeros n []) 0 R).cfg = some (Fr.a L p []).cfg ∧
      steps m' (Fr.a (zeros n []) 0 R).cfg = some (Fr.a L' p' []).cfg := by
  obtain ⟨m, L, p, h0, hm, h7, h2, hL, hd⟩ := digits_safe hR hn hk hs
  have hk' : steps (k - m) (Fr.a L p []).cfg = some c := by
    rw [← steps_from m hd, show m + (k - m) = k by omega]; exact hk
  obtain ⟨m', L', p', g0, gm, g7, g2, gd⟩ := safe hL h7 h2 hk' hs
  exact ⟨m, L, p, m + m', L', p', by omega, by omega, h7, h2, hL, g7, g2, hd, steps_seq trans hd gd⟩

end H5088
