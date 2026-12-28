import GrownAnswers
import GrownRowCells

/-!
# The first digit of the new counter: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  `sure_runs` (GrownAnswers.lean) assumes that the last words of the first digit of the new counter let some crossings through.  Here this is proved for counters with a certificate (`rowOk`), and so
for the counter of the real run.

* `sure_row`: `sure_runs` for a counter that starts with a row of digits with certificates.
* `mid_row`: the counter `midC` of the real run is such a row.  Its first five digits take 4360 crossings.
* `pairs_ok`, `pairs_gain`: further left `midC` repeats two digits, and each pair takes 50 crossings.
* `sure_start`: `sure_runs` with a counter behind the string that starts like `midC`, at any digits.
* `sure_mid`: the same for `midC` itself, with any tape behind it that answers a few packets.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-- **The string in front of the gap answers C packets if the counter behind it starts with a row of digits with certificates.**  The first digit has u words, the marker M0 and the digit i.  The digits of the
row l take more than 6 (r / 4) + 101 crossings together, and each of their blocks has 60 (r / 4) + 11050 to 7 C / 2 words.  Behind the row the tape answers C packets. -/
theorem sure_row {x : MoreC × Kind × List Bool} (hx : x ∈ sureList) {M0 : Mark} (hM : M0.ok = true) {l : List Step} (hl : rowOk M0 l) {W0 : Tape} {u i r C : Nat} (hi : i < 4)
    (hW : Digits (7 * C) (120 * (r / 4) + 22100) C l W0) (hg : 6 * (r / 4) + 101 < gains l) (hk : 2 ^ (r / 4 + 51) ≤ 2 * u) (hR : 2 * u + 10 + 2 * 2 ^ (r / 4 + 51) ≤ 12 * C) (hN : 256 * C + 1 ≤ 4 ^ r)
    {n : Nat} (hn : 2 ^ (r / 4 + 51) ≤ fill n) (ho : n % 2 = x.1.o.toNat) {ms : List Nat} (hm : x.1.x.room (2 ^ (r / 4 + 51)) C ms) (hK : 2 * (x.1.x.top ms + fill n + 7000) ≤ C) :
    Long C (app x.1.F (rep (6 * n + 7) [true] (x.1.x.tape ms (app x.2.2 (rep u uL (app (M0.dig i) W0)))))) := by
  have p : 48 * (r / 4) + 41000 ≤ C := by
    have h1 := pow_room (r / 4)
    have h2 : 2 ^ (r / 4 + 51) = 2 ^ 31 * 2 ^ (r / 4 + 20) := pow_up 31 (r / 4 + 20)
    rw [h2] at hR; clear h2 hk hn hm
    generalize 2 ^ (r / 4 + 20) = p at *
    omega
  have own : Own M0 W0 (2 * u + i % 2) i (rep u uL (app (M0.dig i) W0)) := ⟨u, i, W0, 0, rfl, hi, rfl, by omega, rfl⟩
  exact sure_runs hx hM own (hW.long (by omega) (by omega) hl) ((row_hands (J0 := 6 * (r / 4) + 101) (by omega) (by omega) l hl hW (Nat.le_refl _) hg).late _) (by omega) (by omega) hN hn ho hm hK

/-! ## The counter of the real run -/

/-- The digits 2 to 5 of `midC`. -/
def midSteps : List Step := [step0, step1, step2, step3]

theorem mid_row : rowOk ms0 midSteps := ⟨step0_ok, step1_ok, step2_ok, step3_ok, trivial⟩

theorem mid_gain : gains midSteps = 4360 := by decide +kernel

/-- Two digits that `midC` repeats 14 times. -/
def pairs : Nat → List Step
  | 0 => []
  | h + 1 => step1 :: step4 :: pairs h

theorem pairs_ok : ∀ h : Nat, rowOk ms1 (pairs h)
  | 0 => trivial
  | h + 1 => ⟨step1_ok, step4_ok, pairs_ok h⟩

theorem pairs_gain : ∀ h : Nat, gains (pairs h) = 50 * h
  | 0 => rfl
  | h + 1 => by
    have h1 : step1.gain = 5 ∧ step4.gain = 45 := by decide +kernel
    simp only [pairs, gains, pairs_gain h, h1.1, h1.2]; omega

/-- A counter answers about 4^lvs times as many packets as the tape behind it. -/
theorem count_long {l : List Piece} (h : l.all Piece.ok = true) {C : Nat} {T : Tape} (hT : Long (C / 4 ^ lvs l + 1) T) : Long C (encG l T) := by
  obtain ⟨l', -, -, -, h4⟩ := count_through C l h
  have hv := value_lt l h
  have hp : 0 < 4 ^ lvs l := Nat.pow_pos (by omega)
  obtain ⟨Z, hZ⟩ := hT.less (n := (value l + C) / 4 ^ lvs l) (by
    rw [← Nat.add_div_right _ hp]
    exact Nat.div_le_div_right (by omega))
  exact ⟨_, h4 hZ⟩

theorem mid_rest : (midC.drop 12).all Piece.ok = true ∧ lvs (midC.drop 12) = 30 := by decide +kernel

theorem encG_lev (M : Mark) (d n : Nat) (l : List Piece) (T : Tape) : encG (.lev M d n :: l) T = rep (n + 1) uL (app (M.dig d) (encG l T)) := by
  match d with
  | 0 | 1 | 2 | _ + 3 => rfl

theorem encG_ink (I : List Bool) (n : Nat) (l : List Piece) (T : Tape) : encG (.ink I n :: l) T = rep (n + 1) uL (app I (encG l T)) := rfl

/-- A counter that starts like `midC`, at any digits and with any numbers of words. -/
def startM (n0 d0 n1 d1 n2 d2 n3 d3 n4 d4 : Nat) (l : List Piece) : List Piece :=
  .lev ms0 d0 n0 :: .lev ms1 d1 n1 :: .lev ms1 d2 n2 :: .ink is0 0 :: .ink is1 0 :: .ink is2 1 :: .lev ms2 d3 n3 :: .ink is3 1 :: .ink is4 0 :: .ink is5 1 :: .ink is6 1 :: .lev ms3 d4 n4 :: l

/-- Its first digit, and the row behind it. -/
theorem start_digits {n0 d0 n1 d1 n2 d2 n3 d3 n4 d4 A B C : Nat} {l : List Piece} {T : Tape} (h1 : d1 < 4 ∧ B ≤ 2 * (n1 + 1) ∧ 2 * (n1 + 1) ≤ A) (h2 : d2 < 4 ∧ B ≤ 2 * (n2 + 1) ∧ 2 * (n2 + 1) ≤ A)
    (h3 : d3 < 4 ∧ B ≤ 2 * (n3 + 1) ∧ 2 * (n3 + 1) ≤ A) (h4 : d4 < 4 ∧ B ≤ 2 * (n4 + 1) ∧ 2 * (n4 + 1) ≤ A) (h : Long C (encG l T)) :
    ∃ W0, encG (startM n0 d0 n1 d1 n2 d2 n3 d3 n4 d4 l) T = rep (n0 + 1) uL (app (ms0.dig d0) W0) ∧ Digits A B C midSteps W0 := by
  refine ⟨_, encG_lev .., n1 + 1, d1, _, encG_lev .., h1.1, h1.2.1, h1.2.2, n2 + 1, d2, _, encG_lev .., h2.1, h2.2.1, h2.2.2, n3 + 1, d3,
    encG (.ink is3 1 :: .ink is4 0 :: .ink is5 1 :: .ink is6 1 :: .lev ms3 d4 n4 :: l) T, ?_, h3.1, h3.2.1, h3.2.2, n4 + 1, d4, encG l T, ?_, h4.1, h4.2.1, h4.2.2, h⟩
  · simp only [step2, inkS, ← app_app, app_U, encG_lev, encG_ink, app]
  · simp only [step3, inkS, ← app_app, app_U, encG_lev, encG_ink, app]

/-- **`sure_runs` with such a counter behind the string**, at any digits.  Its blocks are long, and behind its first five digits the tape answers C packets. -/
theorem sure_start {x : MoreC × Kind × List Bool} (hx : x ∈ sureList) {n0 d0 n1 d1 n2 d2 n3 d3 n4 d4 r C : Nat} {l : List Piece} {T : Tape} (hr : r ≤ 2800) (h0 : d0 < 4)
    (h1 : d1 < 4 ∧ 120 * (r / 4) + 22100 ≤ 2 * (n1 + 1) ∧ 2 * (n1 + 1) ≤ 7 * C) (h2 : d2 < 4 ∧ 120 * (r / 4) + 22100 ≤ 2 * (n2 + 1) ∧ 2 * (n2 + 1) ≤ 7 * C)
    (h3 : d3 < 4 ∧ 120 * (r / 4) + 22100 ≤ 2 * (n3 + 1) ∧ 2 * (n3 + 1) ≤ 7 * C) (h4 : d4 < 4 ∧ 120 * (r / 4) + 22100 ≤ 2 * (n4 + 1) ∧ 2 * (n4 + 1) ≤ 7 * C) (h : Long C (encG l T))
    (hk : 2 ^ (r / 4 + 51) ≤ 2 * (n0 + 1)) (hR : 2 * (n0 + 1) + 10 + 2 * 2 ^ (r / 4 + 51) ≤ 12 * C) (hN : 256 * C + 1 ≤ 4 ^ r)
    {n : Nat} (hn : 2 ^ (r / 4 + 51) ≤ fill n) (ho : n % 2 = x.1.o.toNat) {ms : List Nat} (hm : x.1.x.room (2 ^ (r / 4 + 51)) C ms) (hK : 2 * (x.1.x.top ms + fill n + 7000) ≤ C) :
    Long C (app x.1.F (rep (6 * n + 7) [true] (x.1.x.tape ms (app x.2.2 (encG (startM n0 d0 n1 d1 n2 d2 n3 d3 n4 d4 l) T))))) := by
  obtain ⟨W0, e, hW⟩ := start_digits (n0 := n0) (d0 := d0) h1 h2 h3 h4 h
  rw [e]
  exact sure_row hx (by decide +kernel) mid_row h0 hW (by rw [mid_gain]; omega) hk hR hN hn ho hm hK

theorem mid_start : midC = startM 40439442350025536969429 2 10109860587506384242354 0 2527465146876596060588 2 631866286719149015138 1 157966571679787253763 3 (midC.drop 12) := rfl

/-- **The string in front of the gap answers C packets when the counter of the real run stands behind it** (`midC` in Shield.lean), for r up to 79.  T is the tape behind this counter. -/
theorem sure_mid {x : MoreC × Kind × List Bool} (hx : x ∈ sureList) {r C : Nat} (hr : r ≤ 79) (hC : 7 * 10 ^ 21 ≤ C) (hN : 256 * C + 1 ≤ 4 ^ r) {T : Tape} (hT : Long (C / 4 ^ 30 + 1) T)
    {n : Nat} (hn : 2 ^ (r / 4 + 51) ≤ fill n) (ho : n % 2 = x.1.o.toNat) {ms : List Nat} (hm : x.1.x.room (2 ^ (r / 4 + 51)) C ms) (hK : 2 * (x.1.x.top ms + fill n + 7000) ≤ C) :
    Long C (app x.1.F (rep (6 * n + 7) [true] (x.1.x.tape ms (app x.2.2 (encG midC T))))) := by
  obtain ⟨h1, h2⟩ := mid_rest
  have h3 := count_long h1 (C := C) (T := T) (by rwa [h2])
  have p : 2 ^ (r / 4 + 51) ≤ 2 ^ 70 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [mid_start]
  exact sure_start hx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h3 (by omega) (by omega) hN hn ho hm hK

end H60438

#print axioms H60438.sure_row
#print axioms H60438.sure_mid
