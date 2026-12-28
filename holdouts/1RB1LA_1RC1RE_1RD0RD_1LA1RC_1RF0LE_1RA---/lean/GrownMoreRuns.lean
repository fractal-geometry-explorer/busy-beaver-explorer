import GrownMore1
import GrownMore2
import GrownMore3
import GrownMore4
import GrownMore5
import GrownMore6
import GrownMore7
import GrownMore8
import GrownMore9
import GrownMore10
import GrownMore11
import GrownMore12
import GrownMore13
import GrownMore14

/-!
# More strings of the old row whose erased run becomes a new stock: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

theorem more_ok : ∀ x ∈ moreList, (x.1.ok && x.1.fine && x.2.ok x.1.v.C && x.1.x.never) = true := by
  simp only [moreList, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨more0_ok, more1_ok, more2_ok, more3_ok, more4_ok, more5_ok, more6_ok, more7_ok, more8_ok, more9_ok, more10_ok, more11_ok, more12_ok, more13_ok, more14_ok,
    more15_ok, more16_ok, more17_ok, more18_ok, more19_ok, more20_ok, more21_ok, more22_ok, more23_ok, more24_ok, more25_ok, more26_ok, more27_ok, more28_ok, more29_ok,
    more30_ok, more31_ok, more32_ok, more33_ok, more34_ok, more35_ok, more36_ok, more37_ok, more38_ok, more39_ok, more40_ok, more41_ok, more42_ok, more43_ok, more44_ok,
    more45_ok, more46_ok, more47_ok, more48_ok, more49_ok, more50_ok, more51_ok, more52_ok, more53_ok, more54_ok, more55_ok, more56_ok, more57_ok, more58_ok, more59_ok,
    more60_ok, more61_ok, more62_ok, more63_ok, more64_ok, more65_ok, more66_ok, more67_ok, more68_ok, more69_ok⟩

/-- **The run of a block of n words becomes a stock of n / 2 - 1200 words or more**, for every certificate of the list and all blocks of 3000 words or more that are even or odd as it says (`B.good`).
`B.ans`: what the tapes behind the new levels must answer.  as, b: what the last window of the conversion asks for. -/
theorem more_runs {x : MoreC × Kind} (hx : x ∈ moreList) {n : Nat} (hn : 3000 ≤ n) (ho : n % 2 = x.1.o.toNat) {ms : List Nat} (hm : x.1.x.good ms) {Y : Tape} {r : Nat} (hr : x.1.asks n ms r)
    (hY : x.1.x.ans ms Y r) :
    ∃ m k i X' N' Z as b e, n ≤ 2 * m + 2400 ∧ Trips N' X' Z ∧ runS b as (U k ++ x.1.x.M.dig i) Z12 .D = some e ∧ ((as = [] ∧ b = 0) ∨ (as = [1] ∧ b = 0) ∨ (as = [2] ∧ b = 2)) ∧
      ∀ {Y' : Tape}, Resp as b X' Y' → ∃ l f, Row l f ∧ Trips x.1.packets (app x.1.F (rep (6 * n + 7) [true] (x.1.x.tape ms Y))) (f (app x.1.v.C (rep m wL (app e Y')))) := by
  have h := more_ok x hx
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
  obtain ⟨m, k, i, X', N', Z, a1, a2, a3, a4, a5, H⟩ := more_stock h1 hn ho (B.good_fits _ h4 ms hm) hr hY
  obtain ⟨as, b, e, e1, e2⟩ := window h2 a2 a3 a4
  exact ⟨m, k, i, X', N', Z, as, b, e, a1, a5, e1, e2, fun d => H e1 d⟩

/-- **Where the stock has slow rounds, it lasts** (`more_lasts`). -/
theorem more_slow {C : MoreC} {l : List LOp} (hx : (C, Kind.slow l) ∈ moreList) {n : Nat} (hn : 3000 ≤ n) (ho : n % 2 = C.o.toNat) {ms : List Nat} (hm : C.x.good ms) {Y : Tape} {r0 : Nat}
    (hr : C.asks n ms r0) (hY : C.x.ans ms Y r0) :
    ∃ m k i X' N' Z as b e, n ≤ 2 * m + 2400 ∧ Trips N' X' Z ∧ runS b as (U k ++ C.x.M.dig i) Z12 .D = some e ∧ ((as = [] ∧ b = 0) ∨ (as = [1] ∧ b = 0) ∨ (as = [2] ∧ b = 2)) ∧
      ∃ (X : List Bool) (n0 w c p q g : Nat), 0 < p ∧ q ≤ 7 * p ∧ ∀ {Y' A : Tape}, Resp as b X' Y' → ∀ r m', q * r + m' + n0 = m → Fars (c + g * r) (app e Y') A →
        ∃ t f v, 4 ^ (p * r) ≤ 256 * t + 1 ∧ p * r ≤ v ∧ Row v f ∧
          Trips (C.packets + t) (app C.F (rep (6 * n + 7) [true] (C.x.tape ms Y))) (f (app X (rep (m' + w) wL A))) := by
  have h := more_ok _ hx
  simp only [Bool.and_eq_true, Kind.ok] at h
  exact more_lasts (by simp only [Bool.and_eq_true]; exact h.1) hn ho (B.good_fits _ h.2 ms hm) hr hY

end H60438

#print axioms H60438.more_runs
#print axioms H60438.more_slow
-- gaps: 23 (4), 41 (2), 74 (2), 205 (4), 206 (4), 233 (2), 261 (8), 312 (4), 359 (8), 382 (2), 405 (2), 498 (4), 745 (8), 757 (4), 785 (4), 818 (2), 1225 (4), 1229 (2), 1324 (8)
