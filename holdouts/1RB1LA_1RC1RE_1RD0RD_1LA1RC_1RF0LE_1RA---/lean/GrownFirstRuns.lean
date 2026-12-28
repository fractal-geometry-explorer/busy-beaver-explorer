import GrownFirst1

/-!
# Strings of the old row with a level before the next run: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean and GrownTwice.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

theorem firstMore_ok : ∀ x ∈ firstMore, (x.1.ok && x.1.fine && x.2.ok x.1.v.C && x.1.x.never) = true := by
  simp only [firstMore, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨first0_ok, first1_ok, first2_ok, first3_ok, first4_ok, first5_ok, first6_ok, first7_ok, first8_ok, first9_ok⟩

/-- **The run of a block of n words becomes a stock of n / 2 - 1200 words or more**, for all blocks of 3000 words or more that are even or odd as the certificate says (`B.good`).
`B.ans`: what the tapes behind the new levels must answer.  as, b: what the last window of the conversion asks for. -/
theorem firstMore_runs {x : MoreC × Kind} (hx : x ∈ firstMore) {n : Nat} (hn : 3000 ≤ n) (ho : n % 2 = x.1.o.toNat) {ms : List Nat} (hm : x.1.x.good ms) {Y : Tape} {r : Nat} (hr : x.1.asks n ms r)
    (hY : x.1.x.ans ms Y r) :
    ∃ m k i X' N' Z as b e, n ≤ 2 * m + 2400 ∧ Trips N' X' Z ∧ runS b as (U k ++ x.1.x.M.dig i) Z12 .D = some e ∧ ((as = [] ∧ b = 0) ∨ (as = [1] ∧ b = 0) ∨ (as = [2] ∧ b = 2)) ∧
      ∀ {Y' : Tape}, Resp as b X' Y' → ∃ l f, Row l f ∧ Trips x.1.packets (app x.1.F (rep (6 * n + 7) [true] (x.1.x.tape ms Y))) (f (app x.1.v.C (rep m wL (app e Y')))) := by
  have h := firstMore_ok x hx
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
  obtain ⟨m, k, i, X', N', Z, a1, a2, a3, a4, a5, H⟩ := more_stock h1 hn ho (B.good_fits _ h4 ms hm) hr hY
  obtain ⟨as, b, e, e1, e2⟩ := window h2 a2 a3 a4
  exact ⟨m, k, i, X', N', Z, as, b, e, a1, a5, e1, e2, fun d => H e1 d⟩

/-- **The erased run becomes a stock with slow rounds, and it lasts**, for blocks of 3000 words or more that are even or odd as the certificate says (`B.good`).  `B.ans`: the assumptions. -/
theorem firstMore_slow {C : MoreC} {l : List LOp} (hx : (C, Kind.slow l) ∈ firstMore) {n : Nat} (hn : 3000 ≤ n) (ho : n % 2 = C.o.toNat) {ms : List Nat} (hm : C.x.good ms) {Y : Tape} {r0 : Nat}
    (hr : C.asks n ms r0) (hY : C.x.ans ms Y r0) :
    ∃ m k i X' N' Z as b e, n ≤ 2 * m + 2400 ∧ Trips N' X' Z ∧ runS b as (U k ++ C.x.M.dig i) Z12 .D = some e ∧ ((as = [] ∧ b = 0) ∨ (as = [1] ∧ b = 0) ∨ (as = [2] ∧ b = 2)) ∧
      ∃ (X : List Bool) (n0 w c p q g : Nat), 0 < p ∧ q ≤ 7 * p ∧ ∀ {Y' A : Tape}, Resp as b X' Y' → ∀ r m', q * r + m' + n0 = m → Fars (c + g * r) (app e Y') A →
        ∃ t f v, 4 ^ (p * r) ≤ 256 * t + 1 ∧ p * r ≤ v ∧ Row v f ∧
          Trips (C.packets + t) (app C.F (rep (6 * n + 7) [true] (C.x.tape ms Y))) (f (app X (rep (m' + w) wL A))) := by
  have h := firstMore_ok _ hx
  simp only [Bool.and_eq_true, Kind.ok] at h
  exact more_lasts (by simp only [Bool.and_eq_true]; exact h.1) hn ho (B.good_fits _ h.2 ms hm) hr hY

end H60438

#print axioms H60438.firstMore_runs
#print axioms H60438.firstMore_slow
-- gaps: 341 (2), 363 (2), 576 (2), 728 (2), 1243 (2)
