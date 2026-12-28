import GrownTwice1
import GrownTwice2
import GrownTwice3
import GrownTwice4

/-!
# The last strings of the old row with an erased run: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean and GrownTwice.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

theorem lastMore_ok : ∀ x ∈ lastMore, (x.1.ok && x.1.fine && x.2.ok x.1.v.C && x.1.x.never) = true := by
  simp only [lastMore, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨last0_ok, last2_ok, last3_ok, last4_ok, last6_ok, last7_ok, last8_ok, last10_ok, last11_ok, last12_ok, last14_ok, last15_ok, last16_ok, last18_ok, last23_ok⟩

theorem lastTwice_ok : ∀ x ∈ lastTwice, (x.1.ok && x.1.fine && x.2.ok x.1.v.e.C && x.1.x.never) = true := by
  simp only [lastTwice, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨last1_ok, last5_ok, last9_ok, last13_ok, last17_ok, last20_ok, last21_ok, last22_ok⟩

theorem lastCalm_ok : ∀ x ∈ lastCalm, (x.ok && x.x.never) = true := by
  simp only [lastCalm, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact last19_ok

/-- **The run of a block of n words becomes a stock of n / 2 - 1200 words or more**, for all blocks of 3000 words or more that are even or odd as the certificate says (`B.good`).
`B.ans`: what the tapes behind the new levels must answer.  as, b: what the last window of the conversion asks for. -/
theorem lastMore_runs {x : MoreC × Kind} (hx : x ∈ lastMore) {n : Nat} (hn : 3000 ≤ n) (ho : n % 2 = x.1.o.toNat) {ms : List Nat} (hm : x.1.x.good ms) {Y : Tape} {r : Nat} (hr : x.1.asks n ms r)
    (hY : x.1.x.ans ms Y r) :
    ∃ m k i X' N' Z as b e, n ≤ 2 * m + 2400 ∧ Trips N' X' Z ∧ runS b as (U k ++ x.1.x.M.dig i) Z12 .D = some e ∧ ((as = [] ∧ b = 0) ∨ (as = [1] ∧ b = 0) ∨ (as = [2] ∧ b = 2)) ∧
      ∀ {Y' : Tape}, Resp as b X' Y' → ∃ l f, Row l f ∧ Trips x.1.packets (app x.1.F (rep (6 * n + 7) [true] (x.1.x.tape ms Y))) (f (app x.1.v.C (rep m wL (app e Y')))) := by
  have h := lastMore_ok x hx
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
  obtain ⟨m, k, i, X', N', Z, a1, a2, a3, a4, a5, H⟩ := more_stock h1 hn ho (B.good_fits _ h4 ms hm) hr hY
  obtain ⟨as, b, e, e1, e2⟩ := window h2 a2 a3 a4
  exact ⟨m, k, i, X', N', Z, as, b, e, a1, a5, e1, e2, fun d => H e1 d⟩

/-- **The run of a block of n words becomes a stock of n / 2 - 1200 words or more**, for all blocks of 3000 words or more that are even or odd as the certificate says (`B.good`).
`B.ans`: what the tapes behind the new levels must answer.  as, b: what the last window of the conversion asks for.  The packet crosses the new stock before it comes back (`Fars`). -/
theorem lastTwice_runs {x : TwiceC × Kind} (hx : x ∈ lastTwice) {n : Nat} (hn : 3000 ≤ n) (ho : n % 2 = x.1.o.toNat) {ms : List Nat} (hm : x.1.x.good ms) {Y : Tape} {r : Nat} (hr : x.1.asks n ms r)
    (hY : x.1.x.ans ms Y r) :
    ∃ m k i X' N' Z as b e, n ≤ 2 * m + 2400 ∧ Trips N' X' Z ∧ runS b as (U k ++ x.1.x.M.dig i) Z12 .D = some e ∧ ((as = [] ∧ b = 0) ∨ (as = [1] ∧ b = 0) ∨ (as = [2] ∧ b = 2)) ∧
      ∀ {Y' A : Tape}, Resp as b X' Y' → Fars x.1.v.e.ks.length (app e Y') A → ∃ l f, Row l f ∧ Trips x.1.packets (app x.1.F (rep (6 * n + 7) [true] (x.1.x.tape ms Y))) (f (app x.1.v.e.C (rep m wL A))) := by
  have h := lastTwice_ok x hx
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
  obtain ⟨m, k, i, X', N', Z, a1, a2, a3, a4, a5, H⟩ := twice_stock h1 hn ho (B.good_fits _ h4 ms hm) hr hY
  obtain ⟨as, b, e, e1, e2⟩ := window h2 a2 a3 a4
  exact ⟨m, k, i, X', N', Z, as, b, e, a1, a5, e1, e2, fun d => H e1 d⟩

/-- **The erased run becomes a stock with slow rounds, and it lasts**, for blocks of 3000 words or more that are even or odd as the certificate says (`B.good`).  `B.ans`: the assumptions. -/
theorem lastMore_slow {C : MoreC} {l : List LOp} (hx : (C, Kind.slow l) ∈ lastMore) {n : Nat} (hn : 3000 ≤ n) (ho : n % 2 = C.o.toNat) {ms : List Nat} (hm : C.x.good ms) {Y : Tape} {r0 : Nat}
    (hr : C.asks n ms r0) (hY : C.x.ans ms Y r0) :
    ∃ m k i X' N' Z as b e, n ≤ 2 * m + 2400 ∧ Trips N' X' Z ∧ runS b as (U k ++ C.x.M.dig i) Z12 .D = some e ∧ ((as = [] ∧ b = 0) ∨ (as = [1] ∧ b = 0) ∨ (as = [2] ∧ b = 2)) ∧
      ∃ (X : List Bool) (n0 w c p q g : Nat), 0 < p ∧ q ≤ 7 * p ∧ ∀ {Y' A : Tape}, Resp as b X' Y' → ∀ r m', q * r + m' + n0 = m → Fars (c + g * r) (app e Y') A →
        ∃ t f v, 4 ^ (p * r) ≤ 256 * t + 1 ∧ p * r ≤ v ∧ Row v f ∧
          Trips (C.packets + t) (app C.F (rep (6 * n + 7) [true] (C.x.tape ms Y))) (f (app X (rep (m' + w) wL A))) := by
  have h := lastMore_ok _ hx
  simp only [Bool.and_eq_true, Kind.ok] at h
  exact more_lasts (by simp only [Bool.and_eq_true]; exact h.1) hn ho (B.good_fits _ h.2 ms hm) hr hY

/-- **The erased run becomes a stock with slow rounds, and it lasts**, for blocks of 3000 words or more that are even or odd as the certificate says (`B.good`).  `B.ans`: the assumptions. -/
theorem lastTwice_slow {C : TwiceC} {l : List LOp} (hx : (C, Kind.slow l) ∈ lastTwice) {n : Nat} (hn : 3000 ≤ n) (ho : n % 2 = C.o.toNat) {ms : List Nat} (hm : C.x.good ms) {Y : Tape} {r0 : Nat}
    (hr : C.asks n ms r0) (hY : C.x.ans ms Y r0) :
    ∃ m k i X' N' Z as b e, n ≤ 2 * m + 2400 ∧ Trips N' X' Z ∧ runS b as (U k ++ C.x.M.dig i) Z12 .D = some e ∧ ((as = [] ∧ b = 0) ∨ (as = [1] ∧ b = 0) ∨ (as = [2] ∧ b = 2)) ∧
      ∃ (X : List Bool) (n0 w c p q g : Nat), 0 < p ∧ q ≤ 7 * p ∧ ∀ {Y' A : Tape}, Resp as b X' Y' → ∀ r m', q * r + m' + n0 = m → Fars (C.v.e.ks.length + (c + g * r)) (app e Y') A →
        ∃ t f v, 4 ^ (p * r) ≤ 256 * t + 1 ∧ p * r ≤ v ∧ Row v f ∧
          Trips (C.packets + t) (app C.F (rep (6 * n + 7) [true] (C.x.tape ms Y))) (f (app X (rep (m' + w) wL A))) := by
  have h := lastTwice_ok _ hx
  simp only [Bool.and_eq_true, Kind.ok] at h
  exact twice_lasts (by simp only [Bool.and_eq_true]; exact h.1) hn ho (B.good_fits _ h.2 ms hm) hr hY

/-- **At the gaps 818 (odd, even) the largest digit counts on**, no packet makes a stock out of it. -/
theorem lastCalm_runs {C : CalmC} (hx : C ∈ lastCalm) {n : Nat} (hn : 3000 ≤ n) (ho : n % 2 = C.o.toNat) {ms : List Nat} (hm : C.x.good ms) {Y : Tape} {r : Nat} (hr : fill n + 1000 ≤ r)
    (hY : C.x.ans ms Y r) :
    ∃ Z k R, 1000 ≤ k ∧ r ≤ R + (fill n + 1000) ∧ ∀ j, j ≤ R → ∃ f Y', Row (levs C.p + levs C.q) f ∧ Has C.x.M Z (k + j) (R - j) Y' ∧
      Trips (C.packets + 4 ^ (levs C.p + levs C.q) * j) (app C.F (rep (6 * n + 7) [true] (C.x.tape ms Y))) (f Y') := by
  have h := lastCalm_ok _ hx
  simp only [Bool.and_eq_true] at h
  exact calm_lasts h.1 hn ho (B.good_fits _ h.2 ms hm) hr hY

end H60438

#print axioms H60438.lastMore_runs
#print axioms H60438.lastTwice_runs
#print axioms H60438.lastMore_slow
#print axioms H60438.lastTwice_slow
#print axioms H60438.lastCalm_runs
-- gaps: 233 (2), 623 (16), 818 (2), 965 (2), 967 (2)
