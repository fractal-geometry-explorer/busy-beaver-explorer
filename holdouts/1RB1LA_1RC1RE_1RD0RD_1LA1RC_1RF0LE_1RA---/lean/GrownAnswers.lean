import GrownMoreRuns
import GrownBetweenRuns
import GrownTwiceRuns
import GrownFirstRuns
import GrownAnswers1
import GrownAnswers2
import GrownAnswers3

/-!
# The row further back answers: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The theorems are in GrownAns.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

theorem kd0_short : kd0.short = true := by decide

theorem kd1_short : kd1.short = true := by decide

theorem kd10_short : kd10.short = true := by decide

theorem kd11_short : kd11.short = true := by decide

theorem kd12_short : kd12.short = true := by decide

theorem kd13_short : kd13.short = true := by decide

theorem kd14_short : kd14.short = true := by decide

theorem kd15_short : kd15.short = true := by decide

theorem kd16_short : kd16.short = true := by decide

theorem kd17_short : kd17.short = true := by decide

theorem kd18_short : kd18.short = true := by decide

theorem kd19_short : kd19.short = true := by decide

theorem kd2_short : kd2.short = true := by decide

theorem kd20_short : kd20.short = true := by decide

theorem kd21_short : kd21.short = true := by decide

theorem kd22_short : kd22.short = true := by decide

theorem kd23_short : kd23.short = true := by decide

theorem kd24_short : kd24.short = true := by decide

theorem kd27_short : kd27.short = true := by decide

theorem kd3_short : kd3.short = true := by decide

theorem kd5_short : kd5.short = true := by decide

theorem kd6_short : kd6.short = true := by decide

theorem kd7_short : kd7.short = true := by decide

theorem kd8_short : kd8.short = true := by decide

theorem kd9_short : kd9.short = true := by decide

theorem lb6_short : lb6.short = true := by decide

theorem lb7_short : lb7.short = true := by decide

theorem lf0_short : lf0.short = true := by decide

theorem lf1_short : lf1.short = true := by decide

theorem lf2_short : lf2.short = true := by decide

theorem lf3_short : lf3.short = true := by decide

theorem lf4_short : lf4.short = true := by decide

theorem lf5_short : lf5.short = true := by decide

theorem lf6_short : lf6.short = true := by decide

theorem lf7_short : lf7.short = true := by decide

def sureList : List (MoreC × Kind × List Below × List Bool) := [(more0, kd0, ans0), (more1, kd1, ans0), (more2, kd2, ans1), (more3, kd3, ans1), (more6, kd6, ans2),
    (more7, kd7, ans2), (more8, kd8, ans3), (more9, kd5, ans3), (more10, kd6, ans4), (more11, kd7, ans4), (more12, kd8, ans5), (more13, kd5, ans5), (more14, kd9, ans6),
    (more15, kd10, ans6), (more16, kd11, ans7), (more17, kd12, ans7), (more18, kd13, ans8), (more19, kd5, ans8), (more20, kd14, ans9), (more21, kd15, ans9), (more22, kd9,
    ans10), (more23, kd16, ans10), (more24, kd17, ans11), (more25, kd18, ans11), (more26, kd17, ans12), (more27, kd18, ans12), (more28, kd17, ans13), (more29, kd18,
    ans13), (more30, kd17, ans14), (more31, kd18, ans14), (more32, kd19, ans15), (more33, kd20, ans15), (more34, kd21, ans16), (more35, kd22, ans16), (more36, kd23,
    ans17), (more37, kd24, ans17), (more40, kd27, ans18), (more41, kd5, ans18), (betw8, lb6, ans19), (betw9, lb7, ans19), (betw10, lb6, ans20), (betw11, lb7, ans20),
    (first0, lf0, ans21), (first1, lf1, ans21), (first2, lf2, ans22), (first3, lf3, ans22), (first4, lf2, ans23), (first5, lf4, ans23), (first6, lf2, ans24), (first7,
    lf5, ans24), (first8, lf6, ans21), (first9, lf7, ans21)]

theorem sure_ok : ∀ x ∈ sureList, (x.1.ok && x.2.1.last x.1.v.C && x.1.x.deep x.2.2.1 x.2.2.2) = true := by
  simp only [sureList, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sure_step more0_ok kd0_short ans0_ok, sure_step more1_ok kd1_short ans0_ok, sure_step more2_ok kd2_short ans1_ok, sure_step more3_ok kd3_short ans1_ok, sure_step
    more6_ok kd6_short ans2_ok, sure_step more7_ok kd7_short ans2_ok, sure_step more8_ok kd8_short ans3_ok, sure_step more9_ok kd5_short ans3_ok, sure_step more10_ok
    kd6_short ans4_ok, sure_step more11_ok kd7_short ans4_ok, sure_step more12_ok kd8_short ans5_ok, sure_step more13_ok kd5_short ans5_ok, sure_step more14_ok kd9_short
    ans6_ok, sure_step more15_ok kd10_short ans6_ok, sure_step more16_ok kd11_short ans7_ok, sure_step more17_ok kd12_short ans7_ok, sure_step more18_ok kd13_short
    ans8_ok, sure_step more19_ok kd5_short ans8_ok, sure_step more20_ok kd14_short ans9_ok, sure_step more21_ok kd15_short ans9_ok, sure_step more22_ok kd9_short
    ans10_ok, sure_step more23_ok kd16_short ans10_ok, sure_step more24_ok kd17_short ans11_ok, sure_step more25_ok kd18_short ans11_ok, sure_step more26_ok kd17_short
    ans12_ok, sure_step more27_ok kd18_short ans12_ok, sure_step more28_ok kd17_short ans13_ok, sure_step more29_ok kd18_short ans13_ok, sure_step more30_ok kd17_short
    ans14_ok, sure_step more31_ok kd18_short ans14_ok, sure_step more32_ok kd19_short ans15_ok, sure_step more33_ok kd20_short ans15_ok, sure_step more34_ok kd21_short
    ans16_ok, sure_step more35_ok kd22_short ans16_ok, sure_step more36_ok kd23_short ans17_ok, sure_step more37_ok kd24_short ans17_ok, sure_step more40_ok kd27_short
    ans18_ok, sure_step more41_ok kd5_short ans18_ok, sure_step betw8_ok lb6_short ans19_ok, sure_step betw9_ok lb7_short ans19_ok, sure_step betw10_ok lb6_short
    ans20_ok, sure_step betw11_ok lb7_short ans20_ok, sure_step first0_ok lf0_short ans21_ok, sure_step first1_ok lf1_short ans21_ok, sure_step first2_ok lf2_short
    ans22_ok, sure_step first3_ok lf3_short ans22_ok, sure_step first4_ok lf2_short ans23_ok, sure_step first5_ok lf4_short ans23_ok, sure_step first6_ok lf2_short
    ans24_ok, sure_step first7_ok lf5_short ans24_ok, sure_step first8_ok lf6_short ans21_ok, sure_step first9_ok lf7_short ans21_ok⟩

/-- **The string in front of the gap answers C packets**, for every certificate of the list.  n, ms: the words of the blocks of the erased runs, all with `8000 + 81 * r ≤ fill`.  C can be as large as 4^r / 256.
The digit Y0 of the new counter stands behind the string.  Assumed (`Hands2`): where a digit has become a stock and two of its words are left, 5 r + 50 crossings are answered. -/
theorem sure_runs {x : MoreC × Kind × List Below × List Bool} (hx : x ∈ sureList) {M0 : Mark} (hM : M0.ok = true) (hM3 : M0.three = true) {W0 Y0 : Tape} {k0 n0 r C : Nat} (hY : Own M0 W0 k0 n0 Y0)
    (hC : Long C W0) (hk : 5000 + 81 * r ≤ k0) (hR : 3 * n0 + k0 + 6000 + 60 * r ≤ 12 * C) (hN : 256 * C + 1 ≤ 4 ^ r) {n : Nat} (hn : 8000 + 81 * r ≤ fill n) (ho : n % 2 = x.1.o.toNat) {ms : List Nat}
    (hm : x.1.x.room r C ms) (hK : 2 * (x.1.x.top ms + fill n + 7000) ≤ C) (h0 : Hands2 M0 W0 (5 * r + 50) C) (hH : x.1.x.hands ms (app x.2.2.2 Y0) (5 * r + 50) C) :
    Long C (app x.1.F (rep (6 * n + 7) [true] (x.1.x.tape ms (app x.2.2.2 Y0)))) := by
  have h := sure_ok x hx
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨l, e, h4, h5⟩ := Kind.last_slow h2
  have h6 := h1
  simp only [MoreC.ok, Bool.and_eq_true] at h6
  exact more_sure h1 h4 h5 hn ho hK (B.sure hM hY hC (h0.all hM3 hC) hk hR hN _ _ h6.2 h3 _ hm hH) hN

end H60438

#print axioms H60438.sure_runs
-- gaps: 23 (4), 41 (2), 206 (4), 233 (2), 261 (8), 312 (4), 341 (2), 359 (8), 363 (2), 382 (2), 576 (2), 728 (2), 800 (4), 1225 (4), 1243 (2), 1324 (8)
