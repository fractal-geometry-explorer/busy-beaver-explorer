import GrownAns
import GrownMoreRuns
import GrownBetweenRuns
import GrownTwiceRuns
import GrownFirstRuns
import GrownNodes

/-!
# The row further back answers: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The theorems are in GrownAns.lean, the levels in GrownNodes.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! The cells between the certificates and the new counter -/

def rest0 : List Bool := []

def rest1 : List Bool := bs 169 0x155ff55ff5dfd5dff7f7f5ff5dfdff55ff7f7fd5577

def rest2 : List Bool := bs 283 0x557f5ff7f7fd75d5577fd75d57fdfdff555dff5d75757f5d57f55d7f7fd55755fd5fd7f

def rest3 : List Bool := bs 233 0x155ff55ff5dfd5dff7f7f5ff5dfdff55ff7f7fd5577fd75d5577fd75d5d

def rest4 : List Bool := bs 213 0x155ff55ff5dfd5dff7f7f5ff5dfdff55ff7f7fd5577fd75d5577fd

def rest5 : List Bool := bs 175 0x557fdfdff7f7fd57fd77f7fd57fdfdff5d77f577fd75

def rest6 : List Bool := bs 249 0x17f7fdfdff5d755ff55ff5d77f7fd75d57fdfdff55ff7f7fd75dfd5dff5d757

def rest7 : List Bool := bs 329 0x155ff55ff5dfd5dff7f7f5ff5dfdff55ff7f7fd5577fd75d5577fd75d5d55755fd7f55fff55fdfff557

theorem bt1_rest0 : bt1.deep nodeList rest0 = true := by decide +kernel

theorem bt2_rest0 : bt2.deep nodeList rest0 = true := by decide +kernel

theorem bt6_rest1 : bt6.deep nodeList rest1 = true := by decide +kernel

theorem bt7_rest1 : bt7.deep nodeList rest1 = true := by decide +kernel

theorem bt9_rest1 : bt9.deep nodeList rest1 = true := by decide +kernel

theorem bt10_rest1 : bt10.deep nodeList rest1 = true := by decide +kernel

theorem bt12_rest2 : bt12.deep nodeList rest2 = true := by decide +kernel

theorem bt13_rest2 : bt13.deep nodeList rest2 = true := by decide +kernel

theorem bt15_rest3 : bt15.deep nodeList rest3 = true := by decide +kernel

theorem bt16_rest3 : bt16.deep nodeList rest3 = true := by decide +kernel

theorem bt18_rest4 : bt18.deep nodeList rest4 = true := by decide +kernel

theorem bt21_rest0 : bt21.deep nodeList rest0 = true := by decide +kernel

theorem bt22_rest0 : bt22.deep nodeList rest0 = true := by decide +kernel

theorem bt24_rest0 : bt24.deep nodeList rest0 = true := by decide +kernel

theorem bt25_rest0 : bt25.deep nodeList rest0 = true := by decide +kernel

theorem bt27_rest0 : bt27.deep nodeList rest0 = true := by decide +kernel

theorem bt28_rest0 : bt28.deep nodeList rest0 = true := by decide +kernel

theorem bt29_rest0 : bt29.deep nodeList rest0 = true := by decide +kernel

theorem bt30_rest0 : bt30.deep nodeList rest0 = true := by decide +kernel

theorem cb7_rest5 : cb7.deep nodeList rest5 = true := by decide +kernel

theorem cb8_rest5 : cb8.deep nodeList rest5 = true := by decide +kernel

theorem cf0_rest3 : cf0.deep nodeList rest3 = true := by decide +kernel

theorem cf1_rest6 : cf1.deep nodeList rest6 = true := by decide +kernel

theorem cf2_rest4 : cf2.deep nodeList rest4 = true := by decide +kernel

theorem cf3_rest7 : cf3.deep nodeList rest7 = true := by decide +kernel

theorem kd0_short : kd0.short = true := by decide

theorem lf0_short : lf0.short = true := by decide

theorem kd1_short : kd1.short = true := by decide

theorem lf1_short : lf1.short = true := by decide

theorem kd2_short : kd2.short = true := by decide

theorem lf2_short : lf2.short = true := by decide

theorem kd3_short : kd3.short = true := by decide

theorem lf3_short : lf3.short = true := by decide

theorem lf4_short : lf4.short = true := by decide

theorem kd5_short : kd5.short = true := by decide

theorem lf5_short : lf5.short = true := by decide

theorem lf6_short : lf6.short = true := by decide

theorem lb6_short : lb6.short = true := by decide

theorem kd6_short : kd6.short = true := by decide

theorem lf7_short : lf7.short = true := by decide

theorem lb7_short : lb7.short = true := by decide

theorem kd7_short : kd7.short = true := by decide

theorem kd8_short : kd8.short = true := by decide

theorem kd9_short : kd9.short = true := by decide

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

theorem kd20_short : kd20.short = true := by decide

theorem kd21_short : kd21.short = true := by decide

theorem kd22_short : kd22.short = true := by decide

theorem kd23_short : kd23.short = true := by decide

theorem kd24_short : kd24.short = true := by decide

theorem kd27_short : kd27.short = true := by decide

def sureList : List (MoreC × Kind × List Bool) := [(more0, kd0, rest0), (more1, kd1, rest0), (more2, kd2, rest0), (more3, kd3, rest0), (more6, kd6, rest1), (more7, kd7,
    rest1), (more8, kd8, rest1), (more9, kd5, rest1), (more10, kd6, rest1), (more11, kd7, rest1), (more12, kd8, rest1), (more13, kd5, rest1), (more14, kd9, rest2),
    (more15, kd10, rest2), (more16, kd11, rest2), (more17, kd12, rest2), (more18, kd13, rest3), (more19, kd5, rest3), (more20, kd14, rest3), (more21, kd15, rest3),
    (more22, kd9, rest4), (more23, kd16, rest4), (more24, kd17, rest0), (more25, kd18, rest0), (more26, kd17, rest0), (more27, kd18, rest0), (more28, kd17, rest0),
    (more29, kd18, rest0), (more30, kd17, rest0), (more31, kd18, rest0), (more32, kd19, rest0), (more33, kd20, rest0), (more34, kd21, rest0), (more35, kd22, rest0),
    (more36, kd23, rest0), (more37, kd24, rest0), (more40, kd27, rest0), (more41, kd5, rest0), (betw8, lb6, rest5), (betw9, lb7, rest5), (betw10, lb6, rest5), (betw11,
    lb7, rest5), (first0, lf0, rest3), (first1, lf1, rest3), (first2, lf2, rest6), (first3, lf3, rest6), (first4, lf2, rest4), (first5, lf4, rest4), (first6, lf2, rest7),
    (first7, lf5, rest7), (first8, lf6, rest3), (first9, lf7, rest3)]

theorem sure_ok : ∀ x ∈ sureList, (x.1.ok && x.2.1.last x.1.v.C && x.1.x.deep nodeList x.2.2) = true := by
  simp only [sureList, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨sure_step more0_ok kd0_short bt1_rest0, sure_step more1_ok kd1_short bt1_rest0, sure_step more2_ok kd2_short bt2_rest0, sure_step more3_ok kd3_short bt2_rest0,
    sure_step more6_ok kd6_short bt6_rest1, sure_step more7_ok kd7_short bt6_rest1, sure_step more8_ok kd8_short bt7_rest1, sure_step more9_ok kd5_short bt7_rest1,
    sure_step more10_ok kd6_short bt9_rest1, sure_step more11_ok kd7_short bt9_rest1, sure_step more12_ok kd8_short bt10_rest1, sure_step more13_ok kd5_short bt10_rest1,
    sure_step more14_ok kd9_short bt12_rest2, sure_step more15_ok kd10_short bt12_rest2, sure_step more16_ok kd11_short bt13_rest2, sure_step more17_ok kd12_short
    bt13_rest2, sure_step more18_ok kd13_short bt15_rest3, sure_step more19_ok kd5_short bt15_rest3, sure_step more20_ok kd14_short bt16_rest3, sure_step more21_ok
    kd15_short bt16_rest3, sure_step more22_ok kd9_short bt18_rest4, sure_step more23_ok kd16_short bt18_rest4, sure_step more24_ok kd17_short bt21_rest0, sure_step
    more25_ok kd18_short bt21_rest0, sure_step more26_ok kd17_short bt22_rest0, sure_step more27_ok kd18_short bt22_rest0, sure_step more28_ok kd17_short bt24_rest0,
    sure_step more29_ok kd18_short bt24_rest0, sure_step more30_ok kd17_short bt25_rest0, sure_step more31_ok kd18_short bt25_rest0, sure_step more32_ok kd19_short
    bt27_rest0, sure_step more33_ok kd20_short bt27_rest0, sure_step more34_ok kd21_short bt28_rest0, sure_step more35_ok kd22_short bt28_rest0, sure_step more36_ok
    kd23_short bt29_rest0, sure_step more37_ok kd24_short bt29_rest0, sure_step more40_ok kd27_short bt30_rest0, sure_step more41_ok kd5_short bt30_rest0, sure_step
    betw8_ok lb6_short cb7_rest5, sure_step betw9_ok lb7_short cb7_rest5, sure_step betw10_ok lb6_short cb8_rest5, sure_step betw11_ok lb7_short cb8_rest5, sure_step
    first0_ok lf0_short cf0_rest3, sure_step first1_ok lf1_short cf0_rest3, sure_step first2_ok lf2_short cf1_rest6, sure_step first3_ok lf3_short cf1_rest6, sure_step
    first4_ok lf2_short cf2_rest4, sure_step first5_ok lf4_short cf2_rest4, sure_step first6_ok lf2_short cf3_rest7, sure_step first7_ok lf5_short cf3_rest7, sure_step
    first8_ok lf6_short cf0_rest3, sure_step first9_ok lf7_short cf0_rest3⟩

/-- **The string in front of the gap answers C packets**, for every certificate of the list.  n, ms: the words of the blocks of the erased runs.  C can be as large as 4^r / 256, for blocks of about 2^(r / 4 + 51)
words or more.  The digit Y0 of the new counter stands behind the string.  Assumed (`hH`): when this digit has become a stock and two or three of its words are left, 6 (r / 4) + 101 crossings get through. -/
theorem sure_runs {x : MoreC × Kind × List Bool} (hx : x ∈ sureList) {M0 : Mark} (hM : M0.ok = true) {W0 Y0 : Tape} {k0 n0 r C : Nat} (hY : Own M0 W0 k0 n0 Y0) (hC : Long C W0)
    (hH : Hands M0 W0 (6 * (r / 4) + 101) C (r / 4 + 46)) (hk : 2 ^ (r / 4 + 51) ≤ k0) (hR : 3 * n0 + k0 + 2 * 2 ^ (r / 4 + 51) ≤ 12 * C) (hN : 256 * C + 1 ≤ 4 ^ r) {n : Nat} (hn : 2 ^ (r / 4 + 51) ≤ fill n)
    (ho : n % 2 = x.1.o.toNat) {ms : List Nat} (hm : x.1.x.room (2 ^ (r / 4 + 51)) C ms) (hK : 2 * (x.1.x.top ms + fill n + 7000) ≤ C) :
    Long C (app x.1.F (rep (6 * n + 7) [true] (x.1.x.tape ms (app x.2.2 Y0)))) := by
  have h := sure_ok x hx
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨l, e, h4, h5⟩ := Kind.last_slow h2
  have h6 := h1
  simp only [MoreC.ok, Bool.and_eq_true] at h6
  have z := sizes hN
  exact more_sure h1 h4 h5 z hn ho hK (B.sure z node_closed node_weight hM hY hC hH hk (z.fits hR) _ h6.2 h3 _ hm) hN

end H60438

#print axioms H60438.sure_runs
-- gaps: 23 (4), 41 (2), 206 (4), 233 (2), 261 (8), 312 (4), 341 (2), 359 (8), 363 (2), 382 (2), 576 (2), 728 (2), 800 (4), 1225 (4), 1243 (2), 1324 (8)
