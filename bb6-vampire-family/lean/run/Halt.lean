import OrbitsAdic

/-! The final evaluation (needs a large machine: about 256 GB of memory, about 4 days on one core; `run/README.md`).
22 segments of 2^35 passes from the first E-event of `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` cover the halting
pass 731,899,010,930 reported by Thomas Reus and reproduced by `c/vstream.c`. -/

theorem O2.halts : H92948.HaltsFromBlank ∧ H119593.HaltsFromBlank ∧ H121010.HaltsFromBlank :=
  O2.halts_of_seg_all (2 ^ 35) 24 64 22 (by decide) (by native_decide)

#print axioms O2.halts
