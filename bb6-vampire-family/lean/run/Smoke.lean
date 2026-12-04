import OrbitsAdic

/-! The same pipeline on a small case, to test the setup before the long run: 4 segments of 2^26 passes (2^28 in all, about a minute) from the
same start meet no halt (the halt is at pass 731,899,010,930), so the checker returns false. -/

theorem O2.smoke : Adic.seg VLC.Adic.tab (2 ^ 26) 24 64 (3 ^ (2 ^ 26)) 4 0 [19] = false := by native_decide
