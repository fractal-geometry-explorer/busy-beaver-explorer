import BlockCount

/-!
# 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---: every block passed before a halt is fitted to what comes after it

Whenever the head runs over a block of `j` pairs `10` in state C or D and the machine halts later, the head gets at least `t` untouched pairs
further, with `2 j ≤ 7 t + 26` (`run_fitted`).  So a block that is long compared with everything the head still reaches behind it rules out a halt
(`long_block_safe`).  This holds for every run on the way, not only for the first gap, so before a halt all blocks have to fit together.

In state D the run leaves a gap of `j` pairs, and `far_back` applies to that gap.  A run in state C is followed by a run in state D over
the same pairs (`run_c`).

Kernel only.
-/

namespace H70977.Blocks

open TM H70977

/-- The head gets to an untouched pair of `R` that is `t` pairs from the start, with `2 j ≤ 7 t + 26`. -/
def GetsFar (R : Tape) (j : Nat) (s : Config) : Prop := ∃ t c, 2 * j ≤ 7 * t + 26 ∧ Reach s c ∧ c.r = from2 R t

theorem gap_fitted {X R : Tape} (hR : ∀ i, R (2 * i + 1) = false) (j : Nat) (h : Halts trans ⟨rep j [false, false] X, R, .D⟩) :
    GetsFar R j ⟨rep j [false, false] X, R, .D⟩ := by
  by_cases hj : j ≤ 13
  · exact ⟨0, _, by omega, ⟨0, rfl⟩, rfl⟩
  obtain ⟨G, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
  rw [Nat.add_comm 2 G] at *
  obtain ⟨T, _, hT, ht, _⟩ := far_back X R hR G h
  cases T with
  | zero => omega
  | succ t =>
    obtain ⟨c, hc, hr⟩ := ht t (Nat.lt_succ_self t)
    exact ⟨t, c, by omega, hc, hr⟩

/-- **Every block is fitted to what comes after it.**  The head has just run over `j` pairs in state C or D and stands at the untouched
pair `T` of `R`.  If the machine halts from here, then the head gets to the untouched pair `T + t` with `2 j ≤ 7 t + 26`. -/
theorem run_fitted {R Y : Tape} (hR : ∀ i, R (2 * i + 1) = false) {T j : Nat} {c : Config} (hrun : Run R T j Y c) (h : Halts trans c) :
    GetsFar (from2 R T) j c := by
  have hS := even_from2 hR T
  rcases hrun with rfl | ⟨rfl, hO⟩
  · exact gap_fitted hS j h
  by_cases hj : j ≤ 13
  · exact ⟨0, _, by omega, ⟨0, rfl⟩, rfl⟩
  obtain ⟨k, X, S', hk, ha, l, hl⟩ := run_c hS hO h
  obtain ⟨u, c, hu, hc, hr⟩ := gap_fitted (ha.even hS) k ((halts_iff_of_steps trans hl).mp h)
  cases u with
  | zero => omega
  | succ u =>
    obtain ⟨t, ht, rfl | rfl⟩ := ha
    · exact ⟨t + (u + 1), c, by omega, Reach.trans ⟨l, hl⟩ hc, by rw [hr, from2_from2]⟩
    · refine ⟨t + u, c, ?_, Reach.trans ⟨l, hl⟩ hc, ?_⟩
      · cases t with
        | zero => cases ht
        | succ t => omega
      · rw [hr, Nat.add_comm u 1, ← from2_from2, ← from2_from2]; rfl

/-- **A long block rules out a halt**: the head runs over `j` pairs and later gets fewer than `N` untouched pairs further, with
`7 N + 19 < 2 j`. -/
theorem long_block_safe {R Y : Tape} (hR : ∀ i, R (2 * i + 1) = false) {T j N : Nat} {c : Config} (hrun : Run R T j Y c)
    (hN : ∀ t c', Reach c c' → c'.r = from2 R (T + t) → t < N) (hj : 7 * N + 19 < 2 * j) : ¬ Halts trans c := fun h => by
  obtain ⟨t, c', h1, h2, h3⟩ := run_fitted hR hrun h
  have := hN t c' h2 (h3.trans (from2_from2 R T t))
  omega

end H70977.Blocks
