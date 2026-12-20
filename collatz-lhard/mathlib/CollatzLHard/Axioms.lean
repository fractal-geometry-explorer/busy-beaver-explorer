import CollatzLHard

/-! What each main theorem rests on: `lake env lean CollatzLHard/Axioms.lean` prints the axioms.  Only `propext`,
`Classical.choice` and `Quot.sound` should appear: no `sorryAx`, no `Lean.ofReduceBool`. -/

#print axioms Collatz.mult_three_pow_sub_one_even
#print axioms Collatz.mult_three_pow_sub_one_odd
#print axioms Collatz.ball_subset_convexHull
#print axioms Collatz.exists_inner_le_of_ball_subset
#print axioms Collatz.path_tracking
#print axioms Collatz.interval_dist_sq_le
#print axioms Collatz.parseval
#print axioms Collatz.shift_energy
#print axioms Collatz.mass_outside_le
#print axioms Collatz.geom_bound
#print axioms Collatz.mass_high_le
#print axioms Collatz.lemma1_concentration
#print axioms Collatz.shift_energy_le
#print axioms Collatz.lemma1_fourier_claim
#print axioms Collatz.three_pow_sub_one_not_dvd
#print axioms Collatz.orbit_injective
#print axioms Collatz.card_exceptional_le
#print axioms Collatz.projection_lower
#print axioms Collatz.l1_ge_of_l2
#print axioms Collatz.disp_step
#print axioms Collatz.U_step
#print axioms Collatz.rho_lt_one
#print axioms Collatz.wait_low
#print axioms Collatz.wait_high
