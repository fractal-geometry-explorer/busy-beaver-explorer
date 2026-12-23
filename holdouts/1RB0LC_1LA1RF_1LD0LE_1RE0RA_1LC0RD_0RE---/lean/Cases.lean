import Boundary

/-!
# Fuel that ends level with the gap, or one or two pairs past it

The copy (`copy_even`, `copy_odd`) needs the fuel at least three pairs past an even gap and four past an odd one;
`fuel_gap_*`, `copy_even_f2` and `copy_odd_f3` take some of the boundary. The cases here end in the nesting head
`Q1 (n+2) 2 (w0 ...)`, which the tails of `Nest.lean` and `FuelGap.lean` finish for any right block.
-/

namespace H71372
open TM

/-- **Fuel level with an even gap.** `M[2k+2 ..] 0 (A+1) M[2k+2, n+2, rest]`: the walk leaves two pairs of each,
two bounces leave fuel 0 on the bare mover (a start that `nest_head_zero0` nests at once). -/
theorem eq_even_head (A k n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false (2 * k + 2) (A + 1) ((2 * k + 2) :: (n + 2) :: rest) (w0 L)) =
      some (Q1 (n + 2) 2 (w0 (movers rest (mv (A + 6 * k + 7)
        (cons true (cons true (cons true (cons false (cons false L))))))))) := by
  have hr' : ∀ g ∈ (n + 2) :: rest, 1 ≤ g := by
    intro g hg; simp at hg; rcases hg with rfl | hg
    · omega
    · exact hr g hg
  have h1 := walkm k 2 A 0 ((n + 2) :: rest) hr' (w0 L)
  rw [show 2 + 2 * k = 2 * k + 2 by omega, show 0 + 2 * k + 2 = 2 * k + 2 by omega,
    show A + 1 + 6 * k = (A + 6 * k) + 1 by omega] at h1
  have h2 := bounce0m (A + 6 * k) 1 0 ((n + 2) :: rest) hr' (w0 L)
  obtain ⟨s3, h3⟩ := bounce_f1 true 9 (A + 6 * k + 3) (fun c L R => qr1_cells (A + 6 * k + 3) c L R) 0 n rest hr (w0 L)
  rw [show A + 6 * k + 4 = A + 6 * k + 3 + 1 by omega] at h2
  obtain ⟨s4, h4⟩ := nest_head_zero0 (A + 6 * k + 5) n rest hr L
  rw [show A + 6 * k + 5 + 2 = A + 6 * k + 3 + 4 by omega] at h4
  have h := steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4))
  rw [show A + 6 * k + 3 + 4 = A + 6 * k + 7 by omega] at h
  exact ⟨_, h⟩

/-- **Fuel one pair past an even gap.** `M[2k+2 ..] 0 (A+1) M[2k+3, n+2, rest]`: the walk and two bounces leave Q on
the bare mover with fuel 1; `turnA_gen` empties the fuel and makes Q and its run the mover `A + 6k + 7` at the far
end of the right block, and `turnB_gen` on the `1 1 1 0 0` left behind starts the nesting. -/
theorem p1_even_head (A k n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false (2 * k + 2) (A + 1) ((2 * k + 3) :: (n + 2) :: rest) (w0 L)) =
      some (Q1 (n + 2) 2 (w0 (movers (rest ++ [A + 6 * k + 7]) (cons true (cons false (cons true
        (cons false (cons true (cons false (cons true (cons false (cons false L)))))))))))) := by
  have hr' : ∀ g ∈ (n + 2) :: rest, 1 ≤ g := by
    intro g hg; simp at hg; rcases hg with rfl | hg
    · omega
    · exact hr g hg
  have h1 := walkm k 2 A 1 ((n + 2) :: rest) hr' (w0 L)
  rw [show 2 + 2 * k = 2 * k + 2 by omega, show 1 + 2 * k + 2 = 2 * k + 3 by omega,
    show A + 1 + 6 * k = (A + 6 * k) + 1 by omega] at h1
  have h2 := bounce0m (A + 6 * k) 1 1 ((n + 2) :: rest) hr' (w0 L)
  have h3 := bounce1m (A + 6 * k + 3) 0 0 ((n + 2) :: rest) hr' (w0 L)
  rw [show A + 6 * k + 4 = A + 6 * k + 3 + 1 by omega] at h2
  have hA := turnA_gen (A + 6 * k + 5) L
  obtain ⟨s4, h4⟩ := bounceY_f1 _ _ _ (fun R => hA R) n rest hr
  rw [afterA] at h4
  have e4 : movers (0 :: (n + 2) :: rest) (mv (A + 6 * k + 5 + 2) (cons true (cons true (cons true (cons false (cons false L))))))
      = movers (0 :: (n + 2) :: (rest ++ [A + 6 * k + 7])) (cons true (cons true (cons true (cons false (cons false L))))) := by
    simp only [movers, movers_append]
  rw [e4] at h4
  have hB := turnB_gen L
  obtain ⟨s5, h5⟩ := bounceY_f0 _ _ _ (fun R => hB R) n (rest ++ [A + 6 * k + 7]) (gaps_ok rest hr _ (by omega))
  have h3' : steps (bcost 9 (A + 6 * k + 3) ((0 + 2) :: (n + 2) :: rest)) (Cfgm true 1 (A + 6 * k + 3 + 1) ((0 + 2) :: (n + 2) :: rest) (w0 L)) =
      some ⟨movers (1 :: (n + 2) :: rest) (rep (A + 6 * k + 5 + 2) [true, false] (cons false (cons false (cons true
        (cons true (cons false (cons false L))))))), blank, .E⟩ := by
    rw [show A + 6 * k + 5 + 2 = A + 6 * k + 3 + 4 by omega]
    exact h3
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3' (steps_seq trans h4 h5)))⟩

/-- **Fuel level with an odd gap of at least three.** `M[2k+3 ..] 0 (A+1) M[2k+3, n+2, rest]`: the walk leaves three
of each, three bounces leave Q long (`1`) on the bare mover with fuel 0, and `turnC_gen` starts the nesting. -/
theorem eq_odd_head (A k n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false (2 * k + 3) (A + 1) ((2 * k + 3) :: (n + 2) :: rest) (w0 L)) =
      some (Q1 (n + 2) 2 (w0 (movers rest (cons true (cons false (cons true (rep (A + 6 * k + 10) [false, true]
        (cons false (cons true (cons false (cons true (cons false (cons false (cons false L)))))))))))))) := by
  have hr' : ∀ g ∈ (n + 2) :: rest, 1 ≤ g := by
    intro g hg; simp at hg; rcases hg with rfl | hg
    · omega
    · exact hr g hg
  have h1 := walkm k 3 A 1 ((n + 2) :: rest) hr' (w0 L)
  rw [show 3 + 2 * k = 2 * k + 3 by omega, show 1 + 2 * k + 2 = 2 * k + 3 by omega,
    show A + 1 + 6 * k = (A + 6 * k) + 1 by omega] at h1
  have h2 := bounce0m (A + 6 * k) 2 1 ((n + 2) :: rest) hr' (w0 L)
  have h3 := bounce1m (A + 6 * k + 3) 1 0 ((n + 2) :: rest) hr' (w0 L)
  rw [show A + 6 * k + 4 = A + 6 * k + 3 + 1 by omega] at h2
  obtain ⟨s4, h4⟩ := bounce_f1 false 13 (A + 6 * k + 6) (fun c L R => qr0_cells (A + 6 * k + 6) c L R) 0 n rest hr (w0 L)
  rw [show A + 6 * k + 6 + 1 = A + 6 * k + 3 + 4 by omega] at h4
  have hC := turnC_gen (A + 6 * k + 7) L
  obtain ⟨s5, h5⟩ := bounceY_f0 _ _ _ (fun R => hC R) n rest hr
  rw [show A + 6 * k + 7 + 3 = A + 6 * k + 6 + 4 by omega] at h5
  have h := steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 h5)))
  rw [show A + 6 * k + 6 + 4 = A + 6 * k + 10 by omega] at h
  exact ⟨_, h⟩

/-- **Fuel level with a one-pair gap.** As `eq_odd_head` with `k = -1`. -/
theorem eq_one_head (A n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false 1 (A + 1) (1 :: (n + 2) :: rest) (w0 L)) =
      some (Q1 (n + 2) 2 (w0 (movers rest (cons true (cons false (cons true (rep (A + 4) [false, true]
        (cons false (cons true (cons false (cons true (cons false (cons false (cons false L)))))))))))))) := by
  obtain ⟨s4, h4⟩ := bounce_f1 false 13 A (fun c L R => qr0_cells A c L R) 0 n rest hr (w0 L)
  have hC := turnC_gen (A + 1) L
  obtain ⟨s5, h5⟩ := bounceY_f0 _ _ _ (fun R => hC R) n rest hr
  rw [show A + 1 + 3 = A + 4 by omega] at h5
  exact ⟨_, steps_seq trans h4 h5⟩

/-- **Fuel two pairs past an odd gap.** `M[2k+1, x+1 ..] 0 (A+1) M[2k+3, n+2, rest]`: the walk and one bounce leave
Q long on the bare mover with fuel 2; `turnC_gen` and `turnD_gen` make Q and its run the mover `A + 6k + 8` with a
`1` below (as in `fuel_gap_*`), and `turnE_gen` takes one pair of the next gap and starts the nesting. -/
theorem p2_odd_head (A k n x : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (Z : Tape) :
    ∃ s, steps s (Cfgm false (2 * k + 1) (A + 1) ((2 * k + 3) :: (n + 2) :: rest) (w0 (mv (x + 1) Z))) =
      some (Q1 (n + 2) 2 (w0 (movers (rest ++ [A + 6 * k + 8]) (cons true (cons false (cons true
        (cons false (cons true (cons false (cons false (rep x [true, false] (w0 Z)))))))))))) := by
  have hr' : ∀ g ∈ (n + 2) :: rest, 1 ≤ g := by
    intro g hg; simp at hg; rcases hg with rfl | hg
    · omega
    · exact hr g hg
  have h1 := walkm k 1 A 1 ((n + 2) :: rest) hr' (w0 (mv (x + 1) Z))
  rw [show 1 + 2 * k + 2 = 2 * k + 3 by omega, show 1 + 2 * k = 2 * k + 1 by omega,
    show A + 1 + 6 * k = (A + 6 * k) + 1 by omega] at h1
  have h2 := bounce0m (A + 6 * k) 0 1 ((n + 2) :: rest) hr' (w0 (mv (x + 1) Z))
  rw [show A + 6 * k + 4 = (A + 6 * k + 1) + 3 by omega] at h2
  have hC := turnC_gen (A + 6 * k + 1) (mv (x + 1) Z)
  have h3 := bounce_gen _ _ _ true (fun R => hC R) 0 ((n + 2) :: rest) hr'
  have hD := turnD_gen (A + 6 * k + 1) (mv (x + 1) Z)
  obtain ⟨s4, h4⟩ := bounceY_f1 _ _ _ (fun R => hD R) n rest hr
  rw [afterD] at h4
  have e4 : movers (0 :: (n + 2) :: rest) (mv (A + 6 * k + 1 + 7) (cons true (mv (x + 1) Z)))
      = movers (0 :: (n + 2) :: (rest ++ [A + 6 * k + 8])) (cons true (mv (x + 1) Z)) := by
    simp only [movers, movers_append]
  rw [e4] at h4
  have hE := turnE_gen x (movers [] Z)
  obtain ⟨s5, h5⟩ := bounceY_f0 _ _ _ (fun R => hE R) n (rest ++ [A + 6 * k + 8]) (gaps_ok rest hr _ (by omega))
  unfold Cfgm at h1 h2
  simp only [rep_zero] at h1 h2
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 h5)))⟩

/-- **`fuel_gap_head` for any run on Q** (S0 and S2 as well as S1). -/
theorem fuel_gap_head_any (A k n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false (2 * k + 1) (A + 1) ((2 * k + 2) :: (n + 2) :: rest) (w0 L)) =
      some (Q1 (n + 2) 2 (w0 (movers rest (mv (A + 6 * k + 8) (cons true L))))) := by
  have hr' : ∀ g ∈ (n + 2) :: rest, 1 ≤ g := by
    intro g hg; simp at hg; rcases hg with rfl | hg
    · omega
    · exact hr g hg
  have h1 := walkm k 1 A 0 ((n + 2) :: rest) hr' (w0 L)
  rw [show 1 + 2 * k = 2 * k + 1 by omega, show 0 + 2 * k + 2 = 2 * k + 2 by omega,
    show A + 1 + 6 * k = (A + 6 * k) + 1 by omega] at h1
  have h2 := bounce0m (A + 6 * k) 0 0 ((n + 2) :: rest) hr' (w0 L)
  rw [show A + 6 * k + 4 = (A + 6 * k + 1) + 3 by omega] at h2
  obtain ⟨s3, h3⟩ := fg_turns (A + 6 * k + 1) n rest hr L
  rw [show A + 6 * k + 1 + 7 = A + 6 * k + 8 by omega] at h3
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 h3)⟩

/-- **Fuel one pair on the bare mover** (`c = 0`): the last two bounces of `p1_even_head`. -/
theorem p1_zero_head (a n : Nat) (rest : List Nat) (hr : ∀ g ∈ rest, 1 ≤ g) (L : Tape) :
    ∃ s, steps s (Cfgm false 0 (a + 2) (1 :: (n + 2) :: rest) (w0 L)) =
      some (Q1 (n + 2) 2 (w0 (movers (rest ++ [a + 2]) (cons true (cons false (cons true
        (cons false (cons true (cons false (cons true (cons false (cons false L)))))))))))) := by
  have hA := turnA_gen a L
  obtain ⟨s4, h4⟩ := bounceY_f1 _ _ _ (fun R => hA R) n rest hr
  rw [afterA] at h4
  have e4 : movers (0 :: (n + 2) :: rest) (mv (a + 2) (cons true (cons true (cons true (cons false (cons false L))))))
      = movers (0 :: (n + 2) :: (rest ++ [a + 2])) (cons true (cons true (cons true (cons false (cons false L))))) := by
    simp only [movers, movers_append]
  rw [e4] at h4
  have hB := turnB_gen L
  obtain ⟨s5, h5⟩ := bounceY_f0 _ _ _ (fun R => hB R) n (rest ++ [a + 2]) (gaps_ok rest hr _ (by omega))
  exact ⟨_, steps_seq trans h4 h5⟩

end H71372
