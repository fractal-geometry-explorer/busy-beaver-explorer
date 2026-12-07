import Reset

/-!
# 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB: when the counter runs out (a park)

With the counter at 0 the cursor still makes one bounce (the free bounce of `py/reset_sim.py`); the right sweep
then ends in `0 1 1 1` instead of `0 1`, and a new cursor starts in the digit left of it (`b_restart`), just as at
the start of a reset.  The old cursor stays on the tape as a marker `0 1`, followed by its partial: x^p for a
partial p, or `0 1 1 1` for the partial -1 (the z of the next digit is then missing: the "fused z").  The digit the
new cursor starts in is the rightmost digit emitted, b + 2; eating it before the first z sets the counter to
2(b + 2) - 1.  The other emitted digits stay between the marker and the new cursor, to be eaten again.
-/

namespace H140963

open TM

theorem left_half_any (bs : List Nat) (C : Nat) (T : Tape) :
    Reach ⟨dng (rep C xr (blocksL bs T)), blank, .B⟩ ⟨T, cons false (swR bs (cnt C)), .D⟩ :=
  (reach_of (b_end _)).trans ((reach_of (b_xl C _ _)).trans (bsweep_left bs T _))

/-- The right half of a bounce with the counter at 0: the tape ends in `0 1 1 1`. -/
theorem right_half_zero (bs : List Nat) (Y : Tape) :
    Reach ⟨dng Y, swR bs (cnt 0), .B⟩ ⟨m1 (pushZX bs Y), blank, .B⟩ :=
  (bsweep_right bs Y (cnt 0)).trans (reach_of (b_c0 (cons false (pushZX bs Y))))

theorem top_true (b : Nat) (X : Tape) : ∃ W, rep b xr (zL X) = cons true W := by
  cases b with
  | zero => exact ⟨_, rfl⟩
  | succ k => exact ⟨_, rfl⟩

/-- After the free bounce: a new cursor in the digit z x^b, which it eats before its first z. -/
theorem restart (bs : List Nat) (b : Nat) (Y : Tape) :
    Reach ⟨m1 (pushZX (bs ++ [b]) Y), blank, .B⟩ (negCfg [] (2 * b + 3) (dng (pushZX bs Y))) := by
  rw [pushZX_snoc]
  obtain ⟨W, hW⟩ := top_true b (pushZX bs Y)
  have h1 := reach_of (b_restart W)
  have e1 : (⟨cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true W))))))),
      blank, .B⟩ : Config) = preCfg 1 (dng (rep b xr (zL (pushZX bs Y)))) := by
    rw [hW]; rfl
  have h2 := pre_xs b 1 (zL (pushZX bs Y))
  have h3 := bounce_prez (1 + 2 * b) (pushZX bs Y)
  rw [show 1 + 2 * b + 2 = 2 * b + 3 by omega] at h3
  have e0 : m1 (rep b xr (zL (pushZX bs Y))) = cons true (cons true (cons true (cons false (cons true W)))) := by
    rw [hW]; rfl
  rw [e0]
  exact (reach_eq h1 e1).trans (h2.trans h3)

/-- **Park, partial p, the free bounce eats x.**  The old cursor keeps the partial p + 3 (as x^(p+3)); the
digits bᵢ + 2 stay; the counter becomes 2(b + 2) - 1. -/
theorem park_px (p : Nat) (bs : List Nat) (b : Nat) (L : Tape) :
    Reach (posCfg p (bs ++ [b]) 0 (dng (app xr L))) (negCfg [] (2 * b + 3) (dng (pushZX bs (rep (p + 3) xr (dng L))))) := by
  have h1 := left_half_any (p :: (bs ++ [b])) 0 (dng (app xr L))
  have h2 := reach_of (b_curx L (swR (p :: (bs ++ [b])) (cnt 0)))
  have h3 := reach_of (b_ap p (app xr (dng L)) (swR (bs ++ [b]) (cnt 0)))
  rw [ap_out] at h3
  have h4 := right_half_zero (bs ++ [b]) (rep (p + 3) xr (dng L))
  exact h1.trans (h2.trans (h3.trans (h4.trans (restart bs b _))))

/-- **Park, partial p, the free bounce eats z.**  The digit p + 5 is emitted; the old cursor keeps the partial -1
(`0 1 1 1`, which takes the place of that digit's z). -/
theorem park_pz (p : Nat) (bs : List Nat) (b : Nat) (L : Tape) :
    Reach (posCfg p (bs ++ [b]) 0 (dng (zL L)))
      (negCfg [] (2 * b + 3) (dng (pushZX bs (rep (p + 3) xr (m1 (dng L)))))) := by
  have h1 := left_half_any (p :: (bs ++ [b])) 0 (dng (zL L))
  have h2 := reach_of (b_curz L (swR (p :: (bs ++ [b])) (cnt 0)))
  have h3 := reach_of (b_ap p (app xr (m1 (dng L))) (swR (bs ++ [b]) (cnt 0)))
  rw [ap_out] at h3
  have h4 := right_half_zero (bs ++ [b]) (rep (p + 3) xr (m1 (dng L)))
  exact h1.trans (h2.trans (h3.trans (h4.trans (restart bs b _))))

/-- **Park, partial -1, the free bounce eats x**: the old cursor keeps the partial 2. -/
theorem park_mx (as : List Nat) (b : Nat) (L : Tape) :
    Reach (negCfg (as ++ [b]) 0 (dng (app xr L))) (negCfg [] (2 * b + 3) (dng (pushZX as (rep 2 xr (dng L))))) := by
  have h1 := left_half_any (as ++ [b]) 0 (m1 (dng (app xr L)))
  have h2 := reach_of (b_ml (dng (app xr L)) (swR (as ++ [b]) (cnt 0)))
  have h3 := reach_of (b_curx L (cons true (cons true (cons false (cons false (swR (as ++ [b]) (cnt 0)))))))
  have h4 := reach_of (b_am (app xr (dng L)) (swR (as ++ [b]) (cnt 0)))
  have h5 := right_half_zero (as ++ [b]) (rep 2 xr (dng L))
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (restart as b _)))))

/-- **Park, partial -1, the free bounce eats z**: the digit 4 is emitted; the old cursor keeps the partial -1. -/
theorem park_mz (as : List Nat) (b : Nat) (L : Tape) :
    Reach (negCfg (as ++ [b]) 0 (dng (zL L))) (negCfg [] (2 * b + 3) (dng (pushZX as (rep 2 xr (m1 (dng L)))))) := by
  have h1 := left_half_any (as ++ [b]) 0 (m1 (dng (zL L)))
  have h2 := reach_of (b_ml (dng (zL L)) (swR (as ++ [b]) (cnt 0)))
  have h3 := reach_of (b_curz L (cons true (cons true (cons false (cons false (swR (as ++ [b]) (cnt 0)))))))
  have h4 := reach_of (b_am (app xr (m1 (dng L))) (swR (as ++ [b]) (cnt 0)))
  have h5 := right_half_zero (as ++ [b]) (rep 2 xr (m1 (dng L)))
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (restart as b _)))))

end H140963
