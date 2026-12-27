import Hard
import ExactRules

/-!
# Rounds with a first block of an exact size

A used-up counter in front of a first block `a = v (m+1) + 1`: the block is converted and comes back unchanged, and the
marker moves into the second block `n1` (`exact_start`).  If `n1 <= v (m+2) - 2` the round ends one level lower
(`exact_low`); if `v (m+2) + 2 <= n1 <= v (m+4) - 3` it ends one level higher (`exact_nest`); if `n1 >= v (m+4) - 1`
the machine halts (`exact_halts`).  A first block `a = v (m+3)` in front of `n1 >= v (m+3)` also halts (`exact_b_halts`).
-/

namespace H97509
open TM

attribute [local irreducible] cons

theorem s110 (w : Nat) (K Y : Tape) (hY : ∃ Z, Y = one Z) :
    R (S11 (Dl (w+2) K) (S Y)) ⟨cons f (app [f,t,f,f,f,t,f,t,t,t,f,f,f] (Dl (w+1) K)), app [t,f,f] Y, .A⟩ := by
  obtain ⟨Z, rfl⟩ := hY
  have e2 : Dl (w+2) K = app [f,t,f,f,f] (Dl (w+1) K) := by nf
  have e3 : Dl (w+1) K = cons f (app [t,f,f,f] (Dl w K)) := by nf
  rw [e2, e3]
  exact cast (of (g_s110 (app [t,f,f,f] (Dl w K)) Z)) (by nf) (by simp only [one]; nf) (by nf) (by simp only [one]; nf)

theorem e1 (L Y : Tape) (hY : ∃ Z, Y = one Z) :
    R (PT (cons f (app [f,t,f,f,f,t,f,t,t,t,f,f,f] L)) Y) (LT L (P 1 (S (T Y)))) := by
  obtain ⟨Z, rfl⟩ := hY
  exact cast (of (g_e1 L Z)) (by nf) (by simp only [one]; nf) rfl (by simp only [one]; nf)

theorem v1_pos (m : Nat) : 1 ≤ v (m+1) := by
  cases m with
  | zero => decide
  | succ m => show 1 ≤ v (m+1) + v m + 2; omega

/-- the start of a round with first block `v (m+1) + 1`: the marker is in front of the second block `n1` -/
theorem exact_start (m n1 : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (h1 : 1 ≤ n1) (hN : 3 ≤ N) :
    RP (X m (v m + 1) ((v (m+1) + 1) :: n1 :: r) N)
      (LT (Ml (Dl (v m) (rest m))) (P (v m + 2) (S (P (v (m+1) + 1) (S (W n1
        (r ++ [N+1] ++ [N + (v (m+1) + 1) + (n1 :: r).sum + 1])
        (N + (v (m+1) + 1) + (n1 :: r).sum + (n1 :: r ++ [N+1]).sum) (v (m+2)))))))) := by
  have e1' : v (m+2) = v (m+1) + v m + 2 := rfl
  have hw := v1_pos m
  have hr1 : ∀ x ∈ n1 :: r, 1 ≤ x := by intro x hx; simp at hx; rcases hx with h | h; omega; exact hr x h
  have hr2 : ∀ x ∈ n1 :: r ++ [N+1], 1 ≤ x := by
    intro x hx; simp at hx; rcases hx with h | h | h; omega; exact hr x h; omega
  have ha := used m (v (m+1) + 1) (n1 :: r) N hr1 (by omega) hN
  generalize hN2 : N + (v (m+1) + 1) + (n1 :: r).sum = N2 at ha ⊢
  generalize hw' : v (m+1) = w at hw ha ⊢
  have h2 := zigST w 1 0 1 (rest (m+1)) (S (Yt (n1 :: r ++ [N+1]) N2))
  rw [Nat.add_comm 1 w, Nat.zero_add] at h2
  have h3 := pass' m (w+1) (v m + 2) (by have := v_le m; omega) (by omega)
    (trip_S (trip_P w (trip_T 0 (S (Yt (n1 :: r ++ [N+1]) N2)))))
  rw [P_add] at h3
  simp only [Nat.zero_add] at h3
  have h4 := s11R (v m + 1) (Dl (v m) (rest m)) (S (P (w+1) (T (P 0 (S (Yt (n1 :: r ++ [N+1]) N2))))))
  have h5 := conv1 (v m + 1) (cons f (Ml (Dl (v m) (rest m)))) (P (w+1) (T (P 0 (S (Yt (n1 :: r ++ [N+1]) N2)))))
    (P_one _ _)
  have h6 := convT (trip_S (trip_Y (n1 :: r ++ [N+1]) N2)) w
    (El (v m + 2) (cons f (cons f (Ml (Dl (v m) (rest m))))))
  obtain ⟨w1, hw1⟩ : ∃ w1, w = w1 + 1 := ⟨w - 1, by omega⟩
  have hK : app [t,f] (El (v m + 2) (cons f (cons f (Ml (Dl (v m) (rest m)))))) =
      Ew (Dl (v m + 2) (Ml (Dl (v m) (rest m)))) := by nf
  rw [hK] at h6
  have h7 := s110 w1 (Ew (Dl (v m + 2) (Ml (Dl (v m) (rest m))))) (Yt (n1 :: r ++ [N+1]) (N2+1))
    (Yt_one _ _ hr2 (by omega))
  have h8 := conv (n1 :: r ++ [N+1]) (N2+1)
    (app [f,t,f,f,f,t,f,t,t,t,f,f,f] (Dl (w1+1) (Ew (Dl (v m + 2) (Ml (Dl (v m) (rest m))))))) hr2 (by omega)
  have hr3 : ∀ x ∈ n1 :: r ++ [N+1] ++ [N2+1], 1 ≤ x := by
    intro x hx; rw [List.mem_append] at hx; rcases hx with h | h; exact hr2 x h; simp at h; omega
  have h9 := e1 (Dl (w1+1) (Ew (Dl (v m + 2) (Ml (Dl (v m) (rest m))))))
    (Yt (n1 :: r ++ [N+1] ++ [N2+1]) (N2 + 1 - 1 + (n1 :: r ++ [N+1]).sum)) (Yt_one _ _ hr3 (by omega))
  have hr4 : ∀ x ∈ r ++ [N+1] ++ [N2+1], 1 ≤ x := by
    intro x hx; simp at hx; rcases hx with h | h | h; exact hr x h; omega; omega
  have h10 := zigs2 (fun k => S (W n1 (r ++ [N+1] ++ [N2+1]) (N2 + (n1 :: r ++ [N+1]).sum) k))
    (fun k => trip_S (trip_W n1 _ _ hr4 (by omega) k)) (w1+1) (v m + 1) 1 (Ml (Dl (v m) (rest m)))
  subst hw1
  refine ha.trans (h2.trans (h3.trans ((cast h4 (by nf) rfl rfl rfl).trans (h5.trans (h6.trans
    ((cast h7 rfl rfl rfl rfl).trans (h8.trans ((cast h9 rfl rfl rfl rfl).trans (cast h10 rfl ?_ rfl ?_)))))))))
  · simp only [W, Nat.zero_le, ite_true, Nat.sub_zero, Yt, List.cons_append, Nat.add_sub_cancel]
    rfl
  · rw [show w1 + 1 + (v m + 1) + 1 = v (m+2) by omega, Nat.add_comm 1 (w1+1)]

theorem mem3 {r : List Nat} {N n : Nat} (hr : ∀ a ∈ r, 1 ≤ a) (hn : 1 ≤ n) : ∀ x ∈ r ++ [N+1] ++ [n], 1 ≤ x := by
  intro x hx; simp at hx; rcases hx with h | h | h; exact hr x h; omega; omega

/-- **First block `v (m+1) + 1`, second block `n1 <= v (m+2) - 2`**: the second block grows by one, two new last
blocks. -/
theorem exact_low (m n1 : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (h1 : 1 ≤ n1) (hN : 3 ≤ N)
    (h : n1 + 2 ≤ v (m+2)) :
    RP (X m (v m + 1) ((v (m+1) + 1) :: n1 :: r) N)
      (X m (v m + 2) ((v (m+1) + 1) :: (n1+1) :: (r ++ [N+1] ++ [N + (v (m+1) + 1) + n1 + r.sum + 1]))
        (6*N + 6*r.sum + 4*n1 + 4*(v (m+1) + 1) + v m + 4)) := by
  have e1' : v (m+2) = v (m+1) + v m + 2 := rfl
  refine (exact_start m n1 r N hr h1 hN).trans ?_
  rw [W, ite_eq_right (by omega), ite_eq_right (by omega)]
  refine cast (R.rfl' _) rfl rfl rfl ?_
  simp only [Yt, List.sum_cons, List.sum_append, List.sum_nil, List.cons_append]
  rw [← Nat.add_assoc (N + (v (m + 1) + 1)) n1 r.sum]
  congr 8
  omega

/-- the second pass of a round with first block `v (m+1) + 1` and second block `n1 >= v (m+2) + 2`: the marker is in the
third block from the end, after `v (m+3)` trips -/
theorem exact_far (m n1 k : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 3 ≤ N)
    (hk : n1 = v (m+2) + (k + 2)) :
    RP (X m (v m + 1) ((v (m+1) + 1) :: n1 :: r) N)
      (LT (Ml (Dl (v (m+1)) (rest (m+1)))) (P 1 (S (P (v (m+1) + 1) (S (P (1 + v (m+2)) (W (k+1)
        (r ++ [N+1] ++ [N + (v (m+1) + 1) + n1 + r.sum + 1] ++ [2*N + 2*n1 + 2*r.sum + (v (m+1) + 1) + 2])
        (4*N + 3*n1 + 4*r.sum + 2*v (m+1) + k + 6) (v (m+3))))))))) := by
  have e1' : v (m+2) = v (m+1) + v m + 2 := rfl
  have e2' : v (m+3) = v (m+2) + v (m+1) + 2 := rfl
  have e3' : v (m+4) = v (m+3) + v (m+2) + 2 := rfl
  have hw := v1_pos m
  have h0 := exact_start m n1 r N hr (by omega) hN
  generalize hN2 : N + (v (m+1) + 1) + (n1 :: r).sum = N2 at h0
  generalize hN3 : N2 + (n1 :: r ++ [N+1]).sum = N3 at h0
  have hr2 : ∀ x ∈ r ++ [N+1] ++ [N2+1], 1 ≤ x := mem3 hr (by omega)
  rw [W, ite_eq_left (by omega), show n1 - v (m+2) = k + 1 + 1 by omega] at h0
  generalize hc : v (m+2) = c at h0 e1' e2' e3' hk ⊢
  generalize hw' : v (m+1) = w at h0 e1' e2' e3' hw hN2 ⊢
  have h3 := up_pass m 1 (trip_S (trip_P (w+1) (trip_S (trip_P c (trip_T (k+1) (S (Yt (r ++ [N+1] ++ [N2+1]) N3)))))))
  rw [hw', P_add] at h3
  have h4 := s11R 0 (Dl w (rest (m+1))) (S (P (w+1) (S (P (c+1) (T (P (k+1) (S (Yt (r ++ [N+1] ++ [N2+1]) N3))))))))
  have h5 := conv1 0 (cons f (Ml (Dl w (rest (m+1))))) (P (w+1) (S (P (c+1) (T (P (k+1) (S (Yt (r ++ [N+1] ++ [N2+1]) N3)))))))
    (P_one _ _)
  have h5b := conv1 w (app [f,t,f] (El (0+1) (cons f (cons f (Ml (Dl w (rest (m+1))))))))
    (P (c+1) (T (P (k+1) (S (Yt (r ++ [N+1] ++ [N2+1]) N3))))) (P_one _ _)
  have h6 := convT (trip_P (k+1) (trip_S (trip_Y (r ++ [N+1] ++ [N2+1]) N3))) c
    (El (w+1) (cons f (app [f,t,f] (El (0+1) (cons f (cons f (Ml (Dl w (rest (m+1))))))))))
  have hLx : app [t,f] (El (w+1) (cons f (app [f,t,f] (El (0+1) (cons f (cons f (Ml (Dl w (rest (m+1)))))))))) =
      Ew (Dl (w+1) (Ew (Dl 1 (Ml (Dl w (rest (m+1))))))) := by nf
  rw [hLx] at h6
  generalize hLxd : Ew (Dl (w+1) (Ew (Dl 1 (Ml (Dl w (rest (m+1))))))) = Lx at h6
  have h7 := s11R k (Dl c Lx) (S (Yt (r ++ [N+1] ++ [N2+1]) (N3+1)))
  have h8 := conv ((k+1) :: (r ++ [N+1] ++ [N2+1])) (N3+1) (cons f (Ml (Dl c Lx)))
    (by intro x hx; simp only [List.mem_cons] at hx; rcases hx with h | h; omega; exact hr2 x h) (by omega)
  have hr5 : ∀ x ∈ r ++ [N+1] ++ [N2+1] ++ [N3+1], 1 ≤ x := by
    intro x hx; rw [List.mem_append] at hx; rcases hx with h | h; exact hr2 x h; simp at h; omega
  generalize hN5 : N3 + 1 - 1 + ((k+1) :: (r ++ [N+1] ++ [N2+1])).sum = N5 at h8
  have h9 := mark (Dl c Lx) (P (k+1) (S (Yt (r ++ [N+1] ++ [N2+1] ++ [N3+1]) N5)))
  have h10 := zigs2 _ (trip_W (k+1) _ N5 hr5 (by omega)) c w 1 (Ew (Dl 1 (Ml (Dl w (rest (m+1))))))
  have hW0 : W (k+1) (r ++ [N+1] ++ [N2+1] ++ [N3+1]) N5 0 = T (P (k+1) (S (Yt (r ++ [N+1] ++ [N2+1] ++ [N3+1]) N5))) := by
    simp [W]
  rw [hW0, hLxd] at h10
  have h11 := zigE (trip_P (w+1) (trip_S (trip_P (1+c) (trip_W (k+1) _ N5 hr5 (by omega) (c+w+1)))))
    (Ml (Dl w (rest (m+1))))
  refine h0.trans (h3.toR.trans ((cast h4 (by nf) rfl rfl rfl).trans (h5.trans (h5b.trans (h6.trans
    ((cast h7 (by nf) rfl rfl rfl).trans (h8.trans ((cast (X_of_PT _ _) (by nf) rfl rfl rfl).trans (h9.toR.trans
      (h10.trans (cast h11 rfl rfl rfl ?_)))))))))))
  rw [e2']
  simp only [List.sum_append, List.sum_cons, List.sum_nil] at hN2 hN3 hN5
  rw [show N2+1 = N + (w+1) + n1 + r.sum + 1 by omega, show N3+1 = 2*N + 2*n1 + 2*r.sum + (w+1) + 2 by omega,
    show N5 = 4*N + 3*n1 + 4*r.sum + 2*w + k + 6 by omega, show c+w+1+1 = c+w+2 by omega]

/-- **First block `v (m+1) + 1`, second block between `v (m+2) + 2` and `v (m+4) - 3`**: one level up, the second
block grows by one, three new last blocks. -/
theorem exact_nest (m n1 : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 3 ≤ N)
    (h1 : v (m+2) + 2 ≤ n1) (h2 : n1 + 3 ≤ v (m+4)) :
    RP (X m (v m + 1) ((v (m+1) + 1) :: n1 :: r) N)
      (X (m+1) 1 ((v (m+1) + 1) :: (n1+1) :: (r ++ [N+1] ++ [N + (v (m+1) + 1) + n1 + r.sum + 1] ++
          [2*N + 2*n1 + 2*r.sum + (v (m+1) + 1) + 2]))
        (12*N + 10*n1 + 12*r.sum + 7*(v (m+1) + 1) + 9)) := by
  have e1' : v (m+2) = v (m+1) + v m + 2 := rfl
  have e2' : v (m+3) = v (m+2) + v (m+1) + 2 := rfl
  have e3' : v (m+4) = v (m+3) + v (m+2) + 2 := rfl
  obtain ⟨k, hk⟩ : ∃ k, n1 = v (m+2) + (k + 2) := ⟨n1 - v (m+2) - 2, by omega⟩
  refine (exact_far m n1 k r N hr hN hk).trans ?_
  rw [W, ite_eq_right (by omega), ite_eq_right (by omega), P_add]
  refine cast (R.rfl' _) rfl rfl rfl ?_
  simp only [Yt, List.sum_append, List.sum_cons, List.sum_nil, List.cons_append]
  rw [show 1 + v (m+2) + (k+1+1) = n1+1 by omega]
  congr 8
  omega

/-! ### Halts -/

theorem halts_P (i : Nat) (X : Tape) (h : ∀ L, Halts H97509.trans ⟨app [f,f,f] L, X, .A⟩) :
    ∀ L, Halts H97509.trans ⟨app [f,f,f] L, P i X, .A⟩ := by
  induction i with
  | zero => exact h
  | succ i ih =>
    intro L
    exact (cast (of (g_P_in L (P i X))) (by nf) (by nf) (by nf) rfl :
      R _ ⟨app [f,f,f] (app [f,t,f,t,t] L), _, .A⟩).halts (ih _)

/-- a block that is being used up, then a block with the marker in it: the trip halts -/
theorem trip_halts2 (p q : Nat) (Y L : Tape) :
    Halts H97509.trans ⟨app [f,f,f] L, T (app [f,t,f,f] (P (p+1) (S (P (q+1) (T (one Y)))))), .A⟩ := by
  have h1 : R ⟨app [f,f,f] L, T (app [f,t,f,f] (P (p+1) (S (P (q+1) (T (one Y)))))), .A⟩
      ⟨app [t,f] (El (p+2) (app [t,t] L)), app [f,t,f,t,f] (P (q+1) (T (one Y))), .B⟩ :=
    cast (of (g_V p L (app [f,t,f,f] (P q (T (one Y)))))) (by nf) (by nf) (by nf) (by nf)
  have h2 : R ⟨app [t,f] (El (p+2) (app [t,t] L)), app [f,t,f,t,f] (P (q+1) (T (one Y))), .B⟩
      ⟨app [t,f,t,f,t,t] (rep (q+1) [f,t,f,t,t] (app [f,f,t,f] (El (p+2) (app [t,t] L)))), one Y, .F⟩ :=
    cast (of (g_nextT q (El (p+2) (app [t,t] L)) Y)) (by nf) (by nf) (by nf) rfl
  exact h1.halts (h2.halts (halts_F _ _))

/-- the last trips of a halting run: the second block from the end is used up and meets the marker -/
theorem halts_end2 (n p q : Nat) (Y L : Tape) :
    Halts H97509.trans (LT (Dl (n+3) L) (P 1 (T (P 1 (S (P (p+2) (S (P (q+1) (T (one Y)))))))))) := by
  have e1 (X : Tape) : P 1 (P 1 (P 1 X)) = P 3 X := by rw [P_add, P_add]
  have e2 (X : Tape) : P 1 (P 3 (P 1 X)) = P 5 X := by rw [P_add, P_add]
  have e3 (X : Tape) : P (p+2) X = P 1 (P (p+1) X) := by rw [P_add, Nat.add_comm 1]
  have h3 := zig (trip_P 1 (trip_T 0 (S (P (p+2) (S (P (q+1) (T (one Y)))))))) (Dl (n+2) L)
  have h4 := zig (trip_P 3 (trip_TS1 (P (p+1) (S (P (q+1) (T (one Y))))))) (Dl (n+1) L)
  rw [e1, show ∀ X, P 0 X = X from fun _ => rfl] at h3
  rw [e2] at h4
  have hD (k : Nat) : Dl (k+1) L = Dl 1 (Dl k L) := by nf
  rw [hD (n+2)]
  refine h3.halts ?_
  rw [e3, hD (n+1)]
  refine h4.halts ?_
  rw [hD n]
  have h5 : R (LT (Dl 1 (Dl n L)) (P 5 (T (app [f,t,f,f] (P (p+1) (S (P (q+1) (T (one Y)))))))))
      ⟨app [f,f,f] (app [f,t,f,t,t,t,f,f,f] (Dl n L)), P 5 (T (app [f,t,f,f] (P (p+1) (S (P (q+1) (T (one Y))))))), .A⟩ :=
    cast (of (g_zig_in (Dl n L) _)) (by nf) (by nf) (by nf) rfl
  exact h5.halts (halts_P 5 _ (trip_halts2 p q Y) _)

theorem v2_ge (m : Nat) : 3 ≤ v (m+2) := by
  induction m with
  | zero => decide
  | succ m ih => show 3 ≤ v (m+2) + v (m+1) + 2; omega

theorem one_PS (k : Nat) (Y : Tape) : ∃ Z, P k (S Y) = one Z := by
  cases k with
  | zero => exact ⟨_, rfl⟩
  | succ k => exact P_one _ _

/-- **First block `v (m+2) + 1`, second block at least `v (m+5) - 1`: the machine halts** (level at least 1). -/
theorem exact_halts (m n1 : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 3 ≤ N)
    (h : v (m+5) ≤ n1 + 1) : Halts H97509.trans (X (m+1) (v (m+1) + 1) ((v (m+2) + 1) :: n1 :: r) N) := by
  have e1' : v (m+3) = v (m+2) + v (m+1) + 2 := rfl
  have e2' : v (m+4) = v (m+3) + v (m+2) + 2 := rfl
  have e3' : v (m+5) = v (m+4) + v (m+3) + 2 := rfl
  have hw := v2_ge m
  obtain ⟨k, hk⟩ : ∃ k, n1 = v (m+3) + (k + 2) := ⟨n1 - v (m+3) - 2, by omega⟩
  have h1 := exact_far (m+1) n1 k r N hr hN hk
  simp only [show m+1+1 = m+2 from rfl, show m+1+2 = m+3 from rfl, show m+1+3 = m+4 from rfl] at h1
  generalize r ++ [N+1] ++ [N + (v (m+2) + 1) + n1 + r.sum + 1] ++ [2*N + 2*n1 + 2*r.sum + (v (m+2) + 1) + 2] = r5 at h1
  generalize 4*N + 3*n1 + 4*r.sum + 2*v (m+2) + k + 6 = N5 at h1
  rw [W, ite_eq_left (by omega), P_add] at h1
  obtain ⟨Y, hY⟩ := one_PS (k + 1 - v (m+4)) (Yt r5 N5)
  rw [hY] at h1
  obtain ⟨n, hn⟩ : ∃ n, v (m+2) = n + 3 := ⟨v (m+2) - 3, by omega⟩
  have h2 := mark (Dl (v (m+2)) (rest (m+2)))
    (P 1 (S (P (v (m+2) + 1) (S (P (1 + v (m+3) + v (m+4)) (T (one Y)))))))
  have h3 := halts_end2 n (n+2) (v (m+3) + v (m+4)) Y (rest (m+2))
  rw [← hn, show n + 2 + 2 = v (m+2) + 1 by omega, show v (m+3) + v (m+4) + 1 = 1 + v (m+3) + v (m+4) by omega] at h3
  exact h1.halts (h2.halts h3)

/-- **First block `v (m+4)`, second block at least `v (m+4)`: the machine halts** (level at least 1). -/
theorem exact_b_halts (m n1 : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 3 ≤ N)
    (h : v (m+4) ≤ n1) : Halts H97509.trans (X (m+1) (v (m+1) + 1) (v (m+4) :: n1 :: r) N) := by
  have e1' : v (m+3) = v (m+2) + v (m+1) + 2 := rfl
  have e2' : v (m+4) = v (m+3) + v (m+2) + 2 := rfl
  have hw := v2_ge m
  have hr1 : ∀ x ∈ n1 :: r, 1 ≤ x := by intro x hx; simp at hx; rcases hx with h | h; omega; exact hr x h
  have h1 := hard_trips (m+1) (v (m+3)) (n1 :: r) N hr1 hN
  simp only [show v (m+1+1) + 2 + v (m+3) = v (m+4) by show v (m+2) + 2 + v (m+3) = _; omega] at h1
  generalize hN2 : N + v (m+4) + (n1 :: r).sum = N2 at h1
  generalize hN3 : N2 + (v (m+3) + 1) + (n1 :: r ++ [N+1]).sum = N3 at h1
  have hr3 : ∀ x ∈ n1 :: r ++ [N+1] ++ [N2+1], 1 ≤ x := mem3 hr1 (by omega)
  rw [W, ite_eq_left (by show v (m+2) + v (m+1) + 2 ≤ v (m+3) + 1; omega),
    show v (m+3) + 1 - (v (m+1+1) + v (m+1) + 2) = 0 + 1 by show v (m+3) + 1 - (v (m+2) + v (m+1) + 2) = 0 + 1; omega,
    show v (m+1+1) + v (m+1) + 2 = v (m+3) from rfl] at h1
  simp only [show m+1+1 = m+2 from rfl, P_add] at h1
  have h2 := up_pass (m+1) 1 (trip_S (trip_P (v (m+2) + 1) (trip_P (v (m+3)) (trip_T 0 (S (Yt (n1 :: r ++ [N+1] ++ [N2+1]) N3))))))
  simp only [show m+1+1 = m+2 from rfl, P_add] at h2
  rw [show v (m+2) + 1 + (v (m+3) + 1) = v (m+4) by omega] at h2
  obtain ⟨b, hb⟩ : ∃ b, v (m+4) = b + 2 := ⟨v (m+4) - 2, by omega⟩
  rw [hb] at h2
  have h4 := s11R 0 (Dl (v (m+2)) (rest (m+2))) (S (P (b+2) (T (P 0 (S (Yt (n1 :: r ++ [N+1] ++ [N2+1]) N3))))))
  have h5 := conv1 0 (cons f (Ml (Dl (v (m+2)) (rest (m+2))))) (P (b+2) (T (P 0 (S (Yt (n1 :: r ++ [N+1] ++ [N2+1]) N3)))))
    (P_one _ _)
  have h6 := convT (trip_S (trip_Y (n1 :: r ++ [N+1] ++ [N2+1]) N3)) (b+1)
    (El (0+1) (cons f (cons f (Ml (Dl (v (m+2)) (rest (m+2)))))))
  have hK : app [t,f] (El (0+1) (cons f (cons f (Ml (Dl (v (m+2)) (rest (m+2))))))) =
      Ew (Dl 1 (Ml (Dl (v (m+2)) (rest (m+2))))) := by nf
  rw [hK] at h6
  have h7 := s110 b (Ew (Dl 1 (Ml (Dl (v (m+2)) (rest (m+2)))))) (Yt (n1 :: r ++ [N+1] ++ [N2+1]) (N3+1))
    (Yt_one _ _ hr3 (by omega))
  have h8 := conv (n1 :: r ++ [N+1] ++ [N2+1]) (N3+1)
    (app [f,t,f,f,f,t,f,t,t,t,f,f,f] (Dl (b+1) (Ew (Dl 1 (Ml (Dl (v (m+2)) (rest (m+2)))))))) hr3 (by omega)
  have hr5 : ∀ x ∈ n1 :: r ++ [N+1] ++ [N2+1] ++ [N3+1], 1 ≤ x := by
    intro x hx; rw [List.mem_append] at hx; rcases hx with h | h; exact hr3 x h; simp at h; omega
  generalize hN5 : N3 + 1 - 1 + (n1 :: r ++ [N+1] ++ [N2+1]).sum = N5 at h8
  have h9 := e1 (Dl (b+1) (Ew (Dl 1 (Ml (Dl (v (m+2)) (rest (m+2)))))))
    (Yt (n1 :: r ++ [N+1] ++ [N2+1] ++ [N3+1]) N5) (Yt_one _ _ hr5 (by omega))
  have hr6 : ∀ x ∈ r ++ [N+1] ++ [N2+1] ++ [N3+1], 1 ≤ x := by
    intro x hx; simp at hx; rcases hx with h | h | h | h; exact hr x h; omega; omega; omega
  have h10 := zigs2 (fun k => S (W n1 (r ++ [N+1] ++ [N2+1] ++ [N3+1]) N5 k))
    (fun k => trip_S (trip_W n1 _ _ hr6 (by omega) k)) (b+1) 0 1 (Ml (Dl (v (m+2)) (rest (m+2))))
  have hW0 : W n1 (r ++ [N+1] ++ [N2+1] ++ [N3+1]) N5 0 = T (Yt (n1 :: r ++ [N+1] ++ [N2+1] ++ [N3+1]) N5) := by
    simp [W, Yt]
  rw [hW0, W, ite_eq_left (by omega), show b+1+0+1 = b+2 by omega, show 1 + (b+1) = b+2 by omega] at h10
  obtain ⟨Y, hY⟩ := one_PS (n1 - (b+2)) (Yt (r ++ [N+1] ++ [N2+1] ++ [N3+1]) N5)
  rw [hY] at h10
  obtain ⟨n, hn⟩ : ∃ n, v (m+2) = n + 3 := ⟨v (m+2) - 3, by omega⟩
  have h11 := mark (Dl (v (m+2)) (rest (m+2))) (P (0+1) (S (P (b+2) (S (P (b+2) (T (one Y)))))))
  have h12 := halts_end2 n b (b+1) Y (rest (m+2))
  rw [← hn] at h12
  refine h1.halts ((h2.toR.trans ((cast h4 (by nf) rfl rfl rfl).trans (h5.trans (h6.trans ((cast h7 rfl rfl rfl rfl).trans
    (h8.trans ((cast h9 rfl rfl rfl rfl).trans (cast h10 rfl rfl rfl rfl)))))))).halts (h11.halts h12))

end H97509
