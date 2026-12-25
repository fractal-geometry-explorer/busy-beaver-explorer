import Rounds
import HardRules

/-!
# The hard rounds of the Fibonacci counter

A hard round starts with a used-up counter (one above its level) in front of a first block `a` larger than
`v (m+1) - 2`.  Here: the next round start for `a = v (m+1) - 1` (`hard_low`), `v (m+1) + 2 <= a <= v (m+3) - 3`
(`hard_mid`), `a = v (m+3) - 2` (`hard_b2`), `v (m+3) + 1 <= a <= 2 v (m+3) - 2` (`hard_upper`), and the halt for
`a >= 2 v (m+3)` at level `m >= 1` (`hard_halts`).
-/

namespace H97509
open TM

theorem halts_F (L Y : Tape) : Halts H97509.trans ⟨L, one Y, .F⟩ := ⟨0, _, rfl, rfl⟩

attribute [local irreducible] cons

/-- the end of a converted block: the word 0001 -/
abbrev Ew (L : Tape) : Tape := app [t,f,f,f] L

/-- a left word with the end of a converted block in front of it -/
theorem zigE {X X' : Tape} (h : Trip X X') (L : Tape) : R (LT (Ew (Dl 1 L)) X) (LT L (P 1 (S X'))) := by
  obtain ⟨⟨Z, rfl⟩, h⟩ := h
  exact (cast (of (g_zigE_in L X)) (by nf) (by nf) (by nf) rfl).trans
    ((h (app [f,t,f,f,f,t,f,t,t,t,f,f,f] L)).trans (cast (of (g_zigE_out L Z)) (by nf) (by nf) rfl (by nf)))

/-- zigzags over `n1` words, the end of a block and `n2 + 1` more words -/
theorem zigs2 (Y : Nat → Tape) (hY : ∀ k, Trip (Y k) (Y (k+1))) (n1 n2 i : Nat) (L : Tape) :
    R (LT (Dl n1 (Ew (Dl (n2+1) L))) (P i (Y 0))) (LT L (P (n2+1) (S (P (i+n1) (Y (n1+n2+1)))))) := by
  have h1 := zigs n1 Y hY i 0 (Ew (Dl (n2+1) L))
  have h2 := zigE (trip_P (i+n1) (hY (0+n1))) (Dl n2 L)
  have h3 := zigs n2 (fun k => S (P (i+n1) (Y (n1+1+k)))) (fun k => trip_S (trip_P _ (hY _))) 1 0 L
  refine h1.trans ((cast h2 (by nf) rfl rfl rfl).trans (cast h3 rfl ?_ rfl ?_))
  · rw [Nat.zero_add]
  · rw [Nat.zero_add, Nat.add_comm 1 n2, show n1+1+n2 = n1+n2+1 by omega]

/-- the right tape while the marker `T` moves through a block `k`, after `n` trips -/
def W (k : Nat) (r : List Nat) (N n : Nat) : Tape :=
  if n ≤ k then P n (T (P (k-n) (S (Yt r N))))
  else if n = k + 1 then P (k+1) (V r N)
  else P (k+1) (S (Yt r (2*N+1+r.sum+(n-k-2))))

theorem trip_W (k : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 1 ≤ N) (n : Nat) :
    Trip (W k r N n) (W k r N (n+1)) := by
  unfold W
  by_cases h1 : n + 1 ≤ k
  · rw [ite_eq_left (by omega), ite_eq_left h1, show k - n = k - (n+1) + 1 by omega, ← P_add n 1]
    exact trip_P n (trip_T _ _)
  by_cases h2 : n = k
  · subst h2
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left rfl, Nat.sub_self, ← P_add n 1]
    exact trip_P n (trip_TS r N hr hN)
  by_cases h3 : n = k + 1
  · subst h3
    rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), show k+1+1-k-2 = 0 by omega]
    exact trip_P _ (trip_V r N hr hN)
  · rw [ite_eq_right (by omega), ite_eq_right h3, ite_eq_right (by omega), ite_eq_right (by omega), show n+1-k-2 = n-k-2+1 by omega]
    exact trip_P _ (trips_Y r _ _)

theorem conv1 (k : Nat) (L Y : Tape) (hY : ∃ Z, Y = one Z) :
    R ⟨cons f L, app [t,f,f] (P (k+1) (S Y)), .A⟩ ⟨cons f (app [f,t,f] (El (k+1) (cons f L))), app [t,f,f] Y, .A⟩ := by
  obtain ⟨Z, rfl⟩ := hY
  exact cast (of (g_conv k (cons f L) Z)) (by nf) (by nf) (by nf) (by nf)

/-- the conversion of a block with the marker in it -/
theorem convT {Y Y' : Tape} (h : Trip Y Y') (k : Nat) (L : Tape) :
    R ⟨cons f (app [f,t,f] L), app [t,f,f] (P (k+1) (T Y)), .A⟩ (S11 (Dl (k+1) (app [t,f] L)) Y') := by
  obtain ⟨⟨Z, rfl⟩, h⟩ := h
  exact (cast (of (g_conv_T k (app [f,f,t,f] L) Y)) (by nf) (by nf) (by nf) rfl).trans
    ((h (app [f,t,f] (El (k+1) (app [f,f,t,f] L)))).trans
      (cast (of (g_cr_out (app [f,t,f] (El k (app [f,f,t,f] L))) Z)) (by nf) (by nf) (by nf) (by nf)))

/-- the start of the round of a used-up counter, for every first block `a` -/
theorem used (m a : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (ha : 1 ≤ a) (hN : 3 ≤ N) :
    RP (X m (v m + 1) (a :: r) N)
      (LT (Dl (v (m+1)) (rest (m+1))) (P 1 (S (T (P a (S (Yt (r ++ [N+1]) (N + a + r.sum)))))))) := by
  have hr' : ∀ x ∈ a :: r, 1 ≤ x := by intro x hx; simp at hx; rcases hx with h | h; omega; exact hr x h
  have hr2 : ∀ x ∈ r ++ [N+1], 1 ≤ x := by intro x hx; simp at hx; rcases hx with h | h; exact hr x h; omega
  have h1 := up_pass m 0 (trip_S (trip_Y (a :: r) N))
  obtain ⟨Z, hZ⟩ := Yt_one (a :: r) (N+1) hr' (by omega)
  obtain ⟨w, hw⟩ : ∃ w, v (m+1) = w + 1 := by
    cases m with
    | zero => exact ⟨0, rfl⟩
    | succ m => exact ⟨v (m+1) + v m + 1, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, Dl (v (m+1)) (rest (m+1)) = cons f K := by
    rw [hw]; exact ⟨app [t,f,f,f] (Dl w (rest (m+1))), by nf⟩
  have h2 : R (S11 (Dl (v (m+1) + 1) (rest (m+1))) (P 0 (S (Yt (a :: r) (N+1)))))
      ⟨cons f (app [f,t,f,f,f,t,f,t,t,t,f,f,f] (Dl (v (m+1)) (rest (m+1)))), app [t,f,f] (Yt (a :: r) (N+1)), .A⟩ := by
    have e2 : Dl (v (m+1) + 1) (rest (m+1)) = app [f,t,f,f,f] (Dl (v (m+1)) (rest (m+1))) := by nf
    rw [e2, hK, hZ]
    exact cast (of (g_s110 K Z)) (by nf) (by simp only [one]; nf) (by nf) (by simp only [one]; nf)
  have h3 := conv (a :: r) (N+1) (app [f,t,f,f,f,t,f,t,t,t,f,f,f] (Dl (v (m+1)) (rest (m+1)))) hr' (by omega)
  rw [List.cons_append, show N+1-1+(a :: r).sum = N + a + r.sum by simp; omega] at h3
  obtain ⟨Z', hZ'⟩ := Yt_one (a :: (r ++ [N+1])) (N + a + r.sum)
    (by intro x hx; simp only [List.mem_cons] at hx; rcases hx with h | h; omega; exact hr2 x h) (by omega)
  refine h1.trans (h2.trans (h3.trans ?_))
  rw [show P a (S (Yt (r ++ [N+1]) (N + a + r.sum))) = Yt (a :: (r ++ [N+1])) (N + a + r.sum) from rfl, hZ']
  exact cast (of (g_e1 (Dl (v (m+1)) (rest (m+1))) Z')) (by nf) (by simp only [one]; nf) rfl (by simp only [one]; nf)

theorem s11R (e : Nat) (L Y : Tape) :
    R (S11 (Dl 1 L) (P (e+1) Y)) ⟨cons f (cons f (Ml L)), app [t,f,f] (P (e+1) Y), .A⟩ :=
  cast (of (g_s11 L (P e Y))) (by nf) (by nf) (by nf) (by nf)

theorem P_one (k : Nat) (Y : Tape) : ∃ Z, P (k+1) Y = one Z := ⟨app [f,t,f,f] (P k Y), by nf⟩

/-- the pass and the conversion of a hard round: the first block `a = w + 2 + k`, `w = v (m+1)`, is cut in two -/
theorem hard_start (m k : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 3 ≤ N) :
    let a := v (m+1) + 2 + k
    let N2 := N + a + r.sum
    let r3 := r ++ [N+1] ++ [N2+1]
    let N3 := N2 + (k+1) + (r ++ [N+1]).sum
    RP (X m (v m + 1) (a :: r) N)
      (LT (Dl (v (m+1)) (Ew (Dl (v m + 2) (Ml (Dl (v m) (rest m)))))) (P 1 (W (k+1) r3 N3 0))) := by
  intro a N2 r3 N3
  have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
  have hr2 : ∀ x ∈ r ++ [N+1], 1 ≤ x := by intro x hx; simp at hx; rcases hx with h | h; exact hr x h; omega
  have h1 := used m a r N hr (by omega) hN
  have h2 := zigST (v (m+1)) 1 0 (k+2) (rest (m+1)) (S (Yt (r ++ [N+1]) N2))
  rw [Nat.zero_add, show k+2+v (m+1) = a by omega] at h2
  have h3 := pass' m (1+v (m+1)) (v m + 2) (by have := v_le m; omega) (by omega)
    (trip_S (trip_P (v (m+1)) (trip_T (k+1) (S (Yt (r ++ [N+1]) N2)))))
  rw [P_add] at h3
  have h4 := s11R (v m + 1) (Dl (v m) (rest m)) (S (P (v (m+1)+1) (T (P (k+1) (S (Yt (r ++ [N+1]) N2))))))
  have h5 := conv1 (v m + 1) (cons f (Ml (Dl (v m) (rest m)))) (P (v (m+1)+1) (T (P (k+1) (S (Yt (r ++ [N+1]) N2)))))
    (P_one _ _)
  have h6 := convT (trip_P (k+1) (trip_S (trip_Y (r ++ [N+1]) N2))) (v (m+1))
    (El (v m + 2) (cons f (cons f (Ml (Dl (v m) (rest m))))))
  have h7 := s11R k (Dl (v (m+1)) (Ew (Dl (v m + 2) (Ml (Dl (v m) (rest m)))))) (S (Yt (r ++ [N+1]) (N2+1)))
  have h8 := conv ((k+1) :: (r ++ [N+1])) (N2+1) (cons f (Ml (Dl (v (m+1)) (Ew (Dl (v m + 2) (Ml (Dl (v m) (rest m))))))))
    (by intro x hx; simp only [List.mem_cons] at hx; rcases hx with h | h; omega; exact hr2 x h) (by omega)
  rw [show N2+1-1+((k+1) :: (r ++ [N+1])).sum = N3 by rw [List.sum_cons]; omega] at h8
  have h9 := mark (Dl (v (m+1)) (Ew (Dl (v m + 2) (Ml (Dl (v m) (rest m)))))) (P (k+1) (S (Yt r3 N3)))
  refine h1.trans (h2.trans (h3.trans ((cast h4 (by nf) rfl rfl rfl).trans (h5.trans (h6.trans
    ((cast h7 (by nf) rfl rfl rfl).trans (h8.trans ((cast (X_of_PT _ _) (by nf) rfl rfl rfl).trans h9.toR))))))))

/-- **A hard round whose first block `a` is between `v (m+1) + 2` and `v (m+3) - 3`.** -/
theorem hard_mid (m a : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 3 ≤ N)
    (h1 : v (m+1) + 2 ≤ a) (h2 : a + 3 ≤ v (m+3)) :
    RP (X m (v m + 1) (a :: r) N)
      (X m (v m + 2) ((a+1) :: (r ++ [N+1] ++ [N + a + r.sum + 1]))
        (6*N + 6*r.sum + 4*a + v m + 4)) := by
  have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
  have e2 : v (m+3) = v (m+2) + v (m+1) + 2 := rfl
  obtain ⟨k, rfl⟩ : ∃ k, a = v (m+1) + 2 + k := ⟨a - v (m+1) - 2, by omega⟩
  have h3 := hard_start m k r N hr hN
  have hr3 : ∀ x ∈ r ++ [N+1] ++ [N + (v (m+1) + 2 + k) + r.sum + 1], 1 ≤ x := by
    intro x hx; simp at hx; rcases hx with h | h | h; exact hr x h; omega; omega
  have h4 := zigs2 _ (trip_W (k+1) (r ++ [N+1] ++ [N + (v (m+1) + 2 + k) + r.sum + 1])
    (N + (v (m+1) + 2 + k) + r.sum + (k+1) + (r ++ [N+1]).sum) hr3 (by omega)) (v (m+1)) (v m + 1) 1
    (Ml (Dl (v m) (rest m)))
  refine h3.trans (cast h4 rfl rfl rfl ?_)
  rw [W, ite_eq_right (by omega), ite_eq_right (by omega), P_add, show 1+v (m+1)+(k+1+1) = v (m+1)+2+k+1 by omega]
  simp only [Yt]
  congr 5
  congr 1
  simp only [List.sum_append, List.sum_cons, List.sum_nil]
  omega

/-- the state of `hard_start` after its first `v (m+1) + v m + 2` trips -/
theorem hard_trips (m k : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 3 ≤ N) :
    let a := v (m+1) + 2 + k
    let N2 := N + a + r.sum
    let r3 := r ++ [N+1] ++ [N2+1]
    let N3 := N2 + (k+1) + (r ++ [N+1]).sum
    RP (X m (v m + 1) (a :: r) N)
      (LT (Ml (Dl (v m) (rest m))) (P (v m + 2) (S (P (v (m+1) + 1) (W (k+1) r3 N3 (v (m+1) + v m + 2)))))) := by
  intro a N2 r3 N3
  have hr3 : ∀ x ∈ r3, 1 ≤ x := by
    intro x hx; simp [r3] at hx; rcases hx with h | h | h; exact hr x h; omega; omega
  have h4 := zigs2 _ (trip_W (k+1) r3 N3 hr3 (by omega)) (v (m+1)) (v m + 1) 1 (Ml (Dl (v m) (rest m)))
  exact (hard_start m k r N hr hN).trans (cast h4 rfl rfl rfl (by rw [Nat.add_comm 1 (v (m+1))]; rfl))

/-- **A hard round with first block `v (m+3) - 2`**: one level up. -/
theorem hard_b2 (m a : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 3 ≤ N) (h : a + 2 = v (m+3)) :
    let N2 := N + a + r.sum
    let r3 := r ++ [N+1] ++ [N2+1]
    let N3 := N2 + (a - v (m+1) - 1) + (r ++ [N+1]).sum
    let N' := 2*N3 + 1 + r3.sum
    RP (X m (v m + 1) (a :: r) N) (X (m+1) 1 ((a+1) :: r3 ++ [N']) (N' + ((a+1) :: r3).sum)) := by
  intro N2 r3 N3 N'
  have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
  have e2 : v (m+3) = v (m+2) + v (m+1) + 2 := rfl
  have hr3 : ∀ x ∈ r3, 1 ≤ x := by
    intro x hx; simp [r3] at hx; rcases hx with h | h | h; exact hr x h; omega; omega
  have h1 := hard_trips m (a - v (m+1) - 2) r N hr hN
  simp only [show v (m+1) + 2 + (a - v (m+1) - 2) = a by omega, show a - v (m+1) - 2 + 1 = a - v (m+1) - 1 by omega] at h1
  rw [W, ite_eq_right (by omega), ite_eq_left (by omega), P_add, show v (m+1) + 1 + (a - v (m+1) - 1 + 1) = a + 1 by omega] at h1
  have h2 := up_pass m 1 (trip_S (trip_P (a+1) (trip_V r3 N3 hr3 (by omega))))
  have h3 := finish (m+1) 0 ((a+1) :: r3) N'
    (by intro x hx; rw [List.mem_cons] at hx; rcases hx with h | h; omega; exact hr3 x h) (by omega)
  exact h1.trans (h2.toR.trans h3)

/-- **A hard round with first block `v (m+1) - 1`.** -/
theorem hard_low (m a : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 3 ≤ N) (ha : 1 ≤ a)
    (h : a + 1 = v (m+1)) :
    let r2 := r ++ [N+1]
    let N' := 2*(N + a + r.sum) + 1 + r2.sum
    RP (X m (v m + 1) (a :: r) N) (X m (v m + 2) ((a+1) :: r2 ++ [N']) (N' + (v m + 1) + ((a+1) :: r2).sum)) := by
  intro r2 N'
  have hr2 : ∀ x ∈ r2, 1 ≤ x := by intro x hx; simp [r2] at hx; rcases hx with h | h; exact hr x h; omega
  have h1 := used m a r N hr ha hN
  have h2 := zigST a 1 0 0 (Dl 1 (rest (m+1))) (S (Yt r2 (N + a + r.sum)))
  have h3 := zig (trip_P (1+a) (trip_S (trip_P (0+a) (trip_TS r2 (N + a + r.sum) hr2 (by omega))))) (rest (m+1))
  rw [P_add, P_add, show 1+(1+a) = a+2 by omega, Nat.zero_add] at h3
  have h4 := pass' m (a+2) (v m + 2) (by have := v_le m; omega)
    (by have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
        omega) (trip_S (trip_P (a+1) (trip_V r2 (N + a + r.sum) hr2 (by omega))))
  have h5 := finish m (v m + 1) ((a+1) :: r2) N'
    (by intro x hx; rw [List.mem_cons] at hx; rcases hx with h | h; omega; exact hr2 x h) (by omega)
  have e : Dl (v (m+1)) (rest (m+1)) = Dl a (Dl 1 (rest (m+1))) := by rw [← h]; exact rep_add ..
  rw [Nat.zero_add] at h2
  exact (castP h1 rfl rfl e rfl).trans (h2.trans (h3.trans (h4.trans h5)))

/-- the second pass and conversion of a hard round whose first block is at least `b = v (m+3)`: `a = b + 1 + z` -/
theorem hard_far (m z : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 3 ≤ N) :
    let b := v (m+3)
    let a := b + 1 + z
    let N2 := N + a + r.sum
    let r3 := r ++ [N+1] ++ [N2+1]
    let N3 := N2 + (a - v (m+1) - 1) + (r ++ [N+1]).sum
    let N4 := N3 + (z+1) + r3.sum
    RP (X m (v m + 1) (a :: r) N)
      (LT (Ml (Dl (v (m+1)) (rest (m+1)))) (P 1 (S (P b (W (z+1) (r3 ++ [N3+1]) N4 b))))) := by
  intro b a N2 r3 N3 N4
  have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
  have e2 : v (m+3) = v (m+2) + v (m+1) + 2 := rfl
  have hr3 : ∀ x ∈ r3, 1 ≤ x := by
    intro x hx; simp [r3] at hx; rcases hx with h | h | h; exact hr x h; omega; omega
  have h1 := hard_trips m (a - v (m+1) - 2) r N hr hN
  simp only [show v (m+1) + 2 + (a - v (m+1) - 2) = a by omega, show a - v (m+1) - 2 + 1 = a - v (m+1) - 1 by omega] at h1
  obtain ⟨c, hc⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [W, ite_eq_left (by omega), P_add, show v (m+1) + 1 + (v (m+1) + v m + 2) = c by omega,
    show a - v (m+1) - 1 - (v (m+1) + v m + 2) = z + 1 + 1 by omega] at h1
  have h2 := up_pass m 1 (trip_S (trip_P c (trip_T (z+1) (S (Yt r3 N3)))))
  rw [P_add] at h2
  have h4 := s11R 0 (Dl (v (m+1)) (rest (m+1))) (S (P (c+1) (T (P (z+1) (S (Yt r3 N3))))))
  have h5 := conv1 0 (cons f (Ml (Dl (v (m+1)) (rest (m+1))))) (P (c+1) (T (P (z+1) (S (Yt r3 N3))))) (P_one _ _)
  have h6 := convT (trip_P (z+1) (trip_S (trip_Y r3 N3))) c (El 1 (cons f (cons f (Ml (Dl (v (m+1)) (rest (m+1)))))))
  have h7 := s11R z (Dl c (Ew (Dl 1 (Ml (Dl (v (m+1)) (rest (m+1))))))) (S (Yt r3 (N3+1)))
  have h8 := conv ((z+1) :: r3) (N3+1) (cons f (Ml (Dl c (Ew (Dl 1 (Ml (Dl (v (m+1)) (rest (m+1)))))))))
    (by intro x hx; simp only [List.mem_cons] at hx; rcases hx with h | h; omega; exact hr3 x h) (by omega)
  rw [show N3+1-1+((z+1) :: r3).sum = N4 by rw [List.sum_cons]; omega] at h8
  have h9 := mark (Dl c (Ew (Dl 1 (Ml (Dl (v (m+1)) (rest (m+1))))))) (P (z+1) (S (Yt (r3 ++ [N3+1]) N4)))
  have hr4 : ∀ x ∈ r3 ++ [N3+1], 1 ≤ x := by
    intro x hx; rw [List.mem_append] at hx; rcases hx with h | h; exact hr3 x h; simp at h; omega
  have h10 := zigs2 _ (trip_W (z+1) (r3 ++ [N3+1]) N4 hr4 (by omega)) c 0 1 (Ml (Dl (v (m+1)) (rest (m+1))))
  refine h1.trans (h2.toR.trans ((cast h4 (by nf) rfl rfl rfl).trans (h5.trans (h6.trans
    ((cast h7 (by nf) rfl rfl rfl).trans (h8.trans ((cast (X_of_PT _ _) (by nf) rfl rfl rfl).trans (h9.toR.trans
      (cast h10 rfl rfl rfl ?_)))))))))
  rw [hc, Nat.add_comm 1 c]

/-- **A hard round whose first block `a` is between `v (m+3) + 1` and `2 v (m+3) - 2`.** -/
theorem hard_upper (m z : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 3 ≤ N) (h : z + 3 ≤ v (m+3)) :
    let a := v (m+3) + 1 + z
    let N2 := N + a + r.sum
    let r3 := r ++ [N+1] ++ [N2+1]
    let N3 := N2 + (a - v (m+1) - 1) + (r ++ [N+1]).sum
    let N4 := N3 + (z+1) + r3.sum
    RP (X m (v m + 1) (a :: r) N)
      (X (m+1) 1 ((a+1) :: (r3 ++ [N3+1])) (2*N4 + 1 + (r3 ++ [N3+1]).sum + (v (m+3) - z - 3))) := by
  intro a N2 r3 N3 N4
  refine (hard_far m z r N hr hN).trans ?_
  rw [W, ite_eq_right (by omega), ite_eq_right (by omega), P_add, show v (m+3) + (z+1+1) = a + 1 by omega,
    show v (m+3) - (z+1) - 2 = v (m+3) - z - 3 by omega]
  exact R.rfl' _

theorem RP.halts {c d : Config} (h : RP c d) (hd : Halts H97509.trans d) : Halts H97509.trans c := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨k, c', h1, h2⟩ := hd
  exact ⟨n+1+k, c', steps_seq H97509.trans hn h1, h2⟩

theorem R.halts {c d : Config} (h : R c d) (hd : Halts H97509.trans d) : Halts H97509.trans c := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨k, c', h1, h2⟩ := hd
  exact ⟨n+k, c', steps_seq H97509.trans hn h1, h2⟩

/-- a trip that meets the marker in a block that is being used up halts -/
theorem trip_halts (k : Nat) (Y L : Tape) :
    Halts H97509.trans ⟨app [f,f,f] L, T (app [f,t,f,f] (P (k+1) (T (one Y)))), .A⟩ :=
  (cast (of (g_VT k L Y)) (by nf) (by nf) rfl rfl).halts (halts_F _ _)

theorem trips_halt (i k : Nat) (Y : Tape) : ∀ L,
    Halts H97509.trans ⟨app [f,f,f] L, P i (T (app [f,t,f,f] (P (k+1) (T (one Y))))), .A⟩ := by
  induction i with
  | zero => exact fun L => trip_halts k Y L
  | succ i ih =>
    intro L
    exact (cast (of (g_P_in L (P i (T (app [f,t,f,f] (P (k+1) (T (one Y)))))))) (by nf) (by nf) (by nf) rfl :
      R _ ⟨app [f,f,f] (app [f,t,f,t,t] L), _, .A⟩).halts (ih _)

theorem trip_TS1 (Y : Tape) : Trip (T (S (P 1 Y))) (P 1 (T (app [f,t,f,f] Y))) :=
  ⟨⟨app [f,t,f,f] (T (app [f,t,f,f] Y)), by nf⟩, fun L => cast (of (g_TS L Y)) (by nf) (by nf) rfl (by nf)⟩

/-- the last three trips of a halting run -/
theorem halts_end (n c : Nat) (Y L : Tape) :
    Halts H97509.trans (LT (Dl (n+3) L) (P 1 (T (P 1 (S (P 1 (P (c+1) (T (one Y))))))))) := by
  have e1 (X : Tape) : P 1 (P 1 (P 1 X)) = P 3 X := by rw [P_add, P_add]
  have e2 (X : Tape) : P 1 (P 3 (P 1 X)) = P 5 X := by rw [P_add, P_add]
  have h3 := zig (trip_P 1 (trip_T 0 (S (P 1 (P (c+1) (T (one Y))))))) (Dl (n+2) L)
  have h4 := zig (trip_P 3 (trip_TS1 (P (c+1) (T (one Y))))) (Dl (n+1) L)
  rw [e1, show ∀ X, P 0 X = X from fun _ => rfl] at h3
  rw [e2] at h4
  have hD (k : Nat) : Dl (k+1) L = Dl 1 (Dl k L) := by nf
  rw [hD (n+2)]
  refine h3.halts ?_
  rw [hD (n+1)]
  refine h4.halts ?_
  rw [hD n]
  have h5 : R (LT (Dl 1 (Dl n L)) (P 5 (T (app [f,t,f,f] (P (c+1) (T (one Y)))))))
      ⟨app [f,f,f] (app [f,t,f,t,t,t,f,f,f] (Dl n L)), P 5 (T (app [f,t,f,f] (P (c+1) (T (one Y))))), .A⟩ :=
    cast (of (g_zig_in (Dl n L) _)) (by nf) (by nf) (by nf) rfl
  exact h5.halts (trips_halt 5 c Y _)

/-- **A hard round whose first block is at least `2 v (m+3)` halts** (level `m` at least 1). -/
theorem hard_halts (m z : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 3 ≤ N) :
    Halts H97509.trans (X (m+1) (v (m+1) + 1) ((2 * v (m+4) + z) :: r) N) := by
  have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
  have e2 : v (m+3) = v (m+2) + v (m+1) + 2 := rfl
  have e3 : v (m+4) = v (m+3) + v (m+2) + 2 := rfl
  have e4 : 1 ≤ v (m+1) := by
    cases m with
    | zero => decide
    | succ m => have : v (m+2) = v (m+1) + v m + 2 := rfl
                show 1 ≤ v (m+2); omega
  have h1 := hard_far (m+1) (v (m+4) - 1 + z) r N hr hN
  simp only [show v (m+1+3) + 1 + (v (m+4) - 1 + z) = 2 * v (m+4) + z by show v (m+4) + 1 + _ = _; omega] at h1
  generalize r ++ [N+1] ++ [N + (2 * v (m+4) + z) + r.sum + 1] = r3 at h1
  generalize N + (2 * v (m+4) + z) + r.sum + (2 * v (m+4) + z - v (m+1+1) - 1) + (r ++ [N+1]).sum = N3 at h1
  generalize r3 ++ [N3+1] = r4 at h1
  generalize N3 + (v (m+4) - 1 + z + 1) + r3.sum = N4 at h1
  change RP _ (LT (Ml (Dl (v (m+2)) (rest (m+2)))) (P 1 (S (P (v (m+4)) (W (v (m+4) - 1 + z + 1) r4 N4 (v (m+4))))))) at h1
  rw [W, ite_eq_left (by omega), P_add, show v (m+4) - 1 + z + 1 - v (m+4) = z by omega,
    show v (m+4) + v (m+4) = 1 + (2 * v (m+4) - 2 + 1) by omega, ← P_add 1] at h1
  obtain ⟨Y, hY⟩ : ∃ Y, P z (S (Yt r4 N4)) = one Y := by
    cases z with
    | zero => exact ⟨_, rfl⟩
    | succ z => exact P_one _ _
  rw [hY] at h1
  generalize 2 * v (m+4) - 2 = c at h1
  obtain ⟨q, hq⟩ : ∃ q, v (m+2) = 1 + (1 + (1 + q)) := ⟨v (m+2) - 3, by omega⟩
  have hD (n : Nat) (L : Tape) : Dl (1+n) L = Dl 1 (Dl n L) := rep_add ..
  obtain ⟨q, hq⟩ : ∃ q, v (m+2) = q + 3 := ⟨v (m+2) - 3, by omega⟩
  have h2 := mark (Dl (v (m+2)) (rest (m+2))) (P 1 (S (P 1 (P (c+1) (T (one Y))))))
  have h3 := halts_end q c Y (rest (m+2))
  rw [← hq] at h3
  exact h1.halts (h2.halts h3)

end H97509
