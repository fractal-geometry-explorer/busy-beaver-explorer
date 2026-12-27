import Hard
import MergeRules

/-!
# The hard round whose first block is exactly `v (m+1)`

The first block is used up together with the next one: they merge into one block, and the last block grows by one for
each word moved.
-/

namespace H97509
open TM

attribute [local irreducible] cons

/-- `(11010)^j` and `(10110)^k` as left words -/
abbrev Kl (j : Nat) (L : Tape) : Tape := rep j [f,t,f,t,t] L
abbrev Hl (k : Nat) (L : Tape) : Tape := rep k [f,t,t,f,t] L

/-- the left side while the words of the first block move over -/
abbrev A0 (j : Nat) (L : Tape) : Tape := Kl j (app [t,f] L)
abbrev A1 (j : Nat) (L : Tape) : Tape := Kl j (app [f,t,f,t,t,t,f] L)
abbrev A2 (j : Nat) (L : Tape) : Tape := Kl j (app [f,t,f,f,f,t,f,t,t,t,f] L)
abbrev A3 (k j : Nat) (L : Tape) : Tape := Kl j (cons t (Hl k (app [f,t,t,t,f] L)))

abbrev BC (L X : Tape) : Config := ⟨L, app [t,f,f] X, .B⟩

theorem mc1 {X X' : Tape} (h : Trip X X') (j : Nat) (L : Tape) : R (BC (A0 (j+1) (El 1 L)) X) (BC (A1 (j+1) L) X') :=
  (cast (of (m_c1 j L X)) (by nf) (by nf) (by nf) rfl).trans (h.2 _)

theorem mc {X X' : Tape} (h : Trip X X') (j : Nat) (L : Tape) : R (BC (A1 (j+1) (El 1 L)) X) (BC (A1 (j+2) L) X') :=
  (cast (of (m_c j L X)) (by nf) (by nf) (by nf) rfl).trans (h.2 _)

theorem mg3 {X X' : Tape} (h : Trip X X') (j : Nat) (L : Tape) :
    R (BC (A1 (j+1) (cons f (app [f,t,f] (El 1 L)))) X) (BC (A2 (j+2) L) X') :=
  (cast (of (m_g3 j L X)) (by nf) (by nf) (by nf) rfl).trans (h.2 _)

theorem mp1 {X X' : Tape} (h : Trip X X') (j : Nat) (L : Tape) : R (BC (A2 (j+1) (El 1 L)) X) (BC (A3 2 (j+1) L) X') :=
  (cast (of (m_p1 j L X)) (by nf) (by nf) (by nf) rfl).trans (h.2 _)

theorem mpk {X X' : Tape} (h : Trip X X') (k j : Nat) (L : Tape) :
    R (BC (A3 (k+2) (j+1) (El 1 L)) X) (BC (A3 (k+3) (j+1) L) X') :=
  (cast (of (m_pk j k L X)) (by nf) (by nf) (by nf) rfl).trans (h.2 _)

theorem mcs (Y : Nat → Tape) (hY : ∀ k, Trip (Y k) (Y (k+1))) :
    ∀ (n j i : Nat) (L : Tape), R (BC (A1 (j+1) (El n L)) (Y i)) (BC (A1 (j+1+n) L) (Y (i+n)))
  | 0, j, i, L => R.rfl' _
  | n + 1, j, i, L => by
    have h1 := mc (hY i) j (El n L)
    have h2 := mcs Y hY n (j+1) (i+1) L
    rw [show j+1+1+n = j+1+(n+1) by omega, show i+1+n = i+(n+1) by omega] at h2
    exact (cast h1 (by nf) rfl rfl rfl).trans h2

theorem mpks (Y : Nat → Tape) (hY : ∀ k, Trip (Y k) (Y (k+1))) :
    ∀ (n k j i : Nat) (L : Tape), R (BC (A3 (k+2) (j+1) (El n L)) (Y i)) (BC (A3 (k+2+n) (j+1) L) (Y (i+n)))
  | 0, k, j, i, L => R.rfl' _
  | n + 1, k, j, i, L => by
    have h1 := mpk (hY i) k j (El n L)
    have h2 := mpks Y hY n (k+1) j (i+1) L
    rw [show k+1+2+n = k+2+(n+1) by omega, show i+1+n = i+(n+1) by omega] at h2
    exact (cast h1 (by nf) rfl rfl rfl).trans h2

/-- **A hard round whose first block is `v (m+1)`**: it merges with the next block. -/
theorem hard_merge (m : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 3 ≤ N) (n : Nat) (r' : List Nat)
    (h2 : r ++ [N+1] = (n+1) :: r') :
    RP (X m (v m + 1) (v (m+1) :: r) N)
      (X m (v m + 2) ((v (m+1) + 1 + (n+1)) :: r') (N + v (m+1) + r.sum + v (m+1) + v m + 4)) := by
  have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
  have hw : 1 ≤ v (m+1) := by
    cases m with
    | zero => decide
    | succ m => have : v (m+2) = v (m+1) + v m + 2 := rfl
                show 1 ≤ v (m+2); omega
  have hr2 : ∀ x ∈ r ++ [N+1], 1 ≤ x := by intro x hx; simp at hx; rcases hx with h | h; exact hr x h; omega
  have hr' : ∀ x ∈ r', 1 ≤ x := fun x hx => hr2 x (by rw [h2]; simp [hx])
  generalize hw' : v (m+1) = w at *
  generalize hN2 : N + w + r.sum = N2
  have h1 := used m w r N hr hw hN
  rw [hw', hN2] at h1
  have hz := zigST w 1 0 0 (rest (m+1)) (S (Yt (r ++ [N+1]) N2))
  have hp := pass' m (1+w) (v m + 2) (by have := v_le m; omega) (by omega)
    (trip_S (trip_P w (trip_TS (r ++ [N+1]) N2 hr2 (by omega))))
  rw [h2] at h1 hz hp
  have hV : V ((n+1) :: r') N2 = T (app [f,t,f,f] (P n (S (Yt r' N2)))) := by simp only [V, Nat.add_sub_cancel]
  rw [hV] at hp
  have hs := s11R (v m + 1) (Dl (v m) (rest m)) (S (P w (P 1 (T (app [f,t,f,f] (P n (S (Yt r' N2))))))))
  have hc := conv1 (v m + 1) (cons f (Ml (Dl (v m) (rest m)))) (P w (P 1 (T (app [f,t,f,f] (P n (S (Yt r' N2)))))))
    (by rw [P_add]; exact P_one _ _)
  have hg := m_g1 w n (cons f (app [f,t,f] (El (v m + 1 + 1) (cons f (cons f (Ml (Dl (v m) (rest m)))))))) (S (Yt r' N2))
  let Y : Nat → Tape := fun k => S (Yt r' (N2 + k))
  have hY : ∀ k, Trip (Y k) (Y (k+1)) := trips_Y r' N2
  have ht0 := (hY 0).2 (A0 (n+1) (El (w+1) (cons f (app [f,t,f] (El (v m + 1 + 1) (cons f (cons f (Ml (Dl (v m) (rest m))))))))))
  have hm1 := mc1 (hY 1) n (El w (cons f (app [f,t,f] (El (v m + 1 + 1) (cons f (cons f (Ml (Dl (v m) (rest m)))))))))
  have hms := mcs Y hY w n 2 (cons f (app [f,t,f] (El (v m + 1 + 1) (cons f (cons f (Ml (Dl (v m) (rest m))))))))
  have hg3 := mg3 (hY (2+w)) (n+w) (El (v m + 1) (cons f (cons f (Ml (Dl (v m) (rest m))))))
  have hp1 := mp1 (hY (2+w+1)) (n+w+1) (El (v m) (cons f (cons f (Ml (Dl (v m) (rest m))))))
  have hpk := mpks Y hY (v m) 0 (n+w+1) (2+w+1+1) (cons f (cons f (Ml (Dl (v m) (rest m)))))
  have he := m_end (n+w+1) (v m) (Dl (v m) (rest m)) (Y (2+w+1+1+v m))
  refine h1.trans ((cast hz rfl (by simp only [Nat.zero_add, rep_zero]) rfl rfl).trans ((cast hp rfl (by simp only [Nat.zero_add, rep_zero]) rfl rfl).trans ((cast hs (by nf) rfl rfl rfl).trans (hc.trans ?_))))
  refine (cast (of hg) rfl (by nf) (by nf) rfl).trans ((cast ht0 rfl rfl rfl rfl).trans ?_)
  refine (cast hm1 (by nf) (by nf) rfl rfl).trans (hms.trans ((cast hg3 (by rw [show n+1+w = n+w+1 by omega]; nf) rfl rfl rfl).trans ?_))
  refine (cast hp1 (by nf) rfl rfl rfl).trans ((cast hpk rfl rfl rfl rfl).trans ?_)
  refine cast (of he) (by rw [show 0+2+v m = v m + 2 by omega, show n+w+1+1 = n+w+1+1 from rfl]; nf) (by nf) (by nf) ?_
  simp only [X, Yt, Y, LT]
  rw [show w + 1 + (n + 1) = n+w+1+1 by omega, show N2 + w + v m + 4 = N2 + (2+w+1+1+v m) by omega]
  nf

/-- **A hard round whose first block is `v (m+3) - 1`**: it merges with the next block, one level up. -/
theorem hard_merge_top (m a : Nat) (r : List Nat) (N : Nat) (hr : ∀ a ∈ r, 1 ≤ a) (hN : 3 ≤ N) (h : a + 1 = v (m+3))
    (n : Nat) (r' : List Nat) (h3 : r3 a r N = (n+1) :: r') :
    RP (X m (v m + 1) (a :: r) N) (X (m+1) 1 ((a + 1 + (n+1)) :: r') (N3 m a r N + a + 3)) := by
  have e1 : v (m+2) = v (m+1) + v m + 2 := rfl
  have e2 : v (m+3) = v (m+2) + v (m+1) + 2 := rfl
  have hr3 : ∀ x ∈ r3 a r N, 1 ≤ x := by
    intro x hx; simp [r3] at hx; rcases hx with h | h | h; exact hr x h; omega; omega
  have hr' : ∀ x ∈ r', 1 ≤ x := fun x hx => hr3 x (by rw [h3]; simp [hx])
  have h1 := hard_trips m (a - v (m+1) - 2) r N hr hN
  simp only [show v (m+1) + 2 + (a - v (m+1) - 2) = a by omega, show a - v (m+1) - 2 + 1 = a - v (m+1) - 1 by omega] at h1
  rw [W, ite_eq_left (by omega), show a - v (m+1) - 1 - (v (m+1) + v m + 2) = 0 by omega, P_add,
    show v (m+1) + 1 + (v (m+1) + v m + 2) = a by omega] at h1
  change RP _ (LT _ (P (v m + 2) (S (P a (T (P 0 (S (Yt (r3 a r N) (N3 m a r N))))))))) at h1
  rw [h3] at h1
  have h2 := up_pass m 1 (trip_S (trip_P a (trip_TS ((n+1) :: r') (N3 m a r N) (by rw [← h3]; exact hr3) (by simp only [N3, N2]; omega))))
  have hV : V ((n+1) :: r') (N3 m a r N) = T (app [f,t,f,f] (P n (S (Yt r' (N3 m a r N))))) := by
    simp only [V, Nat.add_sub_cancel]
  rw [hV] at h2
  have hs := s11R 0 (Dl (v (m+1)) (rest (m+1))) (S (P a (P 1 (T (app [f,t,f,f] (P n (S (Yt r' (N3 m a r N)))))))))
  have hc := conv1 0 (cons f (Ml (Dl (v (m+1)) (rest (m+1))))) (P a (P 1 (T (app [f,t,f,f] (P n (S (Yt r' (N3 m a r N))))))))
    (by rw [P_add]; exact P_one _ _)
  have hg := m_g1 a n (cons f (app [f,t,f] (El 1 (cons f (cons f (Ml (Dl (v (m+1)) (rest (m+1))))))))) (S (Yt r' (N3 m a r N)))
  let Y : Nat → Tape := fun k => S (Yt r' (N3 m a r N + k))
  have hY : ∀ k, Trip (Y k) (Y (k+1)) := trips_Y r' (N3 m a r N)
  have ht0 := (hY 0).2 (A0 (n+1) (El (a+1) (cons f (app [f,t,f] (El 1 (cons f (cons f (Ml (Dl (v (m+1)) (rest (m+1)))))))))))
  have hm1 := mc1 (hY 1) n (El a (cons f (app [f,t,f] (El 1 (cons f (cons f (Ml (Dl (v (m+1)) (rest (m+1))))))))))
  have hms := mcs Y hY a n 2 (cons f (app [f,t,f] (El 1 (cons f (cons f (Ml (Dl (v (m+1)) (rest (m+1)))))))))
  have hg3 := mg3 (hY (2+a)) (n+a) (cons f (cons f (Ml (Dl (v (m+1)) (rest (m+1))))))
  have he := m_end2 (n+a+1) (Dl (v (m+1)) (rest (m+1))) (Y (2+a+1))
  refine h1.trans (h2.toR.trans ((cast hs (by nf) rfl rfl rfl).trans (hc.trans ?_)))
  refine (cast (of hg) rfl (by nf) (by nf) rfl).trans ((cast ht0 rfl rfl rfl rfl).trans ?_)
  refine (cast hm1 (by nf) (by nf) rfl rfl).trans (hms.trans ((cast hg3 (by rw [show n+1+a = n+a+1 by omega]; try nf) rfl rfl rfl).trans ?_))
  refine cast (of he) (by nf) (by nf) (by nf) ?_
  simp only [X, Yt, Y, LT]
  rw [show a + 1 + (n + 1) = n+a+1+1 by omega, show N3 m a r N + a + 3 = N3 m a r N + (2+a+1) by omega]
  nf

#print axioms H97509.hard_merge
#print axioms H97509.hard_merge_top

end H97509
