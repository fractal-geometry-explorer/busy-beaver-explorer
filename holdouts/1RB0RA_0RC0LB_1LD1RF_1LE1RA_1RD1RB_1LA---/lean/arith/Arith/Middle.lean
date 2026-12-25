import Arith.Read

/-! # Reading blocks nobody knows

From a state whose queue is known only by the ratios of neighbours (`Rat`), the machine halts or uses up the next block, or the
next two together (`read1`).  The new level and the parity of the new counter are known. -/

namespace H97509

/-- what is needed about the exact sizes, and the states from which the machine halts -/
structure Rules (Dead : Nums → Prop) : Prop where
  back : ∀ {s t}, Rounds s t → Dead t → Dead s
  fatal : ∀ {s}, Fatal s → Dead s
  r2 : ∀ m a n r N, a = v (m+4) → a ≤ n → Dead ⟨m+1, v (m+1) + 1, a :: n :: r, N⟩
  r3 : ∀ m a n r N, a = v (m+2) + 1 → n + 2 ≤ v (m+3) →
    ∃ w N', Rounds ⟨m+1, v (m+1) + 1, a :: n :: r, N⟩ ⟨m+1, v (m+1) + 2, a :: (n+1) :: (r ++ w), N'⟩
  r4 : ∀ m a n r N, a = v (m+2) + 1 → v (m+3) + 2 ≤ n → n + 3 ≤ v (m+5) →
    ∃ w N', Rounds ⟨m+1, v (m+1) + 1, a :: n :: r, N⟩ ⟨m+2, 1, a :: (n+1) :: (r ++ w), N'⟩
  r5 : ∀ m a n r N, a = v (m+2) + 1 → v (m+5) ≤ n + 1 → Dead ⟨m+1, v (m+1) + 1, a :: n :: r, N⟩

/-- rounds that use up `l`; one parity is kept -/
def Mid (m x : Nat) (l : List Nat) (m' x' : Nat) (l' : List Nat) : Prop :=
  (m + x + v (m+1) + l.sum) % 2 = (m' + x' + v (m'+1) + l'.sum) % 2 ∧
    ∀ z N, ∃ w N', Rounds ⟨m, x, l ++ z, N⟩ ⟨m', x', l' ++ (z ++ w), N'⟩

theorem Go.mid {u : Bool} {m x m' x' : Nat} {l l' : List Nat} (h : Go u m x l m' x' l') : Mid m x l m' x' l' :=
  ⟨by obtain ⟨e, us, _, n, ⟨a, b, _⟩, _⟩ := h; omega, h.rounds⟩

theorem Mid.trans {m x m' x' m'' x'' : Nat} {l l' l'' : List Nat} (h : Mid m x l m' x' l') (k : Mid m' x' l' m'' x'' l'') :
    Mid m x l m'' x'' l'' := by
  refine ⟨h.1.trans k.1, fun z N => ?_⟩
  obtain ⟨w, N', r⟩ := h.2 z N
  obtain ⟨w', N'', r'⟩ := k.2 (z ++ w) N'
  exact ⟨w ++ w', N'', r.trans (by simpa using r')⟩

theorem Mid.app {m x m' x' : Nat} {l l' : List Nat} (h : Mid m x l m' x' l') (y : List Nat) : Mid m x (l ++ y) m' x' (l' ++ y) := by
  refine ⟨by have := h.1; simp only [List.sum_append]; omega, fun z N => ?_⟩
  obtain ⟨w, N', r⟩ := h.2 (y ++ z) N
  exact ⟨w, N', by simpa using r⟩

/-- the machine halts, whatever stands behind `l` -/
def DeadAt (Dead : Nums → Prop) (m x : Nat) (l : List Nat) : Prop := ∀ z N, Dead ⟨m, x, l ++ z, N⟩

variable {Dead : Nums → Prop}

theorem Mid.dead (H : Rules Dead) {m x m' x' : Nat} {l l' : List Nat} (h : Mid m x l m' x' l') (k : DeadAt Dead m' x' l') :
    DeadAt Dead m x l := fun z N => by
  obtain ⟨w, N', r⟩ := h.2 z N
  exact H.back r (k _ _)

/-- neighbours, up to a few units: `a`, `b` are blocks with small additions -/
def Nb (a b : Nat) : Prop := ∃ a0 b0 i j, a = a0 + i ∧ b = b0 + j ∧ i ≤ 8 ∧ j ≤ 8 ∧ Rat a0 b0

/-- a merged block: it has no exact size at its level or the next one -/
def Merged (M C : Nat) : Prop := ∀ i, i ≤ 3 → ∀ k, k ≤ 1 → (¬ Bad (M+k) (C+i) ∨ 2 * v (M+k+3) ≤ C+i)

/-- sizes of the levels in one unit -/
theorem v_big {m : Nat} (h : 40 ≤ m) : 100000000 ≤ v m := Nat.le_trans (by decide) (v_mono h)

theorem levels (m : Nat) (h : 40 ≤ m) : 100000000 ≤ v m ∧ 161803 * v m ≤ 100000 * v (m+1) ∧ 100000 * v (m+1) ≤ 161804 * v m + 200000 := by
  refine ⟨v_big h, ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = 40 + n := ⟨m - 40, by omega⟩
  suffices h : 161803 * v (40+n) + 0 ≤ 100000 * v (40+n+1) ∧ 100000 * v (40+n+1) ≤ 161804 * v (40+n) + 200000 ∧
      161803 * v (40+n+1) ≤ 100000 * v (40+n+2) ∧ 100000 * v (40+n+2) ≤ 161804 * v (40+n+1) + 200000 from ⟨h.1, h.2.1⟩
  clear h
  induction n with
  | zero => decide
  | succ n ih =>
    have e : v (40+(n+1)+2) = v (40+n+2) + v (40+n+1) + 2 := v_two (40+n+1)
    have e' : v (40+n+2) = v (40+n+1) + v (40+n) + 2 := v_two (40+n)
    have e1 : v (40+(n+1)+1) = v (40+n+2) := rfl
    have e2 : v (40+(n+1)) = v (40+n+1) := rfl
    rw [e, e1, e2]
    omega

/-- the ratios again, in numbers for `omega` -/
theorem Nb.cases {a b : Nat} (h : Nb a b) (ha : 100000000 ≤ a) :
    (98 * (2 * a) ≤ 100 * b ∧ 100 * b ≤ 102 * (2 * a)) ∨ (98 * (6 * a) ≤ 100 * b ∧ 100 * b ≤ 102 * (6 * a)) ∨
    (98 * (4 * a) ≤ 100 * (3 * b) ∧ 100 * (3 * b) ≤ 102 * (4 * a)) ∨ (98 * (14 * a) ≤ 100 * b ∧ 100 * b ≤ 102 * (14 * a)) ∨
    (98 * (8 * a) ≤ 100 * (7 * b) ∧ 100 * (7 * b) ≤ 102 * (8 * a)) ∨ (98 * (4 * a) ≤ 100 * b ∧ 100 * b ≤ 102 * (4 * a)) := by
  obtain ⟨a0, b0, i, j, rfl, rfl, hi, hj, h | h | h | h | h | h⟩ := h <;> unfold Near at h
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; left; omega
  · right; right; right; right; left; omega
  · right; right; right; right; right; omega

theorem Mid.up {m x : Nat} (l : List Nat) (h : v m + 2 ≤ x) {x' : Nat} (e : x' + v m + 1 = x) : Mid m x l (m+1) x' l := by
  obtain rfl : x' = x - v m - 1 := by omega
  exact (Go.up (u := true) l h).mid

theorem merged_of {M a b C : Nat} (hM : 40 ≤ M) (h : Nb a b) (h1 : a + b ≤ C) (h2 : C ≤ a + b + 2) (ha : a = v (M+2) ∨ a + 1 = v (M+4)) :
    Merged (M+2) C := by
  obtain ⟨l1, l2, l3⟩ := levels (M+2) (by omega)
  have e4 : v (M+4) = v (M+3) + v (M+2) + 2 := rfl
  have e5 : v (M+5) = v (M+4) + v (M+3) + 2 := rfl
  have e6 : v (M+6) = v (M+5) + v (M+4) + 2 := rfl
  have e7 : v (M+7) = v (M+6) + v (M+5) + 2 := rfl
  have hb := h.cases (by omega)
  intro i hi k hk
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> unfold Bad <;> simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega

/-- **One hard round in general**: `x = v M + 1` in front of the blocks `a`, `b`.  The machine halts, or the level goes up by one
and `x` is 1 or 3, with the blocks still there or merged. -/
theorem zstep (H : Rules Dead) {M a b : Nat} (hM : 40 ≤ M) (h : Nb a b) (hb : 1 ≤ b) (hne : a + 1 ≠ 2 * v (M+4)) :
    DeadAt Dead (M+1) (v (M+1) + 1) [a, b] ∨
    (∃ x' i j, (x' = 1 ∨ x' = 3) ∧ i ≤ 1 ∧ j ≤ 1 ∧ Mid (M+1) (v (M+1) + 1) [a, b] (M+2) x' [a+i, b+j]) ∨
    ∃ C, a + b ≤ C ∧ C ≤ a + b + 2 ∧ Merged (M+2) C ∧ Mid (M+1) (v (M+1) + 1) [a, b] (M+2) 1 [C] := by
  by_cases hB : ¬ Bad (M+1) a
  · refine .inr (.inl ⟨_, 1, 0, ?_, by omega, by omega, (Go.zero (u := true) M a [b] hB (by simp)).mid⟩)
    split
    · exact .inr rfl
    · exact .inl rfl
  rw [not_not] at hB
  obtain ⟨l1, l2, l3⟩ := levels (M+2) (by omega)
  have l0 := v_big (m := M) (by omega)
  have e2 := v_two M
  have e3 : v (M+3) = v (M+2) + v (M+1) + 2 := rfl
  have e4 : v (M+4) = v (M+3) + v (M+2) + 2 := rfl
  have e5 : v (M+5) = v (M+4) + v (M+3) + 2 := rfl
  have f2 : v (M+1+1) = v (M+2) := rfl
  have f3 : v (M+1+2) = v (M+3) := rfl
  have f5 : v (M+2+1) = v (M+3) := rfl
  have f4 : v (M+1+3) = v (M+4) := rfl
  unfold Bad at hB
  rw [f2, f4] at hB
  have ha : 100000000 ≤ a := by omega
  have hr := h.cases ha
  rcases hB with c | c | c | c | c
  · -- merge
    refine .inr (.inr ⟨a + 1 + b, by omega, by omega, merged_of hM h (by omega) (by omega) (.inl c), ?_⟩)
    have k : Mid (M+1) (v (M+1) + 1) [a, b] (M+1) (v (M+1) + 2) [a + 1 + b] := by
      refine ⟨by simp; omega, fun z N => ?_⟩
      have := Rounds.one (.inr (.merge (M+1) (b-1) (b :: z) (z ++ [N+1]) N (by simp; omega)))
      rw [f2, ← c, show b - 1 + 1 = b by omega] at this
      exact ⟨_, _, by simpa using this⟩
    exact k.trans (.up _ (by omega) (by omega))
  · by_cases c1 : b + 2 ≤ v (M+3)
    · refine .inr (.inl ⟨1, 0, 1, .inl rfl, by omega, by omega, ?_⟩)
      have k : Mid (M+1) (v (M+1) + 1) [a, b] (M+1) (v (M+1) + 2) [a, b+1] := by
        refine ⟨by simp; omega, fun z N => ?_⟩
        obtain ⟨w, N', r⟩ := H.r3 M a b z N c c1
        exact ⟨w, N', by simpa using r⟩
      exact k.trans (.up _ (by omega) (by omega))
    by_cases c2 : v (M+5) ≤ b + 1
    · exact .inl fun z N => by simpa using H.r5 M a b z N c c2
    · refine .inr (.inl ⟨1, 0, 1, .inl rfl, by omega, by omega, ?_⟩)
      refine ⟨by simp [f2]; omega, fun z N => ?_⟩
      obtain ⟨w, N', r⟩ := H.r4 M a b z N c (by omega) (by omega)
      exact ⟨w, N', by simpa using r⟩
  · -- merge at the top
    refine .inr (.inr ⟨a + 1 + b, by omega, by omega, merged_of hM h (by omega) (by omega) (.inr c), ?_⟩)
    refine ⟨by simp; omega, fun z N => ?_⟩
    have := Rounds.one (.inr (.mergeTop (M+1) a (b-1) (b :: z) (z ++ [N+1] ++ [N2 a (b :: z) N + 1]) N c (by simp [r3]; omega)))
    rw [show b - 1 + 1 = b by omega] at this
    exact ⟨_, _, by simpa using this⟩
  · exact .inl fun z N => by simpa using H.r2 M a b z N c (by omega)
  · exact .inl fun z N => H.fatal ⟨M, a, b :: z, N, by simp, by omega⟩

/-- at `x = v l` the block is used up, otherwise `x` comes to `v l + 1` -/
theorem Mid.climb {M x a : Nat} (y : List Nat) (hx : 1 ≤ x) (hx' : x ≤ v (M+2) + 1) :
    (x % 2 = pv (M+2) ∧ Mid (M+2) x (a :: y) (M+3) (a+1) y) ∨ (x % 2 ≠ pv (M+2) ∧ Mid (M+2) x (a :: y) (M+2) (v (M+2) + 1) (a :: y)) := by
  rw [pv_eq]
  by_cases h0 : x = v (M+2) + 1
  · subst h0; exact .inr ⟨by omega, (Go.refl true _ _ _).mid⟩
  have g := Go.climb (u := true) (m := M) (a :: y) hx (by omega)
  by_cases h : x % 2 = v (M+2) % 2
  · rw [ite_eq_left h] at g
    exact .inl ⟨h, (g.trans (.eat (M+1) a y)).mid⟩
  · rw [ite_eq_right h] at g
    exact .inr ⟨h, g.mid⟩

/-- how many times 1 is added to a block that is met at level `l` with parity `p` -/
def zc (l p : Nat) : Nat := if p = pv l then 0 else if pv (l+1) = 1 then 1 else 2

theorem zc_succ {l p : Nat} (h : p ≠ pv l) : zc l p = 1 + zc (l+1) 1 := by
  have h1 : ∀ l, pv l = 0 ∨ pv l = 1 := fun l => by unfold pv; split <;> simp
  have h2 : pv l = 1 ∨ pv (l+1) = 1 := by unfold pv; split <;> split <;> omega
  have h3 : pv (l+1) = 1 ∨ pv (l+1+1) = 1 := by unfold pv; split <;> split <;> omega
  unfold zc
  rw [ite_eq_right h]
  rcases h1 (l+1) with e | e
  · have e' : pv (l+1+1) = 1 := by omega
    simp [e, e']
  · simp [e]

theorem zc_le (l p : Nat) : zc l p ≤ 2 := by unfold zc; repeat' split
                                             all_goals omega

theorem pv_next {l : Nat} (h : 1 ≠ pv l) : pv (l+1) = 1 := by unfold pv at *; split at h <;> split <;> omega

/-- the outcomes when the blocks `a`, `b` are in front -/
def Out (Dead : Nums → Prop) (l x a b z k : Nat) : Prop :=
  DeadAt Dead l x [a, b] ∨ (∃ c j, 1 ≤ c ∧ c ≤ k ∧ j ≤ k ∧ Mid l x [a, b] (l+1+z) (a+c) [b+j]) ∨
    ∃ c, 1 ≤ c ∧ c ≤ 3 * k - 1 ∧ Mid l x [a, b] (l+1+z) (a+b+c) []

theorem merged_read (H : Rules Dead) {M C x : Nat} (hx : x = 1 ∨ x = 3) (h : Merged (M+2) C) :
    DeadAt Dead (M+2) x [C] ∨ ∃ c, 1 ≤ c ∧ c ≤ 3 ∧ Mid (M+2) x [C] (M+3+zc (M+2) 1) (C+c) [] := by
  have hv : ∀ M, 3 ≤ v (M+2) := fun M => v_mono (show 2 ≤ M+2 by omega)
  have hx1 : x % 2 = 1 := by omega
  rcases Mid.climb (a := C) [] (by omega) (by have := hv M; omega : x ≤ v (M+2) + 1) with ⟨p, g⟩ | ⟨p, g⟩
  · exact .inr ⟨1, by omega, by omega, by rw [zc, ite_eq_left (by omega)]; exact g⟩
  rw [hx1] at p
  have p' := pv_next p
  rcases h 0 (by omega) 0 (by omega) with nb | f
  · have g2 := g.trans (Go.zero (u := true) (M+1) C [] nb (by simp)).mid
    obtain ⟨x', hx', e⟩ : ∃ x', (x' = 1 ∨ x' = 3) ∧ (if v (M+1+2) < C then 3 else 1) = x' := by
      split
      · exact ⟨3, .inr rfl, rfl⟩
      · exact ⟨1, .inl rfl, rfl⟩
    rw [e] at g2
    rcases Mid.climb (M := M+1) (a := C+1) [] (by omega) (by have := hv (M+1); omega : x' ≤ v (M+1+2) + 1) with ⟨q, k⟩ | ⟨q, k⟩
    · refine .inr ⟨2, by omega, by omega, ?_⟩
      rw [zc_succ p, zc, ite_eq_left p'.symm]
      exact g2.trans k
    · exact absurd (by rw [show M+1+2 = M+2+1 by omega, p']; omega) q
  · exact .inl (g.dead H fun z N => H.fatal ⟨M+1, C, z, N, by simp, f⟩)

theorem Nb.add {a b i j : Nat} (h : ∃ a0 b0 i0 j0, a = a0 + i0 ∧ b = b0 + j0 ∧ i0 + i ≤ 8 ∧ j0 + j ≤ 8 ∧ Rat a0 b0) : Nb (a+i) (b+j) := by
  obtain ⟨a0, b0, i0, j0, rfl, rfl, h1, h2, r⟩ := h
  exact ⟨a0, b0, i0+i, j0+j, by omega, by omega, h1, h2, r⟩

/-- the same from `x = 1` or `3`: at most one more hard round -/
theorem read0 (H : Rules Dead) {M a b x : Nat} (hM : 40 ≤ M) (hx : x = 1 ∨ x = 3) (h : Nb a b) (hb : 1 ≤ b) (hne : a + 1 ≠ 2 * v (M+5)) :
    Out Dead (M+2) x a b (zc (M+2) 1) 2 := by
  have hv : ∀ M, 3 ≤ v (M+2) := fun M => v_mono (show 2 ≤ M+2 by omega)
  have hx1 : x % 2 = 1 := by omega
  rcases Mid.climb (a := a) [b] (by omega) (by have := hv M; omega : x ≤ v (M+2) + 1) with ⟨p, g⟩ | ⟨p, g⟩
  · exact .inr (.inl ⟨1, 0, by omega, by omega, by omega, by rw [zc, ite_eq_left (by omega)]; exact g⟩)
  rw [hx1] at p
  have p' := pv_next p
  rcases zstep H (M := M+1) (by omega) h hb hne with d | ⟨x', i, j, hx', hi, hj, g'⟩ | ⟨C, h1, h2, h3, g'⟩
  · exact .inl (g.dead H d)
  · rcases Mid.climb (M := M+1) (a := a+i) [b+j] (by omega) (by have := hv (M+1); omega : x' ≤ v (M+1+2) + 1) with ⟨q, k⟩ | ⟨q, k⟩
    · refine .inr (.inl ⟨i+1, j, by omega, by omega, by omega, ?_⟩)
      rw [zc_succ p, zc, ite_eq_left p'.symm]
      exact (g.trans g').trans k
    · exact absurd (by rw [show M+1+2 = M+2+1 by omega, p']; omega) q
  · rcases merged_read H (M := M+1) (.inl rfl) h3 with d | ⟨c, c1, c3, k⟩
    · exact .inl ((g.trans g').dead H d)
    · refine .inr (.inr ⟨C - (a+b) + c, by omega, by omega, ?_⟩)
      have := (g.trans g').trans k
      rwa [show C + c = a + b + (C - (a+b) + c) by omega, show M+1+3+zc (M+1+2) 1 = M+2+1+zc (M+2) 1 by rw [zc_succ p, show M+2+1 = M+1+2 from rfl]; omega] at this

/-- **One block, or two merged ones**: from `x` below the level -/
theorem read1 (H : Rules Dead) {M a b x : Nat} (hM : 40 ≤ M) (hx : 1 ≤ x) (hx' : x ≤ v (M+2) + 1)
    (h : ∃ a0 b0 i0 j0, a = a0 + i0 ∧ b = b0 + j0 ∧ i0 ≤ 7 ∧ j0 ≤ 7 ∧ Rat a0 b0) (hb : 1 ≤ b)
    (hne : ∀ k i, M + 5 ≤ k → i ≤ 3 → a + i + 1 ≠ 2 * v k) :
    Out Dead (M+2) x a b (zc (M+2) (x%2)) 3 := by
  rcases Mid.climb (a := a) [b] hx hx' with ⟨p, g⟩ | ⟨p, g⟩
  · exact .inr (.inl ⟨1, 0, by omega, by omega, by omega, by rw [zc, ite_eq_left p]; exact g⟩)
  have h0 : Nb a b := by
    obtain ⟨a0, b0, i0, j0, h1, h2, h3, h4, r⟩ := h; exact ⟨a0, b0, i0, j0, h1, h2, by omega, by omega, r⟩
  have hz : M+2+1+zc (M+2) (x%2) = M+3+1+zc (M+3) 1 := by rw [zc_succ p, show M+2+1 = M+3 from rfl]; omega
  unfold Out
  rw [hz]
  rcases zstep H (M := M+1) (by omega) h0 hb (hne (M+5) 0 (le_refl _) (by omega)) with d | ⟨x', i, j, hx', hi, hj, g'⟩ | ⟨C, h1, h2, h3, g'⟩
  · exact .inl (g.dead H d)
  · have h' : Nb (a+i) (b+j) := by
      obtain ⟨a0, b0, i0, j0, h1, h2, h3, h4, r⟩ := h; exact .add ⟨a0, b0, i0, j0, h1, h2, by omega, by omega, r⟩
    have gg := g.trans g'
    rcases read0 H (M := M+1) (by omega) hx' h' (by omega) (hne (M+6) i (by omega) (by omega)) with d | ⟨c, j', c1, c2, hj', k⟩ | ⟨c, c1, c2, k⟩
    · exact .inl (gg.dead H d)
    · refine .inr (.inl ⟨i+c, j+j', by omega, by omega, by omega, ?_⟩)
      rw [← Nat.add_assoc, ← Nat.add_assoc]; exact gg.trans k
    · refine .inr (.inr ⟨i+j+c, by omega, by omega, ?_⟩)
      rw [show a+b+(i+j+c) = a+i+(b+j)+c by omega]; exact gg.trans k
  · rcases merged_read H (M := M+1) (.inl rfl) h3 with d | ⟨c, c1, c3, k⟩
    · exact .inl ((g.trans g').dead H d)
    · refine .inr (.inr ⟨C - (a+b) + c, by omega, by omega, ?_⟩)
      rw [show a+b+(C-(a+b)+c) = C + c by omega]; exact (g.trans g').trans k

#print axioms read1

end H97509
