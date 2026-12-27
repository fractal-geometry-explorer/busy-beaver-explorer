import ShortTable

/-!
# The phases when the far block is short

`short`: the far end has no words left behind its last separator; at most 4 passes put plain words there again, and the
rows say what else is there.  `far_short`: so a list counts passes over the words behind its last separator and then over
those in front of it.  `phase_short`: the endings (`phase`) for such lists.
-/

namespace H39050.Endings

open TM Lists Fast Phases

variable {X : Nat → List Nat} {M : Nat}

def sepL (d : Bool) : List Nat := if d then [4, 4] else [4]

/-- **The far block without words.** K ≥ 6 words, a separator 4 or 4 4, two empty blocks and N ≥ 72 ones: the next n ≤ 4 passes. -/
theorem short (d b : Bool) {N K : Nat} (hN : 72 ≤ N) (hK : 6 ≤ K) (hX : Far X M) (hM : N / 12 + 14 ≤ M) :
    ∃ e ∈ shorts, ∃ j k, K ≤ k + 6 ∧ e.n ≤ 4 ∧ plain e.p = true ∧ e.a + e.b * j ≤ N / 12 + 14 ∧
      Path e.n (w K ++ (sepL d ++ 0 :: 0 :: N :: (barL b ++ X 0))) (den j k 0 (X (e.a + e.b * j)) e.p) := by
  have h := short_rows d b ((N - 18) % 12) (by omega)
  cases he : shorts[(if d then 24 else 0) + (if b then 12 else 0) + (N - 18) % 12]? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    have hmem := List.mem_of_getElem? he
    obtain ⟨h0, hh, h⟩ := List.any_eq_true.1 h
    obtain ⟨q, hq, h⟩ := List.any_eq_true.1 h
    simp only [beq_iff_eq, List.mem_range] at h hh hq
    have hg := short_table e hmem
    simp only [Row.good, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := hg
    have hc : e.a + e.b * ((N - 18) / 12 - q) ≤ N / 12 + 14 := by
      have : e.b * ((N - 18) / 12 - q) ≤ 1 * ((N - 18) / 12 - q) := Nat.mul_le_mul_right _ g5
      omega
    refine ⟨e, hmem, (N - 18) / 12 - q, K - h0, by omega, g3, g2, hc, ?_⟩
    have := (chain_sound (j := (N - 18) / 12 - q) (k := K - h0) hX e.n g1 g6).2 (Nat.le_trans hc hM)
    have ed : den ((N - 18) / 12 - q) (K - h0) 0 (X 0) e.s = w K ++ (sepL d ++ 0 :: 0 :: N :: (barL b ++ X 0)) := by
      have e1 : ∀ j k, den j k 0 (X 0) (bar b) = barL b ++ X 0 := by intro j k; cases b <;> rfl
      rw [h, den_ns]
      simp only [den, It.den]
      rw [den_append]
      simp only [den, It.den, e1, List.cons_append, List.nil_append]
      rw [show 6 * (2 * ((N - 18) / 12 - q) + 3) + (12 * q + (N - 18) % 12) = N by omega, show K = K - h0 + h0 by omega,
        ← w_app, show K - h0 + h0 - h0 = K - h0 by omega]
      cases d <;> rfl
    rwa [Nat.zero_mul, Nat.zero_add, ed] at this

/-- **Lists with a separator at the far end keep counting.** C words behind the last separator, m + 1 words in front of it,
N ≥ 72 ones behind: the C passes of `far_lev`, the n ≤ 4 passes of `short`, and T more; e says what stands there after C + n. -/
theorem far_short (s : List (Nat × Nat)) (d b : Bool) {N m C T : Nat} (hN : 72 ≤ N + 5 * C) (hm : T + 5 ≤ m) (hX : Far X M)
    (hM : (N + 5 * C) / 12 + 14 + T ≤ M) :
    ∃ e ∈ shorts, ∃ j k, ∃ Y : Nat → List Nat, e.n ≤ 4 ∧ e.a + e.b * j ≤ (N + 5 * C) / 12 + 14 ∧ Far Y (C + e.n + T) ∧
      (∀ i ≤ C, Y i = lev ((if d then 1 else 0, m) :: s) (C - i) ((N + 5 * i) :: (barL b ++ X 0))) ∧
      (Y (C + e.n) = fw s (den j k 0 (X (e.a + e.b * j)) e.p)) := by
  obtain ⟨e, he, j, k, hk, hn, hp, hc, h⟩ := short d b hN (K := m + 1) (by omega) hX (by omega)
  obtain ⟨Z, hZ⟩ := plain_path (j := j) (k := k) hX hp (T := T) (c := e.a + e.b * j) (by omega) (by omega)
  obtain ⟨Y1, a0, a1, a2⟩ := (h.map (f := fw s) fun h => h.over s).far
  obtain ⟨Y2, b0, b1, b2⟩ := (hZ.map (f := fw s) fun h => h.over s).far
  have f1 := far_lev ((if d then 1 else 0, m) :: s) C (N :: (barL b ++ X 0))
  have g1 := a2.append b2 (a1.trans b0.symm)
  have g2 := f1.append g1 (by
    rw [ite_eq_left (Nat.zero_le _), a0, Nat.sub_self]
    simp only [lev, fw, bump, hd, List.tail_cons, Nat.add_comm (5 * C) N]
    cases d <;> rfl)
  refine ⟨e, he, j, k, _, hn, hc, by rw [Nat.add_assoc]; exact g2, fun i hi => ?_, ?_⟩
  · simp only [ite_eq_left hi, bump, hd, List.tail_cons, Nat.add_comm (5 * i) N]
  · cases hen : e.n with
    | zero =>
      rw [hen] at a1 g2
      simp only [Nat.add_zero, ite_eq_left (Nat.le_refl C)]
      rw [← a1, a0, Nat.sub_self]
      simp only [lev, fw, bump, hd, List.tail_cons, Nat.add_comm (5 * C) N]
      cases d <;> rfl
    | succ n =>
      simp only [ite_eq_right (show ¬ C + (n + 1) ≤ C by omega), Nat.add_sub_cancel_left, Nat.le_refl, ite_true]
      rw [← hen, a1]

/-- **Every ending, also with a short far block.** As `phase`, for N ≥ 72 ones in front of a list with C words behind its last
separator and m + 1 in front of it, when only both together are enough for the passes of the ending. -/
theorem phase_short {f : Front} (hf : f ∈ fronts) (b : Bool) {N K : Nat} (hN : 72 ≤ N) (hK : 4 ≤ K)
    (s : List (Nat × Nat)) (d b' : Bool) {N' m C : Nat} (hN' : 72 ≤ N' + 5 * C) (hC : N / 12 + 19 ≤ C + m) (hm : 5 ≤ m)
    (hX : Far X M) (hM : (N' + 5 * C) / 12 + N / 12 + 28 ≤ M) :
    ∃ e ∈ rows, ∃ e' ∈ shorts, ∃ i j k j' k', ∃ Y : Nat → List Nat, i = e.2.2.1 + e.2.2.2 * j ∧ i ≤ N / 12 + 14 ∧
      Gos (home (f.list K ++ 0 :: 0 :: N :: (barL b ++ lev ((if d then 1 else 0, m) :: s) C (N' :: (barL b' ++ X 0)))))
        (home (den j k 0 (Y i) e.2.1)) ∧
      (∀ i ≤ C, Y i = lev ((if d then 1 else 0, m) :: s) (C - i) ((N' + 5 * i) :: (barL b' ++ X 0))) ∧
      Y (C + e'.n) = fw s (den j' k' 0 (X (e'.a + e'.b * j')) e'.p) ∧ e'.n ≤ 4 ∧ Far Y i := by
  obtain ⟨e', he', j', k', Y, hn, _, hY, h0, h1⟩ :=
    far_short s d b' (N := N') (m := m) (C := C) (T := N / 12 + 14 - C) hN' (by omega) hX (by omega)
  obtain ⟨e, he, j, k, _, hi, h⟩ := phase hf b hN hK hY (by omega)
  rw [h0 0 (Nat.zero_le _)] at h
  exact ⟨e, he, e', he', _, j, k, j', k', Y, rfl, hi, h, h0, h1, hn, fun n h => hY n (by omega)⟩

end H39050.Endings
