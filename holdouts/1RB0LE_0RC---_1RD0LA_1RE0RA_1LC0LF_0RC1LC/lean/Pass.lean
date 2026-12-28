import TableRunProof

/-! # A whole pass over the regular stretch, from its groups of eight bounces (`pass_reach`) -/

namespace H36703

open TM

/-! ## A pass over the whole regular stretch -/

theorem vals_ones (W : List Nat) : vals (W.map (·, 1)) = W := by
  induction W with
  | nil => rfl
  | cons v W ih => simp only [List.map_cons, vals, ih]; rfl

/-- What stands left of a run that has a value 2 on its left: `1 1`, and this. -/
def below (k : Nat) (r : Wall) : Wall := pushAlt false 1 (flipOnes k r)

theorem below_spec (k : Nat) (r : Wall) : flip1 1 (pairs k (den r)) = block 1 (block 1 (den (below k r))) := by
  rw [below, pushAlt_spec, run_spec, ← pairs_flip]; rfl

theorem altT_snoc (b : Bool) (k : Nat) (T : Tape) : altT b (k + 1) T = altT b k (block (tok (if k % 2 = 1 then b else !b)) T) :=
  altT_add b k 0 T

theorem flip_two (X : Tape) : flip1 1 X = block 1 (block 1 (block 1 (block 5 X))) := rfl
theorem flip_three (X : Tape) : flip1 2 X = block 1 (block 1 (block 1 (block 1 (block 1 (block 5 X))))) := rfl
theorem den_single (r : Wall) : den (.alt false 0 :: r) = block 1 (den r) := rfl
theorem den_alt (b : Bool) (n : Nat) (r : Wall) : den (.alt b n :: r) = altT b n (den r) := rfl

/-- The tape in front of the head at a group: a run of b and a run of c, flipped, with a 3 between them and a 2 on the right. -/
theorem group_tape (i j : Nat) (r : Wall) :
    flip1 1 (pairs (i + 5) (flip1 2 (pairs (j + 2) (block 1 (block 1 (den r)))))) =
      den (.alt false 0 :: .alt false 0 :: .alt false (2 * i + 12) :: .alt false 0 :: .alt false 0 :: .alt false 0 ::
        .alt false (2 * j + 6) :: .alt false 0 :: r) := by
  have a : ∀ (m n : Nat) (U : Tape), n = 2 * m + 2 → block 1 (block 5 (pairs m (block 1 U))) = altT false n U := by
    intro m n U h; subst h; exact (altT_pairs' m U).symm
  simp only [den_alt, show ∀ U, altT false 0 U = block 1 U from fun _ => rfl]
  rw [← a (j + 2) (2 * j + 6) _ (by omega), ← a (i + 5) (2 * i + 12) _ (by omega), flip_two, flip_three]

/-- One group as a statement about tapes. -/
theorem group_reach (r : Wall) (i j k : Nat) (W : List Nat) :
    ReachGe trans
      (atEnd (wall (flip1 1 (pairs (i + 5) (flip1 2 (pairs (j + 2) (block 1 (block 1 (den r))))))) 0 (List.replicate (k + 4) 0 ++ W)))
      (atEnd (wall (block 1 (block 1 (den r))) 0
        (List.replicate (j + 1) 0 ++ 1 :: (List.replicate (i + 2) 0 ++ 2 :: (List.replicate (k + 2) 0 ++ (W ++ List.replicate 8 0))))))
      (8 * wt (List.replicate (k + 4) 0 ++ W) + 92 * i + 1272) := by
  obtain ⟨d, e, -, r⟩ := bounces_spec 9 16 _ 0 _ _ ⟨by rfl, by
    simp only [right, farVals, vals, vals_ones, List.append_nil, List.replicate_zero]; exact Nat.le_refl _⟩
    (group r i j k 0 (wt (List.replicate (k + 4) 0 ++ W)) (W.map (·, 1)) none)
  rw [Nat.zero_add] at e
  subst e
  have e1 := group_tape i j ‹Wall›
  simp only [conf, right, farVals, vals, vals_ones, List.append_nil, List.replicate_zero, ← e1] at r
  simpa [den_single, List.append_assoc, List.replicate_succ] using r

theorem wt_zeros' (j : Nat) (V : List Nat) : wt (List.replicate j 0 ++ V) = 46 * j + wt V := by rw [wt_append, wt_zeros]

theorem runVals_par (e : Nat) (L : List Nat) : runVals (e + 2) L = runVals e L := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [runVals, ih, after]; rw [show (L.length + (e + 2)) % 2 = (L.length + e) % 2 by omega]

/-- Below two runs stands `1 1` again. -/
theorem below_runs (r : Wall) : ∀ rs : List Nat, rs.length % 2 = 0 →
    ∃ r' : Wall, flipV (runVals 1 rs.reverse) (block 1 (block 1 (den r))) = block 1 (block 1 (den r'))
  | [], _ => ⟨r, rfl⟩
  | k :: rs, h => by
    refine ⟨below k (flipRuns 2 rs.reverse (.alt false 0 :: .alt false 0 :: r)), ?_⟩
    rw [← below_spec, flipRuns_spec, List.reverse_cons, runVals_append, flipV_append, pairs_flip]
    simp only [runVals, flipV_append]
    rfl

/-- The wall in front of the head, with its two last runs. -/
theorem last_runs (b c : Nat) (A : List Nat) (Y : Tape) :
    flipV (runVals 1 (A ++ [b, c])) Y = flip1 1 (pairs c (flip1 2 (pairs b (flipV (runVals 1 A) Y)))) := by
  rw [runVals_append, flipV_append, show 1 + [b, c].length = 1 + 2 from rfl, runVals_par, pairs_flip, pairs_flip]
  simp only [runVals, flipV_append, flipV, show after ([].length + 1) = 1 from rfl, show after ([c].length + 1) = 2 by simp [after]]

/-- The values after two runs have been passed, as the values of the shorter runs. -/
theorem fin_vals (A : List Nat) (b c k z n : Nat) (W : List Nat) :
    List.replicate 2 0 ++ (runVals 0 ((A ++ [b + 5, c + 5]).map (· - 3)) ++ (List.replicate (k + 2) 0 ++ (W ++ List.replicate (z + n) 0))) =
      List.replicate 2 0 ++ (runVals 0 (A.map (· - 3)) ++ (List.replicate (b + 2) 0 ++
        ((1 :: (List.replicate (c + 2) 0 ++ 2 :: (List.replicate (k + 2) 0 ++ (W ++ List.replicate z 0)))) ++ List.replicate n 0))) := by
  rw [List.map_append, runVals_append, show 0 + ([b + 5, c + 5].map (· - 3)).length = 0 + 2 from rfl, runVals_par]
  simp [runVals, after]

/-- **The groups of a pass**, one after another.  `rs` are the runs from right to left. -/
theorem groups (r : Wall) (n : Nat) (rs : List Nat) (hn : rs.length = 2 * n) (h5 : ∀ x ∈ rs, 5 ≤ x) (k : Nat) (W : List Nat) :
    ∃ t, 8 * n * wt (List.replicate (k + 4) 0 ++ W) + 184 * Queue.wsum rs.reverse ≤ t + 184 * Queue.sum rs.reverse ∧
      8 * n * wt (List.replicate (k + 4) 0 ++ W) ≤ t ∧
      ReachGe trans
        (atEnd (wall (flipV (runVals 1 rs.reverse) (block 1 (block 1 (den r)))) 0 (List.replicate (k + 4) 0 ++ W)))
        (atEnd (wall (block 1 (block 1 (den r))) 0
          (List.replicate 2 0 ++ (runVals 0 (rs.reverse.map (· - 3)) ++ (List.replicate (k + 2) 0 ++ (W ++ List.replicate (8 * n) 0)))))) t := by
  induction n generalizing rs k W with
  | zero =>
    have : rs = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    refine ⟨0, by simp [Queue.sum, Queue.wsum], by simp, ?_⟩
    have e : List.replicate 2 0 ++ (runVals 0 (([] : List Nat).reverse.map (· - 3)) ++ (List.replicate (k + 2) 0 ++ (W ++ List.replicate (8 * 0) 0))) =
        List.replicate (k + 4) 0 ++ W := by
      show List.replicate 2 0 ++ (List.replicate (k + 2) 0 ++ (W ++ [])) = _
      rw [List.append_nil, ← List.append_assoc, List.replicate_append_replicate, Nat.add_comm 2]
    rw [e]; exact ReachGe.refl trans _
  | succ n ih =>
    match rs, hn with
    | c :: b :: rs, hn =>
      have hc := h5 c (by simp)
      have hb := h5 b (by simp)
      obtain ⟨i, rfl⟩ : ∃ i, c = i + 5 := ⟨c - 5, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, b = m + 5 := ⟨b - 5, by omega⟩
      simp only [List.length_cons] at hn
      obtain ⟨t, ht, ht', hr⟩ := ih rs (by omega) (fun x hx => h5 x (by simp [hx])) m
        (1 :: (List.replicate (i + 2) 0 ++ 2 :: (List.replicate (k + 2) 0 ++ (W ++ List.replicate 8 0))))
      obtain ⟨r', hr'⟩ := below_runs r rs (by omega)
      have g := group_reach r' i (m + 3) k W
      have tape := last_runs (m + 3 + 2) (i + 5) rs.reverse (block 1 (block 1 (den r)))
      rw [hr'] at tape
      have rev : ((i + 5) :: (m + 5) :: rs).reverse = rs.reverse ++ [m + 3 + 2, i + 5] := by simp
      rw [← tape, ← hr', ← rev] at g
      have h := ReachGe.trans trans g hr
      have fin := fin_vals rs.reverse m i k 8 (8 * n) W
      rw [← fin, show rs.reverse ++ [m + 5, i + 5] = ((i + 5) :: (m + 5) :: rs).reverse from rev.symm,
        show 8 + 8 * n = 8 * (n + 1) by omega] at h
      refine ⟨_, ?_, ?_, h⟩
      rotate_left
      · simp only [wt_append, wt_zeros, wt] at ht' ⊢
        have := Nat.mul_le_mul_left (8 * n) (show 46 * (k + 4) + wt W ≤ 46 * (m + 4) + (42 * 1 + 46 + (46 * (i + 2) + (42 * 2 + 46 + (46 * (k + 2) + (wt W + 46 * 8))))) by omega)
        rw [show 8 * (n + 1) = 8 * n + 8 from rfl, Nat.add_mul]; omega
      rw [rev]
      rw [Queue.sum_append, Queue.wsum_append]
      simp only [wt_append, wt_zeros, wt, Queue.sum, Queue.wsum, List.length_reverse] at ht ⊢
      rw [show rs.length = 2 * n by omega]
      generalize Queue.sum rs.reverse = S at *
      generalize Queue.wsum rs.reverse = Z at *
      generalize wt W = w at *
      have e1 : 8 * n * (46 * (m + 4) + (42 * 1 + 46 + (46 * (i + 2) + (42 * 2 + 46 + (46 * (k + 2) + (w + 46 * 8)))))) =
          8 * n * (46 * (k + 4) + w) + 8 * n * (46 * (m + i) + 770) := by
        rw [← Nat.mul_add]; exact congrArg (8 * n * ·) (by omega)
      have e2 : 8 * n * (46 * (m + i) + 770) = 368 * (n * (m + i)) + 6160 * n := by
        rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm n]; omega
      have e3 : 2 * n * (m + 3 + 2 + (i + 5 + 0)) = 2 * (n * (m + i)) + 20 * n := by
        rw [show m + 3 + 2 + (i + 5 + 0) = (m + i) + 10 by omega, Nat.mul_add, Nat.mul_assoc]; omega
      have e4 : 8 * (n + 1) * (46 * (k + 4) + w) = 8 * n * (46 * (k + 4) + w) + 8 * (46 * (k + 4) + w) := by
        rw [Nat.mul_succ, Nat.add_mul]
      omega

/-- The tape in front of the head at the start of a pass. -/
theorem first_tape (i j : Nat) (r : Wall) :
    altT true (2 * i + 10) (flip1 2 (pairs (j + 2) (block 1 (block 1 (den r))))) =
      den (.alt true (2 * i + 11) :: .alt false 0 :: .alt false 0 :: .alt false 0 :: .alt false (2 * j + 6) :: .alt false 0 :: r) := by
  have a : ∀ (m n : Nat) (U : Tape), n = 2 * m + 2 → block 1 (block 5 (pairs m (block 1 U))) = altT false n U := by
    intro m n U h; subst h; exact (altT_pairs' m U).symm
  simp only [den_alt, show ∀ U, altT false 0 U = block 1 U from fun _ => rfl]
  rw [← a (j + 2) (2 * j + 6) _ (by omega), flip_three, show 2 * i + 11 = (2 * i + 10) + 1 from rfl, altT_snoc true (2 * i + 10), ite_eq_right (by omega)]
  rfl

/-- The first group of a pass as a statement about tapes. -/
theorem first_reach (r : Wall) (i j k : Nat) (W : List Nat) :
    ReachGe trans
      (atEnd (wall (altT true (2 * i + 10) (flip1 2 (pairs (j + 2) (block 1 (block 1 (den r)))))) 0 (List.replicate (k + 4) 0 ++ W)))
      (atEnd (wall (block 1 (block 1 (den r))) 0
        (List.replicate (j + 1) 0 ++ 1 :: (List.replicate (i + 2) 0 ++ 2 :: (List.replicate (k + 2) 0 ++ (W ++ List.replicate 7 0))))))
      (7 * wt (List.replicate (k + 4) 0 ++ W) + 92 * i + 950) := by
  obtain ⟨d, e, -, r⟩ := bounces_spec 9 14 _ 0 _ _ ⟨by rfl, by
    simp only [right, farVals, vals, vals_ones, List.append_nil, List.replicate_zero]; exact Nat.le_refl _⟩
    (group_first r i j k 0 (wt (List.replicate (k + 4) 0 ++ W)) (W.map (·, 1)) none)
  rw [Nat.zero_add] at e
  subst e
  have e1 := first_tape i j ‹Wall›
  simp only [conf, right, farVals, vals, vals_ones, List.append_nil, List.replicate_zero, ← e1] at r
  simpa [den_single, List.append_assoc, List.replicate_succ] using r

/-- **A whole pass**, over an odd number of runs and the run at the right end: 4 bounces for each run. -/
theorem pass_reach (r : Wall) (n : Nat) (L : List Nat) (hn : L.length = 2 * n + 1) (h5 : ∀ x ∈ L, 5 ≤ x) (i k : Nat) (W : List Nat) :
    ∃ t, 4 * (2 * n + 2) * wt (List.replicate (k + 4) 0 ++ W) + 184 * Queue.wsum (L ++ [i + 5]) ≤
        t + 184 * Queue.sum (L ++ [i + 5]) + wt (List.replicate (k + 4) 0 ++ W) ∧
      4 * (2 * n + 2) * wt (List.replicate (k + 4) 0 ++ W) ≤ t + wt (List.replicate (k + 4) 0 ++ W) ∧
      ReachGe trans
        (atEnd (wall (altT true (2 * i + 10) (flipV (runVals 0 L) (block 1 (block 1 (den r))))) 0 (List.replicate (k + 4) 0 ++ W)))
        (atEnd (wall (block 1 (block 1 (den r))) 0
          (List.replicate 2 0 ++ (runVals 0 ((L ++ [i + 5]).map (· - 3)) ++ (List.replicate (k + 2) 0 ++ (W ++ List.replicate (4 * (2 * n + 2) - 1) 0)))))) t := by
  obtain ⟨A, b, rfl⟩ : ∃ A b, L = A ++ [b] :=
    ⟨L.dropLast, L.getLast (by intro h; rw [h] at hn; simp at hn), (List.dropLast_concat_getLast _).symm⟩
  have hb := h5 b (by simp)
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 5 := ⟨b - 5, by omega⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hn
  obtain ⟨t, ht, ht', hr⟩ := groups r n A.reverse (by simp; omega) (fun x hx => h5 x (by simp at hx; simp [hx])) m
    (1 :: (List.replicate (i + 2) 0 ++ 2 :: (List.replicate (k + 2) 0 ++ (W ++ List.replicate 7 0))))
  rw [List.reverse_reverse] at ht hr
  obtain ⟨r', hr'⟩ := below_runs r A.reverse (by simp; omega)
  rw [List.reverse_reverse] at hr'
  have g := first_reach r' i (m + 3) k W
  have tape : flipV (runVals 0 (A ++ [m + 5])) (block 1 (block 1 (den r))) = flip1 2 (pairs (m + 3 + 2) (block 1 (block 1 (den r')))) := by
    rw [← hr', runVals_append, flipV_append, pairs_flip]
    simp only [runVals, flipV_append, flipV]
    rfl
  rw [← tape, ← hr'] at g
  rw [List.append_assoc, List.singleton_append, show 4 * (2 * n + 2) - 1 = 7 + 8 * n by omega, fin_vals]
  have e4 : ∀ w, 4 * (2 * n + 2) * w = 8 * n * w + 8 * w := by
    intro w; rw [← Nat.add_mul]; exact congrArg (· * w) (by omega)
  refine ⟨_, ?_, ?_, ReachGe.trans trans g hr⟩
  rotate_left
  · simp only [wt_append, wt_zeros, wt] at ht' ⊢
    have := Nat.mul_le_mul_left (8 * n) (show 46 * (k + 4) + wt W ≤ 46 * (m + 4) + (42 * 1 + 46 + (46 * (i + 2) + (42 * 2 + 46 + (46 * (k + 2) + (wt W + 46 * 7))))) by omega)
    rw [e4]; omega
  rw [Queue.sum_append, Queue.wsum_append]
  simp only [wt_append, wt_zeros, wt, Queue.sum, Queue.wsum] at ht ⊢
  rw [show A.length = 2 * n by omega]
  generalize Queue.sum A = S at *
  generalize Queue.wsum A = Z at *
  generalize wt W = w at *
  have e1 : 8 * n * (46 * (m + 4) + (42 * 1 + 46 + (46 * (i + 2) + (42 * 2 + 46 + (46 * (k + 2) + (w + 46 * 7)))))) =
      8 * n * (46 * (k + 4) + w) + 8 * n * (46 * (m + i) + 724) := by
    rw [← Nat.mul_add]; exact congrArg (8 * n * ·) (by omega)
  have e2 : 8 * n * (46 * (m + i) + 724) = 368 * (n * (m + i)) + 5792 * n := by
    rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm n]; omega
  have e3 : 2 * n * (m + 5 + (i + 5 + 0)) = 2 * (n * (m + i)) + 20 * n := by
    rw [show m + 5 + (i + 5 + 0) = (m + i) + 10 by omega, Nat.mul_add, Nat.mul_assoc]; omega
  rw [e4]
  omega

/-- The steps for the values of the runs, for an even number of them. -/
theorem wt_runs : ∀ (n : Nat) (L : List Nat), L.length = 2 * n → wt (runVals 0 L) = 46 * Queue.sum L + 218 * n
  | 0, [], _ => rfl
  | n + 1, a :: b :: L, h => by
    simp only [List.length_cons] at h
    have h1 : L.length % 2 = 0 := by omega
    have h2 : (L.length + 1) % 2 ≠ 0 := by omega
    have ih := wt_runs n L (by omega)
    simp only [runVals, wt_append, wt_zeros, wt, after, List.length_cons, Nat.add_zero, Queue.sum, ih, h1, h2, ite_true, ite_false]
    omega
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h
  | _ + 1, [_], h => by simp at h; omega

theorem trim_spec (f : Nat) (q : Queue) (r : Wall) :
    flipV (runVals 0 (trim f q r).1.runs) (den (trim f q r).2) = flipV (runVals 0 q.runs) (den r) := by
  induction f generalizing q r with
  | zero => rfl
  | succ f ih =>
    unfold trim
    split
    · rfl
    · split
      · rfl
      · rename_i k q' h
        rw [ih, Queue.popL_runs h, flipOne_spec, run_spec, runVals, flipV_append, flipV, Queue.size_runs]
        rfl

end H36703
