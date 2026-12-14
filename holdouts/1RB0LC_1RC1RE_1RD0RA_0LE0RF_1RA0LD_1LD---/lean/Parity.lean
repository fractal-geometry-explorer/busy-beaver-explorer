import MacroRun

/-!
# The parity law of the counter

For a digit list `w` let `par w` say whether the last digit of `w` that is not `1` is a `0` (false if every digit is
`1`).  Every sweep of `next` in the normal phase **flips `par`** (`next_flip`), and it can end with every digit odd
(the only configuration from which a nested run can start) only if `par` held before it.  So after `k` sweeps `par`
has flipped `k` times (`run_par`), and the number of sweeps up to the next all-odd configuration is odd exactly when
`par` holds at the start (`run_overflow`).

This is the arithmetic half of the parity argument for nested runs in the README ("Toward the nested-run lemma"):
an inner sweep changes the digits by the same core rule and then appends a few digits at the right end, and with
those the same law says that no inner counter is all odd in the phases Y and U of a nested run.
-/

namespace H115779

/-- Fold step: a `1` keeps the answer, any other digit decides it. -/
def parStep (acc : Bool) (d : Nat) : Bool := if d = 1 then acc else decide (d = 0)

/-- Is the last digit that is not `1` a `0`? -/
def par (w : List Nat) : Bool := w.foldl parStep false

/-- All digits odd. -/
def allOdd (w : List Nat) : Prop := ∀ d ∈ w, d % 2 = 1

/-- The tail a sweep writes: `0^(2k) 1` for each odd digit `2k+1` passed. -/
def tl (ks : List Nat) : List Nat := ks.flatMap (fun k => List.replicate (2 * k) 0 ++ [1])

theorem stepD_eq : ∀ (ks E : List Nat) (c : Nat), stepD E c ks = E ++ [c + 1] ++ tl ks
  | [], E, c => by simp [stepD, tl]
  | k :: ks, E, c => by
    rw [stepD, stepD_eq ks]
    simp [tl, List.flatMap_cons, List.append_assoc]

theorem rawD_eq (k : Nat) (ks : List Nat) : rawD (k :: ks) = List.replicate (2 * k) 0 ++ [1] ++ tl ks := by
  rw [rawD, stepD_eq]

theorem foldl_zeros (acc : Bool) (n : Nat) : (List.replicate (n + 1) 0).foldl parStep acc = true := by
  induction n generalizing acc with
  | zero => simp [parStep]
  | succ n ih => rw [List.replicate_succ, List.foldl_cons]; exact ih _

theorem foldl_tl (acc : Bool) : ∀ ks : List Nat,
    (tl ks).foldl parStep acc = if ks.all (· = 0) then acc else true
  | [] => by simp [tl]
  | k :: ks => by
    rw [show tl (k :: ks) = (List.replicate (2 * k) 0 ++ [1]) ++ tl ks by simp [tl]]
    rw [List.foldl_append, foldl_tl _ ks, List.foldl_append]
    rcases k with _ | k
    · simp [parStep]
    · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, foldl_zeros]
      simp [parStep]

theorem foldl_odds (acc : Bool) : ∀ ks : List Nat,
    (odds ks).foldl parStep acc = if ks.all (· = 0) then acc else false
  | [] => by simp [odds]
  | k :: ks => by
    rw [odds_cons, List.foldl_cons, foldl_odds _ ks]
    rcases k with _ | k
    · simp [parStep]
    · simp [parStep]

theorem tl_allOdd (ks : List Nat) (h : allOdd (tl ks)) : ks.all (· = 0) = true := by
  simp only [List.all_eq_true, decide_eq_true_eq]
  intro k hk
  rcases k with _ | k
  · rfl
  · exfalso
    have : (0 : Nat) ∈ tl ks := by
      simp only [tl, List.mem_flatMap]
      exact ⟨k + 1, hk, by simp⟩
    have := h 0 this
    omega

theorem allOdd_append {u v : List Nat} (h : allOdd (u ++ v)) : allOdd u ∧ allOdd v :=
  ⟨fun d hd => h d (List.mem_append_left _ hd), fun d hd => h d (List.mem_append_right _ hd)⟩

theorem not_allOdd_zero {u v : List Nat} : ¬ allOdd (u ++ 0 :: v) := fun h => by
  have := h 0 (by simp); omega

/-! ## The core sweeps -/

theorem par_sweep_zero (Y : List Nat) (a : Nat) (ks : List Nat) :
    par (stepD Y (a + 1) ks) = !par (Y ++ [a, 0] ++ odds ks) ∧
      (allOdd (stepD Y (a + 1) ks) → par (Y ++ [a, 0] ++ odds ks) = true) := by
  simp only [par, stepD_eq, List.foldl_append, foldl_tl, foldl_odds]
  constructor
  · by_cases h : ks.all (· = 0) <;> simp [h, parStep, List.foldl_cons]
  · intro ho
    have := tl_allOdd ks (allOdd_append ho).2
    simp [this, parStep]

theorem par_sweep_even (Y : List Nat) (a i : Nat) (ks : List Nat) :
    par (stepD (Y ++ [a + 1] ++ List.replicate (2 * i + 1) 0) 0 ks) = true ∧
      par (Y ++ [a, 2 * i + 2] ++ odds ks) = false ∧
      ¬ allOdd (stepD (Y ++ [a + 1] ++ List.replicate (2 * i + 1) 0) 0 ks) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [par, stepD_eq, List.foldl_append, foldl_tl, foldl_zeros]
    split <;> simp [parStep]
  · simp only [par, List.foldl_append, foldl_odds]
    split <;> simp [parStep]
  · rw [stepD_eq, show List.replicate (2 * i + 1) 0 = 0 :: List.replicate (2 * i) 0 from rfl]
    intro h
    exact not_allOdd_zero (u := Y ++ [a + 1]) (v := List.replicate (2 * i) 0 ++ [0 + 1] ++ tl ks)
      (by simpa [List.append_assoc] using h)

/-! ## Every sweep of `next` -/

/-- The parity law for one sweep `w → w'`. -/
def Flip (w w' : List Nat) : Prop := par w' = !par w ∧ (allOdd w' → par w = true)

theorem par_odds (ks : List Nat) : par (odds ks) = false := by
  simp only [par, foldl_odds]; split <;> rfl

/-- A sweep that writes leading zeros (carries and a stop at an even first digit). -/
theorem flip_zeros (w : List Nat) (hw : par w = false) (m : Nat) (ks : List Nat) :
    Flip w (stepD (List.replicate (m + 1) 0) 0 ks) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [hw]; simp only [par, stepD_eq, List.foldl_append, foldl_tl, foldl_zeros]
    split <;> simp [parStep]
  · exfalso
    rw [stepD_eq, show List.replicate (m + 1) 0 = 0 :: List.replicate m 0 from rfl] at h
    exact not_allOdd_zero (u := []) (v := List.replicate m 0 ++ [0 + 1] ++ tl ks)
      (by simpa [List.append_assoc] using h)

theorem flip_raw_zero (ks : List Nat) : Flip ([0] ++ odds ks) (rawD ks) := by
  cases ks with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons k ks =>
    rw [rawD_eq]
    have hs : par ([0] ++ odds (k :: ks)) = (k :: ks).all (· = 0) := by
      cases hL : (k :: ks).all (· = 0) <;> simp [par, foldl_odds, hL, parStep]
    refine ⟨?_, fun h => ?_⟩
    · rw [hs]; simp only [par, List.foldl_append, foldl_tl]
      rcases k with _ | k
      · cases hL : ks.all (· = 0) <;> simp [parStep, hL]
      · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, foldl_zeros]; simp [parStep]
    · rw [hs]
      have h2 := tl_allOdd ks (allOdd_append h).2
      rcases k with _ | k
      · simpa using h2
      · exfalso
        rw [show List.replicate (2 * (k + 1)) 0 = 0 :: List.replicate (2 * k + 1) 0 from rfl] at h
        exact not_allOdd_zero (u := []) (v := List.replicate (2 * k + 1) 0 ++ [1] ++ tl ks)
          (by simpa [List.append_assoc] using h)

/-- **The parity law.**  Every sweep of the counter in its normal phase flips `par`, and it ends with all digits
odd only if `par` held before it. -/
theorem next_flip (s s' : MS) (n : Nat) (h : next s = some (s', n)) (hp : s.ph = false) : Flip s.ds s'.ds := by
  obtain ⟨r, ds, ph⟩ := s
  subst hp
  simp only [next, Bool.false_eq_true, ite_false] at h
  split at h
  · rename_i ks hs
    have hd := scan_inl ds.reverse [] ks hs
    simp [odds] at hd
    have hds : ds = odds ks := by simpa [odds] using hd
    split at h
    · split at h
      · rename_i k ks'
        simp at h; obtain ⟨h1, h2⟩ := h; subst h1 h2
        show Flip ds _
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega]
        exact flip_zeros ds (by rw [hds]; exact par_odds _) _ _
      · cases h
    · split at h
      · simp at h; obtain ⟨h1, h2⟩ := h; subst h1 h2
        show Flip ds _
        rw [show 2 * ((r - 9) / 6) + 3 = (2 * ((r - 9) / 6) + 2) + 1 by omega]
        exact flip_zeros ds (by rw [hds]; exact par_odds _) _ _
      · cases h
  · rename_i pre b ks hs
    have hd := scan_inr ds.reverse [] pre ks b hs
    simp [odds] at hd
    obtain ⟨hd, hb⟩ := hd
    split at h
    · rename_i hp
      have hp' : pre = [] := by simpa using hp
      subst hp'
      split at h
      · rename_i hb0
        subst hb0
        simp at h; obtain ⟨h1, h2⟩ := h; subst h1 h2
        show Flip ds _
        rw [show ds = [0] ++ odds ks by simpa [odds] using hd]
        exact flip_raw_zero ks
      · rename_i hb0
        simp at h; obtain ⟨h1, h2⟩ := h; subst h1 h2
        show Flip ds _
        rw [show 2 * (b / 2 - 1) + 1 = (2 * (b / 2 - 1)) + 1 by omega]
        apply flip_zeros
        rw [show ds = [b] ++ odds ks by simpa [odds] using hd]
        simp only [par, List.foldl_append, foldl_odds]
        have : parStep false b = false := by simp [parStep]; omega
        simp only [List.foldl_cons, List.foldl_nil, this]; split <;> rfl
    · rename_i a yr hp
      have hp' := rev_split hp
      subst hp'
      split at h
      · rename_i hb0
        subst hb0
        simp at h; obtain ⟨h1, h2⟩ := h; subst h1 h2
        show Flip ds _
        rw [show ds = yr.reverse ++ [a, 0] ++ odds ks by simpa [odds] using hd]
        exact par_sweep_zero yr.reverse a ks
      · rename_i hb0
        simp at h; obtain ⟨h1, h2⟩ := h; subst h1 h2
        show Flip ds _
        rw [show ds = yr.reverse ++ [a, 2 * (b / 2 - 1) + 2] ++ odds ks by
          rw [show 2 * (b / 2 - 1) + 2 = b by omega]; simpa [odds] using hd]
        obtain ⟨h1, h2, h3⟩ := par_sweep_even yr.reverse a (b / 2 - 1) ks
        simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 h2 h3 ⊢
        exact ⟨by rw [h1, h2]; rfl, fun h => absurd h h3⟩

theorem next_ph (s s' : MS) (n : Nat) (h : next s = some (s', n)) : s'.ph = false := by
  obtain ⟨r, ds, ph⟩ := s
  cases ph <;> simp only [next, ite_true, Bool.false_eq_true, ite_false] at h <;> repeat' split at h
  all_goals (simp at h; try (obtain ⟨h1, _⟩ := h; subst h1; rfl))

/-- After `k` sweeps from a normal-phase state, `par` has flipped `k` times. -/
theorem run_par : ∀ (k : Nat) (s : MS) (t : Nat) (s' : MS) (t' : Nat), run k s t = some (s', t') → s.ph = false →
    par s'.ds = (par s.ds ^^ decide (k % 2 = 1))
  | 0, s, t, s', t', h, _ => by simp [run] at h; obtain ⟨h1, _⟩ := h; subst h1; simp
  | k + 1, s, t, s', t', h, hp => by
    simp only [run] at h
    split at h
    · cases h
    · rename_i s1 n hn
      rw [run_par k s1 (t + n) s' t' h (next_ph s s1 n hn), (next_flip s s1 n hn hp).1]
      have e : decide ((k + 1) % 2 = 1) = !decide (k % 2 = 1) := by
        by_cases hk : k % 2 = 1 <;> simp [hk] <;> omega
      rw [e]; cases par s.ds <;> cases decide (k % 2 = 1) <;> rfl

/-- **Overflows.**  If the digits are all odd after `k + 1` sweeps, then `par` held before the last of them, so
`k` is even exactly when `par` held at the start: the number of sweeps to the next all-odd state has the parity
of `par`. -/
theorem run_ph : ∀ (k : Nat) (s : MS) (t : Nat) (s' : MS) (t' : Nat), run k s t = some (s', t') → s.ph = false →
    s'.ph = false
  | 0, s, t, s', t', h, hp => by simp [run] at h; rw [← h.1]; exact hp
  | k + 1, s, t, s', t', h, _ => by
    simp only [run] at h
    split at h
    · cases h
    · rename_i s1 n hn; exact run_ph k s1 (t + n) s' t' h (next_ph s s1 n hn)

theorem run_overflow (k : Nat) (s : MS) (t : Nat) (s' : MS) (t' : Nat) (h : run (k + 1) s t = some (s', t'))
    (hp : s.ph = false) (ho : allOdd s'.ds) : par s.ds = decide (k % 2 = 0) := by
  have h' := run_par (k + 1) s t s' t' h hp
  -- the last sweep: split `run (k + 1)` as `run k` then one `next`
  obtain ⟨s1, t1, h1, n, hn⟩ : ∃ s1 t1, run k s t = some (s1, t1) ∧ ∃ n, next s1 = some (s', n) := by
    clear h' ho
    induction k generalizing s t with
    | zero =>
      simp only [run] at h
      split at h
      · cases h
      · rename_i s2 n hn; simp at h; obtain ⟨h1, _⟩ := h; subst h1; exact ⟨s, t, rfl, n, hn⟩
    | succ k ih =>
      simp only [run] at h
      split at h
      · cases h
      · rename_i s2 n hn
        obtain ⟨s1, t1, h1, hn'⟩ := ih s2 (t + n) h (next_ph s s2 n hn)
        exact ⟨s1, t1, by simp only [run, hn]; exact h1, hn'⟩
  have hp1 : s1.ph = false := run_ph k s t s1 t1 h1 hp
  have hf := (next_flip s1 s' n hn hp1).2 ho
  have := run_par k s t s1 t1 h1 hp
  rw [hf] at this
  by_cases hk : k % 2 = 1
  · have e1 : decide (k % 2 = 1) = true := by simp [hk]
    have e2 : decide (k % 2 = 0) = false := by simp; omega
    rw [e1] at this; rw [e2]; cases hs : par s.ds <;> rw [hs] at this <;> first | rfl | exact absurd this (by decide)
  · have e1 : decide (k % 2 = 1) = false := by simp [hk]
    have e2 : decide (k % 2 = 0) = true := by simp; omega
    rw [e1] at this; rw [e2]; cases hs : par s.ds <;> rw [hs] at this <;> first | rfl | exact absurd this (by decide)

end H115779
