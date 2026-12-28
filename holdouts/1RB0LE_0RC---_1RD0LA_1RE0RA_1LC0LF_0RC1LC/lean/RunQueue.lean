/-! # A queue of lengths that all shrink together

Between the marker and the right end the wall is, for most of its length, runs of the value 1 with single values 2 and 3 between them, by
turns.  One pass of the head from right to left shortens every run by three.  So the lengths are kept in a queue in which only the total `D`
taken off so far is counted; it is subtracted when a run leaves the queue.  The queue also knows its number of runs, the sum of the lengths,
the sum of each length times the number of runs before it, and lower bounds for the lengths, so that a pass costs a few operations.  That
these numbers are right is part of the type. -/

namespace H36703

namespace Queue

/-- The sum of the lengths. -/
def sum : List Nat → Nat
  | [] => 0
  | k :: ks => k + sum ks

/-- The sum of each length times the number of runs before it. -/
def wsum : List Nat → Nat
  | [] => 0
  | _ :: ks => wsum ks + sum ks

/-- The queue: the runs from left to right are those of `F`, then those of `B` backwards, each stored `D` too long.  With a run of `F` stands
a lower bound for it and the runs of `F` behind it; `mB` is a lower bound for `B`. -/
structure Raw where
  D : Nat
  F : List (Nat × Nat)
  B : List Nat
  mB : Nat
  n : Nat
  S1 : Nat
  S2 : Nat
  deriving Repr

/-- The stored lengths. -/
def Raw.stored (q : Raw) : List Nat := q.F.map (·.1) ++ q.B.reverse

def MinOk : List (Nat × Nat) → Prop
  | [] => True
  | (K, m) :: F => m ≤ K ∧ (∀ x ∈ F, m ≤ x.1) ∧ MinOk F

structure Raw.Ok (q : Raw) : Prop where
  n : q.n = q.stored.length
  S1 : q.S1 = sum q.stored
  S2 : q.S2 = wsum q.stored
  D : ∀ K ∈ q.stored, q.D ≤ K
  F : MinOk q.F
  B : ∀ K ∈ q.B, q.mB ≤ K

theorem sum_append (A B : List Nat) : sum (A ++ B) = sum A + sum B := by
  induction A with
  | nil => simp [sum]
  | cons a A ih => simp only [List.cons_append, sum, ih]; omega

theorem wsum_append (A B : List Nat) : wsum (A ++ B) = wsum A + wsum B + A.length * sum B := by
  induction A with
  | nil => simp [wsum]
  | cons a A ih => simp only [List.cons_append, wsum, ih, sum_append, List.length_cons, Nat.add_mul]; omega

end Queue

def Queue := { q : Queue.Raw // q.Ok }

instance : Repr Queue := ⟨fun q n => reprPrec q.1 n⟩

namespace Queue

/-- The lengths of the runs, from left to right. -/
def runs (q : Queue) : List Nat := q.1.stored.map (· - q.1.D)

def empty : Queue := ⟨⟨0, [], [], 0, 0, 0, 0⟩, ⟨rfl, rfl, rfl, by simp [Raw.stored], trivial, by simp⟩⟩

instance : Inhabited Queue := ⟨empty⟩

@[inline] def least (K : Nat) : List (Nat × Nat) → Nat
  | [] => K
  | (_, m) :: _ => min K m

theorem minOk_cons {K : Nat} {F : List (Nat × Nat)} (h : MinOk F) : MinOk ((K, least K F) :: F) := by
  match F, h with
  | [], _ => exact ⟨Nat.le_refl _, by simp, trivial⟩
  | (K', m) :: F, h =>
    refine ⟨Nat.min_le_left _ _, ?_, h⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_trans (Nat.min_le_right _ _) h.1
    · exact Nat.le_trans (Nat.min_le_right _ _) (h.2.1 x hx)

/-- A new run at the left end. -/
@[inline] def pushL (k : Nat) (q : Queue) : Queue :=
  ⟨⟨q.1.D, (k + q.1.D, least (k + q.1.D) q.1.F) :: q.1.F, q.1.B, q.1.mB, q.1.n + 1, q.1.S1 + (k + q.1.D), q.1.S2 + q.1.S1⟩, by
    obtain ⟨q, h⟩ := q
    refine ⟨?_, ?_, ?_, ?_, minOk_cons h.F, h.B⟩
    · have := h.n; simp only [Raw.stored, List.map_cons, List.cons_append, List.length_cons] at this ⊢; omega
    · have := h.S1; simp only [Raw.stored, List.map_cons, List.cons_append, sum] at this ⊢; omega
    · have h1 := h.S1; have h2 := h.S2; simp only [Raw.stored, List.map_cons, List.cons_append, wsum] at h1 h2 ⊢; omega
    · intro K hK
      simp only [Raw.stored, List.map_cons, List.cons_append, List.mem_cons] at hK
      rcases hK with rfl | hK
      · exact Nat.le_add_left _ _
      · exact h.D K hK⟩

/-- A new run at the right end. -/
@[inline] def pushR (k : Nat) (q : Queue) : Queue :=
  ⟨⟨q.1.D, q.1.F, (k + q.1.D) :: q.1.B, (if q.1.B.isEmpty then k + q.1.D else min (k + q.1.D) q.1.mB), q.1.n + 1, q.1.S1 + (k + q.1.D),
    q.1.S2 + (k + q.1.D) * q.1.n⟩, by
    obtain ⟨q, h⟩ := q
    have e : ∀ K m, (⟨q.D, q.F, K :: q.B, m, q.n + 1, q.S1 + K, q.S2 + K * q.n⟩ : Raw).stored = q.stored ++ [K] := by
      intro K m; simp [Raw.stored]
    refine ⟨?_, ?_, ?_, ?_, h.F, ?_⟩
    · rw [e]; have := h.n; simp only [List.length_append, List.length_singleton]; omega
    · rw [e, sum_append]; have := h.S1; simp only [sum]; omega
    · rw [e, wsum_append]; have := h.S2; have := h.n; simp only [sum, wsum]; rw [← h.n, ← h.S2, Nat.mul_comm]; simp
    · intro K hK
      rw [e] at hK
      rcases List.mem_append.1 hK with hK | hK
      · exact h.D K hK
      · rw [List.mem_singleton.1 hK]; exact Nat.le_add_left _ _
    · intro K hK
      dsimp only at hK ⊢
      split
      · rename_i he
        rw [List.isEmpty_iff.1 he] at hK
        rw [List.mem_singleton.1 hK]; exact Nat.le_refl _
      · rcases List.mem_cons.1 hK with rfl | hK
        · exact Nat.min_le_left _ _
        · exact Nat.le_trans (Nat.min_le_right _ _) (h.B K hK)⟩

/-- The runs of `B` (last one first) are put in front of `F`. -/
def refill : List Nat → List (Nat × Nat) → List (Nat × Nat)
  | [], F => F
  | K :: B, F => refill B ((K, least K F) :: F)

theorem refill_map (B : List Nat) (F : List (Nat × Nat)) : (refill B F).map (·.1) = B.reverse ++ F.map (·.1) := by
  induction B generalizing F with
  | nil => rfl
  | cons K B ih => simp [refill, ih]

theorem refill_ok (B : List Nat) {F : List (Nat × Nat)} (h : MinOk F) : MinOk (refill B F) := by
  induction B generalizing F with
  | nil => exact h
  | cons K B ih => exact ih (minOk_cons h)

/-- All runs are moved to `F`. -/
def front (q : Queue) : Queue :=
  match hF : q.1.F with
  | _ :: _ => q
  | [] => ⟨⟨q.1.D, refill q.1.B [], [], 0, q.1.n, q.1.S1, q.1.S2⟩, by
    obtain ⟨q, h⟩ := q
    dsimp only at hF
    have e : (⟨q.D, refill q.B [], [], 0, q.n, q.S1, q.S2⟩ : Raw).stored = q.stored := by simp [Raw.stored, refill_map, hF]
    exact ⟨by rw [e]; exact h.n, by rw [e]; exact h.S1, by rw [e]; exact h.S2, by rw [e]; exact h.D, refill_ok _ trivial, by simp⟩⟩

theorem front_runs (q : Queue) : q.front.runs = q.runs := by
  unfold front
  split
  · rfl
  · rename_i hF; simp [runs, Raw.stored, refill_map, hF]

/-- The run at the left end. -/
@[inline] def popL (q : Queue) : Option (Nat × Queue) :=
  let q := q.front
  match hF : q.1.F with
  | [] => none
  | (K, _) :: F => some (K - q.1.D, ⟨⟨q.1.D, F, q.1.B, q.1.mB, q.1.n - 1, q.1.S1 - K, q.1.S2 - (q.1.S1 - K)⟩, by
    obtain ⟨q, h⟩ := q
    dsimp only at hF
    have e : q.stored = K :: (F.map (·.1) ++ q.B.reverse) := by simp [Raw.stored, hF]
    have h1 := h.S1; have h2 := h.S2; have h3 := h.n; have h4 := h.D; have h5 := h.F
    rw [e] at h1 h2 h3 h4; rw [hF] at h5
    simp only [sum, wsum, List.length_cons] at h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_, h5.2.2, h.B⟩ <;> simp only [Raw.stored]
    · omega
    · omega
    · omega
    · exact fun K hK => h4 K (List.mem_cons_of_mem _ hK)⟩)

theorem popL_runs {q q' : Queue} {k : Nat} (h : q.popL = some (k, q')) : q.runs = k :: q'.runs := by
  rw [← front_runs q]
  unfold popL at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hF; cases h; simp [runs, Raw.stored, hF]

theorem popL_none {q : Queue} (h : q.popL = none) : q.runs = [] := by
  rw [← front_runs q]
  unfold popL at h
  dsimp only at h
  split at h
  · rename_i hF
    unfold front at hF ⊢
    split at hF
    · rename_i h'; rw [h'] at hF; cases hF
    · have : (refill q.1.B []).map (·.1) = [] := by rw [show refill q.1.B [] = [] from hF]; rfl
      rw [refill_map] at this
      simp only [List.map_nil, List.append_nil, List.reverse_eq_nil_iff] at this
      simp only [runs, Raw.stored, this, refill]; rfl
  · cases h

@[inline] def isEmpty (q : Queue) : Bool := q.1.F.isEmpty && q.1.B.isEmpty

theorem isEmpty_runs {q : Queue} : q.isEmpty = true ↔ q.runs = [] := by
  unfold isEmpty runs Raw.stored
  cases q.1.F <;> cases q.1.B <;> simp

@[inline] def size (q : Queue) : Nat := q.1.n

theorem size_runs (q : Queue) : q.size = q.runs.length := by
  rw [size, q.2.n, runs, List.length_map]

/-- Every run has at least length k. -/
@[inline] def atLeast (k : Nat) (q : Queue) : Bool :=
  (match q.1.F with | [] => true | (_, m) :: _ => decide (q.1.D + k ≤ m)) && (q.1.B.isEmpty || decide (q.1.D + k ≤ q.1.mB))

theorem atLeast_stored {k : Nat} {q : Queue} (h : q.atLeast k = true) : ∀ K ∈ q.1.stored, q.1.D + k ≤ K := by
  obtain ⟨q, o⟩ := q
  unfold atLeast at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  intro K hK
  rcases List.mem_append.1 hK with hK | hK
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hK
    have ho := o.F
    have h1 := h.1
    match hq : q.F, hx with
    | (K', m) :: F, hx =>
      rw [hq] at ho h1
      simp only [decide_eq_true_eq] at h1
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.le_trans h1 ho.1
      · exact Nat.le_trans h1 (ho.2.1 x hx)
  · have hK := List.mem_reverse.1 hK
    rcases h.2 with h | h
    · rw [List.isEmpty_iff.1 h] at hK; cases hK
    · exact Nat.le_trans h (o.B K hK)

theorem atLeast_runs {k : Nat} {q : Queue} (h : q.atLeast k = true) : ∀ x ∈ q.runs, k ≤ x := by
  intro x hx
  obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hx
  have := atLeast_stored h K hK
  exact Nat.le_sub_of_add_le (by omega)

/-- Every run becomes three shorter, if all have length at least 3. -/
@[inline] def shorten (q : Queue) (h : q.atLeast 3 = true) : Queue :=
  ⟨⟨q.1.D + 3, q.1.F, q.1.B, q.1.mB, q.1.n, q.1.S1, q.1.S2⟩, ⟨q.2.n, q.2.S1, q.2.S2, atLeast_stored h, q.2.F, q.2.B⟩⟩

theorem shorten_runs (q : Queue) (h : q.atLeast 3 = true) : (q.shorten h).runs = q.runs.map (· - 3) := by
  simp only [runs, shorten, Raw.stored, List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply]; omega

theorem pushL_runs (k : Nat) (q : Queue) : (q.pushL k).runs = k :: q.runs := by
  simp [runs, pushL, Raw.stored]

theorem pushR_runs (k : Nat) (q : Queue) : (q.pushR k).runs = q.runs ++ [k] := by
  simp [runs, pushR, Raw.stored]

/-- The sum of the lengths, and the sum of each length times the number of runs before it. -/
@[inline] def total (q : Queue) : Nat := q.1.S1 - q.1.D * q.1.n
@[inline] def weighted (q : Queue) : Nat := q.1.S2 - q.1.D * (q.1.n * (q.1.n - 1) / 2)

theorem sum_sub (D : Nat) (L : List Nat) (h : ∀ K ∈ L, D ≤ K) : sum L = sum (L.map (· - D)) + D * L.length := by
  induction L with
  | nil => rfl
  | cons K L ih =>
    have h1 := h K (List.mem_cons_self ..)
    have h2 := ih (fun K hK => h K (List.mem_cons_of_mem _ hK))
    simp only [List.map_cons, sum, List.length_cons, Nat.mul_succ]; omega

theorem tri (n : Nat) : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
  cases n with
  | zero => rfl
  | succ n =>
    have : (n + 1 + 1) * (n + 1 + 1 - 1) = (n + 1) * (n + 1 - 1) + (n + 1) * 2 := by
      simp only [Nat.add_sub_cancel]; rw [← Nat.mul_add, Nat.mul_comm]
    rw [this, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]

theorem wsum_sub (D : Nat) (L : List Nat) (h : ∀ K ∈ L, D ≤ K) :
    wsum L = wsum (L.map (· - D)) + D * (L.length * (L.length - 1) / 2) := by
  induction L with
  | nil => rfl
  | cons K L ih =>
    have h2 := ih (fun K hK => h K (List.mem_cons_of_mem _ hK))
    have h3 := sum_sub D L (fun K hK => h K (List.mem_cons_of_mem _ hK))
    simp only [List.map_cons, wsum, List.length_cons]
    rw [tri, Nat.mul_add]; omega

theorem total_runs (q : Queue) : q.total = sum q.runs := by
  have := sum_sub q.1.D q.1.stored q.2.D
  rw [total, runs, q.2.S1, q.2.n]; omega

theorem weighted_runs (q : Queue) : q.weighted = wsum q.runs := by
  have := wsum_sub q.1.D q.1.stored q.2.D
  rw [weighted, runs, q.2.S2, q.2.n]; omega

end Queue

end H36703
