import Start

/-!
# A faster replay of the accelerated run, with a step count

`evstepF` is `evstep` of `Run.lean` with the number of plain carries found digit by digit from the most significant end
(`maxK`), without the powers of two of `nextK`.  Soundness does not depend on that number: `ffOK` checks it.

* `evstepF_sound`: such an event is a run of the machine.
* `carry1_count`: a plain carry takes at least `8 b` steps, so `K` of them take at least `8 K (K - 1)` (`ff_count`).
* `far`: if the replay comes to a configuration with `K` plain carries ahead (`ahead`), there is no halt in the first
  `8 K (K - 1)` steps.
-/

namespace H83065

open TM

/-! ## The replay -/

/-- The most plain carries that the digits `ds` (least significant first) allow. -/
def maxK : List Dig → Nat
  | [] => 0
  | (k, u, v) :: r =>
    let g := maxK r
    if v ≤ 1 || (k && decide (u < 2)) then 0
    else min (if !k && u == 0 then 1 else v - 1) (2 * g + 1 - k.toNat)

/-- Up to `K` plain carries, then one special sweep. -/
def evstepF (its : List It) (a b : Nat) : Option Res :=
  let (top, ds) := bottom its
  let K := maxK ds
  if K = 0 then astep its a b
  else
    match a, b with
    | a1 + 1, b1 + 1 =>
      if ffOK ds K then astep (top ++ seg (ff ds K)) (a1 + 1 + K) (b1 + 1 + 2 * K) else none
    | _, _ => none

theorem evstepF_sound (its : List It) (a b : Nat) (r : Res) (h : evstepF its a b = some r) :
    Reach (Kc its a b) (Kc r.1 r.2.1 r.2.2) := by
  unfold evstepF at h
  simp only at h
  split at h
  · exact astep_sound _ _ _ _ h
  · match a, b, h with
    | a1 + 1, b1 + 1, h =>
      simp only at h
      split at h
      · rename_i hok
        have e := bottom_eq its
        refine Reach.trans ?_ (astep_sound _ _ _ _ h)
        conv => lhs; rw [e]
        exact ff_reach _ _ _ a1 b1 hok
      · simp at h

/-! ## Step counts -/

/-- The digit of `Counter.lean` that an item with a nonempty second block is. -/
theorem iw_dp (k : Bool) (u v : Nat) (X : Tape) :
    iw (.d k u (v + 1)) X = cons true (dp (if k then .one u v else .zero u v) X) := by
  cases k <;> simp only [iw, dp, Bool.false_eq_true, ite_false, ite_true] <;> rw [rot1]

theorem enc_digs (P : List It) (xs : List (Nat × Nat)) (f : Nat × Nat → It) (g : Nat × Nat → Dg)
    (hfg : ∀ o X, iw (f o) X = cons true (dp (g o) X)) :
    enc (P ++ (xs.map f).reverse) blank = digs (xs.map g) (enc P blank) := by
  induction xs with
  | nil => simp [digs]
  | cons o os ih =>
    rw [List.map_cons, List.reverse_cons, ← List.append_assoc, enc_snoc, ih, hfg]; rfl

/-- The digits 1 that the next carry passes have at least two pairs in their second block. -/
def fuel : List Dig → Prop
  | (true, _, v) :: r => 2 ≤ v ∧ fuel r
  | _ => True

theorem ff_fuel (ds : List Dig) (K : Nat) (h : ffOK ds (K + 1) = true) : fuel (ff ds K) := by
  induction ds generalizing K with
  | nil => trivial
  | cons d r ih =>
    obtain ⟨k, u, v⟩ := d
    simp only [ffOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, -⟩, -⟩, h4⟩ := h
    simp only [ff]
    by_cases e : (k.toNat + K) % 2 = 1
    · rw [show (k.toNat + (K + 1)) / 2 = (k.toNat + K) / 2 + 1 by omega] at h4
      simp only [e, decide_true, fuel]
      exact ⟨by omega, ih _ h4⟩
    · simp only [e, decide_false, fuel]

theorem fuel_map (os : List (Nat × Nat)) (r : List Dig)
    (h : fuel (os.map (fun o => ((true, o.1 + 2, o.2 + 1) : Dig)) ++ r)) :
    ∃ os' : List (Nat × Nat), os = os'.map (fun o : Nat × Nat => (o.1, o.2 + 1)) := by
  induction os with
  | nil => exact ⟨[], rfl⟩
  | cons o os ih =>
    simp only [List.map_cons, List.cons_append, fuel] at h
    obtain ⟨os', e⟩ := ih h.2
    obtain ⟨x, y⟩ := o
    refine ⟨(x, y - 1) :: os', ?_⟩
    have h1 : 2 ≤ y + 1 := h.1
    rw [List.map_cons, ← e, show y - 1 + 1 = y by omega]

/-- One plain carry, with a step count. -/
theorem carry1_count (P : List It) (ds ds' : List Dig) (h : carry1 ds = some ds') (hf : fuel ds) (a b : Nat) :
    ∃ n, 8 * b ≤ n ∧ steps n (Kc (P ++ seg ds) (a + 1) (b + 1)) = some (Kc (P ++ seg ds') (a + 2) (b + 3)) := by
  obtain ⟨os, u, v, r, rfl, rfl⟩ := carry1_shape ds ds' h
  obtain ⟨os, rfl⟩ := fuel_map os _ hf
  have e1 : enc (P ++ seg ((os.map fun o => (o.1, o.2 + 1)).map (fun o => ((true, o.1 + 2, o.2 + 1) : Dig)) ++ (false, u, v + 2) :: r)) blank
      = digs (ones os ++ [Dg.zero u (v + 1)]) (enc (P ++ seg r) blank) := by
    have e : P ++ seg ((os.map fun o => (o.1, o.2 + 1)).map (fun o => ((true, o.1 + 2, o.2 + 1) : Dig)) ++ (false, u, v + 2) :: r)
        = (P ++ seg r ++ [.d false u (v + 1 + 1)]) ++ (os.map fun o => It.d true (o.1 + 2) (o.2 + 1 + 1)).reverse := by
      simp [seg, dg, Function.comp_def]
    rw [e, enc_digs _ os _ (fun o => Dg.one (o.1 + 2) (o.2 + 1)) (fun o X => iw_dp true _ _ X), enc_snoc, iw_dp,
      digs_append]; rfl
  have e2 : enc (P ++ seg ((os.map fun o => (o.1, o.2 + 1)).map (fun o => ((false, o.1 + 2, o.2) : Dig)) ++ (true, u + 1, v + 1) :: r)) blank
      = digs (zeros os ++ [Dg.one (u + 1) v]) (enc (P ++ seg r) blank) := by
    have e : P ++ seg ((os.map fun o => (o.1, o.2 + 1)).map (fun o => ((false, o.1 + 2, o.2) : Dig)) ++ (true, u + 1, v + 1) :: r)
        = (P ++ seg r ++ [.d true (u + 1) (v + 1)]) ++ (os.map fun o => It.d false (o.1 + 2) (o.2 + 1)).reverse := by
      simp [seg, dg, Function.comp_def]
    rw [e, enc_digs _ os _ (fun o => Dg.zero (o.1 + 2) o.2) (fun o X => iw_dp false _ _ X), enc_snoc, iw_dp,
      digs_append]; rfl
  have hc := carry os u v [] a b (enc (P ++ seg r) blank)
  simp only [Kc, e1, e2]
  exact ⟨_, by omega, hc⟩

/-- `K` plain carries take at least `8 K (K - 1)` steps. -/
theorem ff_count (P : List It) (ds : List Dig) (K a b : Nat) (h : ffOK ds K = true) :
    ∃ n, 8 * (K * (K - 1)) ≤ n ∧
      steps n (Kc (P ++ seg ds) (a + 1) (b + 1)) = some (Kc (P ++ seg (ff ds K)) (a + 1 + K) (b + 1 + 2 * K)) := by
  induction K with
  | zero => rw [ff_zero]; exact ⟨0, by omega, rfl⟩
  | succ K ih =>
    obtain ⟨n, hn, e⟩ := ih (ffOK_mono ds _ _ h (by omega))
    obtain ⟨m, hm, e'⟩ := carry1_count P _ _ (ff_succ ds K h) (ff_fuel ds K h) (a + K) (b + 2 * K)
    rw [show a + K + 1 = a + 1 + K by omega, show b + 2 * K + 1 = b + 1 + 2 * K by omega] at e'
    rw [show a + 1 + (K + 1) = a + K + 2 by omega, show b + 1 + 2 * (K + 1) = b + 2 * K + 3 by omega]
    refine ⟨n + m, ?_, ?_⟩
    · have : (K + 1) * (K + 1 - 1) = K * (K - 1) + 2 * K := by
        cases K with
        | zero => rfl
        | succ K => simp only [Nat.add_sub_cancel]; rw [Nat.add_mul (K + 1) 1 (K + 1), Nat.mul_add (K + 1) K 1]; omega
      rw [this]; omega
    · exact steps_seq trans e e'

/-- Within `n` events the run comes to a configuration with `K` plain carries ahead. -/
def ahead : Nat → List It → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | n + 1, its, a, b, K =>
    if a != 0 && b != 0 && ffOK (bottom its).2 K then true
    else
      match evstepF its a b with
      | none => false
      | some r => ahead n r.1 r.2.1 r.2.2 K

theorem ahead_sound (n : Nat) (its : List It) (a b K : Nat) (h : ahead n its a b K = true) :
    ∃ m c, 8 * (K * (K - 1)) ≤ m ∧ steps m (Kc its a b) = some c := by
  induction n generalizing its a b with
  | zero => cases h
  | succ n ih =>
    simp only [ahead] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      obtain ⟨⟨ha, hb⟩, hok⟩ := hc
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
      obtain ⟨m, hm, e⟩ := ff_count (bottom its).1 (bottom its).2 K a' b' hok
      rw [← bottom_eq] at e
      exact ⟨m, _, hm, e⟩
    · split at h
      · cases h
      · rename_i r hr
        obtain ⟨j, hj⟩ := evstepF_sound _ _ _ _ hr
        obtain ⟨m, c, hm, e⟩ := ih _ _ _ h
        exact ⟨j + m, c, by omega, steps_seq trans hj e⟩

/-- If `K` plain carries are ahead after some events, the run makes its first `8 K (K - 1)` steps. -/
theorem far {q : St} {its : List It} {a b n K N : Nat} (h0 : Reach (blankCfg q) (Kc its a b))
    (h : ahead n its a b K = true) (hN : N ≤ 8 * (K * (K - 1))) : ∃ c, steps N (blankCfg q) = some c := by
  obtain ⟨m, hm⟩ := h0
  obtain ⟨k, c, hk, hs⟩ := ahead_sound _ _ _ _ _ h
  have := steps_seq trans hm hs
  obtain ⟨j, hj⟩ : ∃ j, m + k = N + j := ⟨m + k - N, by omega⟩
  rw [hj] at this
  exact steps_le trans this

end H83065
