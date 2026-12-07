import Bounce

/-!
# A whole epoch of 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC, the block left open

From the E→A flip of width w (`Lf w` left of the seam), with the window at the start of an A-mode orbit `oA`, L's law
(`epoch_L`) makes the next `N = 3·2^w` bounces A-mode bounces along `oA` and the following `N` E-mode bounces along an
E-mode orbit `oE` that starts where `oA` stops (`wins (oA.at N) = wins (oE.at 0)`).  Each bounce is `bounce_at`.
The block is left open: the theorem assumes only that the block tape gets through the epoch's sends, in order, which
by the orbits' send order (`OrbitFacts`) are `cnt oA .A N` A-sends, then `cnt oA .E N` E-sends, then
`cnt oE .E N` E-sends, then `cnt oE .A N` A-sends.  `cnt_closed` gives the counts in closed form from the pre-period
and the cycle.  Kernel only.
-/

namespace H154101

open TM

/-! ## Sums -/

/-- `f 0 + ... + f (n - 1)`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_congr {f g : Nat → Nat} : ∀ n, (∀ k, k < n → f k = g k) → sumTo f n = sumTo g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumTo]
    rw [sumTo_congr n (fun k hk => h k (by omega)), h n (by omega)]

theorem sumTo_add (f : Nat → Nat) (a : Nat) : ∀ b, sumTo f (a + b) = sumTo f a + sumTo (fun j => f (a + j)) b
  | 0 => rfl
  | b + 1 => by
    rw [← Nat.add_assoc]; simp only [sumTo]; rw [sumTo_add f a b]; omega

theorem sumTo_periodic (g : Nat → Nat) (c : Nat) (hg : ∀ j, g (j + c) = g j) (r : Nat) :
    ∀ q, sumTo g (q * c + r) = q * sumTo g c + sumTo g r
  | 0 => by simp
  | q + 1 => by
    have e : (q + 1) * c + r = c + (q * c + r) := by rw [Nat.succ_mul]; omega
    rw [e, sumTo_add, sumTo_congr (f := fun j => g (c + j)) (g := g) _ (fun k _ => by rw [Nat.add_comm]; exact hg k),
      sumTo_periodic g c hg r q, Nat.succ_mul]
    omega

/-! ## Sends along an orbit -/

/-- The number of `s`-sends of bounce `k` along `o`. -/
def scount (o : Orbit) (s : St) (k : Nat) : Nat := (bounceSends (o.at k)).count s

/-- The number of `s`-sends in the first `N` bounces along `o`. -/
def cnt (o : Orbit) (s : St) (N : Nat) : Nat := sumTo (scount o s) N

/-- The same in closed form: a prefix sum of the pre-period, or the whole pre-period, whole cycles and a part of one. -/
def cntClosed (o : Orbit) (s : St) (N : Nat) : Nat :=
  let p := o.pre.length
  let c := o.cyc.length
  let fp := fun j => (bounceSends (o.pre.getD j 0)).count s
  let fc := fun j => (bounceSends (o.cyc.getD j 0)).count s
  if N ≤ p then sumTo fp N else sumTo fp p + ((N - p) / c) * sumTo fc c + sumTo fc ((N - p) % c)

theorem Orbit.at_lt (o : Orbit) (k : Nat) (hk : k < o.pre.length) : o.at k = o.pre.getD k 0 := by
  unfold Orbit.at; simp only [hk, ↓reduceIte]

theorem Orbit.at_ge (o : Orbit) (j : Nat) : o.at (o.pre.length + j) = o.cyc.getD (j % o.cyc.length) 0 := by
  unfold Orbit.at; simp only [show ¬ o.pre.length + j < o.pre.length by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem cnt_closed (o : Orbit) (hc : 0 < o.cyc.length) (s : St) (N : Nat) : cnt o s N = cntClosed o s N := by
  unfold cnt cntClosed
  simp only
  have hp : ∀ n, n ≤ o.pre.length →
      sumTo (scount o s) n = sumTo (fun j => (bounceSends (o.pre.getD j 0)).count s) n := fun n hn =>
    sumTo_congr n (fun k hk => by simp only [scount]; rw [o.at_lt k (by omega)])
  split
  · exact hp N (by assumption)
  · rename_i h
    have e : N = o.pre.length + (N - o.pre.length) := by omega
    rw [e, sumTo_add, hp _ (Nat.le_refl _), Nat.add_sub_cancel_left]
    let g := fun j => (bounceSends (o.cyc.getD (j % o.cyc.length) 0)).count s
    have h1 : sumTo (fun j => scount o s (o.pre.length + j)) (N - o.pre.length) = sumTo g (N - o.pre.length) :=
      sumTo_congr _ (fun k _ => by simp only [scount, g]; rw [o.at_ge])
    have h2 : ∀ n, n ≤ o.cyc.length →
        sumTo g n = sumTo (fun j => (bounceSends (o.cyc.getD j 0)).count s) n := fun n hn =>
      sumTo_congr n (fun k hk => by simp only [g]; rw [Nat.mod_eq_of_lt (by omega)])
    have hg : ∀ j, g (j + o.cyc.length) = g j := fun j => by simp only [g, Nat.add_mod_right]
    have e2 : N - o.pre.length = (N - o.pre.length) / o.cyc.length * o.cyc.length + (N - o.pre.length) % o.cyc.length :=
      (Nat.div_add_mod' _ _).symm
    have h3 := (congrArg (sumTo g) e2).trans (sumTo_periodic g _ hg _ _)
    rw [h1, h3, h2 _ (Nat.le_refl _), h2 _ (Nat.le_of_lt (Nat.mod_lt _ hc)), Nat.add_assoc]

/-- The sends of the first `N` bounces along `o`, in order. -/
def slist (o : Orbit) : Nat → List St
  | 0 => []
  | N + 1 => slist o N ++ bounceSends (o.at N)

theorem count_slist (o : Orbit) (s : St) : ∀ N, (slist o N).count s = cnt o s N
  | 0 => rfl
  | N + 1 => by simp only [slist, cnt, sumTo, List.count_append, scount]; rw [count_slist o s N]; rfl

theorem eq_rep_of_all {l : List St} {m : St} (h : ∀ s ∈ l, s = m) : l = List.replicate l.length m :=
  List.eq_replicate_iff.mpr ⟨rfl, h⟩

/-- Along an orbit with the send order of `OrbitFacts`, the first `N` bounces send `cnt o m N` times in `m`, then
`cnt o m' N` times in `m'`. -/
theorem slist_split {m m' : St} {n : Nat} {o : Orbit} (hm : m ≠ m') (h : OrbitFacts m m' n o) (N : Nat) :
    slist o N = List.replicate (cnt o m N) m ++ List.replicate (cnt o m' N) m' := by
  obtain ⟨_, _, _, hpre, hcyc, _⟩ := h
  have key : ∀ N, (N ≤ o.pre.length → ∀ s ∈ slist o N, s = m) ∧
      ∃ a b, slist o N = List.replicate a m ++ List.replicate b m' := by
    intro N
    induction N with
    | zero => exact ⟨fun _ s hs => by simp [slist] at hs, 0, 0, rfl⟩
    | succ N ih =>
      obtain ⟨h1, a, b, e⟩ := ih
      by_cases hN : N < o.pre.length
      · have hall : ∀ s ∈ slist o (N + 1), s = m := by
          intro s hs
          simp only [slist, List.mem_append] at hs
          rcases hs with hs | hs
          · exact h1 (by omega) s hs
          · exact hpre N hN s hs
        exact ⟨fun _ => hall, (slist o (N + 1)).length, 0, by rw [List.replicate_zero, List.append_nil]; exact eq_rep_of_all hall⟩
      · refine ⟨fun h => absurd h (by omega), a, b + (bounceSends (o.at N)).length, ?_⟩
        simp only [slist]
        rw [e, eq_rep_of_all (hcyc N (by omega)), List.length_replicate, List.append_assoc, List.replicate_append_replicate]
  obtain ⟨a, b, e⟩ := (key N).2
  have ca : cnt o m N = a := by
    rw [← count_slist, e, List.count_append, List.count_replicate_self, List.count_replicate]
    simp [Ne.symm hm]
  have cb : cnt o m' N = b := by
    rw [← count_slist, e, List.count_append, List.count_replicate_self, List.count_replicate]
    simp [hm]
  rw [ca, cb, e]

/-! ## The epoch -/

theorem eite_pos {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem eite_neg {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬ c) : (if c then a else b) = b := by simp [h]

section
variable (w : Nat) (oA oE : Orbit)

/-- The node of the `j`-th bounce of the epoch: along `oA` for the first `3·2^w`, then along `oE`. -/
def enode (j : Nat) : Nat := if j < 3 * 2 ^ w then oA.at j else oE.at (j - 3 * 2 ^ w)

/-- The sends of the first `j` bounces of the epoch, in order. -/
def elist : Nat → List St
  | 0 => []
  | j + 1 => elist j ++ bounceSends (enode w oA oE j)

theorem elist_prefix (k : Nat) : ∀ M, k ≤ M → ∃ r, elist w oA oE M = elist w oA oE k ++ r
  | 0, h => ⟨[], by rw [show k = 0 by omega]; rfl⟩
  | M + 1, h => by
    rcases Nat.lt_or_ge k (M + 1) with hk | hk
    · obtain ⟨r, e⟩ := elist_prefix k M (by omega)
      exact ⟨r ++ bounceSends (enode w oA oE M), by simp only [elist]; rw [e, List.append_assoc]⟩
    · exact ⟨[], by rw [show k = M + 1 by omega, List.append_nil]⟩

theorem elist_A : ∀ j, j ≤ 3 * 2 ^ w → elist w oA oE j = slist oA j
  | 0, _ => rfl
  | j + 1, h => by
    simp only [elist, slist, enode]
    rw [elist_A j (by omega), eite_pos (show j < 3 * 2 ^ w by omega)]

theorem elist_E : ∀ j, elist w oA oE (3 * 2 ^ w + j) = slist oA (3 * 2 ^ w) ++ slist oE j
  | 0 => by rw [Nat.add_zero, elist_A w oA oE _ (Nat.le_refl _)]; exact (List.append_nil _).symm
  | j + 1 => by
    rw [← Nat.add_assoc]
    simp only [elist, slist, enode]
    rw [elist_E j, eite_neg (show ¬ 3 * 2 ^ w + j < 3 * 2 ^ w by omega), Nat.add_sub_cancel_left, List.append_assoc]

end

/-- **One epoch.**  From the E→A flip of width `w` with the window at the start of the A-mode orbit `oA`, and `oE`
the E-mode orbit that starts where `oA` stops after `N = 3·2^w` bounces, the machine reaches the flip of width
`w + 1` with the window at bounce `N` of `oE`, provided the block tape gets through the epoch's sends in order:
`cnt oA .A N` A-sends, `cnt oA .E N` E-sends, `cnt oE .E N` E-sends, `cnt oE .A N` A-sends. -/
theorem epoch (w : Nat) (oA oE : Orbit) (hA : OrbitFacts .A .E 81 oA) (hE : OrbitFacts .E .A 243 oE)
    (hJ : wins (oA.at (3 * 2 ^ w)) = wins (oE.at 0)) (b0 b2 : Tape)
    (hb : ∃ b1, Sends (List.replicate (cnt oA .A (3 * 2 ^ w)) .A ++ List.replicate (cnt oA .E (3 * 2 ^ w)) .E) b0 b1 ∧
      Sends (List.replicate (cnt oE .E (3 * 2 ^ w)) .E ++ List.replicate (cnt oE .A (3 * 2 ^ w)) .A) b1 b2) :
    Reaches ⟨Lf w, app (wins (oA.at 0)) b0, .A⟩ ⟨Lf (w + 1), app (wins (oE.at (3 * 2 ^ w))) b2, .A⟩ := by
  have hN : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  let F := elist w oA oE (6 * 2 ^ w)
  let P : Nat → Tape → Prop := fun k R => k ≤ 6 * 2 ^ w ∧
    ∃ b, R = app (wins (enode w oA oE k)) b ∧ ∃ rest, F = elist w oA oE k ++ rest ∧ Sends rest b b2
  have hF : F = slist oA (3 * 2 ^ w) ++ slist oE (3 * 2 ^ w) := by
    show elist w oA oE (6 * 2 ^ w) = _
    rw [show 6 * 2 ^ w = 3 * 2 ^ w + 3 * 2 ^ w by omega, elist_E]
  have H : ∀ k R, k < 6 * 2 ^ w → P k R → ∃ R', RB (mode w k) R R' ∧ P (k + 1) R' := by
    rintro k R hk ⟨_, b, rfl, rest, e, hs⟩
    obtain ⟨r', e'⟩ := elist_prefix w oA oE (k + 1) (6 * 2 ^ w) hk
    have e2 : rest = bounceSends (enode w oA oE k) ++ r' := by
      have := e.symm.trans e'
      simp only [elist, List.append_assoc] at this
      exact List.append_cancel_left this
    rw [e2] at hs
    obtain ⟨b', hs1, hs2⟩ := Sends.split hs
    have hlt : enode w oA oE k < nNodes := by
      unfold enode; split
      · exact hA.2.2.2.2.2 _
      · exact hE.2.2.2.2.2 _
    have hb' := bounce_at _ hlt b b' hs1
    have hmode : bounceMode (enode w oA oE k) = mode w k := by
      unfold enode mode; split
      · rw [eite_pos (Or.inl (by assumption))]; exact hA.2.2.1 _
      · rw [eite_neg (by omega)]; exact hE.2.2.1 _
    have hsucc : wins (bounceSucc (enode w oA oE k)) = wins (enode w oA oE (k + 1)) := by
      unfold enode
      by_cases h1 : k + 1 < 3 * 2 ^ w
      · rw [eite_pos (by omega), eite_pos h1, hA.1]
      · by_cases h2 : k < 3 * 2 ^ w
        · rw [eite_pos h2, eite_neg h1, hA.1, show k + 1 = 3 * 2 ^ w by omega, Nat.sub_self, hJ]
        · rw [eite_neg h2, eite_neg h1, hE.1, show k + 1 - 3 * 2 ^ w = k - 3 * 2 ^ w + 1 by omega]
    rw [hmode, hsucc] at hb'
    exact ⟨_, hb', by omega, b', rfl, r', e', hs2⟩
  have h0 : P 0 (app (wins (oA.at 0)) b0) := by
    refine ⟨by omega, b0, ?_, F, (List.nil_append _).symm, ?_⟩
    · unfold enode; rw [eite_pos (by omega)]
    · obtain ⟨b1, s1, s2⟩ := hb
      rw [hF, slist_split (by decide) hA, slist_split (by decide) hE]
      exact Sends.append s1 s2
  obtain ⟨R, ⟨_, b, eR, rest, e, hs⟩, hr⟩ := epoch_L w P H _ h0
  have hrest : rest = [] := by
    have := congrArg List.length e
    simp only [F, List.length_append] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [hrest] at hs
  have hb2 : b = b2 := hs.nil_eq
  have hn : enode w oA oE (6 * 2 ^ w) = oE.at (3 * 2 ^ w) := by
    unfold enode; rw [eite_neg (by omega), show 6 * 2 ^ w - 3 * 2 ^ w = 3 * 2 ^ w by omega]
  rw [eR, hn, hb2] at hr
  exact hr

end H154101
