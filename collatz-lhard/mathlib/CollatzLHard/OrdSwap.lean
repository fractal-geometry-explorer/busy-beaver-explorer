import CollatzLHard.Theorem1
import CollatzLHard.OrdWalk

/-!
# The ORD walk as a word of conditional adjacent swaps

Labels `(v, d, f)` are numbered `4v + 2d + f`.  Every operation of the walk (the vertex swap `0 ↔ a`, the edge moves,
flipping all direction bits, toggling the flag at `(b, 0)`) is a list of conditional transpositions whose positions
depend only on the number of vertices `n`; the input only decides which are enabled, and the enabled ones are
disjoint.  A transposition `(i j)` is the adjacent-swap word `i, i+1, …, j−1, …, i+1, i`, every swap carrying the same
control bit.  `walk_word`: the selected swaps carry the start label `(0,0,0)` to the label of the walk's result.
-/

namespace Collatz.Adic

open Collatz.Ord

/-! ## Adjacent swaps on labels -/

/-- The adjacent transposition `p ↔ p+1` on natural numbers. -/
def sw (p k : ℕ) : ℕ := if k = p then p + 1 else if k = p + 1 then p else k

/-- Run a word of conditional adjacent swaps on one label, in order. -/
def runC : List (ℕ × Bool) → ℕ → ℕ
  | [], k => k
  | (p, b) :: ws, k => runC ws (if b then sw p k else k)

theorem runC_append (ws ws' : List (ℕ × Bool)) (k : ℕ) : runC (ws ++ ws') k = runC ws' (runC ws k) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih => obtain ⟨p, b⟩ := w; simp only [List.cons_append, runC, ih]

theorem adjSwap_val {m p : ℕ} (hp : p + 1 < m) (i : Fin m) : ((adjSwap m p i : Fin m) : ℕ) = sw p i := by
  simp only [adjSwap, hp, dite_true, sw]
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> simp_all [Fin.ext_iff]

theorem perm_val {m : ℕ} : ∀ (ws : List (ℕ × Bool)), (∀ x ∈ ws, x.1 + 1 < m) → ∀ i : Fin m,
    ((perm m (ws.map Prod.fst) (ws.map Prod.snd) i : Fin m) : ℕ) = runC ws i := by
  intro ws
  induction ws with
  | nil => intro _ i; rfl
  | cons w ws ih =>
    intro hw i
    obtain ⟨p, b⟩ := w
    have hp : p + 1 < m := hw (p, b) (by simp)
    simp only [List.map_cons, perm, Function.comp, runC]
    rw [ih (fun x hx => hw x (by simp [hx]))]
    cases b
    · rfl
    · simp only [ite_true]; rw [adjSwap_val hp]

/-! ## Transpositions as words -/

/-- The transposition `i ↔ j`. -/
def tsw (i j k : ℕ) : ℕ := if k = i then j else if k = j then i else k

/-- The adjacent-swap word of the transposition `i ↔ i + g`. -/
def tw (i : ℕ) : ℕ → List ℕ
  | 0 => []
  | 1 => [i]
  | g + 2 => i :: tw (i + 1) (g + 1) ++ [i]

theorem runC_false (ws : List ℕ) (k : ℕ) : runC (ws.map (·, false)) k = k := by
  induction ws with
  | nil => rfl
  | cons p ws ih => simp only [List.map_cons, runC, Bool.false_eq_true, ite_false, ih]

theorem tw_run : ∀ (g i k : ℕ), 1 ≤ g → runC ((tw i g).map (·, true)) k = tsw i (i + g) k := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro i k hg
    match g, hg with
    | 1, _ => simp only [tw, List.map_cons, List.map_nil, runC, ite_true, sw, tsw]
    | g + 2, _ =>
      simp only [tw, List.map_cons, List.map_append, List.map_nil, List.cons_append]
      rw [show ((i, true) :: (List.map (·, true) (tw (i + 1) (g + 1)) ++ [(i, true)])) =
        [(i, true)] ++ List.map (·, true) (tw (i + 1) (g + 1)) ++ [(i, true)] by simp]
      rw [runC_append, runC_append, ih (g + 1) (by omega) (i + 1) _ (by omega)]
      simp only [runC, ite_true, sw, tsw]
      split_ifs <;> omega

theorem tw_mem : ∀ (g i p : ℕ), p ∈ tw i g → i ≤ p ∧ p + 1 ≤ i + g := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro i p hp
    match g, hp with
    | 0, hp => simp [tw] at hp
    | 1, hp => simp [tw] at hp; omega
    | g + 2, hp =>
      simp only [tw, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | hp | rfl
      · omega
      · have := ih (g + 1) (by omega) (i + 1) p hp; omega
      · omega

/-! ## Conditional transpositions -/

/-- A conditional transposition `(i, j, enabled)`. -/
abbrev CT := ℕ × ℕ × Bool

/-- Its adjacent-swap word, every swap carrying the control bit. -/
def expand (c : CT) : List (ℕ × Bool) := (tw (min c.1 c.2.1) (max c.1 c.2.1 - min c.1 c.2.1)).map (·, c.2.2)

/-- Run conditional transpositions on one label, in order. -/
def runT : List CT → ℕ → ℕ
  | [], k => k
  | c :: cs, k => runT cs (if c.2.2 then tsw c.1 c.2.1 k else k)

theorem runT_append (cs cs' : List CT) (k : ℕ) : runT (cs ++ cs') k = runT cs' (runT cs k) := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih => simp only [List.cons_append, runT, ih]

theorem tsw_minmax (i j k : ℕ) : tsw (min i j) (max i j) k = tsw i j k := by
  unfold tsw; rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; split_ifs <;> omega

theorem runC_expand (cs : List CT) (k : ℕ) : runC (cs.flatMap expand) k = runT cs k := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨i, j, b⟩ := c
    simp only [List.flatMap_cons, runC_append, runT]
    rw [ih]
    congr 1
    cases b
    · simp only [expand, runC_false, Bool.false_eq_true, ite_false]
    · simp only [expand, ite_true]
      rcases Nat.eq_or_lt_of_le (min_le_max (a := i) (b := j)) with h | h
      · rw [← h, Nat.sub_self]
        have : i = j := by
          rcases le_total i j with h' | h'
          · rw [min_eq_left h', max_eq_right h'] at h; exact h
          · rw [min_eq_right h', max_eq_left h'] at h; exact h.symm
        subst this; simp only [tw, List.map_nil, runC, tsw]
        split_ifs with h1 <;> simp [h1]
      · rw [tw_run _ _ k (by omega), show min i j + (max i j - min i j) = max i j by omega, tsw_minmax]

theorem expand_bound {m : ℕ} (cs : List CT) (hcs : ∀ c ∈ cs, c.1 < m ∧ c.2.1 < m) :
    ∀ x ∈ cs.flatMap expand, x.1 + 1 < m := by
  intro x hx
  simp only [List.mem_flatMap, expand, List.mem_map] at hx
  obtain ⟨c, hc, p, hp, rfl⟩ := hx
  have := tw_mem _ _ _ hp
  have := hcs c hc
  simp only
  have : max c.1 c.2.1 < m := max_lt this.1 this.2
  omega

/-! ## Disjoint enabled transpositions -/

/-- `k` is an endpoint of `c`. -/
def Ends (c : CT) (k : ℕ) : Prop := k = c.1 ∨ k = c.2.1

/-- The enabled transpositions of a list are distinct entries with disjoint endpoints. -/
def Disj (cs : List CT) : Prop :=
  cs.Nodup ∧ ∀ c ∈ cs, ∀ c' ∈ cs, c.2.2 = true → c'.2.2 = true → c ≠ c' → ∀ k, Ends c k → ¬ Ends c' k

theorem runT_fix : ∀ (cs : List CT) (k : ℕ), (∀ c ∈ cs, c.2.2 = true → ¬ Ends c k) → runT cs k = k := by
  intro cs
  induction cs with
  | nil => intro k _; rfl
  | cons c cs ih =>
    intro k hk
    simp only [runT]
    have h1 : (if c.2.2 then tsw c.1 c.2.1 k else k) = k := by
      by_cases hb : c.2.2 = true
      · have := hk c (by simp) hb
        simp only [Ends, not_or] at this
        simp only [hb, ite_true, tsw, this.1, this.2, ite_false]
      · simp [hb]
    rw [h1]; exact ih k (fun c' hc' => hk c' (by simp [hc']))

theorem runT_hit : ∀ (cs : List CT), Disj cs → ∀ c ∈ cs, c.2.2 = true → ∀ k, Ends c k →
    runT cs k = tsw c.1 c.2.1 k := by
  intro cs
  induction cs with
  | nil => intro _ c hc; simp at hc
  | cons c0 cs ih =>
    intro hD c hc hb k hk
    obtain ⟨hnd, hdis⟩ := hD
    have hnd' := List.nodup_cons.mp hnd
    have hD' : Disj cs := ⟨hnd'.2, fun a ha a' ha' => hdis a (by simp [ha]) a' (by simp [ha'])⟩
    simp only [runT]
    by_cases h0 : c0 = c
    · subst h0
      simp only [hb, ite_true]
      apply runT_fix
      intro c' hc' hb'
      have hne : c0 ≠ c' := fun h => hnd'.1 (h ▸ hc')
      apply hdis c0 (by simp) c' (by simp [hc']) hb hb' hne
      unfold Ends tsw at *
      rcases hk with rfl | rfl
      · simp
      · by_cases h : c0.2.1 = c0.1 <;> simp [h]
    · have hc' : c ∈ cs := by
        rcases List.mem_cons.mp hc with h | h
        · exact absurd h.symm h0
        · exact h
      have h1 : (if c0.2.2 then tsw c0.1 c0.2.1 k else k) = k := by
        by_cases hb0 : c0.2.2 = true
        · have := hdis c (by simp [hc']) c0 (by simp) hb hb0 (Ne.symm h0) k hk
          simp only [Ends, not_or] at this
          simp only [hb0, ite_true, tsw, this.1, this.2, ite_false]
        · simp [hb0]
      rw [h1]; exact ih hD' c hc' hb k hk

/-! ## Neighbours on a line -/

/-- `u` is immediately followed by `w` in `π`. -/
def Adj (π : List ℕ) (u w : ℕ) : Prop := ∃ l1 l2, π = l1 ++ u :: w :: l2

theorem adj_nil (u w : ℕ) : ¬ Adj [] u w := by
  rintro ⟨l1, l2, h⟩; cases l1 <;> simp at h

theorem adj_single (x u w : ℕ) : ¬ Adj [x] u w := by
  rintro ⟨l1, l2, h⟩
  rcases l1 with _ | ⟨a, l1⟩
  · simp at h
  · simp only [List.cons_append, List.cons.injEq] at h
    rcases l1 with _ | ⟨b, l1⟩ <;> simp at h

theorem adj_cons (x y : ℕ) (r : List ℕ) (u w : ℕ) :
    Adj (x :: y :: r) u w ↔ (x = u ∧ y = w) ∨ Adj (y :: r) u w := by
  constructor
  · rintro ⟨l1, l2, h⟩
    rcases l1 with _ | ⟨a, l1⟩
    · simp only [List.nil_append, List.cons.injEq] at h
      exact Or.inl ⟨h.1, h.2.1⟩
    · simp only [List.cons_append, List.cons.injEq] at h
      exact Or.inr ⟨l1, l2, h.2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨l1, l2, h⟩)
    · exact ⟨[], r, rfl⟩
    · exact ⟨x :: l1, l2, by rw [h]; rfl⟩

theorem adj_mem {π : List ℕ} {u w : ℕ} (h : Adj π u w) : u ∈ π ∧ w ∈ π := by
  obtain ⟨l1, l2, rfl⟩ := h; simp

theorem succ_iff : ∀ (π : List ℕ), π.Nodup → ∀ u w, (succ? π u = some w ↔ Adj π u w) := by
  intro π
  induction π with
  | nil => intro _ u w; simp [succ?, adj_nil]
  | cons x r ih =>
    intro hnd u w
    rcases r with _ | ⟨y, r⟩
    · simp [succ?, adj_single]
    · rw [adj_cons]
      have hnd' := List.nodup_cons.mp hnd
      simp only [succ?]
      by_cases hx : x = u
      · subst hx
        simp only [ite_true, Option.some.injEq, true_and]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | h)
          · exact h
          · exact absurd (adj_mem h).1 hnd'.1
      · simp only [hx, ite_false, false_and, false_or]
        exact ih hnd'.2 u w

theorem pred_iff : ∀ (π : List ℕ), π.Nodup → ∀ u w, (pred? π w = some u ↔ Adj π u w) := by
  intro π
  induction π with
  | nil => intro _ u w; simp [pred?, adj_nil]
  | cons x r ih =>
    intro hnd u w
    rcases r with _ | ⟨y, r⟩
    · simp [pred?, adj_single]
    · rw [adj_cons]
      have hnd' := List.nodup_cons.mp hnd
      have hnd2 := List.nodup_cons.mp hnd'.2
      simp only [pred?]
      by_cases hy : y = w
      · subst hy
        simp only [ite_true, Option.some.injEq, and_true]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | h)
          · exact h
          · exfalso
            obtain ⟨l1, l2, h⟩ := h
            rcases l1 with _ | ⟨a, l1⟩
            · simp only [List.nil_append, List.cons.injEq] at h
              exact hnd2.1 (by rw [h.2]; simp)
            · simp only [List.cons_append, List.cons.injEq] at h
              exact hnd2.1 (by rw [h.2]; simp)
      · simp only [hy, ite_false, and_false, false_or]
        exact ih hnd'.2 u w

/-! ## The operations of the walk as conditional transpositions -/

/-- The label of `(v, d, f)`. -/
def lab (v d f : ℕ) : ℕ := 4 * v + 2 * d + f

/-- The label of a token. -/
def enc (t : Tok) : ℕ := lab t.v t.d t.f

/-- A token on `n` vertices. -/
def Valid (n : ℕ) (t : Tok) : Prop := t.v < n ∧ t.d ≤ 1 ∧ t.f ≤ 1

/-- The edge moves: `(u,0,f) ↔ (w,1,f)` for every possible edge `u → w`, enabled if it is on the line. -/
def opEdges (n : ℕ) (π : List ℕ) : List CT :=
  (List.range n ×ˢ (List.range n ×ˢ List.range 2)).map
    (fun x => (lab x.1 0 x.2.2, lab x.2.1 1 x.2.2, decide (succ? π x.1 = some x.2.1)))

/-- Flip every direction bit. -/
def opFlip (n : ℕ) : List CT :=
  (List.range n ×ˢ List.range 2).map (fun x => (lab x.1 0 x.2, lab x.1 1 x.2, true))

/-- Toggle the flag at `(b, 0)`. -/
def opToggle (n b : ℕ) : List CT :=
  (List.range n).map (fun v => (lab v 0 0, lab v 0 1, decide (v = b)))

/-- Swap vertices `0` and `a`. -/
def opSwapV (n a : ℕ) : List CT :=
  (List.range n ×ˢ (List.range 2 ×ˢ List.range 2)).map
    (fun x => (lab 0 x.2.1 x.2.2, lab x.1 x.2.1 x.2.2, decide (x.1 = a ∧ x.1 ≠ 0)))

theorem tsw_left (i j : ℕ) : tsw i j i = j := by simp [tsw]
theorem tsw_right (i j : ℕ) : tsw i j j = i := by unfold tsw; split_ifs <;> omega

theorem mem_opEdges {n : ℕ} {π : List ℕ} {c : CT} :
    c ∈ opEdges n π ↔ ∃ u w f, u < n ∧ w < n ∧ f < 2 ∧
      c = (lab u 0 f, lab w 1 f, decide (succ? π u = some w)) := by
  simp only [opEdges, List.mem_map]
  constructor
  · rintro ⟨⟨u, w, f⟩, hx, rfl⟩
    rw [List.mem_product, List.mem_product, List.mem_range, List.mem_range, List.mem_range] at hx
    exact ⟨u, w, f, hx.1, hx.2.1, hx.2.2, rfl⟩
  · rintro ⟨u, w, f, hu, hw, hf, rfl⟩
    refine ⟨⟨u, w, f⟩, ?_, rfl⟩
    rw [List.mem_product, List.mem_product, List.mem_range, List.mem_range, List.mem_range]
    exact ⟨hu, hw, hf⟩

theorem disj_edges (n : ℕ) (π : List ℕ) (hnd : π.Nodup) : Disj (opEdges n π) := by
  refine ⟨?_, ?_⟩
  · apply List.Nodup.map_on _ (List.nodup_range.product (List.nodup_range.product List.nodup_range))
    rintro ⟨u, w, f⟩ hx ⟨u', w', f'⟩ hy h
    rw [List.mem_product, List.mem_product, List.mem_range, List.mem_range, List.mem_range] at hx hy
    simp only [Prod.mk.injEq, lab] at h
    obtain ⟨h1, h2, -⟩ := h
    have : f = f' := by omega
    subst this
    simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, trivial⟩
  · intro c hc c' hc' hb hb' hne k hk hk'
    obtain ⟨u, w, f, hu, hw, hf, rfl⟩ := mem_opEdges.mp hc
    obtain ⟨u', w', f', hu', hw', hf', rfl⟩ := mem_opEdges.mp hc'
    simp only [decide_eq_true_eq] at hb hb'
    simp only [Ends, lab] at hk hk'
    apply hne
    rcases hk with rfl | rfl <;> rcases hk' with h | h
    · have e1 : u = u' := by omega
      have e2 : f = f' := by omega
      subst e1; subst e2
      rw [hb] at hb'; cases hb'; rfl
    · omega
    · omega
    · have e1 : w = w' := by omega
      have e2 : f = f' := by omega
      subst e1; subst e2
      have a1 := (pred_iff π hnd u w).mpr ((succ_iff π hnd u w).mp hb)
      have a2 := (pred_iff π hnd u' w).mpr ((succ_iff π hnd u' w).mp hb')
      rw [a1] at a2; cases a2; rfl

theorem edges_run (n : ℕ) (π : List ℕ) (hnd : π.Nodup) (hπ : ∀ v ∈ π, v < n) (t : Tok) (ht : Valid n t) :
    runT (opEdges n π) (enc t) = enc (edges π t) ∧ Valid n (edges π t) := by
  obtain ⟨v, d, f⟩ := t
  obtain ⟨hv, hd, hf⟩ := ht
  simp only at hv hd hf
  have hD := disj_edges n π hnd
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · cases hs : succ? π v with
    | some w =>
      have hw : w < n := hπ w (adj_mem ((succ_iff π hnd v w).mp hs)).2
      have hmem : (lab v 0 f, lab w 1 f, true) ∈ opEdges n π :=
        mem_opEdges.mpr ⟨v, w, f, hv, hw, by omega, by simp [hs]⟩
      have := runT_hit _ hD _ hmem rfl (lab v 0 f) (Or.inl rfl)
      simp only [edges, hs, ite_true]
      refine ⟨?_, hw, by norm_num, hf⟩
      rw [show enc ⟨v, 0, f⟩ = lab v 0 f from rfl, this, tsw_left]; rfl
    | none =>
      simp only [edges, hs, ite_true]
      refine ⟨runT_fix _ _ (fun c hc hb hk => ?_), hv, hd, hf⟩
      obtain ⟨u, w, f', hu, hw, hf', rfl⟩ := mem_opEdges.mp hc
      simp only [decide_eq_true_eq] at hb
      simp only [Ends, enc, lab] at hk
      rcases hk with h | h
      · have e1 : v = u := by omega
        subst e1; rw [hs] at hb; cases hb
      · omega
  · cases hp : pred? π v with
    | some u =>
      have ha := (pred_iff π hnd u v).mp hp
      have hs := (succ_iff π hnd u v).mpr ha
      have hu : u < n := hπ u (adj_mem ha).1
      have hmem : (lab u 0 f, lab v 1 f, true) ∈ opEdges n π :=
        mem_opEdges.mpr ⟨u, v, f, hu, hv, by omega, by simp [hs]⟩
      have := runT_hit _ hD _ hmem rfl (lab v 1 f) (Or.inr rfl)
      simp only [edges, hp, show (1 : ℕ) ≠ 0 by norm_num, ite_false]
      refine ⟨?_, hu, by norm_num, hf⟩
      rw [show enc ⟨v, 1, f⟩ = lab v 1 f from rfl, this, tsw_right]; rfl
    | none =>
      simp only [edges, hp, show (1 : ℕ) ≠ 0 by norm_num, ite_false]
      refine ⟨runT_fix _ _ (fun c hc hb hk => ?_), hv, hd, hf⟩
      obtain ⟨u, w, f', hu, hw, hf', rfl⟩ := mem_opEdges.mp hc
      simp only [decide_eq_true_eq] at hb
      simp only [Ends, enc, lab] at hk
      rcases hk with h | h
      · omega
      · have e1 : v = w := by omega
        subst e1
        have := (pred_iff π hnd u v).mpr ((succ_iff π hnd u v).mp hb)
        rw [hp] at this; cases this

theorem lab_inj {u d f u' d' f' : ℕ} (hd : d < 2) (hf : f < 2) (hd' : d' < 2) (hf' : f' < 2)
    (h : lab u d f = lab u' d' f') : u = u' ∧ d = d' ∧ f = f' := by
  unfold lab at h; omega

theorem mem_opFlip {n : ℕ} {c : CT} :
    c ∈ opFlip n ↔ ∃ v f, v < n ∧ f < 2 ∧ c = (lab v 0 f, lab v 1 f, true) := by
  simp only [opFlip, List.mem_map]
  constructor
  · rintro ⟨⟨v, f⟩, hx, rfl⟩
    rw [List.mem_product, List.mem_range, List.mem_range] at hx
    exact ⟨v, f, hx.1, hx.2, rfl⟩
  · rintro ⟨v, f, hv, hf, rfl⟩
    refine ⟨⟨v, f⟩, ?_, rfl⟩
    rw [List.mem_product, List.mem_range, List.mem_range]
    exact ⟨hv, hf⟩

theorem mem_opToggle {n b : ℕ} {c : CT} :
    c ∈ opToggle n b ↔ ∃ v, v < n ∧ c = (lab v 0 0, lab v 0 1, decide (v = b)) := by
  simp only [opToggle, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩

theorem mem_opSwapV {n a : ℕ} {c : CT} :
    c ∈ opSwapV n a ↔ ∃ v d f, v < n ∧ d < 2 ∧ f < 2 ∧
      c = (lab 0 d f, lab v d f, decide (v = a ∧ v ≠ 0)) := by
  simp only [opSwapV, List.mem_map]
  constructor
  · rintro ⟨⟨v, d, f⟩, hx, rfl⟩
    rw [List.mem_product, List.mem_product, List.mem_range, List.mem_range, List.mem_range] at hx
    exact ⟨v, d, f, hx.1, hx.2.1, hx.2.2, rfl⟩
  · rintro ⟨v, d, f, hv, hd, hf, rfl⟩
    refine ⟨⟨v, d, f⟩, ?_, rfl⟩
    rw [List.mem_product, List.mem_product, List.mem_range, List.mem_range, List.mem_range]
    exact ⟨hv, hd, hf⟩

theorem disj_flip (n : ℕ) : Disj (opFlip n) := by
  refine ⟨?_, ?_⟩
  · apply List.Nodup.map_on _ (List.nodup_range.product List.nodup_range)
    rintro ⟨v, f⟩ hx ⟨v', f'⟩ hy h
    rw [List.mem_product, List.mem_range, List.mem_range] at hx hy
    simp only [Prod.mk.injEq] at h
    obtain ⟨e1, e2, e3⟩ := lab_inj (by norm_num) hx.2 (by norm_num) hy.2 h.1
    simp only [Prod.mk.injEq]; exact ⟨e1, e3⟩
  · intro c hc c' hc' _ _ hne k hk hk'
    obtain ⟨v, f, hv, hf, rfl⟩ := mem_opFlip.mp hc
    obtain ⟨v', f', hv', hf', rfl⟩ := mem_opFlip.mp hc'
    apply hne
    simp only [Ends] at hk hk'
    rcases hk with rfl | rfl <;> rcases hk' with h | h
    · obtain ⟨e1, -, e3⟩ := lab_inj (by norm_num) hf (by norm_num) hf' h; subst e1; subst e3; rfl
    · obtain ⟨-, e2, -⟩ := lab_inj (by norm_num) hf (by norm_num) hf' h; exact absurd e2 (by norm_num)
    · obtain ⟨-, e2, -⟩ := lab_inj (by norm_num) hf (by norm_num) hf' h; exact absurd e2 (by norm_num)
    · obtain ⟨e1, -, e3⟩ := lab_inj (by norm_num) hf (by norm_num) hf' h; subst e1; subst e3; rfl

theorem disj_toggle (n b : ℕ) : Disj (opToggle n b) := by
  refine ⟨?_, ?_⟩
  · apply List.Nodup.map_on _ List.nodup_range
    intro v _ v' _ h
    simp only [Prod.mk.injEq] at h
    exact (lab_inj (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1).1
  · intro c hc c' hc' hb hb' hne k hk hk'
    obtain ⟨v, hv, rfl⟩ := mem_opToggle.mp hc
    obtain ⟨v', hv', rfl⟩ := mem_opToggle.mp hc'
    simp only [decide_eq_true_eq] at hb hb'
    subst hb; subst hb'; exact hne rfl

theorem disj_swapV (n a : ℕ) : Disj (opSwapV n a) := by
  refine ⟨?_, ?_⟩
  · apply List.Nodup.map_on _ (List.nodup_range.product (List.nodup_range.product List.nodup_range))
    rintro ⟨v, d, f⟩ hx ⟨v', d', f'⟩ hy h
    rw [List.mem_product, List.mem_product, List.mem_range, List.mem_range, List.mem_range] at hx hy
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, e2, e3⟩ := lab_inj hx.2.1 hx.2.2 hy.2.1 hy.2.2 h.1
    subst e2; subst e3
    obtain ⟨e1, -, -⟩ := lab_inj hx.2.1 hx.2.2 hy.2.1 hy.2.2 h.2.1
    subst e1; rfl
  · intro c hc c' hc' hb hb' hne k hk hk'
    obtain ⟨v, d, f, hv, hd, hf, rfl⟩ := mem_opSwapV.mp hc
    obtain ⟨v', d', f', hv', hd', hf', rfl⟩ := mem_opSwapV.mp hc'
    simp only [decide_eq_true_eq] at hb hb'
    obtain ⟨rfl, ha⟩ := hb
    obtain ⟨rfl, -⟩ := hb'
    apply hne
    simp only [Ends] at hk hk'
    rcases hk with rfl | rfl <;> rcases hk' with h | h
    · obtain ⟨-, e2, e3⟩ := lab_inj hd hf hd' hf' h; subst e2; subst e3; rfl
    · exact absurd (lab_inj hd hf hd' hf' h).1.symm ha
    · exact absurd (lab_inj hd hf hd' hf' h).1 ha
    · obtain ⟨-, e2, e3⟩ := lab_inj hd hf hd' hf' h; subst e2; subst e3; rfl

theorem flip_run (n : ℕ) (t : Tok) (ht : Valid n t) :
    runT (opFlip n) (enc t) = enc (flip t) ∧ Valid n (flip t) := by
  obtain ⟨v, d, f⟩ := t
  obtain ⟨hv, hd, hf⟩ := ht
  simp only at hv hd hf
  have hmem : (lab v 0 f, lab v 1 f, true) ∈ opFlip n := mem_opFlip.mpr ⟨v, f, hv, by omega, rfl⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · have := runT_hit _ (disj_flip n) _ hmem rfl (lab v 0 f) (Or.inl rfl)
    refine ⟨?_, hv, by simp [Ord.flip], hf⟩
    rw [show enc ⟨v, 0, f⟩ = lab v 0 f from rfl, this, tsw_left]; rfl
  · have := runT_hit _ (disj_flip n) _ hmem rfl (lab v 1 f) (Or.inr rfl)
    refine ⟨?_, hv, by simp [Ord.flip], hf⟩
    rw [show enc ⟨v, 1, f⟩ = lab v 1 f from rfl, this, tsw_right]; rfl

theorem toggle_run (n b : ℕ) (t : Tok) (ht : Valid n t) :
    runT (opToggle n b) (enc t) = enc (toggle b t) ∧ Valid n (toggle b t) := by
  obtain ⟨v, d, f⟩ := t
  obtain ⟨hv, hd, hf⟩ := ht
  simp only at hv hd hf
  by_cases h : v = b ∧ d = 0
  · obtain ⟨rfl, rfl⟩ := h
    have hmem : (lab v 0 0, lab v 0 1, true) ∈ opToggle n v := mem_opToggle.mpr ⟨v, hv, by simp⟩
    simp only [toggle, and_self, ite_true]
    refine ⟨?_, hv, Nat.zero_le _, Nat.sub_le 1 f⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hf with rfl | rfl
    · have := runT_hit _ (disj_toggle n v) _ hmem rfl (lab v 0 0) (Or.inl rfl)
      rw [show enc ⟨v, 0, 0⟩ = lab v 0 0 from rfl, this, tsw_left]; rfl
    · have := runT_hit _ (disj_toggle n v) _ hmem rfl (lab v 0 1) (Or.inr rfl)
      rw [show enc ⟨v, 0, 1⟩ = lab v 0 1 from rfl, this, tsw_right]; rfl
  · simp only [toggle, h, ite_false]
    refine ⟨runT_fix _ _ (fun c hc hb hk => ?_), hv, hd, hf⟩
    obtain ⟨v', hv', rfl⟩ := mem_opToggle.mp hc
    simp only [decide_eq_true_eq] at hb
    subst hb
    simp only [Ends, enc] at hk
    rcases hk with e | e
    · obtain ⟨e1, e2, -⟩ := lab_inj (by omega) (by omega) (by norm_num) (by norm_num) e; exact h ⟨e1, e2⟩
    · obtain ⟨e1, e2, -⟩ := lab_inj (by omega) (by omega) (by norm_num) (by norm_num) e; exact h ⟨e1, e2⟩

theorem swapV_run (n a : ℕ) (ha : a < n) (t : Tok) (ht : Valid n t) :
    runT (opSwapV n a) (enc t) = enc ⟨swapV a t.v, t.d, t.f⟩ ∧ Valid n ⟨swapV a t.v, t.d, t.f⟩ := by
  obtain ⟨v, d, f⟩ := t
  obtain ⟨hv, hd, hf⟩ := ht
  simp only at hv hd hf ⊢
  have hfix : (∀ c ∈ opSwapV n a, c.2.2 = true → ¬ Ends c (enc ⟨v, d, f⟩)) → v ≠ 0 ∧ v ≠ a ∨ a = 0 →
      runT (opSwapV n a) (enc ⟨v, d, f⟩) = enc ⟨v, d, f⟩ := fun h _ => runT_fix _ _ h
  by_cases h0 : v = 0
  · subst h0
    by_cases ha0 : a = 0
    · subst ha0
      refine ⟨?_, by simp [swapV]; omega, hd, hf⟩
      rw [show swapV 0 0 = 0 by simp [swapV]]
      apply runT_fix; intro c hc hb
      obtain ⟨v', d', f', -, -, -, rfl⟩ := mem_opSwapV.mp hc
      simp only [decide_eq_true_eq] at hb; exact absurd hb.1 hb.2
    · have hmem : (lab 0 d f, lab a d f, true) ∈ opSwapV n a :=
        mem_opSwapV.mpr ⟨a, d, f, ha, by omega, by omega, by simp [ha0]⟩
      have := runT_hit _ (disj_swapV n a) _ hmem rfl (lab 0 d f) (Or.inl rfl)
      refine ⟨?_, by simp [swapV]; exact ha, hd, hf⟩
      rw [show enc ⟨0, d, f⟩ = lab 0 d f from rfl, this, tsw_left]; simp [swapV, enc]
  · by_cases hva : v = a
    · subst hva
      have hmem : (lab 0 d f, lab v d f, true) ∈ opSwapV n v :=
        mem_opSwapV.mpr ⟨v, d, f, hv, by omega, by omega, by simp [h0]⟩
      have := runT_hit _ (disj_swapV n v) _ hmem rfl (lab v d f) (Or.inr rfl)
      refine ⟨?_, by simp [swapV, h0]; omega, hd, hf⟩
      rw [show enc ⟨v, d, f⟩ = lab v d f from rfl, this, tsw_right]; simp [swapV, enc, h0]
    · have e : swapV a v = v := by simp [swapV, h0, hva]
      rw [e]
      refine ⟨runT_fix _ _ (fun c hc hb hk => ?_), hv, hd, hf⟩
      obtain ⟨v', d', f', -, hd', hf', rfl⟩ := mem_opSwapV.mp hc
      simp only [decide_eq_true_eq] at hb
      obtain ⟨rfl, -⟩ := hb
      simp only [Ends, enc] at hk
      rcases hk with e | e
      · exact h0 (lab_inj (by omega) (by omega) hd' hf' e).1
      · exact hva (lab_inj (by omega) (by omega) hd' hf' e).1

/-! ## The whole walk as one word -/

/-- One forward round: edge move, flip, toggle. -/
def roundOps (n : ℕ) (π : List ℕ) (b : ℕ) : List CT := opEdges n π ++ opFlip n ++ opToggle n b

/-- One uncomputation round: flip, edge move. -/
def undoOps (n : ℕ) (π : List ℕ) : List CT := opFlip n ++ opEdges n π

/-- The walk on `n` vertices as conditional transpositions. -/
def wordOps (n : ℕ) (π : List ℕ) (a b : ℕ) : List CT :=
  opSwapV n a ++ (List.replicate n (roundOps n π b)).flatten ++ (List.replicate n (undoOps n π)).flatten ++
    opSwapV n a

theorem runT_replicate (ops : List CT) (g : Tok → Tok) (V : Tok → Prop)
    (h : ∀ t, V t → runT ops (enc t) = enc (g t) ∧ V (g t)) :
    ∀ k t, V t → runT (List.replicate k ops).flatten (enc t) = enc (g^[k] t) ∧ V (g^[k] t) := by
  intro k
  induction k with
  | zero => intro t ht; exact ⟨rfl, ht⟩
  | succ k ih =>
    intro t ht
    rw [List.replicate_succ, List.flatten_cons, runT_append, (h t ht).1, Function.iterate_succ_apply]
    exact ih (g t) (h t ht).2

theorem rounds_iter (π : List ℕ) (b : ℕ) : ∀ k t, rounds π b k t = (fun t => toggle b (flip (edges π t)))^[k] t := by
  intro k; induction k with
  | zero => intro t; rfl
  | succ k ih => intro t; simp only [rounds, Function.iterate_succ_apply, ih]

theorem undo_iter (π : List ℕ) : ∀ k t, undo π k t = (fun t => edges π (flip t))^[k] t := by
  intro k; induction k with
  | zero => intro t; rfl
  | succ k ih => intro t; simp only [undo, Function.iterate_succ_apply, ih]

/-- **The walk as a word**: on a line through `n` vertices, the selected transpositions carry label `0` (the
token `(0,0,0)`) to the label of the walk's result. -/
theorem walk_word (n : ℕ) (π : List ℕ) (hnd : π.Nodup) (hl : π.length = n) (hπ : ∀ v ∈ π, v < n)
    (a b : ℕ) (ha : a < n) : runT (wordOps n π a b) 0 = enc (walk π a b) := by
  have hn : 0 < n := by omega
  have hround : ∀ t, Valid n t → runT (roundOps n π b) (enc t) = enc (toggle b (flip (edges π t))) ∧
      Valid n (toggle b (flip (edges π t))) := by
    intro t ht
    obtain ⟨e1, v1⟩ := edges_run n π hnd hπ t ht
    obtain ⟨e2, v2⟩ := flip_run n _ v1
    obtain ⟨e3, v3⟩ := toggle_run n b _ v2
    refine ⟨?_, v3⟩
    rw [roundOps, runT_append, runT_append, e1, e2, e3]
  have hundo : ∀ t, Valid n t → runT (undoOps n π) (enc t) = enc (edges π (flip t)) ∧
      Valid n (edges π (flip t)) := by
    intro t ht
    obtain ⟨e1, v1⟩ := flip_run n t ht
    obtain ⟨e2, v2⟩ := edges_run n π hnd hπ _ v1
    exact ⟨by rw [undoOps, runT_append, e1, e2], v2⟩
  have h0 : Valid n ⟨0, 0, 0⟩ := ⟨hn, by norm_num, by norm_num⟩
  obtain ⟨s1, w1⟩ := swapV_run n a ha ⟨0, 0, 0⟩ h0
  set t1 : Tok := ⟨swapV a 0, 0, 0⟩
  obtain ⟨s2, w2⟩ := runT_replicate _ _ _ hround n t1 w1
  obtain ⟨s3, w3⟩ := runT_replicate _ _ _ hundo n _ w2
  obtain ⟨s4, -⟩ := swapV_run n a ha _ w3
  rw [show (0 : ℕ) = enc ⟨0, 0, 0⟩ from rfl, wordOps, runT_append, runT_append, runT_append, s1, s2, s3, s4]
  simp only [walk, hl, rounds_iter, undo_iter, t1]

/-- **ORD as a word**: the token ends at label `1` if `a` precedes `b` on the line and at label `0` otherwise. -/
theorem ord_word (n : ℕ) (π : List ℕ) (hnd : π.Nodup) (hl : π.length = n) (hπ : ∀ v ∈ π, v < n)
    (a b : ℕ) (ha : a ∈ π) (hb : b ∈ π) :
    runT (wordOps n π a b) 0 = if precedes π a b then 1 else 0 := by
  rw [walk_word n π hnd hl hπ a b (hπ a ha), walk_correct π hnd b a ha hb]
  simp only [enc, lab]; split_ifs <;> rfl

/-! ## Positions that do not depend on the input -/

/-- The adjacent swap positions of a transposition. -/
def twq (q : ℕ × ℕ) : List ℕ := tw (min q.1 q.2) (max q.1 q.2 - min q.1 q.2)

theorem expand_fst (cs : List CT) :
    (cs.flatMap expand).map Prod.fst = (cs.map fun c => (c.1, c.2.1)).flatMap twq := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, ih, expand, twq, List.map_map]
    congr 1
    simp [Function.comp_def]

theorem wordOps_ends (n : ℕ) (π : List ℕ) (a b : ℕ) :
    (wordOps n π a b).map (fun c => (c.1, c.2.1)) = (wordOps n [] 0 0).map (fun c => (c.1, c.2.1)) := by
  simp only [wordOps, roundOps, undoOps, opEdges, opFlip, opToggle, opSwapV, List.map_append, List.map_flatten,
    List.map_replicate, List.map_map, Function.comp_def]

/-- The swap positions of the ORD word on `n` vertices. -/
def wordPos (n : ℕ) : List ℕ := ((wordOps n [] 0 0).map fun c => (c.1, c.2.1)).flatMap twq

/-- The control bits of the ORD word for the instance `(π, a, b)`. -/
def ordBits (n : ℕ) (π : List ℕ) (a b : ℕ) : List Bool := ((wordOps n π a b).flatMap expand).map Prod.snd

theorem wordPos_eq (n : ℕ) (π : List ℕ) (a b : ℕ) :
    ((wordOps n π a b).flatMap expand).map Prod.fst = wordPos n := by
  rw [expand_fst, wordOps_ends]; rfl

theorem ordBits_length (n : ℕ) (π : List ℕ) (a b : ℕ) : (ordBits n π a b).length = (wordPos n).length := by
  rw [← wordPos_eq n π a b, ordBits, List.length_map, List.length_map]

theorem wordOps_bound (n : ℕ) (π : List ℕ) (a b : ℕ) : ∀ c ∈ wordOps n π a b, c.1 < 4 * n ∧ c.2.1 < 4 * n := by
  intro c hc
  have key : ∀ v d f, v < n → d < 2 → f < 2 → lab v d f < 4 * n := by intro v d f hv hd hf; unfold lab; omega
  simp only [wordOps, roundOps, undoOps, List.mem_append, List.mem_flatten, List.mem_replicate] at hc
  rcases hc with ((h | ⟨l, ⟨-, rfl⟩, h⟩) | ⟨l, ⟨-, rfl⟩, h⟩) | h
  · obtain ⟨v, d, f, hv, hd, hf, rfl⟩ := mem_opSwapV.mp h
    exact ⟨key 0 d f (by omega) hd hf, key v d f hv hd hf⟩
  · simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · obtain ⟨u, w, f, hu, hw, hf, rfl⟩ := mem_opEdges.mp h
      exact ⟨key u 0 f hu (by norm_num) hf, key w 1 f hw (by norm_num) hf⟩
    · obtain ⟨v, f, hv, hf, rfl⟩ := mem_opFlip.mp h
      exact ⟨key v 0 f hv (by norm_num) hf, key v 1 f hv (by norm_num) hf⟩
    · obtain ⟨v, hv, rfl⟩ := mem_opToggle.mp h
      exact ⟨key v 0 0 hv (by norm_num) (by norm_num), key v 0 1 hv (by norm_num) (by norm_num)⟩
  · simp only [List.mem_append] at h
    rcases h with h | h
    · obtain ⟨v, f, hv, hf, rfl⟩ := mem_opFlip.mp h
      exact ⟨key v 0 f hv (by norm_num) hf, key v 1 f hv (by norm_num) hf⟩
    · obtain ⟨u, w, f, hu, hw, hf, rfl⟩ := mem_opEdges.mp h
      exact ⟨key u 0 f hu (by norm_num) hf, key w 1 f hw (by norm_num) hf⟩
  · obtain ⟨v, d, f, hv, hd, hf, rfl⟩ := mem_opSwapV.mp h
    exact ⟨key 0 d f (by omega) hd hf, key v d f hv hd hf⟩

theorem wordPos_bound (n : ℕ) : ∀ p ∈ wordPos n, p + 1 < 4 * n := by
  intro p hp
  rw [← wordPos_eq n [] 0 0] at hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  exact expand_bound _ (wordOps_bound n [] 0 0) x hx

/-- **ORD as a permutation word**: the label map of the ORD word, with the instance's control bits, sends label `0`
to label `1` if `a` precedes `b` and to label `0` otherwise. -/
theorem ord_perm (n : ℕ) (π : List ℕ) (hnd : π.Nodup) (hl : π.length = n) (hπ : ∀ v ∈ π, v < n)
    (a b : ℕ) (ha : a ∈ π) (hb : b ∈ π) (i0 : Fin (4 * n)) (hi0 : (i0 : ℕ) = 0) :
    ((perm (4 * n) (wordPos n) (ordBits n π a b) i0 : Fin (4 * n)) : ℕ) = if precedes π a b then 1 else 0 := by
  have := perm_val ((wordOps n π a b).flatMap expand) (expand_bound _ (wordOps_bound n π a b)) i0
  rw [wordPos_eq] at this
  rw [ordBits, this, runC_expand, hi0, ord_word n π hnd hl hπ a b ha hb]

/-! ## Length of the word -/

theorem tw_length_le : ∀ (g i : ℕ), (tw i g).length ≤ 2 * g := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro i
    match g with
    | 0 => simp [tw]
    | 1 => simp [tw]
    | g + 2 =>
      simp only [tw, List.length_cons, List.length_append, List.length_nil]
      have := ih (g + 1) (by omega) (i + 1); omega

theorem wordOps_length (n : ℕ) (π : List ℕ) (a b : ℕ) :
    (wordOps n π a b).length = 4 * n ^ 3 + 5 * n ^ 2 + 8 * n := by
  simp only [wordOps, roundOps, undoOps, opEdges, opFlip, opToggle, opSwapV, List.length_append, List.length_map,
    List.length_product, List.length_range, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  ring

/-- The ORD word on `n` vertices has at most `8n(4n³ + 5n² + 8n)` adjacent swaps. -/
theorem wordPos_length (n : ℕ) : (wordPos n).length ≤ 8 * n * (4 * n ^ 3 + 5 * n ^ 2 + 8 * n) := by
  rw [wordPos, List.length_flatMap]
  have hb : ∀ x ∈ ((wordOps n [] 0 0).map fun c => (c.1, c.2.1)).map (fun q => (twq q).length), x ≤ 8 * n := by
    intro x hx
    simp only [List.map_map, List.mem_map, Function.comp_def] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    have h1 := wordOps_bound n [] 0 0 c hc
    have h2 := tw_length_le (max c.1 c.2.1 - min c.1 c.2.1) (min c.1 c.2.1)
    have h3 : max c.1 c.2.1 < 4 * n := max_lt h1.1 h1.2
    simp only [twq]; omega
  have := List.sum_le_length_nsmul _ _ hb
  simp only [List.length_map, wordOps_length, smul_eq_mul] at this
  linarith

/-! ## ORD reduces to Collatz parity prediction -/

/-- **Theorem (Section 6)**, from estimate (1) and the unequal-exponent estimate: for every `n`, one 2-adic seed
family `c0 + selSum δs bits` and one step count `T` (chosen from `n` alone) decide ORD on `n` vertices: for every
line `π` through the vertices `0, …, n−1` and vertices `a`, `b` on it, the instance's control bits select a seed whose
parity after `T` steps (with any high-order part `H`) is `1` if `a` precedes `b` and `0` otherwise.  The word has
`O(n⁴)` swaps, and `T` is linear in its length times the per-swap cost. -/
theorem ord_hard (C0 CU : ℝ) (hC0 : 0 ≤ C0) (hcoal : Coalescence C0) (hCU : 0 ≤ CU) (hU : CoalescenceU CU) :
    ∃ K : ℕ, 17 ≤ K ∧ ∃ w0 : ℕ, ∀ w, w0 ≤ w → ∀ n, 1 ≤ n → 8 * n ≤ w →
      ∃ (T : ℕ) (c0 : Z2) (δs : List Z2), δs.length = (wordPos n).length ∧
        T ≤ (wordPos n).length * draftCost K w + 2 + Nat.log 2 ((4 * n + 1) * (w ^ 20 * Lw K w ^ 4) ^ 30) ∧
        ∀ (π : List ℕ), π.Nodup → π.length = n → (∀ v ∈ π, v < n) → ∀ a b, a ∈ π → b ∈ π → ∀ H : Z2,
          par (Tn T (3 ^ ((w ^ 20 * Lw K w ^ 4) ^ 30) * (c0 + selSum δs (ordBits n π a b) + 2 ^ (T + 1) * H))) =
            if precedes π a b then 1 else 0 := by
  obtain ⟨K, hK, w0, hw0⟩ := theorem1_draft C0 CU hC0 hcoal hCU hU
  refine ⟨K, hK, w0, fun w hw n hn hnw => ?_⟩
  have hm : 1 < 4 * n := by omega
  obtain ⟨T, c0, δs, hlen, hT, hpar⟩ := hw0 w hw (4 * n) (by omega) (wordPos n) (wordPos_bound n)
    ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, hm⟩ (by simp [Fin.ext_iff])
  refine ⟨T, c0, δs, hlen, hT, fun π hnd hl hπ a b ha hb H => ?_⟩
  have hP := ord_perm n π hnd hl hπ a b ha hb ⟨0, by omega⟩ rfl
  obtain ⟨h0, h1⟩ := hpar (ordBits n π a b) (ordBits_length n π a b) H
  simp only [zero_add, one_mul] at h0 h1
  by_cases hp : precedes π a b = true
  · simp only [hp, ↓reduceIte] at hP ⊢; exact h1 (Fin.ext hP)
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hP ⊢; exact h0 (Fin.ext hP)

end Collatz.Adic
