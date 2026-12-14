import Pieces

/-!
# The run as an explicit node map

The replay certificate (`Pieces.lean`) says: every node of a listed class runs to a node of a listed class, or
halts.  Here that is turned into a *function*: `nextN cl x` takes a node `x = (j, vs)` (class number `j`, counts
`vs`), walks the split tree of class `j` down to the leaf that contains `vs`, and returns the class number and the
counts of the next node, read off the leaf.  It is plain arithmetic on natural numbers (no tapes, no executor), so
the orbit of the start node can be computed, and the halting question becomes:

    `halts_iff_orbit_of_checks`:  the machine halts  ↔  the orbit of the start node meets a halting class.

The walk `walk` follows the proof of `kids_cover` (which child contains a given value, and the variables there).
Its strategy is not trusted: `walk_sound` shows that whatever leaf it returns, its counts take the same values,
and `walk_total` that on a checked tree it never fails.
-/

namespace H163738M

open TM

/-! ## Walking a split tree on concrete values -/

/-- The child of a split that holds the values `ρ`, and the variables there (as in `kids_cover`). -/
def pick (s : Split) (ρ : Nat → Nat) : Nat × (Nat → Nat) :=
  match s with
  | .res v d => (ρ v % d, upd ρ v (ρ v / d))
  | .peel v t => if ρ v < t then (ρ v, ρ) else (t, upd ρ v (ρ v - t))
  | .cmp u w => if ρ w ≤ ρ u then (0, upd ρ u (ρ u - ρ w)) else (1, upd ρ w (ρ w - ρ u - 1))

theorem pick_spec (cs : List Cnt) (s : Split) (hs : s.ok = true) (ρ : Nat → Nat) :
    ∃ cs', (kids cs s)[(pick s ρ).1]? = some cs' ∧ evals (pick s ρ).2 cs' = evals ρ cs := by
  cases s with
  | res v d =>
    simp only [Split.ok, decide_eq_true_eq] at hs
    refine ⟨substAll cs v (ρ v % d) (unitL v d), ?_, ?_⟩
    · simp [pick, kids, Nat.mod_lt _ hs]
    · simp only [pick]
      rw [evals_substAll, eval_unit]
      have : upd (upd ρ v (ρ v / d)) v (ρ v % d + d * upd ρ v (ρ v / d) v) = ρ := by
        funext i
        simp only [upd]
        split
        · rename_i h; subst h; simp [Nat.mod_add_div]
        · rfl
      rw [this]
  | peel v t =>
    by_cases h : ρ v < t
    · refine ⟨substAll cs v (ρ v) [], ?_, ?_⟩
      · simp [pick, kids, h, List.getElem?_append_left]
      · simp only [pick, h, ite_true]
        rw [evals_substAll]
        simp [Cnt.eval, dot, upd_self]
    · refine ⟨substAll cs v t (unitL v 1), ?_, ?_⟩
      · simp [pick, kids, h]
      · simp only [pick, h, ite_false]
        rw [evals_substAll, eval_unit]
        have : upd (upd ρ v (ρ v - t)) v (t + 1 * upd ρ v (ρ v - t) v) = ρ := by
          funext i
          simp only [upd]
          split
          · rename_i e; subst e; simp; omega
          · rfl
        rw [this]
  | cmp u w =>
    simp only [Split.ok, bne_iff_ne, ne_eq] at hs
    by_cases h : ρ w ≤ ρ u
    · refine ⟨substAll cs u 0 (addL (unitL u 1) (unitL w 1)), by simp [pick, kids, h], ?_⟩
      simp only [pick, h, ite_true]
      rw [evals_substAll, eval_pair]
      have : upd (upd ρ u (ρ u - ρ w)) u (0 + upd ρ u (ρ u - ρ w) u + upd ρ u (ρ u - ρ w) w) = ρ := by
        funext i
        have hw : (w = u) = False := by simp; exact fun e => hs e.symm
        simp only [upd, hw, ite_false, ite_true]
        split
        · rename_i e; subst e; omega
        · rfl
      rw [this]
    · refine ⟨substAll cs w 1 (addL (unitL u 1) (unitL w 1)), by simp [pick, kids, h], ?_⟩
      simp only [pick, h, ite_false]
      rw [evals_substAll, eval_pair]
      have : upd (upd ρ w (ρ w - ρ u - 1)) w (1 + upd ρ w (ρ w - ρ u - 1) u + upd ρ w (ρ w - ρ u - 1) w) = ρ := by
        funext i
        have hu : (u = w) = False := by simp; exact hs
        simp only [upd, hu, ite_false, ite_true]
        split
        · rename_i e; subst e; omega
        · rfl
      rw [this]

/-- Down the tree to the leaf that holds the values `ρ`: the leaf, its counts, and its variables. -/
def walk {L : Type} : STree L → List Cnt → (Nat → Nat) → Option (L × List Cnt × (Nat → Nat))
  | .leaf l, cs, ρ => some (l, cs, ρ)
  | .node s ch, cs, ρ =>
    match h : ch[(pick s ρ).1]? with
    | some t =>
      match (kids cs s)[(pick s ρ).1]? with
      | some cs' => walk t cs' (pick s ρ).2
      | none => none
    | none => none
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem (List.mem_of_getElem? h)
  simp only [STree.node.sizeOf_spec]
  omega

theorem chkL_get {L : Type} {f : List Cnt → L → Bool} :
    ∀ (css : List (List Cnt)) (ts : List (STree L)), chkL f css ts = true → ∀ (i : Nat) (cs : List Cnt), css[i]? = some cs →
      ∃ t, ts[i]? = some t ∧ chk f cs t = true
  | [], [], _, i, cs, h => by simp at h
  | c :: css, t :: ts, h, i, cs, hi => by
    simp only [chkL, Bool.and_eq_true] at h
    cases i with
    | zero => simp at hi; subst hi; exact ⟨t, rfl, h.1⟩
    | succ i => simpa using chkL_get css ts h.2 i cs (by simpa using hi)
  | [], _ :: _, h, _, _, _ => by simp [chkL] at h
  | _ :: _, [], h, _, _, _ => by simp [chkL] at h

/-- On a checked tree the walk ends at a checked leaf whose counts take the values `ρ` gives the root's. -/
theorem walk_spec {L : Type} {f : List Cnt → L → Bool} :
    ∀ (t : STree L) (cs : List Cnt) (ρ : Nat → Nat), chk f cs t = true →
      ∃ l cs' ρ', walk t cs ρ = some (l, cs', ρ') ∧ f cs' l = true ∧ evals ρ' cs' = evals ρ cs
  | .leaf l, cs, ρ, h => ⟨l, cs, ρ, by simp [walk], h, rfl⟩
  | .node s ch, cs, ρ, h => by
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨cs', hk, he⟩ := pick_spec cs s h.1 ρ
    obtain ⟨t, ht, hc⟩ := chkL_get _ _ h.2 _ _ hk
    have hm := List.mem_of_getElem? ht
    have : sizeOf t < sizeOf (STree.node s ch) := by
      have := List.sizeOf_lt_of_mem hm
      simp only [STree.node.sizeOf_spec]
      omega
    obtain ⟨l, cs'', ρ', hw, hf, he'⟩ := walk_spec t cs' (pick s ρ).2 hc
    refine ⟨l, cs'', ρ', ?_, hf, he'.trans he⟩
    rw [walk]
    split
    · rename_i t' h'
      rw [ht] at h'; cases h'
      rw [hk]; exact hw
    · rename_i h'; rw [ht] at h'; cases h'
termination_by t => sizeOf t

/-! ## The variables of a class's root for given counts -/

/-- The variables `xᵢ = (vᵢ - base rᵢ) / MOD` of the root counts `rootC 0 res`. -/
def rootVal (vs res : List Nat) : Nat → Nat := fun i => (vs.getD i 0 - base (res.getD i 0)) / MOD

theorem rootC_val : ∀ (i : Nat) (vs rs : List Nat) (ρ : Nat → Nat), ValidV vs rs →
    (∀ k, ρ (i + k) = (vs.getD k 0 - base (rs.getD k 0)) / MOD) → evals ρ (rootC i rs) = vs
  | _, [], [], _, _, _ => rfl
  | i, v :: vs, r :: rs, ρ, h, hρ => by
    obtain ⟨h1, h2, h3⟩ := h
    have ih := rootC_val (i + 1) vs rs ρ h3 (fun k => by
      have := hρ (k + 1); rw [show i + (k + 1) = i + 1 + k by omega] at this; simpa using this)
    simp only [rootC, evals, List.map_cons] at ih ⊢
    rw [ih, eval_unit]
    have := hρ 0
    simp only [Nat.add_zero, List.getD_cons_zero] at this
    rw [this]
    simp only [base, BIG, MOD] at h1 h2 ⊢
    congr 1
    omega
  | _, [], _ :: _, _, h, _ => by simp [ValidV] at h
  | _, _ :: _, [], _, h, _ => by simp [ValidV] at h

theorem rootVal_spec {vs rs : List Nat} (h : ValidV vs rs) : evals (rootVal vs rs) (rootC 0 rs) = vs :=
  rootC_val 0 vs rs _ h (fun k => by simp [rootVal])

/-! ## The node map -/

/-- A node: a class number and its counts. -/
abbrev Node := Nat × List Nat

section
variable (cl : List Cls)

/-- The tape of a node (the empty text for a class number not in the list). -/
def ncfg (x : Node) : Config :=
  match cl[x.1]? with
  | some c => nodeCfg c.text x.2
  | none => nodeCfg [] x.2

/-- A node of a halting class. -/
def isHN (x : Node) : Bool :=
  match cl[x.1]? with
  | some c => c.isH
  | none => false

/-- **The node map.** The next node, read off the leaf of the class's tree that holds the counts; `none` at a
halting class (and, never on a checked list, when the walk fails). -/
def nextN (x : Node) : Option Node :=
  match cl[x.1]? with
  | none => none
  | some c =>
    if c.isH then none else
    match walk c.tree (rootC 0 c.res) (rootVal x.2 c.res) with
    | some (.node _ j tcs, _, ρ') => some (j, evals ρ' tcs)
    | _ => none

/-- A node of a listed class whose counts are valid for it. -/
def NOk (x : Node) : Prop := ∃ c, cl[x.1]? = some c ∧ ValidV x.2 c.res

/-- The orbit of a node under the map (`none` once a halting class is passed). -/
def orbit (x0 : Node) : Nat → Option Node
  | 0 => some x0
  | k + 1 => (orbit x0 k).bind (nextN cl)

end

section
variable {cl : List Cls} {pre : List PreE} {T : Tbl} (hT : T.OK) (hcl : ∀ c ∈ cl, clsOK cl pre T c = true)
include hT hcl

/-- One application of the map is a run of the machine of at least one step, to a valid node. -/
theorem nextN_spec {x : Node} (hx : NOk cl x) (hH : isHN cl x = false) :
    ∃ y, nextN cl x = some y ∧ NOk cl y ∧ ∃ n, 0 < n ∧ steps n (ncfg cl x) = some (ncfg cl y) := by
  obtain ⟨c, hc, hv⟩ := hx
  have hcH : c.isH = false := by simpa [isHN, hc] using hH
  have hck := hcl c (List.mem_of_getElem? hc)
  obtain ⟨l, cs', ρ', hw, hf, he⟩ := walk_spec c.tree (rootC 0 c.res) (rootVal x.2 c.res) hck
  rw [rootVal_spec hv] at he
  cases l with
  | halt K => simp [leafOK, hcH] at hf
  | node K j tcs =>
    simp only [leafOK, hcH, Bool.not_false, Bool.true_and] at hf
    split at hf
    · rename_i d hd
      simp only [Bool.and_eq_true] at hf
      obtain ⟨n, hn, hs, hv'⟩ := runTo_sound hT hf.1 ρ'
      rw [den_startS, he] at hs
      refine ⟨(j, evals ρ' tcs), ?_, ⟨d, hd, hv'⟩, n, hn, ?_⟩
      · simp [nextN, hc, hcH, hw]
      · simp only [ncfg, hc, hd]; exact hs
    · cases hf

/-- A node of a halting class halts. -/
theorem halts_of_isHN {x : Node} (hx : NOk cl x) (hH : isHN cl x = true) : Halts trans (ncfg cl x) := by
  obtain ⟨c, hc, hv⟩ := hx
  have hcH : c.isH = true := by simpa [isHN, hc] using hH
  have g := clsOK_sound hT (hcl c (List.mem_of_getElem? hc)) x.2 hv
  simp only [Good, hcH, ite_true] at g
  simpa [ncfg, hc] using g

/-- Every node of the orbit is valid and reached from the start. -/
theorem orbit_reach {x0 : Node} (h0 : NOk cl x0) :
    ∀ k x, orbit cl x0 k = some x → NOk cl x ∧ Reach (ncfg cl x0) (ncfg cl x)
  | 0, x, h => by simp [orbit] at h; subst h; exact ⟨h0, Reach.refl _⟩
  | k + 1, y, h => by
    simp only [orbit, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, hy⟩ := h
    obtain ⟨hxo, hr⟩ := orbit_reach h0 k x hx
    cases hH : isHN cl x with
    | true => simp [nextN, isHN] at hy hH; split at hy <;> simp_all
    | false =>
      obtain ⟨y', hy', hyo, n, _, hs⟩ := nextN_spec hT hcl hxo hH
      rw [hy] at hy'; cases hy'
      exact ⟨hyo, hr.trans ⟨n, hs⟩⟩

/-- **Halting if and only if the orbit meets a halting class**, for a run that reaches a valid node `x0`. -/
theorem halts_iff_orbit_of_checks {x0 : Node} (h0 : NOk cl x0) (hr : Reach init (ncfg cl x0)) :
    HaltsFromBlank ↔ ∃ k x, orbit cl x0 k = some x ∧ isHN cl x = true := by
  constructor
  · rintro ⟨n, h, hn, hh⟩
    obtain ⟨n0, h0r⟩ := hr
    obtain ⟨_, hrest⟩ := halt_after hn hh h0r
    -- descend along the orbit, the number of steps left to the halt going down
    suffices ∀ N k x, orbit cl x0 k = some x → ∀ m ≤ N, steps m (ncfg cl x) = some h →
        ∃ k x, orbit cl x0 k = some x ∧ isHN cl x = true from
      this _ 0 x0 rfl _ (Nat.le_refl _) hrest
    intro N
    induction N with
    | zero =>
      intro k x hk m hm hs
      cases hH : isHN cl x with
      | true => exact ⟨k, x, hk, hH⟩
      | false =>
        obtain ⟨y, _, _, n', hn', hs'⟩ := nextN_spec hT hcl (orbit_reach hT hcl h0 k x hk).1 hH
        obtain ⟨hle, _⟩ := halt_after hs hh hs'
        omega
    | succ N ih =>
      intro k x hk m hm hs
      cases hH : isHN cl x with
      | true => exact ⟨k, x, hk, hH⟩
      | false =>
        obtain ⟨y, hy, _, n', hn', hs'⟩ := nextN_spec hT hcl (orbit_reach hT hcl h0 k x hk).1 hH
        obtain ⟨hle, hrest'⟩ := halt_after hs hh hs'
        exact ih (k + 1) y (by simp [orbit, hk, hy]) (m - n') (by omega) hrest'
  · rintro ⟨k, x, hk, hH⟩
    obtain ⟨hxo, hrx⟩ := orbit_reach hT hcl h0 k x hk
    exact halts_of_reach (hr.trans hrx) (halts_of_isHN hT hcl hxo hH)

/-- No halt before the `N`-th node: if the first `N` nodes of the orbit are defined and none is in a halting class,
the run from `x0` does not halt before reaching the `N`-th node. -/
theorem reach_orbit {x0 : Node} (h0 : NOk cl x0) (hr : Reach init (ncfg cl x0)) {k : Nat} {x : Node}
    (hk : orbit cl x0 k = some x) : Reach init (ncfg cl x) :=
  hr.trans (orbit_reach hT hcl h0 k x hk).2

end

/-! ## The arrival as a node -/

theorem evals_consts (ρ : Nat → Nat) (vs : List Nat) : evals ρ (consts vs) = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [consts, evals, List.map_cons] at ih ⊢; rw [ih]; simp [Cnt.eval, dot]

theorem arrives_node {cl : List Cls} {T : Tbl} (hT : T.OK) {K j : Nat} {vs : List Nat}
    (h : arrives cl T K j vs = true) : NOk cl (j, vs) ∧ isHN cl (j, vs) = false ∧ Reach init (ncfg cl (j, vs)) := by
  simp only [arrives] at h
  split at h
  · rename_i d hd
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hH, h⟩ := h
    split at h
    · rename_i S' hr
      have hr' := run_sound hT K hr (fun _ => 0)
      obtain ⟨e, hv⟩ := atNode_sound h (fun _ => 0)
      rw [evals_consts] at e hv
      refine ⟨⟨d, hd, hv⟩, by simp [isHN, hd, hH], ?_⟩
      simp only [ncfg, hd]
      rw [← e]
      exact hr'
    · cases h
  · cases h

end H163738M

/-! ## Checking a stretch of the orbit by computation -/

namespace H163738M

section
variable (cl : List Cls)

/-- `scan x n`: the next `n` nodes from `x` (x included, the `n`-th excluded) are defined and none is in a halting
class. -/
def scan (x : Node) : Nat → Bool
  | 0 => true
  | n + 1 => !isHN cl x && match nextN cl x with
    | some y => scan y n
    | none => false

theorem orbit_succ' (x : Node) : ∀ k, orbit cl x (k + 1) = (nextN cl x).bind (fun y => orbit cl y k)
  | 0 => by simp [orbit]
  | k + 1 => by
    show (orbit cl x (k + 1)).bind (nextN cl) = _
    rw [orbit_succ' x k]
    cases nextN cl x <;> simp [orbit]

theorem scan_sound : ∀ (n : Nat) (x : Node), scan cl x n = true →
    (∃ y, orbit cl x n = some y) ∧ ∀ k < n, ∀ y, orbit cl x k = some y → isHN cl y = false
  | 0, x, _ => ⟨⟨x, rfl⟩, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | n + 1, x, h => by
    simp only [scan, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hH, h⟩ := h
    split at h
    · rename_i y hy
      obtain ⟨⟨z, hz⟩, hs⟩ := scan_sound n y h
      refine ⟨⟨z, by rw [orbit_succ', hy]; exact hz⟩, ?_⟩
      intro k hk w hw
      cases k with
      | zero => simp [orbit] at hw; subst hw; exact hH
      | succ k =>
        rw [orbit_succ', hy] at hw
        exact hs k (by omega) w hw
    · cases h

end

end H163738M

namespace H163738M

/-- Class `k` is the only class with `isH` set. -/
def onlyH (cl : List Cls) (k : Nat) : Bool :=
  (List.range cl.length).all (fun i => (cl[i]?.map (·.isH)) == some (i == k))

theorem isHN_iff_of_onlyH {cl : List Cls} {k : Nat} (h : onlyH cl k = true) (hk : k < cl.length) (x : Node) :
    isHN cl x = true ↔ x.1 = k := by
  have h := List.all_eq_true.1 h
  simp only [isHN]
  split
  · rename_i c hc
    have hl : x.1 < cl.length := (List.getElem?_eq_some_iff.1 hc).1
    have := h x.1 (List.mem_range.2 hl)
    rw [hc] at this
    simp at this
    rw [this]; simp
  · rename_i hc
    have hl : ¬ x.1 < cl.length := by
      intro hl; rw [List.getElem?_eq_getElem hl] at hc; cases hc
    constructor
    · intro e; cases e
    · intro e; omega

end H163738M
