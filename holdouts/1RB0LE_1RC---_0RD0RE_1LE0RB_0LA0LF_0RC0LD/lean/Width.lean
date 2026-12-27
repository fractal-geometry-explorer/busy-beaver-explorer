import OrbitCore

/-!
# 1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD: the node map as a bound for the steps

In `n` steps from blank tape the head writes nothing more than `n` cells away from itself (`time_ge_r`).  So a node
whose tape has a 1 in cell `i` is reached after at least `i` steps.  `edge` finds such a cell from the text of the class
and the counts, `go` follows the node map, and `runs_of_go` puts them together: no halt in the first `edge` steps.
`WidthRun.lean` has the long run.  Hand-written, kernel only.
-/

namespace H100726

open TM

/-- In `s` steps from a configuration blank beyond cell `e`, nothing is written beyond cell `e + s`. -/
theorem cell_lt {c : Config} : ∀ {s : Nat} {c₀ : Config} {e : Nat}, TM.steps trans s c₀ = some c →
    (∀ i, e < i → c₀.l i = false ∧ c₀.r i = false) → ∀ i, e + s < i → c.l i = false ∧ c.r i = false
  | 0, c₀, e, h, hb, i, hi => by cases h; exact hb i hi
  | s + 1, c₀, e, h, hb, i, hi => by
    cases h₁ : TM.step trans c₀ with
    | none => simp [TM.steps, h₁] at h
    | some c₁ =>
      rw [TM.steps_succ_of_step trans s h₁] at h
      refine cell_lt (e := e + 1) h (fun i hi => ?_) i (by omega)
      obtain ⟨i, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
      have a := hb (i + 1) (by omega)
      have b := hb (i + 2 + 1) (by omega)
      simp only [TM.step] at h₁
      split at h₁
      · cases h₁
      · cases h₁; exact ⟨a.1, b.2⟩
      · cases h₁; exact ⟨b.1, a.2⟩

/-- A 1 in cell `i` right of the head takes at least `i` steps from blank tape. -/
theorem time_ge_r {s i : Nat} {c : Config} (h : steps s init = some c) (hi : c.r i = true) : i ≤ s := by
  apply Classical.byContradiction; intro hn
  have := (cell_lt h (e := 0) (fun _ _ => ⟨rfl, rfl⟩) i (by omega)).2
  rw [this] at hi; cases hi

theorem app_get : ∀ (w : List Bool) (T : Tape) (i : Nat), app w T (w.length + i) = T i
  | [], T, i => by simp
  | a :: w, T, i => by
    rw [List.length_cons, show w.length + 1 + i = (w.length + i) + 1 by omega, app_cons, cons_succ]
    exact app_get w T i

theorem rep_get (w : List Bool) (T : Tape) : ∀ (n i : Nat), rep n w T (n * w.length + i) = T i
  | 0, i => by simp
  | n + 1, i => by
    rw [rep_succ, show (n + 1) * w.length + i = w.length + (n * w.length + i) by rw [Nat.succ_mul]; omega, app_get]
    exact rep_get w T n i

/-- A cell that holds a 1, as far out as is easily seen. -/
def edge : List Seg → List Nat → Option Nat
  | .cells w :: t, vs =>
    match edge t vs with
    | some i => some (w.length + i)
    | none => if w.head? = some true then some 0 else none
  | .blk w :: t, v :: vs => (edge t vs).map (v * w.length + ·)
  | _, _ => none

theorem edge_spec : ∀ (t : List Seg) (vs : List Nat) (i : Nat), edge t vs = some i →
    dn (fun _ => 0) (build t (consts vs)) i = true
  | [], vs, i, h => by simp [edge] at h
  | .cells w :: t, vs, i, h => by
    simp only [build, dn_cells]
    unfold edge at h
    split at h
    · rename_i j hj
      cases h
      rw [app_get]; exact edge_spec t vs j hj
    · split at h
      · rename_i hw
        cases h
        cases w with
        | nil => simp at hw
        | cons a w => simp at hw; subst hw; rfl
      · cases h
  | .blk w :: t, [], i, h => by simp [edge] at h
  | .blk w :: t, v :: vs, i, h => by
    simp only [edge, Option.map_eq_some_iff] at h
    obtain ⟨j, hj, rfl⟩ := h
    have e : (Cnt.eval (fun _ => 0) ⟨v, []⟩) = v := by simp [Cnt.eval, dot]
    show rep (Cnt.eval (fun _ => 0) ⟨v, []⟩) w (dn (fun _ => 0) (build t (consts vs))) _ = true
    rw [e, rep_get]
    exact edge_spec t vs j hj

/-- `n` nodes further. -/
def go (cl : List Cls) : Nat → Node → Option Node
  | 0, x => some x
  | n + 1, x =>
    match nextN cl x with
    | some y => go cl n y
    | none => none

theorem go_orbit {cl : List Cls} {x0 : Node} : ∀ (n k : Nat) (x y : Node), orbit cl x0 k = some x → go cl n x = some y →
    orbit cl x0 (k + n) = some y
  | 0, k, x, y, h, hg => by cases hg; exact h
  | n + 1, k, x, y, h, hg => by
    unfold go at hg
    split at hg
    · rename_i z hz
      rw [show k + (n + 1) = k + 1 + n by omega]
      exact go_orbit n (k + 1) z y (by show (orbit cl x0 k).bind (nextN cl) = _; rw [h]; exact hz) hg
    · cases hg

/-- Is there a 1 at cell `N` or further out at the `n`-th node after `x0`? -/
def wide (cl : List Cls) (x0 : Node) (n N : Nat) : Bool :=
  match go cl n x0 with
  | none => false
  | some y =>
    match cl[y.1]? with
    | none => false
    | some c =>
      match edge c.text y.2 with
      | none => false
      | some i => decide (N ≤ i)

/-- **If the `n`-th node is that wide, the machine makes `N` steps from blank tape.** -/
theorem runs_of_wide {cl : List Cls} {pre : List PreE} {T : Tbl} (hT : T.OK) (hcl : ∀ c ∈ cl, clsOK cl pre T c = true)
    {x0 : Node} (h0 : NOk cl x0) (hr : Reach init (ncfg cl x0)) {n N : Nat} (h : wide cl x0 n N = true) :
    ∃ c, steps N init = some c := by
  unfold wide at h
  split at h
  · cases h
  · rename_i y hy
    have ho := go_orbit (x0 := x0) n 0 _ y rfl hy
    obtain ⟨s, hs⟩ := reach_orbit hT hcl h0 hr ho
    split at h
    · cases h
    · rename_i c hc
      split at h
      · cases h
      · rename_i i hi
        have hN : N ≤ i := of_decide_eq_true h
        have h1 : (ncfg cl y).r i = true := by
          simp only [ncfg, hc]; exact edge_spec _ _ _ hi
        have h2 := time_ge_r hs h1
        rw [show s = N + (s - N) by omega] at hs
        exact steps_le trans hs

end H100726
