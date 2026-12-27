import Clock

/-!
# Two exact laws of the counter, walls included

Tokens and passes are those of `Clock.lean` (`atc`, `asstep`).  The potential `Φ` there bounds the carries a body can
still take from one side only.  Here are two quantities that every pass changes by a fixed amount, walls or not.

* `val ts R`: read the digits as a number, nearest digit lowest, with `a = 0`, `b = 1`, `c = 0`, `d = -1`, `f = 0` (a
  `ca` is an a and a c) and `R` on top.  **Every pass lowers it by exactly one** (`val_atc`, `val_asstep`).  Walls and
  fusing do not change it.  A carry can leave the top only when no b or c is left, and then `val ts 1 ≤ 2 ^ digits`
  (`val_exit`), while `val ts 1 ≥ 1` always.  So the number of passes until a carry leaves lies between
  `val - 2 ^ digits` and `val - 1`: a lower bound (`run_val`) and an upper bound (`run_val_le`).
* `cells ts`: the tokens, with a b counted as 0.  **A pass keeps it** (`cells_atc`); only the end adds to it, one for
  each `W` it writes (`cells_asstep`).

Together they bound every run of `W` and every wall's distance from above, whatever the walls do: for the part `s` of
the body beyond any digit, `cells s + val s` never increases (`sv_atc`, `sv_asstep`), because a carry that enters `s`
lowers `val s` by one and brings at most one cell along.  While the end reads a run of old `W`'s the sum for the whole
body is constant.  So a run is at most what `cells + val` was when the digit before it was written (`sv_run`).
-/

namespace U89727.Clock

open TM U89727

/-- The value of a body, nearest digit lowest, with `R` on top. -/
def val : List ATk → Int → Int
  | [], R => R
  | .W :: t, R => val t R
  | .w :: t, R => val t R
  | .a _ :: t, R => 2 * val t R
  | .b _ :: t, R => 2 * val t R + 1
  | .c _ :: t, R => 2 * val t R
  | .d _ :: t, R => 2 * val t R - 1
  | .f _ :: t, R => 2 * val t R
  | .ca _ _ :: t, R => 4 * val t R

/-- The number of digits. -/
def digs : List ATk → Nat
  | [] => 0
  | .W :: t | .w :: t => digs t
  | .ca _ _ :: t => digs t + 2
  | .a _ :: t | .b _ :: t | .c _ :: t | .d _ :: t | .f _ :: t => digs t + 1

/-- The cells of a body: every token counts one, except b. -/
def cells : List ATk → Int
  | [] => 0
  | .b _ :: t => cells t
  | .W :: t | .w :: t | .a _ :: t | .c _ :: t | .d _ :: t | .f _ :: t | .ca _ _ :: t => cells t + 1

/-- For each digit, nearest first, `cells + val` of the part beyond it (a `ca` is an a, then a c at gap `-1`). -/
def sv : List ATk → Int → List Int
  | [], _ => []
  | .W :: t, R => sv t R
  | .w :: t, R => sv t R
  | .ca _ _ :: t, R => (cells t + 2 * val t R) :: (cells t + val t R) :: sv t R
  | .a _ :: t, R | .b _ :: t, R | .c _ :: t, R | .d _ :: t, R | .f _ :: t, R => (cells t + val t R) :: sv t R

/-- The three laws of a pass whose carry stops inside the body. -/
theorem laws_atc : ∀ (ts u : List ATk) (R : Int), atc ts = some u →
    val u R = val ts R - 1 ∧ cells u = cells ts ∧ digs u = digs ts ∧ LE (sv u R) (sv ts R) := by
  intro ts
  induction ts with
  | nil => intro u R h; simp [atc] at h
  | cons x t ih =>
    intro u R h
    by_cases hb : ∃ k s, t = .b k :: s
    · obtain ⟨k, s, rfl⟩ := hb
      cases x <;> simp only [atc, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
        simp only [val, cells, digs, sv, LE] <;> (repeat' apply And.intro) <;> first | trivial | omega | exact LE_refl _
    · have hb' : ∀ k s, t ≠ .b k :: s := fun k s hs => hb ⟨k, s, hs⟩
      cases x with
      | b j => simp [atc] at h
      | c j => simp only [atc, Option.some.injEq] at h; subst h
               simp only [val, cells, digs, sv, LE]; (repeat' apply And.intro) <;> first | trivial | omega | exact LE_refl _
      | ca ka kc => simp only [atc, Option.some.injEq] at h; subst h
                    simp only [val, cells, digs, sv, LE]; (repeat' apply And.intro) <;> first | trivial | omega | exact LE_refl _
      | W => rw [atc_W t hb', Option.map_eq_some_iff] at h
             obtain ⟨w, hw, rfl⟩ := h
             obtain ⟨h1, h2, h3, h4⟩ := ih w R hw
             simp only [val, cells, digs, sv]; exact ⟨h1, by omega, h3, h4⟩
      | w => rw [atc_w t hb', Option.map_eq_some_iff] at h
             obtain ⟨w, hw, rfl⟩ := h
             obtain ⟨h1, h2, h3, h4⟩ := ih w R hw
             simp only [val, cells, digs, sv]; exact ⟨h1, by omega, h3, h4⟩
      | a j => rw [atc_a j t hb', Option.map_eq_some_iff] at h
               obtain ⟨w, hw, rfl⟩ := h
               obtain ⟨h1, h2, h3, h4⟩ := ih w R hw
               simp only [val, cells, digs, sv, LE]; exact ⟨by omega, by omega, by omega, by omega, h4⟩
      | d j => rw [atc_d j t hb', Option.map_eq_some_iff] at h
               obtain ⟨w, hw, rfl⟩ := h
               obtain ⟨h1, h2, h3, h4⟩ := ih w R hw
               simp only [val, cells, digs, sv, LE]; exact ⟨by omega, by omega, by omega, by omega, h4⟩
      | f j => rw [atc_f j t hb', Option.map_eq_some_iff] at h
               obtain ⟨w, hw, rfl⟩ := h
               obtain ⟨h1, h2, h3, h4⟩ := ih w R hw
               simp only [val, cells, digs, sv, LE]; exact ⟨by omega, by omega, by omega, by omega, h4⟩

/-- **Every pass lowers the value by exactly one**, walls or not. -/
theorem val_atc (ts u : List ATk) (R : Int) (h : atc ts = some u) : val u R = val ts R - 1 := (laws_atc ts u R h).1

/-- **A pass keeps the cells.** -/
theorem cells_atc (ts u : List ATk) (h : atc ts = some u) : cells u = cells ts := (laws_atc ts u 0 h).2.1

theorem sv_atc (ts u : List ATk) (R : Int) (h : atc ts = some u) : LE (sv u R) (sv ts R) := (laws_atc ts u R h).2.2.2

/-- The laws of a pass with the end: the value drops by one, the end adds one cell when it reads `0101`, and beyond
every digit `cells + val` does not increase. -/
theorem laws_asstep (ts u : List ATk) (e e' : Bool) (R : Int) (h : asstep ts e = some (u, e')) :
    val u R = val ts R - 1 ∧ cells u = cells ts + (if e then 1 else 0) ∧ digs u = digs ts ∧ e' = !e ∧
      LE (sv u R) (sv ts R) := by
  unfold asstep at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [val, cells, digs, sv, ite_true]
    (repeat' apply And.intro) <;> first | trivial | omega | exact LE_refl _
  · simp at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨v, hv, hu⟩ := h
    obtain ⟨h1, h2, h3, h4⟩ := laws_atc _ v R hv
    cases e <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hu <;> obtain ⟨rfl, rfl⟩ := hu
    · exact ⟨h1, by simpa using h2, h3, rfl, h4⟩
    · exact ⟨h1, by simp only [cells, ite_true]; omega, h3, rfl, h4⟩

theorem val_asstep (ts u : List ATk) (e e' : Bool) (R : Int) (h : asstep ts e = some (u, e')) :
    val u R = val ts R - 1 := (laws_asstep ts u e e' R h).1
theorem cells_asstep (ts u : List ATk) (e e' : Bool) (h : asstep ts e = some (u, e')) :
    cells u = cells ts + (if e then 1 else 0) := (laws_asstep ts u e e' 0 h).2.1
theorem sv_asstep (ts u : List ATk) (e e' : Bool) (R : Int) (h : asstep ts e = some (u, e')) :
    LE (sv u R) (sv ts R) := (laws_asstep ts u e e' R h).2.2.2.2

/-! ## When a carry can leave the top -/

theorem val_pos (R : Int) (hR : 1 ≤ R) : ∀ ts : List ATk, 1 ≤ val ts R
  | [] => hR
  | x :: t => by have := val_pos R hR t; cases x <;> simp only [val] <;> omega

theorem cells_nonneg : ∀ ts : List ATk, 0 ≤ cells ts
  | [] => Int.le_refl _
  | x :: t => by have := cells_nonneg t; cases x <;> simp only [cells] <;> omega

/-- With no b, c or ca left the value is at most `2 ^ digits` (one carry on top). -/
theorem val_exit : ∀ ts : List ATk, astops ts = false → val ts 1 ≤ 2 ^ digs ts
  | [], _ => by simp [val, digs]
  | .b _ :: _, h | .c _ :: _, h | .ca _ _ :: _, h => by simp [astops] at h
  | .W :: t, h | .w :: t, h => val_exit t h
  | .a k :: t, h | .d k :: t, h | .f k :: t, h => by
    have := val_exit t h
    simp only [val, digs, Int.pow_succ]
    omega

/-- `k` passes with the end. -/
def asIter : Nat → List ATk × Bool → Option (List ATk × Bool)
  | 0, s => some s
  | k + 1, s => (asstep s.1 s.2).bind (asIter k)

theorem LE_trans' {l m r : List Int} (h1 : LE l m) (h2 : LE m r) : LE l r := LE_trans h1 h2

/-- The laws over `k` passes: the value is lower by exactly `k`, and beyond every digit `cells + val` is at most what it
was. -/
theorem laws_iter (R : Int) : ∀ (k : Nat) (ts u : List ATk) (e e' : Bool), asIter k (ts, e) = some (u, e') →
    val u R = val ts R - k ∧ digs u = digs ts ∧ cells ts ≤ cells u ∧ cells u ≤ cells ts + k ∧ LE (sv u R) (sv ts R)
  | 0, ts, u, e, e', h => by
    simp only [asIter, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, rfl, Int.le_refl _, by simp, LE_refl _⟩
  | k + 1, ts, u, e, e', h => by
    simp only [asIter, Option.bind_eq_some_iff] at h
    obtain ⟨⟨v, e1⟩, hv, hk⟩ := h
    obtain ⟨a1, a2, a3, -, a4⟩ := laws_asstep ts v e e1 R hv
    obtain ⟨b1, b2, b3, b4, b5⟩ := laws_iter R k v u e1 e' hk
    refine ⟨by rw [b1, a1]; push_cast; omega, by rw [b2, a3], ?_, ?_, LE_trans b5 a4⟩ <;>
      (cases e <;> simp at a2 <;> push_cast <;> omega)

/-- **Upper bound on the time**: passes that stay inside the body are fewer than its value. -/
theorem run_val_le (k : Nat) (ts u : List ATk) (e e' : Bool) (h : asIter k (ts, e) = some (u, e')) :
    (k : Int) ≤ val ts 1 - 1 := by
  have := (laws_iter 1 k ts u e e' h).1
  have := val_pos 1 (Int.le_refl _) u
  omega

/-- **Lower bound on the time**: from a body of value `v` with `n` digits the next `v - 2 ^ n` passes of `spass` stay
inside it (the groups above it are untouched), and the value then is exactly `v - k`. -/
theorem run_val : ∀ (k : Nat) (ts : List ATk) (e : Bool) (top : List Grp), aok ts e →
    2 ^ digs ts + (k : Int) ≤ val ts 1 →
    ∃ u e', asIter k (ts, e) = some (u, e') ∧ aok u e' ∧
      sIter k ⟨aenc ts ++ top, yOf e⟩ = some ⟨aenc u ++ top, yOf e'⟩
  | 0, ts, e, _, hok, _ => ⟨ts, e, rfl, hok, rfl⟩
  | k + 1, ts, e, top, hok, hk => by
    have hs : astops ts = true := by
      cases hs : astops ts
      · have := val_exit ts hs; push_cast at hk; omega
      · rfl
    obtain ⟨u, e1, hu, hok1⟩ := asstep_ok ts e hs hok
    obtain ⟨h1, -, h3, -, -⟩ := laws_asstep ts u e e1 1 hu
    obtain ⟨v, e2, hv, hok2, hs2⟩ := run_val k u e1 top hok1 (by rw [h3, h1]; push_cast at hk; omega)
    refine ⟨v, e2, by simp only [asIter, hu, Option.bind_some]; exact hv, hok2, ?_⟩
    show (spass ⟨aenc ts ++ top, yOf e⟩).bind (sIter k) = _
    rw [spass_asstep ts u e e1 top hu]
    exact hs2

/-! ## Runs are bounded from above -/

theorem cells_run (t : List ATk) : ∀ n : Nat, cells (List.replicate n .W ++ t) = cells t + n
  | 0 => by simp
  | n + 1 => by simp only [List.replicate_succ, List.cons_append, cells, cells_run t n]; push_cast; omega
theorem val_run (t : List ATk) (R : Int) : ∀ n : Nat, val (List.replicate n .W ++ t) R = val t R
  | 0 => by simp
  | n + 1 => by simp only [List.replicate_succ, List.cons_append, val, val_run t R n]

/-- The entry of `sv` for a digit is larger than the run of `W` just beyond it, plus everything further out. -/
theorem sv_run (n : Nat) (t : List ATk) (x : ATk) (hx : digs [x] = 1) :
    (sv (x :: (List.replicate n .W ++ t)) 1).head? = some (n + cells t + val t 1) ∧
      (n : Int) + 1 ≤ n + cells t + val t 1 := by
  have h1 := cells_nonneg t
  have h2 := val_pos 1 (Int.le_refl _) t
  refine ⟨?_, by omega⟩
  cases x <;> simp [digs] at hx <;> simp only [sv, cells_run, val_run, List.head?_cons, Option.some.injEq] <;> omega

end U89727.Clock
