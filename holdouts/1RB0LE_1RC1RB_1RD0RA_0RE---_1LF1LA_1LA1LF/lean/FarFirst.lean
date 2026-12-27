import HaltCert

/-!
# A sweep of the far list, read from its far end

First layer of the machine-checked certificate of the halt (see `CERT_PLAN.md`).  `astep` sweeps the far list `w`
(nearest letter first) as `rswL false [false] ((sx true w).reverse ++ t)`.  Read from the far end, the reversed
running XOR is `qs c z` (`z = w.reverse`, `c` the parity `par q w`), which is causal: its first `k` letters depend on
`c` and the first `k - 1` letters of `z` only.  So the sweep splits at any position (`qs_append`,
`rswL_append`).  Over a part whose even positions are all `a` (`il U`), the sweep never stops, leaves the even
positions `a`, and maps the odd positions by the same `qs` (`bulk_sweep`).
-/

namespace H58953

/-- The reversed running XOR, far end first: `c`, then `c` XOR the letters so far. -/
def qs : Bool → List Bool → List Bool
  | _, [] => []
  | c, x :: z => c :: qs (bne c x) z

theorem qs_append (z1 : List Bool) : ∀ (c : Bool) (z2 : List Bool),
    qs c (z1 ++ z2) = qs c z1 ++ qs (par c z1) z2 := by
  induction z1 with
  | nil => intro c z2; rfl
  | cons x z1 ih => intro c z2; simp only [List.cons_append, qs, par, ih]

theorem par_append (w1 : List Bool) : ∀ (q : Bool) (w2 : List Bool), par q (w1 ++ w2) = par (par q w1) w2 := by
  induction w1 with
  | nil => intro q w2; rfl
  | cons a w1 ih => intro q w2; simp only [List.cons_append, par, ih]

/-- Parity does not depend on the order. -/
theorem par_reverse (w : List Bool) : ∀ q, par q w.reverse = par q w := by
  induction w with
  | nil => intro q; rfl
  | cons a w ih =>
    intro q
    rw [List.reverse_cons, par_append, ih]
    simp only [par]
    have h : ∀ (w : List Bool) (q a : Bool), bne (par q w) a = par (bne q a) w := by
      intro w
      induction w with
      | nil => intro q a; rfl
      | cons b w ih2 =>
        intro q a
        simp only [par]
        rw [ih2]
        cases q <;> cases a <;> cases b <;> rfl
    exact h w q a

theorem par_bne (w : List Bool) : ∀ (q a : Bool), par (bne q a) w = bne (par q w) a := by
  induction w with
  | nil => intro q a; rfl
  | cons b w ih =>
    intro q a
    simp only [par]
    rw [← ih]
    cases q <;> cases a <;> cases b <;> rfl

theorem par_par (w : List Bool) : ∀ x, par (par x w) w = x := by
  induction w with
  | nil => intro x; rfl
  | cons b w ih =>
    intro x
    show par (bne (par (bne x b) w) b) w = x
    rw [par_bne, ih]
    cases x <;> cases b <;> rfl

/-- **The swept input, far end first.** -/
theorem sx_reverse (w : List Bool) : ∀ q, (sx q w).reverse = qs (par q w) w.reverse := by
  induction w with
  | nil => intro q; rfl
  | cons a w ih =>
    intro q
    simp only [sx, par, List.reverse_cons]
    rw [ih, qs_append, par_reverse]
    simp only [qs]
    congr 2
    exact (par_par w (bne q a)).symm

/-- A right sweep that runs off its first word goes on over the second. -/
theorem rswL_append (xs : List Bool) : ∀ (e : Bool) (W ys : List Bool) (W' : List Bool) (e' : Bool),
    rswL e W xs = (W', e', none) → rswL e W (xs ++ ys) = rswL e' W' ys := by
  induction xs with
  | nil =>
    intro e W ys W' e' h
    simp only [rswL, Prod.mk.injEq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2; rfl
  | cons x xs ih =>
    intro e W ys W' e' h
    by_cases hx : (e && !x) = true
    · simp only [rswL, hx, ↓reduceIte, Prod.mk.injEq, reduceCtorEq, and_false] at h
    · simp only [rswL, hx, Bool.false_eq_true, ↓reduceIte] at h
      simp only [List.cons_append, rswL, hx, Bool.false_eq_true, ↓reduceIte]
      exact ih _ _ ys W' e' h

/-- A list of odd-position letters with `a` (`false`) at every even position, far end first. -/
def il : List Bool → List Bool
  | [] => []
  | u :: U => false :: u :: il U

theorem par_il (U : List Bool) : ∀ q, par q (il U) = par q U := by
  induction U with
  | nil => intro q; rfl
  | cons u U ih => intro q; simp only [il, par, ih]; cases q <;> rfl

/-- **The bulk.**  Over a part whose even positions are all `a`, the sweep does not stop, the even positions stay `a`
and the odd positions are mapped by `qs`. -/
theorem bulk_sweep (U : List Bool) : ∀ (c : Bool) (W : List Bool),
    rswL false (false :: W) (qs c (il U)) = (false :: ((il (qs c U)).reverse ++ W), false, none) := by
  induction U with
  | nil => intro c W; rfl
  | cons u U ih =>
    intro c W
    have e1 : qs c (il (u :: U)) = c :: c :: qs (bne c u) (il U) := by
      simp only [il, qs]; cases c <;> rfl
    rw [e1]
    have e2 : rswL false (false :: W) (c :: c :: qs (bne c u) (il U)) =
        rswL false (false :: c :: false :: W) (qs (bne c u) (il U)) := by
      cases c <;> rfl
    rw [e2, ih]
    simp only [qs, il, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

/-- A sweep of a far list `il U ++ win` (far end first): the bulk `il U` in closed form, then the window from the
carried parity. -/
theorem split_sweep (U win t : List Bool) (c : Bool) :
    rswL false [false] (qs c (il U ++ win) ++ t) =
      rswL false (false :: (il (qs c U)).reverse) (qs (par c U) win ++ t) := by
  rw [qs_append, List.append_assoc, rswL_append _ _ _ _ _ _ (bulk_sweep U c []), par_il]
  simp

end H58953
