import Bits

/-!
# The list program on a truncated state

Fourth piece of the certificate (`CERT_PLAN.md`).  The left sweep runs from the near end, so what it does to the near
part of the far list (the window) does not depend on the far end of it (the bulk, `(il U).reverse`), and the right
sweep leaves the bulk in state `false`.  So `astep` on the full state is `astep` itself on the state without the
bulk, with the prefix bit XORed by the parity of the bulk (`coreP_B`, `coreO_B`).  The same holds for a tail `S` of
the frozen word that the right sweep does not reach (`astep_S`).  No second machine is needed.
-/

namespace H58953

/-- Put `B` back at the far end of the far list. -/
def addB (B : List Bool) : AS → AS
  | .T w p s r => .T (w ++ B) p s r
  | .T2 N O p s r => .T2 N (O ++ B) p s r
  | .EO W none p => .EO (W ++ B) none p
  | .EO W (some O) p => .EO W (some (O ++ B)) p
def xorP (x : Bool) : AS → AS
  | .T w p s r => .T w (bne p x) s r
  | .T2 N O p s r => .T2 N O (bne p x) s r
  | .EO W Z p => .EO W Z (bne p x)
/-- Put `S` back at the far end of the frozen word. -/
def addS (S : List Bool) : AS → AS
  | .T w p s r => .T w p (s ++ S) r
  | .T2 N O p s r => .T2 N O p (s ++ S) r
  | .EO W Z p => .EO W Z p
def sOf : AS → List Bool
  | .T _ _ s _ => s
  | .T2 _ _ _ s _ => s
  | .EO _ _ _ => []
def hasS : AS → Bool
  | .EO _ _ _ => false
  | _ => true

def apB (B : List Bool) (x : List Bool × Bool × Option (List Bool)) : List Bool × Bool × Option (List Bool) :=
  (x.1 ++ B, x.2.1, x.2.2)

theorem rswL_acc (xs : List Bool) : ∀ (e : Bool) (W B : List Bool), rswL e (W ++ B) xs = apB B (rswL e W xs) := by
  induction xs with
  | nil => intro e W B; rfl
  | cons x xs ih =>
    intro e W B
    by_cases hx : (e && !x) = true
    · simp only [rswL, hx, ↓reduceIte, apB]
    · simp only [rswL, hx, Bool.false_eq_true, ↓reduceIte]
      exact ih (bne e x) (bne e x :: W) B

theorem rswL_stop (xs : List Bool) : ∀ (e : Bool) (W W' : List Bool) (e' : Bool) (r ys : List Bool),
    rswL e W xs = (W', e', some r) → rswL e W (xs ++ ys) = (W', e', some (r ++ ys)) := by
  induction xs with
  | nil => intro e W W' e' r ys h; simp [rswL] at h
  | cons x xs ih =>
    intro e W W' e' r ys h
    by_cases hx : (e && !x) = true
    · simp only [rswL, hx, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h1; subst h2; subst h3
      simp only [List.cons_append, rswL, hx, ↓reduceIte]
    · simp only [rswL, hx, Bool.false_eq_true, ↓reduceIte] at h
      simp only [List.cons_append, rswL, hx, Bool.false_eq_true, ↓reduceIte]
      exact ih _ _ _ _ _ ys h

theorem fs_none_B (B : List Bool) (p r : Bool) (x : List Bool × Bool × Option (List Bool)) :
    fromSweep none p r (apB B x) = (fromSweep none p r x).map (addB B) := by
  obtain ⟨W, e, ro⟩ := x
  cases ro with
  | some r' => rfl
  | none => cases e <;> cases r <;> rfl

theorem fs_some_B (B O : List Bool) (p r : Bool) (x : List Bool × Bool × Option (List Bool)) :
    fromSweep (some (O ++ B)) p r x = (fromSweep (some O) p r x).map (addB B) := by
  obtain ⟨W, e, ro⟩ := x
  cases ro with
  | some r' => rfl
  | none => cases e <;> cases r <;> rfl

theorem fs_xorP (Z : Option (List Bool)) (p x r : Bool) (y : List Bool × Bool × Option (List Bool)) :
    fromSweep Z (bne p x) r y = (fromSweep Z p r y).map (xorP x) := by
  obtain ⟨W, e, ro⟩ := y
  cases ro with
  | some r' => cases Z <;> rfl
  | none => cases Z <;> cases e <;> cases r <;> rfl

theorem xorP_xorP (x : Bool) (s : AS) : xorP x (xorP x s) = s := by
  cases s <;> cases x <;> simp [xorP]

theorem par_x (U : List Bool) (q : Bool) : par q U = bne (par false U) q := by
  cases q with
  | false => simp
  | true => exact par_bne U false true

/-- **A plain bounce without the bulk.** -/
theorem coreP_B (wn U : List Bool) (p : Bool) (t : List Bool) (r : Bool) :
    coreP (wn ++ (il U).reverse) p t r =
      (coreP wn (bne p (par false U)) t r).map (addB (il (qs (par (par true wn) U) U)).reverse) := by
  have hC : par true (wn ++ (il U).reverse) = par (par true wn) U := by rw [par_append, par_reverse, par_il]
  have hq : (sx true (wn ++ (il U).reverse)).reverse = qs (par (par true wn) U) (il U ++ wn.reverse) := by
    rw [sx_reverse, hC, List.reverse_append, List.reverse_reverse]
  have hw : qs (par true wn) wn.reverse = (sx true wn).reverse := (sx_reverse wn true).symm
  have hp : bne p (par (par true wn) U) = bne (bne p (par false U)) (par true wn) := by
    rw [par_x U (par true wn)]
    cases p <;> cases par false U <;> cases par true wn <;> rfl
  show fromSweep none (bne p (par true (wn ++ (il U).reverse))) r
      (rswL false [false] ((sx true (wn ++ (il U).reverse)).reverse ++ t)) = _
  rw [hC, hq, split_sweep, par_par, hw, hp]
  have e : (false :: (il (qs (par (par true wn) U) U)).reverse) = [false] ++ (il (qs (par (par true wn) U) U)).reverse := rfl
  rw [e, rswL_acc, fs_none_B]
  rfl

/-- **A crossing bounce without the bulk.**  If the near part has odd parity the far part is not swept. -/
theorem coreO_B (U : List Bool) (On : List Bool) : ∀ (N : List Bool) (p : Bool) (t : List Bool) (r : Bool),
    On.any id = true →
    coreO N (On ++ (il U).reverse) p t r =
      if par true N then (coreO N On (bne p (par false U)) t r).map (fun s => addB (il U).reverse (xorP (par false U) s))
      else (coreO N On (bne p (par false U)) t r).map (addB (il (qs (par (par false On) U) U)).reverse) := by
  induction On with
  | nil => intro N p t r h; simp at h
  | cons a On ih =>
    intro N p t r h
    cases a with
    | false =>
      have h' : On.any id = true := by simpa using h
      have hN : par true (N ++ [false]) = par true N := by rw [par_append]; simp [par]
      have := ih (N ++ [false]) p t r h'
      rw [hN] at this
      exact this
    | true =>
      by_cases hN : par true N = true
      · simp only [hN, ↓reduceIte]
        show (if par true N = true then
            fromSweep (some ((false :: On) ++ (il U).reverse)) p r (rswL false [] ((sx true N).reverse ++ t)) else _) = _
        simp only [hN, ↓reduceIte]
        show _ = (if par true N = true then
            fromSweep (some (false :: On)) (bne p (par false U)) r (rswL false [] ((sx true N).reverse ++ t)) else _).map _
        simp only [hN, ↓reduceIte]
        rw [fs_some_B, fs_xorP]
        cases fromSweep (some (false :: On)) p r (rswL false [] ((sx true N).reverse ++ t)) with
        | none => rfl
        | some s => simp only [Option.map_some, xorP_xorP]
      · have hN' : par true N = false := by simpa using hN
        simp only [hN', Bool.false_eq_true, ↓reduceIte]
        have hC : par false (true :: (On ++ (il U).reverse)) = par (par false (true :: On)) U := by
          show par false ((true :: On) ++ (il U).reverse) = _
          rw [par_append, par_reverse, par_il]
        have hq : (sx false (true :: (On ++ (il U).reverse))).reverse =
            qs (par (par false (true :: On)) U) (il U ++ (true :: On).reverse) := by
          rw [sx_reverse, hC]
          show qs _ ((true :: On) ++ (il U).reverse).reverse = _
          rw [List.reverse_append, List.reverse_reverse]
        have hw : qs (par false (true :: On)) (true :: On).reverse = (sx false (true :: On)).reverse :=
          (sx_reverse (true :: On) false).symm
        have hs := split_sweep U (true :: On).reverse [] (par (par false (true :: On)) U)
        simp only [List.append_nil] at hs
        rw [par_par, hw] at hs
        have e : (false :: (il (qs (par (par false (true :: On)) U) U)).reverse) =
            [false] ++ (il (qs (par (par false (true :: On)) U) U)).reverse := rfl
        rw [e, rswL_acc] at hs
        have hp : bne p (par (par false (true :: On)) U) = bne (bne p (par false U)) (par false (true :: On)) := by
          rw [par_x U (par false (true :: On))]
          cases p <;> cases par false U <;> cases par false (true :: On) <;> rfl
        show (if par true N = true then _ else
            match rswL false [false] (sx false (true :: (On ++ (il U).reverse))).reverse with
            | (W1, false, none) => fromSweep (some W1) (bne p (par false (true :: (On ++ (il U).reverse)))) r
                (rswL false [] ((sx true N).reverse ++ t))
            | _ => none) = _
        simp only [hN', Bool.false_eq_true, ↓reduceIte]
        rw [hq, hs, hC, hp]
        show _ = (if par true N = true then _ else
            match rswL false [false] (sx false (true :: On)).reverse with
            | (W1, false, none) => fromSweep (some W1) (bne (bne p (par false U)) (par false (true :: On))) r
                (rswL false [] ((sx true N).reverse ++ t))
            | _ => none).map _
        simp only [hN', Bool.false_eq_true, ↓reduceIte]
        rcases hR : rswL false [false] (sx false (true :: On)).reverse with ⟨W1, e1, ro⟩
        cases e1 <;> cases ro <;> simp only [apB]
        · exact fs_some_B _ _ _ _ _
        · rfl
        · rfl
        · rfl

/-! ## The tail of the frozen word -/

theorem endS_sOf (W : List Bool) (e r : Bool) (Z : Option (List Bool)) (p : Bool) (b : AS)
    (h : endS W e r Z p = some b) : sOf b = [] := by
  cases e <;> cases r <;> cases Z <;> simp [endS] at h <;> subst h <;> rfl

theorem fs_S (Z : Option (List Bool)) (p r e : Bool) (W xs S : List Bool) (b : AS)
    (h : fromSweep Z p r (rswL e W xs) = some b) (hs : sOf b ≠ []) :
    fromSweep Z p r (rswL e W (xs ++ S)) = some (addS S b) := by
  rcases hR : rswL e W xs with ⟨W', e', ro⟩
  rw [hR] at h
  cases ro with
  | none => exact absurd (endS_sOf _ _ _ _ _ _ h) hs
  | some r' =>
    rw [rswL_stop _ _ _ _ _ _ S hR]
    cases Z <;> simp only [fromSweep, Option.some.injEq] at h ⊢ <;> subst h <;> rfl

theorem coreP_S (w : List Bool) (p : Bool) (t : List Bool) (r : Bool) (S : List Bool) (b : AS)
    (h : coreP w p t r = some b) (hs : sOf b ≠ []) : coreP w p (t ++ S) r = some (addS S b) := by
  show fromSweep none _ r (rswL false [false] ((sx true w).reverse ++ (t ++ S))) = _
  rw [← List.append_assoc]
  exact fs_S _ _ _ _ _ _ S b h hs

theorem coreO_S (O : List Bool) : ∀ (N : List Bool) (p : Bool) (t : List Bool) (r : Bool) (S : List Bool) (b : AS),
    coreO N O p t r = some b → sOf b ≠ [] → coreO N O p (t ++ S) r = some (addS S b) := by
  induction O with
  | nil =>
    intro N p t r S b h hs
    cases p with
    | true => exact coreP_S _ _ _ _ S b h hs
    | false => exact coreP_S _ _ _ _ S b h hs
  | cons a O ih =>
    intro N p t r S b h hs
    cases a with
    | false => exact ih _ _ _ _ S b h hs
    | true =>
      by_cases hN : par true N = true
      · simp only [coreO, hN, ↓reduceIte] at h ⊢
        rw [← List.append_assoc]
        exact fs_S _ _ _ _ _ _ S b h hs
      · have hN' : par true N = false := by simpa using hN
        simp only [coreO, hN', Bool.false_eq_true, ↓reduceIte] at h ⊢
        rcases hR : rswL false [false] (sx false (true :: O)).reverse with ⟨W1, e1, ro⟩
        rw [hR] at h
        cases e1 <;> cases ro <;> simp only [reduceCtorEq] at h ⊢
        rw [← List.append_assoc]
        exact fs_S _ _ _ _ _ _ S b h hs

/-- **A step that stops inside the frozen word does not see its tail.** -/
theorem astep_S (st b : AS) (S : List Bool) (hk : hasS st = true) (h : astep st = some b) (hs : sOf b ≠ []) :
    astep (addS S st) = some (addS S b) := by
  cases st with
  | T w p s r => exact coreP_S w p (true :: s) r S b h hs
  | T2 N O p s r => exact coreO_S O N p (true :: s) r S b h hs
  | EO W Z p => simp [hasS] at hk

end H58953
