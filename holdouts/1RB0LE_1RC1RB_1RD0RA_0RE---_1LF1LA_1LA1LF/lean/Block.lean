import Trunc

/-!
# A block of sweeps

Fifth piece of the certificate (`CERT_PLAN.md`).  `wrun` runs `astep` on the state without the bulk and without the
tail of the frozen word.  At each step that sweeps the bulk it takes the parity of the whole far list from a hint,
and records the constant `c` of the sweep and the parity the hint implies for the bulk.  `wrun_sound`: if the
recorded parities are the true ones (`parsL cs U = pws`, which `bulk_block` decides by one equation), the run is
`astep` on the full state, step for step.  A wrong hint cannot give a wrong result, only a failed check.
-/

namespace H58953

deriving instance DecidableEq for AS

def far : AS → List Bool
  | .T w _ _ _ => w
  | .T2 _ O _ _ _ => O
  | .EO W none _ => W
  | .EO _ (some O) _ => O
def cross : AS → Bool
  | .T _ _ _ _ => false
  | .T2 _ _ _ _ _ => true
  | .EO _ none _ => false
  | .EO _ (some _) _ => true
def nearN : AS → List Bool
  | .T2 N _ _ _ _ => N
  | .EO N (some _) _ => N
  | _ => []
/-- Does the step sweep the far list? -/
def swp (st : AS) : Bool := !cross st || !par true (nearN st)
/-- The parity the left sweep has when it leaves the window. -/
def pw (st : AS) : Bool := par (!cross st) (far st)
def okB (st : AS) : Bool := !cross st || (far st).any id

theorem bne_cancel (p x : Bool) : bne (bne p x) x = p := by cases p <;> cases x <;> rfl

theorem astep_B (st : AS) (U : List Bool) (h : okB st = true) :
    astep (addB (il U).reverse (xorP (par false U) st)) =
      if swp st then (astep st).map (addB (il (qs (par (pw st) U) U)).reverse)
      else (astep st).map (fun s => addB (il U).reverse (xorP (par false U) s)) := by
  cases st with
  | T w p s r =>
    show coreP (w ++ (il U).reverse) (bne p (par false U)) (true :: s) r = _
    rw [coreP_B, bne_cancel]; rfl
  | T2 N O p s r =>
    have h' : O.any id = true := by simpa [okB, cross, far] using h
    show coreO N (O ++ (il U).reverse) (bne p (par false U)) (true :: s) r = _
    rw [coreO_B U O N _ _ _ h', bne_cancel]
    show _ = if (!true || !par true N) = true then
        (coreO N O p (true :: s) r).map (addB (il (qs (par (par false O) U) U)).reverse)
      else (coreO N O p (true :: s) r).map (fun s => addB (il U).reverse (xorP (par false U) s))
    cases hN : par true N <;> rfl
  | EO W Z p =>
    cases Z with
    | none =>
      show coreP (W ++ (il U).reverse) (bne p (par false U)) [] false = _
      rw [coreP_B, bne_cancel]; rfl
    | some O =>
      have h' : O.any id = true := by simpa [okB, cross, far] using h
      show coreO W (O ++ (il U).reverse) (bne p (par false U)) [] false = _
      rw [coreO_B U O W _ _ _ h', bne_cancel]
      show _ = if (!true || !par true W) = true then
          (coreO W O p [] false).map (addB (il (qs (par (par false O) U) U)).reverse)
        else (coreO W O p [] false).map (fun s => addB (il U).reverse (xorP (par false U) s))
      cases hN : par true W <;> rfl

theorem coreO_x (On : List Bool) : ∀ (N : List Bool) (p : Bool) (t : List Bool) (r x : Bool),
    On.any id = true → par true N = true → coreO N On (bne p x) t r = (coreO N On p t r).map (xorP x) := by
  induction On with
  | nil => intro N p t r x h; simp at h
  | cons a On ih =>
    intro N p t r x h hN
    cases a with
    | false =>
      have h' : On.any id = true := by simpa using h
      have hN' : par true (N ++ [false]) = true := by rw [par_append]; simpa [par] using hN
      exact ih (N ++ [false]) p t r x h' hN'
    | true =>
      show (if par true N = true then
          fromSweep (some (false :: On)) (bne p x) r (rswL false [] ((sx true N).reverse ++ t)) else _) =
        (if par true N = true then
          fromSweep (some (false :: On)) p r (rswL false [] ((sx true N).reverse ++ t)) else _).map _
      simp only [hN, ↓reduceIte]
      exact fs_xorP _ _ _ _ _

theorem astep_x (st : AS) (x : Bool) (hc : swp st = false) (h : okB st = true) :
    astep (xorP x st) = (astep st).map (xorP x) := by
  cases st with
  | T w p s r => simp [swp, cross] at hc
  | T2 N O p s r =>
    have h' : O.any id = true := by simpa [okB, cross, far] using h
    have hN : par true N = true := by simpa [swp, cross, nearN] using hc
    exact coreO_x O N p (true :: s) r x h' hN
  | EO W Z p =>
    cases Z with
    | none => simp [swp, cross] at hc
    | some O =>
      have h' : O.any id = true := by simpa [okB, cross, far] using h
      have hN : par true W = true := by simpa [swp, cross, nearN] using hc
      exact coreO_x O W p [] false x h' hN

theorem okB_xorP (x : Bool) (st : AS) : okB (xorP x st) = okB st := by
  cases st with
  | EO W Z p => cases Z <;> rfl
  | _ => rfl
theorem swp_xorP (x : Bool) (st : AS) : swp (xorP x st) = swp st := by
  cases st with
  | EO W Z p => cases Z <;> rfl
  | _ => rfl
theorem pw_xorP (x : Bool) (st : AS) : pw (xorP x st) = pw st := by
  cases st with
  | EO W Z p => cases Z <;> rfl
  | _ => rfl
theorem hasS_addB (B : List Bool) (st : AS) : hasS (addB B st) = hasS st := by
  cases st with
  | EO W Z p => cases Z <;> rfl
  | _ => rfl
theorem sOf_addB (B : List Bool) (st : AS) : sOf (addB B st) = sOf st := by
  cases st with
  | EO W Z p => cases Z <;> rfl
  | _ => rfl
theorem addS_nil (st : AS) : addS [] st = st := by
  cases st <;> simp [addS]

theorem lift_S (G G' : AS) (S : List Bool) (kz : Bool) (hS : kz = true → S = []) (hG : astep G = some G')
    (hc : kz = true ∨ (hasS G = true ∧ sOf G' ≠ [])) : astep (addS S G) = some (addS S G') := by
  cases hc with
  | inl hk => rw [hS hk, addS_nil, addS_nil]; exact hG
  | inr h => exact astep_S G G' S h.1 hG h.2

/-- A step that sweeps the bulk, in the true coordinates. -/
theorem step_sweep (st st' : AS) (U S : List Bool) (x kz : Bool) (hS : kz = true → S = [])
    (hok : okB st = true) (hsw : swp st = true) (hx : x = par false U) (ha : astep (xorP x st) = some st')
    (hc : kz = true ∨ (hasS st = true ∧ sOf st' ≠ [])) :
    astep (addS S (addB (il U).reverse st)) = some (addS S (addB (il (qs (par (pw st) U) U)).reverse st')) := by
  have h1 := astep_B (xorP x st) U (by rw [okB_xorP]; exact hok)
  rw [← hx, xorP_xorP, swp_xorP, hsw, pw_xorP, ha] at h1
  simp only [↓reduceIte, Option.map_some] at h1
  apply lift_S _ _ S kz hS h1
  rw [hasS_addB, sOf_addB]; exact hc

/-- A step that does not. -/
theorem step_plain (st st' : AS) (U S : List Bool) (kz : Bool) (hS : kz = true → S = [])
    (hok : okB st = true) (hsw : swp st = false) (ha : astep st = some st')
    (hc : kz = true ∨ (hasS st = true ∧ sOf st' ≠ [])) :
    astep (addS S (addB (il U).reverse st)) = some (addS S (addB (il U).reverse st')) := by
  have h1 := astep_B (xorP (par false U) st) U (by rw [okB_xorP]; exact hok)
  rw [xorP_xorP, swp_xorP, hsw, astep_x st _ hsw hok, ha] at h1
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, xorP_xorP] at h1
  apply lift_S _ _ S kz hS h1
  rw [hasS_addB, sOf_addB]; exact hc

theorem arun_front (k : Nat) (a : AS) : arun (k + 1) a = (astep a).bind (arun k) := by
  induction k with
  | zero => show (some a).bind astep = _; cases h : astep a <;> simp [h, arun]
  | succ k ih =>
    show (arun (k + 1) a).bind astep = _
    rw [ih]
    cases astep a <;> rfl

theorem arun_add (a b : Nat) (x : AS) : arun (a + b) x = (arun a x).bind (arun b) := by
  induction b with
  | zero => show arun a x = _; cases arun a x <;> rfl
  | succ b ih =>
    show (arun (a + b) x).bind astep = _
    rw [ih]
    cases arun a x <;> rfl

/-- The run on the truncated state: at most `n` list steps and `ns` sweeps of the bulk.  Hints `hl`, one pair per
list step: the parity of the far list, and a second bit that is only passed on.  Gives the last state, the constants
of the sweeps, the window parities, the number of list steps done, and the second hint bits of the sweeping steps.
It stops early, before the step, when it cannot go on. -/
def wrun (kz : Bool) : Nat → Nat → AS → List (Bool × Bool) → AS × List Bool × List Bool × Nat × List Bool
  | 0, _, st, _ => (st, [], [], 0, [])
  | _ + 1, 0, st, _ => (st, [], [], 0, [])
  | _ + 1, _ + 1, st, [] => (st, [], [], 0, [])
  | n + 1, ns + 1, st, P :: hl =>
    if okB st then
      if swp st then
        match astep (xorP (bne P.1 (par false (far st))) st) with
        | none => (st, [], [], 0, [])
        | some st' =>
          if kz || (hasS st && !(sOf st').isEmpty) then
            let r := wrun kz n ns st' hl
            (r.1, bne (pw st) (bne P.1 (par false (far st))) :: r.2.1, pw st :: r.2.2.1, r.2.2.2.1 + 1, P.2 :: r.2.2.2.2)
          else (st, [], [], 0, [])
      else
        match astep st with
        | none => (st, [], [], 0, [])
        | some st' =>
          if kz || (hasS st && !(sOf st').isEmpty) then
            let r := wrun kz n (ns + 1) st' hl
            (r.1, r.2.1, r.2.2.1, r.2.2.2.1 + 1, r.2.2.2.2)
          else (st, [], [], 0, [])
    else (st, [], [], 0, [])

theorem cond_of (kz : Bool) (st st' : AS) (h : (kz || (hasS st && !(sOf st').isEmpty)) = true) :
    kz = true ∨ (hasS st = true ∧ sOf st' ≠ []) := by
  cases kz with
  | true => exact Or.inl rfl
  | false =>
    right
    simp only [Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨h.1, ?_⟩
    intro e; rw [e] at h; simp at h

theorem stop_ok (S : List Bool) (st sf : AS) (cs pws : List Bool) (cnt : Nat) (U : List Bool)
    (h2 : List Bool)
    (h : (st, ([] : List Bool), ([] : List Bool), 0, ([] : List Bool)) = (sf, cs, pws, cnt, h2)) :
    arun cnt (addS S (addB (il U).reverse st)) = some (addS S (addB (il (rnL cs U)).reverse sf)) := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, _, h4, _⟩ := h
  subst h1; subst h2; subst h4; rfl

theorem wrun_sound (kz : Bool) (S : List Bool) (hS : kz = true → S = []) :
    ∀ (n ns : Nat) (st : AS) (hl : List (Bool × Bool)) (sf : AS) (cs pws : List Bool) (cnt : Nat) (g2 U : List Bool),
    wrun kz n ns st hl = (sf, cs, pws, cnt, g2) → parsL cs U = pws →
    arun cnt (addS S (addB (il U).reverse st)) = some (addS S (addB (il (rnL cs U)).reverse sf)) := by
  intro n
  induction n with
  | zero => intro ns st hl sf cs pws cnt g2 U h _; exact stop_ok S st sf cs pws cnt U g2 h
  | succ n ih =>
    intro ns st hl sf cs pws cnt g2 U h hp
    cases ns with
    | zero => exact stop_ok S st sf cs pws cnt U g2 h
    | succ ns =>
      cases hl with
      | nil => exact stop_ok S st sf cs pws cnt U g2 h
      | cons P hl =>
        simp only [wrun] at h
        split at h
        · rename_i hok
          split at h
          · rename_i hsw
            split at h
            · exact stop_ok S st sf cs pws cnt U g2 h
            · rename_i st' ha
              split at h
              · rename_i hcond
                rcases hw : wrun kz n ns st' hl with ⟨sf', cs', pws', cnt', g2'⟩
                rw [hw] at h
                simp only [Prod.mk.injEq] at h
                obtain ⟨h1, h2, h3, h4, h5⟩ := h
                subst h1; subst h2; subst h3; subst h4; subst h5
                have hp1 : par (bne (pw st) (bne P.1 (par false (far st)))) U = pw st := by
                  have := congrArg List.head? hp; simpa [parsL] using this
                have hp2 : parsL cs' (qs (bne (pw st) (bne P.1 (par false (far st)))) U) = pws' := by
                  have := congrArg List.tail hp; simpa [parsL] using this
                have hx : bne P.1 (par false (far st)) = par false U := by
                  rw [par_x] at hp1
                  revert hp1
                  cases pw st <;> cases bne P.1 (par false (far st)) <;> cases par false U <;> simp
                have hcq : par (pw st) U = bne (pw st) (bne P.1 (par false (far st))) := by
                  rw [par_x, hx]; cases pw st <;> cases par false U <;> rfl
                have hstep := step_sweep st st' U S _ kz hS hok hsw hx ha (cond_of kz st st' hcond)
                rw [hcq] at hstep
                have hr := ih ns st' hl sf' cs' pws' cnt' g2' _ hw hp2
                rw [arun_front, hstep]
                exact hr
              · exact stop_ok S st sf cs pws cnt U g2 h
          · rename_i hsw
            have hsw' : swp st = false := by simpa using hsw
            split at h
            · exact stop_ok S st sf cs pws cnt U g2 h
            · rename_i st' ha
              split at h
              · rename_i hcond
                rcases hw : wrun kz n (ns + 1) st' hl with ⟨sf', cs', pws', cnt', g2'⟩
                rw [hw] at h
                simp only [Prod.mk.injEq] at h
                obtain ⟨h1, h2, h3, h4, h5⟩ := h
                subst h1; subst h2; subst h3; subst h4; subst h5
                have hstep := step_plain st st' U S kz hS hok hsw' ha (cond_of kz st st' hcond)
                have hr := ih (ns + 1) st' hl sf' cs' pws' cnt' g2' U hw hp
                rw [arun_front, hstep]
                exact hr
              · exact stop_ok S st sf cs pws cnt U g2 h
        · exact stop_ok S st sf cs pws cnt U g2 h

end H58953
