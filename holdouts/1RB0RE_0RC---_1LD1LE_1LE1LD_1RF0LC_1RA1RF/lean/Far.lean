import JumpX

/-!
# The list program on numbers, with jumps

`NS` is a state of the list program (`AS` in `End.lean`) with its words as numbers.  `nx` makes a jump if one is possible and
otherwise one exact step, whatever the case.  `far` runs `nx` until the machine is known to have made `N` steps.
-/

namespace H75625

open TM Shift

inductive NS where
  | T (w n : Nat) (p : Bool) (s l : Nat) (r : Bool)
  | T2 (N n O m : Nat) (s l : Nat) (r : Bool)
  | EO (W n : Nat) (p : Bool)
  | EO2 (W n O m : Nat)

def toAS : NS → AS
  | .T w n p s l r => .T (up w n) p (up s l) r
  | .T2 N n O m s l r => st2 N n O m (up s l) r
  | .EO W n p => .EO (up W n) none p
  | .EO2 W n O m => .EO (up W n) (some (up O m)) (O.testBit m)

/-! ## One sweep, also off the end of the word -/

def swpE (w n t m : Nat) : Option (Bool × Nat × Nat × Bool × Option (Nat × Nat)) :=
  match swp w n t m with
  | some r => some (r.a, r.W, r.nW, true, some (r.t, r.m))
  | none =>
    match row w n with
    | (F, a) =>
      bif rowOk w n F a && Nat.beq (F &&& (F >>> 1)) 0 then
        match go m (F.testBit 0) 0 0 t with
        | ⟨c, g, e, _, none⟩ => some (a, (F <<< c) ^^^ g, c + n, e, none)
        | _ => none
      else none

def upO : Option (Nat × Nat) → Option (List Bool)
  | none => none
  | some (t, m) => some (up t m)

theorem swpE_ok {w n t m : Nat} {x : Bool × Nat × Nat × Bool × Option (Nat × Nat)} (h : swpE w n t m = some x) (W0 : List Bool) :
    rswL false W0 ((sx true (up w n)).reverse ++ up t m) = (up x.2.1 x.2.2.1 ++ W0, x.2.2.2.1, upO x.2.2.2.2) ∧
      par true (up w n) = x.1 ∧ x.2.1 < 2 ^ x.2.2.1 := by
  unfold swpE at h
  cases hs : swp w n t m with
  | some r =>
    rw [hs] at h
    simp only [Option.some.injEq] at h
    subst h
    have h1 := (swp_ok hs).1
    have h2 := h1.sound W0 []
    simp only [List.append_nil] at h2
    exact ⟨h2.1, h2.2, h1.bound⟩
  | none =>
    rw [hs] at h
    revert h
    generalize row w n = y
    obtain ⟨F, a⟩ := y
    simp only
    cases hc : (rowOk w n F a && Nat.beq (F &&& (F >>> 1)) 0) with
    | false => simp
    | true =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hrow, _⟩ := rowOk_ok hc.1
      have hno : ∀ k, (F.testBit (k + 1) && F.testBit k) = false := by
        intro k
        apply no11 (i := 0) _ k (by omega)
        rw [Nat.zero_add, Nat.shiftRight_zero, Nat.and_comm]
        exact Nat.eq_of_beq_eq_true hc.2
      have hg0 := go_ok m (F.testBit 0) 0 0 t [] [] (by simp)
      have hoff := fun h => hrow.off hno (t := t) (m := m) h W0
      simp only [Bool.cond_true]
      revert hg0 hoff
      cases go m (F.testBit 0) 0 0 t with
      | mk c g e t' m' =>
        cases m' with
        | some m' => intro _ _ h; simp at h
        | none =>
          intro hg0 hoff h
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨hoff rfl, hrow.A.2, ?_⟩
          apply Nat.xor_lt_two_pow
          · rw [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm]
            exact Nat.mul_lt_mul_of_pos_left hrow.lt (Nat.two_pow_pos _)
          · exact Nat.lt_of_lt_of_le hg0.1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))

/-! ## The exact step -/

/-- `endS`: the sweep ran off the word. -/
def endN (W n : Nat) (e r : Bool) (Z : Option (Nat × Nat)) (p : Bool) : Option NS :=
  match e, r, Z with
  | false, false, none => some (.T2 0 0 (W ^^^ (p.toNat <<< n)) n 0 0 true)
  | false, false, some _ => none
  | true, true, none => some (.EO W n p)
  | true, true, some (O, m) => some (.EO2 W n O m)
  | _, _, none => some (.T (2 * W) (n + 1) p 0 0 true)
  | _, _, some (O, m) => some (.T2 (2 * W) (n + 1) O m 0 0 true)

/-- `fromSweep`. -/
def fromN (Z : Option (Nat × Nat)) (p r : Bool) (W n : Nat) (e : Bool) : Option (Nat × Nat) → Option NS
  | none => endN W n e r Z p
  | some (t, l) => some (match Z with
      | none => .T W n p t l r
      | some (O, m) => .T2 W n O m t l r)

def pOf (Z : Option (Nat × Nat)) (p : Bool) : Bool := match Z with
  | none => p
  | some (O, m) => O.testBit m

theorem up_2 (W n : Nat) : up (2 * W) (n + 1) = false :: up W n := up_two W n false

theorem fromN_ok {Z : Option (Nat × Nat)} {p r : Bool} {W n : Nat} {e : Bool} {x : Option (Nat × Nat)} {b : NS} (hW : W < 2 ^ n)
    (h : fromN Z p r W n e x = some b) : fromSweep (upO Z) (pOf Z p) r (up W n, e, upO x) = some (toAS b) := by
  cases x with
  | some x =>
    obtain ⟨t, l⟩ := x
    cases Z with
    | none => simp only [fromN, Option.some.injEq] at h; subst h; rfl
    | some Z => obtain ⟨O, m⟩ := Z; simp only [fromN, Option.some.injEq] at h; subst h; rfl
  | none =>
    have e1 : up (W ^^^ (p.toNat <<< n)) n = up W n := by
      apply up_congr; intro k hk
      rw [Nat.testBit_xor, Nat.testBit_shiftLeft]; simp [show ¬ k ≥ n by omega]
    have e2 : (W ^^^ (p.toNat <<< n)).testBit n = p := by
      rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_lt_two_pow hW]; cases p <;> simp
    cases Z with
    | none =>
      cases e <;> cases r <;> simp only [fromN, endN, Option.some.injEq] at h <;> subst h <;>
        simp only [toAS, st2, fromSweep, endS, upO, pOf, up_2, e1, e2] <;> rfl
    | some Z =>
      obtain ⟨O, m⟩ := Z
      cases e <;> cases r <;> simp only [fromN, endN, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
        simp only [toAS, st2, fromSweep, endS, upO, pOf, up_2] <;> rfl

/-- `coreP`. -/
def coreNP (w n : Nat) (p : Bool) (t l : Nat) (r : Bool) : Option NS :=
  match swpE w n t l with
  | none => none
  | some (a, W, nW, e, x) => fromN none (bne p a) r W (nW + 1) e x

theorem coreNP_ok {w n : Nat} {p : Bool} {t l : Nat} {r : Bool} {b : NS} (h : coreNP w n p t l r = some b) :
    coreP (up w n) p (up t l) r = some (toAS b) := by
  unfold coreNP at h
  cases hs : swpE w n t l with
  | none => rw [hs] at h; simp at h
  | some x =>
    rw [hs] at h
    obtain ⟨h1, h2, h3⟩ := swpE_ok hs [false]
    obtain ⟨a, W, nW, e, x⟩ := x
    simp only at h h1 h2 h3
    have := fromN_ok (Nat.lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))) h
    unfold coreP
    rw [h1, h2, ← up_top h3]
    exact this

/-- `coreO` for a far part `O` that is empty or starts with a 1. -/
def coreNO (N n O m : Nat) (t l : Nat) (r : Bool) : Option NS :=
  bif Nat.beq m 0 then
    (bif O.testBit 0 then coreNP N (n + 1) false t l r else coreNP N n true t l r)
  else bif O.testBit 0 && (Nat.beq (m % 2) 0 && Nat.beq (O &&& odds (m + 1)) 0) then
    match swpE N n t l with
    | none => none
    | some (a, W, nW, e, x) =>
      bif a then fromN (some (O ^^^ 1, m)) false r W nW e x
      else
        let P := ul 64 2 (m + 1) O
        bif Nat.beq (low (m + 1) (U 2 P ^^^ O)) 0 then fromN (some (2 * P, m + 1)) false r W nW e x else none
  else none

theorem flip0 (Q i : Nat) (hQ : Q.testBit 0 = true) : (Q ^^^ 1).testBit i = (decide (i ≠ 0) && Q.testBit i) := by
  rw [Nat.testBit_xor]
  cases i with
  | zero => rw [hQ]; rfl
  | succ i => rw [Nat.testBit_succ (x := 1)]; simp

theorem odds_ev {O m : Nat} (h1 : Nat.beq (m % 2) 0 = true) (h2 : Nat.beq (O &&& odds (m + 1)) 0 = true) : Ev O m := by
  refine ⟨Nat.eq_of_beq_eq_true h1, fun i hi ho => ?_⟩
  have := congrArg (fun y => y.testBit i) (Nat.eq_of_beq_eq_true h2)
  simpa [Nat.testBit_and, odds_bit (show i < m + 1 by omega) ho] using this

theorem coreNO_ok {N n O m t l : Nat} {r : Bool} {b : NS} (hN : N < 2 ^ n) (h : coreNO N n O m t l r = some b) :
    coreO (up N n) (up O m) (O.testBit m) (up t l) r = some (toAS b) := by
  unfold coreNO at h
  cases h0 : Nat.beq m 0 with
  | true =>
    have : m = 0 := Nat.eq_of_beq_eq_true h0
    subst this
    rw [h0, Bool.cond_true] at h
    simp only [up, coreO]
    cases h1 : O.testBit 0 with
    | true =>
      rw [h1, Bool.cond_true] at h
      have := coreNP_ok h
      rw [up_top hN] at this
      simpa using this
    | false =>
      rw [h1, Bool.cond_false] at h
      simpa using coreNP_ok h
  | false =>
    have hm : 0 < m := by
      apply Classical.byContradiction; intro hc
      have : m = 0 := by omega
      subst this; exact absurd h0 (by decide)
    rw [h0, Bool.cond_false] at h
    cases h1 : (O.testBit 0 && (Nat.beq (m % 2) 0 && Nat.beq (O &&& odds (m + 1)) 0)) with
    | false => rw [h1] at h; simp at h
    | true =>
    rw [h1, Bool.cond_true] at h
    simp only [Bool.and_eq_true] at h1
    have hE := odds_ev h1.2.1 h1.2.2
    cases hs : swpE N n t l with
    | none => rw [hs] at h; simp at h
    | some x =>
    rw [hs] at h
    obtain ⟨g1, g2, g3⟩ := swpE_ok hs []
    obtain ⟨a, W, nW, e, x⟩ := x
    simp only [List.append_nil] at h g1 g2 g3
    obtain ⟨u, hu⟩ : ∃ u, m = u + 1 := ⟨m - 1, by omega⟩
    have hO1 : up O m = true :: up (O >>> 1) u := by rw [hu]; simp only [up, h1.1]
    cases a with
    | true =>
      rw [Bool.cond_true] at h
      have key := fromN_ok g3 h
      rw [hO1]
      simp only [coreO, g2, ↓reduceIte, g1]
      have e2 : upO (some (O ^^^ 1, m)) = some (false :: up (O >>> 1) u) := by
        simp only [upO, hu, up]
        congr 2
        · rw [flip0 _ _ h1.1]; rfl
        · apply up_congr; intro k _
          rw [tb1, tb1, flip0 _ _ h1.1]; simp
      have e3 : pOf (some (O ^^^ 1, m)) false = O.testBit m := by
        simp only [pOf]; rw [flip0 _ _ h1.1]; simp [show m ≠ 0 by omega]
      rw [e2, e3] at key
      exact key
    | false =>
      rw [Bool.cond_false] at h
      revert h
      generalize ul 64 2 (m + 1) O = P
      cases c2 : Nat.beq (low (m + 1) (U 2 P ^^^ O)) 0 with
      | false => simp
      | true =>
      rw [Bool.cond_true]
      intro h
      have key := fromN_ok g3 h
      obtain ⟨hE', ws, e4, e5, hl, e6⟩ := even_words hm hE h1.1 (cg_low c2)
      rw [e4]
      simp only [coreO, g2, Bool.false_eq_true, ↓reduceIte, g1]
      rw [show rswL false [false] (sx false (true :: false :: dbl ws)).reverse = _ from far_even ws]
      have e2 : upO (some (2 * P, m + 1)) = some (false :: dbl (true :: sx true ws)) := by
        simp only [upO, up_2, e5]
      have e3 : pOf (some (2 * P, m + 1)) false = P.testBit m := by
        simp only [pOf]; rw [Nat.testBit_succ]; simp
      rw [e2, e3, ← e6] at key
      exact key

/-! ## Bringing a crossing to the normal form -/

/-- The first 1 of `O` below `m`, or `m`. -/
def tz1 : Nat → Nat → Nat → Nat
  | 0, i, _ => i
  | f + 1, i, O => bif O.testBit i then i else tz1 f (i + 1) O

theorem tz1_ok (O : Nat) : ∀ (f i : Nat), i ≤ tz1 f i O ∧ tz1 f i O ≤ i + f ∧ ∀ k, i ≤ k → k < tz1 f i O → O.testBit k = false := by
  intro f
  induction f with
  | zero => intro i; exact ⟨Nat.le_refl _, Nat.le_refl _, fun k h1 h2 => by simp only [tz1] at h2; omega⟩
  | succ f ih =>
    intro i
    unfold tz1
    cases h : O.testBit i with
    | true => exact ⟨Nat.le_refl _, by simp, fun k h1 h2 => by simp at h2; omega⟩
    | false =>
      obtain ⟨a, b, c⟩ := ih (i + 1)
      simp only [Bool.cond_false]
      refine ⟨by omega, by omega, fun k h1 h2 => ?_⟩
      by_cases hk : k = i
      · subst hk; exact h
      · exact c k (by omega) h2

theorem cfg_norm {N n O m : Nat} (hN : N < 2 ^ n) (s : List Bool) (r : Bool) :
    cfg (st2 N n O m s r) = cfg (st2 N (n + tz1 m 0 O) (O >>> tz1 m 0 O) (m - tz1 m 0 O) s r) := by
  obtain ⟨_, h1, h2⟩ := tz1_ok O m 0
  generalize tz1 m 0 O = z at *
  unfold st2
  rw [up_rep0 (O := O) (z := z) (fun i hi => h2 i (by omega) hi) (by omega), cfg_shifts, ← up_rep hN,
    Nat.testBit_shiftRight, show z + (m - z) = m by omega]

theorem coreO_norm {N n O m : Nat} (hN : N < 2 ^ n) (t : List Bool) (r : Bool) :
    coreO (up N n) (up O m) (O.testBit m) t r =
      coreO (up N (n + tz1 m 0 O)) (up (O >>> tz1 m 0 O) (m - tz1 m 0 O)) ((O >>> tz1 m 0 O).testBit (m - tz1 m 0 O)) t r := by
  obtain ⟨_, h1, h2⟩ := tz1_ok O m 0
  generalize tz1 m 0 O = z at *
  rw [up_rep0 (O := O) (z := z) (fun i hi => h2 i (by omega) hi) (by omega), up_rep hN,
    Nat.testBit_shiftRight, show z + (m - z) = m by omega]
  generalize up N n = L
  clear h1 h2 hN
  induction z generalizing L with
  | zero => simp
  | succ z ih =>
    have : ∀ (z : Nat) (L O : List Bool) (p : Bool), coreO L (List.replicate z false ++ O) p t r = coreO (L ++ List.replicate z false) O p t r := by
      intro z
      induction z with
      | zero => intro L O p; simp
      | succ z ih => intro L O p; rw [List.replicate_succ, List.cons_append]; simp only [coreO]; rw [ih]; simp
    exact this _ _ _ _

/-! ## The program -/

/-- One exact step. -/
def nstep : NS → Option NS
  | .T w n p s l r => coreNP w n p (2 * s + 1) (l + 1) r
  | .T2 N n O m s l r =>
    bif Nat.beq (N >>> n) 0 then
      let z := tz1 m 0 O
      coreNO N (n + z) (O >>> z) (m - z) (2 * s + 1) (l + 1) r
    else none
  | .EO W n p => coreNP W n p 0 0 false
  | .EO2 W n O m =>
    bif Nat.beq (W >>> n) 0 then
      let z := tz1 m 0 O
      coreNO W (n + z) (O >>> z) (m - z) 0 0 false
    else none

theorem nstep_ok {a b : NS} (h : nstep a = some b) : astep (toAS a) = some (toAS b) := by
  cases a with
  | T w n p s l r =>
    have := coreNP_ok h
    rw [up_cons] at this
    exact this
  | EO W n p => exact coreNP_ok h
  | T2 N n O m s l r =>
    simp only [nstep] at h
    cases hN : Nat.beq (N >>> n) 0 with
    | false => rw [hN] at h; simp at h
    | true =>
      rw [hN, Bool.cond_true] at h
      have hN' := lt_of_shr hN
      have := coreNO_ok (Nat.lt_of_lt_of_le hN' (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))) h
      rw [up_cons, ← coreO_norm hN'] at this
      exact this
  | EO2 W n O m =>
    simp only [nstep] at h
    cases hN : Nat.beq (W >>> n) 0 with
    | false => rw [hN] at h; simp at h
    | true =>
      rw [hN, Bool.cond_true] at h
      have hN' := lt_of_shr hN
      have := coreNO_ok (Nat.lt_of_lt_of_le hN' (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))) h
      rw [← coreO_norm hN'] at this
      exact this

/-- A jump, if there is one. -/
def jump (ks : List Nat) : NS → Option (NS × Nat)
  | .T w n p s l r =>
    bif Nat.beq (w >>> n) 0 && Nat.ble 1 n then
      match runT ks (2 ^ 60) ⟨w, n, s, l, n⟩ with
      | some o => some (.T o.z.w o.z.n (bne p o.q) o.z.s o.z.m r, o.acc)
      | none => none
    else none
  | .T2 N n O m s l r =>
    let z := tz1 m 0 O
    let O1 := O >>> z
    let m1 := m - z
    bif Nat.beq (N >>> n) 0 && (Nat.beq (m1 % 2) 0 && Nat.beq (O1 &&& odds (m1 + 1)) 0) then
      match runX ks (2 ^ 60) ⟨N, n + z, O1, m1, s, l⟩ with
      | some o => some (.T2 o.x.N o.x.n o.x.O o.x.m o.x.s o.x.l r, o.acc)
      | none => none
    else none
  | _ => none

theorem jump_ok {ks : List Nat} {a b : NS} {k : Nat} (h : jump ks a = some (b, k)) : Rch k (toAS a) (toAS b) := by
  cases a with
  | EO W n p => simp [jump] at h
  | EO2 W n O m => simp [jump] at h
  | T w n p s l r =>
    simp only [jump] at h
    cases c : (Nat.beq (w >>> n) 0 && Nat.ble 1 n) with
    | false => rw [c] at h; simp at h
    | true =>
    rw [c, Bool.cond_true] at h
    simp only [Bool.and_eq_true] at c
    have hw := lt_of_shr c.1
    cases hr : runT ks (2 ^ 60) ⟨w, n, s, l, n⟩ with
    | none => rw [hr] at h; simp at h
    | some o =>
      rw [hr] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2
      obtain ⟨_, key⟩ := runT_ok _ _ _ _ hr ⟨hw, Nat.le_of_ble_eq_true c.2, Nat.le_refl _, fun j h1 h2 => by
        have h1' : n ≤ j := h1
        have h2' : w.testBit j = true := h2
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) h1'))] at h2'
        exact absurd h2' (by decide)⟩
      obtain ⟨D, _, _, e3, e4⟩ := key 0 0 rfl (fun b => ⟨0, by rw [Si_zero]; unfold U; simp⟩) ⟨0, by rw [Si_zero]⟩
        (fun k hk => by simp at hk) (Nat.two_pow_pos _)
      have hD : D = 0 := by
        have h5 : U 0 o.B = 0 := by unfold U; simp
        rw [h5, zero_shl, Nat.xor_self, ← zero_shl o.R] at e3
        have h6 := shl_inj e3
        rw [← Si_zero o.j] at h6
        exact Si_inj h6
      have := e4 p [] r
      rw [hD] at this
      simp only [Nat.xor_zero, Nat.add_zero, List.append_nil, Nat.mul_zero, Nat.zero_mul, Nat.zero_add] at this
      exact this
  | T2 N n O m s l r =>
    simp only [jump] at h
    cases c : (Nat.beq (N >>> n) 0 && (Nat.beq ((m - tz1 m 0 O) % 2) 0 && Nat.beq ((O >>> tz1 m 0 O) &&& odds (m - tz1 m 0 O + 1)) 0)) with
    | false => rw [c] at h; simp at h
    | true =>
    rw [c, Bool.cond_true] at h
    simp only [Bool.and_eq_true] at c
    have hN := lt_of_shr c.1
    have hE := odds_ev c.2.1 c.2.2
    cases hr : runX ks (2 ^ 60) ⟨N, n + tz1 m 0 O, O >>> tz1 m 0 O, m - tz1 m 0 O, s, l⟩ with
    | none => rw [hr] at h; simp at h
    | some o =>
      rw [hr] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2
      obtain ⟨_, _, _, key⟩ := runX_ok _ _ _ _ hr ⟨Nat.lt_of_lt_of_le hN (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)), hE⟩
      obtain ⟨P, _, q2, _, q4⟩ := key _ _ (Nat.le_refl _) hE (fun _ _ => rfl)
      have hm : o.x.m + o.k = m - tz1 m 0 O := by assumption
      have := q4 [] r
      simp only [List.append_nil, Nat.sub_self, Nat.mul_zero, Nat.zero_mul, Nat.zero_add] at this
      obtain ⟨u, hu, hs⟩ := this
      refine ⟨u, hu, ?_⟩
      show steps u (cfg (st2 N n O m (up s l) r)) = some (cfg (st2 o.x.N o.x.n o.x.O o.x.m (up o.x.s o.x.l) r))
      rw [cfg_norm hN, hs, show m - tz1 m 0 O - o.k = o.x.m by omega]
      unfold st2
      rw [up_congr o.x.m P o.x.O (fun i hi => q2 i (by omega)), q2 o.x.m (by omega)]

/-- A jump, or one exact step. -/
def nx (ks : List Nat) (a : NS) : Option (NS × Nat) :=
  match jump ks a with
  | some b => some b
  | none =>
    match nstep a with
    | some b => some (b, 1)
    | none => none

theorem nx_ok {ks : List Nat} {a b : NS} {k : Nat} (h : nx ks a = some (b, k)) : Rch k (toAS a) (toAS b) := by
  unfold nx at h
  cases hj : jump ks a with
  | some c => rw [hj] at h; simp only [Option.some.injEq] at h; subst h; exact jump_ok hj
  | none =>
    rw [hj] at h
    cases hs : nstep a with
    | none => rw [hs] at h; simp at h
    | some c =>
      rw [hs] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2
      obtain ⟨n, hn⟩ := astep_sim _ _ (nstep_ok hs)
      exact ⟨n + 1, by omega, hn⟩

/-- Run until `N` steps are certain. -/
def far (ks : List Nat) (N : Nat) : Nat → NS → Nat → Bool
  | 0, _, _ => false
  | f + 1, a, acc =>
    bif Nat.ble N acc then true
    else match nx ks a with
      | some (b, k) => far ks N f b (acc + k)
      | none => false

theorem far_ok (ks : List Nat) (N : Nat) : ∀ (f : Nat) (a : NS) (acc : Nat), far ks N f a acc = true →
    ∃ b k, N ≤ acc + k ∧ Rch k (toAS a) b := by
  intro f
  induction f with
  | zero => intro a acc h; simp [far] at h
  | succ f ih =>
    intro a acc h
    unfold far at h
    cases h1 : Nat.ble N acc with
    | true => exact ⟨_, 0, Nat.le_of_ble_eq_true h1, 0, Nat.le_refl 0, rfl⟩
    | false =>
      rw [h1, Bool.cond_false] at h
      cases h2 : nx ks a with
      | none => rw [h2] at h; simp at h
      | some x =>
        rw [h2] at h
        obtain ⟨b, k⟩ := x
        obtain ⟨c, k', h3, h4⟩ := ih b (acc + k) h
        exact ⟨c, k + k', by omega, (nx_ok h2).seq h4⟩

/-- The same, for the machine: a tape that the list program starts from does not halt within `N` steps. -/
theorem far_steps {ks : List Nat} {N f : Nat} {a : NS} (h : far ks N f a 0 = true) : ∃ c, steps N (cfg (toAS a)) = some c := by
  obtain ⟨b, k, h1, k', h2, h3⟩ := far_ok ks N f a 0 h
  have h4 : k' = N + (k' - N) := by omega
  rw [h4] at h3
  exact TM.steps_le trans h3

end H75625
