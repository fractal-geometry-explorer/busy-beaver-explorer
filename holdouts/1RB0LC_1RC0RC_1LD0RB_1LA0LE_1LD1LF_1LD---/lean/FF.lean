import Rules

/-!
# Many plain carries in closed form

`counter.fast_forward` advances the bottom run of digits by `K` plain carries at once.  Here the run is a list
`ds` of digits `(k, u, v)` (bit, `u`, `v`), least significant first; its items are `seg ds`.

`ff ds K` is the closed form: digit `i` toggles once for each carry that reaches it, and gains one `u` on each
toggle from 0 to 1.  `ffOK ds K` says that all `K` carries are plain: no digit runs out of `v`, no `d1` with
`u < 2` is passed, and the carry never leaves the run.  This is `counter.next_special`'s condition.

`ff_reach`: under `ffOK ds K`, the machine goes from `Kc (P ++ seg ds) (a+1) (b+1)` to
`Kc (P ++ seg (ff ds K)) (a+1+K) (b+1+2K)`.
-/

namespace H83065

open TM

abbrev Dig := Bool × Nat × Nat

def dg (x : Dig) : It := .d x.1 x.2.1 x.2.2

/-- The items of a run of digits given least significant first. -/
def seg (ds : List Dig) : List It := (ds.map dg).reverse

/-- One plain carry on the run (`none` if it is not plain). -/
def carry1 : List Dig → Option (List Dig)
  | [] => none
  | (true, u, v) :: r => if 2 ≤ u ∧ 1 ≤ v then (carry1 r).map ((false, u, v - 1) :: ·) else none
  | (false, u, v) :: r => if 2 ≤ v then some ((true, u + 1, v - 1) :: r) else none

def ff : List Dig → Nat → List Dig
  | [], _ => []
  | (k, u, v) :: r, K => (decide ((k.toNat + K) % 2 = 1), u + (K + 1 - k.toNat) / 2, v - K) :: ff r ((k.toNat + K) / 2)

def ffOK : List Dig → Nat → Bool
  | [], K => K == 0
  | (k, u, v) :: r, K =>
    (K == 0 || decide (K + 1 ≤ v)) && (!k || K == 0 || decide (2 ≤ u)) && (k || u != 0 || decide (K ≤ 1))
      && ffOK r ((k.toNat + K) / 2)

theorem carry1_shape (ds ds' : List Dig) (h : carry1 ds = some ds') :
    ∃ (os : List (Nat × Nat)) (u v : Nat) (r : List Dig), ds = os.map (fun o => ((true, o.1 + 2, o.2 + 1) : Dig)) ++ (false, u, v + 2) :: r ∧
      ds' = os.map (fun o => ((false, o.1 + 2, o.2) : Dig)) ++ (true, u + 1, v + 1) :: r := by
  induction ds generalizing ds' with
  | nil => simp [carry1] at h
  | cons d r ih =>
    obtain ⟨k, u, v⟩ := d
    cases k with
    | false =>
      simp only [carry1] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h
        exact ⟨[], u, v - 2, r, by simp; omega, by simp; omega⟩
      · simp at h
    | true =>
      simp only [carry1] at h
      split at h
      · rename_i hc
        cases hr : carry1 r with
        | none => simp [hr] at h
        | some r' =>
          simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
          obtain ⟨os, u', v', r'', h1, h2⟩ := ih r' hr
          refine ⟨(u - 2, v - 1) :: os, u', v', r'', ?_, ?_⟩
          · simp [h1]; omega
          · simp [h2]; omega
      · simp at h

theorem seg_append (xs ys : List Dig) : seg (xs ++ ys) = seg ys ++ seg xs := by simp [seg]

theorem carry1_reach (P : List It) (ds ds' : List Dig) (h : carry1 ds = some ds') (a b : Nat) :
    Reach (Kc (P ++ seg ds) (a + 1) (b + 1)) (Kc (P ++ seg ds') (a + 2) (b + 3)) := by
  obtain ⟨os, u, v, r, rfl, rfl⟩ := carry1_shape ds ds' h
  have e1 : P ++ seg (os.map (fun o => ((true, o.1 + 2, o.2 + 1) : Dig)) ++ (false, u, v + 2) :: r)
      = (P ++ seg r) ++ [.d false u (v + 1 + 1)] ++ (os.map pd).reverse := by
    simp [seg, dg, pd, Function.comp_def]
  have e2 : P ++ seg (os.map (fun o => ((false, o.1 + 2, o.2) : Dig)) ++ (true, u + 1, v + 1) :: r)
      = (P ++ seg r) ++ [.d true (u + 1) (v + 1)] ++ (os.map cd).reverse := by
    simp [seg, dg, cd, Function.comp_def]
  rw [e1, e2]; exact r_carry _ u (v + 1) os a b

theorem ff_zero (ds : List Dig) : ff ds 0 = ds := by
  induction ds with
  | nil => rfl
  | cons d r ih =>
    obtain ⟨k, u, v⟩ := d
    cases k <;> simp [ff, ih]

theorem ffOK_mono (ds : List Dig) (K K' : Nat) (h : ffOK ds K = true) (hK : K' ≤ K) : ffOK ds K' = true := by
  induction ds generalizing K K' with
  | nil => simp [ffOK] at h ⊢; omega
  | cons d r ih =>
    obtain ⟨k, u, v⟩ := d
    simp only [ffOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
      bne_iff_ne, ne_eq] at h ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, ih _ _ h4 (by omega)⟩
    · cases k <;> simp_all <;> omega
    · cases k <;> simp_all <;> omega

theorem ff_succ (ds : List Dig) (K : Nat) (h : ffOK ds (K + 1) = true) : carry1 (ff ds K) = some (ff ds (K + 1)) := by
  induction ds generalizing K with
  | nil => simp [ffOK] at h
  | cons d r ih =>
    obtain ⟨k, u, v⟩ := d
    simp only [ffOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
      bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨m, rfl | rfl⟩ : ∃ m, K = 2 * m ∨ K = 2 * m + 1 := ⟨K / 2, by omega⟩
    · cases k with
      | false =>
        have e1 : (false.toNat + 2 * m) % 2 = 0 := by first | (simp; done) | (simp; omega)
        have e2 : (false.toNat + (2 * m + 1)) % 2 = 1 := by first | (simp; done) | (simp; omega)
        have e3 : (false.toNat + (2 * m + 1)) / 2 = (false.toNat + 2 * m) / 2 := by first | (simp; done) | (simp; omega)
        simp only [ff, e1, e2, e3]
        simp [carry1] at h1 ⊢
        refine ⟨?_, ?_, ?_⟩ <;> omega
      | true =>
        have e1 : (true.toNat + 2 * m) % 2 = 1 := by first | (simp; done) | (simp; omega)
        have e2 : (true.toNat + (2 * m + 1)) % 2 = 0 := by first | (simp; done) | (simp; omega)
        have e3 : (true.toNat + (2 * m + 1)) / 2 = (true.toNat + 2 * m) / 2 + 1 := by first | (simp; done) | (simp; omega)
        rw [e3] at h4
        simp only [ff, e1, e2, e3, carry1, decide_true, ih _ h4]
        simp at h1 h2 ⊢
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
    · cases k with
      | false =>
        have e1 : (false.toNat + (2 * m + 1)) % 2 = 1 := by first | (simp; done) | (simp; omega)
        have e2 : (false.toNat + (2 * m + 1 + 1)) % 2 = 0 := by first | (simp; done) | (simp; omega)
        have e3 : (false.toNat + (2 * m + 1 + 1)) / 2 = (false.toNat + (2 * m + 1)) / 2 + 1 := by first | (simp; done) | (simp; omega)
        rw [e3] at h4
        simp only [ff, e1, e2, e3, carry1, decide_true, ih _ h4]
        simp at h1 h3 ⊢
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
      | true =>
        have e1 : (true.toNat + (2 * m + 1)) % 2 = 0 := by first | (simp; done) | (simp; omega)
        have e2 : (true.toNat + (2 * m + 1 + 1)) % 2 = 1 := by first | (simp; done) | (simp; omega)
        have e3 : (true.toNat + (2 * m + 1 + 1)) / 2 = (true.toNat + (2 * m + 1)) / 2 := by first | (simp; done) | (simp; omega)
        simp only [ff, e1, e2, e3]
        simp [carry1] at h1 ⊢
        refine ⟨?_, ?_, ?_⟩ <;> omega

theorem ff_reach (P : List It) (ds : List Dig) (K a b : Nat) (h : ffOK ds K = true) :
    Reach (Kc (P ++ seg ds) (a + 1) (b + 1)) (Kc (P ++ seg (ff ds K)) (a + 1 + K) (b + 1 + 2 * K)) := by
  induction K with
  | zero => rw [ff_zero]; exact Reach.refl _
  | succ K ih =>
    refine (ih (ffOK_mono ds _ _ h (by omega))).trans ?_
    have := carry1_reach P _ _ (ff_succ ds K h) (a + K) (b + 2 * K)
    have e1 : a + 1 + K = a + K + 1 := by omega
    have e2 : b + 1 + 2 * K = b + 2 * K + 1 := by omega
    have e3 : a + 1 + (K + 1) = a + K + 2 := by omega
    have e4 : b + 1 + 2 * (K + 1) = b + 2 * K + 3 := by omega
    rw [e1, e2, e3, e4]; exact this

/-! ## A run split into a lower and an upper part -/

/-- The number of carries that leave the digits `xs` (least significant first) when `K` carries enter them. -/
def cout : List Dig → Nat → Nat
  | [], K => K
  | (k, _, _) :: r, K => cout r ((k.toNat + K) / 2)

/-- `ffOK` without the condition that no carry leaves the digits. -/
def ffOKp : List Dig → Nat → Bool
  | [], _ => true
  | (k, u, v) :: r, K =>
    (K == 0 || decide (K + 1 ≤ v)) && (!k || K == 0 || decide (2 ≤ u)) && (k || u != 0 || decide (K ≤ 1))
      && ffOKp r ((k.toNat + K) / 2)

theorem ff_append (xs ys : List Dig) (K : Nat) : ff (xs ++ ys) K = ff xs K ++ ff ys (cout xs K) := by
  induction xs generalizing K with
  | nil => rfl
  | cons d r ih => obtain ⟨k, u, v⟩ := d; simp [ff, cout, ih]

theorem ffOK_append (xs ys : List Dig) (K : Nat) : ffOK (xs ++ ys) K = (ffOKp xs K && ffOK ys (cout xs K)) := by
  induction xs generalizing K with
  | nil => simp [ffOKp, cout]
  | cons d r ih => obtain ⟨k, u, v⟩ := d; simp [ffOK, ffOKp, cout, ih, Bool.and_assoc]

end H83065
