import BlockRules
import TM.FuelRun

/-!
# What the fast run reaches, the machine reaches

`Way.app_ok`: a checked way holds for every number of rounds that fits.  `no_halt`: when `drive` comes to more than `T` cells, there is no halt in
the first `T` steps.  Kernel only; the run itself is in `BlockLong.lean`.
-/

namespace H180047.BlockMap

open TM

theorem relL_ok {p : Num → Num → Bool} {v w : Nat → Nat} (hp : ∀ x y, p x y = true → ev v x = ev w y) :
    ∀ {a b}, rel.relL p a b = true → dL v a = dL w b
  | [], [], _ => rfl
  | (x, n) :: s, (y, m) :: t, h => by
    simp only [rel.relL, Bool.and_eq_true] at h
    simp only [dL, hp _ _ h.1.1, hp _ _ h.1.2, relL_ok hp h.2]
  | [], _ :: _, h => by simp [rel.relL] at h
  | _ :: _, [], h => by simp [rel.relL] at h

theorem relR_ok {p : Num → Num → Bool} {v w : Nat → Nat} (hp : ∀ x y, p x y = true → ev v x = ev w y) :
    ∀ {a b}, rel.relR p a b = true → dR v a = dR w b
  | [], [], _ => rfl
  | (z, x, n) :: s, (z', y, m) :: t, h => by
    simp only [rel.relR, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [dR, h.1.1.1, hp _ _ h.1.1.2, hp _ _ h.1.2, relR_ok hp h.2]
  | [], _ :: _, h => by simp [rel.relR] at h
  | _ :: _, [], h => by simp [rel.relR] at h

theorem rel_ok {p : Num → Num → Bool} {v w : Nat → Nat} (hp : ∀ x y, p x y = true → ev v x = ev w y) {a b : S}
    (h : rel p a b = true) : den v a = den w b := by
  simp only [rel, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hc : ∀ r, dC v a.cur r = dC w b.cur r := by
    intro r
    generalize a.cur = x at h3
    generalize b.cur = y at h3
    match x, y, h3 with
    | none, none, _ => rfl
    | some (z, x), some (z', y), h =>
      simp only [rel.relC, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [dC, h.1, hp _ _ h.2]
  simp only [den, h1, hp _ _ h2, relL_ok hp h4, relR_ok hp h5, hc]

/-! ## The numbers -/

theorem respec1_ok {v : Array Nat} {k : Int} {j r} (h : respec1 v (k, j) = some r) : (r : Int) = k + val v j := by
  unfold respec1 at h
  split at h
  · next e => cases h; simp only at e; simp [e]
  · split at h
    · next e => cases h; simp only at e ⊢; omega
    · split at h
      · next e => cases h; simp only at e ⊢; omega
      · cases h

theorem respecL_ok {v : Array Nat} : ∀ {sp l}, respecL v sp = some l → ∀ {i : Nat} {k : Int} {j : Nat}, sp[i]? = some (k, j) →
    ((l.getD i 0 : Nat) : Int) = k + val v j
  | [], _, _, _, _, _, hi => by simp at hi
  | x :: t, l, h, i, k, j, hi => by
    simp only [respecL] at h
    split at h
    · next a l' ha hl =>
      cases h
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact respec1_ok ha
      | succ i => simp only [List.getElem?_cons_succ] at hi; exact respecL_ok hl hi
    · cases h

theorem val_toArray (l : List Nat) (i : Nat) : val l.toArray i = l.getD i 0 := by simp [val, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem respec_ok {sp : Spec} {v w : Array Nat} (h : respec sp v = some w) {i : Nat} {k : Int} {j : Nat} (hi : sp[i]? = some (k, j)) :
    (val w i : Int) = k + val v j := by
  simp only [respec, Option.map_eq_some_iff] at h
  obtain ⟨l, hl, rfl⟩ := h
  rw [val_toArray]
  exact respecL_ok hl (by simpa using hi)

theorem shift1_ok {t w r} {d : Int} (h : shift1 t w d = some r) : (r : Int) = w + t * d := by
  unfold shift1 at h
  split at h
  · next e => cases h; simp [e]
  · split at h
    · next e => cases h; rw [Int.natCast_add, Int.natCast_mul, Int.natAbs_of_nonneg e]
    · next e =>
      dsimp only at h
      split at h
      · next g =>
        cases h
        have : ((t * d.natAbs : Nat) : Int) = - (t * d) := by
          rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonpos (by omega), Int.mul_neg]
        omega
      · cases h

theorem shiftL_ok {t : Nat} {d : Array Int} : ∀ {l l' : List Nat} {j : Nat}, shiftL t d j l = some l' → ∀ i, i < l.length →
    ((l'.getD i 0 : Nat) : Int) = l.getD i 0 + t * dl d (j + i)
  | [], _, _, _, _, hi => by simp at hi
  | x :: l, l', j, h, i, hi => by
    simp only [shiftL] at h
    split at h
    · next a l' ha hl =>
      cases h
      cases i with
      | zero => exact shift1_ok ha
      | succ i =>
        have := shiftL_ok hl i (by simpa using hi)
        rw [show j + (i + 1) = j + 1 + i by omega]; exact this
    · cases h

theorem shiftL_len {t : Nat} {d : Array Int} : ∀ {l l' : List Nat} {j : Nat}, shiftL t d j l = some l' → l'.length = l.length
  | [], _, _, h => by cases h; rfl
  | x :: l, l', j, h => by
    simp only [shiftL] at h
    split at h
    · next a l' ha hl => cases h; simp [shiftL_len hl]
    · cases h

theorem shift_ok {t : Nat} {d : Array Int} {w w' : Array Nat} (h : shift t d w = some w') (i : Nat) :
    (val w' i : Int) = val w i + t * dl d i := by
  unfold shift at h
  split at h
  · next hs =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    rw [val_toArray]
    by_cases hi : i < w.size
    · have := shiftL_ok hl i (by simpa using hi)
      simp only [Nat.zero_add] at this
      rw [this]
      simp [val, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
    · have e := shiftL_len hl
      have h1 : l.getD i 0 = 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show l.length ≤ i by rw [e]; simpa using hi)]
      have h2 : val w i = 0 := by simp [val, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (show w.size ≤ i by omega)]
      have h3 : dl d i = 0 := by simp [dl, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (show d.size ≤ i by omega)]
      rw [h1, h2, h3]; simp
  · cases h

/-! ## A way, any number of rounds -/

theorem same_ok {sp : Spec} {v w : Array Nat} (h0 : val v 0 = 0) (hw : val w 0 = 0) (h : respec sp v = some w) (x y : Num)
    (hs : same sp x y = true) : ev (val v) x = ev (val w) y := by
  unfold same at hs
  split at hs
  · next e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    simp only [ev, e, hs.1, hs.2, h0, hw]
  · split at hs
    · next e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      have := respec_ok h e
      rw [hs.1] at this
      simp only [ev]; omega
    · cases hs

theorem sameAt_ok {sp : Spec} {v w : Array Nat} (hw : val w 0 = 0) (h : respec sp v = some w) (x y : Num)
    (hs : sameAt v sp x y = true) : ev (val v) x = ev (val w) y := by
  unfold sameAt at hs
  split at hs
  · next e =>
    simp only [decide_eq_true_eq] at hs
    simp only [ev, e, hs, hw]; omega
  · split at hs
    · next e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      have := respec_ok h e
      rw [hs.1] at this
      simp only [ev]; omega
    · cases hs

theorem moved_ok {d : Array Int} {u u' : Nat → Nat} (h : ∀ i, (u' i : Int) = u i + dl d i) (x y : Num)
    (hs : moved d x y = true) : ev u y = ev u' x := by
  simp only [moved, Bool.and_eq_true, decide_eq_true_eq] at hs
  have := h x.i
  simp only [ev, ← hs.1]; omega

/-- The numbers after `j` of the rounds. -/
def after (d : Array Int) (w : Array Nat) (j i : Nat) : Nat := (val w i + j * dl d i : Int).toNat

theorem after_ok {t : Nat} {d : Array Int} {w w' : Array Nat} (h : shift t d w = some w') {j : Nat} (hj : j ≤ t) (i : Nat) :
    (after d w j i : Int) = val w i + j * dl d i := by
  have h1 := shift_ok h i
  have h2 : 0 ≤ (val w i + j * dl d i : Int) := by
    by_cases hd : 0 ≤ dl d i
    · have := Int.mul_nonneg (Int.natCast_nonneg j) hd; omega
    · have : (t : Int) * dl d i ≤ j * dl d i := Int.mul_le_mul_of_nonpos_right (by omega) (by omega)
      omega
  exact Int.toNat_of_nonneg h2

theorem rel_symm_moved {d : Array Int} {u u' : Nat → Nat} (h : ∀ i, (u' i : Int) = u i + dl d i) {a b : S}
    (hr : rel (moved d) a b = true) : den u b = den u' a :=
  (rel_ok (fun x y hs => (moved_ok h x y hs).symm) hr).symm

theorem Way.app_ok {a : S} {y : Way} (hy : y.ok a = true) {v w' : Array Nat} (h0 : val v 0 = 0) (h : y.app v = some w') :
    val w' 0 = 0 ∧ Reach (den (val v) a) (den (val w') y.s) := by
  simp only [Way.ok, Bool.and_eq_true, decide_eq_true_eq] at hy
  obtain ⟨⟨hs0, hd0⟩, hy⟩ := hy
  split at hy
  · cases hy
  next b hb =>
  simp only [Bool.and_eq_true] at hy
  obtain ⟨h1, hy⟩ := hy
  split at hy
  · cases hy
  next c hc =>
  unfold Way.app at h
  split at h
  · cases h
  next w hw =>
  dsimp only at h
  split at h
  · cases h
  generalize rounds y.d w = t at h
  have hw0 : val w 0 = 0 := by have := respec_ok hw hs0; omega
  have hw0' : val w' 0 = 0 := by have := shift_ok h 0; rw [hd0] at this; omega
  refine ⟨hw0', (runN_ok h0 hb).trans ?_⟩
  rw [rel_ok (fun x y => same_ok h0 hw0 hw x y) h1]
  have key : ∀ j, j ≤ t → Reach (den (val w) y.s) (den (after y.d w j) y.s) := by
    intro j
    induction j with
    | zero => intro _; exact .of_eq (by congr 1; funext i; simp [after])
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans ?_
      have h0j : after y.d w j 0 = 0 := by simp [after, hw0, hd0]
      refine (sym_ok h0j hc).trans (.of_eq (rel_symm_moved (fun i => ?_) hy))
      rw [after_ok h hj, after_ok h (by omega : j ≤ t)]
      rw [Int.natCast_succ, Int.add_mul]; omega
  refine (key t (Nat.le_refl _)).trans (.of_eq ?_)
  congr 1; funext i
  have h1 := after_ok h (Nat.le_refl t) i
  have h2 := shift_ok h i
  omega

theorem joinL_ok {v : Nat → Nat} (h0 : v 0 = 0) : ∀ l, dL v (joinL l) = dL v l
  | [] => rfl
  | (a, n) :: t => by
    unfold joinL
    split
    · next e => subst e; simp only [dL, ev_k h0, joinL_ok h0 t]; rfl
    · rw [pushL_ok h0, joinL_ok h0 t]; rfl

theorem joinR_ok {v : Nat → Nat} (h0 : v 0 = 0) : ∀ l, dR v (joinR l) = dR v l
  | [] => rfl
  | (z, a, n) :: t => by
    unfold joinR
    split
    · next e => subst e; simp only [dR, ev_k h0, joinR_ok h0 t]; rfl
    · rw [pushR_ok h0, joinR_ok h0 t]; rfl

theorem rename_ok {s s' : S} {v w : Array Nat} (h0 : val v 0 = 0) (h : rename s v = some (s', w)) :
    val w 0 = 0 ∧ den (val v) s = den (val w) s' := by
  unfold rename at h
  generalize normal s v = x at h
  obtain ⟨s1, sp⟩ := x
  dsimp only at h
  split at h
  · next hh =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    split at h
    · cases h
    next w' hw =>
    cases h
    have hv0 : val w 0 = 0 := by have := respec_ok hw hh.1; omega
    refine ⟨hv0, ?_⟩
    rw [rel_ok (fun x y => sameAt_ok hv0 hw x y) hh.2]
    simp only [den, joinL_ok hv0, joinR_ok hv0]
  · cases h

theorem drive_ok {T : Nat} : ∀ {f h s v x s' v'}, val v 0 = 0 → (drive T f h s v x).1 = some (s', v') →
    Reach (den (val v) s) (den (val v') s') ∧ s'.cur.isSome = true ∧ T < lenR v' s'.R
  | 0, _, _, _, _, _, _, _, h => by simp [drive] at h
  | f + 1, m, s, v, x, s', v', h0, h => by
    unfold drive at h
    split at h
    · next hh =>
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      exact ⟨.refl _, hh.1.2, hh.2⟩
    dsimp only at h
    split at h
    · next s1 v1 e =>
      split at e
      · split at e
        · next ea =>
          split at e
          · next w hw =>
            subst ea
            obtain ⟨hw0, r⟩ := Way.app_ok ‹Known›.ok h0 hw
            obtain ⟨h1, e⟩ := rename_ok hw0 e
            obtain ⟨r', g⟩ := drive_ok h1 h
            exact ⟨(e ▸ r).trans r', g⟩
          · cases e
        · cases e
      · cases e
    · split at h
      · next ok =>
        split at h
        · next w hw =>
          split at h
          · next e =>
            obtain ⟨hw0, r⟩ := Way.app_ok ok h0 hw
            obtain ⟨h1, e⟩ := rename_ok hw0 e
            obtain ⟨r', g⟩ := drive_ok h1 h
            exact ⟨(e ▸ r).trans r', g⟩
          · cases h
        · cases h
      · cases h

/-! ## From the length of the tape to the number of steps -/

theorem rep_at (b : Bool) (s : Tape) : ∀ n i, rep n [b] s (n + i) = s i
  | 0, i => by simp
  | n + 1, i => by rw [show n + 1 + i = n + i + 1 by omega]; exact rep_at b s n i

theorem cr_at (z c s i) : cr z c s (z + c + 3 + i) = s i := by
  unfold cr
  rw [show z + c + 3 + i = z + (c + 3 + i) by omega, rep_at, rep_at]

theorem cr_last (z c s) : cr z c s (z + c + 2) = true := by
  unfold cr
  rw [show z + c + 2 = z + (c + 2 + 0) by omega, rep_at, rep_app_comm', show c + 2 + 0 = c + 2 + 0 from rfl, rep_at]; rfl

theorem itr_at (z c s i) : ∀ n, itr n (cr z c) s (n * (z + c + 3) + i) = s i
  | 0 => by simp [itr]
  | n + 1 => by
    rw [show (n + 1) * (z + c + 3) + i = z + c + 3 + (n * (z + c + 3) + i) by rw [Nat.succ_mul]; omega]
    exact (cr_at z c _ _).trans (itr_at z c s i n)

theorem lenR_ok (v : Array Nat) : ∀ R, 0 < lenR v R → ∃ i, lenR v R ≤ i + 1 ∧ dR (val v) R i = true
  | [], h => by simp [lenR] at h
  | (z, c, n) :: t, h => by
    have e : lenR v ((z, c, n) :: t) = ev (val v) n * (z + 1 + ev (val v) c + 3) + lenR v t := by
      simp only [lenR, ev]; congr 2; omega
    rw [e] at h ⊢
    simp only [dR]
    by_cases ht : 0 < lenR v t
    · obtain ⟨i, hi, hd⟩ := lenR_ok v t ht
      exact ⟨ev (val v) n * (z + 1 + ev (val v) c + 3) + i, by omega, by rw [itr_at]; exact hd⟩
    · have e0 : lenR v t = 0 := by omega
      rw [e0] at h ⊢
      generalize ev (val v) c = C at *
      cases hn : ev (val v) n with
      | zero => rw [hn] at h; simp at h
      | succ N =>
        refine ⟨N * (z + 1 + C + 3) + (z + 1 + C + 2), by rw [Nat.succ_mul]; omega, ?_⟩
        have : itr (N + 1) (cr (z + 1) C) (dR (val v) t) = itr N (cr (z + 1) C) (cr (z + 1) C (dR (val v) t)) := (itr_comm _ _ N).symm
        rw [this, itr_at]; exact cr_last _ _ _

theorem start_ok : Reach init (den (val #[0]) start) := by
  refine ⟨3, ?_⟩
  show some (⟨cons true (cons false (cons true blank)), blank, .D⟩ : Config) = some ⟨cons true (cons false (cons true blank)), blank, .D⟩
  rfl

/-- What the run reaches gives the bound. -/
theorem no_halt {T f : Nat} (h : (drive T f {} start #[0] {}).1.isSome = true) : ∃ c, steps T init = some c := by
  obtain ⟨⟨s, v⟩, h⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨r, hc, hT⟩ := drive_ok (by rfl) h
  obtain ⟨n, hn⟩ := start_ok.trans r
  obtain ⟨i, hi, hd⟩ := lenR_ok v s.R (by omega)
  obtain ⟨⟨z, c⟩, hc⟩ := Option.isSome_iff_exists.1 hc
  have hk : ∃ k, T ≤ k ∧ (den (val v) s).r (k + 1) = true := by
    have h1 : dC (val v) s.cur (dR (val v) s.R) (z + ev (val v) c + 3 + i) = true := by rw [hc]; simp only [dC]; rw [cr_at]; exact hd
    obtain ⟨m, b, cur, L, R⟩ := s
    cases m
    · exact ⟨z + ev (val v) c + 2 + i, by omega, h1 ▸ congrArg _ (by omega)⟩
    · exact ⟨z + ev (val v) c + 2 + i, by omega, h1 ▸ congrArg _ (by omega)⟩
    · exact ⟨z + ev (val v) c + 3 + i, by omega, h1⟩
    · exact ⟨z + ev (val v) c + 3 + i, by omega, h1⟩
  obtain ⟨k, hk, h1⟩ := hk
  obtain ⟨c', hc'⟩ := FuelRun.time_right hn h1
  rw [show k = T + (k - T) by omega] at hc'
  exact steps_le H180047.trans hc'

/-- The length to reach. -/
def goal : Nat := 10 ^ 100000

/-- The run to that length, as a compiled definition. -/
def goalRun : Bool := (drive goal 1000000000 {} start #[0] {}).1.isSome

end H180047.BlockMap
