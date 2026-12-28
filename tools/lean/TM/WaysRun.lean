import TM.Ways
import TM.FuelRun

/-!
# What the run in blocks reaches, the machine reaches

`no_halt`: when `drive` (`TM/Ways.lean`) comes past `N` blocks on one side, the machine makes `N` steps from blank tape without halting.  Kernel only; the
run itself is evaluated by `native_decide` (`holdouts/ways_deep.py` writes the files for one machine).
-/

namespace TM.Ways

open TM

variable {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)}

def Reach (δ : Q → Bool → Option (Bool × Dir × Q)) (a b : Cfg Q) : Prop := ∃ n, steps δ n a = some b

theorem Reach.refl (a) : Reach δ a a := ⟨0, rfl⟩
theorem Reach.trans {a b c} : Reach δ a b → Reach δ b c → Reach δ a c
  | ⟨_, h⟩, ⟨_, k⟩ => ⟨_, steps_seq δ h k⟩
theorem Reach.of_eq {a b} (h : a = b) : Reach δ a b := h ▸ .refl a

def itr : Nat → (Tape → Tape) → Tape → Tape
  | 0, _, s => s
  | n + 1, f, s => f (itr n f s)

theorem itr_add (f) (s) : ∀ m n, itr (m + n) f s = itr m f (itr n f s)
  | 0, n => by rw [Nat.zero_add]; rfl
  | m + 1, n => by rw [Nat.succ_add]; exact congrArg f (itr_add f s m n)
theorem itr_comm (f) (s) : ∀ n, itr n f (f s) = f (itr n f s)
  | 0 => rfl
  | n + 1 => congrArg f (itr_comm f s n)

/-- The table `tr` on numbers is the machine `δ`. -/
def Codes (tr : Tab) (dec : Nat → Q) (δ : Q → Bool → Option (Bool × Dir × Q)) : Prop :=
  ∀ q a w d q', tr q a = some (w, d, q') → δ (dec q) a = some (w, if d then .R else .L, dec q')

/-- The head at the border of `l` and `r`, about to enter `r` (`right`) or `l`. -/
def conf (dec : Nat → Q) (right : Bool) (q : Nat) (l r : Tape) : Cfg Q :=
  if right then ⟨l, r, dec q⟩ else ⟨tail l, cons (l 0) r, dec q⟩

section
variable {tr : Tab} {dec : Nat → Q} (hd : Codes tr dec δ)
include hd

theorem sim_ok (l r : Tape) : ∀ {f ls rs q d q' c}, sim tr f ls rs q = some (d, q', c) →
    Reach δ ⟨app ls l, app rs r, dec q⟩ (if d then conf dec d q' (app c.reverse l) r else conf dec d q' l (app c r))
  | 0, _, _, _, _, _, _, h => by simp [sim] at h
  | f + 1, ls, [], q, d, q', c, h => by
    simp only [sim, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [List.reverse_reverse, ite_true, conf]
    exact .refl _
  | f + 1, ls, a :: rs, q, d, q', c, h => by
    unfold sim at h
    split at h
    · cases h
    · next w q1 e =>
      have := hd _ _ _ _ _ e
      refine Reach.trans ⟨1, ?_⟩ (sim_ok l r h)
      simp [steps, TM.step, this]
    · next w q1 e =>
      have := hd _ _ _ _ _ e
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨1, by simp [steps, TM.step, this, conf]⟩
      · refine Reach.trans ⟨1, ?_⟩ (sim_ok l r h)
        simp [steps, TM.step, this]

/-- The tape at a border: entering `w` with `b` behind. -/
def gate (dec : Nat → Q) (k q : Nat) (right : Bool) (b : Nat) (l r : Tape) : Cfg Q :=
  if right then conf dec true q (app (bits k b).reverse l) r else conf dec false q l (app (bits k b) r)

theorem enter_ok {k q right b w d q' x y} (h : enter tr k q right b w = some (d, q', x, y)) (l r : Tape) :
    Reach δ (if right then gate dec k q true b l (app (bits k w) r) else gate dec k q false b (app (bits k w).reverse l) r)
      (if d then gate dec k q' true y (app (bits k x).reverse l) r else gate dec k q' false x l (app (bits k y) r)) := by
  have key : ∀ {ls rs c}, sim tr 4000 ls rs q = some (d, q', c) → bits k x ++ bits k y = c →
      Reach δ ⟨app ls l, app rs r, dec q⟩
        (if d then gate dec k q' true y (app (bits k x).reverse l) r else gate dec k q' false x l (app (bits k y) r)) := by
    intro ls rs c h e
    have := sim_ok hd l r h
    subst e
    cases d
    · simpa [gate, app_app] using this
    · simpa [gate, app_app] using this
  unfold enter at h
  dsimp only at h
  split at h
  · cases h
  next d1 q1 c e =>
  split at h
  · next hc =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    cases right
    · simp only [Bool.false_eq_true, ite_false] at e ⊢
      split at e
      · next a ls hw =>
        have := key e hc
        simpa [gate, conf, hw] using this
      · cases e
    · simp only [ite_true] at e ⊢
      simpa [gate, conf] using key e hc
  · cases h

omit hd in
theorem look_ok {k q right b w o} (h : look k (memo tr k) q right b w = some o) : enter tr k q right b w = some o := by
  unfold look at h
  split at h
  · next e he =>
    split at h
    · next hh =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hh
      have hm := Array.mem_of_getElem? he
      simp only [memo, Array.mem_ofFn] at hm
      obtain ⟨i, rfl⟩ := hm
      exact h
    · cases h
  · cases h
end

/-! ## The tape of a state -/

theorem bits_zero : ∀ k, bits k 0 = List.replicate k false
  | 0 => rfl
  | k + 1 => by simp [bits, bits_zero k, List.replicate_succ]

theorem app_zeros : ∀ k, app (List.replicate k false) blank = blank
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, app_zeros k, cons_false_blank]

variable (v : Nat → Nat)

def ev (n : Num) : Nat := n.c + v n.i

/-- A side whose block `a` is written by `f a`. -/
def dS (f : Nat → Tape → Tape) : Side → Tape
  | [] => blank
  | (a, n) :: t => itr (ev v n) (f a) (dS f t)

def fL (k a : Nat) (s : Tape) : Tape := app (bits k a).reverse s
def fR (k a : Nat) (s : Tape) : Tape := app (bits k a) s

def den (dec : Nat → Q) (k : Nat) (s : S) : Cfg Q := gate dec k s.q s.right s.b (dS v (fL k) s.L) (dS v (fR k) s.R)

theorem fL_zero (k) : fL k 0 blank = blank := by simp only [fL, bits_zero, List.reverse_replicate, app_zeros]
theorem fR_zero (k) : fR k 0 blank = blank := by simp only [fR, bits_zero, app_zeros]

theorem itr_blank {f : Tape → Tape} (h : f blank = blank) : ∀ n, itr n f blank = blank
  | 0 => rfl
  | n + 1 => by simp only [itr, itr_blank h n, h]

variable {v} (h0 : v 0 = 0)
include h0

theorem ev_k (c) : ev v (.k c) = c := by simp [ev, Num.k, h0]
theorem ev_c (c) : ev v ⟨c, 0⟩ = c := by simp [ev, h0]
omit h0 in
theorem ev_s (x k i) : ev v ⟨x + k, i⟩ = ev v ⟨x, i⟩ + k := by simp only [ev]; omega

theorem add_ok {x y s} (h : Num.add? x y = some s) : ev v s = ev v x + ev v y := by
  unfold Num.add? at h
  split at h
  · next e => cases h; simp only [ev, e, h0]; omega
  · split at h
    · next e => cases h; simp only [ev, e, h0]; omega
    · cases h

theorem push_ok {f : Nat → Tape → Tape} (hf : f 0 blank = blank) (a n t) : dS v f (push a n t) = itr (ev v n) (f a) (dS v f t) := by
  unfold push
  split
  · split
    · next e => subst e; simp only [dS]; exact (itr_blank hf _).symm
    · rfl
  · split
    · next e =>
      subst e
      split
      · next e => simp only [dS]; rw [add_ok h0 e, itr_add]
      · rfl
    · rfl

theorem pop_ok {f : Nat → Tape → Tape} (hf : f 0 blank = blank) : ∀ {l a t}, pop l = some (a, t) → dS v f l = f a (dS v f t) := by
  intro l a t h
  unfold pop at h
  split at h
  · cases h; exact hf.symm
  · cases h; simp only [dS, ev_c h0]; rfl
  · cases h; simp only [dS, Nat.succ_eq_add_one, ev_s]; rfl
  · cases h

section
variable {tr : Tab} {dec : Nat → Q} (hd : Codes tr dec δ) {k : Nat}
include hd

omit h0 in
theorem runR {q b} {x : Nat × Nat} (h : enter tr k q true b x.1 = some (true, q, x.2, b)) (r) : ∀ n l,
    Reach δ (gate dec k q true b l (itr n (fR k x.1) r)) (gate dec k q true b (itr n (fL k x.2) l) r)
  | 0, l => .refl _
  | n + 1, l => by
    have := enter_ok hd h l (itr n (fR k x.1) r)
    simp only [ite_true] at this
    refine Reach.trans this ((runR h r n _).trans (.of_eq ?_))
    show gate dec k q true b (itr n (fL k x.2) (fL k x.2 l)) r = _
    rw [itr_comm]; rfl

omit h0 in
theorem runL {q b} {x : Nat × Nat} (h : enter tr k q false b x.1 = some (false, q, b, x.2)) (l) : ∀ n r,
    Reach δ (gate dec k q false b (itr n (fL k x.1) l) r) (gate dec k q false b l (itr n (fR k x.2) r))
  | 0, l => .refl _
  | n + 1, r => by
    have := enter_ok hd h (itr n (fL k x.1) l) r
    simp only [Bool.false_eq_true, ite_false] at this
    refine Reach.trans this ((runL h l n _).trans (.of_eq ?_))
    show gate dec k q false b l (itr n (fR k x.2) (fR k x.2 r)) = _
    rw [itr_comm]; rfl

theorem step_ok {s s' : S} (h : step k (memo tr k) s = some s') : Reach δ (den v dec k s) (den v dec k s') := by
  obtain ⟨q, right, b, L, R⟩ := s
  have one : ∀ {s'}, (match pop (if right then R else L) with
    | none => none
    | some (w, side) => match look k (memo tr k) q right b w with
      | none => none
      | some (d, q, x, y) =>
        if d then some (⟨q, true, y, push x (.k 1) (if right then L else side), if right then side else R⟩ : S)
        else some ⟨q, false, x, if right then L else side, push y (.k 1) (if right then side else R)⟩) = some s' →
      Reach δ (den v dec k ⟨q, right, b, L, R⟩) (den v dec k s') := by
    intro s' h
    split at h
    · cases h
    next w side hp =>
    split at h
    · cases h
    next d q' x y hl =>
    have he := look_ok hl
    cases right
    · simp only [Bool.false_eq_true, ite_false] at hp h
      have := enter_ok hd he (dS v (fL k) side) (dS v (fR k) R)
      simp only [Bool.false_eq_true, ite_false] at this
      have e := pop_ok h0 (f := fL k) (fL_zero k) hp
      cases d <;> (simp only [Bool.false_eq_true, ite_false, ite_true] at h this; cases h; simp only [den]; rw [e, push_ok h0 (by first | exact fL_zero k | exact fR_zero k), ev_k h0]; exact this)
    · simp only [ite_true] at hp h
      have := enter_ok hd he (dS v (fL k) L) (dS v (fR k) side)
      simp only [ite_true] at this
      have e := pop_ok h0 (f := fR k) (fR_zero k) hp
      cases d <;> (simp only [Bool.false_eq_true, ite_false, ite_true] at h this; cases h; simp only [den]; rw [e, push_ok h0 (by first | exact fL_zero k | exact fR_zero k), ev_k h0]; exact this)
  unfold step at h
  dsimp only at h
  split at h
  · next w n t hs =>
    split at h
    · next d q' x y hl =>
      by_cases hh : d = right ∧ q' = q ∧ (if d = true then y else x) = b
      · rw [ite_eq_left hh] at h
        obtain ⟨hr, hq, hb⟩ := hh
        have he := look_ok hl
        subst hr; subst hq
        cases d
        · simp only [Bool.false_eq_true, ite_false] at hs h hb
          subst hb
          cases h; subst hs
          simp only [den]
          rw [push_ok h0 (fR_zero k)]
          exact runL hd (x := (w, y)) he _ _ _
        · simp only [ite_true] at hs h hb
          subst hb
          cases h; subst hs
          simp only [den]
          rw [push_ok h0 (fL_zero k)]
          exact runR hd (x := (w, x)) he _ _ _
      · rw [ite_eq_right hh] at h; exact one h
    · cases h
  · split at h
    · next d q' x y hl =>
      by_cases hh : d = right ∧ q' = q ∧ (if d = true then y else x) = b
      · rw [ite_eq_left hh] at h; cases h
      · rw [ite_eq_right hh] at h; exact one h
    · cases h

theorem runN_ok : ∀ {n s s'}, runN k (memo tr k) n s = some s' → Reach δ (den v dec k s) (den v dec k s')
  | 0, s, s', h => by cases h; exact .refl _
  | n + 1, s, s', h => by
    unfold runN at h
    split at h
    · cases h
    · next e => exact (step_ok h0 hd e).trans (runN_ok h)

theorem sym_ok : ∀ {f p s s'}, sym k (memo tr k) f p s = some s' → Reach δ (den v dec k s) (den v dec k s')
  | 0, _, _, _, h => by simp [sym] at h
  | f + 1, 0, s, s', h => by simp only [sym, Option.some.injEq] at h; subst h; exact .refl _
  | f + 1, p + 1, s, s', h => by
    unfold sym at h
    split at h
    · cases h
    · next e =>
      split at h
      · exact (step_ok h0 hd e).trans (sym_ok h)
      · exact (step_ok h0 hd e).trans (sym_ok h)
end
omit h0

theorem relS_ok {p : Num → Num → Bool} {v w : Nat → Nat} (hp : ∀ x y, p x y = true → ev v x = ev w y) (f) :
    ∀ {a b}, relS p a b = true → dS v f a = dS w f b
  | [], [], _ => rfl
  | (x, n) :: s, (y, m) :: t, h => by
    simp only [relS, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [dS, h.1.1, hp _ _ h.1.2, relS_ok hp f h.2]
  | [], _ :: _, h => by simp [relS] at h
  | _ :: _, [], h => by simp [relS] at h

theorem rel_ok {p : Num → Num → Bool} {v w : Nat → Nat} (hp : ∀ x y, p x y = true → ev v x = ev w y) {a b : S}
    (h : rel p a b = true) (dec : Nat → Q) (k) : den v dec k a = den w dec k b := by
  simp only [rel, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [den, h1, h2, h3, relS_ok hp _ h4, relS_ok hp _ h5]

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
    (hr : rel (moved d) a b = true) (dec : Nat → Q) (k) : den u dec k b = den u' dec k a :=
  (rel_ok (fun x y hs => (moved_ok h x y hs).symm) hr dec k).symm

section
variable {tr : Tab} {dec : Nat → Q} (hd : Codes tr dec δ) {k : Nat}
include hd

theorem Way.app_ok {a : S} {y : Way} (hy : y.ok k (memo tr k) a = true) {v w' : Array Nat} (h0 : val v 0 = 0) (h : y.app v = some w') :
    val w' 0 = 0 ∧ Reach δ (den (val v) dec k a) (den (val w') dec k y.s) := by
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
  refine ⟨hw0', (runN_ok h0 hd hb).trans ?_⟩
  rw [rel_ok (fun x y => same_ok h0 hw0 hw x y) h1 dec k]
  have key : ∀ j, j ≤ t → Reach δ (den (val w) dec k y.s) (den (after y.d w j) dec k y.s) := by
    intro j
    induction j with
    | zero => intro _; exact .of_eq (by congr 1; funext i; simp [after])
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans ?_
      have h0j : after y.d w j 0 = 0 := by simp [after, hw0, hd0]
      refine (sym_ok h0j hd hc).trans (.of_eq (rel_symm_moved (fun i => ?_) hy dec k))
      rw [after_ok h hj, after_ok h (by omega : j ≤ t)]
      rw [Int.natCast_succ, Int.add_mul]; omega
  refine (key t (Nat.le_refl _)).trans (.of_eq ?_)
  congr 1; funext i
  have h1 := after_ok h (Nat.le_refl t) i
  have h2 := shift_ok h i
  omega

end

theorem join_ok {v : Nat → Nat} (h0 : v 0 = 0) {f : Nat → Tape → Tape} (hf : f 0 blank = blank) : ∀ l, dS v f (join l) = dS v f l
  | [] => rfl
  | (a, n) :: t => by
    unfold join
    split
    · next e => subst e; simp only [dS, ev_k h0, join_ok h0 hf t]; rfl
    · rw [push_ok h0 hf, join_ok h0 hf t]; rfl

theorem rename_ok {s s' : S} {v w : Array Nat} (h0 : val v 0 = 0) (h : rename s v = some (s', w)) (dec : Nat → Q) (k) :
    val w 0 = 0 ∧ den (val v) dec k s = den (val w) dec k s' := by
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
    simp only [den, join_ok hv0 (fL_zero k), join_ok hv0 (fR_zero k)]
  · cases h

theorem drive_ok {tr : Tab} {dec : Nat → Q} (hd : Codes tr dec δ) {k N : Nat} : ∀ {f h s v x s' v'}, val v 0 = 0 →
    (drive k (memo tr k) N f h s v x).1 = some (s', v') →
    Reach δ (den (val v) dec k s) (den (val v') dec k s') ∧ (N + 1 < far k v' s'.L ∨ N + 1 < far k v' s'.R)
  | 0, _, _, _, _, _, _, _, h => by simp [drive] at h
  | f + 1, m, s, v, x, s', v', h0, h => by
    unfold drive at h
    split at h
    · next hh =>
      cases h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hh
      exact ⟨.refl _, hh.2⟩
    dsimp only at h
    split at h
    · next s1 v1 e =>
      split at e
      · split at e
        · next ea =>
          split at e
          · next w hw =>
            subst ea
            obtain ⟨hw0, r⟩ := Way.app_ok hd ‹Known _ _›.ok h0 hw
            obtain ⟨h1, e⟩ := rename_ok hw0 e dec k
            obtain ⟨r', g⟩ := drive_ok hd h1 h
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
            obtain ⟨hw0, r⟩ := Way.app_ok hd ok h0 hw
            obtain ⟨h1, e⟩ := rename_ok hw0 e dec k
            obtain ⟨r', g⟩ := drive_ok hd h1 h
            exact ⟨(e ▸ r).trans r', g⟩
          · cases h
        · cases h
      · cases h

/-! ## From the length of the tape to the number of steps -/

theorem app_at (s : Tape) : ∀ (w : List Bool) i, app w s (w.length + i) = s i
  | [], i => by simp
  | a :: w, i => by rw [show (a :: w).length + i = w.length + i + 1 by simp; omega]; exact app_at s w i

theorem app_true (s : Tape) : ∀ {w : List Bool}, w.any id = true → ∃ i, app w s i = true
  | [], h => by simp at h
  | a :: w, h => by
    simp only [List.any_cons, Bool.or_eq_true, id_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨i, hi⟩ := app_true s h; exact ⟨i + 1, hi⟩

theorem itr_at {f : Tape → Tape} {k : Nat} (h : ∀ s i, f s (k + i) = s i) (s i) : ∀ n, itr n f s (n * k + i) = s i
  | 0 => by simp [itr]
  | n + 1 => by rw [show (n + 1) * k + i = k + (n * k + i) by rw [Nat.succ_mul]; omega]; exact (h _ _).trans (itr_at h s i n)

theorem far_ok {k : Nat} (hk : 1 ≤ k) (v : Array Nat) {f : Nat → Tape → Tape} (h : ∀ a s i, f a s (k + i) = s i)
    (h1 : ∀ a s, (bits k a).any id = true → ∃ i, f a s i = true) : ∀ l, 0 < far k v l → ∃ i, far k v l ≤ i + 1 ∧ dS (val v) f l i = true
  | [], g => by simp [far] at g
  | (a, n) :: t, g => by
    simp only [far] at g ⊢
    have hn : ∀ m, m ≤ m * k := fun m => Nat.le_mul_of_pos_right m hk
    split at g
    · next ht =>
      obtain ⟨i, hi, hd⟩ := far_ok hk v h h1 t ht
      rw [ite_eq_left ht]
      refine ⟨ev (val v) n * k + i, ?_, (itr_at (h a) _ _ _).trans hd⟩
      have := hn (ev (val v) n); simp only [ev] at this ⊢; omega
    · next ht =>
      rw [ite_eq_right ht]
      split at g
      · next ha =>
        rw [ite_eq_left ha]
        cases e : ev (val v) n with
        | zero => simp only [ev] at e; omega
        | succ m =>
          obtain ⟨i, hi⟩ := h1 a (dS (val v) f t) ha
          refine ⟨m * k + i, ?_, ?_⟩
          · have := hn m; simp only [ev] at e; omega
          · simp only [dS, e]
            rw [show itr (m + 1) (f a) (dS (val v) f t) = itr m (f a) (f a (dS (val v) f t)) from (itr_comm _ _ m).symm, itr_at (h a)]
            exact hi
      · omega

theorem bits_len : ∀ k x, (bits k x).length = k
  | 0, _ => rfl
  | k + 1, x => by simp [bits, bits_len k]

/-- **When the run in blocks comes past `N` blocks, the machine makes `N` steps from blank tape without halting.** -/
theorem no_halt {tr : Tab} {dec : Nat → Q} (hd : Codes tr dec δ) {k N : Nat} (hk : 1 ≤ k) (h : reaches tr k N = true) :
    ∃ c, steps δ N (blankCfg (dec 0)) = some c := by
  obtain ⟨⟨s, v⟩, h⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨r, hT⟩ := drive_ok hd (by rfl) h
  have hs : den (val #[0]) dec k start = blankCfg (dec 0) := by
    simp only [den, start, gate, conf, ite_true, dS]
    show (⟨fL k 0 blank, blank, dec 0⟩ : Cfg Q) = _
    rw [fL_zero]; rfl
  rw [hs] at r
  obtain ⟨n, hn⟩ := r
  have hL : ∀ a s i, fL k a s (k + i) = s i := fun a s i => by have := app_at s (bits k a).reverse i; rwa [List.length_reverse, bits_len] at this
  have hR : ∀ a s i, fR k a s (k + i) = s i := fun a s i => by have := app_at s (bits k a) i; rwa [bits_len] at this
  have fin : ∀ {i}, N ≤ i → ((den (val v) dec k s).l i = true ∨ (den (val v) dec k s).r (i + 1) = true) → ∃ c, steps δ N (blankCfg (dec 0)) = some c := by
    intro i hi h1
    have : ∃ c', steps δ i (blankCfg (dec 0)) = some c' := h1.elim (FuelRun.time_left hn) (FuelRun.time_right hn)
    obtain ⟨c', hc'⟩ := this
    rw [show i = N + (i - N) by omega] at hc'
    exact steps_le δ hc'
  obtain ⟨q, right, b, L, R⟩ := s
  rcases hT with hT | hT
  · obtain ⟨i, hi, hx⟩ := far_ok hk v hL (fun a s ha => app_true s (by simpa using ha)) L (Nat.lt_of_le_of_lt (Nat.zero_le _) hT)
    dsimp only at hT hi hx
    cases right
    · refine fin (i := i - 1) (by omega) (.inl ?_)
      show dS (val v) (fL k) L (i - 1 + 1) = true
      rw [show i - 1 + 1 = i by omega]; exact hx
    · exact fin (i := k + i) (by omega) (.inl ((hL b _ i).trans hx))
  · obtain ⟨i, hi, hx⟩ := far_ok hk v hR (fun a s ha => app_true s ha) R (Nat.lt_of_le_of_lt (Nat.zero_le _) hT)
    dsimp only at hT hi hx
    cases right
    · exact fin (i := k + i) (by omega) (.inr ((hR b _ i).trans hx))
    · refine fin (i := i - 1) (by omega) (.inr ?_)
      show dS (val v) (fR k) R (i - 1 + 1) = true
      rw [show i - 1 + 1 = i by omega]; exact hx

end TM.Ways
