import Scan

/-!
# The counter's clock, without walls

A counter body is a word of tokens next to the head, nearest first: runs of `W = 2.2`, the digits
`a = 2.5`, `b = 2.1`, `c = 3.4`, `d = 4.3`, and `ca = 3.7`, a c with an a just below it and no W in between (what
`d W0 b` becomes).  Above the body there may be any groups `top`.

* `core_cons`: a passing group in front only adds its restored groups `Rs g` to what the pass makes.
* `tc` is the pass on tokens (the carry enters at the nearest token): a run lets the carry through, d → a and
  a → b (+ a W on its far side) pass it on, b → c (eating the W below it) and c → d stop it.  `core_tc`: it is
  exactly what `core` does to `enc ts ++ top`, whatever `top` is.
* `sstep` adds the end: the pass after a return reads the old tape `y`, which is blank or `0101` here and
  alternates; `spass_sstep` says `spass` does exactly this.
* `clock ts r`: how many carries must reach the nearest token so that `r` carries leave the top of the body.  Each
  digit passes on the carries that find it in d or a, two of every four, so its inverse `inv` is explicit, and the
  clock composes them from the top down.  `clock_tc`, `clock_sstep`: **every pass lowers the clock by exactly one**.
  `clock_one`: the clock of one carry is 1 exactly when no b, c or ca is left, i.e. when the next carry leaves the top.

So (`run_clock`) from a body with clock `T ≥ 2`, the next `T - 1` passes all stay inside the body.  With walls and
fused digits the second half of the file gives a potential instead (`run_pot`).
-/

namespace U89727.Clock

open TM U89727

inductive Tk | W | a | b | c | d | ca
  deriving DecidableEq, Repr

def Tk.g : Tk → Grp
  | .W => (2, 2) | .a => (2, 5) | .b => (2, 1) | .c => (3, 4) | .d => (4, 3) | .ca => (3, 7)

def enc (ts : List Tk) : List Grp := ts.map Tk.g

/-! ## The pass on tokens -/

theorem takeWhile_cons_pass {g : Grp} (L : List Grp) (h : isPass g = true) :
    (g :: L).takeWhile isPass = g :: L.takeWhile isPass := by simp [List.takeWhile_cons, h]

theorem dropWhile_cons_pass {g : Grp} (L : List Grp) (h : isPass g = true) :
    (g :: L).dropWhile isPass = L.dropWhile isPass := by simp [List.dropWhile_cons, h]

theorem splitLast_cons (g : Grp) (L a : List Grp) (h : Grp) (hs : splitLast L = some (a, h)) :
    splitLast (g :: L) = some (g :: a, h) := by
  cases L with
  | nil => simp [splitLast] at hs
  | cons x xs => simp only [splitLast, hs, Option.map_some]

/-- A passing group in front of the groups only adds its restored groups. -/
theorem core_cons (g : Grp) (L o : List Grp) (hg : isPass g = true) (h : core L = some o) :
    core (g :: L) = some (Rs g ++ o) := by
  unfold core at h ⊢
  simp only at h ⊢
  rw [takeWhile_cons_pass L hg, dropWhile_cons_pass L hg]
  split at h
  · simp at h
  · rename_i out hturn
    simp only [Option.some.injEq] at h; subst h
    simp [List.flatMap_cons]
  · rename_i P r hturn
    split at h
    · simp at h
    · rename_i a g' hs
      simp only [Option.some.injEq] at h; subst h
      simp only [splitLast_cons g _ a g' hs]; simp [List.flatMap_cons]

/-- The pass on tokens; `none` when the carry is not stopped inside the body (it reaches `top`) or reaches a
nearest b (that case belongs to the end, `sstep`). -/
def tc : List Tk → Option (List Tk)
  | [] => none
  | .c :: t => some (.d :: t)
  | .ca :: t => some (.b :: .d :: t)
  | .b :: _ => none
  | .W :: .b :: t => some (.c :: t)
  | .a :: .b :: t => some (.b :: .c :: t)
  | .d :: .b :: t => some (.ca :: t)
  | .W :: t => (tc t).map (.W :: ·)
  | .a :: t => (tc t).map (fun u => .b :: .W :: u)
  | .d :: t => (tc t).map (.a :: ·)

theorem enc_cons (x : Tk) (t : List Tk) : enc (x :: t) = x.g :: enc t := rfl

theorem core_W (L o : List Grp) (h : core L = some o) : core ((2, 2) :: L) = some ((2, 2) :: o) := by
  rw [core_cons _ _ _ (by decide) h]; rfl
theorem core_a (L o : List Grp) (h : core L = some o) : core ((2, 5) :: L) = some ((2, 1) :: (2, 2) :: o) := by
  rw [core_cons _ _ _ (by decide) h]; rfl
theorem core_d (L o : List Grp) (h : core L = some o) : core ((4, 3) :: L) = some ((2, 5) :: o) := by
  rw [core_cons _ _ _ (by decide) h]; rfl

/-- A pass group `g` just in front of a b: the b turns (E) and merges with `g`. -/
theorem core_gb (g : Grp) (L : List Grp) (hg : isPass g = true) :
    core (g :: (2, 1) :: L) = some (MRs g 3 ++ L) := by
  unfold core
  rw [takeWhile_cons_pass _ hg, dropWhile_cons_pass _ hg]
  simp [isPass, turn, splitLast]

theorem tc_W (t : List Tk) (h : ∀ s, t ≠ .b :: s) : tc (.W :: t) = (tc t).map (.W :: ·) := by
  match t, h with
  | [], _ => rfl
  | .b :: s, h => exact absurd rfl (h s)
  | .W :: s, _ | .a :: s, _ | .c :: s, _ | .d :: s, _ | .ca :: s, _ => rfl
theorem tc_a (t : List Tk) (h : ∀ s, t ≠ .b :: s) : tc (.a :: t) = (tc t).map (fun u => .b :: .W :: u) := by
  match t, h with
  | [], _ => rfl
  | .b :: s, h => exact absurd rfl (h s)
  | .W :: s, _ | .a :: s, _ | .c :: s, _ | .d :: s, _ | .ca :: s, _ => rfl
theorem tc_d (t : List Tk) (h : ∀ s, t ≠ .b :: s) : tc (.d :: t) = (tc t).map (.a :: ·) := by
  match t, h with
  | [], _ => rfl
  | .b :: s, h => exact absurd rfl (h s)
  | .W :: s, _ | .a :: s, _ | .c :: s, _ | .d :: s, _ | .ca :: s, _ => rfl

theorem core_tc (ts : List Tk) : ∀ (u : List Tk) (top : List Grp), tc ts = some u →
    core (enc ts ++ top) = some (enc u ++ top) := by
  induction ts with
  | nil => intro u top h; simp [tc] at h
  | cons x t ih =>
    intro u top h
    by_cases hb : ∃ s, t = .b :: s
    · obtain ⟨s, rfl⟩ := hb
      cases x <;> simp only [tc, Option.some.injEq, reduceCtorEq] at h <;> subst h
      · show core ((2, 2) :: (2, 1) :: (enc s ++ top)) = _
        rw [core_gb _ _ (by decide)]; rfl
      · show core ((2, 5) :: (2, 1) :: (enc s ++ top)) = _
        rw [core_gb _ _ (by decide)]; rfl
      · simp [enc, core, isPass, turn, Tk.g]
      · show core ((4, 3) :: (2, 1) :: (enc s ++ top)) = _
        rw [core_gb _ _ (by decide)]; rfl
      · simp [enc, core, isPass, turn, Tk.g]
    · have hb' : ∀ s, t ≠ .b :: s := fun s hs => hb ⟨s, hs⟩
      cases x
      · rw [tc_W t hb', Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        exact core_W _ _ (ih v top hv)
      · rw [tc_a t hb', Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        exact core_a _ _ (ih v top hv)
      · simp [tc] at h
      · simp only [tc, Option.some.injEq] at h; subst h
        simp [enc, core, isPass, turn, Tk.g]
      · rw [tc_d t hb', Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        exact core_d _ _ (ih v top hv)
      · simp only [tc, Option.some.injEq] at h; subst h
        simp [enc, core, isPass, turn, Tk.g]

/-! ## The end: the old tape is blank or `0101`, and alternates -/

def y01 : List Bool := [false, true, false, true]

theorem scanC_nil (o : List Grp) : scanC o [] = some ⟨o, y01⟩ := rfl
theorem scanC_01 (o : List Grp) : scanC o y01 = some ⟨(2, 2) :: o, []⟩ := rfl
theorem scanE_01 (r : List Grp) : scanE 3 r y01 = some ⟨(3, 4) :: r, []⟩ := rfl

/-- One pass of a body with the end: `e = true` when the old tape is `0101`. -/
def sstep (ts : List Tk) (e : Bool) : Option (List Tk × Bool) :=
  match ts, e with
  | .b :: t, true => some (.c :: t, false)
  | .b :: _, false => none
  | ts, e => (tc ts).map fun u => if e then (.W :: u, false) else (u, true)

def yOf (e : Bool) : List Bool := if e then y01 else []

theorem spass_sstep (ts u : List Tk) (e e' : Bool) (top : List Grp) (h : sstep ts e = some (u, e')) :
    spass ⟨enc ts ++ top, yOf e⟩ = some ⟨enc u ++ top, yOf e'⟩ := by
  match ts, e, h with
  | .b :: t, true, h =>
    simp only [sstep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hc : core (enc (.b :: t) ++ top) = none := by simp [enc, core, isPass, turn, Tk.g, splitLast]
    unfold spass
    simp only [hc]
    simp [enc, isPass, turn, Tk.g, yOf, scanE_01]
  | .b :: _, false, h => simp [sstep] at h
  | [], e, h => simp [sstep, tc] at h
  | .W :: t, e, h | .a :: t, e, h | .c :: t, e, h | .d :: t, e, h | .ca :: t, e, h =>
    simp only [sstep, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, hu⟩ := h
    have hc := core_tc _ v top hv
    unfold spass
    simp only [hc]
    cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true, Option.some.injEq, Prod.mk.injEq] at hu <;>
      obtain ⟨rfl, rfl⟩ := hu
    · rfl
    · rfl

/-! ## The clock -/

def inv : Tk → Nat → Nat
  | .W, r => r
  | .a, r => if r = 0 then 0 else if r % 2 = 1 then 2 * r - 1 else 2 * r
  | .d, r => if r = 0 then 0 else if r % 2 = 1 then 2 * r - 1 else 2 * r - 2
  | .c, r => if r = 0 then 0 else if r % 2 = 1 then 2 * r else 2 * r - 1
  | .b, r => if r = 0 then 0 else if r % 2 = 1 then 2 * r + 1 else 2 * r
  | .ca, r => if r = 0 then 0 else if r % 2 = 1 then 4 * r else 4 * r - 3

/-- Carries needed at the nearest token for `r` carries to leave the top of the body. -/
def clock : List Tk → Nat → Nat
  | [], r => r
  | x :: t, r => inv x (clock t r)

theorem inv_ge (x : Tk) (r : Nat) : r ≤ inv x r := by
  cases x <;> simp only [inv] <;> (try split) <;> (try split) <;> omega

theorem clock_ge (ts : List Tk) (r : Nat) : r ≤ clock ts r := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons x t ih => exact Nat.le_trans ih (inv_ge x _)

theorem inv_cd (r : Nat) : inv .d r = inv .c r - 1 := by simp only [inv]; split <;> (try split) <;> omega
theorem inv_bc (r : Nat) : inv .c r = inv .b r - 1 := by simp only [inv]; split <;> (try split) <;> omega
theorem inv_ab (r : Nat) (h : 1 ≤ r) : inv .b (r - 1) = inv .a r - 1 := by
  simp only [inv]; split <;> (try split) <;> (try split) <;> (try split) <;> omega
theorem inv_da (r : Nat) (h : 1 ≤ r) : inv .a (r - 1) = inv .d r - 1 := by
  simp only [inv]; split <;> (try split) <;> (try split) <;> (try split) <;> omega
theorem inv_ca (r : Nat) : inv .b (inv .d r) = inv .ca r - 1 := by
  simp only [inv]; split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
theorem inv_dbca (r : Nat) : inv .ca r = inv .d (inv .b r) - 1 := by
  simp only [inv]; split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
theorem inv_abbc (r : Nat) : inv .b (inv .c r) = inv .a (inv .b r) - 1 := by
  simp only [inv]; split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- Every token pass lowers the clock by one. -/
theorem clock_tc (ts : List Tk) : ∀ (u : List Tk) (r : Nat), 1 ≤ r → tc ts = some u → clock u r = clock ts r - 1 := by
  induction ts with
  | nil => intro u r _ h; simp [tc] at h
  | cons x t ih =>
    intro u r hr h
    by_cases hb : ∃ s, t = .b :: s
    · obtain ⟨s, rfl⟩ := hb
      cases x <;> simp only [tc, Option.some.injEq, reduceCtorEq] at h <;> subst h
      · exact inv_bc _
      · exact inv_abbc _
      · exact inv_cd _
      · exact inv_dbca _
      · exact inv_ca _
    · have hb' : ∀ s, t ≠ .b :: s := fun s hs => hb ⟨s, hs⟩
      cases x
      · rw [tc_W t hb', Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        exact ih v r hr hv
      · rw [tc_a t hb', Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        have := ih v r hr hv
        show inv .b (inv .W (clock v r)) = inv .a (clock t r) - 1
        simp only [inv] at this ⊢
        rw [this]; exact inv_ab _ (Nat.le_trans hr (clock_ge _ _))
      · simp [tc] at h
      · simp only [tc, Option.some.injEq] at h; subst h; exact inv_cd _
      · rw [tc_d t hb', Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        have := ih v r hr hv
        show inv .a (clock v r) = inv .d (clock t r) - 1
        rw [this]; exact inv_da _ (Nat.le_trans hr (clock_ge _ _))
      · simp only [tc, Option.some.injEq] at h; subst h; exact inv_ca _

theorem clock_sstep (ts u : List Tk) (e e' : Bool) (r : Nat) (hr : 1 ≤ r) (h : sstep ts e = some (u, e')) :
    clock u r = clock ts r - 1 := by
  match ts, e, h with
  | .b :: t, true, h =>
    simp only [sstep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact inv_bc _
  | .b :: _, false, h => simp [sstep] at h
  | [], e, h => simp [sstep, tc] at h
  | .W :: t, e, h | .a :: t, e, h | .c :: t, e, h | .d :: t, e, h | .ca :: t, e, h =>
    simp only [sstep, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, hu⟩ := h
    have := clock_tc _ v r hr hv
    cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true, Option.some.injEq, Prod.mk.injEq] at hu <;>
      obtain ⟨rfl, rfl⟩ := hu
    · exact this
    · exact this

/-- A body is stopped: it holds a b, c or ca. -/
def stops (ts : List Tk) : Bool := ts.any fun x => x == .b || x == .c || x == .ca

theorem clock_one : ∀ ts : List Tk, stops ts = true → 2 ≤ clock ts 1
  | [], h => by simp [stops] at h
  | x :: t, h => by
    by_cases ht : stops t = true
    · have := clock_one t ht
      have := inv_ge x (clock t 1)
      show 2 ≤ inv x (clock t 1); omega
    · have h1 := clock_ge t 1
      have hst : x = .W ∨ x = .a ∨ x = .d → False := by
        intro hx; apply ht; rcases hx with rfl | rfl | rfl <;> simpa [stops] using h
      cases x
      · exact (hst (Or.inl rfl)).elim
      · exact (hst (Or.inr (Or.inl rfl))).elim
      · show 2 ≤ inv .b (clock t 1); simp only [inv]; split <;> (try split) <;> omega
      · show 2 ≤ inv .c (clock t 1); simp only [inv]; split <;> (try split) <;> omega
      · exact (hst (Or.inr (Or.inr rfl))).elim
      · show 2 ≤ inv .ca (clock t 1); simp only [inv]; split <;> (try split) <;> omega

/-- A stopped body is passed by `sstep` (when the end is right: a nearest b needs the old tape `0101`). -/
def ok (ts : List Tk) (e : Bool) : Prop := ∀ t, ts = .b :: t → e = true

theorem tc_some (ts : List Tk) : stops ts = true → (∀ t, ts ≠ .b :: t) → ∃ u, tc ts = some u := by
  induction ts with
  | nil => intro h; simp [stops] at h
  | cons x t ih =>
    intro h hnb
    by_cases hb : ∃ s, t = .b :: s
    · obtain ⟨s, rfl⟩ := hb
      cases x
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact absurd rfl (hnb _)
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · have hb' : ∀ s, t ≠ .b :: s := fun s hs => hb ⟨s, hs⟩
      have ht : x = .W ∨ x = .a ∨ x = .d → stops t = true := by
        intro hx; rcases hx with rfl | rfl | rfl <;> simpa [stops] using h
      cases x
      · obtain ⟨v, hv⟩ := ih (ht (Or.inl rfl)) hb'; exact ⟨_, by rw [tc_W t hb', hv]; rfl⟩
      · obtain ⟨v, hv⟩ := ih (ht (Or.inr (Or.inl rfl))) hb'; exact ⟨_, by rw [tc_a t hb', hv]; rfl⟩
      · exact absurd rfl (hnb _)
      · exact ⟨_, rfl⟩
      · obtain ⟨v, hv⟩ := ih (ht (Or.inr (Or.inr rfl))) hb'; exact ⟨_, by rw [tc_d t hb', hv]; rfl⟩
      · exact ⟨_, rfl⟩

theorem sstep_ok (ts : List Tk) (e : Bool) (hs : stops ts = true) (hok : ok ts e) :
    ∃ u e', sstep ts e = some (u, e') ∧ ok u e' := by
  by_cases hb : ∃ t, ts = .b :: t
  · obtain ⟨t, rfl⟩ := hb
    have he := hok t rfl; subst he
    exact ⟨_, _, rfl, fun t' h => by simp at h⟩
  · have hb : ∀ t, ts ≠ .b :: t := fun t h => hb ⟨t, h⟩
    obtain ⟨u, hu⟩ := tc_some ts hs hb
    have hne : sstep ts e = (tc ts).map fun u => if e then (.W :: u, false) else (u, true) := by
      match ts, hb with
      | [], _ => rfl
      | .W :: t, _ | .a :: t, _ | .c :: t, _ | .d :: t, _ | .ca :: t, _ => cases e <;> rfl
      | .b :: t, hb => exact absurd rfl (hb t)
    cases e
    · exact ⟨u, true, by rw [hne, hu]; rfl, fun _ _ => rfl⟩
    · exact ⟨.W :: u, false, by rw [hne, hu]; rfl, fun t h => by simp at h⟩

/-- **The clock counts the passes left.**  From a body with clock `T` (for one carry), `T - 1` passes of `spass`
stay inside the body, each lowering the clock by one; then the clock is 1 and no b, c or ca is left. -/
theorem run_clock : ∀ (k : Nat) (ts : List Tk) (e : Bool) (top : List Grp), ok ts e → clock ts 1 = k + 1 →
    ∃ u e', sIter k ⟨enc ts ++ top, yOf e⟩ = some ⟨enc u ++ top, yOf e'⟩ ∧ clock u 1 = 1 ∧ stops u = false
  | 0, ts, e, top, _, hk => by
    refine ⟨ts, e, rfl, hk, ?_⟩
    cases hs : stops ts
    · rfl
    · have := clock_one ts hs; omega
  | k + 1, ts, e, top, hok, hk => by
    have hs : stops ts = true := by
      cases hs : stops ts
      · exfalso
        have : clock ts 1 = 1 := by
          clear hk hok
          induction ts with
          | nil => rfl
          | cons x t ih =>
            simp only [stops, List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hs
            obtain ⟨⟨⟨hb, hc⟩, hca⟩, ht⟩ := hs
            have := ih (by simpa [stops] using ht)
            show inv x (clock t 1) = 1
            rw [this]; cases x <;> simp_all [inv]
        omega
      · rfl
    obtain ⟨u, e', hu, hok'⟩ := sstep_ok ts e hs hok
    have hc := clock_sstep ts u e e' 1 (Nat.le_refl _) hu
    obtain ⟨v, e'', hv, h1, h2⟩ := run_clock k u e' top hok' (by omega)
    refine ⟨v, e'', ?_, h1, h2⟩
    show (spass ⟨enc ts ++ top, yOf e⟩).bind (sIter k) = _
    rw [spass_sstep ts u e e' top hu]
    exact hv

/-! ## Walls and fused digits: a potential

With walls `w = 2.3` and fused digits `f = 3.5` (a b fused with the wall below it) the clock is no longer a function
of the digit states alone (`py/counter_time.py` follows each wall's timer), but a lower bound is.  A digit that
may fuse at any of its b-arrivals never passes on more carries in `m` arrivals than a plain digit does in `m + 1`
(f counted as a).  Follow that plain digit as a ghost: a digit token carries its real state and one bit `k`
choosing between the two (ghost state, lead) pairs it can be in, and `G` is the number of arrivals the ghost
needs.  Ten kinds in all, closed under arrivals whether or not the digit fuses.  `Φ` composes the `G`s from the
top down like the clock; every pass lowers `Φ` by at most one (`pot_atc`, `pot_sstep`), and while `Φ ≥ 2` the
body still holds a b, c or ca (`pot_exit`), so (`run_pot`) **from a body with potential `Φ`, the next `Φ - 1`
passes stay inside the body**, walls or not.  With the better bit for each digit, `Φ` is within 0.3% of the exact
clock on the run from blank tape (`py/counter_time.py`).
-/

inductive ATk | W | w | a (k : Bool) | b (k : Bool) | c (k : Bool) | d (k : Bool) | f (k : Bool) | ca (ka kc : Bool)
  deriving DecidableEq, Repr

def ATk.g : ATk → Grp
  | .W => (2, 2) | .w => (2, 3) | .a _ => (2, 5) | .b _ => (2, 1) | .c _ => (3, 4) | .d _ => (4, 3)
  | .f _ => (3, 5) | .ca _ _ => (3, 7)

def aenc (ts : List ATk) : List Grp := ts.map ATk.g

/-- The pass on annotated tokens.  Real moves as for `tc`, plus: a wall lets the carry through, f → b passes it
on and leaves the wall above the b (`Rs (3, 5) = [b, w]`), and a b just above a wall fuses with it. -/
def atc : List ATk → Option (List ATk)
  | [] => none
  | .c k :: t => some (.d (!k) :: t)
  | .ca ka kc :: t => some (.b (!ka) :: .d (!kc) :: t)
  | .b _ :: _ => none
  | .W :: .b k :: t => some (.c k :: t)
  | .w :: .b k :: t => some (.f k :: t)
  | .a ka :: .b kb :: t => some (.b (!ka) :: .c kb :: t)
  | .d kd :: .b kb :: t => some (.ca kd kb :: t)
  | .f kf :: .b kb :: t => some (.b (!kf) :: .f kb :: t)
  | .W :: t => (atc t).map (.W :: ·)
  | .w :: t => (atc t).map (.w :: ·)
  | .a k :: t => (atc t).map (fun u => .b (!k) :: .W :: u)
  | .d k :: t => (atc t).map (.a k :: ·)
  | .f k :: t => (atc t).map (fun u => .b (!k) :: .w :: u)

theorem atc_W (t : List ATk) (h : ∀ k s, t ≠ .b k :: s) : atc (.W :: t) = (atc t).map (.W :: ·) := by
  match t, h with
  | [], _ => rfl
  | .b k :: s, h => exact absurd rfl (h k s)
  | .W :: s, _ | .w :: s, _ | .a _ :: s, _ | .c _ :: s, _ | .d _ :: s, _ | .f _ :: s, _ | .ca _ _ :: s, _ => rfl
theorem atc_w (t : List ATk) (h : ∀ k s, t ≠ .b k :: s) : atc (.w :: t) = (atc t).map (.w :: ·) := by
  match t, h with
  | [], _ => rfl
  | .b k :: s, h => exact absurd rfl (h k s)
  | .W :: s, _ | .w :: s, _ | .a _ :: s, _ | .c _ :: s, _ | .d _ :: s, _ | .f _ :: s, _ | .ca _ _ :: s, _ => rfl
theorem atc_a (j : Bool) (t : List ATk) (h : ∀ k s, t ≠ .b k :: s) :
    atc (.a j :: t) = (atc t).map (fun u => .b (!j) :: .W :: u) := by
  match t, h with
  | [], _ => rfl
  | .b k :: s, h => exact absurd rfl (h k s)
  | .W :: s, _ | .w :: s, _ | .a _ :: s, _ | .c _ :: s, _ | .d _ :: s, _ | .f _ :: s, _ | .ca _ _ :: s, _ => rfl
theorem atc_d (j : Bool) (t : List ATk) (h : ∀ k s, t ≠ .b k :: s) : atc (.d j :: t) = (atc t).map (.a j :: ·) := by
  match t, h with
  | [], _ => rfl
  | .b k :: s, h => exact absurd rfl (h k s)
  | .W :: s, _ | .w :: s, _ | .a _ :: s, _ | .c _ :: s, _ | .d _ :: s, _ | .f _ :: s, _ | .ca _ _ :: s, _ => rfl
theorem atc_f (j : Bool) (t : List ATk) (h : ∀ k s, t ≠ .b k :: s) :
    atc (.f j :: t) = (atc t).map (fun u => .b (!j) :: .w :: u) := by
  match t, h with
  | [], _ => rfl
  | .b k :: s, h => exact absurd rfl (h k s)
  | .W :: s, _ | .w :: s, _ | .a _ :: s, _ | .c _ :: s, _ | .d _ :: s, _ | .f _ :: s, _ | .ca _ _ :: s, _ => rfl

theorem core_w (L o : List Grp) (h : core L = some o) : core ((2, 3) :: L) = some ((2, 3) :: o) := by
  rw [core_cons _ _ _ (by decide) h]; rfl
theorem core_f (L o : List Grp) (h : core L = some o) : core ((3, 5) :: L) = some ((2, 1) :: (2, 3) :: o) := by
  rw [core_cons _ _ _ (by decide) h]; rfl

theorem core_atc (ts : List ATk) : ∀ (u : List ATk) (top : List Grp), atc ts = some u →
    core (aenc ts ++ top) = some (aenc u ++ top) := by
  induction ts with
  | nil => intro u top h; simp [atc] at h
  | cons x t ih =>
    intro u top h
    by_cases hb : ∃ k s, t = .b k :: s
    · obtain ⟨k, s, rfl⟩ := hb
      cases x <;> simp only [atc, Option.some.injEq, reduceCtorEq] at h <;> subst h
      · show core ((2, 2) :: (2, 1) :: (aenc s ++ top)) = _
        rw [core_gb _ _ (by decide)]; rfl
      · show core ((2, 3) :: (2, 1) :: (aenc s ++ top)) = _
        rw [core_gb _ _ (by decide)]; rfl
      · show core ((2, 5) :: (2, 1) :: (aenc s ++ top)) = _
        rw [core_gb _ _ (by decide)]; rfl
      · simp [aenc, core, isPass, turn, ATk.g]
      · show core ((4, 3) :: (2, 1) :: (aenc s ++ top)) = _
        rw [core_gb _ _ (by decide)]; rfl
      · show core ((3, 5) :: (2, 1) :: (aenc s ++ top)) = _
        rw [core_gb _ _ (by decide)]; rfl
      · simp [aenc, core, isPass, turn, ATk.g]
    · have hb' : ∀ k s, t ≠ .b k :: s := fun k s hs => hb ⟨k, s, hs⟩
      cases x with
      | W => rw [atc_W t hb', Option.map_eq_some_iff] at h
             obtain ⟨v, hv, rfl⟩ := h
             exact core_W _ _ (ih v top hv)
      | w => rw [atc_w t hb', Option.map_eq_some_iff] at h
             obtain ⟨v, hv, rfl⟩ := h
             exact core_w _ _ (ih v top hv)
      | a j => rw [atc_a j t hb', Option.map_eq_some_iff] at h
               obtain ⟨v, hv, rfl⟩ := h
               exact core_a _ _ (ih v top hv)
      | b j => simp [atc] at h
      | c j => simp only [atc, Option.some.injEq] at h; subst h
               simp [aenc, core, isPass, turn, ATk.g]
      | d j => rw [atc_d j t hb', Option.map_eq_some_iff] at h
               obtain ⟨v, hv, rfl⟩ := h
               exact core_d _ _ (ih v top hv)
      | f j => rw [atc_f j t hb', Option.map_eq_some_iff] at h
               obtain ⟨v, hv, rfl⟩ := h
               exact core_f _ _ (ih v top hv)
      | ca ka kc => simp only [atc, Option.some.injEq] at h; subst h
                    simp [aenc, core, isPass, turn, ATk.g]

/-- One pass with the end (`e = true`: the old tape is `0101`). -/
def asstep (ts : List ATk) (e : Bool) : Option (List ATk × Bool) :=
  match ts, e with
  | .b k :: t, true => some (.c k :: t, false)
  | .b _ :: _, false => none
  | ts, e => (atc ts).map fun u => if e then (.W :: u, false) else (u, true)

theorem spass_asstep (ts u : List ATk) (e e' : Bool) (top : List Grp) (h : asstep ts e = some (u, e')) :
    spass ⟨aenc ts ++ top, yOf e⟩ = some ⟨aenc u ++ top, yOf e'⟩ := by
  match ts, e, h with
  | .b k :: t, true, h =>
    simp only [asstep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hc : core (aenc (.b k :: t) ++ top) = none := by simp [aenc, core, isPass, turn, ATk.g, splitLast]
    unfold spass
    simp only [hc]
    simp [aenc, isPass, turn, ATk.g, yOf, scanE_01]
  | .b _ :: _, false, h => simp [asstep] at h
  | [], e, h => simp [asstep, atc] at h
  | .W :: t, e, h | .w :: t, e, h | .a _ :: t, e, h | .c _ :: t, e, h | .d _ :: t, e, h | .f _ :: t, e, h
  | .ca _ _ :: t, e, h =>
    simp only [asstep, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, hu⟩ := h
    have hc := core_atc _ v top hv
    unfold spass
    simp only [hc]
    cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true, Option.some.injEq, Prod.mk.injEq] at hu <;>
      obtain ⟨rfl, rfl⟩ := hu
    · rfl
    · rfl

/-! ### The potential -/

/-- `G k R`: arrivals the ghost needs, and at least `R` (a digit passes on at most one carry per arrival). -/
def Ga : Bool → Nat → Nat | false, R => max R (inv .b (R - 1)) | true, R => max R (inv .d R)
def Gb : Bool → Nat → Nat | false, R => max R (inv .a R) | true, R => max R (inv .c R)
def Gc : Bool → Nat → Nat | false, R => max R (inv .b (R - 1)) | true, R => max R (inv .d R)
def Gd : Bool → Nat → Nat | false, R => max R (inv .a (R - 1)) | true, R => max R (inv .c (R - 1))
def Gf : Bool → Nat → Nat | false, R => max R (inv .b (R - 1)) | true, R => max R (inv .d R)

def AG : ATk → Nat → Nat
  | .W, R => R | .w, R => R | .a k, R => Ga k R | .b k, R => Gb k R | .c k, R => Gc k R | .d k, R => Gd k R
  | .f k, R => Gf k R | .ca ka kc, R => Ga ka (Gc kc R)

def Φ : List ATk → Nat → Nat
  | [], R => R
  | x :: t, R => AG x (Φ t R)

theorem inv_mono (x : Tk) {r s : Nat} (h : r ≤ s) : inv x r ≤ inv x s := by
  cases x <;> simp only [inv] <;> (repeat' split) <;> omega

theorem G_mono (G : Bool → Nat → Nat) (hG : G = Ga ∨ G = Gb ∨ G = Gc ∨ G = Gd ∨ G = Gf) (k : Bool) {r s : Nat}
    (h : r ≤ s) : G k r ≤ G k s := by
  rcases hG with rfl | rfl | rfl | rfl | rfl <;> cases k <;> simp only [Ga, Gb, Gc, Gd, Gf] <;>
    (have := inv_mono (r := r - 1) (s := s - 1) Tk.a (by omega); have := inv_mono (r := r) (s := s) Tk.a h
     have := inv_mono (r := r - 1) (s := s - 1) Tk.b (by omega); have := inv_mono (r := r) (s := s) Tk.c h
     have := inv_mono (r := r) (s := s) Tk.d h; have := inv_mono (r := r - 1) (s := s - 1) Tk.c (by omega); omega)

theorem AG_mono (x : ATk) {r s : Nat} (h : r ≤ s) : AG x r ≤ AG x s := by
  cases x with
  | W => exact h
  | w => exact h
  | a k => exact G_mono Ga (Or.inl rfl) k h
  | b k => exact G_mono Gb (Or.inr (Or.inl rfl)) k h
  | c k => exact G_mono Gc (Or.inr (Or.inr (Or.inl rfl))) k h
  | d k => exact G_mono Gd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) k h
  | f k => exact G_mono Gf (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) k h
  | ca ka kc => exact G_mono Ga (Or.inl rfl) ka (G_mono Gc (Or.inr (Or.inr (Or.inl rfl))) kc h)

theorem Φ_mono (t : List ATk) {r s : Nat} (h : r ≤ s) : Φ t r ≤ Φ t s := by
  induction t with
  | nil => exact h
  | cons x t ih => exact AG_mono x ih

/-- The four kinds of arrival. -/
theorem a_pass (k : Bool) (Y : Nat) : Ga k Y - 1 ≤ Gb (!k) (Y - 1) := by
  cases k <;> simp only [Ga, Gb, Bool.not_false, Bool.not_true, inv] <;> (repeat' split) <;> omega
theorem d_pass (k : Bool) (Y : Nat) : Gd k Y - 1 ≤ Ga k (Y - 1) := by
  cases k <;> simp only [Gd, Ga, inv] <;> (repeat' split) <;> omega
theorem f_pass (k : Bool) (Y : Nat) : Gf k Y - 1 ≤ Gb (!k) (Y - 1) := by
  cases k <;> simp only [Gf, Gb, Bool.not_false, Bool.not_true, inv] <;> (repeat' split) <;> omega
theorem b_stop (k : Bool) (Y : Nat) : Gb k Y - 1 ≤ Gc k Y := by
  cases k <;> simp only [Gb, Gc, inv] <;> (repeat' split) <;> omega
theorem b_fuse (k : Bool) (Y : Nat) : Gb k Y - 1 ≤ Gf k Y := by
  cases k <;> simp only [Gb, Gf, inv] <;> (repeat' split) <;> omega
theorem c_stop (k : Bool) (Y : Nat) : Gc k Y - 1 ≤ Gd (!k) Y := by
  cases k <;> simp only [Gc, Gd, Bool.not_false, Bool.not_true, inv] <;> (repeat' split) <;> omega

/-- Every token pass lowers the potential by at most one. -/
theorem pot_atc (ts : List ATk) : ∀ (u : List ATk) (R : Nat), atc ts = some u → Φ ts R - 1 ≤ Φ u R := by
  induction ts with
  | nil => intro u R h; simp [atc] at h
  | cons x t ih =>
    intro u R h
    by_cases hb : ∃ k s, t = .b k :: s
    · obtain ⟨k, s, rfl⟩ := hb
      cases x <;> simp only [atc, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
        simp only [Φ, AG]
      · exact b_stop k _
      · exact b_fuse k _
      · rename_i ka
        exact Nat.le_trans (a_pass ka _) (G_mono Gb (Or.inr (Or.inl rfl)) _ (b_stop k _))
      · rename_i j; exact c_stop j _
      · rename_i kd
        exact Nat.le_trans (d_pass kd _) (G_mono Ga (Or.inl rfl) _ (b_stop k _))
      · rename_i kf
        exact Nat.le_trans (f_pass kf _) (G_mono Gb (Or.inr (Or.inl rfl)) _ (b_fuse k _))
      · rename_i ka kc
        exact Nat.le_trans (a_pass ka _) (G_mono Gb (Or.inr (Or.inl rfl)) _ (c_stop kc _))
    · have hb' : ∀ k s, t ≠ .b k :: s := fun k s hs => hb ⟨k, s, hs⟩
      cases x with
      | W => rw [atc_W t hb', Option.map_eq_some_iff] at h
             obtain ⟨v, hv, rfl⟩ := h
             exact ih v R hv
      | w => rw [atc_w t hb', Option.map_eq_some_iff] at h
             obtain ⟨v, hv, rfl⟩ := h
             exact ih v R hv
      | a j => rw [atc_a j t hb', Option.map_eq_some_iff] at h
               obtain ⟨v, hv, rfl⟩ := h
               exact Nat.le_trans (a_pass j _) (G_mono Gb (Or.inr (Or.inl rfl)) _ (ih v R hv))
      | b j => simp [atc] at h
      | c j => simp only [atc, Option.some.injEq] at h; subst h; exact c_stop j _
      | d j => rw [atc_d j t hb', Option.map_eq_some_iff] at h
               obtain ⟨v, hv, rfl⟩ := h
               exact Nat.le_trans (d_pass j _) (G_mono Ga (Or.inl rfl) _ (ih v R hv))
      | f j => rw [atc_f j t hb', Option.map_eq_some_iff] at h
               obtain ⟨v, hv, rfl⟩ := h
               exact Nat.le_trans (f_pass j _) (G_mono Gb (Or.inr (Or.inl rfl)) _ (ih v R hv))
      | ca ka kc => simp only [atc, Option.some.injEq] at h; subst h
                    simp only [Φ, AG]
                    exact Nat.le_trans (a_pass ka _) (G_mono Gb (Or.inr (Or.inl rfl)) _ (c_stop kc _))

theorem pot_asstep (ts u : List ATk) (e e' : Bool) (R : Nat) (h : asstep ts e = some (u, e')) :
    Φ ts R - 1 ≤ Φ u R := by
  match ts, e, h with
  | .b k :: t, true, h =>
    simp only [asstep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact b_stop k _
  | .b _ :: _, false, h => simp [asstep] at h
  | [], e, h => simp [asstep, atc] at h
  | .W :: t, e, h | .w :: t, e, h | .a _ :: t, e, h | .c _ :: t, e, h | .d _ :: t, e, h | .f _ :: t, e, h
  | .ca _ _ :: t, e, h =>
    simp only [asstep, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, hu⟩ := h
    have := pot_atc _ v R hv
    cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true, Option.some.injEq, Prod.mk.injEq] at hu <;>
      obtain ⟨rfl, rfl⟩ := hu
    · exact this
    · exact this

/-- A body holds a b, c or ca. -/
def astops : List ATk → Bool
  | [] => false
  | .b _ :: _ => true | .c _ :: _ => true | .ca _ _ :: _ => true
  | _ :: t => astops t

/-- With no b, c or ca left the potential (of one carry) is at most 1. -/
theorem pot_exit : ∀ ts : List ATk, astops ts = false → Φ ts 1 ≤ 1
  | [], _ => Nat.le_refl _
  | .b _ :: _, h | .c _ :: _, h | .ca _ _ :: _, h => by simp [astops] at h
  | .W :: t, h | .w :: t, h => pot_exit t h
  | .a k :: t, h | .d k :: t, h | .f k :: t, h => by
    have := pot_exit t h
    simp only [Φ, AG]
    cases k <;> simp only [Ga, Gd, Gf, inv] <;> (repeat' split) <;> omega

def aok (ts : List ATk) (e : Bool) : Prop := ∀ k t, ts = .b k :: t → e = true

theorem atc_some (ts : List ATk) : astops ts = true → (∀ k t, ts ≠ .b k :: t) → ∃ u, atc ts = some u := by
  induction ts with
  | nil => intro h; simp [astops] at h
  | cons x t ih =>
    intro h hnb
    by_cases hb : ∃ k s, t = .b k :: s
    · obtain ⟨k, s, rfl⟩ := hb
      cases x with
      | b j => exact absurd rfl (hnb j _)
      | W | w | a _ | c _ | d _ | f _ | ca _ _ => exact ⟨_, rfl⟩
    · have hb' : ∀ k s, t ≠ .b k :: s := fun k s hs => hb ⟨k, s, hs⟩
      cases x with
      | W => obtain ⟨v, hv⟩ := ih (by simpa [astops] using h) hb'; exact ⟨_, by rw [atc_W t hb', hv]; rfl⟩
      | w => obtain ⟨v, hv⟩ := ih (by simpa [astops] using h) hb'; exact ⟨_, by rw [atc_w t hb', hv]; rfl⟩
      | a j => obtain ⟨v, hv⟩ := ih (by simpa [astops] using h) hb'; exact ⟨_, by rw [atc_a j t hb', hv]; rfl⟩
      | b j => exact absurd rfl (hnb j _)
      | c j => exact ⟨_, rfl⟩
      | d j => obtain ⟨v, hv⟩ := ih (by simpa [astops] using h) hb'; exact ⟨_, by rw [atc_d j t hb', hv]; rfl⟩
      | f j => obtain ⟨v, hv⟩ := ih (by simpa [astops] using h) hb'; exact ⟨_, by rw [atc_f j t hb', hv]; rfl⟩
      | ca _ _ => exact ⟨_, rfl⟩

theorem asstep_ok (ts : List ATk) (e : Bool) (hs : astops ts = true) (hok : aok ts e) :
    ∃ u e', asstep ts e = some (u, e') ∧ aok u e' := by
  by_cases hb : ∃ k t, ts = .b k :: t
  · obtain ⟨k, t, rfl⟩ := hb
    have he := hok k t rfl; subst he
    exact ⟨_, _, rfl, fun k' t' h => by simp at h⟩
  · have hb : ∀ k t, ts ≠ .b k :: t := fun k t h => hb ⟨k, t, h⟩
    obtain ⟨u, hu⟩ := atc_some ts hs hb
    have hne : asstep ts e = (atc ts).map fun u => if e then (.W :: u, false) else (u, true) := by
      match ts, hb with
      | [], _ => rfl
      | .W :: t, _ | .w :: t, _ | .a _ :: t, _ | .c _ :: t, _ | .d _ :: t, _ | .f _ :: t, _ | .ca _ _ :: t, _ =>
        cases e <;> rfl
      | .b k :: t, hb => exact absurd rfl (hb k t)
    cases e
    · exact ⟨u, true, by rw [hne, hu]; rfl, fun _ _ _ => rfl⟩
    · exact ⟨.W :: u, false, by rw [hne, hu]; rfl, fun k t h => by simp at h⟩

/-- **The potential bounds the passes left**, walls or not: from a body with potential `Φ ≥ k + 1`, the next `k`
passes of `spass` stay inside the body (the groups above it are untouched). -/
theorem run_pot : ∀ (k : Nat) (ts : List ATk) (e : Bool) (top : List Grp), aok ts e → k + 1 ≤ Φ ts 1 →
    ∃ u e', sIter k ⟨aenc ts ++ top, yOf e⟩ = some ⟨aenc u ++ top, yOf e'⟩
  | 0, ts, e, _, _, _ => ⟨ts, e, rfl⟩
  | k + 1, ts, e, top, hok, hk => by
    have hs : astops ts = true := by
      cases hs : astops ts
      · have := pot_exit ts hs; omega
      · rfl
    obtain ⟨u, e', hu, hok'⟩ := asstep_ok ts e hs hok
    have hp := pot_asstep ts u e e' 1 hu
    obtain ⟨v, e'', hv⟩ := run_pot k u e' top hok' (by omega)
    refine ⟨v, e'', ?_⟩
    show (spass ⟨aenc ts ++ top, yOf e⟩).bind (sIter k) = _
    rw [spass_asstep ts u e e' top hu]
    exact hv

/-! ## Part 3: the start of an epoch, while the end reads the old tape

After an overflow the end of the tape holds the old counter, written as blocks; one old `W` is `01010010`.
Once the first few passes have settled, the end sits at `0101010` followed by the old tape from the middle of a
`W` block, so the next eight cells are `00100101`. Each pass then reads those eight cells and pushes one `W`
(or a `c`, after an E-turn), exactly as the `0101` end did in Part 2. So the counter's body runs under the
same potential while a run of old `W`s is read: the old `W`s become new `W`s and cost no carries. -/

/-- The end of the tape in steady digestion: `0101010`. -/
def y7 : List Bool := [false, true, false, true, false, true, false]
/-- The eight cells read per pass: the second half of one old `W` and the first half of the next. -/
def blk : List Bool := [false, false, true, false, false, true, false, true]
def z4 : List Bool := [false, false, false, false]

theorem scanC_blk (o : List Grp) (R : List Bool) : scanC o (y7 ++ blk ++ R) = some ⟨(2, 2) :: o, y7 ++ R ++ z4⟩ := by
  simp [scanC, pad, y7, blk, z4, scan, repw, List.replicate]
theorem scanE_blk (r : List Grp) (R : List Bool) : scanE 3 r (y7 ++ blk ++ R) = some ⟨(3, 4) :: r, y7 ++ R ++ z4⟩ := by
  simp [scanE, pad, y7, blk, z4, scan, repw, List.replicate]

/-- One pass of the body while an old `W` is read: the same move as `asstep` with the `0101` end. -/
theorem spass_dig (ts u : List ATk) (e' : Bool) (top : List Grp) (R : List Bool) (h : asstep ts true = some (u, e')) :
    spass ⟨aenc ts ++ top, y7 ++ blk ++ R⟩ = some ⟨aenc u ++ top, y7 ++ R ++ z4⟩ := by
  match ts, h with
  | .b k :: t, h =>
    simp only [asstep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hc : core (aenc (.b k :: t) ++ top) = none := by simp [aenc, core, isPass, turn, ATk.g, splitLast]
    unfold spass
    simp only [hc]
    simp only [aenc, List.map_cons, ATk.g, List.cons_append]
    have := scanE_blk (List.map ATk.g t ++ top) R
    simp only [List.append_assoc] at this
    simp [isPass, turn, this]
  | [], h => simp [asstep, atc] at h
  | .W :: t, h | .w :: t, h | .a _ :: t, h | .c _ :: t, h | .d _ :: t, h | .f _ :: t, h | .ca _ _ :: t, h =>
    simp only [asstep, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, hu⟩ := h
    have hc := core_atc _ v top hv
    unfold spass
    simp only [hc]
    simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    exact scanC_blk _ _

/-- **The body during digestion.** While `n` old `W`s remain to be read, a body with potential `Φ ≥ k + 1`
(`k ≤ n`) runs `k` passes inside itself; the groups above it are untouched and the old tape is read in order. -/
theorem run_dig : ∀ (k n : Nat) (ts : List ATk) (top : List Grp) (R : List Bool), k ≤ n → k + 1 ≤ Φ ts 1 →
    ∃ u, sIter k ⟨aenc ts ++ top, y7 ++ repw n blk ++ R⟩ =
      some ⟨aenc u ++ top, y7 ++ repw (n - k) blk ++ R ++ repw k z4⟩
  | 0, n, ts, _, R, _, _ => ⟨ts, by simp [sIter, repw]⟩
  | k + 1, n, ts, top, R, hkn, hk => by
    have hs : astops ts = true := by
      cases hs : astops ts
      · have := pot_exit ts hs; omega
      · rfl
    obtain ⟨u, e', hu, -⟩ := asstep_ok ts true hs (fun _ _ _ => rfl)
    have hp := pot_asstep ts u true e' 1 hu
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨v, hv⟩ := run_dig k m u top (R ++ z4) (by omega) (by omega)
    refine ⟨v, ?_⟩
    show (spass ⟨aenc ts ++ top, y7 ++ repw (m + 1) blk ++ R⟩).bind (sIter k) = _
    have hy : y7 ++ repw (m + 1) blk ++ R = y7 ++ blk ++ (repw m blk ++ R) := by
      simp [repw, List.replicate_succ, List.append_assoc]
    rw [hy, spass_dig ts u e' top _ hu]
    simp only [Option.bind_some]
    have hy2 : y7 ++ (repw m blk ++ R) ++ z4 = y7 ++ repw m blk ++ (R ++ z4) := by simp [List.append_assoc]
    rw [hy2, hv]
    have hz : repw (k + 1) z4 = z4 ++ repw k z4 := by simp [repw, List.replicate_succ]
    simp [hz, List.append_assoc, Nat.add_sub_add_right]

/-! ### Old digits

The old tape is read from its far end, so the old digits come one at a time, each followed by a run of old `W`s.
Once the first few dozen passes are over, an old `a`, `d` or wall followed by six old `W`s is read in one fixed
episode of seven or eight passes: the end makes a short run of front groups (such as `5.1`, `6.1`, `7.4`, `8.3`,
`2.9`), which carry the old digit over into new tokens, and meanwhile the body takes four or five carries. The three
episodes below are the only ones seen after the first 60 passes of the four digestions that were checked
(`py/counter_time.py` does not need them; they were found with the pass simulator). -/

/-- The cells that are left of an old `W` after a steady pass: its second half. -/
def c4 : List Bool := [false, false, true, false]

theorem core_front : ∀ (G : List Grp), G.all isPass = true → ∀ (L o : List Grp), core L = some o →
    core (G ++ L) = some (G.flatMap Rs ++ o)
  | [], _, L, o, h => by simpa using h
  | g :: G, hG, L, o, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hG
    have := core_cons g (G ++ L) _ hG.1 (core_front G hG.2 L o h)
    simpa [List.flatMap_cons, List.append_assoc] using this

/-- Episode for an old `a` followed by six old `W`s: 7 passes, 4 carries into the body. -/
theorem ep_a (ts u1 u2 u3 u4 : List ATk) (e1 : Bool) (top : List Grp) (L : List Bool)
    (h1 : asstep ts true = some (u1, e1)) (h2 : atc u1 = some u2) (h3 : atc u2 = some u3) (h4 : atc u3 = some u4) :
    sIter 7 ⟨aenc ts ++ top, y7 ++ c4 ++ cvw (2, 5) ++ repw 6 (cvw (2, 2)) ++ L⟩ =
      some ⟨aenc ([.W, .W, .W, .b false, .b false, .w, .W] ++ u4) ++ top, y7 ++ c4 ++ L ++ repw 7 z4⟩ := by
  have p0 : ∀ R, spass ⟨aenc ts ++ top, [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨aenc u1 ++ top, [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    have := spass_dig ts u1 e1 top ([false, false, true, false, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R) h1
    simpa [y7, blk, List.append_assoc] using this
  have p1 : ∀ R, spass ⟨aenc u1 ++ top, [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨[(5, 1), (2, 2)] ++ (aenc u2 ++ top), [false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    unfold spass
    rw [core_atc _ _ top h2]
    simp [scanC, pad, scan, Rs, repw, List.replicate, z4]
  have p2 : ∀ R, spass ⟨[(5, 1), (2, 2)] ++ (aenc u2 ++ top), [false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨[(6, 1), (2, 2)] ++ (aenc u2 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    simp [spass, core, isPass, turn, splitLast, scanC, scanE, pad, scan, Rs, repw, List.replicate, z4]
  have p3 : ∀ R, spass ⟨[(6, 1), (2, 2)] ++ (aenc u2 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨[(7, 4), (2, 2)] ++ (aenc u2 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    simp [spass, core, isPass, turn, splitLast, scanC, scanE, pad, scan, Rs, repw, List.replicate, z4]
  have p4 : ∀ R, spass ⟨[(7, 4), (2, 2)] ++ (aenc u2 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨[(2, 2), (8, 3), (2, 2)] ++ (aenc u2 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    simp [spass, core, isPass, turn, splitLast, scanC, scanE, pad, scan, Rs, repw, List.replicate, z4]
  have p5 : ∀ R, spass ⟨[(2, 2), (8, 3), (2, 2)] ++ (aenc u2 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨[(2, 2), (2, 2), (2, 9), (2, 2)] ++ (aenc u3 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    unfold spass
    rw [core_front [(2, 2), (8, 3), (2, 2)] (by decide) _ _ (core_atc _ _ top h3)]
    simp [scanC, pad, scan, Rs, repw, List.replicate, z4]
  have p6 : ∀ R, spass ⟨[(2, 2), (2, 2), (2, 9), (2, 2)] ++ (aenc u3 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨[(2, 2), (2, 2), (2, 2), (2, 1), (2, 1), (2, 3), (2, 2)] ++ (aenc u4 ++ top), [false, true, false, true, false, true, false, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    unfold spass
    rw [core_front [(2, 2), (2, 2), (2, 9), (2, 2)] (by decide) _ _ (core_atc _ _ top h4)]
    simp [scanC, pad, scan, Rs, repw, List.replicate, z4]
  have e0 : y7 ++ c4 ++ cvw (2, 5) ++ repw 6 (cvw (2, 2)) ++ L = [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ L := by
    simp [y7, c4, cvw, zrun, Z6, repw, List.replicate]
  rw [e0]
  simp only [sIter, p0, p1, p2, p3, p4, p5, p6, Option.bind_some]
  simp [aenc, ATk.g, y7, c4, repw, List.replicate, z4, List.append_assoc]

/-- Episode for an old `d` followed by six old `W`s: 8 passes, 5 carries into the body. -/
theorem ep_d (ts u1 u2 u3 u4 u5 : List ATk) (e1 : Bool) (top : List Grp) (L : List Bool)
    (h1 : asstep ts true = some (u1, e1)) (h2 : atc u1 = some u2) (h3 : atc u2 = some u3) (h4 : atc u3 = some u4) (h5 : atc u4 = some u5) :
    sIter 8 ⟨aenc ts ++ top, y7 ++ c4 ++ cvw (4, 3) ++ repw 6 (cvw (2, 2)) ++ L⟩ =
      some ⟨aenc ([.W, .W, .W, .b false, .b false, .W, .w] ++ u5) ++ top, y7 ++ c4 ++ L ++ repw 8 z4⟩ := by
  have p0 : ∀ R, spass ⟨aenc ts ++ top, [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨aenc u1 ++ top, [false, true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    have := spass_dig ts u1 e1 top ([false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R) h1
    simpa [y7, blk, List.append_assoc] using this
  have p1 : ∀ R, spass ⟨aenc u1 ++ top, [false, true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨[(2, 3)] ++ (aenc u2 ++ top), [false, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    unfold spass
    rw [core_atc _ _ top h2]
    simp [scanC, pad, scan, Rs, repw, List.replicate, z4]
  have p2 : ∀ R, spass ⟨[(2, 3)] ++ (aenc u2 ++ top), [false, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨[(4, 1), (2, 3)] ++ (aenc u3 ++ top), [false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    unfold spass
    rw [core_front [(2, 3)] (by decide) _ _ (core_atc _ _ top h3)]
    simp [scanC, pad, scan, Rs, repw, List.replicate, z4]
  have p3 : ∀ R, spass ⟨[(4, 1), (2, 3)] ++ (aenc u3 ++ top), [false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨[(5, 1), (2, 3)] ++ (aenc u3 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    simp [spass, core, isPass, turn, splitLast, scanC, scanE, pad, scan, Rs, repw, List.replicate, z4]
  have p4 : ∀ R, spass ⟨[(5, 1), (2, 3)] ++ (aenc u3 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨[(6, 4), (2, 3)] ++ (aenc u3 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    simp [spass, core, isPass, turn, splitLast, scanC, scanE, pad, scan, Rs, repw, List.replicate, z4]
  have p5 : ∀ R, spass ⟨[(6, 4), (2, 3)] ++ (aenc u3 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨[(2, 2), (7, 3), (2, 3)] ++ (aenc u3 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    simp [spass, core, isPass, turn, splitLast, scanC, scanE, pad, scan, Rs, repw, List.replicate, z4]
  have p6 : ∀ R, spass ⟨[(2, 2), (7, 3), (2, 3)] ++ (aenc u3 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨[(2, 2), (2, 2), (2, 8), (2, 3)] ++ (aenc u4 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    unfold spass
    rw [core_front [(2, 2), (7, 3), (2, 3)] (by decide) _ _ (core_atc _ _ top h4)]
    simp [scanC, pad, scan, Rs, repw, List.replicate, z4]
  have p7 : ∀ R, spass ⟨[(2, 2), (2, 2), (2, 8), (2, 3)] ++ (aenc u4 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨[(2, 2), (2, 2), (2, 2), (2, 1), (2, 1), (2, 2), (2, 3)] ++ (aenc u5 ++ top), [false, true, false, true, false, true, false, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    unfold spass
    rw [core_front [(2, 2), (2, 2), (2, 8), (2, 3)] (by decide) _ _ (core_atc _ _ top h5)]
    simp [scanC, pad, scan, Rs, repw, List.replicate, z4]
  have e0 : y7 ++ c4 ++ cvw (4, 3) ++ repw 6 (cvw (2, 2)) ++ L = [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ L := by
    simp [y7, c4, cvw, zrun, Z6, repw, List.replicate]
  rw [e0]
  simp only [sIter, p0, p1, p2, p3, p4, p5, p6, p7, Option.bind_some]
  simp [aenc, ATk.g, y7, c4, repw, List.replicate, z4, List.append_assoc]

/-- Episode for an old `w` followed by six old `W`s: 7 passes, 4 carries into the body. -/
theorem ep_w (ts u1 u2 u3 u4 : List ATk) (e1 : Bool) (top : List Grp) (L : List Bool)
    (h1 : asstep ts true = some (u1, e1)) (h2 : atc u1 = some u2) (h3 : atc u2 = some u3) (h4 : atc u3 = some u4) :
    sIter 7 ⟨aenc ts ++ top, y7 ++ c4 ++ cvw (2, 3) ++ repw 6 (cvw (2, 2)) ++ L⟩ =
      some ⟨aenc ([.W, .W, .W, .b false, .w, .w] ++ u4) ++ top, y7 ++ c4 ++ L ++ repw 7 z4⟩ := by
  have p0 : ∀ R, spass ⟨aenc ts ++ top, [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨aenc u1 ++ top, [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    have := spass_dig ts u1 e1 top ([false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R) h1
    simpa [y7, blk, List.append_assoc] using this
  have p1 : ∀ R, spass ⟨aenc u1 ++ top, [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨[(2, 1), (2, 3)] ++ (aenc u2 ++ top), [false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    unfold spass
    rw [core_atc _ _ top h2]
    simp [scanC, pad, scan, Rs, repw, List.replicate, z4]
  have p2 : ∀ R, spass ⟨[(2, 1), (2, 3)] ++ (aenc u2 ++ top), [false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨[(3, 1), (2, 3)] ++ (aenc u2 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    simp [spass, core, isPass, turn, splitLast, scanC, scanE, pad, scan, Rs, repw, List.replicate, z4]
  have p3 : ∀ R, spass ⟨[(3, 1), (2, 3)] ++ (aenc u2 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨[(4, 4), (2, 3)] ++ (aenc u2 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    simp [spass, core, isPass, turn, splitLast, scanC, scanE, pad, scan, Rs, repw, List.replicate, z4]
  have p4 : ∀ R, spass ⟨[(4, 4), (2, 3)] ++ (aenc u2 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨[(2, 2), (5, 3), (2, 3)] ++ (aenc u2 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    simp [spass, core, isPass, turn, splitLast, scanC, scanE, pad, scan, Rs, repw, List.replicate, z4]
  have p5 : ∀ R, spass ⟨[(2, 2), (5, 3), (2, 3)] ++ (aenc u2 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨[(2, 2), (2, 2), (2, 6), (2, 3)] ++ (aenc u3 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    unfold spass
    rw [core_front [(2, 2), (5, 3), (2, 3)] (by decide) _ _ (core_atc _ _ top h3)]
    simp [scanC, pad, scan, Rs, repw, List.replicate, z4]
  have p6 : ∀ R, spass ⟨[(2, 2), (2, 2), (2, 6), (2, 3)] ++ (aenc u3 ++ top), [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false] ++ R⟩ = some ⟨[(2, 2), (2, 2), (2, 2), (2, 1), (2, 3), (2, 3)] ++ (aenc u4 ++ top), [false, true, false, true, false, true, false, false, false, true, false] ++ (R ++ z4)⟩ := by
    intro R
    unfold spass
    rw [core_front [(2, 2), (2, 2), (2, 6), (2, 3)] (by decide) _ _ (core_atc _ _ top h4)]
    simp [scanC, pad, scan, Rs, repw, List.replicate, z4]
  have e0 : y7 ++ c4 ++ cvw (2, 3) ++ repw 6 (cvw (2, 2)) ++ L = [false, true, false, true, false, true, false, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false] ++ L := by
    simp [y7, c4, cvw, zrun, Z6, repw, List.replicate]
  rw [e0]
  simp only [sIter, p0, p1, p2, p3, p4, p5, p6, Option.bind_some]
  simp [aenc, ATk.g, y7, c4, repw, List.replicate, z4, List.append_assoc]

/-- New tokens on the near side never lower the potential. -/
theorem AG_ge (x : ATk) (R : Nat) : R ≤ AG x R := by
  cases x with
  | W | w => exact Nat.le_refl _
  | a k | c k | f k => cases k <;> simp only [AG, Ga, Gc, Gf] <;> omega
  | b k => cases k <;> simp only [AG, Gb] <;> omega
  | d k => cases k <;> simp only [AG, Gd] <;> omega
  | ca ka kc => cases ka <;> cases kc <;> simp only [AG, Ga, Gc] <;> omega

theorem Φ_append_ge : ∀ (p u : List ATk) (R : Nat), Φ u R ≤ Φ (p ++ u) R
  | [], _, _ => Nat.le_refl _
  | x :: p, u, R => Nat.le_trans (Φ_append_ge p u R) (AG_ge x _)

/-- The potential after the old-`a` episode is at most 4 below the potential before it. -/
theorem ep_a_pot (ts u1 u2 u3 u4 : List ATk) (e1 : Bool) (R : Nat) (h1 : asstep ts true = some (u1, e1)) (h2 : atc u1 = some u2) (h3 : atc u2 = some u3) (h4 : atc u3 = some u4) :
    Φ ts R ≤ Φ ([.W, .W, .W, .b false, .b false, .w, .W] ++ u4) R + 4 := by
  have := pot_asstep ts u1 true e1 R h1
  have := pot_atc u1 u2 R h2
  have := pot_atc u2 u3 R h3
  have := pot_atc u3 u4 R h4
  have := Φ_append_ge [.W, .W, .W, .b false, .b false, .w, .W] u4 R
  omega

/-- The potential after the old-`d` episode is at most 5 below the potential before it. -/
theorem ep_d_pot (ts u1 u2 u3 u4 u5 : List ATk) (e1 : Bool) (R : Nat) (h1 : asstep ts true = some (u1, e1)) (h2 : atc u1 = some u2) (h3 : atc u2 = some u3) (h4 : atc u3 = some u4) (h5 : atc u4 = some u5) :
    Φ ts R ≤ Φ ([.W, .W, .W, .b false, .b false, .W, .w] ++ u5) R + 5 := by
  have := pot_asstep ts u1 true e1 R h1
  have := pot_atc u1 u2 R h2
  have := pot_atc u2 u3 R h3
  have := pot_atc u3 u4 R h4
  have := pot_atc u4 u5 R h5
  have := Φ_append_ge [.W, .W, .W, .b false, .b false, .W, .w] u5 R
  omega

/-- The potential after the old-`w` episode is at most 4 below the potential before it. -/
theorem ep_w_pot (ts u1 u2 u3 u4 : List ATk) (e1 : Bool) (R : Nat) (h1 : asstep ts true = some (u1, e1)) (h2 : atc u1 = some u2) (h3 : atc u2 = some u3) (h4 : atc u3 = some u4) :
    Φ ts R ≤ Φ ([.W, .W, .W, .b false, .w, .w] ++ u4) R + 4 := by
  have := pot_asstep ts u1 true e1 R h1
  have := pot_atc u1 u2 R h2
  have := pot_atc u2 u3 R h3
  have := pot_atc u3 u4 R h4
  have := Φ_append_ge [.W, .W, .W, .b false, .w, .w] u4 R
  omega

/-! ## Part 4: neighbouring digits never come closer

Read the body as its digits with the cells between them, where both runs `W` and walls `w` count as cells and a
`ca` is an a and a c at gap `-1`.  When the carry reaches a digit, the cells between it and the next digit change
only in two ways: an a that passes the carry on leaves a W behind it, an f that passes it on leaves a wall behind
it (one more cell each), and a b that stops it eats the cell just nearer to it (one less).  A b stop on the far side
comes right after a d on the near side passed the carry on and became an a, and that a gives the cell back on its
next arrival.  So with a bonus of one while the near digit is an a and the far one a c or f, **every pair value
`gap + bonus` is at least what it was** (`bv_atc`, `bv_asstep`), and a gap never falls more than one cell below its
value at any earlier pass.  Close digits therefore never form inside the body: they are born close at the near
end (each old digit adds two adjacent b's and walls, `ep_a`, `ep_d`, `ep_w`), and the digits that come close later
are walls, which this count treats as cells and which move outward through the digits.
-/

/-- Near state of a digit token: a 0, b 1, c 2, d 3, f 4; `ca` is an a with a c just above it, so its near
state is a.  Runs `W` and walls `w` are cells, not digits (5). -/
def nst : ATk → Nat
  | .a _ => 0 | .b _ => 1 | .c _ => 2 | .d _ => 3 | .f _ => 4 | .ca _ _ => 0 | _ => 5

/-- The bonus of a pair (nearer digit in state `p`, farther digit in state `s`): one when the nearer digit is an
a, which will pass the next carry on and leave a W behind it, and the farther one is a c or f, whose next stop
eats no cell. -/
def gb (p s : Nat) : Int := if p = 0 ∧ (s = 2 ∨ s = 4) then 1 else 0

/-- The pair values of a body: the first entry pairs the nearest digit with a virtual digit in state `p` that is
`n` cells nearer; then one entry `gap + gb` for each pair of neighbouring digits, the gap counting both `W` and
`w` cells.  A `ca` is two digits, an a and a c, at gap `-1`. -/
def pv : Nat → Int → List ATk → List Int
  | _, _, [] => []
  | p, n, .W :: t => pv p (n + 1) t
  | p, n, .w :: t => pv p (n + 1) t
  | p, n, .ca _ _ :: t => (n + gb p 0) :: 0 :: pv 2 0 t
  | p, n, .a _ :: t => (n + gb p 0) :: pv 0 0 t
  | p, n, .b _ :: t => (n + gb p 1) :: pv 1 0 t
  | p, n, .c _ :: t => (n + gb p 2) :: pv 2 0 t
  | p, n, .d _ :: t => (n + gb p 3) :: pv 3 0 t
  | p, n, .f _ :: t => (n + gb p 4) :: pv 4 0 t

/-- Entrywise `≤` of two lists of the same length. -/
def LE : List Int → List Int → Prop
  | [], [] => True
  | x :: s, y :: t => x ≤ y ∧ LE s t
  | _, _ => False

theorem LE_refl : ∀ l : List Int, LE l l
  | [] => trivial
  | _ :: t => ⟨Int.le_refl _, LE_refl t⟩

theorem pv_congr (p q : Nat) (h : ∀ s, gb p s = gb q s) : ∀ (t : List ATk) (n : Int), pv p n t = pv q n t
  | [], _ => rfl
  | .W :: t, n => by simp only [pv]; exact pv_congr p q h t _
  | .w :: t, n => by simp only [pv]; exact pv_congr p q h t _
  | .ca _ _ :: t, n => by simp only [pv, h]
  | .a _ :: t, n => by simp only [pv, h]
  | .b _ :: t, n => by simp only [pv, h]
  | .c _ :: t, n => by simp only [pv, h]
  | .d _ :: t, n => by simp only [pv, h]
  | .f _ :: t, n => by simp only [pv, h]

theorem pv_tail (p q : Nat) : ∀ (t : List ATk) (n m : Int), (pv p n t).tail = (pv q m t).tail
  | [], _, _ => rfl
  | .W :: t, n, m => by simp only [pv]; exact pv_tail p q t _ _
  | .w :: t, n, m => by simp only [pv]; exact pv_tail p q t _ _
  | .ca _ _ :: t, n, m => by simp only [pv, List.tail_cons]
  | .a _ :: t, n, m => by simp only [pv, List.tail_cons]
  | .b _ :: t, n, m => by simp only [pv, List.tail_cons]
  | .c _ :: t, n, m => by simp only [pv, List.tail_cons]
  | .d _ :: t, n, m => by simp only [pv, List.tail_cons]
  | .f _ :: t, n, m => by simp only [pv, List.tail_cons]

theorem gb0 (p s : Nat) (hp : p ≠ 0) : gb p s = 0 := by simp [gb, hp]

/-- The ways a digit passes a carry on: d → a, a → b leaving a W behind it, f → b leaving a wall behind it. -/
def Pass (p p' : Nat) (δ : Int) : Prop := (p = 3 ∧ p' = 0 ∧ δ = 0) ∨ (p = 0 ∧ p' = 1 ∧ δ = 1) ∨ (p = 4 ∧ p' = 1 ∧ δ = 1)

theorem pv2 (t : List ATk) (n : Int) : pv 2 n t = pv 1 n t := pv_congr 2 1 (fun s => by simp [gb]) t n
theorem pv3 (t : List ATk) (n : Int) : pv 3 n t = pv 1 n t := pv_congr 3 1 (fun s => by simp [gb]) t n
theorem pv4 (t : List ATk) (n : Int) : pv 4 n t = pv 1 n t := pv_congr 4 1 (fun s => by simp [gb]) t n

theorem pv_atc : ∀ (ts u : List ATk) (p p' : Nat) (n δ : Int), atc ts = some u → Pass p p' δ →
    LE (pv p n ts) (pv p' (n + δ) u) := by
  intro ts
  induction ts with
  | nil => intro u p p' n δ h; simp [atc] at h
  | cons x t ih =>
    intro u p p' n δ h hP
    rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases x <;>
      rcases t with _ | ⟨y, t'⟩ <;> (try cases y) <;>
      simp only [atc, Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq, Option.map_none, Option.map_some] at h <;>
      first
      | (subst h; simp [pv, LE, gb, pv2, pv3, pv4, LE_refl]; try omega)
      | (obtain ⟨a, ha, rfl⟩ := h
         first
         | (have hh := ih _ 3 0 (n+1) 0 ha (by unfold Pass; omega)
            rw [show n + 1 + 0 = n + 0 + 1 by omega] at hh; exact hh)
         | (have hh := ih _ 0 1 (n+1) 1 ha (by unfold Pass; omega)
            exact hh)
         | (have hh := ih _ 4 1 (n+1) 1 ha (by unfold Pass; omega)
            exact hh)
         | (simp only [pv, LE]
            refine ⟨by simp [gb]; try omega, ?_⟩
            first
            | exact ih _ 3 0 0 0 ha (by unfold Pass; omega)
            | exact ih _ 0 1 0 1 ha (by unfold Pass; omega)
            | exact ih _ 4 1 0 1 ha (by unfold Pass; omega)))

theorem LE_tail : ∀ {l m : List Int}, LE l m → LE l.tail m.tail
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => h.2
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem LE_trans : ∀ {l m r : List Int}, LE l m → LE m r → LE l r
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, h1, h2 => ⟨Int.le_trans h1.1 h2.1, LE_trans h1.2 h2.2⟩
  | [], [], _ :: _, _, h => h.elim
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim

/-- The pair values of a body: one entry `gap + gb` per pair of neighbouring digits, nearest pair first. -/
def bv (ts : List ATk) : List Int := (pv 1 0 ts).tail

/-- **No pass brings two neighbouring digits closer**, beyond the one cell the bonus accounts for: every pair
value of the body is at least what it was, and the number of digits does not change. -/
theorem bv_atc (ts u : List ATk) (h : atc ts = some u) : LE (bv ts) (bv u) := by
  have := LE_tail (pv_atc ts u 3 0 0 0 h (by unfold Pass; omega))
  simp only [bv]; rwa [pv_tail 1 3 ts 0 0, pv_tail 1 0 u 0 (0 + 0)]

/-- The same for a pass with the end: the end adds a W in front, or turns the nearest b into a c. -/
theorem bv_asstep (ts u : List ATk) (e e' : Bool) (h : asstep ts e = some (u, e')) : LE (bv ts) (bv u) := by
  unfold asstep at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    simp only [bv, pv, List.tail_cons, pv2]; exact LE_refl _
  · simp at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨v, hv, hu⟩ := h
    have := bv_atc _ _ hv
    cases e <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hu <;> obtain ⟨rfl, -⟩ := hu
    · exact this
    · simp only [bv, pv] at this ⊢; rwa [pv_tail 1 1 v (0 + 1) 0]

/-- So a pair value never falls below its value at any earlier pass, and the gap of the pair (its `W` and `w`
cells) is at least that value less one. -/
theorem gap_of_bv (p s : Nat) (g : Int) : g + gb p s - 1 ≤ g := by
  simp only [gb]; split <;> omega

/-! ## Part 5: each carry that reaches a digit pushes its next neighbour away

Part 4 says gaps do not shrink; this part says how fast they grow.  Count only the `W`s between two neighbouring
digits as their gap (walls are not cells here) and give the pair the value `8 * gap + ph`, where the table `ph`
(0 to 14) depends on the two digits' states.  A carry that reaches the nearer digit raises the value by at least
one, so in the wall-free part of a run the gap grows by one W for every eight carries that reach the nearer
digit.  The one exception is a b that stops the carry by eating a wall (`w b → f`, `f b → b f`): its two pairs
may lose up to 3 each.  Each wall passes each digit once, outward.  `hv_atc`, `hb_asstep`: in every pass, the
pairs the carry reaches gain at least one, except these two, and no other pair loses.  The table was found by a
longest-path search over the 25 state pairs (`py/pair_phase.py`).
-/

/-- Phase table: states a b c d f (0..4) of the nearer and the farther digit. -/
def ph : Nat → Nat → Int
  | 0, 0 => 10 | 0, 1 => 8 | 0, 2 => 14 | 0, 3 => 12 | 0, 4 => 2
  | 1, 0 => 5 | 1, 1 => 3 | 1, 2 => 9 | 1, 3 => 7 | 1, 4 => 0
  | 2, 0 => 6 | 2, 1 => 4 | 2, 2 => 10 | 2, 3 => 8 | 2, 4 => 1
  | 3, 0 => 7 | 3, 1 => 5 | 3, 2 => 11 | 3, 3 => 9 | 3, 4 => 2
  | 4, 0 => 2 | 4, 1 => 0 | 4, 2 => 6 | 4, 3 => 4 | 4, 4 => 0
  | _, _ => 0

def hv : Nat → Int → List ATk → List Int
  | _, _, [] => []
  | p, n, .W :: t => hv p (n + 1) t
  | p, n, .w :: t => hv p n t
  | p, n, .ca _ _ :: t => (8 * n + ph p 0) :: (-8 + ph 0 2) :: hv 2 0 t
  | p, n, .a _ :: t => (8 * n + ph p 0) :: hv 0 0 t
  | p, n, .b _ :: t => (8 * n + ph p 1) :: hv 1 0 t
  | p, n, .c _ :: t => (8 * n + ph p 2) :: hv 2 0 t
  | p, n, .d _ :: t => (8 * n + ph p 3) :: hv 3 0 t
  | p, n, .f _ :: t => (8 * n + ph p 4) :: hv 4 0 t

/-- The first entry may lose up to 3, the others do not lose. -/
def LE3 : List Int → List Int → Prop
  | [], [] => True
  | x :: s, y :: t => x ≤ y + 3 ∧ LE s t
  | _, _ => False

/-- What a pass does to the pair values: a run of pairs that each gain at least one (the carry reached their
nearer digit), then possibly two pairs that lose at most 3 (the carry stopped at a b that ate a wall), then pairs
that do not lose. -/
inductive Gro : List Int → List Int → Prop
  | rest {s t : List Int} : LE s t → Gro s t
  | lift {x y : Int} {s t : List Int} : x + 1 ≤ y → Gro s t → Gro (x :: s) (y :: t)
  | wall {x y : Int} {s t : List Int} : x ≤ y + 3 → LE3 s t → Gro (x :: s) (y :: t)

/-- After the nearer digit, only the farther digits matter: the values from the second pair on do not depend on
the state of the digit in front. -/
theorem hv_tail (p q : Nat) : ∀ (t : List ATk) (n m : Int), (hv p n t).tail = (hv q m t).tail
  | [], _, _ => rfl
  | .W :: t, n, m => by simp only [hv]; exact hv_tail p q t _ _
  | .w :: t, n, m => by simp only [hv]; exact hv_tail p q t _ _
  | .ca _ _ :: t, n, m => by simp only [hv, List.tail_cons]
  | .a _ :: t, n, m => by simp only [hv, List.tail_cons]
  | .b _ :: t, n, m => by simp only [hv, List.tail_cons]
  | .c _ :: t, n, m => by simp only [hv, List.tail_cons]
  | .d _ :: t, n, m => by simp only [hv, List.tail_cons]
  | .f _ :: t, n, m => by simp only [hv, List.tail_cons]

theorem hv_one (q q' : Nat) (h : ∀ s, s < 5 → ph q s + 1 ≤ ph q' s) :
    ∀ (t : List ATk) (n : Int), Gro (hv q n t) (hv q' n t)
  | [], _ => .rest trivial
  | .W :: t, n => by simp only [hv]; exact hv_one q q' h t _
  | .w :: t, n => by simp only [hv]; exact hv_one q q' h t _
  | .ca _ _ :: t, n => by simp only [hv]; exact .lift (by have := h 0 (by omega); omega) (.rest (LE_refl _))
  | .a _ :: t, n => by simp only [hv]; exact .lift (by have := h 0 (by omega); omega) (.rest (LE_refl _))
  | .b _ :: t, n => by simp only [hv]; exact .lift (by have := h 1 (by omega); omega) (.rest (LE_refl _))
  | .c _ :: t, n => by simp only [hv]; exact .lift (by have := h 2 (by omega); omega) (.rest (LE_refl _))
  | .d _ :: t, n => by simp only [hv]; exact .lift (by have := h 3 (by omega); omega) (.rest (LE_refl _))
  | .f _ :: t, n => by simp only [hv]; exact .lift (by have := h 4 (by omega); omega) (.rest (LE_refl _))

theorem hv_three (q q' : Nat) (h : ∀ s, s < 5 → ph q s ≤ ph q' s + 3) :
    ∀ (t : List ATk) (n : Int), LE3 (hv q n t) (hv q' n t)
  | [], _ => trivial
  | .W :: t, n => by simp only [hv]; exact hv_three q q' h t _
  | .w :: t, n => by simp only [hv]; exact hv_three q q' h t _
  | .ca _ _ :: t, n => by simp only [hv, LE3]; exact ⟨by have := h 0 (by omega); omega, LE_refl _⟩
  | .a _ :: t, n => by simp only [hv, LE3]; exact ⟨by have := h 0 (by omega); omega, LE_refl _⟩
  | .b _ :: t, n => by simp only [hv, LE3]; exact ⟨by have := h 1 (by omega); omega, LE_refl _⟩
  | .c _ :: t, n => by simp only [hv, LE3]; exact ⟨by have := h 2 (by omega); omega, LE_refl _⟩
  | .d _ :: t, n => by simp only [hv, LE3]; exact ⟨by have := h 3 (by omega); omega, LE_refl _⟩
  | .f _ :: t, n => by simp only [hv, LE3]; exact ⟨by have := h 4 (by omega); omega, LE_refl _⟩

def PassW (p p' : Nat) (δ : Int) : Prop := (p = 3 ∧ p' = 0 ∧ δ = 0) ∨ (p = 0 ∧ p' = 1 ∧ δ = 1) ∨ (p = 4 ∧ p' = 1 ∧ δ = 0)

theorem hvW (p : Nat) (n : Int) (t : List ATk) : hv p n (.W :: t) = hv p (n + 1) t := by simp only [hv]
theorem hvw (p : Nat) (n : Int) (t : List ATk) : hv p n (.w :: t) = hv p n t := by simp only [hv]

macro "fin_tac" : tactic => `(tactic| (simp only [hv]; first
  | exact .lift (by simp only [ph]; omega) (hv_one _ _ (by decide) _ _)
  | exact .wall (by simp only [ph]; omega) (hv_three _ _ (by decide) _ _)
  | exact .lift (by simp only [ph]; omega) (.lift (by simp only [ph]; omega) (hv_one _ _ (by decide) _ _))
  | exact .lift (by simp only [ph]; omega) (.wall (by simp only [ph]; omega) (hv_three _ _ (by decide) _ _))))

/-- **Each pass raises the pair values it reaches.**  Let a digit in state `p` (d, a or f) pass the carry to the
tokens `ts` behind it, which turn into `u`.  Then the pairs reached by the carry gain at least one each, except
that a b which stops the carry by eating a wall costs its two pairs at most 3, and the pairs beyond do not lose. -/
theorem hv_atc : ∀ (ts u : List ATk) (p p' : Nat) (n δ : Int), atc ts = some u → PassW p p' δ →
    Gro (hv p n ts) (hv p' (n + δ) u) := by
  intro ts
  induction ts with
  | nil => intro u p p' n δ h; simp [atc] at h
  | cons x t ih =>
    intro u p p' n δ h hP
    have nb : (∃ k s, t = .b k :: s) ∨ (∀ k s, t ≠ .b k :: s) := by
      by_cases hb : ∃ k s, t = .b k :: s
      · exact .inl hb
      · exact .inr fun k s e => hb ⟨k, s, e⟩
    cases x with
    | b k => simp [atc] at h
    | c k =>
      simp only [atc, Option.some.injEq] at h; subst h
      rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> fin_tac
    | ca ka kc =>
      simp only [atc, Option.some.injEq] at h; subst h
      rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> fin_tac
    | W =>
      rcases nb with ⟨k, s, rfl⟩ | nb
      · simp only [atc, Option.some.injEq] at h; subst h
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> fin_tac
      · rw [atc_W t nb] at h
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [hvW, hvW]
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rw [show n + 0 + 1 = n + 1 + 0 by omega]; exact ih _ 3 0 _ 0 ha (by unfold PassW; omega)
        · exact ih _ 0 1 _ 1 ha (by unfold PassW; omega)
        · rw [show n + 0 + 1 = n + 1 + 0 by omega]; exact ih _ 4 1 _ 0 ha (by unfold PassW; omega)
    | w =>
      rcases nb with ⟨k, s, rfl⟩ | nb
      · simp only [atc, Option.some.injEq] at h; subst h
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> fin_tac
      · rw [atc_w t nb] at h
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [hvw, hvw]
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ih _ 3 0 _ 0 ha (by unfold PassW; omega)
        · exact ih _ 0 1 _ 1 ha (by unfold PassW; omega)
        · exact ih _ 4 1 _ 0 ha (by unfold PassW; omega)
    | a j =>
      rcases nb with ⟨k, s, rfl⟩ | nb
      · simp only [atc, Option.some.injEq] at h; subst h
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> fin_tac
      · rw [atc_a j t nb] at h
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
        have := ih a 0 1 0 1 ha (by unfold PassW; omega)
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (simp only [hv]; exact .lift (by simp only [ph]; omega) this)
    | d j =>
      rcases nb with ⟨k, s, rfl⟩ | nb
      · simp only [atc, Option.some.injEq] at h; subst h
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> fin_tac
      · rw [atc_d j t nb] at h
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
        have := ih a 3 0 0 0 ha (by unfold PassW; omega)
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (simp only [hv]; exact .lift (by simp only [ph]; omega) this)
    | f j =>
      rcases nb with ⟨k, s, rfl⟩ | nb
      · simp only [atc, Option.some.injEq] at h; subst h
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> fin_tac
      · rw [atc_f j t nb] at h
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
        have := ih a 4 1 0 0 ha (by unfold PassW; omega)
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (simp only [hv]; exact .lift (by simp only [ph]; omega) this)

theorem LE_LE3 : ∀ {s t : List Int}, LE s t → LE3 s t
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨by have := h.1; omega, h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem LE_tail' : ∀ {l m : List Int}, LE l m → LE l.tail m.tail
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => h.2
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem Gro_tail {l m : List Int} (h : Gro l m) : Gro l.tail m.tail := by
  cases h with
  | rest h => exact .rest (LE_tail' h)
  | lift _ r => exact r
  | @wall x y s t _ h =>
    match s, t, h with
    | [], [], _ => exact .rest trivial
    | _ :: _, _ :: _, h => exact .wall h.1 (LE_LE3 h.2)

/-- The pair values of a body, nearest pair first: `8 * gap + ph`, the gap counting the `W`s between the two
digits (walls do not count) and `ph` read off the states of the two digits. -/
def hb (ts : List ATk) : List Int := (hv 1 0 ts).tail

/-- The same for a pass with the end. -/
theorem hb_asstep (ts u : List ATk) (e e' : Bool) (h : asstep ts e = some (u, e')) : Gro (hb ts) (hb u) := by
  unfold asstep at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    simp only [hb, hv, List.tail_cons]; exact hv_one 1 2 (by decide) _ _
  · simp at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨v, hv', hu⟩ := h
    have := Gro_tail (hv_atc _ _ 3 0 0 0 hv' (by unfold PassW; omega))
    rw [hv_tail 3 1 _ 0 0, hv_tail 0 1 v (0 + 0) 0] at this
    cases e <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hu <;> obtain ⟨rfl, -⟩ := hu
    · exact this
    · simp only [hb, hv]; rwa [hv_tail 1 1 v (0 + 1) 0]

/-- A pair value pins its gap down to within two W's: `8 * gap ≤ value ≤ 8 * gap + 14`. -/
theorem ph_range (p s : Nat) : 0 ≤ ph p s ∧ ph p s ≤ 14 := by
  unfold ph; split <;> omega

/-! ## Part 6: pair value plus potential, the certificate's invariant

The pair value of part 5 grows with the carries that reach the nearer digit.  Each such carry has passed the
nearer digit, so the farther digit's part of the body (out to the top) loses at most one of its potential `Φ`
(`pot_atc`).  So `8 * gap + ph + Φ(part from the farther digit, 1)` never falls under a pass, except by at most 4 for
the two pairs of a b that stops the carry by eating a wall (`cv_atc`, `cb_asstep`).  Before the carry can leave
the top, no b, c or ca is left, and every such potential is 1 (`pot_exit`).  So at the next overflow, each pair value
is at least its value now, plus its potential now less one, less 4 for each wall-eating stop at the pair.  This
is the bound `py/pair_cert.py` evaluates (with the farther digit's potential).
-/

/-- Pair value plus potential: for each pair of neighbouring digits, `8 * gap + ph` plus the potential of the body
from the farther digit out to the top (the carries that digit still needs before one leaves the top). -/
def cv : Nat → Int → List ATk → List Int
  | _, _, [] => []
  | p, n, .W :: t => cv p (n + 1) t
  | p, n, .w :: t => cv p n t
  | p, n, .ca ka kc :: t => (8 * n + ph p 0 + (Φ (.ca ka kc :: t) 1 : Nat)) :: (-8 + ph 0 2 + (Gc kc (Φ t 1) : Nat)) :: cv 2 0 t
  | p, n, .a k :: t => (8 * n + ph p 0 + (Φ (.a k :: t) 1 : Nat)) :: cv 0 0 t
  | p, n, .b k :: t => (8 * n + ph p 1 + (Φ (.b k :: t) 1 : Nat)) :: cv 1 0 t
  | p, n, .c k :: t => (8 * n + ph p 2 + (Φ (.c k :: t) 1 : Nat)) :: cv 2 0 t
  | p, n, .d k :: t => (8 * n + ph p 3 + (Φ (.d k :: t) 1 : Nat)) :: cv 3 0 t
  | p, n, .f k :: t => (8 * n + ph p 4 + (Φ (.f k :: t) 1 : Nat)) :: cv 4 0 t

def LE4 : List Int → List Int → Prop
  | [], [] => True
  | x :: s, y :: t => x ≤ y + 4 ∧ LE s t
  | _, _ => False

/-- What a pass does to the values plus potentials: none falls, except two neighbouring entries by at most 4
(the carry stopped at a b that ate a wall). -/
inductive GroC : List Int → List Int → Prop
  | rest {s t : List Int} : LE s t → GroC s t
  | keep {x y : Int} {s t : List Int} : x ≤ y → GroC s t → GroC (x :: s) (y :: t)
  | wall {x y : Int} {s t : List Int} : x ≤ y + 4 → LE4 s t → GroC (x :: s) (y :: t)

theorem cv_le (q q' : Nat) (h : ∀ s, s < 5 → ph q s ≤ ph q' s) :
    ∀ (t : List ATk) (n : Int), LE (cv q n t) (cv q' n t)
  | [], _ => trivial
  | .W :: t, n => by simp only [cv]; exact cv_le q q' h t _
  | .w :: t, n => by simp only [cv]; exact cv_le q q' h t _
  | .ca _ _ :: t, n => by simp only [cv, LE]; exact ⟨by have := h 0 (by omega); omega, Int.le_refl _, LE_refl _⟩
  | .a _ :: t, n => by simp only [cv, LE]; exact ⟨by have := h 0 (by omega); omega, LE_refl _⟩
  | .b _ :: t, n => by simp only [cv, LE]; exact ⟨by have := h 1 (by omega); omega, LE_refl _⟩
  | .c _ :: t, n => by simp only [cv, LE]; exact ⟨by have := h 2 (by omega); omega, LE_refl _⟩
  | .d _ :: t, n => by simp only [cv, LE]; exact ⟨by have := h 3 (by omega); omega, LE_refl _⟩
  | .f _ :: t, n => by simp only [cv, LE]; exact ⟨by have := h 4 (by omega); omega, LE_refl _⟩

theorem cv_four (q q' : Nat) (h : ∀ s, s < 5 → ph q s ≤ ph q' s + 4) :
    ∀ (t : List ATk) (n : Int), LE4 (cv q n t) (cv q' n t)
  | [], _ => trivial
  | .W :: t, n => by simp only [cv]; exact cv_four q q' h t _
  | .w :: t, n => by simp only [cv]; exact cv_four q q' h t _
  | .ca _ _ :: t, n => by simp only [cv, LE4, LE]; exact ⟨by have := h 0 (by omega); omega, Int.le_refl _, LE_refl _⟩
  | .a _ :: t, n => by simp only [cv, LE4]; exact ⟨by have := h 0 (by omega); omega, LE_refl _⟩
  | .b _ :: t, n => by simp only [cv, LE4]; exact ⟨by have := h 1 (by omega); omega, LE_refl _⟩
  | .c _ :: t, n => by simp only [cv, LE4]; exact ⟨by have := h 2 (by omega); omega, LE_refl _⟩
  | .d _ :: t, n => by simp only [cv, LE4]; exact ⟨by have := h 3 (by omega); omega, LE_refl _⟩
  | .f _ :: t, n => by simp only [cv, LE4]; exact ⟨by have := h 4 (by omega); omega, LE_refl _⟩

theorem cvW (p : Nat) (n : Int) (t : List ATk) : cv p n (.W :: t) = cv p (n + 1) t := by simp only [cv]
theorem cvw (p : Nat) (n : Int) (t : List ATk) : cv p n (.w :: t) = cv p n t := by simp only [cv]

macro "cfin" : tactic => `(tactic| (simp only [cv, Φ, AG] at *; first
  | exact .keep (by simp only [ph] at *; omega) (.rest (cv_le _ _ (by decide) _ _))
  | exact .wall (by simp only [ph] at *; omega) (cv_four _ _ (by decide) _ _)
  | exact .keep (by simp only [ph] at *; omega) (.keep (by simp only [ph] at *; omega) (.rest (cv_le _ _ (by decide) _ _)))
  | exact .keep (by simp only [ph] at *; omega) (.keep (by simp only [ph] at *; omega) (.keep (by simp only [ph] at *; omega) (.rest (cv_le _ _ (by decide) _ _))))
  | exact .keep (by simp only [ph] at *; omega) (.wall (by simp only [ph] at *; omega) (cv_four _ _ (by decide) _ _))))

set_option maxHeartbeats 4000000 in
/-- **Pair value plus potential never falls**, except by at most 4 for the two pairs of a b that stops the carry
by eating a wall.  A carry that reaches the farther digit costs the potential at most one, and it has passed the
nearer digit, which raised the pair value by at least one. -/
theorem cv_atc : ∀ (ts u : List ATk) (p p' : Nat) (n δ : Int), atc ts = some u → PassW p p' δ →
    GroC (cv p n ts) (cv p' (n + δ) u) := by
  intro ts
  induction ts with
  | nil => intro u p p' n δ h; simp [atc] at h
  | cons x t ih =>
    intro u p p' n δ h hP
    have hp := pot_atc _ _ 1 h
    have nb : (∃ k s, t = .b k :: s) ∨ (∀ k s, t ≠ .b k :: s) := by
      by_cases hb : ∃ k s, t = .b k :: s
      · exact .inl hb
      · exact .inr fun k s e => hb ⟨k, s, e⟩
    cases x with
    | b k => simp [atc] at h
    | c k =>
      simp only [atc, Option.some.injEq] at h; subst h
      rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cfin
    | ca ka kc =>
      simp only [atc, Option.some.injEq] at h; subst h
      have := c_stop kc (Φ t 1)
      rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cfin
    | W =>
      rcases nb with ⟨k, s, rfl⟩ | nb
      · simp only [atc, Option.some.injEq] at h; subst h
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cfin
      · rw [atc_W t nb] at h
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [cvW, cvW]
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rw [show n + 0 + 1 = n + 1 + 0 by omega]; exact ih _ 3 0 _ 0 ha (by unfold PassW; omega)
        · exact ih _ 0 1 _ 1 ha (by unfold PassW; omega)
        · rw [show n + 0 + 1 = n + 1 + 0 by omega]; exact ih _ 4 1 _ 0 ha (by unfold PassW; omega)
    | w =>
      rcases nb with ⟨k, s, rfl⟩ | nb
      · simp only [atc, Option.some.injEq] at h; subst h
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cfin
      · rw [atc_w t nb] at h
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [cvw, cvw]
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ih _ 3 0 _ 0 ha (by unfold PassW; omega)
        · exact ih _ 0 1 _ 1 ha (by unfold PassW; omega)
        · exact ih _ 4 1 _ 0 ha (by unfold PassW; omega)
    | a j =>
      rcases nb with ⟨k, s, rfl⟩ | nb
      · simp only [atc, Option.some.injEq] at h; subst h
        have := b_stop k (Φ s 1)
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cfin
      · rw [atc_a j t nb] at h
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
        have := ih a 0 1 0 1 ha (by unfold PassW; omega)
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (simp only [cv, Φ, AG] at hp ⊢; exact .keep (by simp only [ph]; omega) this)
    | d j =>
      rcases nb with ⟨k, s, rfl⟩ | nb
      · simp only [atc, Option.some.injEq] at h; subst h
        have := b_stop k (Φ s 1)
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cfin
      · rw [atc_d j t nb] at h
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
        have := ih a 3 0 0 0 ha (by unfold PassW; omega)
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (simp only [cv, Φ, AG] at hp ⊢; exact .keep (by simp only [ph]; omega) this)
    | f j =>
      rcases nb with ⟨k, s, rfl⟩ | nb
      · simp only [atc, Option.some.injEq] at h; subst h
        have := b_fuse k (Φ s 1)
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cfin
      · rw [atc_f j t nb] at h
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
        have := ih a 4 1 0 0 ha (by unfold PassW; omega)
        rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (simp only [cv, Φ, AG] at hp ⊢; exact .keep (by simp only [ph]; omega) this)

theorem LE_LE4 : ∀ {s t : List Int}, LE s t → LE4 s t
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨by have := h.1; omega, h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem GroC_tail {l m : List Int} (h : GroC l m) : GroC l.tail m.tail := by
  cases h with
  | rest h => exact .rest (LE_tail' h)
  | keep _ r => exact r
  | @wall x y s t _ h =>
    match s, t, h with
    | [], [], _ => exact .rest trivial
    | _ :: _, _ :: _, h => exact .wall h.1 (LE_LE4 h.2)

theorem cv_tail (p q : Nat) : ∀ (t : List ATk) (n m : Int), (cv p n t).tail = (cv q m t).tail
  | [], _, _ => rfl
  | .W :: t, n, m => by simp only [cv]; exact cv_tail p q t _ _
  | .w :: t, n, m => by simp only [cv]; exact cv_tail p q t _ _
  | .ca _ _ :: t, n, m => by simp only [cv, List.tail_cons]
  | .a _ :: t, n, m => by simp only [cv, List.tail_cons]
  | .b _ :: t, n, m => by simp only [cv, List.tail_cons]
  | .c _ :: t, n, m => by simp only [cv, List.tail_cons]
  | .d _ :: t, n, m => by simp only [cv, List.tail_cons]
  | .f _ :: t, n, m => by simp only [cv, List.tail_cons]

/-- Value plus potential of each pair of a body, nearest pair first. -/
def cb (ts : List ATk) : List Int := (cv 1 0 ts).tail

/-- **The certificate's invariant**, for a pass with the end: no entry of `cb` falls, except two neighbouring
entries by at most 4 when the carry stops at a b that eats a wall.  Each entry is `8 * gap + ph` plus the
potential of the farther digit's part of the body, which is at least 1 and at most 1 once no b, c or ca is left
there (`pot_exit`), so by the next overflow the pair value has gained what that potential was, less one, less 4
for each wall-eating stop at the pair. -/
theorem cb_asstep (ts u : List ATk) (e e' : Bool) (h : asstep ts e = some (u, e')) : GroC (cb ts) (cb u) := by
  unfold asstep at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    simp only [cb, cv, List.tail_cons]; exact .rest (cv_le 1 2 (by decide) _ _)
  · simp at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨v, hv', hu⟩ := h
    have := GroC_tail (cv_atc _ _ 3 0 0 0 hv' (by unfold PassW; omega))
    rw [cv_tail 3 1 _ 0 0, cv_tail 0 1 v (0 + 0) 0] at this
    cases e <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hu <;> obtain ⟨rfl, -⟩ := hu
    · exact this
    · simp only [cb, cv]; rwa [cv_tail 1 1 v (0 + 1) 0]

end U89727.Clock
