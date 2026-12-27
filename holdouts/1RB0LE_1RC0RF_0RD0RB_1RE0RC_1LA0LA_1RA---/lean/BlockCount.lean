import BlockTable

/-!
# 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---: a return through a long gap needs many blocks

`GapBound.lean` bounds a return of the head through a gap by the number of pairs touched behind the gap.  Here the bound counts only the
pairs `00` between the blocks, so long blocks do not help.  If the head stands in state D behind a gap of about `6 * 10 ^ m` pairs `00`,
with only pairs `10` and `00` to its right, and the machine halts, then at some time the head stands at an untouched pair with at least `m`
pairs `00` of the right side behind it (`blocks_needed`).

* `BlockTable.lean` has the closed list of 2,786 cases with weights.  Only whole runs over a block and the pairs `00` cost anything there.
* In state D the head runs through the rest of a block and leaves a gap of that length.  In state C it also runs through the whole block, and
  soon after that it runs over the same pairs in state D (`run_c`).
* So by induction on `m`: a run over `6 * 10 ^ k` pairs leads to a gap that needs `k` more pairs `00`, and if all runs are shorter, then the
  costs are too small for the first gap.

Kernel only.
-/

namespace H70977.Blocks

open TM H70977

theorem look_good {d : Bool} {q : St} {a b c x y z h : Nat} {f : Bool} (e : look d q a b c x y z f = some h) :
    h < 32 ∧ goodEntry (32 * caseCode d q a b c x y z f + h) = true := Tree.find_all e table_ok

theorem code_split {d : Bool} {q : St} {a b c x y z h : Nat} {f : Bool} (ha : a < 24) (hb : b < 24) (hc : c < 24) (hx : x < 24)
    (hy : y < 24) (hz : z < 24) (hh : h < 32) :
    let e := 32 * caseCode d q a b c x y z f + h
    e % 32 = h ∧ e / 32 % 24 = a ∧ e / 32 / 24 % 24 = b ∧ e / 32 / 576 % 24 = c ∧ e / 32 / 13824 % 24 = x ∧ e / 32 / 331776 % 24 = y ∧
      e / 32 / 7962624 % 24 = z ∧ e / 32 / 191102976 % 2 = f.toNat ∧ e / 32 / 382205952 % 6 = q.num ∧
      e / 32 / 2293235712 = d.toNat := by
  have hq : q.num < 6 := by cases q <;> decide
  have hf : f.toNat < 2 := by cases f <;> decide
  unfold caseCode
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem okL_of_look {q : St} {a b c x y z h m : Nat} {f g : Bool} (e : look false q a b c x y z f = some h) (ha : a < 24) (hb : b < 24)
    (hc : c < 24) (hx : x < 24) (hy : y < 24) (hz : z < 24) (hm : m < 24) (hf : follows x y z f m g = true) :
    okL h q a b c x y z m g = true := by
  obtain ⟨hh, hg⟩ := look_good e
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := code_split (d := false) (q := q) (f := f) ha hb hc hx hy hz hh
  have hgt : g.toNat < 2 := by cases g <;> decide
  unfold goodEntry at hg
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at hg
  rw [show St.ofNum q.num = q by cases q <;> rfl, show (f.toNat == 1) = f by cases f <;> rfl,
    show ((false : Bool).toNat == 1) = false from rfl, ite_eq_right (by decide)] at hg
  have h1 := List.all_eq_true.mp hg _ (List.contains_iff_mem.mp hf)
  rw [show (48 * side x y z f + m + 24 * g.toNat) / 48 = side x y z f by omega,
    show (48 * side x y z f + m + 24 * g.toNat) % 24 = m by omega,
    show (48 * side x y z f + m + 24 * g.toNat) / 24 % 2 = g.toNat by omega, show (g.toNat == 1) = g by cases g <;> rfl] at h1
  simpa using h1

theorem okR_of_look {q : St} {a b c d x y z h : Nat} {f : Bool} (e : look true q a b c x y z f = some h) (ha : a < 24) (hb : b < 24)
    (hc : c < 24) (hx : x < 24) (hy : y < 24) (hz : z < 24) (ht : gram a b c d = true) : okR h q a b c d x y z f = true := by
  obtain ⟨hh, hg⟩ := look_good e
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := code_split (d := true) (q := q) (f := f) ha hb hc hx hy hz hh
  unfold goodEntry at hg
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] at hg
  rw [show St.ofNum q.num = q by cases q <;> rfl, show (f.toNat == 1) = f by cases f <;> rfl,
    show ((true : Bool).toNat == 1) = true from rfl, ite_eq_left rfl] at hg
  have h1 := List.all_eq_true.mp hg _ (List.contains_iff_mem.mp ht)
  rw [show (a + 24 * (b + 24 * (c + 24 * d))) % 13824 = a + 24 * (b + 24 * c) by omega,
    show (a + 24 * (b + 24 * (c + 24 * d))) / 13824 = d by omega] at h1
  simpa using h1

theorem wr_nonpos (x y : Nat) : wr x y ≤ 0 := by
  unfold wr
  split <;> decide

theorem wr_fresh {x : Nat} (y : Nat) (hx : x = 20 ∨ x = 21) : wr x y = 0 := by
  rcases hx with rfl | rfl <;> (unfold wr; split <;> first | rfl | contradiction | omega)

/-! ### The two sides of the tape -/

/-- The left side: allowed pairs on top of `X 000000`, with the three nearest pairs and the sum of the weights. -/
inductive LeftB (X : Tape) : Nat → Nat → Nat → Int → Tape → Prop
  | wall : LeftB X 0 0 0 0 (pl 0 (pl 0 (pl 0 X)))
  | push {w a b c : Nat} {v : Int} {s : Tape} : LeftB X a b c v s → gram w a b c = true → w < 20 →
      LeftB X w a b (v + wl w a) (pl (w % 4) s)

theorem LeftB.lt {X : Tape} {a b c : Nat} {v : Int} {s : Tape} (h : LeftB X a b c v s) : a < 20 ∧ b < 20 ∧ c < 20 := by
  induction h with
  | wall => decide
  | push _ _ hw ih => exact ⟨hw, ih.1, ih.2.1⟩

theorem LeftB.pop {X : Tape} {a b c : Nat} {v : Int} {s : Tape} (h : LeftB X a b c v s) :
    ∃ l, s = pl (a % 4) l ∧ ((∃ d v', gram a b c d = true ∧ LeftB X b c d v' l ∧ v = v' + wl a b) ∨
      (a = 0 ∧ v = 0 ∧ l = pl 0 (pl 0 X))) := by
  cases h with
  | wall => exact ⟨_, rfl, .inr ⟨rfl, rfl, rfl⟩⟩
  | push h ht _ => exact ⟨_, rfl, .inl ⟨_, _, ht, h, rfl⟩⟩

theorem LeftB.three {X : Tape} {a b c : Nat} {v : Int} {s : Tape} (h : LeftB X a b c v s) :
    ∃ l, s = pl (a % 4) (pl (b % 4) (pl (c % 4) l)) := by
  induction h with
  | wall => exact ⟨_, rfl⟩
  | push _ _ _ ih => obtain ⟨l, rfl⟩ := ih; exact ⟨_, rfl⟩

/-- The left side of a run in state C: `2 2 ... 2 3 2 x 1` with `x` = 1 or 3, nearest pair first. -/
def BeforeC (x : Nat) (Y : Tape) : Tape := pl 3 (pl 2 (pl x (pl 1 Y)))
def OkC (l : Tape) : Prop := ∃ n x Y, (x = 1 ∨ x = 3) ∧ l = rep n [true, false] (BeforeC x Y)

theorem inC_ok : (grams.all fun t => t.all fun t => !inC (t % 24) (t / 24 % 24) (t / 576 % 24) ||
    if t % 24 % 4 == 3 then (t / 576 % 24 % 4 == 1 || t / 576 % 24 % 4 == 3) && t / 13824 % 4 == 1
    else inC (t / 24 % 24) (t / 576 % 24) (t / 13824)) = true := by decide +kernel

theorem inC_of_gram {a b c d : Nat} (h : gram a b c d = true) : (!inC ((a + 24 * (b + 24 * (c + 24 * d))) % 24)
    ((a + 24 * (b + 24 * (c + 24 * d))) / 24 % 24) ((a + 24 * (b + 24 * (c + 24 * d))) / 576 % 24) ||
    if (a + 24 * (b + 24 * (c + 24 * d))) % 24 % 4 == 3 then ((a + 24 * (b + 24 * (c + 24 * d))) / 576 % 24 % 4 == 1 ||
      (a + 24 * (b + 24 * (c + 24 * d))) / 576 % 24 % 4 == 3) && (a + 24 * (b + 24 * (c + 24 * d))) / 13824 % 4 == 1
    else inC ((a + 24 * (b + 24 * (c + 24 * d))) / 24 % 24) ((a + 24 * (b + 24 * (c + 24 * d))) / 576 % 24)
      ((a + 24 * (b + 24 * (c + 24 * d))) / 13824)) = true := by
  unfold gram at h
  rw [List.getD_eq_getElem?_getD] at h
  have h2 := List.contains_iff_mem.mp h
  cases hb : grams[(a + 24 * (b + 24 * c)) % 16]? with
  | none => rw [hb] at h2; cases h2
  | some l =>
    rw [hb] at h2
    exact List.all_eq_true.mp (List.all_eq_true.mp inC_ok l (List.mem_of_getElem? hb)) _ h2

theorem okC_of_left {X : Tape} {a b c : Nat} {v : Int} {s : Tape} (h : LeftB X a b c v s) (hC : inC a b c = true) : OkC s := by
  induction h with
  | wall => cases hC
  | @push w a b c v s h ht hw ih =>
    have hl := h.lt
    have h1 := inC_of_gram ht
    rw [show (w + 24 * (a + 24 * (b + 24 * c))) % 24 = w by omega, show (w + 24 * (a + 24 * (b + 24 * c))) / 24 % 24 = a by omega,
      show (w + 24 * (a + 24 * (b + 24 * c))) / 576 % 24 = b by omega,
      show (w + 24 * (a + 24 * (b + 24 * c))) / 13824 = c by omega, hC] at h1
    unfold inC at hC
    by_cases hw3 : w % 4 = 3
    · simp [hw3] at h1 hC
      obtain ⟨s', rfl⟩ := h.three
      refine ⟨0, b % 4, s', h1.1, ?_⟩
      rw [hw3, hC, h1.2]; rfl
    · simp [hw3] at h1 hC
      obtain ⟨n, x, Y, hx, rfl⟩ := ih h1
      refine ⟨n + 1, x, Y, hx, ?_⟩
      rw [hC.1]; rfl

/-- The right side when `T` pairs of `R` have been touched: the three nearest pairs, whether there is a `01` behind them, and the sum of
the weights. -/
inductive RightB (R : Tape) (T : Nat) : Nat → Nat → Nat → Bool → Int → Tape → Prop
  | fresh {x y z : Nat} : x = 20 ∨ x = 21 → y = 20 ∨ y = 21 → z = 20 ∨ z = 21 →
      (∃ t, from2 R T = pr (x % 4) (pr (y % 4) (pr (z % 4) t))) → RightB R T x y z false 0 (from2 R T)
  | push {x y z n : Nat} {f : Bool} {v : Int} {t : Tape} : RightB R T x y z f v t → n < 20 →
      follows n x y (f || z % 4 == 2) z f = true → RightB R T n x y (f || z % 4 == 2) (v + wr n x) (pr (n % 4) t)

theorem RightB.lt {R : Tape} {T x y z : Nat} {f : Bool} {v : Int} {t : Tape} (h : RightB R T x y z f v t) :
    x < 24 ∧ y < 24 ∧ z < 24 ∧ v ≤ 0 := by
  induction h with
  | fresh hx hy hz _ => omega
  | @push x y z n f v t _ hn _ ih =>
    have := wr_nonpos n x
    omega

theorem fresh_pair {R : Tape} (hR : ∀ i, R (2 * i + 1) = false) (T : Nat) :
    ∃ p, (p = 20 ∨ p = 21) ∧ from2 R T = pr (p % 4) (from2 R (T + 1)) ∧ (p = 20 ↔ R (2 * T) = false) := by
  obtain ⟨p, hp, e⟩ := from2_pair hR T
  have h0 : R (2 * T) = cl (p % 4) := (congrArg R (Nat.zero_add _)).symm.trans (congrFun e 0)
  rcases hp with rfl | rfl
  · exact ⟨20, .inl rfl, e, by rw [h0]; decide⟩
  · exact ⟨21, .inr rfl, e, by rw [h0]; decide⟩

theorem fresh_ok : ([20, 21].all fun x => [20, 21].all fun y => [20, 21].all fun z => (look false .D 0 0 0 x y z false).isSome &&
    [20, 21].all fun m => follows x y z false m false) = true := by decide +kernel

theorem fresh_spec {x y z m : Nat} (hx : x = 20 ∨ x = 21) (hy : y = 20 ∨ y = 21) (hz : z = 20 ∨ z = 21) (hm : m = 20 ∨ m = 21) :
    (∃ h, look false .D 0 0 0 x y z false = some h) ∧ follows x y z false m false = true := by
  have mem : ∀ {p : Nat}, p = 20 ∨ p = 21 → p ∈ [20, 21] := by
    rintro p (rfl | rfl) <;> decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp fresh_ok x (mem hx)) y (mem hy)) z (mem hz)
  rw [Bool.and_eq_true] at h
  exact ⟨Option.isSome_iff_exists.mp h.1, List.all_eq_true.mp h.2 m (mem hm)⟩

theorem fresh_key {p p' : Nat} {s s' : Tape} (h1 : p = 20 ∨ p = 21) (h2 : p' = 20 ∨ p' = 21) (e : pr (p % 4) s = pr (p' % 4) s') :
    p = p' ∧ s = s' := by
  refine ⟨?_, funext fun i => congrFun e (i + 2)⟩
  have h0 := congrFun e 0
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | rfl | cases h0

/-! ### The invariant -/

/-- One of the listed cases, `T` pairs of `R` touched, `K` paid. -/
inductive InvB (X R : Tape) (n : Int) (T : Nat) (K : Int) : Config → Prop
  | right {q : St} {a b c x y z h : Nat} {f : Bool} {v u : Int} {l r : Tape} : LeftB X a b c v l → RightB R T x y z f u r →
      look false q a b c x y z f = some h → n ≤ v + u + h + K → InvB X R n T K (atL q l r)
  | left {q : St} {a b c x y z h : Nat} {f : Bool} {v u : Int} {l r : Tape} : LeftB X a b c v (pl (a % 4) l) → RightB R T x y z f u r →
      look true q a b c x y z f = some h → n ≤ v + u + h + K → InvB X R n T K (atR q (a % 4) l r)

/-- The same with the head at the first untouched pair. -/
inductive InvF (X R : Tape) (n : Int) (T : Nat) (K : Int) : Config → Prop
  | mk {q : St} {a b c x y z h : Nat} {v : Int} {l : Tape} : LeftB X a b c v l → x = 20 ∨ x = 21 → y = 20 ∨ y = 21 → z = 20 ∨ z = 21 →
      (∃ t, from2 R T = pr (x % 4) (pr (y % 4) (pr (z % 4) t))) → look false q a b c x y z false = some h → n ≤ v + h + K →
      InvF X R n T K (atL q l (from2 R T))

theorem InvF.inv {X R : Tape} {n K : Int} {T : Nat} {c : Config} (h : InvF X R n T K c) : InvB X R n T K c := by
  cases h with
  | mk hl hx hy hz e hh hn => exact .right hl (.fresh hx hy hz e) hh (by omega)

theorem keepLabel_spec {x p : Nat} (hx : x < 24) (hp : p < 4) : keepLabel x p < 20 ∧ keepLabel x p % 4 = p := by
  unfold keepLabel
  split
  · omega
  · rename_i h
    have : x / 4 ≠ 5 := by simpa using h
    omega

/-- A step at the first untouched pair. -/
theorem fresh_step {X R : Tape} (hR : ∀ i, R (2 * i + 1) = false) {n K : Int} {T : Nat} {c : Config} (h : InvF X R n T K c) :
    c.r = from2 R T ∧ ∃ m c', 0 < m ∧ steps m c = some c' ∧ ((R (2 * T) = false ∧ InvB X R n (T + 1) (K + 14) c') ∨
      (R (2 * T) = true ∧ (c.st ≠ .C ∧ c.st ≠ .D ∧ InvB X R n (T + 1) K c' ∨ InvF X R n (T + 1) (K + 9) c' ∧
        (c.st = .D ∧ c' = ⟨pl 0 c.l, from2 R (T + 1), .D⟩ ∨ c.st = .C ∧ OkC c.l ∧ c' = ⟨pl 2 c.l, from2 R (T + 1), .C⟩)))) := by
  cases h with
  | @mk q a b c x y z h v l hl hx hy hz e hh hn =>
    refine ⟨rfl, ?_⟩
    obtain ⟨t, e⟩ := e
    obtain ⟨x', hx', e1, i1⟩ := fresh_pair hR T
    obtain ⟨y', hy', e2, _⟩ := fresh_pair hR (T + 1)
    obtain ⟨z', hz', e3, _⟩ := fresh_pair hR (T + 2)
    obtain ⟨m, hm, e4, _⟩ := fresh_pair hR (T + 3)
    obtain ⟨rfl, a1⟩ := fresh_key hx' hx (e1.symm.trans e)
    obtain ⟨rfl, a2⟩ := fresh_key hy' hy (e2.symm.trans a1)
    obtain ⟨rfl, _⟩ := fresh_key hz' hz (e3.symm.trans a2)
    have hf := (fresh_spec hx hy hz hm).2
    have hr' : RightB R (T + 1) y' z' m false 0 (from2 R (T + 1)) := .fresh hy hz hm ⟨_, e2.trans (by rw [e3, e4])⟩
    have hlt := hl.lt
    have hg := okL_of_look hh (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hf
    unfold okL at hg
    rw [Bool.and_eq_true, wr_fresh _ hx] at hg
    obtain ⟨hC, hg⟩ := hg
    have hone : R (2 * T) ≠ false → R (2 * T) = true := by cases R (2 * T) <;> simp
    have hm2 : (false || m % 4 == 2) = false := by rcases hm with rfl | rfl <;> rfl
    rw [hm2] at hg
    show ∃ s c', 0 < s ∧ steps s (atL q l (from2 R T)) = some c' ∧ _
    rw [e1]
    split at hg
    · rename_i q' w hq
      rw [Bool.and_eq_true] at hg
      obtain ⟨k, hk, hk'⟩ := high_some hg.2
      obtain ⟨lt, md⟩ := leftLabel_spec (t := a) (fromL_lt hq)
      obtain ⟨s, hs, hs'⟩ := fromL_right hq l (from2 R (T + 1))
      have hl' := LeftB.push hl hg.1 lt
      rw [md] at hl'
      refine ⟨s, _, hs, hs', ?_⟩
      rcases hx with rfl | rfl
      · exact .inl ⟨i1.mp rfl, .right hl' hr' hk (by simp only [cost] at hk'; simp at hk'; omega)⟩
      · refine .inr ⟨hone fun h => absurd (i1.mpr h) (by decide), ?_⟩
        cases q
        case C =>
          cases hq
          refine .inr ⟨.mk hl' hy hz hm ⟨_, e2.trans (by rw [e3, e4])⟩ hk (by simp [cost] at hk'; omega), .inr ⟨rfl, ?_, rfl⟩⟩
          exact okC_of_left hl (by simpa [St.num] using hC)
        case D =>
          cases hq
          exact .inr ⟨.mk hl' hy hz hm ⟨_, e2.trans (by rw [e3, e4])⟩ hk (by simp [cost] at hk'; omega), .inl ⟨rfl, rfl⟩⟩
        all_goals exact .inl ⟨by simp [atL], by simp [atL], .right hl' hr' hk (by simp [cost] at hk'; omega)⟩
    · rename_i q' w hq
      rw [Bool.and_eq_true] at hg
      obtain ⟨k, hk, hk'⟩ := high_some hg.2
      obtain ⟨lt, md⟩ := keepLabel_spec (x := x') (by omega) (fromL_lt hq)
      obtain ⟨l', rfl, _⟩ := hl.pop
      obtain ⟨s, hs, hs'⟩ := fromL_left hq (a % 4) l' (from2 R (T + 1))
      have hr2 := RightB.push hr' lt (by rw [hm2]; exact hg.1)
      rw [md, hm2] at hr2
      refine ⟨s, _, hs, hs', ?_⟩
      rcases hx with rfl | rfl
      · exact .inl ⟨i1.mp rfl, .left hl hr2 hk (by simp [cost] at hk'; omega)⟩
      · refine .inr ⟨hone fun h => absurd (i1.mpr h) (by decide), .inl ?_⟩
        cases q
        case C => cases hq
        case D => cases hq
        all_goals exact ⟨by simp [atL], by simp [atL], .left hl hr2 hk (by simp [cost] at hk'; omega)⟩
    · cases hg

/-- A step anywhere else, or the gap is used up. -/
theorem inv_step {X R : Tape} {n K : Int} {T : Nat} {c : Config} (h : InvB X R n T K c) :
    n ≤ 31 + K ∨ InvF X R n T K c ∨ ∃ m c', 0 < m ∧ steps m c = some c' ∧ InvB X R n T K c' := by
  cases h with
  | @right q a b c x y z h f v u l r hl hr e hn =>
    right
    have hlt := hl.lt
    have hrt := hr.lt
    cases hr with
    | fresh hx hy hz ht => exact .inl (.mk hl hx hy hz ht e (by omega))
    | @push x' y' z' n' f' v' t' hr' hn' hf =>
      right
      have hrt' := hr'.lt
      have hg := okL_of_look e (by omega) (by omega) (by omega) hrt.1 hrt.2.1 hrt.2.2.1 hrt'.2.2.1 hf
      unfold okL at hg
      rw [Bool.and_eq_true, show cost q x = 0 by
        unfold cost
        rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]] at hg
      replace hg := hg.2
      split at hg
      · rename_i q' w hq
        rw [Bool.and_eq_true] at hg
        obtain ⟨k, hk, hk'⟩ := high_some hg.2
        obtain ⟨lt, md⟩ := leftLabel_spec (t := a) (fromL_lt hq)
        obtain ⟨s, hs, hs'⟩ := fromL_right hq l t'
        have hl' := LeftB.push hl hg.1 lt
        rw [md] at hl'
        exact ⟨s, _, hs, hs', .right hl' hr' hk (by omega)⟩
      · rename_i q' w hq
        rw [Bool.and_eq_true] at hg
        obtain ⟨k, hk, hk'⟩ := high_some hg.2
        obtain ⟨lt, md⟩ := keepLabel_spec (x := x) (by omega) (fromL_lt hq)
        obtain ⟨l', rfl, _⟩ := hl.pop
        obtain ⟨s, hs, hs'⟩ := fromL_left hq (a % 4) l' t'
        have hr2 := RightB.push hr' lt hg.1
        rw [md] at hr2
        exact ⟨s, _, hs, hs', .left hl hr2 hk (by omega)⟩
      · cases hg
  | @left q a b c x y z h f v u l r hl hr e hn =>
    have hlt := hl.lt
    have hrt := hr.lt
    obtain ⟨l', el, hU⟩ := hl.pop
    cases pl_inj el
    rcases hU with ⟨d, v', ht, hl', rfl⟩ | ⟨rfl, rfl, rfl⟩
    · right; right
      have hg := okR_of_look e (by omega) (by omega) (by omega) hrt.1 hrt.2.1 hrt.2.2.1 ht
      unfold okR at hg
      split at hg
      · rename_i q' w hq
        rw [Bool.and_eq_true] at hg
        obtain ⟨k, hk, hk'⟩ := high_some hg.2
        obtain ⟨lt, md⟩ := leftLabel_spec (t := b) (fromR_lt hq)
        obtain ⟨s, hs, hs'⟩ := fromR_right hq l r
        have hl2 := LeftB.push hl' hg.1 lt
        rw [md] at hl2
        exact ⟨s, _, hs, hs', .right hl2 hr hk (by omega)⟩
      · rename_i q' w hq
        rw [Bool.and_eq_true] at hg
        obtain ⟨k, hk, hk'⟩ := high_some hg.2
        obtain ⟨lt, md⟩ := rightLabel_spec (s := a) hlt.1 (fromR_lt hq)
        obtain ⟨l2, rfl, _⟩ := hl'.pop
        obtain ⟨s, hs, hs'⟩ := fromR_left hq (b % 4) l2 r
        have hr2 := RightB.push hr lt hg.1
        rw [md] at hr2
        exact ⟨s, _, hs, hs', .left hl' hr2 hk (by omega)⟩
      · cases hg
    · left
      have := (look_good e).1
      omega

/-! ### Runs over whole blocks -/

/-- The number of pairs `00` among the first `t` pairs of `R`. -/
def zeros (R : Tape) : Nat → Nat
  | 0 => 0
  | t + 1 => zeros R t + if R (2 * t) then 0 else 1

theorem from2_from2 (R : Tape) (a b : Nat) : from2 (from2 R a) b = from2 R (a + b) :=
  funext fun i => congrArg R (by omega)

theorem zeros_add (R : Tape) (a b : Nat) : zeros R (a + b) = zeros R a + zeros (from2 R a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show zeros R (a + b) + (if R (2 * (a + b)) then 0 else 1) = _ + (zeros (from2 R a) b + if from2 R a (2 * b) then 0 else 1)
    rw [ih, show from2 R a (2 * b) = R (2 * (a + b)) from congrArg R (by omega)]
    omega

theorem zeros_pr (S : Tape) (t : Nat) : zeros (pr 0 S) (t + 1) = 1 + zeros S t := by
  rw [Nat.add_comm t 1, zeros_add]; rfl

theorem even_from2 {R : Tape} (hR : ∀ i, R (2 * i + 1) = false) (T : Nat) : ∀ i, from2 R T (2 * i + 1) = false := fun i =>
  (congrArg R (by omega)).trans (hR (i + T))

/-- A stretch of pairs `10` in front of the rest. -/
theorem ones_rep {R : Tape} (hR : ∀ i, R (2 * i + 1) = false) {T : Nat} : ∀ {n : Nat}, (∀ i, i < n → R (2 * (T + i)) = true) →
    from2 R T = rep n [true, false] (from2 R (T + n)) ∧ zeros (from2 R T) n = 0 := by
  intro n
  induction n generalizing T with
  | zero => exact fun _ => ⟨rfl, rfl⟩
  | succ n ih =>
    intro h
    obtain ⟨p, hp, e, i⟩ := fresh_pair hR T
    have h0 : R (2 * T) = true := h 0 (Nat.succ_pos _)
    have hp1 : p = 21 := by
      rcases hp with rfl | rfl
      · rw [i.mp rfl] at h0; cases h0
      · rfl
    subst hp1
    have h1 := @ih (T + 1) fun i hi => by rw [show T + 1 + i = T + (i + 1) by omega]; exact h (i + 1) (by omega)
    refine ⟨?_, ?_⟩
    · rw [e, h1.1, show T + 1 + n = T + (n + 1) by omega]; rfl
    · rw [Nat.add_comm n 1, zeros_add, from2_from2, h1.2]
      show 0 + (if from2 R T (2 * 0) then 0 else 1) + 0 = 0
      rw [show from2 R T (2 * 0) = R (2 * T) from congrArg R (by omega), h0]; rfl

/-- The first pair `00`, if there is one. -/
theorem first_zero (R : Tape) (T : Nat) : (∀ i, R (2 * (T + i)) = true) ∨
    ∃ n, (∀ i, i < n → R (2 * (T + i)) = true) ∧ R (2 * (T + n)) = false := by
  by_cases h : ∀ i, R (2 * (T + i)) = true
  · exact .inl h
  · right
    have key : ∀ N, (∀ i, i < N → R (2 * (T + i)) = true) ∨ ∃ n, (∀ i, i < n → R (2 * (T + i)) = true) ∧ R (2 * (T + n)) = false := by
      intro N
      induction N with
      | zero => exact .inl fun _ h => absurd h (Nat.not_lt_zero _)
      | succ N ih =>
        rcases ih with ih | ih
        · cases e : R (2 * (T + N)) with
          | false => exact .inr ⟨N, ih, e⟩
          | true =>
            refine .inl fun i hi => ?_
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
            · exact ih i h
            · exact e
        · exact .inr ih
    refine Classical.byContradiction fun hn => h fun i => ?_
    rcases key (i + 1) with h1 | h1
    · exact h1 i (Nat.lt_succ_self i)
    · exact absurd h1 hn

theorem run_right_d (n : Nat) (L S : Tape) :
    steps (n * 2) ⟨L, rep n [true, false] S, .D⟩ = some ⟨rep n [false, false] L, S, .D⟩ :=
  cross_r H70977.trans (u := []) (fun _ _ => rfl) n L S

/-- A run in state C or D that never ends does not halt. -/
theorem no_end {q : St} (hq : q = .C ∨ q = .D) {R L : Tape} (hR : ∀ i, R (2 * i + 1) = false) (h : ∀ i, R (2 * (0 + i)) = true) :
    ¬ Halts trans ⟨L, R, q⟩ := by
  refine not_halts_of_unbounded fun n => ?_
  have e := (ones_rep hR (T := 0) (n := n) fun i _ => h i).1
  have e' : R = rep n [true, false] (from2 R (0 + n)) := e
  rcases hq with rfl | rfl
  · exact ⟨n * 2, _, by omega, by rw [e']; exact c_right n L _⟩
  · exact ⟨n * 2, _, by omega, by rw [e']; exact run_right_d n L _⟩

/-- `S'` is what is left of `S` after at least one of its pairs `00`; a new pair `00` may stand in front. -/
def After (S S' : Tape) : Prop := ∃ t, 1 ≤ zeros S t ∧ (S' = from2 S t ∨ S' = pr 0 (from2 S t))

theorem even_pr0 {S : Tape} (h : ∀ i, S (2 * i + 1) = false) : ∀ i, pr 0 S (2 * i + 1) = false := even_pair false h

theorem After.even {S S' : Tape} (hS : ∀ i, S (2 * i + 1) = false) (h : After S S') : ∀ i, S' (2 * i + 1) = false := by
  obtain ⟨t, _, rfl | rfl⟩ := h
  · exact even_from2 hS t
  · exact even_pr0 (even_from2 hS t)

theorem After.trans {S S' S'' : Tape} (h : After S S') (h' : After S' S'') : After S S'' := by
  obtain ⟨t, ht, rfl | rfl⟩ := h
  · obtain ⟨t', ht', h'⟩ := h'
    refine ⟨t + t', by rw [zeros_add]; omega, ?_⟩
    rwa [from2_from2] at h'
  · obtain ⟨t', ht', h'⟩ := h'
    cases t' with
    | zero => cases ht'
    | succ u =>
      have e : from2 (pr 0 (from2 S t)) (u + 1) = from2 S (t + u) := by
        rw [Nat.add_comm u 1, ← from2_from2, ← from2_from2]; rfl
      rw [e] at h'
      exact ⟨t + u, by rw [zeros_add]; omega, h'⟩

/-- State A runs back to the left over the pairs `01` and turns them into `10`. -/
theorem back_a (n : Nat) (L S : Tape) :
    steps (n * 2) (atR .A 2 (rep n [true, false] L) S) = some (atR .A 2 L (rep n [true, false] S)) := by
  have e : ∀ n (L : Tape), cons false (rep n [true, false] L) = rep n [false, true] (cons false L) := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun L => congrArg (fun t => cons false (cons true t)) (ih L)
  have h := cross_l H70977.trans (s := 2) (q := .A) (u := [true]) (w := [false, true]) (v := [true, false]) (fun _ _ => rfl) n (cons false L) S
  rw [← e] at h
  exact h

/-- State C reads the pair `00` behind a block and the pair after it, and runs back over the block. -/
theorem turn_c {S : Tape} (hS : ∀ i, S (2 * i + 1) = false) {t : Nat} (h0 : S (2 * t) = false) (n : Nat) (L : Tape) :
    ∃ j S', After S S' ∧ Reach ⟨rep n [true, false] L, from2 S t, .C⟩ (atR .A 2 L (rep (n + j) [true, false] S')) := by
  obtain ⟨p, hp, e1, i1⟩ := fresh_pair hS t
  obtain ⟨p', hp', e2, i2⟩ := fresh_pair hS (t + 1)
  have hp0 := i1.mpr h0
  subst hp0
  have hz : 1 ≤ zeros S (t + 2) := by
    show 1 ≤ zeros S t + (if S (2 * t) then 0 else 1) + _
    rw [h0]; simp; omega
  rcases hp' with rfl | rfl
  · refine ⟨1, from2 S (t + 2), ⟨t + 2, hz, .inl rfl⟩, 3 + n * 2, ?_⟩
    rw [e1, e2, rep_add]
    exact steps_seq H70977.trans (rfl : steps 3 _ = some (atR .A 2 (rep n [true, false] L) (pr 1 (from2 S (t + 2))))) (back_a n L _)
  · refine ⟨0, pr 0 (from2 S (t + 2)), ⟨t + 2, hz, .inr rfl⟩, 3 + n * 2, ?_⟩
    rw [e1, e2]
    exact steps_seq H70977.trans (rfl : steps 3 _ = some (atR .A 2 (rep n [true, false] L) (pr 0 (from2 S (t + 2))))) (back_a n L _)

/-- What a run in state C leads to: a run in state D over at least as many pairs. -/
def LeadsToGap (n : Nat) (S : Tape) (c : Config) : Prop :=
  ∃ k X' S', n ≤ k ∧ After S S' ∧ Reach c ⟨rep k [false, false] X', S', .D⟩

theorem to_end_c {S : Tape} (hS : ∀ i, S (2 * i + 1) = false) {n : Nat} {L : Tape}
    (h : Halts trans ⟨rep n [true, false] L, S, .C⟩) :
    ∃ j S', After S S' ∧ Reach ⟨rep n [true, false] L, S, .C⟩ (atR .A 2 L (rep (n + j) [true, false] S')) := by
  rcases first_zero S 0 with h1 | ⟨m, h1, h2⟩
  · exact absurd h (no_end (.inl rfl) hS h1)
  · rw [Nat.zero_add] at h2
    obtain ⟨j, S', ha, hr⟩ := turn_c hS h2 (m + n) L
    refine ⟨m + j, S', ha, Reach.trans ⟨m * 2, ?_⟩ (by rw [show n + (m + j) = m + n + j by omega]; exact hr)⟩
    have e : S = rep m [true, false] (from2 S (0 + m)) := (ones_rep hS h1).1
    have := c_right m (rep n [true, false] L) (from2 S (0 + m))
    rw [← e, ← rep_add, Nat.zero_add] at this
    exact this

theorem run_c3 {S : Tape} (hS : ∀ i, S (2 * i + 1) = false) {n : Nat} {Y : Tape}
    (h : Halts trans ⟨rep n [true, false] (BeforeC 3 Y), S, .C⟩) : LeadsToGap n S ⟨rep n [true, false] (BeforeC 3 Y), S, .C⟩ := by
  obtain ⟨j, S', ha, hr⟩ := to_end_c hS h
  refine ⟨n + j + 1, pl 1 (pl 3 (pl 1 (pl 3 Y))), S', by omega, ha, hr.trans ⟨25 + (n + j + 1) * 2, ?_⟩⟩
  exact steps_seq H70977.trans
    (rfl : steps 25 _ = some ⟨pl 1 (pl 3 (pl 1 (pl 3 Y))), pr 1 (rep (n + j) [true, false] S'), .D⟩) (run_right_d (n + j + 1) _ S')

theorem run_c1 {S : Tape} (hS : ∀ i, S (2 * i + 1) = false) {n : Nat} {Y : Tape}
    (h : Halts trans ⟨rep n [true, false] (BeforeC 1 Y), S, .C⟩) : LeadsToGap n S ⟨rep n [true, false] (BeforeC 1 Y), S, .C⟩ := by
  obtain ⟨j, S', ha, hr⟩ := to_end_c hS h
  have h2 : Reach ⟨rep n [true, false] (BeforeC 1 Y), S, .C⟩ ⟨rep (n + j + 1) [true, false] (BeforeC 3 Y), S', .C⟩ :=
    hr.trans ⟨11 + (n + j + 1) * 2, steps_seq H70977.trans
      (rfl : steps 11 _ = some ⟨BeforeC 3 Y, pr 1 (rep (n + j) [true, false] S'), .C⟩) (c_right (n + j + 1) _ S')⟩
  obtain ⟨m, hm⟩ := h2
  obtain ⟨k, X', S'', hk, ha', hr'⟩ := run_c3 (ha.even hS) ((halts_iff_of_steps trans hm).mp h)
  exact ⟨k, X', S'', by omega, ha.trans ha', Reach.trans ⟨m, hm⟩ hr'⟩

theorem run_c {S L : Tape} (hS : ∀ i, S (2 * i + 1) = false) {n : Nat} (hL : OkC L)
    (h : Halts trans ⟨rep n [true, false] L, S, .C⟩) : LeadsToGap n S ⟨rep n [true, false] L, S, .C⟩ := by
  obtain ⟨k, x, Y, hx, rfl⟩ := hL
  rw [← rep_add] at h ⊢
  rcases hx with rfl | rfl
  · obtain ⟨k', X', S', h1, h2⟩ := run_c1 hS h
    exact ⟨k', X', S', by omega, h2⟩
  · obtain ⟨k', X', S', h1, h2⟩ := run_c3 hS h
    exact ⟨k', X', S', by omega, h2⟩

/-! ### The induction -/

/-- The head stands at an untouched pair of `R` with at least `m` pairs `00` of `R` behind it. -/
def Passed (R : Tape) (s : Config) (m : Nat) : Prop := ∃ t c, Reach s c ∧ c.r = from2 R t ∧ m ≤ zeros R t

/-- The head has just run over `j` pairs in state D or C and stands at an untouched pair. -/
def Run (R : Tape) (T j : Nat) (Y : Tape) (c : Config) : Prop :=
  c = ⟨rep j [false, false] Y, from2 R T, .D⟩ ∨ (c = ⟨rep j [true, false] Y, from2 R T, .C⟩ ∧ OkC Y)

/-- A long run: at least `6 * 10 ^ k - 2` pairs, with `k` more pairs `00` to be passed. -/
def LongRun (R : Tape) (m : Nat) (c : Config) : Prop :=
  ∃ T k j Y, 1 ≤ zeros R T ∧ m = zeros R T + k ∧ 6 * 10 ^ k ≤ j + 2 ∧ Run R T j Y c

/-- What the head does until something decisive happens: the costs `K` stay small as long as all runs are short. -/
inductive Quiet (X R : Tape) (n : Int) (m : Nat) (c : Config) : Prop
  | start : InvF X R n 0 0 c → Quiet X R n m c
  | wait {T k : Nat} {K : Int} : InvB X R n T K c → 1 ≤ zeros R T → m = zeros R T + k →
      K + 60 * 10 ^ k + 4 * zeros R T ≤ 6 * 10 ^ m + 18 → Quiet X R n m c
  | run {T k j : Nat} {K : Int} {Y : Tape} : InvF X R n T K c → 1 ≤ zeros R T → m = zeros R T + k →
      K + 60 * 10 ^ k + 4 * zeros R T ≤ 6 * 10 ^ m + 18 + 9 * j → j + 2 < 6 * 10 ^ k → Run R T j Y c → Quiet X R n m c

theorem ten_succ (k : Nat) : (10 : Int) ^ (k + 1) = 10 * 10 ^ k := by rw [Int.pow_succ]; omega

theorem ten_pos (k : Nat) : (1 : Int) ≤ 10 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [ten_succ]; omega

theorem zeros_succ_false {R : Tape} {T : Nat} (h : R (2 * T) = false) : zeros R (T + 1) = zeros R T + 1 := by
  show zeros R T + (if R (2 * T) then 0 else 1) = _
  rw [h]; rfl

theorem zeros_succ_true {R : Tape} {T : Nat} (h : R (2 * T) = true) : zeros R (T + 1) = zeros R T := by
  show zeros R T + (if R (2 * T) then 0 else 1) = _
  rw [h]; rfl

/-- One step at the first untouched pair, with a run of `j` pairs behind the head. -/
theorem front_step {X R : Tape} (hR : ∀ i, R (2 * i + 1) = false) {n K : Int} {m T k j : Nat} {s c : Config} (hs : Reach s c)
    (hF : InvF X R n T K c) (hT : 1 ≤ zeros R T) (hk : m = zeros R T + k)
    (hK : K + 60 * 10 ^ k + 4 * zeros R T ≤ 6 * 10 ^ m + 18 + 9 * j) (hj : j + 2 < 6 * 10 ^ k) (hY : j = 0 ∨ ∃ Y, Run R T j Y c) :
    Passed R s m ∨ ∃ l c', 0 < l ∧ steps l c = some c' ∧ (Quiet X R n m c' ∨ LongRun R m c') := by
  obtain ⟨hc, l, c', hl, hs', hcase⟩ := fresh_step hR hF
  cases k with
  | zero => exact .inl ⟨T, c, hs, hc, by omega⟩
  | succ k =>
    refine .inr ⟨l, c', hl, hs', ?_⟩
    have hj' : ((j : Int) + 2) < 6 * 10 ^ (k + 1) := by exact_mod_cast hj
    rcases hcase with ⟨hz, hi⟩ | ⟨hz, hi⟩
    · have z1 := zeros_succ_false hz
      rw [ten_succ] at hK hj'
      exact .inl (.wait (k := k) hi (by omega) (by omega) (by rw [z1]; push_cast; omega))
    · have z1 := zeros_succ_true hz
      rcases hi with ⟨nC, nD, hi⟩ | ⟨hi, hd⟩
      · have j0 : j = 0 := by
          rcases hY with h | ⟨Y, rfl | ⟨rfl, _⟩⟩
          · exact h
          · exact absurd rfl nD
          · exact absurd rfl nC
        subst j0
        exact .inl (.wait (k := k + 1) hi (by omega) (by omega) (by rw [z1]; simpa using hK))
      · have hrun : ∃ Y, Run R (T + 1) (j + 1) Y c' := by
          rcases hd with ⟨hq, rfl⟩ | ⟨hq, hC, rfl⟩
          · rcases hY with rfl | ⟨Y, rfl | ⟨rfl, _⟩⟩
            · exact ⟨c.l, .inl rfl⟩
            · exact ⟨Y, .inl rfl⟩
            · cases hq
          · rcases hY with rfl | ⟨Y, rfl | ⟨rfl, hO⟩⟩
            · exact ⟨c.l, .inr ⟨rfl, hC⟩⟩
            · cases hq
            · exact ⟨Y, .inr ⟨rfl, hO⟩⟩
        obtain ⟨Y, hrun⟩ := hrun
        by_cases hlong : j + 1 + 2 < 6 * 10 ^ (k + 1)
        · exact .inl (.run (k := k + 1) hi (by omega) (by omega) (by rw [z1]; push_cast; omega) hlong hrun)
        · exact .inr ⟨T + 1, k + 1, j + 1, Y, by omega, by omega, by omega, hrun⟩

theorem quiet_step {X R : Tape} (hR : ∀ i, R (2 * i + 1) = false) (h0 : R 0 = false) {n : Int} {m : Nat} (hm : 1 ≤ m)
    (hn : (6 * 10 ^ m : Int) ≤ n + 5) {s c : Config} (hs : Reach s c) (h : Quiet X R n m c) :
    Passed R s m ∨ ∃ l c', 0 < l ∧ steps l c = some c' ∧ (Quiet X R n m c' ∨ LongRun R m c') := by
  cases h with
  | start hF =>
    right
    obtain ⟨_, l, c', hl, hs', ⟨_, hi⟩ | ⟨hz, _⟩⟩ := fresh_step hR hF
    · refine ⟨l, c', hl, hs', .inl ?_⟩
      have z1 : zeros R 1 = 1 := zeros_succ_false (T := 0) h0
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      refine .wait (T := 1) (k := k) hi (by rw [z1]; exact Nat.le_refl _) (by rw [z1]) ?_
      rw [z1, Nat.add_comm 1 k, ten_succ]
      omega
    · rw [show R (2 * 0) = R 0 from rfl, h0] at hz; cases hz
  | @wait T k K hi hT hk hK =>
    have hp := ten_pos k
    rcases inv_step hi with hw | hF | ⟨l, c', hl, hs', hi'⟩
    · exfalso
      have : (1 : Int) ≤ zeros R T := by exact_mod_cast hT
      omega
    · have : (0 : Nat) + 2 < 6 * 10 ^ k := by have := Nat.pow_pos (n := k) (show 0 < 10 by decide); omega
      exact front_step hR hs hF hT hk (by simpa using hK) this (.inl rfl)
    · exact .inr ⟨l, c', hl, hs', .inl (.wait hi' hT hk hK)⟩
  | run hF hT hk hK hj hY => exact front_step hR hs hF hT hk hK hj (.inr ⟨_, hY⟩)

theorem quiet_run {X R : Tape} (hR : ∀ i, R (2 * i + 1) = false) (h0 : R 0 = false) {n : Int} {m : Nat} (hm : 1 ≤ m)
    (hn : (6 * 10 ^ m : Int) ≤ n + 5) {s : Config} (h : Quiet X R n m s) (hH : Halts trans s) :
    Passed R s m ∨ ∃ c, Reach s c ∧ LongRun R m c := by
  refine Classical.byContradiction fun hno => absurd hH (not_halts_of_unbounded fun N => ?_)
  suffices ∃ l c, N ≤ l ∧ steps l s = some c ∧ Quiet X R n m c from let ⟨l, c, h1, h2, _⟩ := this; ⟨l, c, h1, h2⟩
  induction N with
  | zero => exact ⟨0, s, Nat.le_refl _, rfl, h⟩
  | succ N ih =>
    obtain ⟨l, c, hl, hs, hq⟩ := ih
    rcases quiet_step hR h0 hm hn ⟨l, hs⟩ hq with hp | ⟨l', c', hl', hs', hq' | hq'⟩
    · exact absurd (.inl hp) hno
    · exact ⟨l + l', c', by omega, steps_seq H70977.trans hs hs', hq'⟩
    · exact absurd (.inr ⟨c', ⟨l + l', steps_seq H70977.trans hs hs'⟩, hq'⟩) hno

theorem gram_zero : gram 0 0 0 0 = true := by decide +kernel

theorem gapB (X : Tape) (G : Nat) : LeftB X 0 0 0 G (rep (G + 3) [false, false] X) := by
  induction G with
  | zero => exact .wall
  | succ G ih => exact .push ih gram_zero (by decide)

theorem startB (X : Tape) {R : Tape} (hR : ∀ i, R (2 * i + 1) = false) (G : Nat) :
    InvF X R G 0 0 ⟨rep (G + 3) [false, false] X, R, .D⟩ := by
  obtain ⟨x, hx, e1, _⟩ := fresh_pair hR 0
  obtain ⟨y, hy, e2, _⟩ := fresh_pair hR 1
  obtain ⟨z, hz, e3, _⟩ := fresh_pair hR 2
  obtain ⟨h, e⟩ := (fresh_spec hx hy hz (.inl rfl : 20 = 20 ∨ 20 = 21)).1
  exact .mk (gapB X G) hx hy hz ⟨_, e1.trans (by rw [e2, e3])⟩ e (by omega)

theorem Passed.later {R : Tape} {s s' : Config} {T a m : Nat} (hs : Reach s s') (hT : a ≤ zeros R T) (h : Passed (from2 R T) s' m) :
    Passed R s (a + m) := by
  obtain ⟨t, c, hr, hc, hz⟩ := h
  exact ⟨T + t, c, hs.trans hr, by rw [hc, from2_from2], by rw [zeros_add]; omega⟩

/-- **A return through a long gap needs many blocks.**  State D behind a gap of `G` pairs `00`, with `6 * 10 ^ m ≤ G + 2`, any tape `X`
before the gap, and only pairs `10` and `00` on the right side `R`.  If the machine halts from here, then at some time the head stands at an untouched
pair of `R`, and at least `m` pairs `00` of `R` are behind it. -/
theorem blocks_needed (m : Nat) : ∀ (X R : Tape) (G : Nat), (∀ i, R (2 * i + 1) = false) → 6 * 10 ^ m ≤ G + 2 →
    Halts trans ⟨rep G [false, false] X, R, .D⟩ → Passed R ⟨rep G [false, false] X, R, .D⟩ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro X R G hR hG hH
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, _, ⟨0, rfl⟩, rfl, Nat.zero_le _⟩
  rcases first_zero R 0 with h1 | ⟨a, h1, h2⟩
  · exact absurd hH (no_end (.inr rfl) hR h1)
  have e : R = rep a [true, false] (from2 R (0 + a)) := (ones_rep hR h1).1
  have hs : steps (a * 2) ⟨rep G [false, false] X, R, .D⟩ = some ⟨rep (a + G) [false, false] X, from2 R (0 + a), .D⟩ := by
    have := run_right_d a (rep G [false, false] X) (from2 R (0 + a))
    rwa [← e, ← rep_add] at this
  have hH' := (halts_iff_of_steps trans hs).mp hH
  suffices Passed (from2 R (0 + a)) ⟨rep (a + G) [false, false] X, from2 R (0 + a), .D⟩ m by
    have := Passed.later ⟨_, hs⟩ (Nat.zero_le _) this
    rwa [Nat.zero_add] at this
  have hS := even_from2 hR (0 + a)
  have hS0 : from2 R (0 + a) 0 = false := by rw [← h2]; exact congrArg R (by omega)
  generalize from2 R (0 + a) = S at hH' hS hS0
  have p := Nat.pow_pos (n := m) (show 0 < 10 by decide)
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le (show 3 ≤ a + G by omega)
  rw [Nat.add_comm 3 g] at hg
  rw [hg] at hH' ⊢
  have hn : (6 * 10 ^ m : Int) ≤ (g : Int) + 5 := by
    have : 6 * 10 ^ m ≤ g + 5 := by omega
    exact_mod_cast this
  rcases quiet_run hS hS0 hm hn (.start (startB X hS g)) hH' with h | ⟨c, hc, T, k, j, Y, hT, hk, hj, hrun⟩
  · exact h
  obtain ⟨l, hl⟩ := hc
  have hHc := (halts_iff_of_steps trans hl).mp hH'
  rw [hk]
  rcases hrun with rfl | ⟨rfl, hO⟩
  · exact Passed.later ⟨l, hl⟩ (Nat.le_refl _) (ih k (by omega) Y _ j (even_from2 hS T) hj hHc)
  · obtain ⟨k', X', S', hk', ha, hr⟩ := run_c (even_from2 hS T) hO hHc
    obtain ⟨l', hl'⟩ := hr
    have h3 := ih k (by omega) X' S' k' (ha.even (even_from2 hS T)) (by omega) ((halts_iff_of_steps trans hl').mp hHc)
    obtain ⟨t, ht, rfl | rfl⟩ := ha
    · have := Passed.later (R := from2 S T) ⟨l', hl'⟩ (Nat.zero_le _) h3
      rw [Nat.zero_add] at this
      exact Passed.later ⟨l, hl⟩ (Nat.le_refl _) this
    · obtain ⟨u, c, hu, hcr, hz⟩ := h3
      cases u with
      | zero =>
        refine Passed.later ⟨l, hl⟩ (Nat.le_refl _) ⟨0, _, ⟨0, rfl⟩, rfl, ?_⟩
        exact hz
      | succ u =>
        refine Passed.later ⟨l, hl⟩ (Nat.le_refl _) ⟨t + u, c, Reach.trans ⟨l', hl'⟩ hu, ?_, ?_⟩
        · rw [hcr, Nat.add_comm u 1, ← from2_from2, ← from2_from2]; rfl
        · rw [zeros_pr] at hz
          rw [zeros_add]
          omega

end H70977.Blocks
