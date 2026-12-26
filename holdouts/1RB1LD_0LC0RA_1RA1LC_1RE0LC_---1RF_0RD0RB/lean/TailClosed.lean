import TailSettle

/-! When the search ends, the claims it has followed are a set that no pass of the head leaves. -/

namespace H726.Tail

open TM

/-- The claim is true at some time from `T` on. -/
def PC.H (T : Nat) (x : PC) : Prop := Holds T x.M (runs x.a x.b x.c x.d) x.l

theorem succ_ok {T : Nat} {x : PC} (h : x.H T) : x.H (T + 1) ∨ ∃ o ∈ succ x, o.Ok (T + 1) := by
  unfold succ
  dsimp only
  split
  · rename_i h1
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h1
    exact step_ok h1.2 h1.1 h
  · exact Or.inr ⟨.fail, by simp, trivial⟩

/-- Some claim of `S` is true whenever the outcome is. -/
def Fol (S : PC → Prop) (o : Out) : Prop := ∃ x, S x ∧ ∀ T, o.Ok T → x.H T

theorem Fol.mono {S S' : PC → Prop} (h : ∀ x, S x → S' x) {o : Out} : Fol S o → Fol S' o :=
  fun ⟨x, h1, h2⟩ => ⟨x, h x h1, h2⟩

/-- A set of claims that no pass leaves. -/
def Closed (V : PC → Prop) : Prop := ∀ x, V x → ∀ o ∈ succ x, Fol V o

theorem Closed.forever {V : PC → Prop} (hV : Closed V) {T : Nat} {x : PC} (hx : V x) (h : x.H T) :
    ∀ k, ∃ y, V y ∧ y.H (T + k)
  | 0 => ⟨x, hx, h⟩
  | k + 1 => by
    obtain ⟨y, h1, h2⟩ := hV.forever hx h k
    rcases succ_ok h2 with h3 | ⟨o, h3, h4⟩
    · exact ⟨y, h1, h3⟩
    · obtain ⟨z, h5, h6⟩ := hV y h1 o h3
      exact ⟨z, h5, h6 _ h4⟩

/-! ### Weaker claims -/

theorem Holds.whole {T M M' l l' : Nat} {rs : List Nat} (h : Holds T M rs l) (hM : M' &&& M = M) (hl : l ≤ l') : Holds T M' rs l' := by
  obtain ⟨t, R, q, L, n, m, rest, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨t, R, q, L, n, m, rest, h1, h2, h3, h4, ?_, by omega⟩
  rw [← hM, Nat.testBit_and, Bool.and_eq_true] at h5
  exact h5.1

theorem Holds.first {T M M' l l' r : Nat} {rs rs' : List Nat} (h : Holds T M (rs ++ r :: rs') l) (hM : M'.testBit r = true) (hl : l ≤ l') :
    Holds T M' rs l' := by
  obtain ⟨t, R, q, L, n, m, rest, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨t, R, q, L, n, r, rs' ++ m :: rest, h1, h2, h3, by rw [← h4]; simp, hM, by omega⟩

theorem Holds.le {T M l r : Nat} {rs : List Nat} (h : Holds T M rs l) (hr : r ∈ rs) : r ≤ 21 := by
  obtain ⟨t, R, q, L, n, m, rest, h1, h2, h3, h4, h5, h6⟩ := h
  have : r ∈ R.reverse ++ 0 :: q :: L := by rw [← h4]; simp [hr]
  rcases List.mem_append.1 this with h | h
  · exact (limit h2).2 r (List.mem_append_left _ (by simpa using h))
  · exact (limit h2).1 r h

theorem testBit_bit {r : Nat} (h : r ≤ 21) : (bit r).testBit r = true := by
  rw [show bit r = 2 ^ r from (by decide : ∀ r < 22, bit r = 2 ^ r) r (by omega), Nat.testBit_two_pow]; simp

/-! ### The table -/

/-- All five arrays have the same size, and every claim in the table belongs to `S`. -/
structure Tab.In (t : Tab) (S : PC → Prop) : Prop where
  a : t.a.size = t.h.size
  b : t.b.size = t.h.size
  c : t.c.size = t.h.size
  d : t.d.size = t.h.size
  mem : ∀ i : Nat, t.h[i]! ≠ 0 → S (t.at i)

theorem get_set (a : Array Nat) (i v j : Nat) : (a.set! i v)[j]! = if i = j ∧ i < a.size then v else a[j]! := by
  simp only [Array.set!_eq_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h
    by_cases h2 : i < a.size
    · simp [h2]
    · simp [h2]
  · simp [h]

theorem set_in {t : Tab} {S S' : PC → Prop} (h : t.In S) (hS : ∀ x, S x → S' x) {i hd : Nat} {x : PC} (hx : S' x)
    (h1 : headM hd = x.M) (h2 : headL hd = x.l) : (t.set i hd x).In S' := by
  obtain ⟨th, ta, tb, tc, td⟩ := t
  obtain ⟨ha, hb, hc, hd', hm⟩ := h
  simp only at ha hb hc hd'
  refine ⟨by simp [Tab.set, ha], by simp [Tab.set, hb], by simp [Tab.set, hc], by simp [Tab.set, hd'], ?_⟩
  intro j hj
  simp only [Tab.set, Tab.at, get_set, ha, hb, hc, hd'] at hj ⊢
  by_cases hij : i = j ∧ i < th.size
  · simp only [ite_eq_left hij, h1, h2]; exact hx
  · rw [ite_eq_right hij] at hj
    simp only [ite_eq_right hij]
    exact hS _ (hm j hj)

theorem put_in {t : Tab} {S S' : PC → Prop} (h : t.In S) (hS : ∀ x, S x → S' x) {x : PC} (hx : S' x) (s : Bits) (k : UInt64) :
    (put t s x k).In S' := by
  unfold put
  dsimp only
  split
  · rename_i e
    split
    · exact set_in h hS hx e.1 e.2
    · exact set_in h hS hx e.1 e.2
  · exact ⟨h.a, h.b, h.c, h.d, fun i hi => hS _ (h.mem i hi)⟩

theorem probe_spec {t : Tab} {tag M l a b c d : Nat} : ∀ (k i : Nat), probe t tag M l a b c d k i = true →
    ∃ j : Nat, t.h[j]! ≠ 0 ∧ l ≤ headL t.h[j]! ∧ headM t.h[j]! &&& M = M ∧ t.a[j]! = a ∧ t.b[j]! = b ∧ t.c[j]! = c ∧ t.d[j]! = d
  | 0, _, h => by simp [probe] at h
  | k + 1, i, h => by
    simp only [probe] at h
    split at h
    · cases h
    · rename_i h0
      split at h
      · rename_i h1
        exact ⟨i, h0, h1.2⟩
      · exact probe_spec k (i + 1) h

theorem runs_next {w : Nat} (h : w ≠ 0) (x y z : Nat) : (runs w x y z).reverse = w % 32 :: (runs (w / 32) x y z).reverse := by
  have : runs w x y z = runs (w / 32) x y z ++ [w % 32] := by
    rw [← runs_acc]
    simp only [runs]
    rw [digits.eq_def w [], dite_eq_right h]
  rw [this]; simp

theorem runs_shift (x y z : Nat) : runs 0 x y z = runs x y z 0 := by simp only [runs, digits_zero]

theorem covered_spec {t : Tab} {S : PC → Prop} (ht : t.In S) {s : Bits} {M l : Nat} : ∀ (f w x y z a b c d : Nat) (h : UInt64),
    covered t s M l f w x y z a b c d h = true →
    ∃ v, S v ∧ ∀ T, Holds T M (runs a b c d ++ (runs w x y z).reverse) l → v.H T
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [covered] at h
  | f + 1, w, x, y, z, a, b, c, d, k, h => by
    rw [covered] at h
    split at h
    · rename_i hw
      subst hw
      split at h
      · rename_i h0
        obtain ⟨rfl, rfl, rfl⟩ := h0
        obtain ⟨j, h1, h2, h3, rfl, rfl, rfl, rfl⟩ := probe_spec _ _ h
        refine ⟨_, ht.mem j h1, fun T hT => ?_⟩
        rw [show runs 0 0 0 0 = [] by simp [runs, digits_zero], List.reverse_nil, List.append_nil] at hT
        exact hT.whole h3 h2
      · obtain ⟨v, h1, h2⟩ := covered_spec ht f _ _ _ _ _ _ _ _ _ h
        exact ⟨v, h1, by rw [runs_shift]; exact h2⟩
    · rename_i hw
      dsimp only at h
      rw [runs_next hw]
      split at h
      · rename_i h0
        obtain ⟨j, h1, h2, h3, rfl, rfl, rfl, rfl⟩ := probe_spec _ _ h0
        refine ⟨_, ht.mem j h1, fun T hT => hT.first ?_ h2⟩
        have := testBit_bit (hT.le (r := w % 32) (by simp))
        rw [← h3, Nat.testBit_and, Bool.and_eq_true] at this
        exact this.1
      · rcases push_cases a b c d (w % 32) (fun _ => false) (fun a b c d => covered t s M l f (w / 32) x y z a b c d (mix k (w % 32)))
          with e | ⟨a', b', c', d', e, e'⟩
        · rw [e] at h; cases h
        · rw [e] at h
          obtain ⟨v, h1, h2⟩ := covered_spec ht f _ _ _ _ _ _ _ _ _ h
          exact ⟨v, h1, by rw [e'] at h2; simpa using h2⟩

theorem cut_spec {M l : Nat} : ∀ (f want w x y z a b c d : Nat) (h : UInt64) (v : PC) (h' : UInt64),
    cut M l f want w x y z a b c d h = some (v, h') →
    ∀ T, Holds T M (runs a b c d ++ (runs w x y z).reverse) l → v.H T
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [cut] at h
  | f + 1, want, w, x, y, z, a, b, c, d, k, v, k', h => by
    rw [cut] at h
    split at h
    · rename_i hw
      subst hw
      split at h
      · rename_i h0
        obtain ⟨rfl, rfl, rfl⟩ := h0
        cases h
        intro T hT
        rw [show runs 0 0 0 0 = [] by simp [runs, digits_zero], List.reverse_nil, List.append_nil] at hT
        exact hT
      · rw [runs_shift]; exact cut_spec f _ _ _ _ _ _ _ _ _ _ _ _ h
    · rename_i hw
      dsimp only at h
      rw [runs_next hw]
      split at h
      · cases h
        intro T hT
        exact hT.first (testBit_bit (hT.le (r := w % 32) (by simp))) (Nat.le_refl _)
      · rcases push_cases a b c d (w % 32) (fun _ => none)
          (fun a b c d => cut M l f (want - (w % 32 + 1)) (w / 32) x y z a b c d (mix k (w % 32))) with e | ⟨a', b', c', d', e, e'⟩
        · rw [e] at h; cases h
        · rw [e] at h
          have := cut_spec f _ _ _ _ _ _ _ _ _ _ _ _ h
          rw [e'] at this; simpa using this

/-! ### The loop -/

/-- The claim that says nothing. -/
def root : PC := ⟨ALL, 0, 0, 0, 0, 0⟩

theorem root_H {T : Nat} (h : Holds T ALL [] 0) : root.H T := by
  show Holds T ALL (runs 0 0 0 0) 0
  rwa [show runs 0 0 0 0 = [] by simp [runs, digits_zero]]

/-- `S`: the claims that are not on the stack `st`. -/
structure Inv (S : PC → Prop) (st : List PC) (t : Tab) : Prop where
  tab : t.In fun x => S x ∨ x ∈ st
  root : S root ∨ root ∈ st

theorem absorb_spec (P : Par) {S : PC → Prop} : ∀ (os : List Out) (st : List PC) (t : Tab) (n : Nat) (st' : List PC) (t' : Tab) (n' : Nat),
    Inv S st t → absorb P os st t n = some (st', t', n') →
    Inv S st' t' ∧ (∀ x ∈ st, x ∈ st') ∧ ∀ o ∈ os, Fol (fun x => S x ∨ x ∈ st') o
  | [], st, t, n, st', t', n', hI, h => by cases h; exact ⟨hI, fun x hx => hx, by simp⟩
  | .drop :: os, st, t, n, st', t', n', hI, h => by
    rw [absorb] at h
    obtain ⟨h1, h2, h3⟩ := absorb_spec P os _ _ _ _ _ _ hI h
    refine ⟨h1, h2, fun o ho => ?_⟩
    rcases List.mem_cons.1 ho with rfl | ho
    · exact ⟨root, h1.root, fun T hT => root_H hT⟩
    · exact h3 o ho
  | .fail :: os, st, t, n, st', t', n', hI, h => by simp [absorb] at h
  | .keep y :: os, st, t, n, st', t', n', hI, h => by
    rw [absorb] at h
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3⟩ := absorb_spec P os _ _ _ _ _ _ hI h
      refine ⟨h1, h2, fun o ho => ?_⟩
      rcases List.mem_cons.1 ho with rfl | ho
      · obtain ⟨v, h4, h5⟩ := covered_spec hI.tab _ _ _ _ _ _ _ _ _ _ hc
        rw [show runs 0 0 0 0 = [] by simp [runs, digits_zero], List.nil_append] at h5
        exact ⟨v, h4.imp id (h2 v), h5⟩
      · exact h3 o ho
    · split at h
      · cases h
      · rename_i x k e
        have hI' : Inv S (x :: st) (put t P.s x k) :=
          ⟨put_in hI.tab (fun z hz => hz.imp id (List.mem_cons_of_mem _)) (Or.inr (by simp)) _ _, hI.root.imp id (List.mem_cons_of_mem _)⟩
        obtain ⟨h1, h2, h3⟩ := absorb_spec P os _ _ _ _ _ _ hI' h
        refine ⟨h1, fun z hz => h2 z (List.mem_cons_of_mem _ hz), fun o ho => ?_⟩
        rcases List.mem_cons.1 ho with rfl | ho
        · have h5 := cut_spec _ _ _ _ _ _ _ _ _ _ _ _ _ e
          rw [show runs 0 0 0 0 = [] by simp [runs, digits_zero], List.nil_append] at h5
          exact ⟨x, Or.inr (h2 x (by simp)), h5⟩
        · exact h3 o ho

theorem absorbAll_spec (P : Par) {S : PC → Prop} : ∀ (oss : List (List Out)) (st : List PC) (t : Tab) (n : Nat) (st' : List PC) (t' : Tab)
    (n' : Nat), Inv S st t → absorbAll P oss st t n = some (st', t', n') →
    Inv S st' t' ∧ (∀ x ∈ st, x ∈ st') ∧ ∀ os ∈ oss, ∀ o ∈ os, Fol (fun x => S x ∨ x ∈ st') o
  | [], st, t, n, st', t', n', hI, h => by cases h; exact ⟨hI, fun x hx => hx, by simp⟩
  | os :: oss, st, t, n, st', t', n', hI, h => by
    rw [absorbAll] at h
    split at h
    · cases h
    · rename_i st1 t1 n1 e
      obtain ⟨h1, h2, h3⟩ := absorb_spec P os _ _ _ _ _ _ hI e
      obtain ⟨h4, h5, h6⟩ := absorbAll_spec P oss _ _ _ _ _ _ h1 h
      refine ⟨h4, fun x hx => h5 x (h2 x hx), fun os' hos => ?_⟩
      rcases List.mem_cons.1 hos with rfl | hos
      · exact fun o ho => (h3 o ho).mono fun x hx => hx.imp id (h5 x)
      · exact h6 os' hos

theorem absorbTasks_spec (P : Par) {S : PC → Prop} : ∀ (ts : List (Task (List (List Out)))) (st : List PC) (t : Tab) (n : Nat)
    (st' : List PC) (t' : Tab) (n' : Nat), Inv S st t → absorbTasks P ts st t n = some (st', t', n') →
    Inv S st' t' ∧ (∀ x ∈ st, x ∈ st') ∧ ∀ k ∈ ts, ∀ os ∈ k.get, ∀ o ∈ os, Fol (fun x => S x ∨ x ∈ st') o
  | [], st, t, n, st', t', n', hI, h => by cases h; exact ⟨hI, fun x hx => hx, by simp⟩
  | k :: ts, st, t, n, st', t', n', hI, h => by
    rw [absorbTasks] at h
    split at h
    · cases h
    · rename_i st1 t1 n1 e
      obtain ⟨h1, h2, h3⟩ := absorbAll_spec P k.get _ _ _ _ _ _ hI e
      obtain ⟨h4, h5, h6⟩ := absorbTasks_spec P ts _ _ _ _ _ _ h1 h
      refine ⟨h4, fun x hx => h5 x (h2 x hx), fun k' hk => ?_⟩
      rcases List.mem_cons.1 hk with rfl | hk
      · exact fun os hos o ho => (h3 os hos o ho).mono fun x hx => hx.imp id (h5 x)
      · exact h6 k' hk

theorem tasks_mem (k : Nat) : ∀ (f : Nat) (xs : List PC), ∀ x ∈ xs, ∃ t ∈ tasks k f xs, succ x ∈ t.get
  | 0, xs, x, hx => ⟨Task.spawn fun _ => xs.map succ, List.mem_singleton.2 rfl, List.mem_map_of_mem hx⟩
  | f + 1, [], x, hx => by simp at hx
  | f + 1, y :: xs, x, hx => by
    simp only [tasks]
    rw [← List.take_append_drop k (y :: xs)] at hx
    rcases List.mem_append.1 hx with h | h
    · exact ⟨_, List.mem_cons_self, List.mem_map_of_mem (by rw [List.splitAt_eq]; exact h)⟩
    · obtain ⟨t, h1, h2⟩ := tasks_mem k f _ x h
      exact ⟨t, List.mem_cons_of_mem _ (by rw [List.splitAt_eq]; exact h1), h2⟩

theorem loop_spec (P : Par) (batch piece : Nat) : ∀ (f : Nat) (D : PC → Prop) (st : List PC) (t : Tab) (n k : Nat),
    Inv D st t → (∀ x, D x → ∀ o ∈ succ x, Fol (fun x => D x ∨ x ∈ st) o) → loop P batch piece f st t n = some k →
    ∃ V, Closed V ∧ V root
  | 0, _, _, _, _, _, _, _, h => by simp [loop] at h
  | f + 1, D, [], t, n, k, hI, hD, h => by
    have : ∀ x, (D x ∨ x ∈ ([] : List PC)) → D x := by intro x hx; simpa using hx
    exact ⟨D, fun x hx o ho => (hD x hx o ho).mono this, this _ hI.root⟩
  | f + 1, D, x :: st, t, n, k, hI, hD, h => by
    simp only [loop] at h
    split at h
    · cases h
    · rename_i st1 t1 n1 e
      rw [List.splitAt_eq] at e
      have hs := List.take_append_drop batch (x :: st)
      generalize List.take batch (x :: st) = p1 at e hs
      generalize List.drop batch (x :: st) = p2 at e hs
      rw [← hs] at hI hD
      have hmv : ∀ z, (D z ∨ z ∈ p1 ++ p2) → ((D z ∨ z ∈ p1) ∨ z ∈ p2) := by
        intro z hz; rw [List.mem_append, ← or_assoc] at hz; exact hz
      have hI' : Inv (fun z => D z ∨ z ∈ p1) p2 t :=
        ⟨⟨hI.tab.a, hI.tab.b, hI.tab.c, hI.tab.d, fun i hi => hmv _ (hI.tab.mem i hi)⟩, hmv _ hI.root⟩
      obtain ⟨h1, h2, h3⟩ := absorbTasks_spec P _ _ _ _ _ _ _ hI' e
      refine loop_spec P batch piece f (fun z => D z ∨ z ∈ p1) st1 t1 n1 k h1 ?_ h
      intro z hz o ho
      rcases hz with hz | hz
      · exact (hD z hz o ho).mono fun v hv => (hmv v hv).imp id (h2 v)
      · obtain ⟨tk, h4, h5⟩ := tasks_mem piece 1000 p1 z hz
        exact h3 tk h4 _ h5 o ho

/-- When the search ends, there is a set of claims that no pass leaves and that has the claim that says nothing. -/
theorem search_closed {P : Par} {batch piece k : Nat} (h : search P batch piece = some k) : ∃ V, Closed V ∧ V root := by
  refine loop_spec P batch piece _ (fun _ => False) _ _ _ k ⟨⟨by simp [emptyTab], by simp [emptyTab], by simp [emptyTab],
    by simp [emptyTab], ?_⟩, Or.inr (List.mem_singleton.2 rfl)⟩ (fun x hx => hx.elim) h
  intro i hi
  exfalso; apply hi
  simp only [emptyTab, getElem!_def]
  by_cases h : i < 2 ^ P.s.toNat + 8 <;> simp [h]

/-- If the search ends and the tail is long enough once, then the machine never halts. -/
theorem never_halts {P : Par} {batch piece k : Nat} (h : search P batch piece = some k) (h0 : ∃ T, Holds T ALL [] 0) :
    ¬ HaltsFromBlank := by
  obtain ⟨V, h1, h2⟩ := search_closed h
  obtain ⟨T, hT⟩ := h0
  apply not_halts_of_forall
  intro n
  obtain ⟨y, -, t, R, q, L, m, _, _, h3, ⟨_, h4, _⟩, _⟩ := h1.forever h2 (root_H hT) n
  obtain ⟨j, rfl⟩ : ∃ j, t = n + j := ⟨t - n, by omega⟩
  exact steps_le trans h4

end H726.Tail
