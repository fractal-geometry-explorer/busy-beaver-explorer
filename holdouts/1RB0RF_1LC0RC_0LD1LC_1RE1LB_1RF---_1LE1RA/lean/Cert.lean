import Words
import Std.Data.HashSet

/-!
# A regular set of words closed under both rules

`D` is an automaton over the words of `Words.lean`.  `closed D = true` says that the word rules (a crossing, a round, a
drain) send each accepted word to an accepted word, and that every accepted word starts with `11s1`, which rules the
halt out.  Then the machine does not halt from any accepted word (`runs`).
-/

set_option autoImplicit false

namespace H49956

open TM Std

/-- `t[2p + c]` is the successor of state `p`; every index out of range is the dead state `size`. -/
structure Dfa where
  t : Array Nat
  acc : Array Bool

namespace Dfa
variable (D : Dfa)

def n : Nat := D.acc.size
def δ (p : Nat) (c : Bool) : Nat := D.t.getD (2 * p + c.toNat) D.n
def ok (p : Nat) : Bool := D.acc.getD p false
def run (p : Nat) (w : List Bool) : Nat := w.foldl D.δ p
def Mem (w : List Bool) : Prop := D.ok (D.run 0 w) = true

theorem run_append (p : Nat) (v w : List Bool) : D.run p (v ++ w) = D.run (D.run p v) w := by
  simp [run]
theorem run_cons (p : Nat) (c : Bool) (w : List Bool) : D.run p (c :: w) = D.run (D.δ p c) w := rfl
theorem run_nil (p : Nat) : D.run p [] = p := rfl

abbrev T3 := Nat × Bool × Nat

/-- One letter read (state, mode, state of the output). -/
def st (x : T3) (c : Bool) : T3 := (D.δ x.1 c, md x.2.1 c, D.δ x.2.2 (ot x.2.1 c))
/-- If the input may end here, so may the output (with its last letter). -/
def fine (x : T3) : Bool := !D.ok x.1 || D.ok (D.δ x.2.2 x.2.1)
def ss (p : Nat) : Nat := D.δ (D.δ p false) false

/-- The four relations between the state on the input and the state on the output. -/
structure Rel where
  C : HashSet T3
  N : HashSet T3
  H : HashSet (Nat × Nat)
  J : HashSet (Nat × Nat)
  Z : HashSet (Nat × Nat)

def inn {α : Type} [BEq α] [Hashable α] (R : HashSet α) (dead : Bool) (x : α) : Bool := dead || R.contains x
def i3 (R : HashSet T3) (x : T3) : Bool := !decide (x.1 < D.n) || R.contains x
def i2 (R : HashSet (Nat × Nat)) (x : Nat × Nat) : Bool := !decide (x.1 < D.n) || R.contains x

def ckC (R : Rel) (x : T3) : Bool := i3 D R.C (st D x true) && i3 D R.C (st D x false) && fine D (st D x false)
def ckN (R : Rel) (x : T3) : Bool :=
  i3 D R.N (st D x true) && i3 D R.N (st D (st D x false) false) && fine D (st D x true)
def ckH (R : Rel) (x : Nat × Nat) : Bool :=
  let a : T3 := (D.δ x.1 true, false, x.2)
  i2 D R.H (D.ss x.1, D.ss x.2) && fine D a && i3 D R.N (st D (st D a false) false) && ckN D R (st D a true)
def ckJ (R : Rel) (x : Nat × Nat) : Bool :=
  i2 D R.J (D.δ x.1 true, D.ss x.2) && i2 D R.Z (D.δ x.1 false, D.δ x.2 false)
def ckZ (R : Rel) (x : Nat × Nat) : Bool :=
  i2 D R.Z (D.ss x.1, D.ss x.2) &&
    (!D.ok (D.δ (D.δ x.1 true) true) || D.ok (D.δ (D.δ x.2 true) true))
/-- The untouched part of the word ends in state `p`. -/
def ckP (R : Rel) (p : Nat) : Bool :=
  i2 D R.H (D.δ (D.δ p true) false, D.δ (D.ss p) false)
def ckU (R : Rel) (p : Nat) : Bool := i2 D R.J (D.δ p true, D.ss p)

/-- Every accepted word starts with `11s1`. -/
def ckW : Bool :=
  let d (p : Nat) (c : Bool) : Bool := !D.ok p && decide (D.n ≤ D.δ p (!c))
  let p₁ := D.δ 0 true; let p₂ := D.δ p₁ true; let p₃ := D.δ p₂ false
  d 0 true && d p₁ true && d p₂ false && d p₃ true

def closed (R : Rel) : Bool :=
  D.t.all (· ≤ D.n) && D.t.size == 2 * D.n && ckW D &&
  i3 D R.C (0, true, D.run 0 [true, true]) &&
  R.C.toList.all (ckC D R) && R.N.toList.all (ckN D R) && R.H.toList.all (ckH D R) &&
  R.J.toList.all (ckJ D R) && R.Z.toList.all (ckZ D R) &&
  (List.range D.n).all (fun p => ckP D R p && ckU D R (D.δ p false)) && ckU D R 0

end Dfa

/-! ### Lists -/

/-- A word that ends with a one: every run of `s` even, or that after one `s`, or it has a last odd run. -/
theorem split (w : List Bool) : Pass (w ++ [true]) ∨ (∃ v, w = false :: v ∧ Pass (v ++ [true])) ∨
    ∃ U k N, w ++ [true] = U ++ true :: zs (2 * k + 1) ++ true :: N ∧ Pass N := by
  induction w with
  | nil => exact .inl (.one .nil)
  | cons c w ih =>
    rcases ih with h | ⟨v, rfl, h⟩ | ⟨U, k, N, h, hN⟩
    · cases c
      · exact .inr (.inl ⟨w, rfl, h⟩)
      · exact .inl h.one
    · cases c
      · exact .inl h.two
      · refine .inr (.inr ?_)
        have key : ∀ P, Pass P → (∃ P₀, P = P₀ ++ [true]) → ∃ k N, P = zs (2 * k) ++ true :: N ∧ Pass N := by
          intro P hP
          induction hP with
          | nil => rintro ⟨P₀, h⟩; simp at h
          | @one W hW _ => intro _; exact ⟨0, W, rfl, hW⟩
          | @two W hW ih =>
            rintro ⟨P₀, h⟩
            have : ∃ P₀, W = P₀ ++ [true] := by
              match P₀, h with
              | [], h => simp at h
              | [_], h => simp at h
              | _ :: _ :: P₀, h => simp at h; exact ⟨P₀, h.2.2⟩
            obtain ⟨k, N, h, hN⟩ := ih this
            exact ⟨k + 1, N, by rw [h]; rfl, hN⟩
        obtain ⟨k, N, h, hN⟩ := key _ h ⟨v, rfl⟩
        exact ⟨[], k, N, by simp [h, List.replicate_succ], hN⟩
    · exact .inr (.inr ⟨c :: U, k, N, by rw [List.cons_append, h]; rfl, hN⟩)

/-- The last run of ones of a word ending with a one. -/
theorem ones_run (V : List Bool) : ∃ U j, V ++ [true] = U ++ List.replicate (j + 1) true ∧
    (U = [] ∨ ∃ U', U = U' ++ [false]) := by
  induction V with
  | nil => exact ⟨[], 0, rfl, .inl rfl⟩
  | cons c V ih =>
    obtain ⟨U, j, h, hU⟩ := ih
    rcases hU with rfl | ⟨U', rfl⟩
    · cases c
      · exact ⟨[false], j, by rw [List.cons_append, h]; rfl, .inr ⟨[], rfl⟩⟩
      · exact ⟨[], j + 1, by rw [List.cons_append, h]; rfl, .inl rfl⟩
    · exact ⟨c :: (U' ++ [false]), j, by rw [List.cons_append, h]; rfl, .inr ⟨c :: U', rfl⟩⟩

namespace Dfa
variable {D : Dfa} {R : Rel}

theorem mem_lt {w : List Bool} (h : D.Mem w) : D.run 0 w < D.n := by
  unfold Mem ok at h
  rcases Nat.lt_or_ge (D.run 0 w) D.n with h' | h'
  · exact h'
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h'] at h; cases h

structure Closed (D : Dfa) (R : Rel) : Prop where
  size : D.t.size = 2 * D.n
  wall : ckW D = true
  c0 : i3 D R.C (0, true, D.run 0 [true, true]) = true
  c : ∀ x ∈ R.C, ckC D R x = true
  n : ∀ x ∈ R.N, ckN D R x = true
  h : ∀ x ∈ R.H, ckH D R x = true
  j : ∀ x ∈ R.J, ckJ D R x = true
  z : ∀ x ∈ R.Z, ckZ D R x = true
  p : ∀ p < D.n, ckP D R p = true ∧ ckU D R (D.δ p false) = true
  u0 : ckU D R 0 = true

theorem closed_iff (H : closed D R = true) : Closed D R := by
  simp only [closed, Bool.and_eq_true, List.all_eq_true, HashSet.mem_toList, List.mem_range, beq_iff_eq] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := H
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- The dead state stays dead. -/
theorem δ_dead (H : Closed D R) {p : Nat} (hp : D.n ≤ p) (c : Bool) : D.n ≤ D.δ p c := by
  unfold δ
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by have := H.size; omega)]
  exact Nat.le_refl _

theorem run_dead (H : Closed D R) (w : List Bool) : ∀ {p : Nat}, D.n ≤ p → D.n ≤ D.run p w := by
  induction w with
  | nil => intro p hp; exact hp
  | cons c w ih => intro p hp; exact ih (δ_dead H hp c)

theorem lt_of_run (H : Closed D R) {p : Nat} {w : List Bool} (h : D.run p w < D.n) : p < D.n :=
  Nat.lt_of_not_le fun hp => absurd (run_dead H w hp) (by omega)

theorem i3_mem {S : HashSet T3} {x : T3} (h : i3 D S x = true) (hx : x.1 < D.n) : x ∈ S := by
  simpa [i3, hx] using h
theorem i2_mem {S : HashSet (Nat × Nat)} {x : Nat × Nat} (h : i2 D S x = true) (hx : x.1 < D.n) : x ∈ S := by
  simpa [i2, hx] using h

theorem fine_ok {x : T3} (h : fine D x = true) (hx : D.ok x.1 = true) : D.ok (D.δ x.2.2 x.2.1) = true := by
  simpa [fine, hx] using h

theorem ok_lt {p : Nat} (h : D.ok p = true) : p < D.n := by
  unfold ok at h
  rcases Nat.lt_or_ge p D.n with h' | h'
  · exact h'
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h'] at h; cases h

/-- A crossing keeps the set. -/
theorem cross_mem (H : Closed D R) (w : List Bool) : ∀ x : T3, x ∈ R.C →
    D.ok (D.run x.1 (w ++ [false])) = true → D.ok (D.run x.2.2 (sw x.2.1 (w ++ [false]))) = true := by
  induction w with
  | nil =>
    intro x hx hok
    have h := H.c x hx
    simp only [ckC, Bool.and_eq_true] at h
    exact fine_ok h.2 hok
  | cons c w ih =>
    intro x hx hok
    have h := H.c x hx
    simp only [ckC, Bool.and_eq_true] at h
    have hl : (st D x c).1 < D.n := lt_of_run H (w := w ++ [false]) (ok_lt hok)
    have hm : st D x c ∈ R.C := by
      cases c
      · exact i3_mem h.1.2 hl
      · exact i3_mem h.1.1 hl
    exact ih _ hm hok

/-- The end of a round. -/
theorem rest_mem (H : Closed D R) {N : List Bool} (hN : Pass N) : ∀ x : T3, x ∈ R.N → (∃ N₀, N = N₀ ++ [true]) →
    D.ok (D.run x.1 N) = true → D.ok (D.run x.2.2 (sw x.2.1 N)) = true := by
  induction hN with
  | nil => rintro x _ ⟨N₀, h⟩; simp at h
  | @one W hW ih =>
    intro x hx he hok
    have h := H.n x hx
    simp only [ckN, Bool.and_eq_true] at h
    cases W with
    | nil => exact fine_ok h.2 hok
    | cons a W =>
      have he' : ∃ N₀, a :: W = N₀ ++ [true] := by
        obtain ⟨N₀, he⟩ := he
        cases N₀ with
        | nil => simp at he
        | cons b N₀ => simp at he; exact ⟨N₀, he.2⟩
      exact ih _ (i3_mem h.1.1 (lt_of_run H (w := a :: W) (ok_lt hok))) he' hok
  | @two W hW ih =>
    intro x hx he hok
    have h := H.n x hx
    simp only [ckN, Bool.and_eq_true] at h
    have he' : ∃ N₀, W = N₀ ++ [true] := by
      obtain ⟨N₀, he⟩ := he
      match N₀, he with
      | [], he => simp at he
      | [_], he => simp at he
      | _ :: _ :: N₀, he => simp at he; exact ⟨N₀, he.2.2⟩
    exact ih _ (i3_mem h.1.2 (lt_of_run H (w := W) (ok_lt hok))) he' hok

theorem zs_step (k : Nat) (w : List Bool) (p : Nat) : D.run p (zs (2 * (k + 1)) ++ w) = D.run (D.ss p) (zs (2 * k) ++ w) := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]; rfl

theorem round_loop (H : Closed D R) {N : List Bool} (hN : Pass N) (hne : N ≠ [true])
    (he : ∃ N₀, true :: N = N₀ ++ [true]) (k : Nat) : ∀ x, x ∈ R.H →
    D.ok (D.run x.1 (zs (2 * k) ++ true :: N)) = true → D.ok (D.run x.2 (zs (2 * k) ++ sw false N)) = true := by
  induction k with
  | zero =>
    intro x hx hok
    have h := H.h x hx
    simp only [ckH, Bool.and_eq_true] at h
    obtain ⟨⟨⟨-, h₁⟩, h₂⟩, h₃⟩ := h
    simp only [ckN, Bool.and_eq_true] at h₃
    obtain ⟨⟨h₃, h₄⟩, h₅⟩ := h₃
    have he' : N = [] ∨ ∃ N₀, N = N₀ ++ [true] := by
      obtain ⟨N₀, he⟩ := he
      cases N₀ with
      | nil => simp at he; exact .inl he
      | cons b N₀ => simp at he; exact .inr ⟨N₀, he.2⟩
    rcases he' with rfl | he'
    · exact fine_ok h₁ hok
    · cases hN with
      | nil => simp at he'
      | @two W hW =>
        have he'' : ∃ N₀, W = N₀ ++ [true] := by
          obtain ⟨N₀, he⟩ := he'
          match N₀, he with
          | [], he => simp at he
          | [_], he => simp at he
          | _ :: _ :: N₀, he => simp at he; exact ⟨N₀, he.2.2⟩
        exact rest_mem H hW _ (i3_mem h₂ (lt_of_run H (w := W) (ok_lt hok))) he'' hok
      | @one W hW =>
        cases hW with
        | nil => exact absurd rfl hne
        | @one V hV =>
          by_cases hV0 : V = []
          · subst hV0; exact fine_ok h₅ hok
          · have he'' : ∃ N₀, V = N₀ ++ [true] := by
              obtain ⟨N₀, he⟩ := he'
              match N₀, he with
              | [], he => simp at he
              | [_], he => simp at he; exact absurd he.2 hV0
              | _ :: _ :: N₀, he => simp at he; exact ⟨N₀, he.2.2⟩
            exact rest_mem H hV _ (i3_mem h₃ (lt_of_run H (w := V) (ok_lt hok))) he'' hok
        | @two V hV =>
          have he'' : ∃ N₀, V = N₀ ++ [true] := by
            obtain ⟨N₀, he⟩ := he'
            match N₀, he with
            | [], he => simp at he
            | [_], he => simp at he
            | [_, _], he => simp at he
            | _ :: _ :: _ :: N₀, he => simp at he; exact ⟨N₀, he.2.2.2⟩
          exact rest_mem H hV _ (i3_mem h₄ (lt_of_run H (w := V) (ok_lt hok))) he'' hok
  | succ k ih =>
    intro x hx hok
    have h := H.h x hx
    simp only [ckH, Bool.and_eq_true] at h
    rw [zs_step] at hok ⊢
    exact ih _ (i2_mem h.1.1.1 (lt_of_run H (ok_lt hok))) hok

theorem drain_tail (H : Closed D R) (k : Nat) : ∀ x, x ∈ R.Z →
    D.ok (D.run x.1 (zs (2 * k) ++ [true, true])) = true → D.ok (D.run x.2 (zs (2 * k) ++ [true, true])) = true := by
  induction k with
  | zero =>
    intro x hx hok
    have h := H.z x hx
    simp only [ckZ, Bool.and_eq_true] at h
    have h := h.2
    have hok' : D.ok (D.δ (D.δ x.1 true) true) = true := hok
    simp only [hok', Bool.not_true, Bool.false_or] at h
    exact h
  | succ k ih =>
    intro x hx hok
    have h := H.z x hx
    simp only [ckZ, Bool.and_eq_true] at h
    rw [zs_step] at hok ⊢
    exact ih _ (i2_mem h.1 (lt_of_run H (ok_lt hok))) hok

theorem drain_loop (H : Closed D R) (k j : Nat) : ∀ x, x ∈ R.J →
    D.ok (D.run x.1 (List.replicate j true ++ (zs (2 * k + 1) ++ [true, true]))) = true →
    D.ok (D.run x.2 (zs (2 * j) ++ (zs (2 * k + 1) ++ [true, true]))) = true := by
  induction j with
  | zero =>
    intro x hx hok
    have h := H.j x hx
    simp only [ckJ, Bool.and_eq_true] at h
    exact drain_tail H k _ (i2_mem h.2 (lt_of_run H (w := zs (2 * k) ++ [true, true]) (ok_lt hok))) hok
  | succ j ih =>
    intro x hx hok
    have h := H.j x hx
    simp only [ckJ, Bool.and_eq_true] at h
    rw [zs_step]
    exact ih _ (i2_mem h.1 (lt_of_run H (w := List.replicate j true ++ (zs (2 * k + 1) ++ [true, true])) (ok_lt hok))) hok

/-- An accepted word starts with `11s1`. -/
theorem starts (H : Closed D R) {w : List Bool} (h : D.Mem w) : ∃ v, w = true :: true :: false :: true :: v := by
  have hw := H.wall
  simp only [ckW, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨a₁, b₁⟩, a₂, b₂⟩, a₃, b₃⟩, a₄, b₄⟩ := hw
  have go : ∀ (p : Nat) (c : Bool) (w : List Bool), D.ok p = false → D.n ≤ D.δ p (!c) → D.ok (D.run p w) = true →
      ∃ v, w = c :: v ∧ D.ok (D.run (D.δ p c) v) = true := by
    intro p c w h₁ h₂ h₃
    cases w with
    | nil => rw [run_nil, h₁] at h₃; cases h₃
    | cons a v =>
      by_cases hac : a = c
      · subst hac; exact ⟨v, rfl, h₃⟩
      · have : a = !c := by cases a <;> cases c <;> simp_all
        subst this
        exact absurd (ok_lt h₃) (Nat.not_lt.mpr (run_dead H v h₂))
  obtain ⟨v₁, rfl, h⟩ := go _ _ _ a₁ b₁ h
  obtain ⟨v₂, rfl, h⟩ := go _ _ _ a₂ b₂ h
  obtain ⟨v₃, rfl, h⟩ := go _ _ _ a₃ b₃ h
  obtain ⟨v₄, rfl, h⟩ := go _ _ _ a₄ b₄ h
  exact ⟨v₄, rfl⟩

/-- **The set is closed under the machine's run.** -/
theorem next (H : Closed D R) {w : List Bool} (h : D.Mem w) : ∃ w', D.Mem w' ∧ Plus (conf w) (conf w') := by
  obtain ⟨v, rfl⟩ := starts H h
  rcases List.eq_nil_or_concat (true :: true :: false :: true :: v) with h' | ⟨w, b, hw⟩
  · cases h'
  rw [List.concat_eq_append] at hw
  cases b
  · -- a crossing
    rw [hw] at h ⊢
    refine ⟨_, ?_, cross_word w⟩
    have h0 : (0 : Nat) < D.n := lt_of_run H (mem_lt h)
    exact cross_mem H w _ (i3_mem H.c0 h0) h
  · -- a round or a drain
    have hs : ∃ U k N, w ++ [true] = U ++ true :: zs (2 * k + 1) ++ true :: N ∧ Pass N := by
      rcases split w with hp | ⟨v', rfl, -⟩ | hs
      · rw [← hw] at hp
        cases hp with
        | one hp => cases hp with
          | one hp => cases hp
      · simp at hw
      · exact hs
    obtain ⟨U, k, N, hU, hN⟩ := hs
    rw [hw, hU] at h ⊢
    have he : ∃ N₀, true :: N = N₀ ++ [true] := by
      rcases List.eq_nil_or_concat (true :: N) with h' | ⟨N₀, b, h'⟩
      · cases h'
      · rw [List.concat_eq_append] at h'
        rw [h', ← List.append_assoc] at hU
        have := (List.append_inj' hU rfl).2
        exact ⟨N₀, by rw [h']; exact congrArg _ this.symm⟩
    by_cases hne : N = [true]
    · subst hne
      obtain ⟨V, j, hV, hV'⟩ := ones_run U
      have e : U ++ true :: zs (2 * k + 1) ++ [true, true] =
          V ++ List.replicate (j + 1) true ++ zs (2 * k + 1) ++ [true, true] := by rw [← hV]; simp
      rw [e] at h ⊢
      refine ⟨_, ?_, drain_word V j k⟩
      have hu : ckU D R (D.run 0 V) = true := by
        rcases hV' with rfl | ⟨V', rfl⟩
        · exact H.u0
        · rw [run_append]
          have : D.run 0 V' < D.n := by
            apply lt_of_run H (w := [false] ++ (List.replicate (j + 1) true ++ (zs (2 * k + 1) ++ [true, true])))
            rw [← run_append]; simpa [List.append_assoc] using mem_lt h
          exact (H.p _ this).2
      have h₁ : D.ok (D.run (D.δ (D.run 0 V) true) (List.replicate j true ++ (zs (2 * k + 1) ++ [true, true]))) = true := by
        rw [← run_cons, ← run_append]
        simpa [Mem, List.replicate_succ, List.append_assoc] using h
      have h₂ := drain_loop H k j (D.δ (D.run 0 V) true, D.ss (D.run 0 V)) (i2_mem hu (lt_of_run H (ok_lt h₁))) h₁
      have e₂ : V ++ zs (2 * (k + j + 1) + 1) ++ [true, true] =
          V ++ (zs (2 * (j + 1)) ++ (zs (2 * k + 1) ++ [true, true])) := by
        rw [← List.append_assoc (zs _), List.replicate_append_replicate, List.append_assoc]
        congr 3; omega
      rw [Mem, e₂, run_append, zs_step]; exact h₂
    · refine ⟨_, ?_, round_word U N k hN he⟩
      have h₁ : D.ok (D.run (D.δ (D.δ (D.run 0 U) true) false) (zs (2 * k) ++ true :: N)) = true := by
        rw [← run_cons, ← run_cons, ← run_append]
        simpa [Mem, List.replicate_succ, List.append_assoc] using h
      have hl : D.run 0 U < D.n := lt_of_run H (w := true :: false :: (zs (2 * k) ++ true :: N)) (ok_lt h₁)
      have hp := (H.p _ hl).1
      have h₂ := round_loop H hN hne he k (D.δ (D.δ (D.run 0 U) true) false, D.δ (D.ss (D.run 0 U)) false)
        (i2_mem hp (lt_of_run H (ok_lt h₁))) h₁
      rw [Mem, show U ++ zs (2 * k + 3) ++ sw false N = U ++ (false :: false :: false :: (zs (2 * k) ++ sw false N)) by
        simp [List.replicate_succ], run_append]
      exact h₂

/-- From an accepted word the machine runs for ever. -/
theorem runs (H : closed D R = true) {w : List Bool} (h : D.Mem w) : ∀ n, ∃ c, TM.steps trans n (conf w) = some c := by
  have H := closed_iff H
  intro n
  have key : ∀ n, ∀ w, D.Mem w → ∃ m c, n ≤ m ∧ TM.steps trans m (conf w) = some c := by
    intro n
    induction n with
    | zero => intro w _; exact ⟨0, _, Nat.le_refl _, rfl⟩
    | succ n ih =>
      intro w hw
      obtain ⟨w', hw', k, hk⟩ := next H hw
      obtain ⟨m, c, hm, hc⟩ := ih w' hw'
      exact ⟨k + 1 + m, c, by omega, steps_seq trans hk hc⟩
  exact forall_of_unbounded trans (fun m => ∃ c, TM.steps trans m (conf w) = some c)
    (fun n => let ⟨m, c, hm, hc⟩ := key n w h; ⟨m, hm, c, hc⟩) (fun _ h => h) n

end Dfa

end H49956
