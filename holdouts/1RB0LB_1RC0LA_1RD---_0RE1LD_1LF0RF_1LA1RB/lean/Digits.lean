import Machine
import TM.WordRuns

/-!
# Gliders as digits: many returns of the head at once

At a return of the head to the left end the tape is `000 1100`, then background words `W = 1^8 00` with gliders between them.  A glider alone has seven
shapes `G 0` to `G 6`; every visit of the head changes the shape to the next one, and only in the shapes `G 2` and `G 4` does the head go on to the next
glider.  So a row of gliders is a counter with digits 0 to 6.  `V k Z Y` says what one visit does to a half line `Z` (in at least `k` steps).
`glider` works out `v` visits of one glider at once, `adv` those of a whole row, and `returns` turns that into a run of the machine.
-/

namespace H3389

open TM TM.Chunk TM.WordRuns

deriving instance DecidableEq for TM.Chunk.Out

theorem ReachGe.weak {a b : Nat} {c d : Cfg St} (h : ReachGe trans c d a) (hb : b ≤ a) : ReachGe trans c d b := h.mono trans hb

/-- What the head does inside a word, between any two tapes. -/
theorem mv {fuel : Nat} {l r : List Bool} {q : St} {o : Out St} (h : walk trans fuel l r q 0 = some o) (X Y : Tape) :
    ReachGe trans ⟨app l X, app r Y, q⟩ (o.cfg X Y) o.n := by
  obtain ⟨m, h₁, h₂⟩ := walk_ok trans X Y _ _ _ _ _ h
  exact ⟨m, by omega, h₂⟩

/-- A word given as a string. -/
def bits (s : String) : List Bool := s.toList.map (· == '1')

/-- The background word. -/
def W : List Bool := [true, true, true, true, true, true, true, true, false, false]

/-- The seven shapes of a glider. -/
def G : Fin 7 → List Bool
  | 0 => List.replicate 16 true ++ [false, false]
  | 1 => List.replicate 4 true ++ [false, false] ++ List.replicate 12 true ++ [false, false]
  | 2 => List.replicate 20 true ++ [false, false]
  | 3 => List.replicate 4 true ++ [false, false] ++ List.replicate 4 true ++ [false, false]
  | 4 => List.replicate 12 true ++ [false, false]
  | 5 => List.replicate 4 true ++ [false, false, false, false] ++ List.replicate 4 true ++ [false, false]
  | 6 => List.replicate 4 true ++ [false, false]

/-- The cells next to the head when it moves left over the background. -/
def C : List Bool := [true, true, true, true, true, true, true, false, false, true, true, true, true, false, false]

/-- One visit: the head comes over `01100` in state F to `100 Z`, and leaves to the left in D with `Y` behind `0 C`. -/
def V (k : Nat) (Z Y : Tape) : Prop := ∀ L : Tape,
  ReachGe trans ⟨app [false, false, true, true] (cons false L), app [true, false, false] Z, .F⟩ ⟨L, cons false (app C Y), .D⟩ k

theorem V.weak {j k : Nat} {Z Y : Tape} (h : V k Z Y) (hj : j ≤ k) : V j Z Y := fun L => ReachGe.weak (h L) hj

/-- A word that the head crosses both ways: over `w` to the right, and back over what it left there. -/
theorem through {w r w' l : List Bool} {i j k f₁ f₂ : Nat} {Z Y : Tape} (h : V k Z Y)
    (hr : [true, false, false] ++ w = r ++ [true, false, false])
    (h₁ : walk trans f₁ [false, false, true, true, false] r .F 0 = some ⟨false, ([false, false, true, true, false] ++ l ++ [false]).reverse, .F, i⟩)
    (h₂ : walk trans f₂ l (false :: C) .D 0 = some ⟨true, C ++ w', .D, j⟩) : V (i + k + j) (app w Z) (app w' Y) := by
  intro L
  have a := mv h₁ L (app [true, false, false] Z)
  have b := mv h₂ (cons false L) Y
  simp only [Out.cfg, List.reverse_reverse, at', Bool.false_eq_true, ite_false, ite_true, ← app_append, ← hr] at a
  simp only [Out.cfg, at', Bool.false_eq_true, ite_true, tail_cons, cons_zero] at b
  have c := h (app l (cons false L))
  simp only [app_append, app] at a b c ⊢
  exact (a.trans trans c).trans trans b

theorem V.w {k : Nat} {Z Y : Tape} (h : V k Z Y) : V (k + 106) (app W Z) (app W Y) := by
  have := through (w := W) (r := [true, false, false] ++ W.take 7) (w' := W) (l := bits "110110011") (i := 30) (j := 76) (f₁ := 1000) (f₂ := 1000) h
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact this.weak (by omega)

theorem V.ws {k : Nat} {Z Y : Tape} (h : V k Z Y) (n : Nat) : V (k + 106 * n) (rep n W Z) (rep n W Y) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.w.weak (by omega)

/-- A visit that turns inside `w`. -/
theorem turn {w w' : List Bool} {k f : Nat}
    (h : walk trans f [false, false, true, true] ([true, false, false] ++ w) .F 0 = some ⟨true, C ++ w', .D, k⟩) (Z : Tape) :
    V 0 (app w Z) (app w' Z) := by
  intro L
  have a := mv h (cons false L) Z
  simp only [Out.cfg, at', ite_true, tail_cons, cons_zero, app_append] at a
  exact ReachGe.weak a (Nat.zero_le _)

/-- What a visit needs and leaves: background words left of the glider lost, words right of it needed and left, and whether the head goes on. -/
def lost : Fin 7 → Nat := fun | 1 | 3 | 6 => 1 | _ => 0
def need : Fin 7 → Nat := fun | 0 | 4 | 6 => 1 | _ => 0
def leave : Fin 7 → Nat := fun | 2 | 4 => 1 | _ => 0
def goes : Fin 7 → Bool := fun | 2 | 4 => true | _ => false

/-- `v` visits one after the other. -/
def It : Nat → Tape → Tape → Prop
  | 0, Z, Y => Z = Y
  | v + 1, Z, Y => ∃ X, V 0 Z X ∧ It v X Y

theorem It.ws {v : Nat} {Z Y : Tape} (h : It v Z Y) (n : Nat) : It v (rep n W Z) (rep n W Y) := by
  induction v generalizing Z with
  | zero => exact congrArg _ h
  | succ v ih => obtain ⟨X, h₁, h₂⟩ := h; exact ⟨_, (h₁.ws n).weak (Nat.zero_le _), ih h₂⟩

theorem It.trans {u v : Nat} {X Y Z : Tape} (h : It u X Y) (h' : It v Y Z) : It (u + v) X Z := by
  induction u generalizing X with
  | zero => cases h; simpa using h'
  | succ u ih => obtain ⟨T, h₁, h₂⟩ := h; rw [Nat.succ_add]; exact ⟨T, h₁, ih h₂⟩

theorem It.split {u v : Nat} {X Z : Tape} (h : It (u + v) X Z) : ∃ Y, It u X Y ∧ It v Y Z := by
  induction u generalizing X with
  | zero => exact ⟨X, rfl, by simpa using h⟩
  | succ u ih =>
    rw [Nat.succ_add] at h
    obtain ⟨T, h₁, h₂⟩ := h
    obtain ⟨Y, h₃, h₄⟩ := ih h₂
    exact ⟨Y, ⟨T, h₁, h₃⟩, h₄⟩

/-- One visit of a glider. -/
theorem one (s : Fin 7) {X Y : Tape} (h : if goes s then V 0 X Y else X = Y) :
    V 0 (rep (lost s) W (app (G s) (rep (need s) W X))) (app (G (s + 1)) (rep (leave s) W Y)) := by
  match s, h with
  | 0, h =>
    cases h
    have := turn (w := G 0 ++ W) (w' := G 1) (f := 1000) (k := 131) (by decide +kernel) X
    simp only [app_append] at this
    exact this
  | 1, h =>
    cases h
    have := turn (w := W ++ G 1) (w' := G 2) (f := 1000) (k := 169) (by decide +kernel) X
    simp only [app_append] at this
    exact this
  | 2, h =>
    have := through (w := G 2) (r := [true, false, false] ++ (G 2).take 19) (w' := G 3 ++ W) (l := bits "110110110110110110011") (i := 58) (j := 116)
      (f₁ := 1000) (f₂ := 1000) h (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [app_append] at this
    exact this.weak (Nat.zero_le _)
  | 3, h =>
    cases h
    have := turn (w := W ++ G 3) (w' := G 4) (f := 1000) (k := 169) (by decide +kernel) X
    simp only [app_append] at this
    exact this
  | 4, h =>
    have := through (w := G 4 ++ W) (r := [true, false, false] ++ (G 4 ++ W).take 21) (w' := G 5 ++ W) (l := bits "11011110110110110110011") (i := 94)
      (j := 118) (f₁ := 1000) (f₂ := 1000) h (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [app_append] at this
    exact this.weak (Nat.zero_le _)
  | 5, h =>
    cases h
    exact turn (w := G 5) (w' := G 6) (f := 1000) (k := 63) (by decide +kernel) X
  | 6, h =>
    cases h
    have := turn (w := W ++ G 6 ++ W) (w' := G 0) (f := 1000) (k := 169) (by decide +kernel) X
    simp only [app_append] at this
    exact this

/-- A few visits of a glider in shape `s` with `a` background words left of it and `b` right of it: the shape then, the words, and how often the head
went on. -/
def few : Nat → Fin 7 → Nat → Nat → Nat → Option (Fin 7 × Nat × Nat × Nat)
  | 0, s, a, b, p => some (s, a, b, p)
  | r + 1, s, a, b, p =>
    if lost s ≤ a ∧ need s ≤ b then few r (s + 1) (a - lost s) (b - need s + leave s) (p + (goes s).toNat) else none

theorem few_mono : ∀ {r : Nat} {s s' : Fin 7} {a b p a' b' p' : Nat}, few r s a b p = some (s', a', b', p') → p ≤ p' := by
  intro r
  induction r with
  | zero => intro s s' a b p a' b' p' h; simp only [few, Option.some.injEq, Prod.mk.injEq] at h; omega
  | succ r ih =>
    intro s s' a b p a' b' p' h
    simp only [few] at h
    split at h
    · have := ih h; omega
    · cases h

theorem few_ok : ∀ {r : Nat} {s s' : Fin 7} {a b p a' b' p' : Nat}, few r s a b p = some (s', a', b', p') → ∀ {X Y : Tape}, It (p' - p) X Y →
    It r (rep a W (app (G s) (rep b W X))) (rep a' W (app (G s') (rep b' W Y))) := by
  intro r
  induction r with
  | zero =>
    intro s s' a b p a' b' p' h X Y hi
    simp only [few, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rw [Nat.sub_self] at hi
    cases hi; rfl
  | succ r ih =>
    intro s s' a b p a' b' p' h X Y hi
    simp only [few] at h
    split at h
    · next hc =>
      have hm := few_mono h
      rw [show p' - p = (goes s).toNat + (p' - (p + (goes s).toNat)) by omega] at hi
      obtain ⟨T, h₁, h₂⟩ := hi.split
      have h₃ : if goes s then V 0 X T else X = T := by
        cases hg : goes s with
        | false => rw [hg] at h₁; simpa [It] using h₁
        | true => rw [hg] at h₁; obtain ⟨U, h₄, h₅⟩ := h₁; cases h₅; simpa using h₄
      have h₄ : if goes s then V 0 (rep (b - need s) W X) (rep (b - need s) W T) else rep (b - need s) W X = rep (b - need s) W T := by
        split at h₃
        · next hg => simpa [hg] using (h₃.ws (b - need s)).weak (Nat.zero_le _)
        · next hg => simp [hg, h₃]
      have h₅ := (one s h₄).ws (a - lost s)
      rw [← rep_add, ← rep_add, ← rep_add, Nat.sub_add_cancel hc.1, Nat.add_sub_cancel' hc.2, Nat.add_comm (leave s)] at h₅
      exact ⟨_, h₅.weak (Nat.zero_le _), ih h h₂⟩
    · cases h

/-- Seven visits bring the shape back, two of them going on. -/
theorem seven (s : Fin 7) : few 7 s 3 3 0 = some (s, 0, 2, 2) := by revert s; decide

theorem sevens (s : Fin 7) (q b : Nat) {X Y : Tape} (h : It (2 * q) X Y) (n : Nat) :
    It (7 * q) (rep (n + 3 * q) W (app (G s) (rep (b + q + 2) W X))) (rep n W (app (G s) (rep (b + 2) W Y))) := by
  induction q generalizing X with
  | zero => cases h; rfl
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 + 2 * q by omega] at h
    obtain ⟨T, h₁, h₂⟩ := h.split
    have h₃ := (few_ok (seven s) (h₁.ws (b + q))).ws (n + 3 * q)
    have h₄ := h₃.trans (by
      have := ih h₂
      rw [show rep 0 W (app (G s) (rep 2 W (rep (b + q) W T))) = app (G s) (rep (b + q + 2) W T) by
        rw [← rep_add, Nat.add_comm 2]; rfl]
      exact this)
    rw [← rep_add, ← rep_add] at h₄
    rw [show 7 * (q + 1) = 7 + 7 * q by omega, show n + 3 * (q + 1) = n + 3 * q + 3 by omega, show b + (q + 1) + 2 = 3 + (b + q) by omega]
    exact h₄

/-- A row of gliders, each with its shape and the number of background words right of it, then the tape `E`. -/
def den : List (Fin 7 × Nat) → Tape → Tape
  | [], E => E
  | (s, m) :: t, E => app (G s) (rep m W (den t E))

/-- `v` visits of a row with `n` background words left of it. -/
def adv : Nat → Nat → List (Fin 7 × Nat) → Option (Nat × List (Fin 7 × Nat))
  | v, n, [] => if v = 0 then some (n, []) else none
  | v, n, (s, m) :: t =>
    if v = 0 then some (n, (s, m) :: t) else
    if 3 * (v / 7) ≤ n ∧ v / 7 + 9 ≤ m then
      match few (v % 7) s (n - 3 * (v / 7)) 9 0 with
      | none => none
      | some (s', n', b, p) =>
        match adv (2 * (v / 7) + p) (m - (v / 7 + 9)) t with
        | none => none
        | some (m', t') => some (n', (s', b + m') :: t')
    else none

theorem adv_ok : ∀ {t t' : List (Fin 7 × Nat)} {v n n' : Nat}, adv v n t = some (n', t') → ∀ E : Tape,
    It v (rep n W (den t E)) (rep n' W (den t' E)) := by
  intro t
  induction t with
  | nil =>
    intro t' v n n' h E
    simp only [adv] at h
    split at h
    · next hv => cases h; subst hv; rfl
    · cases h
  | cons g t ih =>
    obtain ⟨s, m⟩ := g
    intro t' v n n' h E
    simp only [adv] at h
    split at h
    · next hv => cases h; subst hv; rfl
    · split at h
      · next hc =>
        split at h
        · cases h
        · next s' n₁ b p hf =>
          split at h
          · cases h
          · next m' t₁ ha =>
            cases h
            obtain ⟨T, h₁, h₂⟩ := (ih ha E).split
            have h₃ := sevens s (v / 7) 7 h₁ (n - 3 * (v / 7))
            have h₄ := few_ok hf (X := T) (by simpa using h₂)
            have := h₃.trans h₄
            rw [← rep_add, ← rep_add, Nat.sub_add_cancel hc.1, show 7 + v / 7 + 2 + (m - (v / 7 + 9)) = m by omega, Nat.div_add_mod] at this
            exact this
      · cases h

/-! ## Returns -/

/-- The tape at a return of the head to the left end, in state A; `Z` follows the six cells. -/
def ret (Z : Tape) : Cfg St := ⟨blank, cons false (app (bits "001100") Z), .A⟩

theorem return1 {k : Nat} {Z Y : Tape} (h : V k Z Y) : ReachGe trans (ret Z) (ret (app W Y)) k := by
  have a := mv (show walk trans 100 [false] (bits "0001") .A 0 = some ⟨false, [false, true, true, false, false], .F, 16⟩ by decide +kernel) blank
    (app [true, false, false] Z)
  have b := h blank
  have c := mv (show walk trans 1000 [] (false :: C) .D 0 = some ⟨true, bits "001100" ++ W, .A, 47⟩ by decide +kernel) blank Y
  simp only [Out.cfg, at', Bool.false_eq_true, ite_false, ite_true, app_append, app, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, tail_blank, cons_false_blank, show blank 0 = false from rfl] at a b c
  exact ReachGe.weak ((a.trans trans b).trans trans c) (by omega)

/-- `N` returns, with at least `53 N (N - 1)` steps. -/
theorem returns {N : Nat} {Z Y : Tape} (h : It N Z Y) : ReachGe trans (ret Z) (ret (rep N W Y)) (53 * (N * (N - 1))) := by
  have go : ∀ (N n : Nat) (Z : Tape), It N Z Y → ReachGe trans (ret (rep n W Z)) (ret (rep (n + N) W Y)) (106 * (n * N) + 53 * (N * (N - 1))) := by
    intro N
    induction N with
    | zero => intro n Z h; cases h; exact ReachGe.refl trans _
    | succ N ih =>
      intro n Z h
      obtain ⟨X, h₁, h₂⟩ := h
      have a := return1 (h₁.ws n)
      have b := ih (n + 1) X h₂
      refine ReachGe.weak (Eq.mp (by rw [show n + (N + 1) = n + 1 + N by omega]) (a.trans trans b)) ?_
      cases N with
      | zero => simp
      | succ N => simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
  simpa using go N 0 Z h

end H3389
