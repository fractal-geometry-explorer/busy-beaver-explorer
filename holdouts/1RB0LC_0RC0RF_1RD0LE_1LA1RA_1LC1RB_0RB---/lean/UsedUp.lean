import Vanish

/-!
# 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---: a gate between two others gives off its last word

`lean/NestVisits.lean` has the rules for gates that keep a word.  Here the marker comes to a gate of `n` words with the flag
`f`, and the short gate behind it has as many words as it is asked for: one if `n` and `f` together are even (`last_one`), two if
they are odd (`last_two`).  It gives them off and stays as two cells, `0 flag`.  3 or 6 visits later the marker comes to it and
it has words again.  All of this is as the rules say for longer gates.  (A short gate with one word less vanishes:
`Vanish.lean`.)
-/

namespace H104920.Vanish

open TM
open TM.RT (LF ev SSide sden)

/-- For `n % 4`, the flag of the long gate and that of the short one: the walk, the visits to the rest less `n / 4 - 2`, and the
flag that the short gate is left with. -/
def downOf : Nat → Bool → Bool → Option (Walk × Nat × Bool)
  | 0, false, false => some (down000, 3, true)
  | 0, false, true => some (down001, 2, false)
  | 2, false, false => some (down200, 3, false)
  | 2, false, true => some (down201, 3, true)
  | 1, true, false => some (down110, 3, true)
  | 1, true, true => some (down111, 2, false)
  | 3, true, false => some (down310, 3, false)
  | 3, true, true => some (down311, 3, true)
  | _, _, _ => none

/-- The cells behind the words of the long gate: the flag, the marker, and the short gate with its flag `g`. -/
def left0 (f g : Bool) : List Bool := [false, f, false, true, false, true, false, false, g, false, true, false]

def downOk (r : Nat) (f g : Bool) : Bool :=
  match downOf r f g with
  | some (W, k, g') => Walk.joins W (crossS r f g) (words [8 + r, 4] (left0 true g')) && W.gs == [(0, [k, 1, 0])] &&
      g' == (g ^^ (crossVisits (r + 8) f % 2 == 1)) && k + (r + 8) / 4 - 2 == handed (crossVisits (r + 8) f) g
  | none => (r + f.toNat) % 2 == 1

theorem downOf_ok : ∀ r < 4, ∀ f g, downOk r f g = true := by
  decide +kernel

/-- The first visit, when the short gate has one word. -/
theorem down_vis {n : Nat} {f g : Bool} (hn : 8 ≤ n) (hp : (n + f.toNat) % 2 = 0) {U U' : Tape} {m : Nat} (hU : ZZ U)
    (hr : Viss (handed (crossVisits n f) g) U U' m) :
    Vis m (Joint.mark.put (gT n f .none (gT 1 g .none (app w U))))
      (rep (n + 1) w (app (left0 true (g ^^ (crossVisits n f % 2 == 1))) U')) := by
  have h1 := downOf_ok (n % 4) (Nat.mod_lt _ (by omega)) f g
  unfold downOk at h1
  split at h1
  case h_2 => simp at h1; omega
  next W k g' _ =>
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨⟨⟨h1, hg⟩, h2⟩, h3⟩ := h1
  have h2' : g' = (g ^^ (crossVisits n f % 2 == 1)) := by
    rw [h2]; congr 2; cases f <;> simp [crossVisits] <;> omega
  have h3' : handed (crossVisits n f) g = n / 4 - 2 + k := by
    cases f <;> cases g <;> simp [crossVisits, handed] at h3 ⊢ <;> omega
  rw [h3'] at hr
  rw [← h2']
  have e : n = 1 + (4 * (n / 4 - 2) + 7 + n % 4) := by omega
  generalize n % 4 = r at *
  generalize n / 4 - 2 = q at *
  subst e
  have hr' : Run (groupOps [q] W.gs) U U' m := by
    rw [hg]
    refine ⟨U', m, 0, ⟨U, U', 0, m, hU, ⟨rfl, rfl⟩, ?_, rfl, by omega⟩, ⟨rfl, rfl⟩, rfl⟩
    rwa [show ev [q] [k, 1, 0] = q + k by simp; omega]
  have hv := Walk.joins_vis h1 [q] hU hr' ⟨_, rfl⟩ ⟨_, rfl⟩
  rw [sden_words] at hv
  have e1 : sden [q] U (crossS r f g) = Joint.mark.put (gT (1 + (4 * q + 7 + r)) f .none (gT 1 g .none (app w U))) := by
    rw [gT, rep_add, show 4 * q + 7 + r = 7 + r + q * 4 by omega]
    simp [crossS, Nat.mul_comm q 4]
    rfl
  rw [e1, show 1 + ev [q] [8 + r, 4] = 1 + (4 * q + 7 + r) + 1 by simp; omega] at hv
  exact hv

/-! ## The visits after it -/

/-- The third waiting phase, in front of a short gate without words. -/
def left2 (g : Bool) : List Bool := [false, false, false, true, true, true, false, false, g, false, true, false]

/-- The gates when the marker has come to the short one. -/
def left3 : Bool → List Bool
  | false => [false, true, false, true, false, false, true, false, true, false, true, false]
  | true => [false, true, false, true, false, false, false, true, false, false, false, false]

theorem short_ok : Walk.joins hand0 (words [1, 1] (left2 false)) (words [1, 1] (left0 true true)) ∧ hand0.gs = [(0, [1])] ∧
    Walk.joins turn0 (words [1, 1] (left0 false false)) (words [1, 1] (left3 false)) ∧ turn0.gs = [(0, [1])] ∧
    quiet 6 (left2 true) (left0 true false) ∧ quiet 7 (left0 true false) (left0 false false) ∧
    quiet 8 (left0 true true) (left0 false true) ∧ quiet 9 (left0 false true) (left3 true) := by
  decide +kernel

theorem one_vis {W : Walk} {a b : List Bool} (h : Walk.joins W (words [1, 1] a) (words [1, 1] b)) (hg : W.gs = [(0, [1])])
    {N : Nat} (hN : 2 ≤ N) {U U' : Tape} {m : Nat} (hv : Vis m U U') (h1 : ZZ (rep N w (app a U))) (h2 : ZZ (rep N w (app b U'))) :
    Vis m (rep N w (app a U)) (rep N w (app b U')) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = 1 + (1 + n) := ⟨N - 2, by omega⟩
  have hv := Walk.joins_vis h [n] hv.1 (U' := U') (m := m)
    (by rw [hg]; exact ⟨U', m, 0, ⟨U, U', 0, m, hv.1, ⟨rfl, rfl⟩, Viss.one hv, rfl, by omega⟩, ⟨rfl, rfl⟩, rfl⟩)
    (by rw [sden_words]; simpa using h1) (by rw [sden_words]; simpa using h2)
  rw [sden_words, sden_words, show ev [n] [1, 1] = 1 + n by simp] at hv
  exact hv

theorem zz_words' {N : Nat} (hN : 2 ≤ N) (T : Tape) : ZZ (rep N w T) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact ⟨_, rfl⟩

/-- The marker waits behind the long gate; two visits later it has come to the short one. -/
theorem turn_vis {N : Nat} (hN : 2 ≤ N) {U U' : Tape} {m : Nat} (hU : ZZ U) : ∀ {g : Bool}, Viss (cond g 0 1) U U' m →
    Viss 2 (rep N w (app (left0 true g) U)) (rep N w (app (left3 g) U')) m
  | false, h => by
    obtain ⟨_, _, _, h, ⟨rfl, rfl⟩, rfl⟩ := h
    have h1 := Viss.one (quiet_vis short_ok.2.2.2.2.2.1 hN hU)
    have h2 := Viss.one (one_vis short_ok.2.2.1 short_ok.2.2.2.1 hN h (zz_words' hN _) (zz_words' hN _))
    simpa using h1.append h2
  | true, h => by
    obtain ⟨rfl, rfl⟩ := h
    exact (Viss.one (quiet_vis short_ok.2.2.2.2.2.2.1 hN hU)).append (Viss.one (quiet_vis short_ok.2.2.2.2.2.2.2 hN hU))

/-- The long gate hands a visit on to the short gate without words. -/
theorem hand_vis {N : Nat} (hN : 2 ≤ N) {U U' : Tape} {m : Nat} (hU : ZZ U) : ∀ {g : Bool}, Viss (cond g 0 1) U U' m →
    Vis m (rep N w (app (left2 g) U)) (rep N w (app (left0 true (!g)) U'))
  | false, h => by
    obtain ⟨_, _, _, h, ⟨rfl, rfl⟩, rfl⟩ := h
    exact one_vis short_ok.1 short_ok.2.1 hN h (zz_words' hN _) (zz_words' hN _)
  | true, h => by
    obtain ⟨rfl, rfl⟩ := h
    exact quiet_vis short_ok.2.2.2.2.1 hN hU

/-! ## The two events -/

/-- What the marker makes of a gate without words that has the flag `g`: `gate_cross` for `n = 0`. -/
def again (g : Bool) (U : Tape) : Tape := cond g (gT 2 false .wait0 U) (gT 1 true .mark U)

theorem left3_eq (N : Nat) (g : Bool) (U : Tape) : rep N w (app (left3 g) U) = gT N true .none (again g U) := by
  cases g <;> rfl

/-- **The short gate has one word and gives it off.** -/
theorem last_one {n : Nat} {f g g' : Bool} (hn : 8 ≤ n) (hp : (n + f.toNat) % 2 = 0) (hg : g' = (g ^^ (crossVisits n f % 2 == 1)))
    {U V U' : Tape} {m₁ m₂ : Nat} (hU : ZZ U) (h1 : Viss (handed (crossVisits n f) g) U V m₁) (h2 : Viss (cond g' 0 1) V U' m₂) :
    Viss 3 (Joint.mark.put (gT n f .none (gT 1 g .none (app w U)))) (gT (n + 1) true .none (again g' U')) (m₁ + m₂) := by
  subst hg
  have := (Viss.one (down_vis hn hp hU h1)).append (turn_vis (N := n + 1) (by omega) (h1.zz hU) h2)
  rwa [left3_eq] at this

/-- **The short gate has two words and gives both off.** -/
theorem last_two {n : Nat} {f g g' : Bool} (hn : 1 ≤ n) (hp : (n + f.toNat) % 2 = 1) (hg : g' = (g ^^ (crossVisits n f % 2 == 1)))
    {U V U' : Tape} {m₁ m₂ : Nat} (hU : ZZ U) (h1 : Viss (handed (crossVisits n f) g) U V m₁) (h2 : Viss 1 V U' m₂) :
    Viss 6 (Joint.mark.put (gT n f .none (gT 2 g .none (app w U)))) (gT (n + 2) true .none (again (!g') U')) (m₁ + m₂) := by
  have hV := h1.zz hU
  have a1 := gate_cross hn f (Z := gT 1 g .none (app w U)) (gT_zz (by omega) _ _ _)
    (gate_bulk (by omega) _ g ⟨_, rfl⟩ (h1.frames 1))
  rw [ite_eq_right (by cases f <;> simp at hp ⊢ <;> omega), ← hg] at a1
  have a2 := gate_wait0 (n := n + 2) (by omega) (gT 0 g' .none (app w V))
  have a3 := gate_wait1 (n := n + 2) (by omega) (gT 0 g' .none (app w V))
  obtain ⟨V', p₁, p₂, b1, b2, rfl⟩ : ∃ V' p₁ p₂, Viss (cond g' 0 1) V V' p₁ ∧ Viss (cond (!g') 0 1) V' U' p₂ ∧ m₂ = p₁ + p₂ := by
    cases g' with
    | false => exact ⟨U', m₂, 0, h2, ⟨rfl, rfl⟩, rfl⟩
    | true => exact ⟨V, 0, m₂, ⟨rfl, rfl⟩, h2, by omega⟩
  have a4 := hand_vis (N := n + 2) (by omega) hV b1
  have a5 := turn_vis (N := n + 2) (by omega) (b1.zz hV) b2
  rw [left3_eq] at a5
  have := (Viss.one a1).append ((Viss.one a2).append ((Viss.one a3).append ((Viss.one a4).append a5)))
  simp at this ⊢
  exact this

end H104920.Vanish
