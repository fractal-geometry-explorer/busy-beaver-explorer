import Full
import TM.WordCounter

/-!
# Whole countdowns at once: 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---

`astep` (in `Full.lean`) is the machine's map on configurations of a word and a counter.  Its regular step lowers the
word's number by 2 and raises the counter by 1.  The shared `TM.WordCounter` takes any number of these steps at once;
here the map is shown to have that regular step (`regular`), so the count that `TM.WordCounter.far` returns is a
number of steps of the map, and hence at most the number of machine steps (`runs_of_far`).  `LongRun.lean` evaluates
it.
-/

namespace H67116

open TM

/-- The map on triples. -/
def mapT (c : WordCounter.Cfg) : Option WordCounter.Cfg :=
  (astep ⟨c.1, c.2.1, c.2.2⟩).map fun d => (d.W, d.a, d.G)

theorem inc_lead2 : ∀ (G : List Nat) (z : Nat), WordCounter.inc z G = match lead2 G with
    | (t, []) => [3 * (z + t) + 2]
    | (t, h :: G') => if 3 ≤ h then (3 * (z + t) + 2) :: (h - 3) :: G' else []
  | [], z => rfl
  | g :: G, z => by
    by_cases h : g = 2
    · subst h
      have e : lead2 (2 :: G) = ((lead2 G).1 + 1, (lead2 G).2) := by simp [lead2]
      rw [e]
      simp only [WordCounter.inc, ite_true]
      rw [inc_lead2 G (z + 1)]
      cases lead2 G with
      | mk t R => cases R <;> simp only [show z + 1 + t = z + (t + 1) by omega]
    · have e : lead2 (g :: G) = (0, g :: G) := by simp [lead2, h]
      rw [e]; simp only [WordCounter.inc, ite_eq_right h, Nat.add_zero]

theorem wshape_of_wn : ∀ W : List Nat, WordCounter.goodW W = true → 2 ≤ WordCounter.wn W →
    wshape W = true ∧ (∀ x, W ≠ [x]) ∧ (∀ x, W ≠ [1, x])
  | [], h, _ => by simp [WordCounter.goodW] at h
  | [x], _, hw => by simp [WordCounter.wn] at hw
  | [b, x], h, hw => by
    simp only [WordCounter.goodW, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hb : b ≠ 1 := by rintro rfl; simp [WordCounter.wn] at hw
    refine ⟨?_, by simp, by simp [hb]⟩
    simp only [wshape, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact Or.inl ⟨h.1, by omega⟩
  | b :: x :: y :: V, h, hw => by
    simp only [WordCounter.goodW, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨?_, by simp, by simp⟩
    simp only [wshape, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    by_cases hb : b = 1
    · exact Or.inr ⟨⟨hb, h.2.1⟩, rfl⟩
    · exact Or.inl ⟨h.1, by omega⟩

theorem phi_eq (W : List Nat) : WordCounter.phi W = phi W := by
  match W with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

/-- **The map has the regular step of `TM.WordCounter`.** -/
theorem regular : WordCounter.Regular mapT := by
  intro W a G hW hw ha hr
  obtain ⟨w1, w2, w3⟩ := wshape_of_wn W hW hw
  have key : ∀ (a' : Nat) (G' : List Nat), WordCounter.inc 0 (WordCounter.gaps a G) = (3 * a' + 2) :: G' →
      astep ⟨W, a, G⟩ = some ⟨phi (phi W), a' + 1, G'⟩ →
      mapT (W, a, G) = some (WordCounter.ofGaps (WordCounter.phi (WordCounter.phi W))
        (WordCounter.inc 0 (WordCounter.gaps a G))) := by
    intro a' G' e1 e2
    rw [e1]
    simp only [mapT, e2, Option.map_some, WordCounter.ofGaps, phi_eq,
      show (3 * a' + 2) / 3 = a' by omega]
  have hinc := WordCounter.inc_head (WordCounter.gaps a G) 0 hr
  have shape : astep ⟨W, a, G⟩ = (if 2 ≤ a then some ⟨phi (phi W), 1, (3 * (a - 2) + 2) :: G⟩
      else if a = 1 then
        match lead2 G with
        | (t, []) => some ⟨phi (phi W), t + 2, []⟩
        | (t, h :: G) =>
          if 3 ≤ h then some ⟨phi (phi W), t + 2, (h - 3) :: G⟩
          else if h ≤ 1 then
            match coll (t / 2) (t % 2) h (lead2 G).1, (lead2 G).2 with
            | some (C, a', _), [] => some ⟨C ++ bump (phi (phi W)), a', []⟩
            | some (C, a', d), h' :: G' => if 5 ≤ h' then some ⟨C ++ bump (phi (phi W)), a', (h' - 5 + d) :: G'⟩
                else none
            | none, _ => none
          else none
      else none) := by
    unfold astep
    split
    · rename_i x e; exact absurd e (w2 x)
    · rename_i x e; exact absurd e (w3 x)
    · simp only [w1, ite_true]; rfl
  by_cases h2 : 2 ≤ a
  · refine key 0 ((3 * (a - 2) + 2) :: G) ?_ ?_
    · simp only [WordCounter.gaps, WordCounter.inc]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), show 3 * (a - 1) + 2 - 3 = 3 * (a - 2) + 2 by omega]
    · rw [shape, ite_eq_left h2]
  · obtain rfl : a = 1 := by omega
    have e0 : WordCounter.inc 0 (WordCounter.gaps 1 G) = WordCounter.inc 1 G := by
      simp [WordCounter.gaps, WordCounter.inc]
    rw [e0, inc_lead2] at hinc
    rw [ite_eq_right h2, ite_eq_left rfl] at shape
    cases e : lead2 G with
    | mk t R =>
      rw [e] at shape hinc
      cases R with
      | nil => exact key (t + 1) [] (by rw [e0, inc_lead2, e]; simp only [show 1 + t = t + 1 by omega]) shape
      | cons h G' =>
        by_cases h3 : 3 ≤ h
        · simp only [ite_eq_left h3] at shape
          exact key (t + 1) ((h - 3) :: G')
            (by rw [e0, inc_lead2, e]; simp only [ite_eq_left h3, show 1 + t = t + 1 by omega]) shape
        · simp only [ite_eq_right h3] at hinc
          obtain ⟨_, _, _, h0⟩ := hinc
          simp [WordCounter.gaps] at h0

theorem arun_of_iter : ∀ (k : Nat) (c : AC) (d : WordCounter.Cfg),
    WordCounter.iter mapT k (c.W, c.a, c.G) = some d → arun k c = some ⟨d.1, d.2.1, d.2.2⟩
  | 0, c, d, h => by cases h; rfl
  | k + 1, c, d, h => by
    simp only [WordCounter.iter, mapT] at h
    simp only [arun]
    cases e : astep c with
    | none => rw [show astep ⟨c.W, c.a, c.G⟩ = none from e] at h; cases h
    | some c' =>
      rw [show astep ⟨c.W, c.a, c.G⟩ = some c' from e] at h
      exact arun_of_iter k c' d h

/-- `n` rounds (a jump over the regular steps, then one step of the map) from the configuration at step 27, as
compiled code: the number of steps of the map. -/
def farRun (n : Nat) : Nat × WordCounter.Cfg := WordCounter.far mapT n 0 (start.W, start.a, start.G)

/-- The bit length of that number is at least `b + 1`. -/
def farBits (n b : Nat) : Bool :=
  let N := (farRun n).1
  decide (b ≤ N.log2) && decide (N ≠ 0)

/-- **A long run**: if `n` rounds count at least `2^b` steps, the machine does not halt in its first `2^b` steps from
blank tape. -/
theorem runs_of_far (n b : Nat) (h : farBits n b = true) : ∃ c, steps (2 ^ b) init = some c := by
  have h0 := WordCounter.far_sound regular (start.W, start.a, start.G) n 0 _ rfl
  have h1 := arun_of_iter _ start _ h0
  obtain ⟨m, hm, hs⟩ := arun_adv _ start _ h1
  have h3 := steps_seq trans start_reached hs
  simp only [farBits, Bool.and_eq_true, decide_eq_true_eq] at h
  have h4 : 2 ^ b ≤ (farRun n).1 := (Nat.le_log2 h.2).mp h.1
  have h5 : (farRun n).1 ≤ m := by
    have : 17 * (farRun n).1 ≤ m := hm
    omega
  rw [show 27 + m = 2 ^ b + (27 + m - 2 ^ b) by omega] at h3
  exact steps_le trans h3

end H67116
