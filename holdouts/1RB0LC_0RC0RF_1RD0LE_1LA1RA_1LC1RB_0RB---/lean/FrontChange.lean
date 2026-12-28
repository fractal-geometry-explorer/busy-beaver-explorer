import ChangeData

/-!
# 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---, the run from state D: every change of the front

`RoundD.lean` has the rounds of this run: in each the front grows by two words and the first gate loses about one.  When
the first gate has one word left, the front changes.  `change`: this always ends in the start form again, with a longer
front that has taken the next gate in.  From

    startD K (gT 1 false none (gT m f none Y))        (K even, 40 or more; m at least 10)

the run comes to `startD K' Y'`.  Here `K' = K + m + s`, and `s` and the operations that make `Y'` out of `Y` depend on `K` and `m`
only through `K % 8`, `m % 2` and simple forms in the quotients: 16 cases with the flag `f`.  Why so few: a marker walks
through the old front in steps of 8 words, and through the new part in steps of 2.

Each case is a path of pieces and loops (`ChangeData.lean`), checked for all lengths at once by Lean's kernel.
-/

namespace H104920

open TM
open TM.RT (LF ev dot SSide sden same same_ok)

theorem sweeps_ok : ∀ s ∈ sweeps, s.ok trans = true := by decide +kernel
theorem pieces_ok : ∀ p ∈ pieces, p.ok sweeps = true := by decide +kernel
theorem loops_ok : ∀ l ∈ loops, l.piece.ok sweeps = true := by decide +kernel

/-! ## The start and the end of a change -/

/-- The cells from the head on at the start: the first gate with its one word, then the second gate and a word of the part behind. -/
def startCells (f : Bool) : SSide :=
  [([false, false, true, true, true, false, false, false, true, false, false], [1]), (w, [1, 0, 1]),
    ([false, f, false, true, false, false, false], [1])]

theorem start0_ok : leads true sweeps start0.2 ⟨[([true, false, true, true], [1]), ([false, true, true, true], [1, 1])], [], [],
    startCells false, .B⟩ start0.1 [false, false, true, false, false, false] = true := by decide +kernel

theorem start1_ok : leads true sweeps start1.2 ⟨[([true, false, true, true], [1]), ([false, true, true, true], [3, 1])], [], [],
    startCells true, .B⟩ start1.1 [false, false, true, false, false, false] = true := by decide +kernel

/-- Up to the first visit. -/
theorem start_lead (a b : Nat) :
    Lead (fun Y => startD (a + 1) (gT 1 false .none (gT (b + 1) false .none Y))) (sc (sden [a, b] blank start0.1)) [.block 0 1 1 0] ∧
    Lead (fun Y => startD (a + 3) (gT 1 false .none (gT (b + 1) true .none Y))) (sc (sden [a, b] blank start1.1)) [.block 0 1 1 0] := by
  constructor
  · refine lead_word fun R => ?_
    obtain ⟨n, h⟩ := leads_ok sweeps_ok start0_ok [a, b] (fun _ => rfl) R
    exact ⟨n, by simpa [RT.Fam.den, startCells, startD, gT, Joint.put, Nat.add_comm] using h⟩
  · refine lead_word fun R => ?_
    obtain ⟨n, h⟩ := leads_ok sweeps_ok start1_ok [a, b] (fun _ => rfl) R
    exact ⟨n, by simpa [RT.Fam.den, startCells, startD, gT, Joint.put, Nat.add_comm] using h⟩

/-- The front at the last visit before the start form: `(1110)^(a+1) 00 1110 110`. -/
def finishSide : SSide := [([false, true, true, false, true, true, true, false, false], [1]), ([false, true, true, true], [1, 1])]

theorem finish_ok : leads true sweeps finishHints ⟨finishSide, [], [true, true, false, true, false, false, false], [], .C⟩
    [([false, true, true], [1]), ([false, true, true, true], [2, 1])] [false, false, true, true, true, false, false, false] = true := by
  decide +kernel

theorem finish_lead (a : Nat) : Lead (sc (sden [a] blank finishSide)) (startD (a + 2)) [] := by
  refine lead_end fun R => ?_
  obtain ⟨n, h⟩ := leads_ok sweeps_ok finish_ok [a] (fun _ => rfl) R
  exact ⟨n, by simpa [RT.Fam.den, startD, sc, Nat.add_comm] using h⟩

/-! ## The cases -/

/-- A case: `K = 8 c + 40 + r`, `m = 2 d + 10 + e` and the flag `f`.  The new front has `K + m + s` words, and `gs` are the
operations as groups, with forms `[·, c, d]`. -/
structure Case where
  r : Nat
  e : Nat
  f : Bool
  s : Nat
  gs : Groups
  segs : List Seg

def cases : List Case := [
  ⟨0, 0, false, 7, [(2, [7, 0, 1]), (2, [8, 1, 1]), (2, [7, 1, 1]), (1, [7, 1, 1]), (2, [10, 1, 1]), (1, [8, 1, 1]), (2, [5, 0, 1]), (1, [22, 4, 1])], segs000⟩,
  ⟨0, 0, true, 6, [(1, [6, 0, 1]), (2, [9, 1, 1]), (1, [6, 1, 1]), (2, [8, 1, 1]), (2, [8, 1, 1]), (2, [8, 1, 1]), (1, [3, 0, 1]), (1, [23, 4, 1])], segs001⟩,
  ⟨0, 1, false, 5, [(1, [7, 0, 1]), (1, [9, 1, 1]), (2, [8, 1, 1]), (2, [7, 1, 1]), (1, [8, 1, 1]), (1, [9, 1, 1]), (1, [4, 0, 1]), (2, [24, 4, 1]), (1, [25, 4, 1])], segs010⟩,
  ⟨0, 1, true, 7, [(2, [7, 0, 1]), (1, [8, 1, 1]), (1, [8, 1, 1]), (1, [8, 1, 1]), (1, [9, 1, 1]), (2, [9, 1, 1]), (2, [3, 0, 1]), (2, [23, 4, 1]), (2, [27, 4, 1]), (1, [26, 4, 1])], segs011⟩,
  ⟨2, 0, false, 4, [(2, [7, 0, 1]), (1, [8, 1, 1]), (1, [9, 1, 1]), (1, [4, 0, 1]), (2, [24, 4, 1]), (1, [25, 4, 1])], segs200⟩,
  ⟨2, 0, true, 6, [(1, [6, 0, 1]), (1, [9, 1, 1]), (2, [9, 1, 1]), (2, [3, 0, 1]), (2, [23, 4, 1]), (2, [27, 4, 1]), (1, [26, 4, 1])], segs201⟩,
  ⟨2, 1, false, 4, [(1, [7, 0, 1]), (2, [10, 1, 1]), (1, [8, 1, 1]), (2, [5, 0, 1]), (1, [22, 4, 1])], segs210⟩,
  ⟨2, 1, true, 5, [(2, [7, 0, 1]), (2, [9, 1, 1]), (2, [9, 1, 1]), (1, [4, 0, 1]), (1, [24, 4, 1])], segs211⟩,
  ⟨4, 0, false, 4, [(2, [7, 0, 1]), (1, [8, 1, 1]), (1, [8, 1, 1]), (1, [8, 1, 1]), (1, [9, 1, 1]), (2, [9, 1, 1]), (1, [2, 0, 1]), (1, [24, 4, 1])], segs400⟩,
  ⟨4, 0, true, 5, [(1, [6, 0, 1]), (1, [9, 1, 1]), (2, [8, 1, 1]), (2, [7, 1, 1]), (1, [8, 1, 1]), (1, [9, 1, 1]), (2, [4, 0, 1]), (1, [23, 4, 1])], segs401⟩,
  ⟨4, 1, false, 9, [(1, [7, 0, 1]), (2, [10, 1, 1]), (1, [7, 1, 1]), (2, [9, 1, 1]), (2, [9, 1, 1]), (2, [9, 1, 1]), (2, [4, 0, 1]), (2, [26, 4, 1]), (2, [30, 4, 1]), (1, [29, 4, 1])], segs410⟩,
  ⟨4, 1, true, 7, [(2, [7, 0, 1]), (2, [9, 1, 1]), (2, [8, 1, 1]), (1, [8, 1, 1]), (2, [11, 1, 1]), (1, [9, 1, 1]), (1, [5, 0, 1]), (2, [27, 4, 1]), (1, [28, 4, 1])], segs411⟩,
  ⟨6, 0, false, 8, [(2, [7, 0, 1]), (2, [9, 1, 1]), (2, [9, 1, 1]), (2, [4, 0, 1]), (2, [26, 4, 1]), (2, [30, 4, 1]), (1, [29, 4, 1])], segs600⟩,
  ⟨6, 0, true, 4, [(1, [6, 0, 1]), (2, [10, 1, 1]), (1, [8, 1, 1]), (1, [4, 0, 1]), (2, [26, 4, 1]), (1, [27, 4, 1])], segs601⟩,
  ⟨6, 1, false, 3, [(1, [7, 0, 1]), (1, [10, 1, 1]), (2, [10, 1, 1]), (1, [3, 0, 1]), (1, [25, 4, 1])], segs610⟩,
  ⟨6, 1, true, 4, [(2, [7, 0, 1]), (1, [9, 1, 1]), (1, [10, 1, 1]), (2, [5, 0, 1]), (1, [24, 4, 1])], segs611⟩]

def Case.ok (C : Case) : Bool :=
  let S := if C.f then put [[37 + C.r, 8], [9 + C.e, 0, 2]] start1.1 else put [[39 + C.r, 8], [9 + C.e, 0, 2]] start0.1
  match path true pieces loops C.segs S with
  | some (E, g) => same true 100000 [] E [] (put [[C.r + C.e + 48 + C.s, 8, 2]] finishSide) && decide (addTo 1 [1] g = C.gs)
  | none => false

theorem cases_ok : ∀ C ∈ cases, C.ok = true := by decide +kernel

theorem Case.lead {C : Case} (h : C.ok = true) (c d : Nat) :
    Lead (fun Y => startD (8 * c + 40 + C.r) (gT 1 false .none (gT (2 * d + 10 + C.e) C.f .none Y)))
      (startD (8 * c + 40 + C.r + (2 * d + 10 + C.e) + C.s)) (groupOps [c, d] C.gs) := by
  obtain ⟨r, e, f, s, gs, segs⟩ := C
  unfold Case.ok at h
  dsimp only at h ⊢
  split at h
  · next E g hp =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hn, h2⟩ := path_ok sweeps_ok pieces_ok loops_ok [c, d] (fun _ => rfl) segs hp
    have e1 := same_ok [c, d] (Z := blank) (fun _ => rfl) _ _ _ _ _ h.1
    rw [app_nil, app_nil, sden_put] at e1
    have h3 := finish_lead (ev [c, d] [r + e + 48 + s, 8, 2])
    rw [e1] at h2
    have h4 := h2.trans h3
    rw [List.append_nil] at h4
    rw [show ev [c, d] [r + e + 48 + s, 8, 2] + 2 = 8 * c + 40 + r + (2 * d + 10 + e) + s by simp; omega] at h4
    rw [← h.2]
    refine Lead.add rfl ?_ hn h4
    cases f with
    | false =>
      have h1 := (start_lead (8 * c + 39 + r) (2 * d + 9 + e)).1
      rw [ite_eq_right (by decide), sden_put]
      simp only [List.map_cons, List.map_nil]
      rw [show ev [c, d] [39 + r, 8] = 8 * c + 39 + r by simp; omega, show ev [c, d] [9 + e, 0, 2] = 2 * d + 9 + e by simp; omega,
        show 8 * c + 40 + r = 8 * c + 39 + r + 1 by omega, show 2 * d + 10 + e = 2 * d + 9 + e + 1 by omega]
      exact h1
    | true =>
      have h1 := (start_lead (8 * c + 37 + r) (2 * d + 9 + e)).2
      rw [ite_eq_left rfl, sden_put]
      simp only [List.map_cons, List.map_nil]
      rw [show ev [c, d] [37 + r, 8] = 8 * c + 37 + r by simp; omega, show ev [c, d] [9 + e, 0, 2] = 2 * d + 9 + e by simp; omega,
        show 8 * c + 40 + r = 8 * c + 37 + r + 3 by omega, show 2 * d + 10 + e = 2 * d + 9 + e + 1 by omega]
      exact h1
  · cases h

/-- **Every change of the front**: the new length of the front, and the operations on the part behind the second gate. -/
def change (K m : Nat) (f : Bool) : Option (Nat × List Op) :=
  (cases.find? fun C => C.r == K % 8 && C.e == m % 2 && C.f == f).map fun C =>
    (K + m + C.s, groupOps [K / 8 - 5, (m - 10) / 2] C.gs)

theorem change_lead {K m K' : Nat} {f : Bool} {os : List Op} (hK : 40 ≤ K) (hm : 10 ≤ m) (h : change K m f = some (K', os)) :
    Lead (fun Y => startD K (gT 1 false .none (gT m f .none Y))) (startD K') os := by
  unfold change at h
  cases hC : cases.find? fun C => C.r == K % 8 && C.e == m % 2 && C.f == f with
  | none => rw [hC] at h; cases h
  | some C =>
    rw [hC] at h
    cases h
    have h1 := List.find?_some hC
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have h2 := Case.lead (cases_ok C (List.mem_of_find?_eq_some hC)) (K / 8 - 5) ((m - 10) / 2)
    obtain ⟨⟨hr, he⟩, rfl⟩ := h1
    rwa [show 8 * (K / 8 - 5) + 40 + C.r = K by omega, show 2 * ((m - 10) / 2) + 10 + C.e = m by omega] at h2

/-- No front with an even number of words is left out. -/
theorem change_total {K : Nat} (hK : K % 2 = 0) (m : Nat) (f : Bool) : ∃ K' os, change K m f = some (K', os) ∧ K + m < K' := by
  have key : ∀ r < 8, ∀ e < 2, ∀ f, r % 2 = 0 → ∃ C, (cases.find? fun C => C.r == r && C.e == e && C.f == f) = some C ∧ 0 < C.s := by
    decide +kernel
  obtain ⟨C, hC, hs⟩ := key (K % 8) (by omega) (m % 2) (by omega) f (by omega)
  exact ⟨_, _, by rw [change, hC]; rfl, by omega⟩

end H104920
