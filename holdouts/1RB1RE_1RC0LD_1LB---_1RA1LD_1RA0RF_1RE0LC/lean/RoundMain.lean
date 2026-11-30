import Round
import RoundCert
import Rules

/-!
# No halt inside a round

The certificate of `RoundCert.lean` applied to the tape right after the leftward sweep (`sweep_left`, `Rules.lean`):
whatever bits the region holds, the machine can halt only after the round ends (E reaches the blank at the right end)
or after the head comes within 8 cells of what lies left of the region.
-/

namespace H151599

open TM

namespace Round

/-- `k` copies of the block word `1 a a b` (cells `11101000`). -/
def blk : Nat → List P
  | 0 => []
  | m + 1 => .o :: .a :: .a :: .b :: blk m

theorem rt_blk (m : Nat) :
    rt (blk m ++ [.o, .z]) =
      cons true (rep m [true, true, false, true, false, false, false, true] (cons true (cons false (cons true blank)))) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [blk, List.cons_append, rt, P.c1, P.c2, ih, rep_succ, app_cons, app_nil]

theorem lang_blk4 (m : Nat) : Lang nfa blk4 (blk m ++ [.o, .z]) := by
  induction m with
  | zero => exact Lang.cons (q' := endo) (by decide) (Lang.cons (q' := endz) (by decide) (Lang.nil (by decide)))
  | succ m ih =>
    exact Lang.cons (q' := blk1) (by decide) (Lang.cons (q' := blk2) (by decide)
      (Lang.cons (q' := blk3) (by decide) (Lang.cons (q' := blk4) (by decide) ih)))

theorem start_of (w : List P)
    (h : (match lookup ctls .D true w with | some q => decide ((q, P.o, blk1) ∈ nfa.edges) | none => false) = true) :
    ∃ q, (St.D, true, w, q) ∈ ctls ∧ (q, P.o, blk1) ∈ nfa.edges := by
  cases hl : lookup ctls .D true w with
  | none => simp [hl] at h
  | some q => simp only [hl, decide_eq_true_eq] at h; exact ⟨q, lookup_mem hl, h⟩

/-- Right after the leftward sweep through a block of k ≥ 1 words, with a region `R` of at least 3 bit pairs, the
configuration is in the invariant. -/
theorem after_sweep (R : List P) (hR : AllBits R) (h3 : 3 ≤ R.length) (m : Nat) (X : Tape) :
    Inv nfa ctls X ⟨lt R X, rt (blk (m + 1) ++ [.o, .z]), .D⟩ := by
  obtain ⟨x1, x2, x3, R', rfl⟩ : ∃ x1 x2 x3 R', R = x1 :: x2 :: x3 :: R' := by
    match R, h3 with
    | x1 :: x2 :: x3 :: R', _ => exact ⟨x1, x2, x3, R', rfl⟩
  have hb : ∀ x ∈ [x1, x2, x3], x = .z ∨ x = .o := by
    intro x hx
    have := hR x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with h | h | h <;> simp [h])
    cases x <;> simp_all [P.bit]
  have hW : ∀ q, (q, P.o, blk1) ∈ nfa.edges → Lang nfa q (blk (m + 1) ++ [.o, .z]) := fun q hq =>
    Lang.cons hq (Lang.cons (q' := blk2) (by decide) (Lang.cons (q' := blk3) (by decide)
      (Lang.cons (q' := blk4) (by decide) (lang_blk4 m))))
  have hR' : AllBits R' := fun x hx => hR x (by simp [hx])
  have key : ∀ y1 y2 y3 : P, (y1 = .z ∨ y1 = .o) → (y2 = .z ∨ y2 = .o) → (y3 = .z ∨ y3 = .o) →
      ∃ q, (St.D, true, [y1, y2, y3], q) ∈ ctls ∧ (q, P.o, blk1) ∈ nfa.edges := by
    intro y1 y2 y3 h1 h2 h3
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
      exact start_of _ (by decide)
  obtain ⟨q, hq, he⟩ := key x1 x2 x3 (hb x1 (by simp)) (hb x2 (by simp)) (hb x3 (by simp))
  exact ⟨.D, [x1, x2, x3], q, R', _, hR', hW q he, Or.inl ⟨hq, rfl⟩⟩

theorem steps_add {a b : Nat} {c c' : Config} (h : TM.steps trans a c = some c') :
    TM.steps trans (a + b) c = TM.steps trans b c' := by
  induction a generalizing c with
  | zero => simp at h; subst h; simp
  | succ a ih =>
    cases hs : TM.step trans c with
    | none => simp [TM.steps, hs] at h
    | some d =>
      rw [TM.steps_succ_of_step trans a hs] at h
      rw [show a + 1 + b = (a + b) + 1 by omega, TM.steps_succ_of_step trans (a + b) hs]
      exact ih h

/-- **No halt inside a round.** Start a round's leftward sweep with a region `R` of at least 3 bit pairs (cells
`01` or `11`), anything `X` further left, and a block of n + 3 words. If the machine halts, it first reaches either
the end of the round (state E with only blank cells to the right) or a configuration whose left side is at most 8
cells followed by `X`. -/
theorem round_halts (R : List P) (hR : AllBits R) (h3 : 3 ≤ R.length) (n : Nat) (X : Tape)
    (hh : Halts trans ⟨cons true (cons true (rep (n + 3) [true, true, true, true, true, false, true, false]
      (lt R X))), cons false blank, .B⟩) :
    ∃ k c, steps k ⟨lt R X, rt (blk (n + 3) ++ [.o, .z]), .D⟩ = some c ∧ Exit X c := by
  have hs := sweep_left n (lt R X)
  rw [← rt_blk] at hs
  apply inv_halts cert_check (after_sweep R hR h3 (n + 2) X)
  obtain ⟨N, c', hN, hst⟩ := hh
  by_cases hle : 38 * n + 118 ≤ N
  · refine ⟨N - (38 * n + 118), c', ?_, hst⟩
    have := steps_add (b := N - (38 * n + 118)) hs
    rw [show 38 * n + 118 + (N - (38 * n + 118)) = N by omega] at this
    exact this.symm.trans hN
  · have h2 := steps_halt trans hN hst (38 * n + 118 - N - 1)
    rw [show N + (38 * n + 118 - N - 1 + 1) = 38 * n + 118 by omega] at h2
    have h3 := h2.symm.trans hs
    cases h3

end Round

end H151599
