import LettersSet
import TM.Sync

/-!
# 1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA: the tape stays a word over 100, 1010, 1110

`word_at_left_end`: whenever the run from blank tape is in state E on a 0 with nothing but blank cells to the left, the cells right of the
head are a word over the letters `100`, `1010` and `1110`, followed by `101`, `111` or `1` and blank tape (`Word`).  So the letters seen in the
run (`c/letters.cpp`) are there for ever.  `halt_at_left_end`: a halt comes only in state D with nothing but blank cells to the left.

The proof is a closed set of tapes given by two automata, 15 states for the cells left of the head and 51 for those right of it, with 485
situations.  The right automaton reads letters from the far end, allowing up to 4 cells near the head that fit no letter yet; the
left one was computed from it (`py/letters_set.py`).  The kernel checks the set.
-/

namespace H154458

open TM TM.DfaPair

namespace Letters

def num : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

/-- The set. -/
def mem (s : St) (h : Bool) (ql qr : Nat) : Bool := bits.testBit (((num s * 2 + h.toNat) * far.n + ql) * near.n + qr)

/-- The only exits are the halts. -/
def exit (s : St) (h : Bool) (_ _ : Nat) : Bool := (trans s h).isNone

theorem closed : closedX trans far near (farPreds.getD · []) (nearPreds.getD · []) mem exit [.A, .B, .C, .D, .E, .F] = true := by
  decide +kernel

/-- Words over the three letters, with one of three ends and blank tape after it. -/
inductive Word : List Bool → Prop
  | tail {t : List Bool} (n : Nat) (h : t ∈ [[true, false, true], [true, true, true], [true]]) : Word (t ++ List.replicate n false)
  | letter {a w : List Bool} (h : a ∈ [[true, false, false], [true, false, true, false], [true, true, true, false]]) (hw : Word w) :
      Word (a ++ w)

/-- The items of a state of the right automaton (`itemTable`). -/
def items (q : Nat) : List (Option (List Bool)) := itemTable.getD q []

/-- What an item says about the cells `w`. -/
def Fits (w : List Bool) : Option (List Bool) → Prop
  | none => ∃ n, w = List.replicate n false
  | some a => Word (a ++ w)

/-- The item `j` after the cell `b` follows from the item `i` before it. -/
def follows (b : Bool) (j i : Option (List Bool)) : Bool :=
  match i, j with
  | none, none => !b
  | none, some a => [[true, false, true], [true, true, true], [true]].contains (a ++ [b])
  | some a', some a => a' == a ++ [b] || (a' == [] && [[true, false, false], [true, false, true, false], [true, true, true, false]].contains (a ++ [b]))
  | some _, none => false

theorem fits_step {b : Bool} {w : List Bool} {i j : Option (List Bool)} (h : follows b j i = true) (hi : Fits w i) : Fits (b :: w) j := by
  cases i with
  | none =>
    obtain ⟨n, rfl⟩ := hi
    cases j with
    | none => simp only [follows, Bool.not_eq_true'] at h; exact ⟨n + 1, by rw [h]; rfl⟩
    | some a =>
      have := Word.tail n (List.contains_iff_mem.1 h)
      simpa [Fits] using this
  | some a' =>
    cases j with
    | none => cases h
    | some a =>
      simp only [follows, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with rfl | ⟨rfl, h⟩
      · simpa [Fits] using hi
      · have := Word.letter (List.contains_iff_mem.1 h) hi
        simpa [Fits] using this

theorem items_ok : (allBelow (fun q => [false, true].all fun b =>
    (items (near.next q b)).all fun j => (items q).any fun i => follows b j i) near.n) = true := by decide +kernel

theorem near_ok : near.ok = true := by decide +kernel

theorem far_ok : far.ok = true := by decide +kernel

theorem fits_cls : ∀ w : List Bool, ∀ j ∈ items (near.cls w), Fits w j
  | [], j, h => by
    have : j = none := by
      have e : items (near.cls []) = [none] := by decide +kernel
      rw [e] at h
      simpa using h
    subst this
    exact ⟨0, rfl⟩
  | b :: w, j, h => by
    have h1 := allBelow_spec items_ok (near.cls w) (cls_lt near_ok w)
    have h2 := List.all_eq_true.1 (List.all_eq_true.1 h1 b (by cases b <;> simp)) j h
    obtain ⟨i, hi, hf⟩ := List.any_eq_true.1 h2
    exact fits_step hf (fits_cls w i hi)

theorem all_states : ∀ s : St, s ∈ [St.A, .B, .C, .D, .E, .F] := by intro s; cases s <;> decide

/-- The set holds the configuration after 5 steps. -/
theorem inv_start : ∃ c, steps 5 init = some c ∧ Inv far near mem c := by
  have h : (fsteps 5 (FCfg.blank .A)).elim false (fun c => mem c.st (c.r.headD false) (far.cls c.l) (near.cls c.r.tail)) = true := by
    decide +kernel
  cases hc : fsteps 5 (FCfg.blank .A) with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    refine ⟨c.toCfg, blank_reaches trans hc, far.cls c.l, near.cls c.r.tail, ⟨c.l, rfl, rfl⟩, ⟨c.r.tail, app_tail c.r, rfl⟩, ?_⟩
    have e : c.toCfg.r 0 = c.r.headD false := app_head c.r
    rw [e]
    exact h

/-- The run never leaves the set. -/
theorem inv_steps : ∀ (n : Nat) {c d : Config}, Inv far near mem c → steps n c = some d → Inv far near mem d
  | 0, c, d, hc, h => by
    simp only [steps_zero, Option.some.injEq] at h
    exact h ▸ hc
  | n + 1, c, d, hc, h => by
    rcases inv_stepX all_states closed hc with ⟨_, _, _, _, _, he⟩ | ⟨c', h1, h2⟩
    · have : step c = none := by
        simp only [exit, Option.isNone_iff_eq_none] at he
        simp [step, TM.step, he]
      simp [steps, TM.steps, show TM.step trans c = none from this] at h
    · rw [show steps (n + 1) c = steps n c' from steps_succ_of_step trans n h1] at h
      exact inv_steps n h2 h

theorem inv_run {n : Nat} {c : Config} (h : steps (5 + n) init = some c) : Inv far near mem c := by
  obtain ⟨d, h1, h2⟩ := inv_start
  have e : steps (5 + n) init = (steps 5 init).bind (steps n) := TM.Sync.steps_add trans 5 n init
  rw [e, h1] at h
  exact inv_steps n h2 h

theorem left_test : (allBelow (fun qr => !mem .E false 0 qr || (items qr).contains (some [])) near.n) = true := by decide +kernel

/-- 0 on the blank state, 1 on the others. -/
def rank (q : Nat) : Nat := if q = 0 then 0 else 1

theorem rank_ok : far.rankOk 1 rank = true := by decide +kernel

theorem halt_test : (allBelow (fun ql => allBelow (fun qr => !mem .D false ql qr || ql == 0) near.n) far.n) = true := by decide +kernel

end Letters

open Letters in
/-- **The tape at the left end is a word over `100`, `1010`, `1110`**, at every step from the fifth on. -/
theorem word_at_left_end {n : Nat} {c : Config} (h : steps (5 + n) init = some c) (hs : c.st = .E) (hl : c.l = blank) (h0 : c.r 0 = false) :
    ∃ w, Word w ∧ tail c.r = app w blank := by
  obtain ⟨ql, qr, h1, h2, h3⟩ := inv_run h
  have e : ql = 0 := Is.unique far_ok h1 ⟨[], hl, rfl⟩
  subst e
  have h4 := allBelow_spec left_test qr (h2.lt near_ok)
  rw [hs, h0] at h3
  rw [h3] at h4
  obtain ⟨w, hw, rfl⟩ := h2
  exact ⟨w, by simpa [Fits] using fits_cls w (some []) (List.contains_iff_mem.1 (by simpa using h4)), hw⟩

open Letters in
/-- **A halt comes only at a new left end**: in state D on a 0, with nothing but blank cells to the left. -/
theorem halt_at_left_end (h : HaltsFromBlank) : ∃ n c, steps n init = some c ∧ c.st = .D ∧ c.r 0 = false ∧ c.l = blank := by
  obtain ⟨d, h1, h2⟩ := inv_start
  obtain ⟨m, e, h3, h4⟩ := h
  have hm : 5 ≤ m := by
    apply Classical.byContradiction
    intro hlt
    obtain ⟨k, hk⟩ : ∃ k, 5 = m + (k + 1) := ⟨5 - m - 1, by omega⟩
    have := steps_halt trans h3 h4 k
    rw [← hk] at this
    rw [show TM.steps trans 5 init = steps 5 init from rfl, h1] at this
    cases this
  obtain ⟨n, rfl⟩ : ∃ n, m = 5 + n := ⟨m - 5, by omega⟩
  obtain ⟨ql, qr, a1, a2, a3⟩ := inv_run h3
  have hδ : trans e.st (e.r 0) = none := by
    unfold TM.step at h4
    cases hx : trans e.st (e.r 0) with
    | none => rfl
    | some x => rw [hx] at h4; obtain ⟨w, dir, s⟩ := x; cases dir <;> cases h4
  have hD : e.st = .D ∧ e.r 0 = false := by
    revert hδ
    cases e.st <;> cases e.r 0 <;> simp [trans]
  have t := allBelow_spec (allBelow_spec halt_test ql (a1.lt far_ok)) qr (a2.lt near_ok)
  rw [hD.1, hD.2] at a3
  rw [a3] at t
  have hq : ql = 0 := by simpa using t
  subst hq
  obtain ⟨w, hw, hl⟩ := length_le far_ok rank_ok a1 (by decide)
  have : w = [] := List.eq_nil_of_length_eq_zero (by have : rank 0 = 0 := rfl; omega)
  subst this
  exact ⟨5 + n, e, h3, hD.1, hD.2, hw⟩

end H154458
