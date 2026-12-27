import TM.DfaPairExit

/-!
# Machines that can halt only at an end of their tape

An automaton reads each half tape from its blank far end toward the head.  Only blank tape is in its state 0, and some states hold one
word of at most `near` cells each.  If the set of situations the automata give is closed, and every halt in it has such a state on
one side, then at a halt from blank tape at most `near` cells lie between the head and the blank tape on that side
(`Cert.sound`).  With `near = 0` all cells on that side are 0.  The certificates are in `BlankSideCerts.lean`, written by `tools/haltside/blankside.py`.
-/

namespace BlankSide

open TM TM.DfaPair

/-- States are numbered from A = 0. -/
abbrev St := Fin 6

/-- The transition table of a machine given in the standard text form, `1RB---_...`. -/
def table (text : String) : St → Bool → Option (Bool × Dir × St) :=
  let a := text.toList.toArray
  fun s b =>
    let i := 7 * s.val + if b then 3 else 0
    if a.getD i '-' == '-' then none
    else some (a.getD i '0' == '1', if a.getD (i + 1) 'R' == 'R' then .R else .L, Fin.ofNat 6 ((a.getD (i + 2) 'A').toNat - 65))

/-- All cells of a half tape beyond the first `n` are 0. -/
def BlankBeyond (n : Nat) (t : Tape) : Prop := ∀ i, n ≤ i → t i = false

/-- The machine from blank tape halts only in configurations where all cells beyond the `n` next to the head are 0, on the left
(allowed if `left`) or on the right (allowed if `right`). -/
def HaltsNearEnd (text : String) (n : Nat) (left right : Bool) : Prop :=
  ∀ (k : Nat) (c : Cfg St), steps (table text) k (blankCfg 0) = some c → step (table text) c = none →
    (left = true ∧ BlankBeyond n c.l) ∨ (right = true ∧ BlankBeyond n (tail c.r))

/-- With `n = 0` the side is all blank. -/
theorem blankBeyond_zero {t : Tape} : BlankBeyond 0 t ↔ t = blank :=
  ⟨fun h => funext fun i => h i (Nat.zero_le i), fun h i _ => by rw [h]; rfl⟩

structure Cert where
  text : String
  near : Nat
  left : Bool
  right : Bool
  autoL : String
  shortL : List (Nat × Nat)
  autoR : String
  shortR : List (Nat × Nat)

/-- The length of the words of a state, for the listed states and state 0; `far` for all others. -/
def size (short : List (Nat × Nat)) (far : Nat) (q : Nat) : Nat :=
  if q = 0 then 0 else (short.lookup q).getD far

theorem size_zero (short : List (Nat × Nat)) (far : Nat) : size short far 0 = 0 := by simp [size]

def exit (δ : St → Bool → Option (Bool × Dir × St)) (c : Cert) (s : St) (h : Bool) (ql qr : Nat) : Bool :=
  (δ s h).isNone &&
    ((c.left && decide (size c.shortL (c.near + 1) ql ≤ c.near)) || (c.right && decide (size c.shortR (c.near + 1) qr ≤ c.near)))

/-- Every cell put on a half tape raises the size `f` by one, unless the size is above `n` afterwards or the tape stays blank. -/
def sizesOk (A : Dfa) (n : Nat) (f : Nat → Nat) : Bool :=
  allBelow (fun q => [false, true].all fun b =>
    (q == 0 && !b) || decide (n < f (A.next q b)) || decide (f q + 1 ≤ f (A.next q b))) A.n

def Cert.ok (c : Cert) : Bool :=
  let L := Dfa.ofString c.autoL
  let R := Dfa.ofString c.autoR
  let δ := table c.text
  let ex := exit δ c
  sizesOk L c.near (size c.shortL (c.near + 1)) && sizesOk R c.near (size c.shortR (c.near + 1)) &&
    runX δ L R (List.finRange 6) (·.val) ex 0 0 (fun _ => true) (tableX δ L R (List.finRange 6) (·.val) (Fin.ofNat 6) ex 0 0)

theorem beyond_of_size {A : Dfa} (hA : A.ok = true) {n : Nat} {f : Nat → Nat} (h0 : f 0 = 0) (h : sizesOk A n f = true) :
    ∀ w, f (A.cls w) ≤ n → BlankBeyond (f (A.cls w)) (app w blank)
  | [], _ => fun _ _ => rfl
  | b :: w, e => by
    have h1 := List.all_eq_true.1 (allBelow_spec h (A.cls w) (cls_lt hA w)) b (by cases b <;> simp)
    simp only [Dfa.cls] at e ⊢
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h1
    rcases h1 with (⟨hq, rfl⟩ | h1) | h1
    · have e0 : A.next (A.cls w) false = A.cls w := by
        simp only [Dfa.ok, Bool.and_eq_true, beq_iff_eq] at hA
        rw [hq]; exact hA.1.2
      rw [e0] at e ⊢
      have ih := beyond_of_size hA h0 h w e
      rw [hq, h0] at ih ⊢
      intro i _
      cases i with
      | zero => rfl
      | succ i => exact ih i (Nat.zero_le i)
    · omega
    · have ih := beyond_of_size hA h0 h w (by omega)
      intro i hi
      cases i with
      | zero => omega
      | succ i => exact ih i (by omega)

theorem Is.beyond {A : Dfa} (hA : A.ok = true) {n : Nat} {f : Nat → Nat} (h0 : f 0 = 0) (h : sizesOk A n f = true) {t : Tape} {q : Nat}
    (ht : Is A t q) (hq : f q ≤ n) : BlankBeyond n t := by
  obtain ⟨w, rfl, rfl⟩ := ht
  exact fun i hi => beyond_of_size hA h0 h w hq i (Nat.le_trans hq hi)

/-- A run passes a halting configuration only at its end. -/
theorem halt_unique {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} : ∀ {n m : Nat} {c d e : Cfg Q},
    steps δ n c = some d → step δ d = none → steps δ m c = some e → step δ e = none → d = e
  | 0, 0, _, _, _, h1, _, h3, _ => by cases h1; cases h3; rfl
  | 0, m + 1, _, _, _, h1, h2, h3, _ => by cases h1; simp [steps, h2] at h3
  | n + 1, 0, _, _, _, h1, _, h3, h4 => by cases h3; simp [steps, h4] at h1
  | n + 1, m + 1, c, _, _, h1, h2, h3, h4 => by
    cases h : step δ c with
    | none => simp [steps, h] at h1
    | some x =>
      rw [steps_succ_of_step δ _ h] at h1 h3
      exact halt_unique h1 h2 h3 h4

theorem Cert.sound (c : Cert) (h : c.ok = true) : HaltsNearEnd c.text c.near c.left c.right := by
  intro k d h1 h2
  simp only [Cert.ok, Bool.and_eq_true] at h
  obtain ⟨⟨hL, hR⟩, H⟩ := h
  obtain ⟨okL, okR⟩ := runX_ok H
  obtain ⟨m, e, -, h3, ql, qr, hl, hr, -, hx⟩ := runX_exit List.mem_finRange H ⟨k, d, h1, h2⟩
  simp only [exit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hx
  have h4 : step (table c.text) e = none := by simp only [step, hx.1]
  cases halt_unique h1 h2 h3 h4
  rcases hx.2 with ⟨hs, hq⟩ | ⟨hs, hq⟩
  · exact .inl ⟨hs, Is.beyond okL (size_zero _ _) hL hl hq⟩
  · exact .inr ⟨hs, Is.beyond okR (size_zero _ _) hR hr hq⟩

end BlankSide
