import Machine
import Parity

/-!
# No halt away from the left edge

Hand-written; the table is computed by `python3 regular/inside.py`, and nothing about it is trusted here.  Let the tape on the right
of the head be blank, and let the cells on its left be a row of the pairs 10 and 11, then anything.  In whatever state the machine
starts, it does not halt before the head goes left of that row (`no_halt_inside`).

The proof: 24 pairs (what the row on the left looks like near its end, state), and for each symbol the pairs that can follow when the
head has read it and leaves it to the right for good.  `Safe` says that the tape on the right never leads from there to a halt.
-/

namespace H60438

open TM

/-- What stands on the left: 0, 1 after a pair 10, 11; 2, 3 after the 1 that begins a pair (last whole pair 10, 11). -/
def nextK : Nat → Bool → Option Nat
  | 0, true => some 2
  | 1, true => some 3
  | 2, b | 3, b => some (if b then 1 else 0)
  | _, _ => none

/-- `Left m i l`: the m cells left of the head form a row of pairs of kind i; below them anything. -/
inductive Left : Nat → Nat → Tape → Prop
  | floor (i : Nat) (l : Tape) (h : i < 4) : Left 0 i l
  | push {m i j : Nat} {l : Tape} (b : Bool) (h : Left m i l) (hn : nextK i b = some j) : Left (m + 1) j (cons b l)

def num : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

/-- Bit t of entry 6 * i + state: t can follow; 24 is the halt. -/
def table : Bool → List Nat
  | false => [8192, 16384, 32768, 4194304, 131072, 4096, 524288, 1048576, 2097152, 1064960, 8388608, 262144,
      128, 256, 512, 512, 2048, 64, 128, 256, 512, 8, 2048, 64, 16777216]
  | true => [4194304, 65536, 16777216, 16384, 262144, 16777216, 1064960, 4194304, 16777216, 1048576, 1064960, 16777216,
      512, 1024, 8, 256, 128, 16777216, 8, 1024, 8, 256, 512, 16777216, 16777216]

def goes (b : Bool) (s t : Nat) : Bool := ((table b).getD s 0).testBit t

/-- `Path r s n t`: reading the first n cells of r leads from s to t. -/
inductive Path : Tape → Nat → Nat → Nat → Prop
  | nil (r : Tape) (s : Nat) : Path r s 0 s
  | cons {r : Tape} {s u t n : Nat} (h : goes (r 0) s u = true) (p : Path (tail r) u n t) : Path r s (n + 1) t

theorem path_inv {r : Tape} {s n t : Nat} (p : Path r s n t) :
    (n = 0 ∧ s = t) ∨ ∃ u k, n = k + 1 ∧ goes (r 0) s u = true ∧ Path (tail r) u k t := by
  cases p with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons h p => exact .inr ⟨_, _, rfl, h, p⟩

theorem num_lt (q : St) : num q < 6 := by cases q <;> decide

def Safe (r : Tape) (s : Nat) : Prop := ∀ n, ¬ Path r s n 24

theorem goes_lt {b : Bool} {s t : Nat} (h : goes b s t = true) : t < 25 := by
  have key : ∀ b : Bool, ∀ x ∈ table b, x < 2 ^ 25 := by decide
  have hx : (table b).getD s 0 < 2 ^ 25 := by
    rw [List.getD_eq_getElem?_getD]
    cases hs : (table b)[s]? with
    | none => decide
    | some x => exact key b x (List.mem_of_getElem? hs)
  apply Classical.byContradiction
  intro hc
  have : ((table b).getD s 0).testBit t = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
  exact absurd h (by unfold goes; rw [this]; decide)

/-- The table is right for a move to the right and for a halt. -/
def rightOK (i : Nat) (q : St) (b : Bool) : Bool :=
  match trans q b with
  | none => goes b (6 * i + num q) 24
  | some (w, .R, q') => match nextK i w with
    | some j => goes b (6 * i + num q) (6 * j + num q')
    | none => goes b (6 * i + num q) 24
  | some (_, .L, _) => true

/-- The table is closed under a move to the left onto a cell a. -/
def leftOK (i : Nat) (q : St) (b a : Bool) : Bool :=
  match trans q b, nextK i a with
  | some (w, .L, q'), some j => (List.range 25).all fun s => !goes a (6 * i + num q') s ||
      (List.range 25).all fun t => !goes w s t || goes b (6 * j + num q) t
  | _, _ => true

theorem right_ok : ∀ i < 4, ∀ q ∈ [St.A, .B, .C, .D, .E, .F], ∀ b, rightOK i q b = true := by decide

set_option maxRecDepth 100000 in
theorem left_ok : ∀ i < 4, ∀ q ∈ [St.A, .B, .C, .D, .E, .F], ∀ b a, leftOK i q b a = true := by decide +kernel

theorem mem_all (q : St) : q ∈ [St.A, .B, .C, .D, .E, .F] := by cases q <;> decide

theorem halt_stays (b : Bool) : goes b 24 24 = true := by cases b <;> decide

theorem left_lt {m i : Nat} {l : Tape} (h : Left m i l) : i < 4 := by
  cases h with
  | floor _ _ h => exact h
  | push b h hn =>
    unfold nextK at hn
    split at hn <;> simp at hn <;> (try split at hn) <;> omega

/-- The head in state q with m cells of the row on its left. -/
def Good (m : Nat) (c : Config) : Prop := ∃ i, Left m i c.l ∧ Safe c.r (6 * i + num c.st)

theorem safe_tail {r : Tape} {s u : Nat} (h : Safe r s) (hg : goes (r 0) s u = true) : Safe (tail r) u :=
  fun n p => h (n + 1) (.cons hg p)

theorem no_halt_now {m : Nat} {c : Config} (h : Good m c) : trans c.st (c.r 0) ≠ none := by
  obtain ⟨i, hl, hs⟩ := h
  intro ht
  have := right_ok i (left_lt hl) c.st (mem_all _) (c.r 0)
  simp only [rightOK, ht] at this
  exact hs 1 (.cons this (.nil _ _))

theorem good_right {m : Nat} {c : Config} {w : Bool} {q : St} (h : Good m c)
    (ht : trans c.st (c.r 0) = some (w, .R, q)) : Good (m + 1) ⟨cons w c.l, tail c.r, q⟩ := by
  obtain ⟨i, hl, hs⟩ := h
  have := right_ok i (left_lt hl) c.st (mem_all _) (c.r 0)
  simp only [rightOK, ht] at this
  cases hn : nextK i w with
  | none => simp only [hn] at this; exact absurd (.cons this (.nil _ _)) (hs 1)
  | some j => simp only [hn] at this; exact ⟨j, .push w hl hn, safe_tail hs this⟩

theorem good_left {m : Nat} {c : Config} {w : Bool} {q : St} (h : Good (m + 1) c)
    (ht : trans c.st (c.r 0) = some (w, .L, q)) :
    Good m ⟨tail c.l, cons (c.l 0) (cons w (tail c.r)), q⟩ := by
  obtain ⟨l, r, st⟩ := c
  obtain ⟨j, hl, hs⟩ := h
  simp only at hl hs ht
  cases hl with
  | @push _ i _ l a hl hn =>
    have ok := left_ok i (left_lt hl) st (mem_all _) (r 0) a
    simp only [leftOK, ht, hn, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at ok
    have close : ∀ s t, goes a (6 * i + num q) s = true → goes w s t = true → goes (r 0) (6 * j + num st) t = true := by
      intro s t h1 h2
      rcases ok s (goes_lt h1) with h | h
      · simp [h1] at h
      · rcases h t (goes_lt h2) with h | h
        · simp [h2] at h
        · exact h
    refine ⟨i, by simpa using hl, ?_⟩
    intro n p
    rcases path_inv p with ⟨_, h24⟩ | ⟨u, k, _, h1, p⟩
    · have h24 : 6 * i + num q = 24 := h24
      have := num_lt q; have := left_lt hl; omega
    · rcases path_inv p with ⟨_, rfl⟩ | ⟨v, k, _, h2, p⟩
      · exact hs 1 (.cons (close _ _ h1 (halt_stays w)) (.nil _ _))
      · exact hs _ (.cons (close _ _ h1 h2) p)

theorem good_above {m m' : Nat} {c c' : Config} (h : Above m c m' c') (hg : Good m c) : Good m' c' := by
  induction h with
  | refl => exact hg
  | right _ ht ih => exact good_right (ih hg) ht
  | left _ ht ih => exact good_left (ih hg) ht

theorem blank_safe : ∀ s < 24, Safe TM.blank s := by
  have key : ∀ s < 24, ∀ t < 25, goes false s t = true → t < 24 := by decide +kernel
  intro s hs n p
  have : ∀ r : Tape, r = TM.blank → ∀ s t n, Path r s n t → s < 24 → t < 24 := by
    intro r hr s t n p
    induction p with
    | nil => exact id
    | @cons r s u t n h p ih =>
      subst hr
      exact fun hs => ih (by funext i; rfl) (key s hs u (goes_lt h) h)
  exact absurd (this _ rfl _ _ _ p hs) (by omega)

/-- A row of pairs 1b, the last pair next to the head, on top of the tape L. -/
def row : List Bool → Tape → Tape
  | [], L => L
  | b :: bs, L => cons b (cons true (row bs L))

theorem row_left (bs : List Bool) (L : Tape) : ∃ i, i < 2 ∧ Left (2 * bs.length) i (row bs L) := by
  induction bs with
  | nil => exact ⟨0, by omega, .floor 0 L (by omega)⟩
  | cons b bs ih =>
    obtain ⟨i, hi, h⟩ := ih
    have h1 : nextK i true = some (i + 2) := by
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
    have h2 : nextK (i + 2) b = some (if b then 1 else 0) := by
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
    refine ⟨if b then 1 else 0, by cases b <;> simp, ?_⟩
    have := Left.push b (Left.push true h h1) h2
    rwa [show 2 * (b :: bs).length = 2 * bs.length + 1 + 1 by simp; omega]

/-- The same with any tape on the right that is safe for the state and for each kind of row. -/
theorem no_halt_safe {bs : List Bool} {L R : Tape} {q : St} (hr : ∀ i < 2, Safe R (6 * i + num q)) {m : Nat} {c : Config}
    (h : Above (2 * bs.length) ⟨row bs L, R, q⟩ m c) : trans c.st (c.r 0) ≠ none := by
  obtain ⟨i, hi, hl⟩ := row_left bs L
  exact no_halt_now (good_above h ⟨i, hl, hr i hi⟩)

/-- With blank tape on the right and a row of pairs on the left, the machine does not halt before the head goes left of that row:
in every state q, for every row bs, whatever stands left of it. -/
theorem no_halt_inside (bs : List Bool) (L : Tape) (q : St) {m : Nat} {c : Config}
    (h : Above (2 * bs.length) ⟨row bs L, TM.blank, q⟩ m c) : trans c.st (c.r 0) ≠ none := by
  exact no_halt_safe (fun i hi => blank_safe _ (by have := num_lt q; omega)) h

end H60438

#print axioms H60438.no_halt_inside
