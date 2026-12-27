import ListMap

/-!
# 1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE: what must happen before a halt

If the machine halts from blank tape, then before that a sweep opens on top of a 1 while the first block is exactly 2, or
is a 1 with an empty run or the end after it (`halt_needs`).  Until then the left list has only entries 0, 1 and 2, no 2 has
a 0 on top of it, and every block after the first has at least 3 cells (`Good`), and from such a state the map goes on.
-/

namespace H25624

open TM

/-- Entries at most 2, and no 2 with a 0 on top of it. -/
def Low : List Nat → Prop
  | [] => True
  | a :: w => a ≤ 2 ∧ (a = 0 → hd w ≤ 1) ∧ Low w

/-- Every block after the first has at least 3 cells. -/
def Wide (b : List Nat) : Prop := ∀ x ∈ tl b, 3 ≤ x

def Good : S → Prop
  | .E w b => Low w ∧ Wide b
  | .C x w b => x ≤ 1 ∧ Low w ∧ Wide b

/-- A sweep opened on a 1, with a first block 2, or 1 with nothing after it. -/
def Early (s : S) : Prop := ∃ w b, s = .C 1 w b ∧ (hd b = 2 ∨ hd b = 1 ∧ hd (tl b) = 0)

theorem Low.tl {w : List Nat} (h : Low w) : Low (tl w) := by
  cases w with
  | nil => exact h
  | cons a w => exact h.2.2

theorem Low.hd {w : List Nat} (h : Low w) : hd w ≤ 2 := by
  cases w with
  | nil => exact Nat.zero_le _
  | cons a w => exact h.1

theorem Low.next {w : List Nat} (h : Low w) (h0 : H25624.hd w = 0) : H25624.hd (H25624.tl w) ≤ 1 := by
  cases w with
  | nil => exact Nat.zero_le _
  | cons a w => exact h.2.1 h0

theorem Low.push {w : List Nat} (h : Low w) {x : Nat} (hx : x ≤ 1) : Low ((x + 1) :: w) := ⟨by omega, by omega, h⟩

theorem mem_tl {b : List Nat} {x : Nat} (h : x ∈ tl b) : x ∈ b := List.mem_of_mem_drop h

theorem Wide.tl {b : List Nat} (h : Wide b) : Wide (tl b) := fun x hx => h x (mem_tl hx)

theorem Wide.cons {b : List Nat} (h : Wide b) (a : Nat) : Wide (a :: H25624.tl b) := h

/-- The block after the first grows by 3. -/
theorem Wide.add {b : List Nat} (h : Wide b) (a : Nat) : Wide (a :: add3 b) := by
  intro x hx
  rcases List.mem_cons.1 (show x ∈ (H25624.hd b + 3) :: H25624.tl b from hx) with rfl | hx
  · omega
  · exact h x hx

/-- After an empty run there is nothing. -/
theorem Wide.nil {b : List Nat} (h : Wide b) (h0 : H25624.hd (H25624.tl b) = 0) : H25624.tl b = [] := by
  cases e : H25624.tl b with
  | nil => rfl
  | cons a c =>
    have := h a (by rw [e]; exact List.mem_cons_self ..)
    rw [e] at h0
    have : a = 0 := h0
    omega

theorem good_next (s : S) (h : Good s) (h1 : ¬ Early s) : ∃ s', next s = some s' ∧ Good s' := by
  cases s with
  | E w b =>
    obtain ⟨hw, hb⟩ := h
    show ∃ s', some (ret (hd (tl w)) (tl (tl w)) b (hd w)) = some s' ∧ Good s'
    refine ⟨_, rfl, ?_⟩
    have h2 := hw.hd
    match e : hd w with
    | 0 => exact ⟨hw.next e, hw.tl.tl, hb⟩
    | 1 => exact ⟨hw.tl.tl, hb.tl.add _⟩
    | 2 => exact ⟨hw.tl.tl, hb.add _⟩
    | j + 3 => omega
  | C x w b =>
    obtain ⟨hx, hw, hb⟩ := h
    show ∃ s', sweep' x w (tl b) (hd b) = some s' ∧ Good s'
    match e : hd b with
    | 0 => exact ⟨_, rfl, hw, hb.tl.tl.add _⟩
    | 1 =>
      by_cases e2 : hd (tl b) = 0
      · have h0 : x = 0 := by
          rcases Nat.lt_or_ge x 1 with h | h
          · omega
          · obtain rfl : x = 1 := by omega
            exact absurd ⟨w, b, rfl, .inr ⟨e, e2⟩⟩ h1
        subst h0
        have en := hb.nil e2
        refine ⟨_, sweep_edge _ _ _ e2 (by rw [en]; rfl), Nat.le_refl _, ⟨by omega, fun _ => Nat.le_refl _, hw.push hx⟩, ?_⟩
        exact hb.tl.tl.tl
      · obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero e2
        exact ⟨_, sweep_stop _ _ _ ha, hw.push hx, hb.tl.tl.add _⟩
    | 2 =>
      have h0 : x = 0 := by
        rcases Nat.lt_or_ge x 1 with h | h
        · omega
        · obtain rfl : x = 1 := by omega
          exact absurd ⟨w, b, rfl, .inl e⟩ h1
      subst h0
      exact ⟨_, rfl, Nat.zero_le _, ⟨by omega, fun _ => Nat.le_refl _, hw.push hx⟩, hb.tl⟩
    | r + 3 => exact ⟨_, rfl, Nat.zero_le _, hw.push hx, hb.cons _⟩

/-- **What a halt needs.** Before the machine halts from blank tape, a sweep opens on a 1 with a first block of exactly 2,
or of 1 with nothing after it. -/
theorem halt_needs (h : Halts trans init) : ∃ n s, orbit next (.E [] [3, 3]) n = some s ∧ Early s := by
  obtain ⟨n, hn⟩ := halts_iff.1 h
  refine Classical.byContradiction fun hc => ?_
  have : ∀ i, ∃ s, orbit next (.E [] [3, 3]) i = some s ∧ Good s := by
    intro i
    induction i with
    | zero => exact ⟨_, rfl, trivial, by intro x hx; rw [List.mem_singleton.1 (show x ∈ [3] from hx)]; exact Nat.le_refl _⟩
    | succ i ih =>
      obtain ⟨s, hs, hg⟩ := ih
      obtain ⟨s', h1, h2⟩ := good_next s hg (fun he => hc ⟨i, s, hs, he⟩)
      exact ⟨s', by show (orbit next _ i).bind next = _; rw [hs]; exact h1, h2⟩
  obtain ⟨s, hs, _⟩ := this n
  rw [hn] at hs
  cases hs

end H25624
