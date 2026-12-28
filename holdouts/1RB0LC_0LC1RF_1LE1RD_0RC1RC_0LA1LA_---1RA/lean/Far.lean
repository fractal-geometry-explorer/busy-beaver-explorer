import Orbit
import TM.EndsWalk

/-!
# 1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA: many passes at once

A pass of the map (`next`, `Map.lean`) reads `a` modulo 4 and `b` modulo 2, and for even `b` it compares `a` and `b`.  So the last digits and the
leading digits of the two numbers decide many passes, which together are one affine map (`TM/EndsWalk.lean`).  `far` follows the orbit from `U(4, 3)`
in this way and then counts the steps of one more pass.
-/

set_option autoImplicit false

namespace H13743

open TM

def Tag.other : Tag → Tag
  | .U => .V
  | .V => .U

/-- The constants that depend on the letter. -/
def Tag.c0 : Tag → Nat
  | .U => 16
  | .V => 20

def Tag.c1 : Tag → Nat
  | .U => 6
  | .V => 8

/-- The map for large numbers.  `b` odd: `a ↦ (3a + 16 or 20)/2`, `b ↦ b - 5` for `a = 0 mod 4`; `a ↦ (3a + 10)/2` and the letter changes for
`a = 2 mod 4`.  `b` even: the smaller number is subtracted. -/
def ends : EndsWalk.Map Tag where
  w := 2
  c := 7
  step s i j :=
    if j % 2 = 1 then
      let B : EndsWalk.Br Tag := if i = 0 then ⟨s, ⟨3, 0, 0, 2, s.c0, -10⟩, 1⟩ else ⟨s.other, ⟨3, 0, 0, 2, 10, 0⟩, 1⟩
      ⟨0, 1, B, B⟩
    else ⟨-1, 1, ⟨s, ⟨3, 0, -1, 1, s.c1, -3⟩, 0⟩, ⟨s.other, ⟨0, 3, 1, -1, 4, -1⟩, 0⟩⟩

/-- The machine comes from blank tape to the event `(s, x, y)`. -/
def At (s : Tag) (x y : Int) : Prop :=
  ∃ a b : Nat, x = a ∧ y = b ∧ a % 2 = 0 ∧ 2 ≤ a ∧ 1 ≤ b ∧ ∃ n, steps n init = some (Ev s a b)

/-- A pass, with the next event known. -/
theorem at_next {s s' : Tag} {a b a' b' : Nat} {x' y' : Int} (h2 : a % 2 = 0) (ha : 2 ≤ a) (hb : 1 ≤ b) {n : Nat} (hn : steps n init = some (Ev s a b))
    (hne : ¬ (a % 4 = 0 ∧ b = 1))
    (h : ∀ r, next s a b = some r → r.1 = s' ∧ r.2.1 = a' ∧ r.2.2.1 = b') (h2' : a' % 2 = 0) (ha' : 2 ≤ a') (hb' : 1 ≤ b')
    (hx : x' = a') (hy : y' = b') : At s' x' y' := by
  have hs := next_isSome s a b h2 ha hb hne
  cases e : next s a b with
  | none => rw [e] at hs; cases hs
  | some r =>
    obtain ⟨h3, h4, h5⟩ := h r e
    have h6 := next_sound s a b r e
    rw [h3, h4, h5] at h6
    exact ⟨a', b', hx, hy, h2', ha', hb', _, steps_seq trans hn h6⟩

theorem pick {α : Type} {p : Prop} [Decidable p] {a b r : α} (h : (if p then a else b) = r) : (p ∧ a = r) ∨ b = r := by
  split at h
  · next hp => exact Or.inl ⟨hp, h⟩
  · exact Or.inr h

/-- Go through the branches of `next`: each is excluded by the sizes and remainders, or gives the wanted numbers. -/
macro "nextpick" h:ident : tactic => `(tactic| (
  repeat (
    rcases pick $h with ⟨c, h1⟩ | h2
    · cases h1
      first
        | (exfalso; omega)
        | (refine ⟨rfl, ?_, ?_⟩ <;> simp only [Tag.c0, Tag.c1] <;> omega)
    clear $h
    have $h := h2
    clear h2)
  cases ($h)))

theorem big_odd0 {s : Tag} {a b : Nat} (ha : a % 4 = 0) (hb : b % 2 = 1) (hb' : 7 ≤ b) (r) (h : next s a b = some r) :
    r.1 = s ∧ r.2.1 = (3 * a + s.c0) / 2 ∧ r.2.2.1 = b - 5 := by
  cases s <;> simp only [next, nextU, nextV] at h <;> nextpick h

theorem big_odd2 {s : Tag} {a b : Nat} (ha : a % 4 = 2) (hb : b % 2 = 1) (r) (h : next s a b = some r) :
    r.1 = s.other ∧ r.2.1 = (3 * a + 10) / 2 ∧ r.2.2.1 = b := by
  cases s <;> simp only [next, nextU, nextV] at h <;> nextpick h

theorem big_hi {s : Tag} {a b : Nat} (ha : a % 2 = 0) (ha' : 2 ≤ a) (hb : b % 2 = 0) (hb' : a + 7 ≤ b) (r) (h : next s a b = some r) :
    r.1 = s ∧ r.2.1 = 3 * a + s.c1 ∧ r.2.2.1 = b - a - 3 := by
  cases s <;> simp only [next, nextU, nextV] at h <;> nextpick h

theorem big_lo {s : Tag} {a b : Nat} (ha : a % 2 = 0) (hb : b % 2 = 0) (hb1 : 1 ≤ b) (hb' : b + 7 ≤ a) (r) (h : next s a b = some r) :
    r.1 = s.other ∧ r.2.1 = 3 * b + 4 ∧ r.2.2.1 = a - b - 1 := by
  cases s <;> simp only [next, nextU, nextV] at h <;> nextpick h

theorem rem4 (a : Nat) : ((a : Int) % 2 ^ 2).toNat = a % 4 := by
  rw [show ((2 : Int) ^ 2) = 4 by decide]; omega

theorem rule : EndsWalk.Rule ends At where
  hi := by
    rintro s x y ⟨a, b, rfl, rfl, h2, ha, hb, n, hn⟩ S hS hc
    simp only [ends, rem4] at hS hc
    split at hS
    · next hj =>
      subst hS
      simp only at hc ⊢
      split
      · next hi =>
        refine ⟨((3 * a + s.c0 : Nat) / 2 : Nat), (b - 5 : Nat), ?_, ?_, ?_⟩
        · cases s <;> simp only [LeadWalk.Aff.fst, Tag.c0] <;> omega
        · simp only [LeadWalk.Aff.snd]; omega
        · exact at_next h2 ha hb hn (by omega) (big_odd0 hi (by omega) (by omega)) (by cases s <;> simp only [Tag.c0] <;> omega) (by cases s <;> simp only [Tag.c0] <;> omega) (by omega) rfl rfl
      · next hi =>
        refine ⟨((3 * a + 10) / 2 : Nat), b, ?_, ?_, ?_⟩
        · simp only [LeadWalk.Aff.fst]; omega
        · simp only [LeadWalk.Aff.snd]; omega
        · exact at_next h2 ha hb hn (by omega) (big_odd2 (by omega) (by omega)) (by omega) (by omega) hb rfl rfl
    · next hj =>
      subst hS
      simp only at hc ⊢
      refine ⟨(3 * a + s.c1 : Nat), (b - a - 3 : Nat), ?_, ?_, ?_⟩
      · cases s <;> simp only [LeadWalk.Aff.fst, Tag.c1] <;> omega
      · simp only [LeadWalk.Aff.snd]; omega
      · exact at_next h2 ha hb hn (by omega) (big_hi h2 ha (by omega) (by omega)) (by cases s <;> simp only [Tag.c1] <;> omega) (by cases s <;> simp only [Tag.c1] <;> omega) (by omega) rfl rfl
  lo := by
    rintro s x y ⟨a, b, rfl, rfl, h2, ha, hb, n, hn⟩ S hS hc
    simp only [ends, rem4] at hS hc
    split at hS
    · subst hS; simp only at hc; omega
    · subst hS
      simp only at hc ⊢
      refine ⟨(3 * b + 4 : Nat), (a - b - 1 : Nat), ?_, ?_, ?_⟩
      · simp only [LeadWalk.Aff.fst]; omega
      · simp only [LeadWalk.Aff.snd]; omega
      · exact at_next h2 ha hb hn (by omega) (big_lo h2 (by omega) hb (by omega)) (by omega) (by omega) (by omega) rfl rfl

/-- One pass on exact numbers. -/
def one (s : Tag) (x y : Int) : Option (Tag × Int × Int) :=
  let a := x.toNat
  let b := y.toNat
  match next s a b with
  | none => none
  | some (s', a', b', _) => if a' % 2 = 0 ∧ 2 ≤ a' ∧ 1 ≤ b' then some (s', a', b') else none

theorem one_ok (s : Tag) (x y : Int) (s' : Tag) (x' y' : Int) (h : At s x y) (h1 : one s x y = some (s', x', y')) : At s' x' y' := by
  obtain ⟨a, b, rfl, rfl, h2, ha, hb, n, hn⟩ := h
  simp only [one, Int.toNat_natCast] at h1
  split at h1
  · cases h1
  · next hf =>
    split at h1
    · next hc => cases h1; exact ⟨_, _, rfl, rfl, hc.1, hc.2.1, hc.2.2, _, steps_seq trans hn (next_sound _ _ _ _ hf)⟩
    · cases h1

/-- Jumps from `U(4, 3)` until both numbers have more than `B` binary digits; then one more pass takes at least `10^E` steps. -/
def far (E r B n : Nat) : Bool := match EndsWalk.run ends r one B n .U 4 3 with
  | none => false
  | some (s, x, y) => match next s x.toNat y.toNat with
    | none => false
    | some (_, _, _, t) => decide (10 ^ E ≤ t)

theorem no_halt_of_far {E r B n : Nat} (h : far E r B n = true) : ∃ c, steps (10 ^ E) init = some c := by
  unfold far at h
  split at h
  · cases h
  next s x y hr =>
  split at h
  · cases h
  next s' a' b' t hf =>
  have h := of_decide_eq_true h
  have h0 : At .U 4 3 := ⟨4, 3, rfl, rfl, by omega, by omega, by omega, 118, init_U⟩
  obtain ⟨⟨a, b, rfl, rfl, -, -, -, n₀, hn₀⟩, -, -⟩ := EndsWalk.run_sound rule one_ok B _ _ _ _ _ _ _ h0 hr
  simp only [Int.toNat_natCast] at hf
  have hd := steps_seq trans hn₀ (next_sound _ _ _ _ hf)
  simp only at hd
  generalize 10 ^ E = k at h ⊢
  rw [show n₀ + t = k + (n₀ + t - k) by omega] at hd
  exact steps_le trans hd

end H13743

#print axioms H13743.no_halt_of_far
