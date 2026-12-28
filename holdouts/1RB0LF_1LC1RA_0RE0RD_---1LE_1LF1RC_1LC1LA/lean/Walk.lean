import ClosedMap
import TM.EndsWalk

/-!
# 1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA: many resets at once

In the closed form `G` (`ClosedMap.lean`) a reset of the block `1^t` depends on `t` modulo 4 and on the number `s` of the last doubling round, which
is found by comparing `t` with a power of two.  Next to `t` we keep `y = 2^(s+2)`.  While `2 y < t < 4 y` a reset is one affine map of `(t, y)`, and
above `4 y` the number `y` is doubled.  So the last digits and the leading digits of `t` decide many resets, which together are one affine map
(`TM/EndsWalk.lean`).  The machine halts only from blocks a little longer than `4 y`, where the comparison is made on the exact numbers.
-/

set_option autoImplicit false

namespace H165234

open TM

/-- A reset between `2 y` and `4 y`, and the doubling of `y`.  For `s ≥ 2^38` nothing is decided. -/
def ends : EndsWalk.Map Nat where
  w := 2
  c := 2 ^ 40
  step s i _ :=
    if s < 2 ^ 38 then
      ⟨1, -4, ⟨s + 1, ⟨1, 0, 0, 2, 0, 0⟩, 0⟩,
        if i = 0 then ⟨s, ⟨3, 0, 0, 2, 2, 0⟩, 1⟩ else if i = 2 then ⟨s, ⟨3, 0, 0, 2, 6, 0⟩, 1⟩
        else ⟨s, ⟨1, 4, 0, 2, 2 * s - 3 + 4 * ((s + i / 2) % 2 : Nat), 0⟩, 1⟩⟩
    else ⟨0, 0, ⟨s, .one, 0⟩, ⟨s, .one, 0⟩⟩

/-- The machine comes from blank tape to the block `1^x`, with `y = 2^(s+2)` below `x / 2`. -/
def At (s : Nat) (x y : Int) : Prop :=
  ∃ t : Nat, x = t ∧ y = (2 ^ (s + 2) : Nat) ∧ 2 * 2 ^ (s + 2) + 1 ≤ t ∧ ∃ n, steps n init = some (Zc t)

theorem four_le (s : Nat) : 4 ≤ 2 ^ (s + 2) := by
  have := two_pow_gt s; rw [Nat.pow_add]; omega

theorem at_next {s t t' : Nat} {x' y' : Int} (h : 2 * 2 ^ (s + 2) + 1 ≤ t) {n : Nat} (hn : steps n init = some (Zc t)) (hG : G t = some t')
    (hx : x' = t') (hy : y' = (2 ^ (s + 2) : Nat)) (h' : 2 * 2 ^ (s + 2) + 1 ≤ t') : At s x' y' := by
  have f := four_le s
  have hs := G_sem (t := t) (by omega)
  rw [hG] at hs
  obtain ⟨a, ha⟩ := hs
  exact ⟨t', hx, hy, h', _, steps_seq trans hn ha⟩

theorem at_double {s t : Nat} {x' y' : Int} {n : Nat} (hn : steps n init = some (Zc t)) (hx : x' = t) (hy : y' = 2 * (2 ^ (s + 2) : Nat))
    (h : 4 * 2 ^ (s + 2) + 1 ≤ t) : At (s + 1) x' y' := by
  have e : 2 ^ (s + 1 + 2) = 2 * 2 ^ (s + 2) := by rw [show s + 1 + 2 = s + 2 + 1 by omega, Nat.pow_succ]; omega
  exact ⟨t, hx, by rw [e, hy]; omega, by omega, n, hn⟩

theorem stop_eq {e s : Nat} (h1 : 2 ^ (s + 2) ≤ e) (h2 : e + s + 2 ≤ 2 * 2 ^ (s + 2)) : stop e = s := by
  have f := four_le s
  obtain ⟨g1, g2⟩ := stop_spec (e := e) (by omega)
  rcases Nat.lt_trichotomy (stop e) s with h | h | h
  · have := Nat.pow_le_pow_right (n := 2) (by omega) (show stop e + 3 ≤ s + 2 by omega)
    omega
  · exact h
  · have := g2 s h
    rw [show s + 3 = s + 2 + 1 by omega, Nat.pow_succ] at this
    omega

theorem G_odd {t s : Nat} (ho : t % 2 = 1) (h1 : 2 * 2 ^ (s + 2) + 1 ≤ t) (h2 : t + 2 * s + 20 ≤ 4 * 2 ^ (s + 2)) :
    G t = some ((t + 11) / 2 + s + 2 * 2 ^ (s + 2) - 7 + 2 * (((t + 11) / 2 + s) % 2)) := by
  unfold G
  rw [ite_eq_right (by omega)]
  simp only
  rw [stop_eq (s := s) (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem rem4 (a : Nat) : ((a : Int) % 2 ^ 2).toNat = a % 4 := by
  rw [show ((2 : Int) ^ 2) = 4 by decide]; omega

theorem rule : EndsWalk.Rule ends At where
  hi := by
    rintro s x y ⟨t, rfl, rfl, ht, n, hn⟩ S hS hc
    simp only [ends, rem4] at hS hc
    split at hS
    · subst hS
      simp only at hc ⊢
      refine ⟨t, 2 * (2 ^ (s + 2) : Nat), ?_, ?_, at_double hn rfl rfl (by omega)⟩
      · simp only [LeadWalk.Aff.fst]; omega
      · simp only [LeadWalk.Aff.snd]; omega
    · subst hS; simp only at hc; omega
  lo := by
    rintro s x y ⟨t, rfl, rfl, ht, n, hn⟩ S hS hc
    simp only [ends, rem4] at hS hc
    have f := four_le s
    split at hS
    · next hs =>
      subst hS
      simp only at hc ⊢
      generalize hB : 2 ^ (s + 2) = B at *
      split
      · refine ⟨(3 * (t / 2) + 1 : Nat), B, ?_, ?_, at_next (by rw [hB]; exact ht) hn (t' := 3 * (t / 2) + 1) ?_ rfl (by rw [hB]) (by rw [hB]; omega)⟩
        · simp only [LeadWalk.Aff.fst]; omega
        · simp only [LeadWalk.Aff.snd]; omega
        · unfold G; rw [ite_eq_left (by omega)]; congr 1; omega
      split
      · refine ⟨(3 * (t / 2) + 3 : Nat), B, ?_, ?_, at_next (by rw [hB]; exact ht) hn (t' := 3 * (t / 2) + 3) ?_ rfl (by rw [hB]) (by rw [hB]; omega)⟩
        · simp only [LeadWalk.Aff.fst]; omega
        · simp only [LeadWalk.Aff.snd]; omega
        · unfold G; rw [ite_eq_left (by omega)]; congr 1; omega
      · have hG := G_odd (t := t) (s := s) (by omega) (by rw [hB]; exact ht) (by rw [hB]; omega)
        rw [hB] at hG
        refine ⟨_, B, ?_, ?_, at_next (by rw [hB]; exact ht) hn hG rfl (by rw [hB]) (by rw [hB]; omega)⟩
        · simp only [LeadWalk.Aff.fst]; omega
        · simp only [LeadWalk.Aff.snd]; omega
    · subst hS; simp only at hc; omega

/-- One step on exact numbers. -/
def one (s : Nat) (x y : Int) : Option (Nat × Int × Int) :=
  if 4 * y + 1 ≤ x then some (s + 1, x, 2 * y) else
  match G x.toNat with
  | none => none
  | some t => if 2 * y + 1 ≤ t then some (s, t, y) else none

theorem one_ok (s : Nat) (x y : Int) (s' : Nat) (x' y' : Int) (h : At s x y) (h1 : one s x y = some (s', x', y')) : At s' x' y' := by
  obtain ⟨t, rfl, rfl, ht, n, hn⟩ := h
  simp only [one, Int.toNat_natCast] at h1
  split at h1
  · next hc => cases h1; exact at_double hn rfl rfl (by omega)
  split at h1
  · cases h1
  · next hG =>
    split at h1
    · next hc => cases h1; exact at_next ht hn hG rfl rfl (by omega)
    · cases h1

/-- The next even block, after at most `n` resets. -/
def even : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, t => if t % 2 = 0 then some t else match G t with
    | none => none
    | some t' => even n t'

theorem even_reach : ∀ n t t', 6 ≤ t → even n t = some t' → 6 ≤ t' ∧ t' % 2 = 0 ∧ ∃ k, steps k (Zc t) = some (Zc t') := by
  intro n
  induction n with
  | zero => intro t t' _ h; cases h
  | succ n ih =>
    intro t t' ht h
    simp only [even] at h
    split at h
    · next he => cases h; exact ⟨ht, he, 0, rfl⟩
    split at h
    · cases h
    · next t₁ hG =>
      have hg := G_grows ht hG
      have hs := G_sem ht
      rw [hG] at hs
      obtain ⟨a, ha⟩ := hs
      obtain ⟨h1, h2, k, hk⟩ := ih t₁ t' (by omega) h
      exact ⟨h1, h2, _, steps_seq trans ha hk⟩

/-- Jumps from the block `1^44` until the block length has more than `B` binary digits; the reset of the next even block takes at least `10^E`
steps. -/
def far (E r B n : Nat) : Bool := match EndsWalk.run ends r one B n 2 44 16 with
  | none => false
  | some (_, x, _) => match even 200 x.toNat with
    | none => false
    | some t => let q := (t - 4) / 4; decide (10 ^ E ≤ 12 * (q * q))

theorem no_halt_of_far {E r B n : Nat} (h : far E r B n = true) : ∃ c, steps (10 ^ E) init = some c := by
  unfold far at h
  split at h
  · cases h
  next s x y hr =>
  split at h
  · cases h
  next t' he =>
  have h := of_decide_eq_true h
  obtain ⟨n₀, hn₀⟩ := blank_44
  have h0 : At 2 44 16 := ⟨44, rfl, rfl, by decide, n₀, hn₀⟩
  obtain ⟨⟨t, rfl, -, ht, n₁, hn₁⟩, -, -⟩ := EndsWalk.run_sound rule one_ok B _ _ _ _ _ _ _ h0 hr
  have f := four_le s
  rw [Int.toNat_natCast] at he
  obtain ⟨h1, h2, k, hk⟩ := even_reach _ _ _ (by omega) he
  obtain ⟨m, hm, c, hc⟩ := even_long h1 h2
  have hd := steps_seq trans (steps_seq trans hn₁ hk) hc
  generalize 10 ^ E = K at h ⊢
  rw [show n₁ + k + m = K + (n₁ + k + m - K) by omega] at hd
  exact steps_le trans hd

end H165234

#print axioms H165234.no_halt_of_far
