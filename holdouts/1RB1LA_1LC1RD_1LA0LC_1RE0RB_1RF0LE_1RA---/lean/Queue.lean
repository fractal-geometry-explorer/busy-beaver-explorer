import RoundMapCheck
import TM.GapQueueLong

/-!
# The round map of `RoundMap.lean` on a queue of gaps

A round (`rnd`) reads a few low digits of `m`, drops them, subtracts a small number and puts one new digit 1 on top.  That is
what `TM/GapQueue.lean` is for: `loc` is a round on a window of low digits, `loc_sound` says that it is the machine's
round whatever stands above the window, and a round then costs a few operations however long `m` is.

The left counter is kept as its deficit `D = 2^len - 1 - k`, which is small.  `runs_of_far`: if `k` rounds lead to a
state with top digit at `n + 1` or higher, the machine makes `2^n` steps from blank tape without halting.
-/

namespace H150065

namespace RoundMap

open TM TM.GapQueue

/-- The number of digits 0 at the end of `m > 0`.  Not proved: `walk` checks it. -/
def low0 (m : Nat) : Nat := (m ^^^ (m - 1)).log2

/-- The gaps of a round on the window `w` of `L` digits (`L₀` before the round), the left counter with deficit `D` and `a`
digits longer than at the start of the round. -/
def walk (L₀ : Nat) : Nat → Nat → Nat → Nat → Nat → Loc Unit
  | 0, _, _, _, _ => .no
  | f + 1, a, D, L, w =>
    let i := low0 w
    let m := w >>> (i + 1)
    let D := D + (2 ^ (i + 1) - 1)
    if i < L ∧ (2 * m + 1) <<< i = w ∧ D < 2 ^ (L₀ + 1 + a) then
      if i % 2 = 0 then
        let v := (2 * D + 1) <<< (5 * (i / 2))
        if v ≤ m then .ok () (a + 5 * (i / 2) + 3) (L - (i + 1)) (m - v) else .no
      else walk L₀ f (a + 5 * (i / 2) + 5) ((2 * D + 1) <<< (5 * (i / 2) + 4)) (L - (i + 1)) m
    else .no

def loc (_ : Unit) (L w : Nat) : Loc Unit := walk L 1000 0 0 L w

theorem above {i L m w : Nat} (Y : Nat) (hi : i < L) (e : (2 * m + 1) * 2 ^ i = w) :
    w + 2 ^ L * Y = (2 * (m + 2 ^ (L - (i + 1)) * Y) + 1) * 2 ^ i := by
  rw [← e, show 2 ^ L = 2 * 2 ^ (L - (i + 1)) * 2 ^ i by rw [← pow_succ', ← Nat.pow_add]; congr 1; omega]
  grind

theorem walk_ok (L₀ n : Nat) (hn : L₀ ≤ n + 1) (Y : Nat) : ∀ (f a D L w : Nat) {u : Unit} {P L' w' : Nat},
    w < 2 ^ L → D < 2 ^ (n + 2 + a) → walk L₀ f a D L w = .ok u P L' w' →
    ReachN (w' + 2 ^ L' * Y + 2 ^ (n + P) - (w + 2 ^ L * Y))
      (BC (n + 2 + a) (2 ^ (n + 2 + a) - 1 - D) (z4 (rc (w + 2 ^ L * Y)))) (Z (n + P + 1) (w' + 2 ^ L' * Y + 2 ^ (n + P)))
  | 0, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | f + 1, a, D, L, w, u, P, L', w', hw, hD, h => by
    unfold walk at h
    simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] at h
    generalize low0 w = i at h
    split at h
    · next hc =>
      obtain ⟨hi, he, hD1⟩ := hc
      have hm : w / 2 ^ (i + 1) < 2 ^ (L - (i + 1)) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show L - (i + 1) + (i + 1) = L by omega]
        exact hw
      rw [above Y hi he]
      generalize w / 2 ^ (i + 1) = m at *
      have hle : 2 ^ (L₀ + 1 + a) ≤ 2 ^ (n + 2 + a) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpi := Nat.two_pow_pos (i + 1)
      have hk : 2 ^ (n + 2 + a) - 1 - D < 2 ^ (n + 2 + a) := by omega
      have e1 : 2 * (2 ^ (n + 2 + a) - 1 - D - (2 ^ (i + 1) - 1)) + 1
          = 2 ^ (n + 2 + a + 1) - (2 * (D + (2 ^ (i + 1) - 1)) + 1) := by rw [pow_succ' (n + 2 + a)]; omega
      have big : m + 2 ^ (L - (i + 1)) * Y ≤ (2 * (m + 2 ^ (L - (i + 1)) * Y) + 1) * 2 ^ i :=
        Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos i))
      split at h
      · next hi2 =>
        split at h
        · next hv =>
          cases h
          have ei : 2 * (i / 2) = i := by omega
          have := gap_even (n + 2 + a) _ (i / 2) (m + 2 ^ (L - (i + 1)) * Y) hk (by rw [ei]; omega)
          rw [ei, e1, Nat.sub_mul, ← Nat.pow_add] at this
          have hv2 := Nat.mul_le_mul_right (2 ^ (5 * (i / 2)))
            (show 2 * (D + (2 ^ (i + 1) - 1)) + 1 ≤ 2 ^ (n + 2 + a + 1) by rw [pow_succ' (n + 2 + a)]; omega)
          rw [← Nat.pow_add] at hv2
          rw [show n + (a + 5 * (i / 2) + 3) = n + 2 + a + 1 + 5 * (i / 2) by omega]
          generalize (2 * (D + (2 ^ (i + 1) - 1)) + 1) * 2 ^ (5 * (i / 2)) = v at *
          generalize 2 ^ (n + 2 + a + 1 + 5 * (i / 2)) = t at *
          generalize 2 ^ (L - (i + 1)) * Y = y at *
          rw [show m - v + y + t = m + y + (t - v) by omega]
          exact this.mono (by omega)
        · cases h
      · next hi2 =>
        have ei : 2 * (i / 2) + 1 = i := by omega
        have h1 := gap_odd (n + 2 + a) _ (i / 2) (m + 2 ^ (L - (i + 1)) * Y) hk (by
          rw [show 2 * (i / 2) + 2 = i + 1 by omega]; omega)
        rw [ei, show 2 * (i / 2) + 2 = i + 1 by omega, e1, Nat.sub_mul, ← Nat.pow_add] at h1
        have hv2 := Nat.mul_le_mul_right (2 ^ (5 * (i / 2) + 4))
          (show 2 * (D + (2 ^ (i + 1) - 1)) + 1 + 1 ≤ 2 ^ (n + 2 + a + 1) by rw [pow_succ' (n + 2 + a)]; omega)
        rw [← Nat.pow_add, Nat.add_mul _ 1, Nat.one_mul] at hv2
        have hp4 := Nat.two_pow_pos (5 * (i / 2) + 4)
        have e2 : n + 2 + a + 1 + (5 * (i / 2) + 4) = n + 2 + (a + 5 * (i / 2) + 5) := by omega
        rw [e2] at h1 hv2
        have h2 := walk_ok L₀ n hn Y f _ _ _ _ hm (by omega) h
        rw [show 2 ^ (n + 2 + (a + 5 * (i / 2) + 5)) - 1 - (2 * (D + (2 ^ (i + 1) - 1)) + 1) * 2 ^ (5 * (i / 2) + 4)
          = 2 ^ (n + 2 + (a + 5 * (i / 2) + 5)) - (2 * (D + (2 ^ (i + 1) - 1)) + 1) * 2 ^ (5 * (i / 2) + 4) - 1 by omega] at h2
        exact (h1.trans' h2).mono (by omega)
    · cases h

/-- `Z L₁ m₁`, the state after 32 rounds from the start of `RoundMapCheck.lean`, all of `m` in the window. -/
def queue0 : GapQueue.St Unit :=
  ⟨(), 303, 16296287810675888690265326778928511357379477516725109182866286824657095846103937635305342462, 304, [], []⟩

theorem queue0_reached : ReachN 0 init (Z (queue0.n + 1) queue0.w) :=
  ((show ReachN 0 init (Z 8 72) from ⟨3065, by decide, RoundMap.start⟩).trans'
    (rounds_spec 5 (s := (8, 72)) (s' := (queue0.n + 1, queue0.w)) (by decide +kernel))).mono (Nat.zero_le _)

/-- The machine reaches `Z (n + 1) N`, in at least about `N` steps. -/
def At (_ : Unit) (N n : Nat) : Prop := 2 ^ n ≤ N ∧ ReachN (N - queue0.w) init (Z (n + 1) N)

theorem loc_sound : Sound loc At := by
  intro u L w u' P L' w' Y n h hw hL _ hP _ hat
  obtain ⟨_, h1⟩ := hat
  refine ⟨Nat.le_add_left _ _, ?_⟩
  have h2 := walk_ok L n hL Y 1000 0 0 L w hw (Nat.two_pow_pos _) h
  refine (h1.trans' (ReachN.trans' (m := 1) ?_ h2)).mono (by omega)
  refine reachN_of (t := 4 * (n + 1) + 9) ?_ (by omega)
  generalize w + 2 ^ L * Y = m
  unfold Z BC
  rw [show n + 2 + 0 = n + 1 + 1 by omega, Nat.sub_zero, Lw_zero, Lw_full, rc_step (2 * m), Nat.mul_mod_right,
    Nat.mul_div_right _ (by omega)]
  exact turn (n + 1) (rc m)

/-- `k` rounds lead to a state with top digit at `n + 1` or higher. -/
def far (k n : Nat) : Bool :=
  match run2 loc 64 k queue0 with
  | some s => decide (n + 1 ≤ s.n)
  | none => false

theorem runs_of_far {k n : Nat} (hn : queue0.n + 1 ≤ n) (h : far k n = true) : ∃ c, steps (2 ^ n) init = some c := by
  unfold far at h
  split at h
  · next s hs =>
    have h := of_decide_eq_true h
    obtain ⟨_, hN, t, ht, hr⟩ := run2_sound loc_sound 64 k queue0 s ⟨by decide, rfl⟩
      ⟨by decide +kernel, queue0_reached.mono (by rw [show queue0.N = queue0.w from rfl, Nat.sub_self]; exact Nat.le_refl 0)⟩ hs
    have h1 := Nat.pow_le_pow_right (n := 2) (by omega) h
    have h2 := Nat.pow_le_pow_right (n := 2) (by omega) hn
    have h3 : queue0.w < 2 ^ (queue0.n + 1) := by decide +kernel
    rw [pow_succ'] at h1
    rw [show t = 2 ^ n + (t - 2 ^ n) by omega] at hr
    exact steps_le trans hr
  · cases h

end RoundMap

end H150065
#print axioms H150065.RoundMap.runs_of_far
