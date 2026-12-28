import RoundMapCheck
import TM.GapQueueLong

/-!
# The round map of `RoundMap.lean` on a queue of gaps

A round (`rnd`) reads a few low digits of `v`, drops them, subtracts a small number and puts one new digit 1 on top.  That is
what `TM/GapQueue.lean` is for: `loc` is a round on a window of low digits, `loc_sound` says that it is the machine's
round whatever stands above the window, and a round then costs a few operations however long `v` is.

Now and then a round reads so far up that the subtraction borrows from the new top digit (a gap of about a third of `v`
comes down, about once each time `L` grows by the factor 2.5).  `loc` does not do that round.  `next` then puts the whole
number together, does the round with `rnd`, and starts a new queue (`whole`).

`runs_of_far`: if `k` rounds lead to a state with top digit at `n + 1` or higher, the machine makes `2^n` steps from blank
tape without halting.
-/

namespace H114477

namespace RoundMap

open TM TM.GapQueue

/-- `go` on a window of `L` digits (`L₀` before the round), before `x` is split; the left counter is `a` digits longer than
at the start of the round and has deficit `D`. -/
def walk (L₀ : Nat) : Nat → Bool → Nat → Nat → Nat → Nat → Nat → Loc Unit
  | 0, _, _, _, _, _, _ => .no
  | f + 1, p, c, a, D, L, x =>
    let i := low0 x
    let m := x >>> (i + 1)
    let L₁ := L - (i + 1)
    let D := 2 * (D + (2 ^ (i + 1) - 1 - c)) + 1
    if i < L ∧ (2 * m + 1) <<< i = x ∧ D < 2 ^ (L₀ + a) then
      if p then
        if i % 2 = 0 then
          if m + 1 < 2 ^ L₁ then walk L₀ f false 1 (a + 1 + (3 * (i / 2) + 1)) (D <<< (3 * (i / 2) + 1)) L₁ (m + 1) else .no
        else
          let v := D <<< (3 * (i / 2) + 3)
          if v ≤ m then .ok () (a + 1 + (3 * (i / 2) + 3)) L₁ (m - v) else .no
      else
        if i % 2 = 0 then walk L₀ f true 1 (a + 1 + 3 * (i / 2)) (D <<< (3 * (i / 2))) L₁ m
        else walk L₀ f false 0 (a + 1 + (3 * (i / 2) + 2)) (D <<< (3 * (i / 2) + 2)) L₁ m
    else .no

def loc (_ : Unit) (L w : Nat) : Loc Unit := if w + 1 < 2 ^ L then walk L 1000 false 1 0 0 L (w + 1) else .no

theorem above {i L m w : Nat} (Y : Nat) (hi : i < L) (e : (2 * m + 1) * 2 ^ i = w) :
    w + 2 ^ L * Y = (2 * (m + 2 ^ (L - (i + 1)) * Y) + 1) * 2 ^ i := by
  rw [← e, show 2 ^ L = 2 * 2 ^ (L - (i + 1)) * 2 ^ i by rw [← pow_succ', ← Nat.pow_add]; congr 1; omega]
  grind

theorem walk_ok (L₀ n : Nat) (hn : L₀ ≤ n + 1) (Y : Nat) : ∀ (f : Nat) (p : Bool) (c a D L x : Nat) {u : Unit} {P L' w' : Nat},
    c ≤ 1 → x < 2 ^ L → D < 2 ^ (n + a) → walk L₀ f p c a D L x = .ok u P L' w' →
    ∃ i m, x + 2 ^ L * Y = (2 * m + 1) * 2 ^ i ∧ ReachN (w' + 2 ^ L' * Y + 2 ^ (n + P) - (x + 2 ^ L * Y))
      (BC (n + a) (2 ^ (n + a) - 1 - D) (gp p c i m)) (Z (n + P) (w' + 2 ^ L' * Y + 2 ^ (n + P)))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | f + 1, p, c, a, D, L, x, u, P, L', w', hc, hx, hD, h => by
    unfold walk at h
    simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] at h
    generalize low0 x = i at h
    split at h
    case isFalse => cases h
    rename_i hcond
    obtain ⟨hi, he, hD1⟩ := hcond
    have hm : x / 2 ^ (i + 1) < 2 ^ (L - (i + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show L - (i + 1) + (i + 1) = L by omega]
      exact hx
    refine ⟨i, x / 2 ^ (i + 1) + 2 ^ (L - (i + 1)) * Y, above Y hi he, ?_⟩
    rw [above Y hi he]
    generalize x / 2 ^ (i + 1) = m at *
    have big : m + 2 ^ (L - (i + 1)) * Y + 1 ≤ (2 * (m + 2 ^ (L - (i + 1)) * Y) + 1) * 2 ^ i :=
      Nat.le_trans (show _ ≤ 2 * (m + 2 ^ (L - (i + 1)) * Y) + 1 by omega) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos i))
    have hle : 2 ^ (L₀ + a) ≤ 2 ^ (n + a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ' (n + a)] at hle
    have hD' : D + (2 ^ (i + 1) - 1 - c) < 2 ^ (n + a) := by omega
    have h1 := fill (n + a) D i (m + 2 ^ (L - (i + 1)) * Y) p c hc hD'
    generalize D + (2 ^ (i + 1) - 1 - c) = D at *
    have hlt : ∀ s, (2 * D + 1) * 2 ^ s < 2 ^ (n + a + 1 + s) := fun s => by
      have := le_push s hD'; have := Nat.two_pow_pos s; omega
    generalize (2 * (m + 2 ^ (L - (i + 1)) * Y) + 1) * 2 ^ i = X at *
    generalize hM : m + 2 ^ (L - (i + 1)) * Y = M at *
    rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2
    · have ei : 2 * (i / 2) = i := by omega
      simp only [hi2, ite_true] at h
      cases p with
      | true =>
        simp only [ite_true] at h
        split at h
        case isFalse => cases h
        rename_i hm1
        obtain ⟨i', m', h3, h6⟩ := walk_ok L₀ n hn Y f _ _ _ _ _ _ (by omega) hm1 (by simpa only [Nat.add_assoc] using hlt _) h
        rw [show m + 1 + 2 ^ (L - (i + 1)) * Y = M + 1 by omega] at h3 h6
        have h5 := r34 (i / 2) i' (Lw (n + a) (2 ^ (n + a) - 1 - D)) (z2 (rc m'))
        rw [← rc_ones, ← h3, Nat.add_sub_cancel, ei, ← Lw_push _ _ _ hD', ← Ew_one] at h5
        simp only [← Nat.add_assoc] at h5 h6 ⊢
        exact ((h1.trans' (reachN_of (n := 0) h5 (by omega))).trans' h6).mono (by omega)
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨i', m', h3, h6⟩ := walk_ok L₀ n hn Y f _ _ _ _ _ _ (by omega) hm (by simpa only [Nat.add_assoc] using hlt _) h
        rw [hM] at h3 h6
        have h5 := r1 (i / 2) (Lw (n + a) (2 ^ (n + a) - 1 - D)) (rc M)
        rw [ei, ← Lw_push _ _ _ hD'] at h5
        rw [← gp1_one, ← h3] at h6
        simp only [← Nat.add_assoc] at h5 h6 ⊢
        exact ((h1.trans' (reachN_of (n := 1) h5 (by omega))).trans' h6).mono (by omega)
    · have ei : 2 * (i / 2) + 1 = i := by omega
      simp only [hi2, show ¬ (1 : Nat) = 0 by omega, ite_false] at h
      cases p with
      | true =>
        simp only [ite_true] at h
        split at h
        case isFalse => cases h
        rename_i hv
        cases h
        have h5 := r5 (i / 2) (Lw (n + a) (2 ^ (n + a) - 1 - D)) (rc M)
        rw [ei, ← Lw_pushz _ _ _ hD'] at h5
        have hs := hlt (3 * (i / 2) + 3)
        have := Nat.mul_pos (show 0 < 2 * D + 1 by omega) (Nat.two_pow_pos (3 * (i / 2) + 3))
        have h7 := toZ (n + a + 1 + (3 * (i / 2) + 3)) _ M
          (show 2 ^ (n + a + 1 + (3 * (i / 2) + 3)) - (2 * D + 1) * 2 ^ (3 * (i / 2) + 3) < _ by omega)
        have h8 := (h1.trans' (reachN_of (n := 0) h5 (by omega))).trans' h7
        simp only [← Nat.add_assoc] at h8 hs hv ⊢
        rw [show m - (2 * D + 1) * 2 ^ (3 * (i / 2) + 3) + 2 ^ (L - (i + 1)) * Y + 2 ^ (n + a + 1 + 3 * (i / 2) + 3)
          = M + (2 ^ (n + a + 1 + 3 * (i / 2) + 3) - (2 * D + 1) * 2 ^ (3 * (i / 2) + 3)) by omega]
        exact h8.mono (by omega)
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨i', m', h3, h6⟩ := walk_ok L₀ n hn Y f _ _ _ _ _ _ (by omega) hm (by simpa only [Nat.add_assoc] using hlt _) h
        rw [hM] at h3 h6
        have h5 := r2 (i / 2) (Lw (n + a) (2 ^ (n + a) - 1 - D)) (rc M)
        rw [ei, ← Lw_push _ _ _ hD'] at h5
        rw [← gp0_zero, ← h3] at h6
        simp only [← Nat.add_assoc] at h5 h6 ⊢
        exact ((h1.trans' (reachN_of (n := 1) h5 (by omega))).trans' h6).mono (by omega)

/-- `Z L₁ v₁`, the state after 16 rounds from the start of `RoundMapCheck.lean`, all of `v` in the window. -/
def queue0 : GapQueue.St Unit :=
  let s := (rounds 4 (1, 2)).getD (0, 0)
  ⟨(), s.1, s.2, s.1 + 1, [], []⟩

theorem queue0_reached : ReachN 0 init (Z queue0.n queue0.w) :=
  ((show ReachN 0 init (Z 1 2) from ⟨38, by decide, RoundMap.start⟩).trans'
    (rounds_spec 4 (s := (1, 2)) (s' := (queue0.n, queue0.w)) (by decide +kernel))).mono (Nat.zero_le _)

/-- The machine reaches `Z n N`, in at least about `N` steps. -/
def At (_ : Unit) (N n : Nat) : Prop := 2 ^ n ≤ N ∧ ReachN (N - queue0.w) init (Z n N)

theorem loc_sound : Sound loc At := by
  intro u L w u' P L' w' Y n h hw hL _ hP _ hat
  obtain ⟨_, h1⟩ := hat
  refine ⟨Nat.le_add_left _ _, ?_⟩
  unfold loc at h
  split at h
  case isFalse => cases h
  rename_i hw1
  obtain ⟨i, m, h3, h2⟩ := walk_ok L n hL Y 1000 false 1 0 0 L (w + 1) (by omega) hw1 (Nat.two_pow_pos _) h
  refine (h1.trans' (ReachN.trans' (m := 1) ?_ h2)).mono (by omega)
  refine reachN_of (t := 8 * n + 6 * i + 11) ?_ (by omega)
  have h5 := turn n i (z2 (rc m))
  rw [← rc_ones, ← h3, ← Lw_zero, ← Lw_full, ← Ew_one] at h5
  rw [show w + 1 + 2 ^ L * Y - 1 = w + 2 ^ L * Y by omega] at h5
  exact h5

/-- Rounds with `rnd` on the whole number, until the top digit is digit `n` again. -/
def whole : Nat → Nat → Nat → Option (GapQueue.St Unit)
  | 0, _, _ => none
  | f + 1, n, v => match rnd n v with
    | some (n, v) => if 2 ^ n ≤ v ∧ v < 2 ^ (n + 1) then some ⟨(), n, v, n + 1, [], []⟩ else whole f n v
    | none => none

theorem whole_sound : ∀ (f n v : Nat) (s : GapQueue.St Unit), ReachN (v - queue0.w) init (Z n v) → whole f n v = some s →
    s.Ok ∧ At s.fl s.N s.n
  | 0, _, _, _, _, h => by cases h
  | f + 1, n, v, s, h1, h => by
    unfold whole at h
    split at h
    · rename_i n' v' hr
      have h2 := (h1.trans' (rnd_spec hr)).mono (n := v' - queue0.w) (by omega)
      split at h
      · rename_i hv
        cases h
        have e : GapQueue.St.N (⟨(), n', v', n' + 1, [], []⟩ : GapQueue.St Unit) = v' := by simp [St.N, St.q, hi]
        exact ⟨⟨hv.2, rfl⟩, by rw [e]; exact hv.1, by rw [e]; exact h2⟩
      · exact whole_sound f n' v' s h2 h
    · cases h

/-- One round on the queue, or a few on the whole number. -/
def next (s : GapQueue.St Unit) : Option (GapQueue.St Unit) :=
  match step2 loc 64 1 s with
  | some s' => some s'
  | none =>
    let s := grow 40 (grow 40 s)
    if s.front.isEmpty && s.back.isEmpty then whole 100 s.n s.w else none

theorem next_sound {s s' : GapQueue.St Unit} (h1 : s.Ok) (h2 : At s.fl s.N s.n) (h : next s = some s') :
    s'.Ok ∧ At s'.fl s'.N s'.n := by
  unfold next at h
  split at h
  · rename_i s1 hs
    cases h
    exact step2_sound loc_sound 64 1 s _ h1 h2 hs
  · obtain ⟨a1, a2, a3, a4⟩ := grow_sound 40 s h1
    obtain ⟨b1, b2, b3, b4⟩ := grow_sound 40 _ a1
    simp only at h
    split at h
    · rename_i he
      rw [← a4, ← b4, ← a3, ← b3] at h2
      generalize grow 40 (grow 40 s) = s1 at *
      obtain ⟨fl, n, w, L, f, b⟩ := s1
      simp only [Bool.and_eq_true, List.isEmpty_iff] at he
      obtain ⟨rfl, rfl⟩ := he
      have e : GapQueue.St.N (⟨fl, n, w, L, [], []⟩ : GapQueue.St Unit) = w := by simp [St.N, St.q, hi]
      rw [e] at h2
      exact whole_sound 100 n w s' h2.2 h
    · cases h

/-- `k` times `next`. -/
def many : Nat → GapQueue.St Unit → Option (GapQueue.St Unit)
  | 0, s => some s
  | k + 1, s => match next s with
    | some s' => many k s'
    | none => none

theorem many_sound : ∀ (k : Nat) (s s' : GapQueue.St Unit), s.Ok → At s.fl s.N s.n → many k s = some s' →
    s'.Ok ∧ At s'.fl s'.N s'.n
  | 0, s, s', h1, h2, h => by cases h; exact ⟨h1, h2⟩
  | k + 1, s, s', h1, h2, h => by
    unfold many at h
    split at h
    · rename_i s1 hs
      obtain ⟨a, b⟩ := next_sound h1 h2 hs
      exact many_sound k s1 s' a b h
    · cases h

/-- `k` rounds lead to a state with top digit at `n + 1` or higher. -/
def far (k n : Nat) : Bool :=
  match many k queue0 with
  | some s => decide (n + 1 ≤ s.n)
  | none => false

theorem runs_of_far {k n : Nat} (hn : queue0.n + 1 ≤ n) (h : far k n = true) : ∃ c, steps (2 ^ n) init = some c := by
  unfold far at h
  split at h
  · next s hs =>
    have h := of_decide_eq_true h
    obtain ⟨_, hN, t, ht, hr⟩ := many_sound k queue0 s ⟨by decide +kernel, rfl⟩
      ⟨by decide +kernel, queue0_reached.mono (by rw [show queue0.N = queue0.w from rfl, Nat.sub_self]; exact Nat.le_refl 0)⟩ hs
    have h1 := Nat.pow_le_pow_right (n := 2) (by omega) h
    have h2 := Nat.pow_le_pow_right (n := 2) (by omega) hn
    have h3 : queue0.w < 2 ^ (queue0.n + 1) := by decide +kernel
    rw [pow_succ'] at h1
    rw [show t = 2 ^ n + (t - 2 ^ n) by omega] at hr
    exact steps_le trans hr
  · cases h

end RoundMap

end H114477
#print axioms H114477.RoundMap.runs_of_far
