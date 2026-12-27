import Count
import TM.GapQueue

/-!
# A fast version of the macro map: `1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE`

One rebuild (`mac` in `RebuildComplete.lean`, `nextS` in `Orbit.lean`) either copies the up-counter N and adds a digit
1 at the top, or reads some low digits of N, moves the rest down over them, changes the low end by a small number and
writes one new digit 1 at the top.  `loc` is that step on a window of low digits; `loc_sound` proves that it agrees
with `nextS` whatever stands above the window.  So `TM/GapQueue.lean` can run the map with a queue, in constant time
per rebuild on average.

`far` ends such a run at a state that is copied next, where `copy_lasts` (`Count.lean`) gives at least 2^n further
steps.
-/

set_option linter.unusedVariables false

namespace H14216
open TM TM.GapQueue

local notation "rf" => List.replicate

/-! ## The walk does not look above the digits it needs -/

theorem p0_append (Z : List Bool) : ∀ (N : List Bool) (p : Nat × List Bool), p0 N = some p →
    p0 (N ++ Z) = some (p.1, p.2 ++ Z)
  | [], p, h => by simp [p0] at h
  | false :: N, p, h => by simp only [p0, Option.some.injEq] at h; subst h; rfl
  | true :: N, p, h => by
    cases h1 : p0 N with
    | none => simp [p0, h1] at h
    | some q =>
      simp only [p0, h1, Option.map_some, Option.some.injEq] at h; subst h
      simp only [List.cons_append, p0, p0_append Z N q h1, Option.map_some]

theorem pz_append (Z : List Bool) : ∀ (N : List Bool) (p : Nat × List Bool), pz N = some p →
    pz (N ++ Z) = some (p.1, p.2 ++ Z)
  | [], p, h => by simp [pz] at h
  | true :: N, p, h => by simp only [pz, Option.some.injEq] at h; subst h; rfl
  | false :: N, p, h => by
    cases h1 : pz N with
    | none => simp [pz, h1] at h
    | some q =>
      simp only [pz, h1, Option.map_some, Option.some.injEq] at h; subst h
      simp only [List.cons_append, pz, pz_append Z N q h1, Option.map_some]

theorem pj_append (Z : List Bool) : ∀ (N : List Bool) (p : Nat × Nat × List Bool), pj N = some p →
    pj (N ++ Z) = some (p.1, p.2.1, p.2.2 ++ Z)
  | [], p, h => by simp [pj] at h
  | false :: N, p, h => by
    cases h1 : pz N with
    | none => simp [pj, h1] at h
    | some q =>
      simp only [pj, h1, Option.map_some, Option.some.injEq] at h; subst h
      simp only [List.cons_append, pj, pz_append Z N q h1, Option.map_some]
  | true :: N, p, h => by
    cases h1 : pj N with
    | none => simp [pj, h1] at h
    | some q =>
      simp only [pj, h1, Option.map_some, Option.some.injEq] at h; subst h
      simp only [List.cons_append, pj, pj_append Z N q h1, Option.map_some]

/-- The result `r` with `Z` above it. -/
def RdRes.above (r : RdRes) (Z : List Bool) : RdRes := { r with T := r.T ++ Z }

theorem rd_append (Z : List Bool) : ∀ (m m' : Nat) (f : Bool) (A T : List Bool) (r : RdRes), m ≤ m' →
    rd m f A T = some r → rd m' f A (T ++ Z) = some (r.above Z) := by
  intro m
  induction m with
  | zero => intro m' f A T r _ h; simp [rd] at h
  | succ m ih =>
    intro m' f A T r hm h
    obtain ⟨k, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩
    have hk : m ≤ k := by omega
    simp only [rd] at h
    split at h
    · rename_i hA
      cases T with
      | nil => simp at h
      | cons x T1 =>
        cases hp : pj T1 with
        | none => simp [hp] at h
        | some p =>
          simp only [hp, Option.map_some, Option.some.injEq] at h; subst h
          simp only [List.cons_append, rd, hA, ite_true, pj_append Z T1 p hp, Option.map_some]; rfl
    · rename_i hA
      split at h
      · rename_i T2
        cases h2 : rd m true [] T2 with
        | none => simp [h2] at h
        | some r' =>
          simp only [h2, Option.map_some, Option.some.injEq] at h; subst h
          simp only [List.cons_append, rd, hA, ite_false, ih k true [] T2 r' hk h2, Option.map_some]; rfl
      · rename_i T1
        split at h
        · rename_i z T2 hp
          have hp' := pz_append Z T1 _ hp
          cases h2 : rd m true (true :: rf z false) T2 with
          | none => cases f <;> simp [h2] at h
          | some r' =>
            have h3 := ih k true (true :: rf z false) T2 r' hk h2
            simp only [List.cons_append, rd, hA, ite_false, hp', h3, Option.map_some]
            simp only [h2, Option.map_some] at h
            split at h
            · rename_i h0
              rw [ite_eq_left h0]
              cases f <;> (simp at h; subst h; rfl)
            · rename_i h0
              rw [ite_eq_right h0]
              simp only [Option.some.injEq] at h; subst h; rfl
        · cases h
      · rename_i y T1
        cases hp : pj T1 with
        | none => simp [hp] at h
        | some p =>
          simp only [hp, Option.map_some, Option.some.injEq] at h; subst h
          simp only [List.cons_append, rd, hA, ite_false, pj_append Z T1 p hp, Option.map_some]; rfl
      · cases h

/-! ## One rebuild on the window -/

/-- The reading of an eat, from flag b and the digits `l`. -/
def rdOf (b : Bool) (m : Nat) (l : List Bool) : Option RdRes :=
  match b with
  | true => rd m false [] l
  | false => match p0 l with
    | some p => rd m false (rf (p.1 + 1) false) p.2
    | none => none

theorem rdOf_append (Z : List Bool) {b : Bool} {m m' : Nat} {l : List Bool} {r : RdRes} (hm : m ≤ m')
    (h : rdOf b m l = some r) : rdOf b m' (l ++ Z) = some (r.above Z) := by
  cases b with
  | true => exact rd_append Z m m' _ _ _ r hm h
  | false =>
    simp only [rdOf] at h ⊢
    cases hp : p0 l with
    | none => simp [hp] at h
    | some p => simp only [hp] at h; rw [p0_append Z l p hp]; exact rd_append Z m m' _ _ _ r hm h

/-- One rebuild on the window; the flags are (a, b). -/
def loc (f : Bool × Bool) (L w : Nat) : Loc (Bool × Bool) :=
  let l := bitsOf L w
  if f.1 then
    match rdOf f.2 (L + 1) l with
    | some r => match abOf r.H with
      | some f' =>
        let c := val (r.A ++ true :: r.T) + r.C
        let d := 2 ^ r.P + r.M
        if 3 ≤ r.T.length ∧ d ≤ c then .ok f' r.P (r.A.length + 1 + r.T.length) (c - d) else .no
      | none => .no
    | none => .no
  else if (if f.2 then (pj l).isSome else (p0 l).isSome) then .ok (true, f.2) 1 L w else .no

theorem bitsOf_split : ∀ (l m x Z : Nat), x < 2 ^ l → bitsOf (l + m) (x + 2 ^ l * Z) = bitsOf l x ++ bitsOf m Z
  | 0, m, x, Z, h => by obtain rfl : x = 0 := by simpa using h
                        simp [bitsOf]
  | l + 1, m, x, Z, h => by
    rw [Nat.pow_succ] at h
    have e : 2 ^ (l + 1) * Z = 2 * (2 ^ l * Z) := by rw [Nat.pow_succ]; grind
    have ih := bitsOf_split l m (x / 2) Z (by omega)
    rw [show l + 1 + m = (l + m) + 1 by omega, e]
    simp only [bitsOf, List.cons_append]
    rw [show (x + 2 * (2 ^ l * Z)) / 2 = x / 2 + 2 ^ l * Z by omega, ih,
      show (x + 2 * (2 ^ l * Z)) % 2 = x % 2 by omega]

/-- The machine gets from the V = 0 moment of s0 to that of the state (a, b, N, n). -/
def At (f : Bool × Bool) (N n : Nat) : Prop := Reach (mc s0) (mc (f.1, f.2, bitsOf (n + 1) N, n))

theorem at_next {f f' : Bool × Bool} {N N' n n' : Nat}
    (hn : nextS (f.1, f.2, bitsOf (n + 1) N, n) = some (f'.1, f'.2, bitsOf (n' + 1) N', n')) (h : At f N n) :
    At f' N' n' := by
  obtain ⟨-, t, -, ht⟩ := nextS_plus (f.1, f.2, bitsOf (n + 1) N, n) _
    (show (bitsOf (n + 1) N).length ≤ n + 1 by simp [length_bitsOf]) hn
  exact h.trans ⟨t, ht⟩

theorem loc_sound : Sound loc At := by
  intro fl L w fl' p L' w' Z n h hw hL hZ hp hL' hat
  obtain ⟨a, b⟩ := fl
  have hN : bitsOf (n + 1) (w + 2 ^ L * Z) = bitsOf L w ++ bitsOf (n + 1 - L) Z := by
    have := bitsOf_split L (n + 1 - L) w Z hw
    rwa [show L + (n + 1 - L) = n + 1 by omega] at this
  have hvZ : val (bitsOf (n + 1 - L) Z) = Z := val_bitsOf _ _ hZ
  have hlN : (bitsOf L w ++ bitsOf (n + 1 - L) Z).length = n + 1 := by simp [length_bitsOf]; omega
  have hvN : val (bitsOf L w ++ bitsOf (n + 1 - L) Z) = w + 2 ^ L * Z := by
    rw [val_append, hvZ, length_bitsOf, val_bitsOf _ _ hw]
  refine at_next ?_ hat
  simp only [hN]
  cases a with
  | true =>
    simp only [loc, ite_true] at h
    split at h
    · rename_i r hr
      split at h
      · rename_i f' hf
        split at h
        · rename_i hc
          simp only [Loc.ok.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          have hr' := rdOf_append (bitsOf (n + 1 - L) Z) (show L + 1 ≤ n + 1 + 1 by omega) hr
          have hm : mac true b n (bitsOf L w ++ bitsOf (n + 1 - L) Z) =
              eatRes n (r.above (bitsOf (n + 1 - L) Z)) := by
            cases b with
            | true => simp only [mac, hlN]; simp only [rdOf] at hr'; rw [hr']; rfl
            | false =>
              simp only [mac, hlN]; simp only [rdOf] at hr'
              split at hr'
              · rename_i q hq; rw [hq]; simp only [Option.bind_some]; rw [hr']; rfl
              · cases hr'
          have ht : 3 ≤ (r.T ++ bitsOf (n + 1 - L) Z).length := by rw [List.length_append]; omega
          simp only [nextS, hm, eatRes, RdRes.above, ht, ite_true, hf, Option.some.injEq, Prod.mk.injEq, true_and,
            and_true]
          congr 1
          have e1 : val (r.A ++ true :: (r.T ++ bitsOf (n + 1 - L) Z)) =
              val (r.A ++ true :: r.T) + 2 ^ (r.A.length + 1 + r.T.length) * Z := by
            rw [show r.A ++ true :: (r.T ++ bitsOf (n + 1 - L) Z) = (r.A ++ true :: r.T) ++ bitsOf (n + 1 - L) Z by simp,
              val_append, hvZ]
            simp [Nat.add_assoc, Nat.add_comm 1]
          have e2 : 2 ^ r.P * (2 ^ n - 1) + 2 ^ r.P = 2 ^ (n + r.P) := by
            have := Nat.two_pow_pos n
            rw [Nat.pow_add, Nat.mul_comm (2 ^ n), ← Nat.mul_succ]; congr 1; omega
          have := hc.2
          rw [e1, ← e2]
          generalize 2 ^ (r.A.length + 1 + r.T.length) * Z = u
          generalize 2 ^ r.P * (2 ^ n - 1) = v at *
          generalize 2 ^ r.P = x at *
          omega
        · cases h
      · cases h
    · cases h
  | false =>
    have hc : (if b then (pj (bitsOf L w)).isSome else (p0 (bitsOf L w)).isSome) = true := by
      cases hc : (if b then (pj (bitsOf L w)).isSome else (p0 (bitsOf L w)).isSome) with
      | true => rfl
      | false => simp [loc, hc] at h
    simp only [loc, hc, Bool.false_eq_true, ite_false, ite_true, Loc.ok.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have hm : mac false b n (bitsOf L w ++ bitsOf (n + 1 - L) Z) =
        some (hdrAB true b, n + 1, w + 2 ^ L * Z + 2 ^ (n + 1), 0) := by
      cases b with
      | true =>
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hc
        simp only [mac, pj_append _ _ q hq, Option.map_some, hvN]; rfl
      | false =>
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hc
        simp only [mac, p0_append _ _ q hq, Option.map_some, hvN]; rfl
    have hf : abOf (hdrAB true b) = some (true, b) := by cases b <;> decide
    simp only [nextS, hm, hf, Nat.sub_zero]

/-! ## A run from s0 -/

/-- The state s0, all of N in the window. -/
def start : GapQueue.St (Bool × Bool) := ⟨(true, false), 24, 16747404, 25, [], []⟩

/-- The next rebuild is a copy from header `01101010101`. -/
def copies (s : GapQueue.St (Bool × Bool)) : Bool :=
  !s.fl.1 && !s.fl.2 && decide (4 ≤ s.n) && (p0 (bitsOf s.L s.w)).isSome

/-- `k` rebuilds from s0, then on to a state that is copied next; the answer says whether n is at least `n` there. -/
def far (k n : Nat) : Bool :=
  match run loc 1000 k start with
  | some s => match seek loc 1000 copies 1000 s with
    | some s => decide (n ≤ s.n)
    | none => false
  | none => false

theorem start_at : start.Ok ∧ At start.fl start.N start.n := ⟨⟨by decide, rfl⟩, 0, rfl⟩

theorem far_sound {k n : Nat} (h : far k n = true) : Lasts (2 ^ n) (mc s0) := by
  unfold far at h
  split at h
  · rename_i s1 h1
    split at h
    · rename_i s2 h2
      have hn := of_decide_eq_true h
      obtain ⟨a1, a2⟩ := run_sound loc_sound 1000 k start s1 start_at.1 start_at.2 h1
      obtain ⟨⟨b1, b2⟩, b4, b5⟩ := seek_sound loc_sound 1000 copies 1000 s1 s2 a1 a2 h2
      obtain ⟨⟨c1, c2⟩, m, w, L, f, b⟩ := s2
      simp only [copies, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at b5
      obtain ⟨⟨⟨rfl, rfl⟩, b6⟩, b7⟩ := b5
      refine Lasts.after b4 ?_
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp b7
      have hN := bitsOf_split L (m + 1 - L) w (hi (f ++ b.reverse)) b1
      simp only [St.q] at b2
      rw [show L + (m + 1 - L) = m + 1 by omega] at hN
      obtain ⟨t, ht, c, hc⟩ := copy_lasts m (bitsOf (m + 1) (w + 2 ^ L * hi (f ++ b.reverse)))
        (by simp [length_bitsOf]) (by rw [hN, p0_append _ _ q hq]; rfl) b6
      exact ⟨t, Nat.le_trans (Nat.pow_le_pow_right (by decide) hn) ht, c, hc⟩
    · cases h
  · cases h

/-- The run from blank tape lasts at least 2^n steps if `far k n` holds. -/
theorem lasts_of_far {k n : Nat} (h : far k n = true) : Lasts (2 ^ n) init :=
  Lasts.after blank_to_s0 (far_sound h)

theorem runs_of_far {k n : Nat} (h : far k n = true) : ∃ c, steps (2 ^ n) init = some c := by
  obtain ⟨t, ht, c, hc⟩ := lasts_of_far h
  rw [show t = 2 ^ n + (t - 2 ^ n) by omega] at hc
  exact steps_le trans hc

end H14216
