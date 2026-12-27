import Jumps

/-!
# The digits as one binary number, for 1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---

`word W T` is the word right of the head whose digits spell the number `T < 2^W`: a digit `d` is a 1 above `d` zeros, the
digit next to the head is the lowest, and the last block fills up to the width `W`.  One trip is `T - 1` (`trip_word`),
so `n` trips are one subtraction (`trips_word`), and the laws of `Jumps.lean` become rules on numbers.

`cstep` is a simulator on frames whose word is given as `(c, W, T)`: a block `2 c` next to the head (none if `c = 0`) and
then `word W T`.  Its rules for state A, with `n` ones right of the head:

* `clear`: from `n = 3 N`, `T` loses `2^N` and the head goes left;
* `wrap`: at the far end, from `n = 3 N + 2`, `T` loses `2^(N + 1)` and `n` grows by 6;
* `descend`: `T` loses `2^p`, a gap `n - 1 - 3 p` is pushed and `3 p` ones are left;
* `restart`: at `T = 0` the last block becomes `W` digits 0, so `T = 2^W - 1`.

`cstep_sound` proves every rule, and `runs_of_far` turns a run of the simulator into a bound.  Hand-written.
-/

namespace H70273

open TM

/-- Two more ones in the first block. -/
def bump : List Nat → List Nat
  | [] => []
  | b :: R => (b + 2) :: R

def word : Nat → Nat → List Nat
  | 0, _ => [2]
  | W + 1, T => if T % 2 = 1 then 1 :: word W (T / 2) else bump (word W (T / 2))

theorem word_odd (W T : Nat) : word (W + 1) (2 * T + 1) = 1 :: word W T := by
  rw [word, ite_eq_left (by omega), show (2 * T + 1) / 2 = T by omega]

theorem word_even (W T : Nat) : word (W + 1) (2 * T) = bump (word W T) := by
  rw [word, ite_eq_right (by omega), show 2 * T / 2 = T by omega]

theorem word_ne : ∀ (W T : Nat), ∃ b R, word W T = b :: R
  | 0, _ => ⟨2, [], rfl⟩
  | W + 1, T => by
    rw [word]
    split
    · exact ⟨_, _, rfl⟩
    · obtain ⟨b, R, h⟩ := word_ne W (T / 2)
      rw [h]; exact ⟨_, _, rfl⟩

theorem word_zero : ∀ W, word W 0 = [2 * W + 2]
  | 0 => rfl
  | W + 1 => by
    have h := word_even W 0
    rw [Nat.mul_zero, word_zero W] at h
    rw [h]; rfl

/-- A new digit 0 for each step: `T` becomes `2^d (T + 1) - 1`. -/
theorem word_ones (W T : Nat) : ∀ d, word (W + d) (2 ^ d * (T + 1) - 1) = ones d (word W T)
  | 0 => by simp
  | d + 1 => by
    have hp : 1 ≤ 2 ^ d * (T + 1) := Nat.mul_pos (Nat.two_pow_pos d) (by omega)
    have e : 2 ^ (d + 1) * (T + 1) - 1 = 2 * (2 ^ d * (T + 1) - 1) + 1 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc]; omega
    rw [e, show W + (d + 1) = W + d + 1 by omega, word_odd, word_ones W T d]; rfl

theorem word_full (W : Nat) : word W (2 ^ W - 1) = ones W [2] := by
  have h := word_ones 0 0 W
  rwa [Nat.zero_add, Nat.zero_add, Nat.mul_one] at h

/-- A new digit `d`. -/
theorem word_digit (W T : Nat) : ∀ d, word (W + d + 1) (2 ^ d * (2 * T + 1)) = (2 * d + 1) :: word W T
  | 0 => by rw [Nat.pow_zero, Nat.one_mul]; exact word_odd W T
  | d + 1 => by
    have e : 2 ^ (d + 1) * (2 * T + 1) = 2 * (2 ^ d * (2 * T + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc]
    rw [e, show W + (d + 1) + 1 = W + d + 1 + 1 by omega, word_even, word_digit W T d]; rfl

theorem trip_word : ∀ (W T : Nat), T + 1 < 2 ^ W → Trip (word W (T + 1)) (word W T)
  | 0, T, h => by simp at h
  | W + 1, T, h => by
    rw [Nat.pow_succ] at h
    rcases Nat.mod_two_eq_zero_or_one T with e | e
    · obtain ⟨m, rfl⟩ : ∃ m, T = 2 * m := ⟨T / 2, by omega⟩
      rw [word_odd, word_even]
      obtain ⟨b, R, hb⟩ := word_ne W m
      rw [hb]; exact Trip.mk 0 b R
    · obtain ⟨m, rfl⟩ : ∃ m, T = 2 * m + 1 := ⟨T / 2, by omega⟩
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, word_even, word_odd]
      have ih := trip_word W m (by omega)
      generalize word W (m + 1) = U at ih
      generalize word W m = V at ih
      cases ih with
      | mk d z r => exact Trip.mk (d + 1) z r

theorem trips_word (W : Nat) : ∀ (n T : Nat), T + n < 2 ^ W → Trips n (word W (T + n)) (word W T)
  | 0, T, _ => .zero _
  | n + 1, T, h => .succ (trip_word W (T + n) h) (trips_word W n T (by omega))

theorem trips_sub {W n T : Nat} (hT : T < 2 ^ W) (hn : n ≤ T) : Trips n (word W T) (word W (T - n)) := by
  have h := trips_word W n (T - n) (by omega)
  rwa [Nat.sub_add_cancel hn] at h

/-! ## The rules at a 0 -/

theorem descend (p g : Nat) (L U V : List Nat) (h : Trips (2 ^ p) U V) :
    Reach (2 ^ p) (.a L (g + 3 * p + 1) U) (.a (g :: L) (3 * p) V) := by
  have hp := pow_pos2 p
  obtain ⟨W, h1, h2⟩ := Trips.split 1 (n := 2 ^ (0 + p) - 2 ^ 0) (h.cast (by simp; omega))
  cases h1 with
  | succ t z =>
    cases z
    have h4 := count_up p 0 g L W V h2
    rw [Nat.zero_add] at h4
    exact ((store t (g + 3 * p) L).trans h4).mono (by simp; omega)

theorem wrap (N : Nat) (U V : List Nat) (h : Trips (2 ^ (N + 1)) U V) :
    Reach (2 ^ (N + 1)) (.a [] (3 * N + 2) U) (.a [] (3 * N + 8) V) := by
  have hp : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by rw [Nat.pow_succ]; omega
  obtain ⟨W, h1, h2⟩ := Trips.split (2 ^ N) (h.cast hp)
  have h3 := descend N 1 [] U W h1
  rw [show 1 + 3 * N + 1 = 3 * N + 2 by omega] at h3
  have h4 := clear N [1] W V h2
  have h5 : Reach 1 (.l [1] (3 * N) V) (.l [] (3 * N + 5) V) := .of_step rfl
  have h6 : Reach 1 (.l [] (3 * N + 5) V) (.a [] (3 * N + 8) V) := .of_step rfl
  exact (((h3.trans h4).trans h5).trans h6).mono (by omega)

/-- One trip over an even block: it splits into digits 0, and the block behind it grows by 2. -/
theorem split_even (c n : Nat) (L R : List Nat) :
    Reach 1 (.a L n ((2 * c + 2) :: R)) (.l (n :: L) 0 (ones c ((hd R + 2) :: R.tail))) := by
  have h := back_turn (n :: L) c (1 + hd R) R.tail
  rw [show 1 + hd R + 1 = hd R + 2 by omega] at h
  have e : zeros (2 * c + 1) (0 :: n :: L) = zeros (2 * c + 2) (n :: L) := by
    show List.replicate (2 * c + 1) 0 ++ ([0] ++ n :: L) = _
    rw [← List.append_assoc, ← List.replicate_succ']
  rw [e] at h
  exact Reach.head (g := .l (zeros (2 * c + 2) (n :: L)) (1 + hd R) R.tail) rfl h

/-! ## The simulator -/

/-- The word `(c, W, T)`. -/
def cword : Nat → Nat → Nat → List Nat
  | 0, W, T => word W T
  | c + 1, W, T => (2 * c + 2) :: word W T

inductive CF where
  | a (L : List Nat) (n c W T : Nat)
  | l (L : List Nat) (k c W T : Nat)

def CF.fr : CF → Fr
  | .a L n c W T => .a L n (cword c W T)
  | .l L k c W T => .l L k (cword c W T)

def CF.Ok : CF → Prop
  | .a _ _ _ W T => T < 2 ^ W
  | .l _ _ _ W T => T < 2 ^ W

/-- State A or the way back in front of the gaps `L`, after a block of `b` ones was put next to the head. -/
def put (mk : Nat → Nat → Nat → CF) (b c W T : Nat) : Option CF :=
  if c = 0 ∧ 0 < b then
    if b % 2 = 1 then some (mk 0 (W + b / 2 + 1) ((2 * T + 1) <<< (b / 2))) else some (mk (b / 2) W T)
  else none

/-- `enter`, on the frames of the simulator, with no ones behind the head. -/
def enterC : List Nat → Nat → Nat → Nat → CF
  | [], c, W, T => .a [] 0 c W T
  | 0 :: L, c, W, T => .l L 0 c W T
  | (g + 1) :: L, c, W, T => .a (g :: L) 0 c W T

/-- `descend` by `p`. -/
def down (L : List Nat) (n p W T : Nat) : Option (CF × Nat) :=
  if 3 * p < n ∧ p ≤ T.log2 then some (.a ((n - 1 - 3 * p) :: L) (3 * p) 0 W (T - 1 <<< p), p) else none

/-- One rule; the number `e` says that it takes at least `2^e` steps. -/
def cstep : CF → Option (CF × Nat)
  | .a L n (c + 1) W T => some (.l (n :: L) 0 0 (W + 1 + c) ((2 * T + 1) <<< c - 1), 0)
  | .a L n 0 W T =>
    if T = 0 then some (.l (n :: L) 0 0 W (1 <<< W - 1), 0)
    else if n % 3 = 0 then
      if n / 3 ≤ T.log2 then some (.l L n 0 W (T - 1 <<< (n / 3)), n / 3) else down L n T.log2 W T
    else if n % 3 = 2 ∧ L.isEmpty then
      if n / 3 + 1 ≤ T.log2 then some (.a [] (n + 6) 0 W (T - 1 <<< (n / 3 + 1)), n / 3 + 1) else down L n T.log2 W T
    else down L n 0 W T
  | .l [] k c W T => some (.a [] (k + 3) c W T, 0)
  | .l (0 :: L) k c W T => (put (enterC L) (k + 1) c W T).map (·, 0)
  | .l (1 :: []) k c W T => some (.l [] (k + 5) c W T, 0)
  | .l (1 :: 0 :: L) k c W T => (put (.a L 0) (k + 2) c W T).map (·, 0)
  | .l (1 :: 1 :: _) _ _ _ _ => none
  | .l (1 :: 2 :: L) k c W T => (put (.a (widen L) 0) (k + 3) c W T).map (·, 0)
  | .l (1 :: (g + 3) :: L) k c W T => some (.l (g :: L) (k + 5) c W T, 0)
  | .l (2 :: L) k c W T => some (.l L (k + 3) c W T, 0)
  | .l ((g + 3) :: L) k c W T => some (.a (g :: L) (k + 3) c W T, 0)

theorem put_sound {mk : Nat → Nat → Nat → CF} {F : List Nat → Fr} (hF : ∀ c W T, (mk c W T).fr = F (cword c W T))
    (hO : ∀ c W T, T < 2 ^ W → (mk c W T).Ok) {b c W T : Nat} (hT : T < 2 ^ W) {g : CF}
    (h : put mk b c W T = some g) : g.Ok ∧ g.fr = F (b :: cword c W T) := by
  unfold put at h
  split at h
  · rename_i hc
    obtain ⟨rfl, hb⟩ := hc
    split at h
    · cases h
      rw [Nat.shiftLeft_eq, Nat.mul_comm]
      refine ⟨hO _ _ _ ?_, ?_⟩
      · have h1 : 2 ^ (b / 2) * (2 * T + 1) < 2 ^ (b / 2) * 2 ^ (W + 1) :=
          Nat.mul_lt_mul_of_pos_left (by rw [Nat.pow_succ]; omega) (Nat.two_pow_pos _)
        rwa [← Nat.pow_add, show b / 2 + (W + 1) = W + b / 2 + 1 by omega] at h1
      · rw [hF]
        show F (word _ _) = _
        rw [word_digit, show 2 * (b / 2) + 1 = b by omega]; rfl
    · cases h
      refine ⟨hO _ _ _ hT, ?_⟩
      obtain ⟨d, rfl⟩ : ∃ d, b = 2 * (d + 1) := ⟨b / 2 - 1, by omega⟩
      rw [hF, show 2 * (d + 1) / 2 = d + 1 by omega]; rfl
  · cases h

theorem enterC_fr (L : List Nat) (c W T : Nat) : (enterC L c W T).fr = enter L 0 (cword c W T) := by
  cases L with
  | nil => rfl
  | cons g L => cases g <;> rfl

theorem enterC_ok (L : List Nat) (c W T : Nat) (h : T < 2 ^ W) : (enterC L c W T).Ok := by
  cases L with
  | nil => exact h
  | cons g L => cases g <;> exact h

theorem le_of_log2 {p T : Nat} (h0 : T ≠ 0) (h : p ≤ T.log2) : 2 ^ p ≤ T :=
  Nat.le_trans (Nat.pow_le_pow_right (by omega) h) (Nat.log2_self_le h0)

theorem down_sound {L : List Nat} {n p W T e : Nat} {g : CF} (h0 : T ≠ 0) (hT : T < 2 ^ W)
    (h : down L n p W T = some (g, e)) : g.Ok ∧ Reach (2 ^ e) (.a L n (word W T)) g.fr := by
  unfold down at h
  split at h
  · rename_i hp
    cases h
    rw [Nat.one_shiftLeft]
    refine ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) hT, ?_⟩
    have h1 := descend p (n - 1 - 3 * p) L _ _ (trips_sub hT (le_of_log2 h0 hp.2))
    rwa [show n - 1 - 3 * p + 3 * p + 1 = n by omega] at h1
  · cases h

theorem cstep_sound {f g : CF} {e : Nat} (hf : f.Ok) (h : cstep f = some (g, e)) : g.Ok ∧ Reach (2 ^ e) f.fr g.fr := by
  have lt (W T x : Nat) (h : T < 2 ^ W) : T - x < 2 ^ W := Nat.lt_of_le_of_lt (Nat.sub_le _ _) h
  unfold cstep at h
  split at h
  · -- an even block
    rename_i L n c W T
    cases h
    have hT : T < 2 ^ W := hf
    have e1 : (2 * T + 1) <<< c - 1 = 2 ^ c * (2 * T + 1) - 1 := by rw [Nat.shiftLeft_eq, Nat.mul_comm]
    have hw := word_ones (W + 1) (2 * T) c
    rw [e1]
    refine ⟨?_, ?_⟩
    · have h1 : 2 ^ c * (2 * T + 1) < 2 ^ c * 2 ^ (W + 1) :=
        Nat.mul_lt_mul_of_pos_left (by rw [Nat.pow_succ]; omega) (Nat.two_pow_pos _)
      rw [← Nat.pow_add, Nat.add_comm c] at h1
      exact lt _ _ _ h1
    · have h1 := split_even c n L (word W T)
      show Reach _ _ (.l (n :: L) 0 (word _ _))
      rw [hw, word_even]
      obtain ⟨b, R, hb⟩ := word_ne W T
      show Reach _ (.a L n ((2 * c + 2) :: word W T)) _
      rw [hb] at h1 ⊢
      exact h1
  · rename_i L n W T
    have hT : T < 2 ^ W := hf
    split at h
    · -- restart
      rename_i h0
      subst h0
      cases h
      rw [Nat.one_shiftLeft]
      refine ⟨Nat.sub_lt (Nat.two_pow_pos W) (by omega), ?_⟩
      show Reach _ (.a L n (word W 0)) (.l (n :: L) 0 (word W (2 ^ W - 1)))
      rw [word_zero, word_full]
      exact split_even W n L []
    · rename_i h0
      split at h
      · rename_i h3
        split at h
        · rename_i hp
          cases h
          rw [Nat.one_shiftLeft]
          refine ⟨lt _ _ _ hT, ?_⟩
          have h1 := clear (n / 3) L _ _ (trips_sub hT (le_of_log2 h0 hp))
          rwa [show 3 * (n / 3) = n by omega] at h1
        · exact down_sound h0 hT h
      · split at h
        · rename_i h3
          split at h
          · rename_i hp
            cases h
            have hL : L = [] := by simpa using h3.2
            subst hL
            rw [Nat.one_shiftLeft]
            refine ⟨lt _ _ _ hT, ?_⟩
            have h1 := wrap (n / 3) _ _ (trips_sub hT (le_of_log2 h0 hp))
            rwa [show 3 * (n / 3) + 2 = n by omega, show 3 * (n / 3) + 8 = n + 6 by omega] at h1
          · exact down_sound h0 hT h
        · exact down_sound h0 hT h
  · cases h; exact ⟨hf, .of_step rfl⟩
  · rename_i L k c W T
    obtain ⟨g', h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    obtain ⟨h3, h4⟩ := put_sound (F := enter L 0) (enterC_fr L) (enterC_ok L) hf h1
    exact ⟨h3, by rw [h4]; exact .of_step rfl⟩
  · cases h; exact ⟨hf, .of_step rfl⟩
  · rename_i L k c W T
    obtain ⟨g', h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    obtain ⟨h3, h4⟩ := put_sound (mk := .a L 0) (F := .a L 0) (fun _ _ _ => rfl) (fun _ _ _ h => h) hf h1
    exact ⟨h3, by rw [h4]; exact .of_step rfl⟩
  · cases h
  · rename_i L k c W T
    obtain ⟨g', h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    obtain ⟨h3, h4⟩ := put_sound (mk := .a (widen L) 0) (F := .a (widen L) 0) (fun _ _ _ => rfl) (fun _ _ _ h => h) hf h1
    exact ⟨h3, by rw [h4]; exact .of_step rfl⟩
  · cases h; exact ⟨hf, .of_step rfl⟩
  · cases h; exact ⟨hf, .of_step rfl⟩
  · cases h; exact ⟨hf, .of_step rfl⟩

/-- Does a rule of at least `2^E` steps come up within `k` rules? -/
def far (E : Nat) : Nat → CF → Bool
  | 0, _ => false
  | k + 1, f =>
    match cstep f with
    | none => false
    | some (g, e) => if E ≤ e then true else far E k g

theorem far_sound (E : Nat) : ∀ (k : Nat) (f : CF), f.Ok → far E k f = true → ∃ g, Reach (2 ^ E) f.fr g
  | 0, f, _, h => by cases h
  | k + 1, f, hf, h => by
    unfold far at h
    split at h
    · cases h
    · rename_i g e hs
      obtain ⟨h1, h2⟩ := cstep_sound hf hs
      split at h
      · rename_i he
        exact ⟨g.fr, h2.mono (Nat.pow_le_pow_right (by omega) he)⟩
      · obtain ⟨g', h3⟩ := far_sound E k g h1 h
        exact ⟨g', (h2.trans h3).mono (Nat.le_add_left _ _)⟩

/-- The first frame with a last block of two ones, at step 5: no gaps, no ones, no digits. -/
def c0 : CF := .a [] 0 0 0 0

theorem reach_c0 : steps 5 init = some c0.fr.cfg := by
  rw [← f0_cfg]; exact (run_sound 2 (f := f0) rfl).2

theorem runs_of_far {E k : Nat} (h : far E k c0 = true) : ∃ c, steps (2 ^ E) init = some c := by
  obtain ⟨g, t, h1, h2⟩ := far_sound E k c0 (show 0 < 2 ^ 0 by decide) h
  have h3 := steps_seq trans reach_c0 h2
  rw [show 5 + t = 2 ^ E + (5 + t - 2 ^ E) by omega] at h3
  exact steps_le trans h3

end H70273
