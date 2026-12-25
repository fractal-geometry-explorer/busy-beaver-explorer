import Jumps

/-!
# A checked accelerated simulator for 1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA

`advance n U` computes the word `U` after `n` trips, for `n` far too large to count to (`advance_sound`).  `jump` uses it
with `count_up`, `count_down` and `walk`; where none of them applies the simulator uses the single rules of `mstep`.  How
far a jump may go is chosen by `horizon`, which needs no proof: a jump that is too long makes `advance` answer `none`.

* `go_sound`: `go k f 0 = some t` shows that the machine runs at least `t` steps from `f` without a halt;
* `runs_kernel` and `runs_native`: no halt in the first `2^83` steps (Lean's kernel) and in the first `2^455` steps
  (compiled code), in `FastRun.lean`.

Hand-written.
-/

namespace H5088

open TM

/-! ## Many trips -/

theorem trips_pass_many (d c : Nat) : ∀ (k : Nat) (s s' : List Nat), Trips (k * 2 ^ c) s s' →
    Trips (k * 2 ^ d) ((4 * d + 1) :: (4 * c + 5) :: s) ((4 * d + 1) :: (4 * c + 5) :: s')
  | 0, s, s', h => by
    have h : Trips 0 s s' := h.cast (by simp)
    cases h
    exact (Trips.zero _).cast (by simp)
  | k + 1, s, s', h => by
    obtain ⟨w, h1, h2⟩ := Trips.split (2 ^ c) (n := k * 2 ^ c) (h.cast (by rw [Nat.succ_mul, Nat.add_comm]))
    exact ((trips_pass d c s w h1).add (trips_pass_many d c k w s' h2)).cast (by rw [Nat.succ_mul, Nat.add_comm])

/-- The word after `n` trips; the first argument is fuel. -/
def advance : Nat → Nat → List Nat → Option (List Nat)
  | _, 0, U => some U
  | fuel + 1, n + 1, x :: 1 :: z :: r =>
    if x % 4 = 1 then
      if 2 ^ (x / 4) ≤ n + 1 then advance fuel (n + 1 - 2 ^ (x / 4)) ((x + z + 3) :: r)
      else advance fuel n (ones (2 * (x / 4)) ((z + 4) :: r))
    else none
  | fuel + 1, n + 1, x :: y :: s =>
    if x % 4 = 1 ∧ y % 4 = 1 ∧ 5 ≤ y then
      let p := 2 ^ (x / 4)
      let q := 2 ^ (y / 4 - 1)
      let m := (n + 1) % p
      if m = 0 then
        match advance fuel ((n + 1) / p * q) s with
        | none => none
        | some s' => some (x :: y :: s')
      else
        match advance fuel ((n + 1) / p * q + q) s with
        | none => none
        | some s' => advance fuel (m - 1) (ones (2 * (x / 4) + 1) (y :: s'))
    else none
  | _, _, _ => none

theorem advance_sound : ∀ (fuel n : Nat) (U V : List Nat), advance fuel n U = some V → Trips n U V := by
  intro fuel
  induction fuel with
  | zero =>
    intro n U V h
    cases n with
    | zero => cases h; exact .zero _
    | succ n => cases h
  | succ fuel ih =>
    intro n U V h
    unfold advance at h
    split at h
    · cases h; exact .zero _
    · rename_i fuel' n x z r e
      cases e
      split at h
      · have ex : x = 4 * (x / 4) + 1 := by omega
        split at h
        · have h1 := trips_merge (x / 4) z r
          have h2 := ih _ _ _ h
          rw [show x + z + 3 = 4 * (x / 4) + 4 + z by omega] at h2
          rw [← ex] at h1
          exact (h1.add h2).cast (by omega)
        · have h1 := trip_zero (x / 4) z r
          have h2 := ih _ _ _ h
          rw [← ex] at h1
          exact .succ h1 h2
      · cases h
    · rename_i fuel' n x y s _ e
      cases e
      split at h
      · rename_i hc
        obtain ⟨hx, hy, h5⟩ := hc
        have ex : x = 4 * (x / 4) + 1 := by omega
        have ey : y = 4 * (y / 4 - 1) + 5 := by omega
        have hdm := Nat.div_add_mod (n + 1) (2 ^ (x / 4))
        rw [Nat.mul_comm] at hdm
        dsimp only at h
        split at h
        · rename_i hm
          split at h
          · cases h
          · rename_i s' hs
            cases h
            have h1 := trips_pass_many (x / 4) (y / 4 - 1) _ s s' (ih _ _ _ hs)
            rw [← ex, ← ey] at h1
            exact h1.cast (by omega)
        · rename_i hm
          split at h
          · cases h
          · rename_i s' hs
            obtain ⟨w, h1, h2⟩ := Trips.split _ (ih _ _ _ hs)
            have h3 := trips_pass_many (x / 4) (y / 4 - 1) _ s w h1
            have h4 := trip_succ (x / 4) (y / 4 - 1) w s' h2
            have h5 := ih _ _ _ h
            rw [← ex, ← ey] at h3 h4
            exact (h3.add (.succ h4 h5)).cast (by omega)
      · cases h
    · cases h

/-! ## Jumps on frames -/

theorem count_down_many : ∀ (m a : Nat) (M U V : List Nat), Trips (2 ^ (a + m) - 2 ^ a) U V →
    Reach (2 ^ (a + m) - 2 ^ a) (.a M 0 ((4 * (a + m) + 5) :: U)) (.a (List.replicate m 3 ++ M) 0 ((4 * a + 5) :: V))
  | 0, a, M, U, V, h => by
    have h : Trips 0 U V := h.cast (by simp)
    cases h
    exact (Reach.refl _).mono (by simp)
  | m + 1, a, M, U, V, h => by
    have hp : 2 ^ (a + (m + 1)) = 2 ^ (a + m) + 2 ^ (a + m) := by rw [← Nat.add_assoc, Nat.pow_succ]; omega
    have hle : 2 ^ a ≤ 2 ^ (a + m) := Nat.pow_le_pow_right (by omega) (by omega)
    have := pow_pos2 a
    obtain ⟨w, h1, h2⟩ := Trips.split (2 ^ (a + m)) (n := 2 ^ (a + m) - 2 ^ a) (h.cast (by omega))
    have h3 := count_down (a + m) M U w h1
    have h4 := count_down_many m a (3 :: M) w V h2
    have e : List.replicate m 3 ++ 3 :: M = List.replicate (m + 1) 3 ++ M := by
      show List.replicate m 3 ++ ([3] ++ M) = _
      rw [← List.append_assoc, ← List.replicate_succ']
    rw [e] at h4
    exact (h3.trans h4).mono (by omega)

/-- Three machine frames in one: a gap 3 is used up and the second block grows by 4. -/
theorem walk (x : Nat) (L R : List Nat) :
    Reach 1 (.a (0 :: 3 :: L) 1 (1 :: x :: R)) (.a (0 :: L) 1 (1 :: (4 + x) :: R)) := by
  refine (Reach.of_step (g := .a (0 :: 0 :: 3 :: L) 0 (1 :: x :: R)) rfl).trans (b := 0) ?_
  refine Reach.head (g := .e (0 :: 0 :: 3 :: L) (4 + x) R) rfl ?_
  refine Reach.head (g := .e (3 :: L) 1 ((4 + x) :: R)) rfl ?_
  exact Reach.head rfl (.refl _)

/-- A guess for the number of trips before the far end of the word matters, not more than about `cap`. -/
def horizon : Nat → List Nat → Nat → Nat
  | fuel + 1, x :: y :: s, cap =>
    if x % 4 = 1 ∧ y % 4 = 1 then
      let d := x / 4
      if d > cap.log2 then (if y = 1 then (if s = [] then 0 else cap) else
          let q := 2 ^ (y / 4 - 1)
          if q ≤ horizon fuel s q then cap else 0)
      else if y = 1 then
        match s with
        | z :: r => 2 ^ d + (if 2 ^ d < cap then horizon fuel ((x + z + 3) :: r) (cap - 2 ^ d) else 0)
        | [] => 0
      else
        let q := 2 ^ (y / 4 - 1)
        horizon fuel s ((cap - 1) / 2 ^ d * q + q) / q * 2 ^ d
    else 0
  | _, _, _ => 0

/-- `count_up` by `m` in front of the word `U`. -/
def tryUp (fuel m b g : Nat) (M U : List Nat) : Option (Fr × Nat) :=
  if m = 0 ∨ g < 4 * m then none else
    match advance (fuel + 8 * (b + m)) (2 ^ (b + m) - 2 ^ b) U with
    | none => none
    | some V => some (.a ((g - 4 * m) :: M) 0 ((4 * (b + m) + 5) :: V), 2 ^ (b + m) - 2 ^ b)

/-- `count_down` by `m` in front of the word `U`. -/
def tryDown (fuel m b : Nat) (L U : List Nat) : Option (Fr × Nat) :=
  if m = 0 ∨ b < m then none else
    match advance (fuel + 8 * b) (2 ^ b - 2 ^ (b - m)) U with
    | none => none
    | some V => some (.a (List.replicate m 3 ++ L) 0 ((4 * (b - m) + 5) :: V), 2 ^ b - 2 ^ (b - m))

/-- The number of pairs of gaps 0 at the front, and the rest. -/
def pairs : List Nat → Nat × List Nat
  | 0 :: 0 :: L => ((pairs L).1 + 1, (pairs L).2)
  | L => (0, L)

theorem pairs_spec (L : List Nat) : zeros (2 * (pairs L).1) (pairs L).2 = L := by
  induction L using pairs.induct with
  | case1 L ih =>
    show 0 :: 0 :: zeros (2 * (pairs L).1) (pairs L).2 = _
    rw [ih]
  | case2 L h =>
    unfold pairs
    split
    · exact absurd rfl (h _)
    · rfl

/-- A jump: the new frame and a number of steps it takes at least. -/
def jump : Fr → Option (Fr × Nat)
  | .a (0 :: 3 :: L) 1 (1 :: x :: R) => some (.a (0 :: L) 1 (1 :: (4 + x) :: R), 1)
  | .a L (p + 1) R => some (.a (zeros (p + 1) L) 0 R, 0)
  | .e (0 :: 0 :: L) k R =>
    let q := pairs L
    some (.e q.2 1 (ones q.1 (k :: R)), 0)
  | .a (g :: M) 0 (x :: U) =>
    if x % 4 = 1 ∧ 5 ≤ x then
      let b := x / 4 - 1
      let fuel := 4 * U.length + 4 * x + 100
      let up := if 4 ≤ g then
          let h := horizon fuel U (2 ^ (b + g / 4) - 2 ^ b)
          tryUp fuel (min (g / 4) (h / 2 ^ b + 1).log2) b g M U
        else none
      match up with
      | some r => some r
      | none =>
        let h := horizon fuel U (2 ^ b - 1)
        tryDown fuel (if 2 ^ b - 1 ≤ h then b else b - ((2 ^ b - h - 1).log2 + 1)) b (g :: M) U
    else none
  | _ => none

theorem tryUp_sound {fuel m b g n : Nat} {M U : List Nat} {f : Fr} (h : tryUp fuel m b g M U = some (f, n)) :
    Reach n (.a (g :: M) 0 ((4 * b + 5) :: U)) f := by
  unfold tryUp at h
  split at h
  · cases h
  · rename_i hm
    split at h
    · cases h
    · rename_i V hV
      cases h
      have h1 := count_up m b (g - 4 * m) M U V (advance_sound _ _ _ _ hV)
      rwa [Nat.sub_add_cancel (by omega)] at h1

theorem tryDown_sound {fuel m b n : Nat} {L U : List Nat} {f : Fr} (h : tryDown fuel m b L U = some (f, n)) :
    Reach n (.a L 0 ((4 * b + 5) :: U)) f := by
  unfold tryDown at h
  split at h
  · cases h
  · rename_i hm
    split at h
    · cases h
    · rename_i V hV
      cases h
      have e : b - m + m = b := by omega
      have h1 := count_down_many m (b - m) L U V (by rw [e]; exact advance_sound _ _ _ _ hV)
      rwa [e] at h1

theorem jump_sound {f g : Fr} {n : Nat} (h : jump f = some (g, n)) : Reach n f g := by
  unfold jump at h
  split at h
  · cases h; exact walk _ _ _
  · cases h; exact fill _ _ _
  · rename_i L k R
    cases h
    have h1 := unfill' (pairs L).1 k (pairs L).2 R
    have e : zeros (2 * (pairs L).1 + 2) (pairs L).2 = 0 :: 0 :: L := by
      show 0 :: 0 :: zeros (2 * (pairs L).1) (pairs L).2 = _
      rw [pairs_spec]
    rwa [e] at h1
  · rename_i g M x U
    split at h
    · rename_i hc
      have ex : 4 * (x / 4 - 1) + 5 = x := by omega
      dsimp only at h
      split at h
      · rename_i r hr
        cases h
        split at hr
        · have h1 := tryUp_sound hr
          rwa [ex] at h1
        · cases hr
      · have h1 := tryDown_sound h
        rwa [ex] at h1
    · cases h
  · cases h

/-- `k` moves of the simulator; `t` counts machine steps from below. -/
def go : Nat → Fr → Nat → Option Nat
  | 0, _, t => some t
  | k + 1, f, t =>
    match jump f with
    | some (g, n) => go k g (t + n)
    | none =>
      match mstep f with
      | some (g, n) => go k g (t + (n + 1))
      | none => none

theorem go_sound : ∀ (k : Nat) (f : Fr) (t t' : Nat), go k f t = some t' → ∃ g n, t' = t + n ∧ Reach n f g
  | 0, f, t, t', h => by cases h; exact ⟨f, 0, rfl, .refl f⟩
  | k + 1, f, t, t', h => by
    unfold go at h
    split at h
    · rename_i g n hj
      obtain ⟨g', n', h1, h2⟩ := go_sound k g _ _ h
      exact ⟨g', n + n', by omega, (jump_sound hj).trans h2⟩
    · split at h
      · rename_i g n hs
        obtain ⟨g', n', h1, h2⟩ := go_sound k g _ _ h
        exact ⟨g', n + 1 + n', by omega,
          Reach.trans ⟨n + 1, Nat.le_refl _, mstep_sound hs⟩ h2⟩
      · cases h

/-- A simulator run of `k` moves that counts at least `T` steps. -/
def reaches (k T : Nat) : Bool :=
  match go k f0 0 with
  | some t => decide (T ≤ t)
  | none => false

theorem runs_of_reaches {k T : Nat} (h : reaches k T = true) : ∃ c, steps T init = some c := by
  unfold reaches at h
  split at h
  · rename_i t ht
    obtain ⟨g, n, h1, m, h2, h3⟩ := go_sound k f0 0 t ht
    have hT : T ≤ t := of_decide_eq_true h
    rw [f0_cfg] at h3
    have e : m = T + (m - T) := by omega
    rw [e] at h3
    exact steps_le trans h3
  · cases h

end H5088
