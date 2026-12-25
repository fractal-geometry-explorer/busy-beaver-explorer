import Jumps

/-!
# A checked accelerated simulator for 1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---

`advance n U` computes the word `U` after `n` trips, for `n` far too large to count to (`advance_sound`).  `jump` uses it
with `count_up`, `count_down`, `clear` and `store`; where none of them applies the simulator uses the single rules of
`mstep`.  How far a jump may go is chosen by `horizon`, which needs no proof: a jump that is too long makes `advance`
answer `none`.

* `go_sound`: `go k f 0 = some t` shows that the machine runs at least `t` steps from `f` without a halt;
* `runs_kernel` and `runs_native` in `FastRun.lean`: the runs from blank tape.

Hand-written.
-/

namespace H70273

open TM

/-- `n < 2^j - 1` trips from `j` digits 0: the digits 0 merge into the first one as far as they can, and the next trip
turns the digit `k` made so into `k` digits 0 again.  The first argument is fuel. -/
def low : Nat → Nat → Nat → List Nat → Option (List Nat)
  | _, 0, j, R => some (ones j R)
  | 0, _ + 1, _, _ => none
  | fuel + 1, n + 1, j, R =>
    let k := (n + 2).log2
    let m := n + 2 - 2 ^ k
    if j < k + 1 then none
    else if m = 0 then some ((2 * k + 1) :: ones (j - 1 - k) R)
    else match ones (j - 1 - k) R with
      | [] => none
      | z :: r => low fuel (m - 1) k ((z + 2) :: r)

theorem low_sound : ∀ (fuel n j : Nat) (R V : List Nat), low fuel n j R = some V → Trips n (ones j R) V := by
  intro fuel
  induction fuel with
  | zero =>
    intro n j R V h
    cases n with
    | zero => cases h; exact .zero _
    | succ n => cases h
  | succ fuel ih =>
    intro n j R V h
    cases n with
    | zero => cases h; exact .zero _
    | succ n =>
      unfold low at h
      dsimp only at h
      have hk : 2 ^ (n + 2).log2 ≤ n + 2 := Nat.log2_self_le (by omega)
      generalize (n + 2).log2 = k at h hk
      have hp := pow_pos2 k
      split at h
      · cases h
      · rename_i hj
        have h1 := trips_zeros k 0 (ones (j - 1 - k) R) (fun i z r _ => trips_merge i z r)
        have e1 : (2 * 0 + 1) :: ones k (ones (j - 1 - k) R) = ones j R := by
          show [1] ++ (List.replicate k 1 ++ (List.replicate (j - 1 - k) 1 ++ R)) = List.replicate j 1 ++ R
          rw [← List.append_assoc (List.replicate k 1), List.replicate_append_replicate,
            show k + (j - 1 - k) = j - 1 by omega]
          have : List.replicate j 1 = 1 :: List.replicate (j - 1) 1 := by
            rw [← List.replicate_succ, show j - 1 + 1 = j by omega]
          rw [this]; rfl
        rw [e1, Nat.zero_add] at h1
        split at h
        · cases h
          exact h1.cast (by simp; omega)
        · split at h
          · cases h
          · rename_i z r hr
            rw [hr] at h1
            exact (h1.add (.succ (Trip.mk k z r) (ih _ _ _ _ h))).cast (by simp; omega)

/-- The word after `n` trips; the first argument is fuel. -/
def advance : Nat → Nat → List Nat → Option (List Nat)
  | _, 0, U => some U
  | fuel + 1, n + 1, x :: z :: r =>
    if x % 2 = 1 then
      if x / 2 ≤ (n + 1).log2 then advance fuel (n + 1 - 2 ^ (x / 2)) ((x + 1 + z) :: r)
      else low (n + 1).log2 n (x / 2) ((z + 2) :: r)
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
      · have ex : x = 2 * (x / 2) + 1 := by omega
        split at h
        · rename_i hle
          have hle : 2 ^ (x / 2) ≤ n + 1 :=
            Nat.le_trans (Nat.pow_le_pow_right (by omega) hle) (Nat.log2_self_le (by omega))
          have h1 := trips_merge (x / 2) z r
          have h2 := ih _ _ _ h
          rw [show x + 1 + z = 2 * (x / 2) + 2 + z by omega] at h2
          rw [← ex] at h1
          exact (h1.add h2).cast (by omega)
        · have h1 := Trip.mk (x / 2) z r
          rw [← ex] at h1
          exact .succ h1 (low_sound _ _ _ _ _ h)
      · cases h
    · cases h

theorem count_down_many : ∀ (m N : Nat) (M U V : List Nat), Trips (2 ^ (N + m) - 2 ^ N) U V →
    Reach (2 ^ (N + m) - 2 ^ N) (.a M (3 * (N + m)) U) (.a (List.replicate m 2 ++ M) (3 * N) V)
  | 0, N, M, U, V, h => by
    have h : Trips 0 U V := h.cast (by simp)
    cases h
    exact (Reach.refl _).mono (by simp)
  | m + 1, N, M, U, V, h => by
    have hp : 2 ^ (N + (m + 1)) = 2 ^ (N + m) + 2 ^ (N + m) := by rw [← Nat.add_assoc, Nat.pow_succ]; omega
    have hle : 2 ^ N ≤ 2 ^ (N + m) := Nat.pow_le_pow_right (by omega) (by omega)
    have := pow_pos2 N
    obtain ⟨w, h1, h2⟩ := Trips.split (2 ^ (N + m)) (n := 2 ^ (N + m) - 2 ^ N) (h.cast (by omega))
    have h3 := count_down (N + m) M U w h1
    have h4 := count_down_many m N (2 :: M) w V h2
    have e : List.replicate m 2 ++ 2 :: M = List.replicate (m + 1) 2 ++ M := by
      show List.replicate m 2 ++ ([2] ++ M) = _
      rw [← List.append_assoc, ← List.replicate_succ']
    rw [e] at h4
    exact (h3.trans h4).mono (by omega)

/-- A guess for the number of trips before the last block matters, not more than about `cap`. -/
def horizon : Nat → List Nat → Nat → Nat
  | fuel + 1, x :: z :: r, cap =>
    if x % 2 = 1 then
      if x / 2 > cap.log2 then cap
      else if 2 ^ (x / 2) < cap then 2 ^ (x / 2) + horizon fuel ((x + 1 + z) :: r) (cap - 2 ^ (x / 2))
      else cap
    else 0
  | _, _, _ => 0

/-- `count_up` by `m`, from `3 N` ones. -/
def tryUp (fuel m N g : Nat) (M U : List Nat) : Option (Fr × Nat) :=
  if m = 0 ∨ g < 3 * m then none else
    match advance fuel (2 ^ (N + m) - 2 ^ N) U with
    | none => none
    | some V => some (.a ((g - 3 * m) :: M) (3 * (N + m)) V, 2 ^ (N + m) - 2 ^ N)

/-- `clear` from `3 N` ones. -/
def tryClear (fuel N : Nat) (L U : List Nat) : Option (Fr × Nat) :=
  match advance fuel (2 ^ N) U with
  | none => none
  | some V => some (.l L (3 * N) V, 2 ^ N)

/-- `count_down` by `m`, from `3 N` ones. -/
def tryDown (fuel m N : Nat) (L U : List Nat) : Option (Fr × Nat) :=
  if m = 0 ∨ N < m then none else
    match advance fuel (2 ^ N - 2 ^ (N - m)) U with
    | none => none
    | some V => some (.a (List.replicate m 2 ++ L) (3 * (N - m)) V, 2 ^ N - 2 ^ (N - m))

/-- A jump: the new frame and a number of steps it takes at least. -/
def jump : Fr → Option (Fr × Nat)
  | .a L n U =>
    if n % 3 = 0 then
      let N := n / 3
      let fuel := U.length + 1
      let h := horizon fuel U (2 ^ (N + hd L / 3))
      if 2 ^ N ≤ h then
        match L with
        | (g + 3) :: M => tryUp fuel (min (g / 3 + 1) (h / 2 ^ N + 1).log2) N (g + 3) M U
        | L => tryClear fuel N L U
      else tryDown fuel (N - ((2 ^ N - h - 1).log2 + 1)) N L U
    else none
  | _ => none

theorem tryUp_sound {fuel m N g n : Nat} {M U : List Nat} {f : Fr} (h : tryUp fuel m N g M U = some (f, n)) :
    Reach n (.a (g :: M) (3 * N) U) f := by
  unfold tryUp at h
  split at h
  · cases h
  · rename_i hm
    split at h
    · cases h
    · rename_i V hV
      cases h
      have h1 := count_up m N (g - 3 * m) M U V (advance_sound _ _ _ _ hV)
      rwa [Nat.sub_add_cancel (by omega)] at h1

theorem tryClear_sound {fuel N n : Nat} {L U : List Nat} {f : Fr} (h : tryClear fuel N L U = some (f, n)) :
    Reach n (.a L (3 * N) U) f := by
  unfold tryClear at h
  split at h
  · cases h
  · rename_i V hV
    cases h
    exact clear N L U V (advance_sound _ _ _ _ hV)

theorem tryDown_sound {fuel m N n : Nat} {L U : List Nat} {f : Fr} (h : tryDown fuel m N L U = some (f, n)) :
    Reach n (.a L (3 * N) U) f := by
  unfold tryDown at h
  split at h
  · cases h
  · rename_i hm
    split at h
    · cases h
    · rename_i V hV
      cases h
      have e : N - m + m = N := by omega
      have h1 := count_down_many m (N - m) L U V (by rw [e]; exact advance_sound _ _ _ _ hV)
      rwa [e] at h1

theorem jump_sound {f g : Fr} {n : Nat} (h : jump f = some (g, n)) : Reach n f g := by
  unfold jump at h
  split at h
  · rename_i L k U
    split at h
    · have ek : 3 * (k / 3) = k := by omega
      rw [← ek]
      dsimp only at h
      split at h
      · split at h
        · exact tryUp_sound h
        · exact tryClear_sound h
      · exact tryDown_sound h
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

end H70273
