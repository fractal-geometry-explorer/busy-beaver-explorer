import Jumps

/-!
# A faster checked simulator for 1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA

`Fast.lean` counts a digit up or down over one gap per move and keeps every gap and every block by itself.  Here

* equal neighbours in the two lists are one run (`Runs`, `ex`), and `adv` applies a given number of trips to a word of runs;
* `eat_sound`: E in front of a digit goes through a whole stretch of gaps at once.  A gap `4 q + 3` costs
  `2^(a+q) - 2^a` trips of the word behind the digit `a` and leaves the digit `a + q + 1`, so the trips of the stretch add
  up to one number, and the word behind is computed once;
* `climb_inf`: beyond the last gap the digit goes up as long as the word behind allows;
* `desc_sound`: when the word behind cannot make the `2^a` trips a digit asks for, it makes the `T < 2^a` it can: every
  1 in the binary digits of `T` leaves one gap;
* `go2_sound`: `go2 k z f 0 = some t` shows that the machine runs at least `t` steps from `f` without a halt.

How far a jump may go is chosen by `hor`, which needs no proof: a jump that is too long makes `adv` answer `none`.

Hand-written.
-/

namespace H5088

open TM

/-! ## Lists as runs -/

/-- Runs of equal numbers, value and count, nearest to the head first. -/
abbrev Runs := List (Nat × Nat)

def ex : Runs → List Nat
  | [] => []
  | (v, c) :: r => List.replicate c v ++ ex r

/-- `c` copies of `v` in front. -/
def push (v c : Nat) (r : Runs) : Runs :=
  if c = 0 then r else
    match r with
    | [] => [(v, c)]
    | (w, k) :: s => if w = v then (v, k + c) :: s else (v, c) :: (w, k) :: s

theorem ex_push (v c : Nat) (r : Runs) : ex (push v c r) = List.replicate c v ++ ex r := by
  unfold push
  split
  · next h => subst h; rfl
  · split
    · rfl
    · next w k s =>
      split
      · next h => subst h; simp only [ex, ← List.append_assoc, List.replicate_append_replicate, Nat.add_comm]
      · rfl

theorem ex_push1 (v : Nat) (r : Runs) : ex (push v 1 r) = v :: ex r := ex_push v 1 r

def pop : Runs → Option (Nat × Runs)
  | [] => none
  | (_, 0) :: r => pop r
  | (v, 1) :: r => some (v, r)
  | (v, c + 2) :: r => some (v, (v, c + 1) :: r)

theorem pop_some : ∀ {r s : Runs} {v : Nat}, pop r = some (v, s) → ex r = v :: ex s
  | [], _, _, h => by cases h
  | (_, 0) :: r, _, _, h => by simpa [ex] using pop_some (r := r) h
  | (v, 1) :: r, _, _, h => by cases h; rfl
  | (v, c + 2) :: r, _, _, h => by cases h; rfl

theorem pop_none : ∀ {r : Runs}, pop r = none → ex r = []
  | [], _ => rfl
  | (_, 0) :: r, h => by simpa [ex] using pop_none (r := r) h
  | (v, 1) :: r, h => by cases h
  | (v, c + 2) :: r, h => by cases h

/-- The first block and the others, 0 beyond the last one. -/
def pop0 (r : Runs) : Nat × Runs := (pop r).getD (0, [])

theorem pop0_spec (r : Runs) : hd (ex r) = (pop0 r).1 ∧ (ex r).tail = ex (pop0 r).2 := by
  unfold pop0
  cases h : pop r with
  | none => rw [pop_none h]; exact ⟨rfl, rfl⟩
  | some p => obtain ⟨v, s⟩ := p; rw [pop_some h]; exact ⟨rfl, rfl⟩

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

/-- A run of at least two digits 0 at the front, and the rest. -/
def zeroRun : Runs → Nat × Runs
  | (1, c + 2) :: r => (c + 2, r)
  | r => (0, r)

theorem zeroRun_spec (r : Runs) : ex r = List.replicate (zeroRun r).1 1 ++ ex (zeroRun r).2 := by
  unfold zeroRun
  split <;> rfl

/-- The word after `n` trips; the first argument is fuel. -/
def adv : Nat → Nat → Runs → Option Runs
  | 0, _, _ => none
  | fuel + 1, n, U =>
    if n = 0 then some U else
      match pop U with
      | none => none
      | some (x, s) =>
        if x % 4 = 1 then
          let d := x / 4
          let q := n >>> d
          let z := zeroRun s
          if q ≠ 0 ∧ 2 ≤ z.1 then
            let j := min (z.1 / 2) (q + 1).log2
            let c := 1 <<< (d + j) - 1 <<< d
            if c ≤ n then adv fuel (n - c) (push (4 * (d + j) + 1) 1 (push 1 (z.1 - 2 * j) z.2)) else none
          else
            match pop s with
            | none => none
            | some (y, s) =>
              if y = 1 then
                match pop s with
                | none => none
                | some (w, r) =>
                  if q ≠ 0 then adv fuel (n - 1 <<< d) (push (x + w + 3) 1 r)
                  else adv fuel (n - 1) (push 1 (2 * d) (push (w + 4) 1 r))
              else if y % 4 = 1 then
                let c := y / 4 - 1
                let m := n - q <<< d
                if m = 0 then
                  match adv fuel (q <<< c) s with
                  | none => none
                  | some s' => some (push x 1 (push y 1 s'))
                else
                  match adv fuel ((q + 1) <<< c) s with
                  | none => none
                  | some s' => adv fuel (m - 1) (push 1 (2 * d + 1) (push y 1 s'))
              else none
        else none

theorem adv_sound : ∀ (fuel n : Nat) (U V : Runs), adv fuel n U = some V → Trips n (ex U) (ex V) := by
  intro fuel
  induction fuel with
  | zero => intro n U V h; cases h
  | succ fuel ih =>
    intro n U V h
    rw [adv] at h
    split at h
    · next h0 => cases h; subst h0; exact .zero _
    · next h0 =>
      split at h
      · cases h
      · next x s hx =>
        rw [pop_some hx]
        split at h
        · next hx4 =>
          have ex' : x = 4 * (x / 4) + 1 := by omega
          simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.one_mul] at h
          have hp := Nat.two_pow_pos (x / 4)
          have hq : n / 2 ^ (x / 4) ≠ 0 → 2 ^ (x / 4) ≤ n := by
            intro h1
            by_cases h2 : 2 ^ (x / 4) ≤ n
            · exact h2
            · exact absurd (Nat.div_eq_of_lt (by omega)) h1
          split at h
          · next hz =>
            split at h
            · next hc =>
              have h2 := ih _ _ _ h
              generalize hj : min ((zeroRun s).1 / 2) (n / 2 ^ (x / 4) + 1).log2 = j at h2 hc
              have hle : 2 * j ≤ (zeroRun s).1 := by omega
              have h1 := trips_pairs j (x / 4) (List.replicate ((zeroRun s).1 - 2 * j) 1 ++ ex (zeroRun s).2)
                (fun i z r _ => trips_merge i z r)
              rw [ex_push1, ex_push] at h2
              rw [← ex', ones, ← List.append_assoc, List.replicate_append_replicate,
                show 2 * j + ((zeroRun s).1 - 2 * j) = (zeroRun s).1 by omega, ← zeroRun_spec] at h1
              exact (h1.add h2).cast (by omega)
            · cases h
          · split at h
            · cases h
            · next y s hy =>
              rw [pop_some hy]
              split at h
              · next hy1 =>
                subst hy1
                split at h
                · cases h
                · next w r hw =>
                  rw [pop_some hw]
                  split at h
                  · next hq0 =>
                    have h1 := trips_merge (x / 4) w (ex r)
                    have h2 := ih _ _ _ h
                    rw [ex_push1, show x + w + 3 = 4 * (x / 4) + 4 + w by omega] at h2
                    rw [← ex'] at h1
                    have := hq hq0
                    exact (h1.add h2).cast (by omega)
                  · have h1 := trip_zero (x / 4) w (ex r)
                    have h2 := ih _ _ _ h
                    rw [ex_push, ex_push1] at h2
                    rw [← ex'] at h1
                    exact (Trips.succ h1 h2).cast (by omega)
              · split at h
                · next hy1 hy4 =>
                  have ey : y = 4 * (y / 4 - 1) + 5 := by omega
                  have hdm := Nat.div_mul_le_self n (2 ^ (x / 4))
                  split at h
                  · next hm =>
                    split at h
                    · cases h
                    · next s' hs =>
                      cases h
                      have h1 := trips_pass_many (x / 4) (y / 4 - 1) _ (ex s) (ex s') (ih _ _ _ hs)
                      rw [← ex', ← ey] at h1
                      rw [ex_push1, ex_push1]
                      exact h1.cast (by omega)
                  · next hm =>
                    split at h
                    · cases h
                    · next s' hs =>
                      obtain ⟨w, h1, h2⟩ := Trips.split _ ((ih _ _ _ hs).cast (Nat.succ_mul _ _))
                      have h3 := trips_pass_many (x / 4) (y / 4 - 1) _ (ex s) w h1
                      have h4 := trip_succ (x / 4) (y / 4 - 1) w (ex s') h2
                      have h5 := ih _ _ _ h
                      rw [ex_push, ex_push1] at h5
                      rw [← ex', ← ey] at h3 h4
                      exact (h3.add (.succ h4 h5)).cast (by omega)
                · cases h
        · cases h

/-! ## Long jumps -/

theorem hop3_any (x : Nat) (M U : List Nat) : Reach 0 (.e (3 :: M) 1 (x :: U)) (.e M 1 ((4 + x) :: U)) := by
  refine Reach.head (g := .a (0 :: M) 1 (1 :: x :: U)) rfl ?_
  refine Reach.head (g := .a (0 :: 0 :: M) 0 (1 :: x :: U)) rfl ?_
  refine Reach.head (g := .e (0 :: 0 :: M) (4 + x) U) rfl ?_
  exact Reach.head rfl (.refl _)

/-- A run of gaps 3 behind E: each one adds 4 to the first block. -/
theorem hop3s : ∀ (c x : Nat) (M U : List Nat),
    Reach 0 (.e (List.replicate c 3 ++ M) 1 (x :: U)) (.e M 1 ((x + 4 * c) :: U))
  | 0, _, _, _ => .refl _
  | c + 1, x, M, U => by
    have h1 := hop3_any x (List.replicate c 3 ++ M) U
    have h2 := hop3s c (4 + x) M U
    rw [show 4 + x + 4 * c = x + 4 * (c + 1) by omega] at h2
    exact (h1.trans h2).mono (by omega)

/-- E goes `m` times over a gap: the digit goes up by `m`. -/
theorem climbE : ∀ (m a g : Nat) (M U V : List Nat), Trips (2 ^ (a + m) - 2 ^ a) U V →
    Reach (2 ^ (a + m) - 2 ^ a) (.e ((g + 4 * m) :: M) 1 ((4 * a + 1) :: U)) (.e (g :: M) 1 ((4 * (a + m) + 1) :: V))
  | 0, a, g, M, U, V, h => by
    have h : Trips 0 U V := h.cast (by simp)
    cases h
    exact (Reach.refl _).mono (by simp)
  | m + 1, a, g, M, U, V, h => by
    have hp : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [Nat.pow_succ]; omega
    have hle : 2 ^ (a + 1) ≤ 2 ^ (a + 1 + m) := Nat.pow_le_pow_right (by omega) (by omega)
    have := pow_pos2 a
    rw [show a + (m + 1) = a + 1 + m by omega] at h ⊢
    obtain ⟨W, h1, h2⟩ := Trips.split (2 ^ a) (n := 2 ^ (a + 1 + m) - 2 ^ (a + 1)) (h.cast (by omega))
    have h3 := hop (g + 4 * m) a M U
    have h4 := exit a ((g + 4 * m) :: M) U W h1
    have h5 := climbE m (a + 1) g M W V h2
    exact ((h3.trans h4).trans h5).mono (by omega)

/-- The same beyond the last gap, or at a last gap 0. -/
theorem climb_inf {M : List Nat} (hM : M = [] ∨ M = [0]) : ∀ (m a : Nat) (U V : List Nat), Trips (2 ^ (a + m) - 2 ^ a) U V →
    Reach (2 ^ (a + m) - 2 ^ a) (.e M 1 ((4 * a + 1) :: U)) (.e M 1 ((4 * (a + m) + 1) :: V))
  | 0, a, U, V, h => by
    have h : Trips 0 U V := h.cast (by simp)
    cases h
    exact (Reach.refl _).mono (by simp)
  | m + 1, a, U, V, h => by
    have hp : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [Nat.pow_succ]; omega
    have hle : 2 ^ (a + 1) ≤ 2 ^ (a + 1 + m) := Nat.pow_le_pow_right (by omega) (by omega)
    have := pow_pos2 a
    rw [show a + (m + 1) = a + 1 + m by omega] at h ⊢
    obtain ⟨W, h1, h2⟩ := Trips.split (2 ^ a) (n := 2 ^ (a + 1 + m) - 2 ^ (a + 1)) (h.cast (by omega))
    have h3 : Reach 0 (.e M 1 ((4 * a + 1) :: U)) (.a M 0 ((4 * a + 5) :: U)) := by
      rw [show 4 * a + 5 = 4 + (4 * a + 1) by omega]
      rcases hM with rfl | rfl
      · refine Reach.head (g := .a [] 1 (1 :: (4 * a + 1) :: U)) rfl ?_
        refine Reach.head (g := .a [0] 0 (1 :: (4 * a + 1) :: U)) rfl ?_
        refine Reach.head (g := .e [0] (4 + (4 * a + 1)) U) rfl ?_
        exact Reach.head rfl (.refl _)
      · refine Reach.head (g := .a [] 0 (1 :: (4 * a + 1) :: U)) rfl ?_
        refine Reach.head (g := .e [] (4 + (4 * a + 1)) U) rfl ?_
        refine Reach.head (g := .a [] 1 ((4 + (4 * a + 1)) :: U)) rfl ?_
        exact Reach.head rfl (.refl _)
    have h4 := exit a M U W h1
    have h5 := climb_inf hM m (a + 1) W V h2
    exact ((h3.trans h4).trans h5).mono (by omega)

/-- E goes through the gaps `L` in front of the digit `a` with at most `h` trips of the word behind it.  The answer is the
rest of the gaps, the digit and the trips made. -/
def eat : Nat → Nat → Runs → Nat → Nat → Runs × Nat × Nat
  | 0, _, L, a, t => (L, a, t)
  | _ + 1, _, [], a, t => ([], a, t)
  | fuel + 1, h, (g, c) :: M, a, t =>
    if g = 3 then eat fuel h M (a + c) t
    else if g < 4 ∨ c = 0 then ((g, c) :: M, a, t)
    else
      let m := min (g / 4) ((h - t) >>> a + 1).log2
      let L := push (g - 4 * m) 1 (push g (c - 1) M)
      let t := t + (1 <<< (a + m) - 1 <<< a)
      if m = g / 4 ∧ g % 4 = 3 then eat fuel h L (a + m) t else (L, a + m, t)

theorem eat_sound : ∀ (fuel h : Nat) (L : Runs) (a t : Nat), ∃ n, (eat fuel h L a t).2.2 = t + n ∧
    ∀ U V, Trips n U V → Reach n (.e (ex L) 1 ((4 * a + 1) :: U))
      (.e (ex (eat fuel h L a t).1) 1 ((4 * (eat fuel h L a t).2.1 + 1) :: V)) := by
  have triv : ∀ (L : Runs) (a t : Nat), ∃ n, t = t + n ∧ ∀ U V, Trips n U V →
      Reach n (.e (ex L) 1 ((4 * a + 1) :: U)) (.e (ex L) 1 ((4 * a + 1) :: V)) := by
    intro L a t
    refine ⟨0, rfl, fun U V h => ?_⟩
    cases h
    exact .refl _
  intro fuel h
  induction fuel with
  | zero => intro L a t; exact triv L a t
  | succ fuel ih =>
    intro L a t
    cases L with
    | nil => exact triv [] a t
    | cons gc M =>
      obtain ⟨g, c⟩ := gc
      rw [eat]
      split
      · next hg =>
        subst hg
        obtain ⟨n, h1, h2⟩ := ih M (a + c) t
        refine ⟨n, h1, fun U V hU => ?_⟩
        have h3 := hop3s c (4 * a + 1) (ex M) U
        rw [show 4 * a + 1 + 4 * c = 4 * (a + c) + 1 by omega] at h3
        exact (h3.trans (h2 U V hU)).mono (by omega)
      · split
        · exact triv ((g, c) :: M) a t
        · next hg =>
          simp only [Nat.shiftLeft_eq, Nat.one_mul]
          generalize hm : min (g / 4) ((h - t) >>> a + 1).log2 = m
          have hmg : 4 * m ≤ g := by omega
          have e : ex ((g, c) :: M) = g :: ex (push g (c - 1) M) := by
            rw [ex_push, ← List.cons_append, ← List.replicate_succ, show c - 1 + 1 = c by omega]; rfl
          have step : ∀ U V, Trips (2 ^ (a + m) - 2 ^ a) U V → Reach (2 ^ (a + m) - 2 ^ a)
              (.e (ex ((g, c) :: M)) 1 ((4 * a + 1) :: U))
              (.e (ex (push (g - 4 * m) 1 (push g (c - 1) M))) 1 ((4 * (a + m) + 1) :: V)) := by
            intro U V hU
            have h1 := climbE m a (g - 4 * m) (ex (push g (c - 1) M)) U V hU
            rw [Nat.sub_add_cancel hmg] at h1
            rw [e, ex_push1]
            exact h1
          split
          · obtain ⟨n, h1, h2⟩ := ih (push (g - 4 * m) 1 (push g (c - 1) M)) (a + m) (t + (2 ^ (a + m) - 2 ^ a))
            refine ⟨2 ^ (a + m) - 2 ^ a + n, by omega, fun U V hU => ?_⟩
            obtain ⟨W, h3, h4⟩ := Trips.split _ hU
            exact (step U W h3).trans (h2 W V h4)
          · exact ⟨_, rfl, step⟩

/-- The digit `a + 1` asks for `2^a` trips of the word behind it.  After the first `2^m`, `m < a`, there is a new gap and the
digit is `m + 1`. -/
theorem desc_one {m a : Nat} (h : m < a) (M U V : List Nat) (hU : Trips (2 ^ m) U V) :
    Reach (2 ^ m) (.a M 0 ((4 * a + 5) :: U)) (.a ((4 * (a - m) - 1) :: M) 0 ((4 * m + 5) :: V)) := by
  have hp := pow_pos2 m
  obtain ⟨W, h1, h2⟩ := Trips.split 1 (n := 2 ^ (0 + m) - 2 ^ 0) (hU.cast (by simp; omega))
  cases h1 with
  | succ t z =>
    cases z
    have h3 := t ((4 * a + 3) :: M)
    have h4 := hop (4 * a - 1) 0 M W
    rw [show 4 * a - 1 + 4 = 4 * a + 3 by omega] at h4
    have h5 := count_up m 0 (4 * (a - m) - 1) M W V h2
    rw [Nat.zero_add, show 4 * (a - m) - 1 + 4 * m = 4 * a - 1 by omega] at h5
    exact Reach.head (g := .a ((4 * a + 3) :: M) (3 + hd U) U.tail) rfl
      (((h3.trans h4).trans h5).mono (by simp; omega))

/-- The gaps and the digit after `T` trips: one new gap for every 1 in the binary digits of `T`. -/
def desc : Nat → Nat → Runs → Nat → Option (Runs × Nat)
  | 0, _, _, _ => none
  | fuel + 1, T, L, a =>
    if T = 0 then some (L, a) else
      let m := T.log2
      if m < a then desc fuel (T - 1 <<< m) (push (4 * (a - m) - 1) 1 L) m else none

theorem desc_sound : ∀ (fuel T : Nat) (L : Runs) (a : Nat) (L' : Runs) (a' : Nat), desc fuel T L a = some (L', a') →
    ∀ U V, Trips T U V → Reach T (.a (ex L) 0 ((4 * a + 5) :: U)) (.a (ex L') 0 ((4 * a' + 5) :: V))
  | 0, _, _, _, _, _, h => by cases h
  | fuel + 1, T, L, a, L', a', h => by
    intro U V hU
    rw [desc] at h
    split at h
    · next h0 => cases h; subst h0; cases hU; exact .refl _
    · next h0 =>
      simp only [Nat.shiftLeft_eq, Nat.one_mul] at h
      split at h
      · next hm =>
        have hle := Nat.log2_self_le h0
        obtain ⟨W, h1, h2⟩ := Trips.split (2 ^ T.log2) (n := T - 2 ^ T.log2) (hU.cast (by omega))
        have h3 := desc_one hm (ex L) U W h1
        have h4 := desc_sound fuel _ _ _ _ _ h W V h2
        rw [ex_push1] at h4
        exact (h3.trans h4).mono (by omega)
      · cases h

/-! ## How far to jump (nothing to prove here) -/

/-- A guess for the number of trips before the far end of the word matters, not more than `cap`; `dep` bounds the depth of
the recursion. -/
def hor : Nat → Nat → Runs → Nat → Nat
  | 0, _, _, _ => 0
  | fuel + 1, dep, U, cap =>
    if cap = 0 ∨ dep = 0 then 0 else
      match pop U with
      | none => 0
      | some (x, s) => if x % 4 = 1 then walkH fuel dep (x / 4) s cap 0 else 0
where
  walkH : Nat → Nat → Nat → Runs → Nat → Nat → Nat
  | 0, _, _, _, _, t => t
  | fuel + 1, dep, d, s, cap, t =>
    let z := zeroRun s
    if 2 ≤ z.1 then
      let j := z.1 / 2
      if d + j > cap.log2 + 2 then cap else
        let t := t + (1 <<< (d + j) - 1 <<< d)
        if cap ≤ t then cap else walkH fuel dep (d + j) (push 1 (z.1 % 2) z.2) cap t
    else
      match pop s with
      | none => t
      | some (y, s) =>
        if y % 4 ≠ 1 then t
        else if y = 1 then
          if d > cap.log2 + 1 then (if s.isEmpty then t else cap) else
            match pop s with
            | none => t
            | some (w, r) =>
              let t := t + 1 <<< d
              if cap ≤ t then cap
              else if w % 4 = 1 then walkH fuel dep (d + w / 4 + 1) r cap t else t
        else
          let c := y / 4 - 1
          let q := ((cap - t - 1) >>> d + 1) <<< c
          min cap (t + ((hor fuel (dep - 1) s q) >>> c) <<< d)

/-- Fuel that does not run out. -/
abbrev lots : Nat := 10 ^ 15

/-- `hor` with a depth that grows with the size of `cap`. -/
def horizon2 (U : Runs) (cap : Nat) : Nat := hor lots (16 * cap.log2 + 1000) U cap

/-- The size of the trips that the next gaps ask for. -/
def want : Runs → Nat → Nat → Nat
  | [], _, w => w
  | (g, c) :: M, a, w =>
    if g % 4 = 3 then (if g = 3 then want M (a + c) w else want M (a + c * (g / 4 + 1)) (a + c * (g / 4 + 1)))
    else if 4 ≤ g then a + g / 4 else w

/-! ## The simulator -/

/-- A frame with its lists as runs. -/
inductive RFr where
  | a (L : Runs) (p : Nat) (R : Runs)
  | e (L : Runs) (k : Nat) (R : Runs)
  deriving Repr

def RFr.fr : RFr → Fr
  | .a L p R => .a (ex L) p (ex R)
  | .e L k R => .e (ex L) k (ex R)

/-- One rule at an A frame that reads the first block. -/
def ruleA (L R : Runs) : Option (RFr × Nat) :=
  match pop R with
  | none => some (.e L 4 [], 1)
  | some (0, R) =>
    let u := pop0 R
    let v := pop0 u.2
    match u.1 with
    | 0 => some (.e L (4 + v.1) v.2, 1)
    | b + 1 => some (.a (push b 1 L) (3 + v.1) v.2, 1)
  | some (1, R) => let u := pop0 R; some (.e L (4 + u.1) u.2, 1)
  | some (b + 2, R) => let u := pop0 R; some (.a (push b 1 L) (3 + u.1) u.2, 1)

/-- One rule at an E frame. -/
def ruleE (L : Runs) (k : Nat) (R : Runs) : Option (RFr × Nat) :=
  match pop L with
  | none => some (.a [] 1 (push k 1 R), 1)
  | some (0, L) =>
    match pop L with
    | none => some (.a [] 0 (push k 1 R), 1)
    | some (0, L) => some (.e L 1 (push k 1 R), 1)
    | some (g + 1, L) => some (.a (push g 1 L) 0 (push k 1 R), 1)
  | some (1, L) =>
    match pop L with
    | some (0, L) => some (.a (push 0 1 L) (k + 1) R, 1)
    | _ => none
  | some (2, L) => some (.e L 2 (push k 1 R), 1)
  | some (g + 3, L) => some (.a (push g 1 L) 1 (push k 1 R), 1)

theorem ruleA_sound {L R : Runs} {g : RFr} {n : Nat} (h : ruleA L R = some (g, n)) : Reach n (.a (ex L) 0 (ex R)) g.fr := by
  unfold ruleA at h
  split at h
  · next hR => cases h; rw [pop_none hR]; exact .of_step rfl
  · next s hR =>
    rw [pop_some hR]
    have h1 := pop0_spec s
    have h2 := pop0_spec (pop0 s).2
    dsimp only at h
    split at h
    · next hb =>
      cases h
      refine Reach.of_step (n := 12) ?_
      simp only [mstep, h1.1, hb, h1.2, h2.1, h2.2, RFr.fr]
    · next b hb =>
      cases h
      refine Reach.of_step (n := b + 12) ?_
      simp only [mstep, h1.1, hb, h1.2, h2.1, h2.2, RFr.fr, ex_push1]
  · next s hR =>
    cases h
    have h1 := pop0_spec s
    rw [pop_some hR]
    refine Reach.of_step (n := 8) ?_
    simp only [mstep, h1.1, h1.2, RFr.fr]
  · next b s hR =>
    cases h
    have h1 := pop0_spec s
    rw [pop_some hR]
    refine Reach.of_step (n := b + 8) ?_
    simp only [mstep, h1.1, h1.2, RFr.fr, ex_push1]

theorem ruleE_sound {L R : Runs} {k : Nat} {g : RFr} {n : Nat} (h : ruleE L k R = some (g, n)) :
    Reach n (.e (ex L) k (ex R)) g.fr := by
  unfold ruleE at h
  split at h
  · next hL => cases h; rw [pop_none hL]; simp only [RFr.fr, ex_push1]; exact .of_step rfl
  · next s hL =>
    rw [pop_some hL]
    split at h
    · next hs => cases h; rw [pop_none hs]; simp only [RFr.fr, ex_push1]; exact .of_step rfl
    · next hs => cases h; rw [pop_some hs]; simp only [RFr.fr, ex_push1]; exact .of_step rfl
    · next hs => cases h; rw [pop_some hs]; simp only [RFr.fr, ex_push1]; exact .of_step rfl
  · next s hL =>
    rw [pop_some hL]
    split at h
    · next hs => cases h; rw [pop_some hs]; simp only [RFr.fr, ex_push1]; exact .of_step rfl
    · cases h
  · next hL => cases h; rw [pop_some hL]; simp only [RFr.fr, ex_push1]; exact .of_step rfl
  · next hL => cases h; rw [pop_some hL]; simp only [RFr.fr, ex_push1]; exact .of_step rfl

/-- E in front of the digit `a` beyond the last gap. -/
def jumpInf (L : Runs) (a : Nat) (U : Runs) : Option (RFr × Nat) :=
  let h := horizon2 U (1 <<< (2 * a + 4096))
  let m := (h >>> a + 1).log2
  let t := 1 <<< (a + m) - 1 <<< a
  if m = 0 then none else (adv lots t U).map fun V => (.e L 1 (push (4 * (a + m) + 1) 1 V), t)

/-- E in front of the digit `a` and the gaps `L`. -/
def jumpE (L : Runs) (a : Nat) (U : Runs) : Option (RFr × Nat) :=
  let w := want L a 0
  let h := if w = 0 then 0 else horizon2 U (1 <<< w)
  let r := eat lots h L a 0
  match r.1 with
  | (g + 4, c + 1) :: M =>
    match desc lots (h - r.2.2) (push g 1 (push (g + 4) c M)) r.2.1 with
    | none => none
    | some (L', a') =>
      let t := r.2.2 + (h - r.2.2)
      (adv lots t U).map fun V => (.a L' 0 (push (4 * a' + 5) 1 V), t)
  | _ => (adv lots r.2.2 U).map fun V => (.e r.1 1 (push (4 * r.2.1 + 1) 1 V), r.2.2)

theorem jumpInf_sound {L U : Runs} {a n : Nat} {g : RFr} (hL : ex L = [] ∨ ex L = [0]) (h : jumpInf L a U = some (g, n)) :
    Reach n (.e (ex L) 1 ((4 * a + 1) :: ex U)) g.fr := by
  unfold jumpInf at h
  simp only [Nat.shiftLeft_eq, Nat.one_mul] at h
  split at h
  · cases h
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨V, hV, h⟩ := h
    cases h
    simp only [RFr.fr, ex_push1]
    exact climb_inf hL _ _ _ _ (adv_sound _ _ _ _ hV)

theorem jumpE_sound {L U : Runs} {a n : Nat} {g : RFr} (h : jumpE L a U = some (g, n)) :
    Reach n (.e (ex L) 1 ((4 * a + 1) :: ex U)) g.fr := by
  unfold jumpE at h
  dsimp only at h
  generalize (if want L a 0 = 0 then 0 else horizon2 U (1 <<< want L a 0)) = hz at h
  obtain ⟨m, h1, h2⟩ := eat_sound lots hz L a 0
  rw [Nat.zero_add] at h1
  generalize eat lots hz L a 0 = r at h h1 h2
  obtain ⟨L1, a1, t1⟩ := r
  dsimp only at h h1 h2
  subst h1
  split at h
  · next g c M =>
    split at h
    · cases h
    · next L' a' hd =>
      rw [Option.map_eq_some_iff] at h
      obtain ⟨V, hV, h⟩ := h
      cases h
      obtain ⟨W, h3, h4⟩ := Trips.split _ (adv_sound _ _ _ _ hV)
      have h5 := h2 _ _ h3
      have e : ex ((g + 4, c + 1) :: M) = (g + 4) :: ex (push (g + 4) c M) := by rw [ex_push]; rfl
      rw [e] at h5
      have h6 := hop g a1 (ex (push (g + 4) c M)) W
      have h7 := desc_sound _ _ _ _ _ _ hd W (ex V) h4
      rw [ex_push1] at h7
      simp only [RFr.fr, ex_push1]
      exact ((h5.trans h6).trans h7).mono (by omega)
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨V, hV, h⟩ := h
    cases h
    simp only [RFr.fr, ex_push1]
    exact h2 _ _ (adv_sound _ _ _ _ hV)

/-- A in front of the digit `a + 1`: the `2^a` trips it asks for, or as many of them as there are. -/
def jumpA (L : Runs) (a : Nat) (U : Runs) : Option (RFr × Nat) :=
  let h := horizon2 U (1 <<< a)
  if h = 0 then none
  else if h >>> a = 0 then
    match desc lots h L a with
    | none => none
    | some (L', a') => (adv lots h U).map fun V => (.a L' 0 (push (4 * a' + 5) 1 V), h)
  else (adv lots (1 <<< a) U).map fun V => (.e L 1 (push (4 * a + 5) 1 V), 1 <<< a)

theorem jumpA_sound {L U : Runs} {a n : Nat} {g : RFr} (h : jumpA L a U = some (g, n)) :
    Reach n (.a (ex L) 0 ((4 * a + 5) :: ex U)) g.fr := by
  unfold jumpA at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · next L' a' hd =>
        rw [Option.map_eq_some_iff] at h
        obtain ⟨V, hV, h⟩ := h
        cases h
        simp only [RFr.fr, ex_push1]
        exact desc_sound _ _ _ _ _ _ hd _ _ (adv_sound _ _ _ _ hV)
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨V, hV, h⟩ := h
      cases h
      simp only [Nat.shiftLeft_eq, Nat.one_mul] at hV ⊢
      simp only [RFr.fr, ex_push1]
      exact exit a _ _ _ (adv_sound _ _ _ _ hV)

/-- A move: a jump where there is one, else a rule.  The answer has the new frame, the number of steps it takes at least, and
a flag that says not to look for a jump at the next A frame. -/
def move : Bool → RFr → Option (RFr × Nat × Bool)
  | z, .a L (p + 1) R => some (.a (push 0 (p + 1) L) 0 R, 0, z)
  | z, .a L 0 R =>
    match pop R with
    | some (b, U) =>
      if z = false ∧ b % 4 = 1 ∧ 5 ≤ b then
        match jumpA L (b / 4 - 1) U with
        | some (g, n) => some (g, n, false)
        | none => (ruleA L R).map fun r => (r.1, r.2, true)
      else (ruleA L R).map fun r => (r.1, r.2, z)
    | none => (ruleA L R).map fun r => (r.1, r.2, z)
  | _, .e ((0, c + 2) :: M) k R =>
    some (.e (push 0 (c % 2) M) 1 (push 1 (c / 2) (push k 1 R)), 0, false)
  | _, .e L k R =>
    let rule := (ruleE L k R).map fun r => (r.1, r.2, false)
    if k = 1 then
      match pop R with
      | none => rule
      | some (x, U) =>
        match L with
        | [] => if x % 4 = 1 then (match jumpInf L (x / 4) U with | some (g, n) => some (g, n, false) | none => rule) else rule
        | [(0, 1)] => if x % 4 = 1 then (match jumpInf L (x / 4) U with | some (g, n) => some (g, n, false) | none => rule) else rule
        | (g, c) :: M =>
          if g = 3 ∧ x % 4 ≠ 1 then some (.e M 1 (push (x + 4 * c) 1 U), 0, false)
          else if 3 ≤ g ∧ x % 4 = 1 then (match jumpE L (x / 4) U with | some (g, n) => some (g, n, true) | none => rule)
          else rule
    else rule

theorem move_sound {z z' : Bool} {f g : RFr} {n : Nat} (h : move z f = some (g, n, z')) : Reach n f.fr g.fr := by
  have mapA : ∀ {L R : Runs} {z : Bool}, (ruleA L R).map (fun r => (r.1, r.2, z)) = some (g, n, z') →
      Reach n (.a (ex L) 0 (ex R)) g.fr := by
    intro L R z h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨⟨g', n'⟩, h1, h2⟩ := h
    cases h2
    exact ruleA_sound h1
  have mapE : ∀ {L R : Runs} {k : Nat} {z : Bool}, (ruleE L k R).map (fun r => (r.1, r.2, z)) = some (g, n, z') →
      Reach n (.e (ex L) k (ex R)) g.fr := by
    intro L R k z h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨⟨g', n'⟩, h1, h2⟩ := h
    cases h2
    exact ruleE_sound h1
  unfold move at h
  split at h
  · next L p R =>
    cases h
    simp only [RFr.fr, ex_push]
    exact fill _ _ _
  · next L R =>
    split at h
    · next b U hR =>
      split at h
      · next hb =>
        split at h
        · next hj =>
          cases h
          have := jumpA_sound hj
          rw [show 4 * (b / 4 - 1) + 5 = b by omega] at this
          simpa only [RFr.fr, pop_some hR] using this
        · exact mapA h
      · exact mapA h
    · exact mapA h
  · next c M k R =>
    cases h
    simp only [RFr.fr, ex_push, ex]
    have h1 := unfill' (c / 2) k (List.replicate (c % 2) 0 ++ ex M) (ex R)
    rw [zeros, ← List.append_assoc, List.replicate_append_replicate, show 2 * (c / 2) + 2 + c % 2 = c + 2 by omega] at h1
    exact h1
  · next L k R _ =>
    dsimp only at h
    split at h
    · next hk =>
      subst hk
      split at h
      · exact mapE h
      · next x U hR =>
        have jx : ∀ {g : RFr} {n : Nat}, x % 4 = 1 → Reach n (.e (ex L) 1 ((4 * (x / 4) + 1) :: ex U)) g.fr →
            Reach n (.e (ex L) 1 (ex R)) g.fr := by
          intro g n hx h
          rw [show 4 * (x / 4) + 1 = x by omega] at h
          rwa [pop_some hR]
        split at h
        · split at h
          · next hx =>
            split at h
            · next hj => cases h; exact jx hx (jumpInf_sound (.inl rfl) hj)
            · exact mapE h
          · exact mapE h
        · split at h
          · next hx =>
            split at h
            · next hj => cases h; exact jx hx (jumpInf_sound (.inr rfl) hj)
            · exact mapE h
          · exact mapE h
        · next g' c M _ _ =>
          split at h
          · next hg =>
            obtain ⟨rfl, _⟩ := hg
            cases h
            simp only [RFr.fr, ex_push, pop_some hR]
            exact hop3s c x (ex M) (ex U)
          · split at h
            · next hx =>
              split at h
              · next hj => cases h; exact jx hx.2 (jumpE_sound hj)
              · exact mapE h
            · exact mapE h
    · exact mapE h

/-- `k` moves; `t` counts machine steps from below. -/
def go2 : Nat → Bool → RFr → Nat → Option Nat
  | 0, _, _, t => some t
  | k + 1, z, f, t =>
    match move z f with
    | some (g, n, z) => go2 k z g (t + n)
    | none => none

theorem go2_sound : ∀ (k : Nat) (z : Bool) (f : RFr) (t t' : Nat), go2 k z f t = some t' → ∃ g n, t' = t + n ∧ Reach n f.fr g
  | 0, _, f, t, t', h => by cases h; exact ⟨f.fr, 0, rfl, .refl _⟩
  | k + 1, z, f, t, t', h => by
    unfold go2 at h
    split at h
    · next g n z hj =>
      obtain ⟨g', n', h1, h2⟩ := go2_sound k _ g _ _ h
      exact ⟨g', n + n', by omega, (move_sound hj).trans h2⟩
    · cases h

/-- A run of `k` moves from blank tape that counts at least `2^T` steps. -/
def reaches2 (k T : Nat) : Bool :=
  match go2 k false (.a [] 0 []) 0 with
  | some t => decide (T ≤ t.log2 ∧ t ≠ 0)
  | none => false

theorem runs_of_reaches2 {k T : Nat} (h : reaches2 k T = true) : ∃ c, steps (2 ^ T) init = some c := by
  unfold reaches2 at h
  split at h
  · next t ht =>
    obtain ⟨hT, h0⟩ := of_decide_eq_true h
    obtain ⟨g, n, h1, m, h2, h3⟩ := go2_sound k false (.a [] 0 []) 0 t ht
    have h4 : (RFr.a [] 0 []).fr.cfg = init := f0_cfg
    rw [h4] at h3
    have h5 : 2 ^ T ≤ t := Nat.le_trans (Nat.pow_le_pow_right (by omega) hT) (Nat.log2_self_le h0)
    have e : m = 2 ^ T + (m - 2 ^ T) := by omega
    rw [e] at h3
    exact steps_le trans h3
  · cases h

end H5088
