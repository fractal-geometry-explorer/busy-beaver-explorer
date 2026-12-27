import Chain
import Bound

/-!
# Through the third event, and a chain of 4.67 * 10^35 counters behind it

At visit 1482 the region is `aaa`, 230 counters in state 3 and 221 cells of junk, and the block has one pair.  `plan` runs the junk on its own through all
the questions that reach it before the event (`P = 25,741,417`), computes with `through` how many double visits that takes
(`K`, about `1.4 * 10^36`), and runs the visit of the event on the exact region.  The block of about `2 K` pairs becomes the new reservoir, so there
are `M`, more than `4.67 * 10^35`, counters in state 3 in front of the new junk; `plan` checks that this junk answers its first question, and
`far_chain` does the rest.  `plan_sound` proves that this is a run of the machine.  Kernel only; `plan` is evaluated in `Far.lean`.
-/

namespace H136824

open TM

/-! ## The junk on its own -/

/-- Run from the left end of the tape `l.reverse ++ r` until the head leaves it on the left: the state and the tape then. -/
def leave : Nat → List Bool → List Bool → St → Option (St × List Bool)
  | 0, _, _, _ => none
  | f + 1, l, r, q =>
    match trans q (r.headD false) with
    | none => none
    | some (w, .R, s) => leave f (w :: l) r.tail s
    | some (w, .L, s) =>
      match l with
      | [] => some (s, w :: r.tail)
      | a :: l => leave f l (a :: w :: r.tail) s

theorem leave_sound : ∀ (f : Nat) (l r : List Bool) (q q' : St) (r' : List Bool), leave f l r q = some (q', r') →
    ∃ k, ∀ L : Tape, steps k ⟨app l L, app r blank, q⟩ = some ⟨tail L, cons (L 0) (app r' blank), q'⟩ := by
  intro f
  induction f with
  | zero => intro l r q q' r' h; cases h
  | succ f ih =>
    intro l r q q' r' h
    have hs : ∀ L : Tape, step ⟨app l L, app r blank, q⟩ = match trans q (r.headD false) with
        | none => none
        | some (w, .R, s) => some ⟨cons w (app l L), app r.tail blank, s⟩
        | some (w, .L, s) => some ⟨tail (app l L), cons (app l L 0) (cons w (app r.tail blank)), s⟩ := by
      intro L; simp only [step, TM.step, app_head, app_tail]
      cases trans q (r.headD false) with
      | none => rfl
      | some t => obtain ⟨w, d, s⟩ := t; cases d <;> rfl
    simp only [leave] at h
    split at h
    · cases h
    · rename_i w s e
      obtain ⟨k, h1⟩ := ih _ _ _ _ _ h
      refine ⟨1 + k, fun L => steps_seq trans (steps_succ_of_step trans 0 ?_) (h1 L)⟩
      exact (hs L).trans (by rw [e]; rfl)
    · rename_i w s e
      split at h
      · cases h
        refine ⟨1, fun L => steps_succ_of_step trans 0 ?_⟩
        exact (hs L).trans (by rw [e]; rfl)
      · obtain ⟨k, h1⟩ := ih _ _ _ _ _ h
        refine ⟨1 + k, fun L => steps_seq trans (steps_succ_of_step trans 0 ?_) (h1 L)⟩
        exact (hs L).trans (by rw [e]; rfl)

/-- `leave` from the left end, for one state to come back in. -/
def back (q q' : St) (r : List Bool) : Option (List Bool) :=
  match leave 1000000 [] r q with
  | some (s, r') => if s = q' then some r' else none
  | none => none

theorem back_sound {q q' : St} {r r' : List Bool} (h : back q q' r = some r') : In q q' (app r blank) (app r' blank) := by
  unfold back at h
  split at h
  · rename_i e
    split at h
    · rename_i e'; subst e'; cases h; exact leave_sound _ _ _ _ _ _ e
    · cases h
  · cases h

/-- One question to the junk. -/
def answer (r : List Bool) : Option (List Bool) :=
  match leave 1000000 [] r .A with
  | some (.D, x) => (back .A .D x).bind fun y => (back .C .B y).bind fun z => back .E .B z
  | some (.B, x) => (back .E .B x).bind fun y => (back .A .B y).bind fun z => (back .E .B z).bind fun w => back .C .D w
  | _ => none

theorem answer_sound {r r' : List Bool} (h : answer r = some r') : Ask (app r blank) (app r' blank) := by
  unfold answer at h
  split at h
  · rename_i x e
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨y, h1, z, h2, h3⟩ := h
    exact .inl ⟨_, _, _, leave_sound _ _ _ _ _ _ e, back_sound h1, back_sound h2, back_sound h3⟩
  · rename_i x e
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨y, h1, z, h2, w, h3, h4⟩ := h
    exact .inr ⟨_, _, _, _, leave_sound _ _ _ _ _ _ e, back_sound h1, back_sound h2, back_sound h3, back_sound h4⟩
  · cases h

def answers : Nat → List Bool → Option (List Bool)
  | 0, r => some r
  | t + 1, r => match answer r with
    | none => none
    | some r' => answers t r'

theorem asks_first {X Z : Tape} (h : Ask X Z) : ∀ (t : Nat) (Y : Tape), Asks t Z Y → Asks (t + 1) X Y
  | 0, _, e => by cases e; exact ⟨X, rfl, h⟩
  | t + 1, _, ⟨W, h1, h2⟩ => ⟨W, asks_first h t W h1, h2⟩

theorem answers_sound : ∀ (t : Nat) (r r' : List Bool), answers t r = some r' → Asks t (app r blank) (app r' blank)
  | 0, r, r', h => by cases h; rfl
  | t + 1, r, r', h => by
    simp only [answers] at h
    split at h
    · cases h
    · rename_i x e
      exact asks_first (answer_sound e) t _ (answers_sound t _ _ h)

/-! ## The plan -/

/-- The most questions to a counter in state `s` of which it hands on `u`. -/
def most (s u : Nat) : Nat :=
  let t := u + u / 3
  if pass s (t + 2) = u then t + 2 else if pass s (t + 1) = u then t + 1 else t

/-- The junk at the visit 1482, from the region `r`. -/
def junk (r : List Bool) : List Bool := r.drop (6 + 12 * 230)

def cells (ss : List Nat) : List Bool := ss.flatMap cw

theorem app_cells (ss : List Nat) (r : List Bool) : app (cells ss ++ r) blank = chain ss (app r blank) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [cells, List.flatMap_cons, List.append_assoc, ← app_app, ← cells, ih]; rfl

@[irreducible] def P : Nat := 25741417
@[irreducible] def three : List Nat := List.replicate 230 3
@[irreducible] def K : Nat := (List.range 230).foldl (fun u _ => most 3 u) P
theorem three_lt : ∀ s ∈ three, s < 4 := by
  intro s hs; unfold three at hs; rw [(List.mem_replicate.1 hs).2]; decide

/-- Pairs of the block that become the new reservoir, without one. -/
def B (j : Nat) : Nat := 2 * K + 1 - j
/-- The new junk, with the pairs that do not fill a counter. -/
def junk4 (j : Nat) (r : List Bool) : List Bool := (List.replicate ((B j - 2) % 6) [false, true]).flatten ++ false :: r

/-- The visit of the event, on the region `r` and a window of `j` pairs of the block. -/
def last (j : Nat) (r : List Bool) : Option (List Bool) :=
  match reg regFuel ⟨pw j ++ [true], r, .A⟩ 0 with
  | some (⟨[], true :: r', .C⟩, _) => some r'
  | _ => none

/-- The region in the middle of the last double visit. -/
def middle (r : List Bool) : List Bool := [false, true, true, true, true, true] ++ (cells (moved three K) ++ r)

/-- The whole computation; `a` is the number of counters it promises after the event. -/
def plan (j a : Nat) : Bool :=
  match vrun 1481 0 [false, true] 5 with
  | some (0, r, _) =>
    r == [false, true, false, true, false, true] ++ (cells three ++ junk r) &&
    through three K == P && j ≤ 2 * K && a ≤ (B j - 2) / 6 && 2 ≤ B j &&
    match answers P (junk r) with
    | some r1 => match last j (middle r1) with
      | some r2 => (answer (junk4 j r2)).isSome
      | none => false
    | none => false
  | _ => false

theorem reservoir (m : Nat) (hm : 2 ≤ m) (r : List Bool) :
    cons false (cons true (cons false (rep m [true, false] (app r blank)))) =
      hd (chain (List.replicate ((m - 2) / 6) 3) (app ((List.replicate ((m - 2) % 6) [false, true]).flatten ++ false :: r) blank)) := by
  have h1 : ∀ (n : Nat) (X : Tape), cons false (rep n [true, false] X) = rep n [false, true] (cons false X) := by
    intro n; induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro X; show cons false (cons true (cons false (rep n _ X))) = _; rw [ih]; rfl
  have h2 : ∀ (n : Nat) (s : List Bool), app ((List.replicate n [false, true]).flatten ++ s) blank = rep n [false, true] (app s blank) := by
    intro n; induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro s; rw [List.replicate_succ, List.flatten_cons, List.append_assoc, ← app_app, ih]; rfl
  have h3 : ∀ (n : Nat) (X : Tape), chain (List.replicate n 3) X = rep (6 * n) [false, true] X := by
    intro n; induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro X; rw [List.replicate_succ, chain, ih]; rfl
  rw [h1, h2, h3, ← rep_add]
  obtain ⟨p, rfl⟩ : ∃ p, m = 2 + p := ⟨m - 2, by omega⟩
  rw [show 6 * ((2 + p - 2) / 6) + (2 + p - 2) % 6 = p by omega, rep_add]
  rfl

/-- **If the plan checks, the machine runs for `t` steps with `4^M ≤ 3^M * (t + 1)`, for some `M ≥ a`.** -/
theorem plan_sound {j a : Nat} (h : plan j a = true) :
    ∃ M t c, a ≤ M ∧ 4 ^ M ≤ 3 ^ M * (t + 1) ∧ steps t init = some c := by
  unfold plan at h
  split at h
  · rename_i r t0 e
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hr, hK⟩, hj⟩, ha⟩, hB⟩, h⟩ := h
    split at h
    · rename_i r1 e1
      split at h
      · rename_i r2 e2
        obtain ⟨r3, e3⟩ := Option.isSome_iff_exists.1 h
        -- to the visit 1482
        have s1 : steps t0 init = some (visit 1 (app r blank)) := vrun_sound _ e start
        rw [hr, ← app_app, app_cells] at s1
        -- all double visits before the event
        have h2 := chain_run three K three_lt
          (by rw [hK]; exact answers_sound P _ _ e1)
        obtain ⟨k2, _, s2⟩ := doubles 0 K _ h2
        -- the first visit of the last double visit
        obtain ⟨k3, _, s3⟩ := visit_app (0 + 2 * K) _ _ _ _ (head_first (chain (moved three K) (app r1 blank)))
        -- the event
        have e4 : ∃ k, reg regFuel ⟨pw j ++ [true], middle r1, .A⟩ 0 = some (⟨[], true :: r2, .C⟩, k) := by
          unfold last at e2
          split at e2
          · cases e2; exact ⟨_, by assumption⟩
          · cases e2
        obtain ⟨k4, e4⟩ := e4
        have s4 := visit_event_j (j := j) (m := B j) (k := k4) (R := app (middle r1) blank) (R' := app r2 blank) (fun L => by
          obtain ⟨k', hk, h1, -⟩ := reg_sound regFuel _ _ 0 k4 e4 L
          rw [hk, Nat.zero_add]; exact h1)
        rw [reservoir (B j) hB r2, middle, ← app_app, app_cells, show j + B j + 1 = 0 + 2 * K + 2 by simp only [B]; omega] at s4
        -- the new reservoir
        obtain ⟨t, c, h5, s5⟩ := far_chain 0 ((B j - 2) / 6) (answer_sound e3)
        have s2' : steps k2 (visit 1 (app [false, true, false, true, false, true] (chain three (app (junk r) blank)))) =
            some (visit (0 + 2 * K + 1) (app [false, true, false, true, false, true] (chain (moved three K) (app r1 blank)))) := by
          rw [show 0 + 2 * K + 1 = 0 + 1 + 2 * K by omega]; exact s2
        have s := steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s1 s2') s3) s4) s5
        rw [Nat.add_comm _ t] at s
        obtain ⟨c', s'⟩ := steps_le trans s
        exact ⟨_, t, c', ha, h5, s'⟩
      · cases h
    · cases h
  · cases h

/-- The bound in powers of ten: `(4/3)^25 > 10^3`. -/
theorem ten {M t a : Nat} (hM : 25 * a ≤ M) (h : 4 ^ M ≤ 3 ^ M * (t + 1)) : 10 ^ (3 * a) ≤ t + 1 := by
  obtain ⟨b, rfl⟩ : ∃ b, M = 25 * a + b := ⟨M - 25 * a, by omega⟩
  have h1 : 3 ^ (25 * a) * 10 ^ (3 * a) ≤ 4 ^ (25 * a) := by
    rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_mul 4, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) a
  have h2 : 3 ^ (25 * a + b) * 10 ^ (3 * a) ≤ 4 ^ (25 * a + b) := by
    rw [Nat.pow_add, Nat.pow_add, Nat.mul_right_comm]
    exact Nat.mul_le_mul h1 (Nat.pow_le_pow_left (by decide) b)
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h2 h) (Nat.pow_pos (by decide))

end H136824
