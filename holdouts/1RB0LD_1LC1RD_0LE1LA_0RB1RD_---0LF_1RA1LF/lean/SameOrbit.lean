import Reduce

/-!
# 1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF halts iff the carry-wave map of group G07 reaches `none`

The holdouts `1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF` (bbchallenge id 141118) and its twin
`1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF` were reduced in Lean (`lean/Wave.lean` in their folders,
`halts_iff`) to the iteration `iter` of a map `next` on digit lists.  This file proves that **this machine's
halting question is the same iteration**: `halts_iff_iter : HaltsFromBlank ↔ ∃ k, G07.iter k = none`.

`G07.waveL`, `G07.wave`, `G07.next`, `G07.iter` below are copied verbatim from
`1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF/lean/Wave.lean` (namespace `H141118`); the two folders cannot be
imported together (both have a module `Machine`), so `tools/embed/same_defs.py` checks that the copies are
textually identical.

The correspondence (found by the embedding screen, `holdouts/EMBEDDING_SCREEN.md`):

* a cycle start `S0 ds` of the G07 machine is the gap `P ds = gap 2 ([4, 6, 7, 14] ++ ds) []` of this machine's
  block machine (same tape);
* from `P (x :: rs)`, 68 macro steps lead to `Wv (x + 61) rs []` (`cycle_prefix`): the wave of value `x + 61`;
* the wave `W a rs ps` of the G07 machine is `Wv a rs ps = gap (a + 1) rs (0 :: ps ++ [14, 7, 6, 4, 2])`: this
  machine's block at the gap is the G07 wave value plus one, so "odd `a`, the wave goes on" is "even block, the
  gap moves on" (`w_pass`), and "even `a`, the wave stops" is "odd block, the gap closes" (`w_stop`);
* at the left end `a = 1` halts in the G07 map and the block 2 halves to 1 and halts here (`wl_one`).

Everything is checked by Lean's kernel.
-/

namespace H141594

/-! ## The G07 map, copied from `H141118` -/

namespace G07

/-- The wave at the left end of the tape (no digit further left): `none` is a halt. -/
def waveL (a : Nat) (ps : List Nat) : Option (List Nat) :=
  if _h1 : a = 1 then none
  else if h2 : a % 2 = 1 then waveL (a / 2) ((a / 2 + 1) :: ps)
  else some (ps.reverse ++ [a / 2 + 3, a / 2])
termination_by a
decreasing_by omega

/-- The wave on the digit `a`, digits `rs` to its left, `ps` written to its right. -/
def wave : Nat → List Nat → List Nat → Option (List Nat)
  | a, [], ps => waveL a ps
  | a, y :: rs, ps =>
    if a % 2 = 1 then wave (y + a / 2) rs ((a / 2 + 1) :: ps)
    else some (ps.reverse ++ (a / 2 + 3) :: (y + a / 2) :: rs)

/-- One cycle: the low digit `x` gains 48 and the wave starts on it. -/
def next : List Nat → Option (List Nat)
  | [] => none
  | x :: rs => wave (x + 61) rs []

/-- The digits at the `k`-th cycle start (`none` once a wave has halted the machine). -/
def iter : Nat → Option (List Nat)
  | 0 => some [26, 13, 9, 6]
  | k + 1 => (iter k).bind next

end G07

/-! ## Macro runs compose -/

theorem mrun_add : ∀ (a b : Nat) (s : MS), mrun (a + b) s = mrun b (mrun a s)
  | 0, b, s => by simp [mrun]
  | a + 1, b, s => by
    rw [show a + 1 + b = (a + b) + 1 by omega, mrun, mrun, mrun_add a b (mnext s)]

/-! ## The correspondence -/

/-- The fixed right end during a wave, nearest first. -/
def F5 : List Nat := [14, 7, 6, 4, 2]

/-- A cycle start of the G07 machine. -/
def P (ds : List Nat) : MS := .gap 2 ([4, 6, 7, 14] ++ ds) []

/-- The G07 wave `W a rs ps`. -/
def Wv (a : Nat) (rs ps : List Nat) : MS := .gap (a + 1) rs (0 :: (ps ++ F5))

/-- One G07 cycle up to its wave: 68 macro steps, the same for every low digit `x` and every rest `rs`. -/
theorem cycle_prefix (x : Nat) (rs : List Nat) : mrun 68 (P (x :: rs)) = Wv (x + 61) rs [] := by
  simp [mrun, mnext, mstep, P, Wv, F5, addH]

theorem start : mrun 90 m0 = P [26, 13, 9, 6] := by decide

theorem pos_F5 : ∀ x ∈ F5, 1 ≤ x := by decide

/-- Odd wave value `a = 2m - 1` on a digit `y`: the gap moves on, the digit `m` stays behind. -/
theorem w_pass (m y : Nat) (rs ps : List Nat) (hm : 1 ≤ m) :
    mstep (2 * m) (y :: rs) (0 :: (ps ++ F5)) = .gap (y + m) rs (0 :: (m :: ps ++ F5)) := by
  have h1 : 2 * m ≠ 0 := by omega
  have h2 : 2 * m % 2 = 0 := by omega
  have h3 : 2 * m / 2 = m := by omega
  simp [mstep, h1, h2, h3, addH]

/-- Even wave value `a = 2j + 2` on a digit `y`: the gap closes, the next cycle starts. -/
theorem w_stop (j y : Nat) (rs ps : List Nat) (hp : ∀ p ∈ ps, 1 ≤ p) :
    mstep (2 * j + 3) (y :: rs) (0 :: (ps ++ F5)) = P (ps.reverse ++ (j + 4) :: (y + j + 1) :: rs) := by
  have h1 : 2 * j + 3 ≠ 0 := by omega
  have h2 : (2 * j + 3) % 2 = 1 := by omega
  have h3 : (2 * j + 3) / 2 = j + 1 := by omega
  have hall : (List.all ((0 + (j + 1) + 3) :: (ps ++ F5)) fun x => decide (1 ≤ x)) = true := by
    simp only [List.all_cons, List.all_append, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨by omega, hp, pos_F5⟩
  simp only [mstep, h1, h2, h3, addH, ite_false]
  rw [show y + (j + 1) = (y + j) + 1 by omega]
  simp only [hall, ↓reduceIte]
  rw [List.reverseAux_eq]
  simp [F5, P]

/-- Odd wave value `a = 2m - 1` at the left end: the block halves into a new leftmost block. -/
theorem wl_pass (m : Nat) (ps : List Nat) (hm : 1 ≤ m) :
    mstep (2 * m) [] (0 :: (ps ++ F5)) = .gap m [] (0 :: (m :: ps ++ F5)) := by
  have h1 : 2 * m ≠ 0 := by omega
  have h2 : 2 * m % 2 = 0 := by omega
  have h3 : 2 * m / 2 = m := by omega
  have h4 : m ≠ 0 := by omega
  simp [mstep, h1, h2, h3, h4, addH]

/-- Even wave value `a = 2j + 2` at the left end: the gap closes, the next cycle starts. -/
theorem wl_stop (j : Nat) (ps : List Nat) (hp : ∀ p ∈ ps, 1 ≤ p) :
    mstep (2 * j + 3) [] (0 :: (ps ++ F5)) = P (ps.reverse ++ [j + 4, j + 1]) := by
  have h1 : 2 * j + 3 ≠ 0 := by omega
  have h2 : (2 * j + 3) % 2 = 1 := by omega
  have h3 : (2 * j + 3) / 2 = j + 1 := by omega
  have hall : (List.all ((0 + (j + 1) + 3) :: (ps ++ F5)) fun x => decide (1 ≤ x)) = true := by
    simp only [List.all_cons, List.all_append, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨by omega, hp, pos_F5⟩
  simp only [mstep, h1, h2, h3, addH, ite_false, show j + 1 ≠ 0 by omega]
  simp only [hall, ↓reduceIte]
  rw [List.reverseAux_eq]
  simp [F5, P]

/-- Wave value 1 at the left end: two macro steps to the halt. -/
theorem wl_one (ps : List Nat) : mrun 2 (Wv 1 [] ps) = .halt := by
  simp [mrun, mnext, mstep, Wv, addH]

/-! ## The simulation -/

/-- What one G07 wave does, seen in this machine's block machine. -/
def Sim (s : MS) : Option (List Nat) → Prop
  | some ds => ds ≠ [] ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ∃ n, 1 ≤ n ∧ mrun n s = P ds
  | none => ∃ n, mrun n s = .halt

theorem sim_step {s s' : MS} {o : Option (List Nat)} (h : Sim s' o) (hs : mnext s = s') : Sim s o := by
  cases o with
  | none => obtain ⟨n, hn⟩ := h; exact ⟨n + 1, by rw [mrun, hs, hn]⟩
  | some ds => obtain ⟨he, hp, n, _, hn⟩ := h; exact ⟨he, hp, n + 1, by omega, by rw [mrun, hs, hn]⟩

theorem sim_waveL (a : Nat) : ∀ (ps : List Nat), 1 ≤ a → (∀ p ∈ ps, 1 ≤ p) →
    Sim (Wv a [] ps) (G07.waveL a ps) := by
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro ps ha hp
    rw [G07.waveL]
    by_cases h1 : a = 1
    · subst h1; simp only [dite_true]; exact ⟨2, wl_one ps⟩
    · simp only [h1, dite_false]
      by_cases h2 : a % 2 = 1
      · simp only [h2, dite_true]
        have e : Wv a [] ps = .gap (2 * (a / 2 + 1)) [] (0 :: (ps ++ F5)) := by
          simp only [Wv]; congr 1; omega
        apply sim_step (ih (a / 2) (by omega) ((a / 2 + 1) :: ps) (by omega) ?_)
        · rw [e]; show mstep _ _ _ = _
          rw [wl_pass (a / 2 + 1) ps (by omega)]; simp [Wv]
        · intro p hp'
          rcases List.mem_cons.mp hp' with rfl | hp''
          · omega
          · exact hp p hp''
      · simp only [h2, dite_false]
        have e : Wv a [] ps = .gap (2 * (a / 2 - 1) + 3) [] (0 :: (ps ++ F5)) := by
          simp only [Wv]; congr 1; omega
        refine ⟨by simp, ?_, 1, Nat.le_refl _, ?_⟩
        · intro d hd; simp at hd; rcases hd with hd | rfl | rfl
          · exact hp d hd
          · omega
          · omega
        · rw [e]; simp only [mrun, mnext]
          rw [wl_stop (a / 2 - 1) ps hp, show a / 2 - 1 + 4 = a / 2 + 3 by omega, show a / 2 - 1 + 1 = a / 2 by omega]

theorem sim_wave : ∀ (rs : List Nat) (a : Nat) (ps : List Nat), 1 ≤ a → (∀ y ∈ rs, 1 ≤ y) →
    (∀ p ∈ ps, 1 ≤ p) → Sim (Wv a rs ps) (G07.wave a rs ps)
  | [], a, ps, ha, _, hp => by rw [G07.wave]; exact sim_waveL a ps ha hp
  | y :: rs, a, ps, ha, hr, hp => by
    rw [G07.wave]
    have hy : 1 ≤ y := hr y (by simp)
    have hr' : ∀ z ∈ rs, 1 ≤ z := fun z hz => hr z (by simp [hz])
    by_cases h2 : a % 2 = 1
    · simp only [h2, ite_true]
      have e : Wv a (y :: rs) ps = .gap (2 * (a / 2 + 1)) (y :: rs) (0 :: (ps ++ F5)) := by
        simp only [Wv]; congr 1; omega
      apply sim_step (sim_wave rs (y + a / 2) ((a / 2 + 1) :: ps) (by omega) hr' ?_)
      · rw [e]; show mstep _ _ _ = _
        rw [w_pass (a / 2 + 1) y rs ps (by omega)]; simp only [Wv]; (try congr 1); (try omega)
      · intro p hp'
        rcases List.mem_cons.mp hp' with rfl | hp''
        · omega
        · exact hp p hp''
    · simp only [h2, ite_false]
      have e : Wv a (y :: rs) ps = .gap (2 * (a / 2 - 1) + 3) (y :: rs) (0 :: (ps ++ F5)) := by
        simp only [Wv]; congr 1; omega
      refine ⟨by simp, ?_, 1, Nat.le_refl _, ?_⟩
      · intro d hd; simp at hd; rcases hd with hd | rfl | rfl | hd
        · exact hp d hd
        · omega
        · omega
        · exact hr' d hd
      · rw [e]; simp only [mrun, mnext]
        rw [w_stop (a / 2 - 1) y rs ps hp, show a / 2 - 1 + 4 = a / 2 + 3 by omega, show y + (a / 2 - 1) + 1 = y + a / 2 by omega]

theorem sim_next (ds : List Nat) (he : ds ≠ []) (hd : ∀ d ∈ ds, 1 ≤ d) : Sim (P ds) (G07.next ds) := by
  cases ds with
  | nil => exact absurd rfl he
  | cons x rs =>
    rw [G07.next]
    have h := sim_wave rs (x + 61) [] (by omega) (fun y hy => hd y (by simp [hy])) (by simp)
    cases ho : G07.wave (x + 61) rs [] with
    | none => rw [ho] at h; obtain ⟨n, hn⟩ := h; exact ⟨68 + n, by rw [mrun_add, cycle_prefix, hn]⟩
    | some ds' =>
      rw [ho] at h; obtain ⟨he', hp, n, _, hn⟩ := h
      exact ⟨he', hp, 68 + n, by omega, by rw [mrun_add, cycle_prefix, hn]⟩

/-- Every cycle start of the G07 map is reached by this machine's block machine, after at least `k` steps. -/
theorem reach_P : ∀ (k : Nat) (ds : List Nat), G07.iter k = some ds →
    ds ≠ [] ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ∃ n, k ≤ n ∧ mrun n m0 = P ds
  | 0, ds, h => by
    simp [G07.iter] at h; subst h
    exact ⟨by simp, by decide, 90, by omega, start⟩
  | k + 1, ds, h => by
    simp only [G07.iter] at h
    cases hk : G07.iter k with
    | none => rw [hk] at h; cases h
    | some ds0 =>
      rw [hk] at h
      obtain ⟨he0, hp0, n, hn, hr⟩ := reach_P k ds0 hk
      have hs := sim_next ds0 he0 hp0
      simp only [Option.bind] at h
      rw [h] at hs
      obtain ⟨he, hp, m, hm, hm'⟩ := hs
      exact ⟨he, hp, n + m, by omega, by rw [mrun_add, hr, hm']⟩

/-- **This machine halts from blank tape exactly when the G07 carry-wave map reaches `none`.** -/
theorem halts_iff_iter : HaltsFromBlank ↔ ∃ k, G07.iter k = none := by
  rw [halts_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine Classical.byContradiction fun hno => ?_
    cases hk : G07.iter (n + 1) with
    | none => exact hno ⟨_, hk⟩
    | some ds =>
      obtain ⟨_, _, t, ht, hr⟩ := reach_P (n + 1) ds hk
      have : mrun t m0 = .halt := by
        rw [show t = n + (t - n) by omega, mrun_add, hn]
        exact mrun_halt (t - n) _ rfl
      rw [hr] at this; cases this
  · rintro ⟨k, hk⟩
    induction k with
    | zero => simp [G07.iter] at hk
    | succ k ih =>
      simp only [G07.iter] at hk
      cases hk' : G07.iter k with
      | none => exact ih hk'
      | some ds =>
        rw [hk'] at hk
        obtain ⟨he, hp, n, _, hr⟩ := reach_P k ds hk'
        have hs := sim_next ds he hp
        simp only [Option.bind] at hk
        rw [hk] at hs
        obtain ⟨m, hm⟩ := hs
        exact ⟨n + m, by rw [mrun_add, hr, hm]⟩

end H141594
