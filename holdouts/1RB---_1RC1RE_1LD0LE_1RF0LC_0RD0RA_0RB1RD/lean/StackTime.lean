import Twins

/-!
# How long the stack map takes: a lower bound on the steps, and halting-time bounds

`phi_time`: a step of `phi` from a stack whose level 1 has `m` units takes at least `m` steps of the machine (the
first move alone does: a trip `6m + 45` steps, a rebuild `4m + 45`, the start of a carry `2m + 17`).
`torbit` iterates `phi` and adds these units up; `halt_time`: if the machine reaches `SC s₀` at step `t₀` and
`torbit s₀ n = some (s, T)`, then a halt (if any) comes after more than `t₀ + T` steps.

Applied to 1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD--- (from the stack `[(12, 3)]` it reaches at step 78) and to the
other three holdouts of this table.  This bounds only the halting time; it decides nothing.
-/

namespace H47099

open TM

/-- `c` reaches `c'` in at least `k` steps (and at least one). -/
def PlusGe (k : Nat) (c c' : Config) : Prop := ∃ n, k ≤ n ∧ 0 < n ∧ steps n c = some c'

theorem PlusGe.of_steps {k n : Nat} {c c' d d' : Config} (h : steps n c = some d) (e₁ : c' = c) (e₂ : d = d')
    (hk : k ≤ n) (hn : 0 < n) : PlusGe k c' d' := ⟨n, hk, hn, by rw [e₁, h, e₂]⟩

theorem PlusGe.trans_plus {k : Nat} {a b c : Config} (h₁ : PlusGe k a b) (h₂ : Plus trans b c) : PlusGe k a c := by
  obtain ⟨n, hk, hn, h⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ⟨n + (m + 1), by omega, by omega, steps_seq trans h hm⟩

theorem PlusGe.trans {k l : Nat} {a b c : Config} (h₁ : PlusGe k a b) (h₂ : PlusGe l b c) : PlusGe (k + l) a c := by
  obtain ⟨n, hk, hn, h⟩ := h₁
  obtain ⟨m, hl, hm, h'⟩ := h₂
  exact ⟨n + m, by omega, by omega, steps_seq H47099.trans h h'⟩

/-- The units of level 1. -/
def wt : List Lv → Nat
  | (_, m) :: _ => m
  | [] => 0

/-- One trip of level 1. -/
theorem trip1 (n m : Nat) (s : List Lv) : steps (6 * m + 45) (SC ((n + 3, m + 1) :: s)) = some (SC ((n, m + 6) :: s)) :=
  s_trip m (rep n [true] (cons false (encL s)))

theorem SC_bump (n c : Nat) (s : List Lv) : SC (bump n c s) = SC ((n, c) :: s) := by
  show (⟨encL (bump n c s), blank, .C⟩ : Config) = ⟨encL ((n, c) :: s), blank, .C⟩
  rw [bump_spec]

theorem phi_time (s s' : List Lv) (h : phi s = some s') : PlusGe (wt s) (SC s) (SC s') := by
  unfold phi at h
  split at h
  · rename_i n m s
    simp only [Option.some.injEq] at h
    subst h
    show PlusGe (m + 1) _ _
    have h1 := trip1 n m s
    rw [SC_bump]
    rcases Nat.lt_or_ge n 3 with hn | hn
    · refine PlusGe.of_steps h1 rfl ?_ (by omega) (by omega)
      rw [Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have h2 := trips (k / 3) (k % 3) (m + 5) s
      rw [show 3 * (k / 3) + k % 3 + 3 = k + 3 by omega, show m + 5 + 1 = m + 6 by omega] at h2
      have h3 : PlusGe (m + 1) (SC ((k + 3 + 3, m + 1) :: s)) (SC ((k + 3, m + 6) :: s)) :=
        PlusGe.of_steps h1 rfl rfl (by omega) (by omega)
      have e1 : (k + 3) % 3 = k % 3 := by omega
      have e2 : m + 6 + 5 * ((k + 3) / 3) = m + 5 + 6 + 5 * (k / 3) := by omega
      rw [e1, e2]
      exact h3.trans_plus h2
  · rename_i m s
    simp only [Option.some.injEq] at h
    subst h
    show PlusGe (m + 4) _ _
    refine PlusGe.of_steps (s_zero m (encL s)) rfl ?_ (by omega) (by omega)
    show _ = (⟨encL (glue (2 * m + 14) 3 s), blank, .C⟩ : Config)
    rw [← glue_spec, show 2 * m + 14 = 2 * (m + 4) + 6 by omega, ones_plus,
      show rep (m + 4) [true, true] (encL s) = rep (m + 3) [true, true] (app [true, true] (encL s)) from
        (rep_app_comm _ _ _).symm]
    rfl
  · rename_i a s
    show PlusGe (a + 7) _ _
    unfold carry at h
    split at h
    · cases h
    · rename_i bt rs hd
      split at h
      · cases h
      · rename_i done i rs' hb
        have h0 : PlusGe (a + 7) (SC ((2, a + 7) :: s)) (dcfg (runT 2 s) (a + 6) (regs [] Q0)) :=
          PlusGe.of_steps (s_start1 a (encL s)) rfl rfl (by omega) (by omega)
        exact h0.trans_plus ((descend_sound s (a + 6) [] bt rs hd).trans ((bot_sound bt rs done i rs' hb).trans
          (retAll_sound rs' done i s' h)))
  · cases h

/-- `n` steps of `phi` from `s`, with the units of level 1 at each step added to `T` (tail-recursive). -/
def torbit : Nat → List Lv → Nat → Option (List Lv × Nat)
  | 0, s, T => some (s, T)
  | n + 1, s, T => match phi s with
    | none => none
    | some v => torbit n v (T + wt s)

theorem torbit_reach : ∀ n s T₀ s' T, torbit n s T₀ = some (s', T) →
    ∃ t, T ≤ T₀ + t ∧ steps t (SC s) = some (SC s') := by
  intro n
  induction n with
  | zero =>
    intro s T₀ s' T h
    simp only [torbit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, by omega, rfl⟩
  | succ n ih =>
    intro s T₀ s' T h
    simp only [torbit] at h
    split at h
    · cases h
    · rename_i v hv
      obtain ⟨t, ht, hs⟩ := ih v (T₀ + wt s) s' T h
      obtain ⟨k, hk, _, hk'⟩ := phi_time s v hv
      exact ⟨k + t, by omega, steps_seq H47099.trans hk' hs⟩

/-- **Halting time.** If the machine reaches the stack `s₀` from `c₀` at step `t₀`, and `torbit s₀ n = some (s, T)`,
then it does not halt within the first `t₀ + T` steps: every halting run is longer. -/
theorem halt_time {c₀ : Config} {t₀ : Nat} {s₀ : List Lv} (h₀ : steps t₀ c₀ = some (SC s₀)) {n : Nat} {s : List Lv}
    {T : Nat} (h : torbit n s₀ 0 = some (s, T)) {N : Nat} {ch : Config} (hN : steps N c₀ = some ch)
    (hh : step ch = none) : t₀ + T < N := by
  obtain ⟨t, ht, hs⟩ := torbit_reach n s₀ 0 s T h
  have hc := steps_seq trans h₀ hs
  -- SC s does not halt at once (state C always has a move), so the halting step is later
  rcases Nat.lt_or_ge (t₀ + t) N with hlt | hge
  · omega
  · rcases Nat.lt_or_ge N (t₀ + t) with hlt' | hge'
    · have e := steps_halt H47099.trans hN hh (t₀ + t - N - 1)
      rw [show N + (t₀ + t - N - 1 + 1) = t₀ + t by omega, hc] at e
      cases e
    · have e : t₀ + t = N := by omega
      rw [e] at hc
      have hc' : steps N c₀ = some (SC s) := hc
      rw [hN] at hc'
      cases hc'
      exact absurd hh (by simp [TM.step, SC, H47099.trans, blank])

/-! ## 1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD--- -/

theorem steps_mirror (n : Nat) (c : Config) :
    TM.steps H145615.trans n (mirrorCfg to145615 c) = (steps n c).map (mirrorCfg to145615) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [TM.steps, step_mirrorCfg H47099.trans H145615.trans to145615 iso145615 c]
    rcases TM.step H47099.trans c with _ | c'
    · rfl
    · exact ih c'

/-- **Halting time of 1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---.** If `n` steps of `phi` from `[(12, 3)]` (the stack
its mirrored run reaches at step 78) add up to `T` units, a halt from blank tape takes more than `78 + T` steps. -/
theorem halt_time145615 {n : Nat} {s : List Lv} {T : Nat} (h : torbit n [(12, 3)] 0 = some (s, T)) {N : Nat}
    {ch : Cfg H145615.St} (hN : TM.steps H145615.trans N (blankCfg H145615.St.A) = some ch)
    (hh : TM.step H145615.trans ch = none) : 78 + T < N := by
  have e : (blankCfg H145615.St.A : Cfg H145615.St) = mirrorCfg to145615 (blankCfg .D) := by
    rw [mirrorCfg_blank]; rfl
  rw [e, steps_mirror] at hN
  rcases hs : steps N (blankCfg .D) with _ | d
  · rw [hs] at hN; cases hN
  · rw [hs] at hN
    cases hN
    have hd : step d = none := by
      rw [step_mirrorCfg H47099.trans H145615.trans to145615 iso145615 d] at hh
      rcases h2 : TM.step H47099.trans d with _ | e
      · exact h2
      · rw [h2] at hh; cases hh
    exact halt_time blankD h hs hd

/-- The check evaluated below: `K` steps of `phi` from `[(12, 3)]` are defined and add up to at least `2^B` units. -/
def tcheck (K B : Nat) : Bool :=
  match torbit K [(12, 3)] 0 with
  | some (_, T) => decide (2 ^ B ≤ T)
  | none => false

theorem halt_time145615_of {K B : Nat} (hc : tcheck K B = true) {N : Nat} {ch : Cfg H145615.St}
    (hN : TM.steps H145615.trans N (blankCfg H145615.St.A) = some ch) (hh : TM.step H145615.trans ch = none) : 2 ^ B < N := by
  unfold tcheck at hc
  split at hc
  · rename_i s T heq
    have := halt_time145615 heq hN hh
    have := of_decide_eq_true hc
    omega
  · cases hc

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
set_option maxHeartbeats 0 in
/-- Kernel: 100,000 steps of `phi`; a halt of 1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD--- from blank tape takes more
than 2^81352 steps. -/
theorem halt_time145615_kernel {N : Nat} {ch : Cfg H145615.St}
    (hN : TM.steps H145615.trans N (blankCfg H145615.St.A) = some ch) (hh : TM.step H145615.trans ch = none) : 2 ^ 81352 < N :=
  halt_time145615_of (K := 100000) (by decide +kernel) hN hh

end H47099
