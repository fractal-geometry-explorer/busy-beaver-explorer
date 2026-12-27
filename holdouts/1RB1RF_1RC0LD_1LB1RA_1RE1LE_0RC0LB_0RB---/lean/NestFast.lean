import Rungs
import TM.PowSieve

/-!
# The table 1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---: the rules of the stack, run far

`fast` is one rule of `Nest.lean`, or a whole row of trips through a block at once: a triple pays for three trips, which take
nine 1s from the block and put twelve on the next one (`row`).  The number of steps is not counted: a block of n 1s next to
the head cannot be written in fewer than about n steps (`main_steps`).
-/

namespace H65352

open TM

/-! ## A row of trips -/

theorem row (q : Nat) : ∀ (j : J) (c : Nat) (ls : List (J × Nat)) (σ : Tl) (r a : Nat) (_ : r % 3 = 0) (L : List Nat),
    rules (3 * q) (.lv j (c + q) ls σ (9 * q + r) (a :: L)) = some (.lv j c ls σ r ((a + 12 * q) :: L)) := by
  induction q with
  | zero => intro j c ls σ r a _ L; rw [show 9 * 0 + r = r by omega]; rfl
  | succ q ih =>
    intro j c ls σ r a hr L
    have h : rules 3 (.lv j (c + (q + 1)) ls σ (9 * (q + 1) + r) (a :: L)) =
        some (.lv j (c + q) ls σ (9 * q + r) ((a + 12) :: L)) := by
      rw [show 9 * (q + 1) + r = 9 * q + r + 3 + 3 + 3 by omega, show c + (q + 1) = c + q + 1 by omega]
      simp only [rules]
      cases j with
      | a =>
        rw [rule_zero (p := (.b, c + q + 1)) rfl _ _ _ _ (by omega), Option.bind_some,
          rule_zero (p := (.c, c + q + 1)) rfl _ _ _ _ (by omega), Option.bind_some,
          rule_zero (p := (.a, c + q)) rfl _ _ _ _ (by omega)]; rfl
      | b =>
        rw [rule_zero (p := (.c, c + q + 1)) rfl _ _ _ _ (by omega), Option.bind_some,
          rule_zero (p := (.a, c + q)) rfl _ _ _ _ (by omega), Option.bind_some,
          rule_zero (p := (.b, c + q)) rfl _ _ _ _ (by omega)]; rfl
      | c =>
        rw [rule_zero (p := (.a, c + q)) rfl _ _ _ _ (by omega), Option.bind_some,
          rule_zero (p := (.b, c + q)) rfl _ _ _ _ (by omega), Option.bind_some,
          rule_zero (p := (.c, c + q)) rfl _ _ _ _ (by omega)]; rfl
    have h2 := rules_add h (ih j c ls σ r (a + 12) hr L)
    rw [show 3 * (q + 1) = 3 + 3 * q by omega, h2, show a + 12 + 12 * q = a + 12 * (q + 1) by omega]

/-- One rule, or a row of trips. -/
def fast : Sk → Option Sk
  | .lv j (c + 1) ls σ n (a :: L) =>
    if 9 ≤ n then
      if n % 3 = 0 then
        let q := min (n / 9) (c + 1)
        some (.lv j (c + 1 - q) ls σ (n - 9 * q) ((a + 12 * q) :: L))
      else rule (.lv j (c + 1) ls σ n (a :: L))
    else rule (.lv j (c + 1) ls σ n (a :: L))
  | s => rule s

theorem rules_one {s s' : Sk} (h : rule s = some s') : ∃ k, rules k s = some s' :=
  ⟨1, by simp only [rules, h, Option.bind_some]⟩

theorem fast_ok {s s' : Sk} (h : fast s = some s') : ∃ k, rules k s = some s' := by
  unfold fast at h
  split at h
  · rename_i j c ls σ n a L
    split at h
    · split at h
      · rename_i h3
        cases h
        generalize hq : min (n / 9) (c + 1) = q
        have h1 : q ≤ n / 9 := by omega
        have h2 : q ≤ c + 1 := by omega
        have := row q j (c + 1 - q) ls σ (n - 9 * q) a (by omega) L
        rw [show c + 1 - q + q = c + 1 by omega, show 9 * q + (n - 9 * q) = n by omega] at this
        exact ⟨_, this⟩
      · exact rules_one h
    · exact rules_one h
  · exact rules_one h

/-- `K` times `fast`. -/
def frun : Nat → Sk → Option Sk
  | 0, s => some s
  | K + 1, s => match fast s with
    | none => none
    | some s' => frun K s'

theorem frun_ok : ∀ (K : Nat) (s s' : Sk), frun K s = some s' → ∃ k, rules k s = some s' := by
  intro K
  induction K with
  | zero => intro s s' h; exact ⟨0, h⟩
  | succ K ih =>
    intro s s' h
    simp only [frun] at h
    split at h
    · cases h
    · rename_i s₁ e
      obtain ⟨k, hk⟩ := fast_ok e
      obtain ⟨m, hm⟩ := ih s₁ s' h
      exact ⟨k + m, rules_add hk hm⟩

/-! ## A long block takes many steps -/

theorem ones_at (X : Tape) : ∀ (n i : Nat), i < n → ones n X i = true := by
  intro n
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ i => exact ih i (by omega)

/-- The 1s left of the head in the main block, or in the block it is in. -/
def Sk.len : Sk → Nat
  | .mn _ n _ => n
  | .lv _ _ _ _ n _ => n

theorem main_steps {q : St} {t : Nat} {s : Sk} (h : steps t (blankCfg q) = some s.cfg) : s.len ≤ t + 1 := by
  have go : ∀ (m : Nat) (X : Tape), (∀ i, i < m → s.cfg.l i = X i) → ∀ e, e + s.len ≤ m → (∀ i, i < s.len → X (e + i) = true) →
      s.len ≤ t + 1 := by
    intro m X hX e he h1
    cases hn : s.len with
    | zero => omega
    | succ n =>
      have := TM.PowSieve.time_ge h (i := e + n) (Or.inl (by rw [hX _ (by omega)]; exact h1 n (by omega)))
      omega
  cases s with
  | lv j c ls σ n L => exact go n _ (fun _ _ => rfl) 0 (by simp [Sk.len]) (fun i hi => by rw [Nat.zero_add]; exact ones_at _ n i hi)
  | mn τ n L =>
    have h0 : ∀ i, i < n → ones n (cons false (w L)) i = true := ones_at _ n
    cases τ with
    | s0 =>
      exact go (n + 1) _ (fun _ _ => rfl) 1 (by simp [Sk.len]; omega)
        (fun i hi => by rw [Nat.add_comm]; exact h0 i hi)
    | s3 =>
      exact go (n + 4) _ (fun _ _ => rfl) 4 (by simp [Sk.len]; omega)
        (fun i hi => by rw [Nat.add_comm]; exact h0 i hi)
    | _ => exact go n _ (fun _ _ => rfl) 0 (by simp [Sk.len]) (fun i hi => by rw [Nat.zero_add]; exact h0 i hi)

/-- Whether the rules do not run out within `K` times `fast`, and end at a block of more than `B` 1s. -/
def far (K : Nat) (s : Sk) (B : Nat) : Bool :=
  match frun K s with
  | none => false
  | some s' => decide (B < s'.len)

/-- **Bounded run** for this table, from the start state `q`. -/
theorem far_ok {K B n : Nat} {q : St} {s : Sk} (hs : steps n (blankCfg q) = some s.cfg) (h : far K s B = true) :
    ∀ t, t ≤ B → ∃ c, steps t (blankCfg q) = some c := by
  unfold far at h
  split at h
  · cases h
  · rename_i s' e
    obtain ⟨k, hk⟩ := frun_ok K s s' e
    obtain ⟨u, _, hu⟩ := rules_ok hk
    have h1 := steps_seq trans hs hu
    have h2 := main_steps h1
    have hB := of_decide_eq_true h
    exact TM.PowSieve.runs_to fun _ => ⟨_, _, by omega, h1⟩

/-! ## The three holdouts -/

theorem runs_map {δ : St → Bool → Option (Bool × Dir × St)} (f : Config → Config)
    (hf : ∀ c, step (f c) = (TM.step δ c).map f) : ∀ (n : Nat) (c d : Config), steps n (f c) = some d →
    ∃ e, TM.steps δ n c = some e := by
  intro n
  induction n with
  | zero => intro c d _; exact ⟨c, rfl⟩
  | succ n ih =>
    intro c d h
    simp only [H65352.steps, TM.steps] at h ⊢
    have e : TM.step trans (f c) = (TM.step δ c).map f := hf c
    rw [e] at h
    cases e1 : TM.step δ c with
    | none => rw [e1] at h; cases h
    | some c' =>
      rw [e1] at h
      exact ih c' d h

theorem lead_far {K B : Nat} (h : far K (.mn .s3 27 [1]) B = true) : ∀ t, t ≤ B → ∃ c, steps t init = some c :=
  far_ok (q := .A) (by have := blank_start; rwa [pre_w] at this) h

theorem sister2_far {K B : Nat} (h : far K (.mn .s3 167 [1]) B = true) :
    ∀ t, t ≤ B → ∃ c, TM.steps sis2 t (blankCfg .A) = some c := fun t ht =>
  let ⟨c, hc⟩ := far_ok (q := .D) (by have := sister2_start; rwa [pre_w] at this) h t ht
  runs_map ren ren_step t _ c hc

theorem mir_blank : mir (blankCfg .A) = blankCfg .C := by
  show (⟨tail blank, cons false blank, .C⟩ : Config) = _
  rw [cons_false_blank]; rfl

theorem sister1_far {K B : Nat} (h : far K (.mn .s3 1034 []) B = true) :
    ∀ t, t ≤ B → ∃ c, TM.steps sis1 t (blankCfg .A) = some c := fun t ht =>
  let ⟨c, hc⟩ := far_ok (q := .C) (by have := sister1_start; rwa [pre_w] at this) h t ht
  runs_map mir mir_step t _ c (by rw [mir_blank]; exact hc)

/-- No halt in the first 10^235 steps from blank tape, checked by the kernel. -/
theorem no_halt_kernel : ∀ t, t ≤ 10 ^ 235 → ∃ c, steps t init = some c := lead_far (K := 20001) (by decide +kernel)

end H65352
