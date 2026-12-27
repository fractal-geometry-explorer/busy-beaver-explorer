import Rungs
import TM.PowSieve

/-!
# The table 1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---: the rules of the stack, run far

`fast` is one rule of `Nest.lean`, or a whole row of trips at once: three trips to a junction take six 1s and give three blocks,
for one block of the level behind (`row`), and two trips to the left end take four 1s and give two blocks (`row_main`).  The
number of steps is not counted: M 1s next to the head cannot be written in fewer than M steps (`len_le`).
-/

namespace H65944

open TM

/-! ## Rows of trips -/

theorem row_main (q : Nat) : ∀ (m : Nat) (e : Bool) (r : Nat) (L : List Nat),
    rules (2 * q) (.go ⟨[], m, e⟩ (4 * q + (r + 1)) L) = some (.go ⟨[], m + 2 * q, e⟩ (r + 1) L) := by
  induction q with
  | zero => intro m e r L; rw [show 4 * 0 + (r + 1) = r + 1 by omega]; rfl
  | succ q ih =>
    intro m e r L
    have h : rules 2 (.go ⟨[], m, e⟩ (4 * q + r + 1 + 2 + 2) L) = some (.go ⟨[], m + 2, e⟩ (4 * q + r + 1) L) := by
      cases e <;> rfl
    rw [show 2 * (q + 1) = 2 + 2 * q by omega, show 4 * (q + 1) + (r + 1) = 4 * q + r + 1 + 2 + 2 by omega,
      show m + (2 + 2 * q) = m + 2 + 2 * q by omega]
    exact rules_add h (ih (m + 2) e r L)

/-- The row with the main block behind the level. -/
theorem row_top (q : Nat) : ∀ (n : Nat) (j : J) (c : Nat) (e : Bool) (r : Nat) (L : List Nat),
    rules (3 * q) (.go ⟨[(n, j)], c + q, e⟩ (6 * q + (r + 1)) L) = some (.go ⟨[(n + 3 * q, j)], c, e⟩ (r + 1) L) := by
  induction q with
  | zero => intro n j c e r L; rw [show 6 * 0 + (r + 1) = r + 1 by omega]; rfl
  | succ q ih =>
    intro n j c e r L
    have h : rules 3 (.go ⟨[(n, j)], c + q + 1, e⟩ (6 * q + r + 1 + 2 + 2 + 2) L) =
        some (.go ⟨[(n + 3, j)], c + q, e⟩ (6 * q + r + 1) L) := by cases j <;> rfl
    rw [show 3 * (q + 1) = 3 + 3 * q by omega, show 6 * (q + 1) + (r + 1) = 6 * q + r + 1 + 2 + 2 + 2 by omega,
      show n + (3 + 3 * q) = n + 3 + 3 * q by omega, show c + (q + 1) = c + q + 1 by omega]
    exact rules_add h (ih (n + 3) j c e r L)

/-- The row with another level behind it. -/
theorem row (q : Nat) : ∀ (n : Nat) (j : J) (c : Nat) (i : J) (ls : List (Nat × J)) (m : Nat) (e : Bool) (r : Nat) (L : List Nat),
    rules (3 * q) (.go ⟨(n, j) :: (c + q, i) :: ls, m, e⟩ (6 * q + (r + 1)) L) =
      some (.go ⟨(n + 3 * q, j) :: (c, i) :: ls, m, e⟩ (r + 1) L) := by
  induction q with
  | zero => intro n j c i ls m e r L; rw [show 6 * 0 + (r + 1) = r + 1 by omega]; rfl
  | succ q ih =>
    intro n j c i ls m e r L
    have h : rules 3 (.go ⟨(n, j) :: (c + q + 1, i) :: ls, m, e⟩ (6 * q + r + 1 + 2 + 2 + 2) L) =
        some (.go ⟨(n + 3, j) :: (c + q, i) :: ls, m, e⟩ (6 * q + r + 1) L) := by cases j <;> rfl
    rw [show 3 * (q + 1) = 3 + 3 * q by omega, show 6 * (q + 1) + (r + 1) = 6 * q + r + 1 + 2 + 2 + 2 by omega,
      show n + (3 + 3 * q) = n + 3 + 3 * q by omega, show c + (q + 1) = c + q + 1 by omega]
    exact rules_add h (ih (n + 3) j c i ls m e r L)

/-- One rule, or a row of trips. -/
def fast : Sk → Option Sk
  | .go ⟨[], m, e⟩ (M + 5) L =>
    let q := (M + 4) / 4
    some (.go ⟨[], m + 2 * q, e⟩ (M + 5 - 4 * q) L)
  | .go ⟨[(n, j)], c + 1, e⟩ (M + 7) L =>
    let q := min ((M + 6) / 6) (c + 1)
    some (.go ⟨[(n + 3 * q, j)], c + 1 - q, e⟩ (M + 7 - 6 * q) L)
  | .go ⟨(n, j) :: (c + 1, i) :: ls, m, e⟩ (M + 7) L =>
    let q := min ((M + 6) / 6) (c + 1)
    some (.go ⟨(n + 3 * q, j) :: (c + 1 - q, i) :: ls, m, e⟩ (M + 7 - 6 * q) L)
  | s => rule s

theorem fast_ok {s s' : Sk} (h : fast s = some s') : ∃ k, rules k s = some s' := by
  unfold fast at h
  split at h
  · rename_i m e M L
    cases h
    generalize hq : (M + 4) / 4 = q
    have := row_main q m e (M + 4 - 4 * q) L
    rw [show 4 * q + (M + 4 - 4 * q + 1) = M + 5 by omega, show M + 4 - 4 * q + 1 = M + 5 - 4 * q by omega] at this
    exact ⟨_, this⟩
  · rename_i n j c e M L
    cases h
    generalize hq : min ((M + 6) / 6) (c + 1) = q
    have h1 : q ≤ (M + 6) / 6 := by omega
    have := row_top q n j (c + 1 - q) e (M + 6 - 6 * q) L
    rw [show 6 * q + (M + 6 - 6 * q + 1) = M + 7 by omega, show M + 6 - 6 * q + 1 = M + 7 - 6 * q by omega,
      show c + 1 - q + q = c + 1 by omega] at this
    exact ⟨_, this⟩
  · rename_i n j c i ls m e M L
    cases h
    generalize hq : min ((M + 6) / 6) (c + 1) = q
    have h1 : q ≤ (M + 6) / 6 := by omega
    have := row q n j (c + 1 - q) i ls m e (M + 6 - 6 * q) L
    rw [show 6 * q + (M + 6 - 6 * q + 1) = M + 7 by omega, show M + 6 - 6 * q + 1 = M + 7 - 6 * q by omega,
      show c + 1 - q + q = c + 1 by omega] at this
    exact ⟨_, this⟩
  · exact ⟨1, by simp only [rules, h, Option.bind_some]⟩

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

/-- The 1s next to the head. -/
def Sk.len : Sk → Nat
  | .go _ M _ => M
  | .cv _ _ _ => 0

theorem len_le {q : St} {t : Nat} {s : Sk} (h : steps t (blankCfg q) = some s.cfg) : s.len ≤ t := by
  cases s with
  | cv l q L => exact Nat.zero_le _
  | go l M L =>
    cases M with
    | zero => exact Nat.zero_le _
    | succ M => exact TM.PowSieve.time_ge h (i := M + 1) (Or.inr (ones_at (w L) (M + 1) M (by omega)))

/-- Whether the rules do not run out within `K` times `fast`, and end at a block of at least `B` 1s. -/
def far (K : Nat) (s : Sk) (B : Nat) : Bool :=
  match frun K s with
  | none => false
  | some s' => decide (B ≤ s'.len)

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
    have h2 := len_le h1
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
    simp only [H65944.steps, TM.steps] at h ⊢
    have e : TM.step trans (f c) = (TM.step δ c).map f := hf c
    rw [e] at h
    cases e1 : TM.step δ c with
    | none => rw [e1] at h; cases h
    | some c' =>
      rw [e1] at h
      exact ih c' d h

theorem lead_far {K B : Nat} (h : far K (.cv (top 23 true) 1 []) B = true) : ∀ t, t ≤ B → ∃ c, steps t init = some c :=
  far_ok (q := .A) blank_start h

theorem sister1_far {K B : Nat} (h : far K (.cv (top 5 true) 1 []) B = true) :
    ∀ t, t ≤ B → ∃ c, TM.steps sis1 t (blankCfg .A) = some c := fun t ht =>
  let ⟨c, hc⟩ := far_ok (q := .D) sister1_start h t ht
  runs_map ren ren_step t _ c hc

theorem mir_blank : mir (blankCfg .A) = blankCfg .B := by
  show (⟨tail blank, cons false blank, .B⟩ : Config) = _
  rw [cons_false_blank]; rfl

theorem sister2_far {K B : Nat} (h : far K (.cv (top 6 false) 1 []) B = true) :
    ∀ t, t ≤ B → ∃ c, TM.steps sis2 t (blankCfg .A) = some c := fun t ht =>
  let ⟨c, hc⟩ := far_ok (q := .B) sister2_start h t ht
  runs_map mir mir_step t _ c (by rw [mir_blank]; exact hc)

/-- No halt in the first 10^400 steps from blank tape, checked by the kernel. -/
theorem no_halt_kernel : ∀ t, t ≤ 10 ^ 400 → ∃ c, steps t init = some c := lead_far (K := 19410) (by decide +kernel)

/-- The same for 1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA. -/
theorem no_halt_kernel1 : ∀ t, t ≤ 10 ^ 400 → ∃ c, TM.steps sis1 t (blankCfg .A) = some c :=
  sister1_far (K := 19753) (by decide +kernel)

/-- The same for 1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---. -/
theorem no_halt_kernel2 : ∀ t, t ≤ 10 ^ 400 → ∃ c, TM.steps sis2 t (blankCfg .A) = some c :=
  sister2_far (K := 19842) (by decide +kernel)

end H65944
