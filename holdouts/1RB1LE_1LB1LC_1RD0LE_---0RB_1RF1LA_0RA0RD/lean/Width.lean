import DMMap
import TM.PowSieve

/-!
# 1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD: a wide tape takes long to write

A 1 in cell `i` of either side of the tape takes at least `i` steps from blank tape (`TM.PowSieve.time_ge`).  `J` is
DeepMind's `next` (`DMMap.lean`) with a whole even sweep `F_even d (2j + k) b c` to `F_even (d + j) k (b + 3j) c` in
one step (`sweep`); `itr` follows `J` and `reach` says each state it reaches is the configuration of some step of the
run from blank tape.  At a hub state `E q a b c` with `c ≥ 1`, or `c = 0` and `b ≥ 1`, the last 1 of the tape is
`lastE` cells right of the head (`E_last`).  So if `J` reaches such a state, the machine runs `lastE` steps without
halting (`runs_of_reachW`).  The visits follow n to 3n − 7 on odd n, so the bound grows exponentially.
-/

set_option autoImplicit false

namespace H25239

open TM DM

/-- One step of `next` is a run of at least one step. -/
theorem next_star (s t : State) (h : next s = some t) : Star trans (enc s) (enc t) := by
  have hl := step_enc s
  rw [h] at hl
  obtain ⟨c', hp, hr⟩ := hl
  rw [hr] at hp
  exact hp.star

theorem star_trans {a b c : Config} (h₁ : Star trans a b) (h₂ : Star trans b c) : Star trans a c := by
  obtain ⟨n, hn⟩ := h₁; obtain ⟨m, hm⟩ := h₂; exact ⟨n + m, steps_seq trans hn hm⟩

/-- `j` sweep steps at once. -/
theorem sweep : ∀ (j d k b c : Nat), Star trans (enc (.F_even d (2 * j + k) b c)) (enc (.F_even (d + j) k (b + 3 * j) c))
  | 0, d, k, b, c => ⟨0, by simp⟩
  | j + 1, d, k, b, c => by
    have h1 := next_star (.F_even d (2 * j + k + 2) b c) (.F_even (d + 1) (2 * j + k) (b + 3) c) rfl
    have h2 := sweep j (d + 1) k (b + 3) c
    rw [show 2 * (j + 1) + k = 2 * j + k + 2 by omega]
    rw [show d + (j + 1) = d + 1 + j by omega, show b + 3 * (j + 1) = b + 3 + 3 * j by omega]
    exact star_trans h1 h2

/-- `j` steps of an odd hub state at once: `E true (2j + 3) b c` to `E true 3 (b + 6j) c`. -/
theorem odd_run : ∀ (j b c : Nat), Star trans (enc (.E true (2 * j + 3) b c)) (enc (.E true 3 (b + 6 * j) c))
  | 0, b, c => ⟨0, by simp⟩
  | j + 1, b, c => by
    have h1 := next_star (.E true (2 * (j + 1) + 3) b c) (.E true (2 * j + 3) (b + 6) c) (by
      rw [show 2 * (j + 1) + 3 = (2 * j + 4) + 1 by omega]
      simp only [next, enterF_d1]
      split
      · omega
      · split
        · omega
        · split
          · omega
          · congr 2)
    have h2 := odd_run j (b + 6) c
    rw [show b + 6 * (j + 1) = b + 6 + 6 * j by omega]
    exact star_trans h1 h2

/-- `next` with each even sweep and each run of odd hub states done in one step. -/
def J : State → Option State
  | .F_even d (k + 2) b c => some (.F_even (d + (k / 2 + 1)) (k % 2) (b + 3 * (k / 2 + 1)) c)
  | .E true a b c => if a % 2 = 1 ∧ 5 ≤ a then some (.E true 3 (b + 6 * ((a - 3) / 2)) c) else next (.E true a b c)
  | s => next s

theorem J_star (s t : State) (h : J s = some t) : Star trans (enc s) (enc t) := by
  unfold J at h
  split at h
  · rename_i d k b c
    simp only [Option.some.injEq] at h; subst h
    have e : k.succ.succ = 2 * (k / 2 + 1) + k % 2 := by omega
    rw [e]
    exact sweep (k / 2 + 1) d (k % 2) b c
  · rename_i a b c
    split at h
    · next ha =>
      simp only [Option.some.injEq] at h; subst h
      have e : a = 2 * ((a - 3) / 2) + 3 := by omega
      rw [e, show (2 * ((a - 3) / 2) + 3 - 3) / 2 = (a - 3) / 2 by omega]
      exact odd_run ((a - 3) / 2) b c
    · exact next_star _ _ h
  · exact next_star _ _ h

/-- `k` steps of `J`, tail-recursive. -/
def itr : Nat → State → Option State
  | 0, s => some s
  | k + 1, s => match J s with
    | none => none
    | some s' => itr k s'

theorem reach : ∀ (k : Nat) (s s' : State), itr k s = some s' → Star trans (enc s) (enc s')
  | 0, s, s', h => by simp only [itr, Option.some.injEq] at h; subst h; exact ⟨0, rfl⟩
  | k + 1, s, s', h => by
    simp only [itr] at h
    cases hn : J s with
    | none => rw [hn] at h; cases h
    | some s₁ => rw [hn] at h; exact star_trans (J_star s s₁ hn) (reach k s₁ s' h)

theorem rep1_get (T : Tape) : ∀ (n i : Nat), rep n [true] T (n + i) = T i
  | 0, i => by simp
  | n + 1, i => by
    rw [rep_succ, show n + 1 + i = (n + i) + 1 by omega]
    exact rep1_get T n i

theorem rep1_last (T : Tape) (n : Nat) : rep (n + 1) [true] T n = true := by
  have := rep1_get (cons true T) n 0
  rw [Nat.add_zero] at this
  rw [show rep (n + 1) [true] T = rep n [true] (cons true T) by
    rw [show n + 1 = n + 1 from rfl, rep_add n 1]; rfl]
  exact this

/-- The cell of the last 1 right of the head at a hub state, or 0 if the shape is not covered. -/
def lastE : State → Nat
  | .E false a b (c + 1) => (a + ((b + (c + 1)) + 1)) + 1
  | .E true a b (c + 1) => ((a + ((b + (c + 1)) + 1)) + 1) + 1
  | .E false a (b + 1) 0 => (a + (b + 1)) + 1
  | .E true a (b + 1) 0 => ((a + (b + 1)) + 1) + 1
  | _ => 0

theorem E_last : ∀ (s : State), 0 < lastE s → (enc s).r (lastE s) = true
  | .E false a b (c + 1), _ => by
    simp only [enc, lastE]
    rw [cons_succ, rep1_get, cons_succ, rep1_get, cons_succ]
    exact rep1_last _ c
  | .E true a b (c + 1), _ => by
    simp only [enc, lastE]
    rw [cons_succ, cons_succ, rep1_get, cons_succ, rep1_get, cons_succ]
    exact rep1_last _ c
  | .E false a (b + 1) 0, _ => by
    simp only [enc, lastE]
    rw [cons_succ, rep1_get, cons_succ]
    exact rep1_last _ b
  | .E true a (b + 1) 0, _ => by
    simp only [enc, lastE]
    rw [cons_succ, cons_succ, rep1_get, cons_succ]
    exact rep1_last _ b
  | .E _ _ 0 0, h => by simp [lastE] at h
  | .F_even _ _ _ _, h => by simp [lastE] at h

/-- A hub state whose last 1 is at least `B` cells out, at most `f` steps of `J` from `s`. -/
def findE : Nat → State → Nat → Bool
  | f, s, B => if decide (0 < lastE s) && decide (B ≤ lastE s) then true else
      match f with
      | 0 => false
      | f + 1 => match J s with
        | none => false
        | some s' => findE f s' B

theorem findE_sound : ∀ (f : Nat) (s : State) (B : Nat), findE f s B = true →
    ∃ t, Star trans (enc s) (enc t) ∧ 0 < lastE t ∧ B ≤ lastE t := by
  intro f
  induction f with
  | zero =>
    intro s B h
    simp only [findE] at h
    split at h
    · next hc => simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨s, ⟨0, rfl⟩, hc.1, hc.2⟩
    · cases h
  | succ f ih =>
    intro s B h
    simp only [findE] at h
    split at h
    · next hc => simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨s, ⟨0, rfl⟩, hc.1, hc.2⟩
    · cases hn : J s with
      | none => rw [hn] at h; cases h
      | some s' =>
        rw [hn] at h
        obtain ⟨t, ht, h1, h2⟩ := ih s' B h
        exact ⟨t, star_trans (J_star s s' hn) ht, h1, h2⟩

/-- `itr k` from `start`, then at most 100 more steps of `J`, reaches a hub state whose last 1 is at least `B` cells
out. -/
def reachW (k B : Nat) : Bool :=
  match itr k start with
  | some s => findE 100 s B
  | none => false

theorem runs_of_reachW {k B : Nat} (h : reachW k B = true) : ∀ s, s ≤ B → ∃ c, steps s init = some c := by
  unfold reachW at h
  split at h
  · next s hi =>
    obtain ⟨t, ⟨u, hu⟩, h1, hB⟩ := findE_sound 100 s B h
    obtain ⟨n, hn⟩ := reach k _ _ hi
    have h0 : steps 12 init = some (enc start) := by
      have h := blank_E
      rw [show (⟨blank, cons false (cons false (cons true (cons true (cons true blank)))), .E⟩ : Config) = enc start by
        simp only [start]; enc_norm] at h
      exact h
    have h2 := steps_seq trans (steps_seq trans h0 hn) hu
    have hc := E_last t h1
    have := TM.PowSieve.time_ge h2 (Or.inr hc)
    apply TM.PowSieve.runs_to
    intro _
    exact ⟨12 + n + u, _, by omega, h2⟩
  · cases h

/-- Check: 10^5 steps of `J` reach a tape more than 10^2700 cells wide. -/
theorem no_halt_native : ∀ s, s ≤ 10 ^ 2700 → ∃ c, steps s init = some c :=
  runs_of_reachW (k := 100000) (by native_decide)

end H25239
