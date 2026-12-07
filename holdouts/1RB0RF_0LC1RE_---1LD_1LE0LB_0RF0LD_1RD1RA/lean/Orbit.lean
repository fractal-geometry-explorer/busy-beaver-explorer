import Sweep

/-!
# 1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA: halts-iff from the stack map

Hand-written.  The states of the map are `A(a)`, `S(a; c1, ..., ck)` and, for the few small shapes the proved rounds
do not cover, a raw configuration that the map advances one machine step at a time (`raw`).  Every state lands where
`next` says (`step_rel`), so by `TM.halts_iff_orbit` the machine halts from blank tape if and only if the orbit of
`next` from `A(103)` (reached at step 36,757) stops.

`next` on `A` and `S`:

* `A(0)` halts; `A(a)`, a odd: `A((3a+5)/2)`; `A(2)`: `S(0; 1)`; `A(a)`, a even ≥ 4: `S(a/2-1; a/2)`.
* `S(1; c, ...)` halts; `S(3; c, τ)`: `S(0; 1, c+2, τ)`; `S(a; c, τ)`, a odd ≥ 5: `S((a-3)/2; (a-1)/2, c+2, τ)`.
* `S(a; c1, ..., ck)`, a even ≥ 4: the sweep `sweepF` over the blocks in pairs (`Sweep.lean`).
* anything else (a = 0, a = 2, an empty stack, a block too small for the sweep's rules): one raw step.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace H55875

open TM

inductive State where
  | A (a : Nat)
  | S (a : Nat) (cs : List Nat)
  | raw (c : FCfg St)

def Rel : State → Config → Prop
  | .A a, c => c = AT a
  | .S a cs, c => c = ST a (stk cs)
  | .raw f, c => c = f.toCfg

/-! ## The raw fallback -/

def wrep : Nat → List Bool → List Bool → List Bool
  | 0, _, s => s
  | n + 1, w, s => w ++ wrep n w s

def encStk : List Nat → List Bool
  | [] => [true]
  | c :: cs => false :: wrep c [true, false] (encStk cs)

/-- `S(a; cs)` as a list configuration. -/
def encS (a : Nat) (cs : List Nat) : FCfg St :=
  ⟨[], false :: wrep a [true, false] (true :: true :: false :: encStk cs), .E⟩

theorem app_app (u v : List Bool) (X : Tape) : app (u ++ v) X = app u (app v X) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, app, ih]

theorem app_wrep (n : Nat) (w s : List Bool) (X : Tape) : app (wrep n w s) X = rep n w (app s X) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wrep, app_app, ih]; rfl

theorem app_encStk (cs : List Nat) : app (encStk cs) blank = stk cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [encStk, app, app_wrep, ih]; rfl

theorem encS_cfg (a : Nat) (cs : List Nat) : (encS a cs).toCfg = ST a (stk cs) := by
  simp only [encS, FCfg.toCfg, app, app_wrep, app_encStk]; rfl

/-- One raw step. -/
def rawNext (f : FCfg St) : Option State := (TM.fstep trans f).map State.raw

theorem lands_raw (f : FCfg St) : Lands trans Rel f.toCfg (rawNext f) := by
  unfold rawNext
  cases h : TM.fstep trans f with
  | none => exact ⟨0, f.toCfg, rfl, by rw [FCfg.step_eq, h]; rfl⟩
  | some f' =>
    refine ⟨f'.toCfg, ⟨0, ?_⟩, rfl⟩
    simp only [Nat.zero_add, TM.steps, FCfg.step_eq, h, Option.map_some]

/-! ## The sweep on counts -/

/-- The sweep from F at the next block, after words with `f` `01`s and `t` `0111`s. -/
def sweepF (f t : Nat) : List Nat → Option State
  | [] => none
  | [c] =>
    if c % 2 = 1 then (if 7 ≤ c then some (.A (3 * ((c - 7) / 2 + 4 + t) + f + 2)) else none)
    else (if 4 ≤ c then some (.S ((c - 4) / 2 + f + t + 2) [(c - 4) / 2 + t + 2]) else none)
  | [c, z] =>
    if c % 2 = 1 then (if 7 ≤ c then some (.S ((c - 7) / 2 + f + t + 3) [z + (c - 7) / 2 + t + 4]) else none)
    else (if 4 ≤ c then some (.A (z + 3 * ((c - 4) / 2 + 1 + t) + f + 6)) else none)
  | c :: z :: c' :: rest =>
    if c % 2 = 1 then
      (if 7 ≤ c then some (.S ((c - 7) / 2 + f + t + 3) ((z + (c - 7) / 2 + t + 4) :: c' :: rest)) else none)
    else (if 4 ≤ c then sweepF (f + z + 3) (t + (c - 4) / 2 + 1) (c' :: rest) else none)

theorem sweepF_spec : ∀ (cs : List Nat) (V : List Bool) (s : State), V.getLast? = some true →
    sweepF (V.count false) (V.count true) cs = some s →
    ∃ c', Plus ⟨tk (false :: V) blank, Fright cs, .F⟩ c' ∧ Rel s c'
  | [], _, _, _, h => by simp [sweepF] at h
  | [c], V, s, hV, h => by
    simp only [sweepF] at h
    split at h
    · split at h
      · obtain ⟨w, rfl⟩ : ∃ w, c = 2 * w + 7 := ⟨(c - 7) / 2, by omega⟩
        rw [show (2 * w + 7 - 7) / 2 = w by omega] at h
        cases h; exact ⟨_, sw_odd_last w V, rfl⟩
      · cases h
    · split at h
      · obtain ⟨n, rfl⟩ : ∃ n, c = 2 * n + 4 := ⟨(c - 4) / 2, by omega⟩
        rw [show (2 * n + 4 - 4) / 2 = n by omega] at h
        cases h; exact ⟨_, sw_even_last n V hV, rfl⟩
      · cases h
  | [c, z], V, s, hV, h => by
    simp only [sweepF] at h
    split at h
    · split at h
      · obtain ⟨w, rfl⟩ : ∃ w, c = 2 * w + 7 := ⟨(c - 7) / 2, by omega⟩
        rw [show (2 * w + 7 - 7) / 2 = w by omega] at h
        cases h; exact ⟨_, sw_odd_end w z V hV, rfl⟩
      · cases h
    · split at h
      · obtain ⟨n, rfl⟩ : ∃ n, c = 2 * n + 4 := ⟨(c - 4) / 2, by omega⟩
        rw [show (2 * n + 4 - 4) / 2 = n by omega] at h
        cases h; exact ⟨_, sw_pair_last n z V, rfl⟩
      · cases h
  | c :: z :: c' :: rest, V, s, hV, h => by
    simp only [sweepF] at h
    split at h
    · split at h
      · obtain ⟨w, rfl⟩ : ∃ w, c = 2 * w + 7 := ⟨(c - 7) / 2, by omega⟩
        rw [show (2 * w + 7 - 7) / 2 = w by omega] at h
        cases h; exact ⟨_, sw_odd w z c' rest V hV, rfl⟩
      · cases h
    · split at h
      · obtain ⟨n, rfl⟩ : ∃ n, c = 2 * n + 4 := ⟨(c - 4) / 2, by omega⟩
        rw [show (2 * n + 4 - 4) / 2 = n by omega] at h
        let V' := List.replicate (z + 2) false ++ List.replicate (n + 1) true ++ false :: V
        have hV' : V'.getLast? = some true := by
          have := last_rt (n + 1) V hV
          simp only [V', List.append_assoc]
          cases V with
          | nil => simp at hV
          | cons b V => simp [List.getLast?_append, List.getLast?_cons_cons] at hV ⊢; exact hV
        have cf : V'.count false = V.count false + z + 3 := by
          simp [V', List.count_append, List.count_replicate, List.count_cons]; omega
        have ct : V'.count true = V.count true + n + 1 := by
          simp [V', List.count_append, List.count_replicate, List.count_cons]; omega
        rw [← cf, ← ct] at h
        obtain ⟨d, hd, hr⟩ := sweepF_spec (c' :: rest) V' s hV' h
        exact ⟨d, (sw_pair n z c' rest V).trans hd, hr⟩
      · cases h

/-! ## The map -/

def next : State → Option State
  | .A a =>
    if a = 0 then none
    else if a % 2 = 1 then some (.A ((3 * a + 5) / 2))
    else if a = 2 then some (.S 0 [1])
    else some (.S (a / 2 - 1) [a / 2])
  | .S a [] => rawNext (encS a [])
  | .S a (c :: rest) =>
    if a = 1 then none
    else if a = 3 then some (.S 0 (1 :: (c + 2) :: rest))
    else if a % 2 = 1 then some (.S ((a - 3) / 2) ((a - 1) / 2 :: (c + 2) :: rest))
    else if 4 ≤ a then
      (match sweepF 3 ((a - 4) / 2 + 1) (c :: rest) with
       | some s => some s
       | none => rawNext (encS a (c :: rest)))
    else rawNext (encS a (c :: rest))
  | .raw f => rawNext f

theorem lands_S_raw (a : Nat) (cs : List Nat) : Lands trans Rel (ST a (stk cs)) (rawNext (encS a cs)) := by
  rw [← encS_cfg]; exact lands_raw _

theorem step_rel (s : State) (c : Config) (h : Rel s c) : Lands trans Rel c (next s) := by
  cases s with
  | raw f => simp only [Rel] at h; subst h; exact lands_raw f
  | A a =>
    simp only [Rel] at h; subst h
    simp only [next]
    split
    · subst_vars; exact halts_a0
    split
    · obtain ⟨x, rfl⟩ : ∃ x, a = 2 * x + 1 := ⟨a / 2, by omega⟩
      rw [show (3 * (2 * x + 1) + 5) / 2 = 3 * x + 4 by omega]
      exact ⟨_, a_odd x, rfl⟩
    split
    · subst_vars; exact ⟨_, a_two, by simp only [Rel, stk]⟩
    · obtain ⟨x, rfl⟩ : ∃ x, a = 2 * x + 4 := ⟨(a - 4) / 2, by omega⟩
      rw [show (2 * x + 4) / 2 - 1 = x + 1 by omega, show (2 * x + 4) / 2 = x + 2 by omega]
      exact ⟨_, a_even x, by simp only [Rel, stk]⟩
  | S a cs =>
    simp only [Rel] at h; subst h
    cases cs with
    | nil => exact lands_S_raw a []
    | cons c rest =>
      simp only [next]
      split
      · subst_vars; exact halts_s1 _
      split
      · subst_vars
        exact ⟨_, push_3 _, by simp only [Rel, stk]; tcfg⟩
      split
      · obtain ⟨x, rfl⟩ : ∃ x, a = 2 * x + 5 := ⟨(a - 5) / 2, by omega⟩
        rw [show (2 * x + 5 - 3) / 2 = x + 1 by omega, show (2 * x + 5 - 1) / 2 = x + 2 by omega]
        exact ⟨_, push x _, by simp only [Rel, stk]; tcfg⟩
      split
      · obtain ⟨x, rfl⟩ : ∃ x, a = 2 * x + 4 := ⟨(a - 4) / 2, by omega⟩
        rw [show (2 * x + 4 - 4) / 2 = x by omega]
        let V0 := List.replicate 3 false ++ List.replicate (x + 1) true
        have hV : V0.getLast? = some true := by
          simp only [V0]; rw [List.replicate_succ' (n := x), ← List.append_assoc, List.getLast?_concat]
        have cf : V0.count false = 3 := by simp [V0, List.count_append, List.count_replicate]
        have ct : V0.count true = x + 1 := by simp [V0, List.count_append, List.count_replicate]
        have h₁ : Plus (ST (2 * x + 4) (stk (c :: rest))) ⟨tk (false :: V0) blank, Fright (c :: rest), .F⟩ := by
          have e : tk (false :: V0) blank = cons false (cons true (cons false (cons true (cons false (cons true
              (cons false (cons true (cons false (rep (x + 1) [true, true, true, false] blank))))))))) := by
            show tk (false :: false :: false :: false :: List.replicate (x + 1) true) blank = _
            have := tk_true_rep (x + 1) [] blank
            simp only [List.append_nil] at this
            simp only [tk, this]
            rw [rep_rot4 (x + 1) false true true true blank, cons_false_blank]
          rw [e]
          exact plus_of (a_fwd x (Fright (c :: rest))) (by simp only [ST, stk, Fright]; tcfg) rfl
        split
        · next s hs =>
          rw [← cf, ← ct] at hs
          obtain ⟨d, hd, hr⟩ := sweepF_spec (c :: rest) V0 s hV hs
          exact ⟨d, h₁.trans hd, hr⟩
        · exact lands_S_raw _ _
      · exact lands_S_raw _ _

/-- The blank run reaches `A(103)` at step 36,757 (checked by the kernel on the list simulator).  The orbit is
started there because the first states after `A(6)` (`S(2; 3)`, ...) are small shapes the proved rounds do not cover. -/
theorem blank_A103 : steps 36757 init = some (AT 103) := by
  have h : TM.fsteps trans 36757 (FCfg.blank .A) = some ⟨[], false :: wrep 103 [true, false] [true], .E⟩ := by
    decide +kernel
  show TM.steps trans 36757 (TM.blankCfg .A) = _
  rw [blank_reaches trans h]
  simp only [FCfg.toCfg, app, app_wrep]; rfl

/-- **Halts-iff**: 1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA halts from blank tape if and only if the orbit of
`next` from `A(103)` stops. -/
theorem halts_iff : HaltsFromBlank ↔ ∃ n, orbit next (State.A 103) n = none :=
  halts_iff_orbit (Rel := Rel) ⟨36757, AT 103, blank_A103, rfl⟩ step_rel

end H55875
