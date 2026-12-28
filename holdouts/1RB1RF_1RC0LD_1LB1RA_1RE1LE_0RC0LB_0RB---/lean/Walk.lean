import NestFast
import TM.RadixWalk

/-!
# The table 1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---: many stages at once

From stage to stage the main block goes from `M` to `4 M / 3` and a constant, and the prefix climbs or drops one rung; both depend on `M` modulo 3
and on the prefix alone (`Ladder.lean`).  So the last base-3 digits of `M` decide many stages, whatever the other digits are (`TM/RadixWalk.lean`).
Here the rungs are computed by the rules of `Nest.lean` and kept in a table.

* `vrun_ok`: a visit to a prefix, computed with some number of triples, is the same with any larger number and any right end;
* `climb_ok`: the chain of visits of a stage, as one step on the main block;
* `rule_ok'`: what a checked table (`good`) says about a stage;
* `no_halt_of_far`: a bound on the steps from a run on the table.
-/

set_option autoImplicit false

namespace H65352

open TM

/-! ## A visit with more triples -/

/-- `u` more triples in the outermost level. -/
def more (u : Nat) : List (J × Nat) → List (J × Nat)
  | [] => []
  | [(j, c)] => [(j, c + u)]
  | x :: y :: ls => x :: more u (y :: ls)

/-- The same state with `u` more triples in the outermost level and the right end `σ`. -/
def lift (u : Nat) (σ : Tl) : Sk → Sk
  | .mn _ n L => .mn (nxt σ) (n + 3 * u) L
  | .lv j c [] _ n L => .lv j (c + u) [] σ n L
  | .lv j c (x :: ls) _ n L => .lv j c (more u (x :: ls)) σ n L

theorem lift_leave_nil (u : Nat) (σ σ₀ : Tl) (c r : Nat) (L : List Nat) : lift u σ (leave c r [] σ₀ L) = leave (c + u) r [] σ L := by
  simp only [leave, lift]; congr 1; omega

theorem lift_leave_cons (u : Nat) (σ σ₀ : Tl) (c r : Nat) (x : J × Nat) (ls : List (J × Nat)) (L : List Nat) :
    lift u σ (leave c r (x :: ls) σ₀ L) = leave c r (more u (x :: ls)) σ L := by
  cases ls <;> rfl

theorem trip_more {j : J} {c : Nat} {p : J × Nat} (u : Nat) (h : trip j c = some p) : trip j (c + u) = some (p.1, p.2 + u) := by
  cases j with
  | a => cases h; rfl
  | b => cases h; rfl
  | c =>
    cases c with
    | zero => cases h
    | succ c => cases h; rw [show c + 1 + u = c + u + 1 by omega]; rfl

theorem lift_rule (u : Nat) (σ σ₀ : Tl) (j : J) (c : Nat) (ls : List (J × Nat)) (n : Nat) (L : List Nat) (s : Sk)
    (h : rule (.lv j c ls σ₀ n L) = some s) : rule (lift u σ (.lv j c ls σ₀ n L)) = some (lift u σ s) := by
  cases ls with
  | nil =>
    show rule (.lv j (c + u) [] σ n L) = _
    simp only [rule] at h ⊢
    split at h
    · next h0 =>
      rw [ite_eq_left h0]
      split at h
      · cases h; rw [lift_leave_nil]
      · next c => cases h; rw [show c + 1 + u = c + u + 1 by omega]; rfl
      · next c => cases h; rw [show c + 1 + u = c + u + 1 by omega]; exact congrArg some (lift_leave_nil ..).symm
      · cases h
    · next h0 =>
      rw [ite_eq_right h0]
      simp only [Option.map_eq_some_iff] at h ⊢
      obtain ⟨p, hp, rfl⟩ := h
      refine ⟨_, trip_more u hp, ?_⟩
      split
      · rfl
      split <;> rfl
  | cons x ls =>
    show rule (.lv j c (more u (x :: ls)) σ n L) = _
    simp only [rule] at h ⊢
    split at h
    · next h0 =>
      rw [ite_eq_left h0]
      split at h
      · cases h; rw [lift_leave_cons]
      · cases h; rfl
      · cases h; rw [lift_leave_cons]
      · cases h
    · next h0 =>
      rw [ite_eq_right h0]
      simp only [Option.map_eq_some_iff] at h ⊢
      obtain ⟨p, hp, rfl⟩ := h
      refine ⟨_, hp, ?_⟩
      split
      · rfl
      split <;> rfl

theorem lift_fast (u : Nat) (σ σ₀ : Tl) (j : J) (c : Nat) (ls : List (J × Nat)) (n : Nat) (L : List Nat) (s : Sk)
    (h : fast (.lv j c ls σ₀ n L) = some s) : ∃ k, rules k (lift u σ (.lv j c ls σ₀ n L)) = some (lift u σ s) := by
  have hr : rule (.lv j c ls σ₀ n L) = some s → ∃ k, rules k (lift u σ (.lv j c ls σ₀ n L)) = some (lift u σ s) :=
    fun h => rules_one (lift_rule u σ σ₀ j c ls n L s h)
  unfold fast at h
  split at h
  · rename_i j c ls σ₁ n a L e
    cases e
    split at h
    · split at h
      · rename_i h3
        cases h
        generalize hq : min (n / 9) (c + 1) = q
        have h1 : q ≤ n / 9 := by omega
        have h2 : q ≤ c + 1 := by omega
        cases ls with
        | nil =>
          have := row q j (c + 1 - q + u) [] σ (n - 9 * q) a (by omega) L
          rw [show c + 1 - q + u + q = c + 1 + u by omega, show 9 * q + (n - 9 * q) = n by omega] at this
          exact ⟨_, this⟩
        | cons x ls =>
          have := row q j (c + 1 - q) (more u (x :: ls)) σ (n - 9 * q) a (by omega) L
          rw [show c + 1 - q + q = c + 1 by omega, show 9 * q + (n - 9 * q) = n by omega] at this
          exact ⟨_, this⟩
      · exact hr h
    · exact hr h
  · exact hr h

/-- A visit: at most `f` times `fast`, until the head is back in the main block. -/
def vrun : Nat → Sk → Option (Nat × List Nat)
  | _, .mn _ n L => some (n, L)
  | 0, _ => none
  | f + 1, s => match fast s with
    | none => none
    | some s' => vrun f s'

theorem vrun_ok (u : Nat) (σ : Tl) : ∀ (f : Nat) (s : Sk) (n : Nat) (L : List Nat), vrun f s = some (n, L) →
    ∃ k, rules k (lift u σ s) = some (.mn (nxt σ) (n + 3 * u) L) := by
  intro f
  induction f with
  | zero =>
    intro s n L h
    cases s with
    | mn τ m K => cases h; exact ⟨0, rfl⟩
    | lv => cases h
  | succ f ih =>
    intro s n L h
    cases s with
    | mn τ m K => cases h; exact ⟨0, rfl⟩
    | lv j c ls σ₀ m K =>
      simp only [vrun] at h
      split at h
      · cases h
      · next s' e =>
        obtain ⟨k, hk⟩ := lift_fast u σ σ₀ j c ls m K s' e
        obtain ⟨k', hk'⟩ := ih s' n L h
        exact ⟨k + k', rules_add hk hk'⟩

/-! ## The chain of visits of a stage -/

theorem nx_one {n : Nat} (τ : Tl) (h : n % 3 = 1) (h4 : 8 ≤ n) : nx n τ % 3 = 2 ∧ S (nx n τ) (nxt τ) = S n τ + 4 ∧ n ≤ nx n τ + 5 := by
  cases τ <;> simp only [nx, S, phi, nxt] <;> omega

theorem nx_two {n : Nat} (τ : Tl) (h : n % 3 = 2) (h4 : 8 ≤ n) : nx n τ % 3 = 0 ∧ S (nx n τ) (nxt τ) = S n τ + 4 ∧ n ≤ nx n τ + 5 := by
  cases τ <;> simp only [nx, S, phi, nxt] <;> omega

/-- The visits from the prefix `L` with a main block 2 mod 3: the last prefix, what is added to `S`, and the main block it needs. -/
def climb : Nat → List Nat → Option (List Nat × Int × Nat)
  | 0, _ => none
  | f + 1, L =>
    let c := 4 * L.sum + 20
    match vrun 100000 (.lv .c c [] .s0 (hd L) (tl L)) with
    | none => none
    | some (n, Q) =>
      let D : Int := 4 + 4 * n - 12 * c
      if n % 3 = 0 then some (Q, D, 3 * c + 17)
      else if n % 3 = 2 then
        match climb f Q with
        | none => none
        | some (Z, D', K) => some (Z, D + D', K + 3 * c + 5)
      else none

theorem climb_ok : ∀ (f : Nat) (L Q : List Nat) (D : Int) (K : Nat), climb f L = some (Q, D, K) → 17 ≤ K ∧
    ∀ (n : Nat) (τ : Tl), n % 3 = 2 → K ≤ n →
      ∃ k n' τ', rules k (.mn τ n L) = some (.mn τ' n' Q) ∧ n' % 3 = 0 ∧ 12 ≤ n' ∧ (S n' τ' : Int) = S n τ + D := by
  intro f
  induction f with
  | zero => intro L Q D K h; cases h
  | succ f ih =>
    intro L Q D K h
    simp only [climb] at h
    generalize 4 * L.sum + 20 = c at h
    split at h
    · cases h
    next m Q₁ hv =>
    have key : ∀ (n : Nat) (τ : Tl), n % 3 = 2 → 3 * c + 17 ≤ n → ∃ k n₁, rules k (.mn τ n L) = some (.mn (nxt τ) n₁ Q₁) ∧
        n₁ % 3 = m % 3 ∧ n ≤ n₁ + 3 * c + 5 ∧ (S n₁ (nxt τ) : Int) = S n τ + (4 + 4 * m - 12 * c) := by
      intro n τ h2 hn
      obtain ⟨a1, a2, a3⟩ := nx_two τ h2 (by omega)
      have h1 : rule (.mn τ n L) = some (.lv .c (nx n τ / 3) [] τ (hd L) (tl L)) := by
        simp only [rule]; rw [ite_eq_right (by omega), ite_eq_left h2]
      obtain ⟨k, hk⟩ := vrun_ok (nx n τ / 3 - c) τ _ _ _ _ hv
      simp only [lift] at hk
      rw [show c + (nx n τ / 3 - c) = nx n τ / 3 by omega] at hk
      obtain ⟨k₀, h0⟩ := rules_one h1
      refine ⟨_, _, rules_add h0 hk, by omega, by omega, ?_⟩
      simp only [S] at a2 ⊢; omega
    split at h
    · next h0 =>
      cases h
      refine ⟨by omega, fun n τ h2 hn => ?_⟩
      obtain ⟨k, n₁, b1, b2, b3, b4⟩ := key n τ h2 hn
      exact ⟨k, n₁, _, b1, by omega, by omega, b4⟩
    split at h
    · next h0 =>
      split at h
      · cases h
      next Z D' K' hc =>
      cases h
      obtain ⟨c1, c2⟩ := ih _ _ _ _ hc
      refine ⟨by omega, fun n τ h2 hn => ?_⟩
      obtain ⟨k, n₁, b1, b2, b3, b4⟩ := key n τ h2 (by omega)
      obtain ⟨k', n₂, τ₂, d1, d2, d3, d4⟩ := c2 n₁ (nxt τ) (by omega) (by omega)
      exact ⟨_, n₂, τ₂, rules_add b1 d1, d2, d3, by omega⟩
    · cases h

/-! ## The rungs -/

/-- A rung: its prefix, the first block, the rungs above and below, what a climb adds, and the main block a climb needs. -/
structure Rung where
  L : List Nat
  a : Nat
  up : Nat
  dn : Nat
  D : Int
  K : Nat
  deriving Inhabited

/-- The entry `i` is right. -/
def okAt (T : Array Rung) (i : Nat) : Bool :=
  let e := T[i]!
  hd e.L == e.a && T[e.dn]!.L == tl e.L &&
  match climb 50 e.L with
  | none => false
  | some (Q, D, K) => T[e.up]!.L == tl Q && D + 3 * hd Q == e.D && K + 5 == e.K

/-- All entries but the last are right. -/
def good (T : Array Rung) : Bool := (List.range (T.size - 1)).all (okAt T)

/-- The rungs from the empty prefix on, `n` climbs. -/
def build : Nat → Array Rung → List Nat → Array Rung
  | 0, T, L => T.push { L := L, a := hd L, up := 0, dn := 0, D := 0, K := 0 }
  | n + 1, T, L =>
    match climb 50 L with
    | none => T
    | some (Q, D, K) =>
      build n (T.push { L := L, a := hd L, up := T.size + 1, dn := (T.findIdx? (·.L == tl L)).getD 0, D := D + 3 * hd Q, K := K + 5 }) (tl Q)

/-! ## The walk -/

/-- The constants of the rungs are far below 0, and so are the numbers that the last digits alone give. -/
def low : Nat := 3 ^ 55

/-- A stage in base 3, on the table `T`. -/
def lad (T : Array Rung) (gap : Nat) : RadixWalk.Walk Nat where
  p := 3
  lp := 2
  gap := gap
  digs _ := 1
  mul _ := 4
  nxt i r :=
    if i + 1 < T.size then
      let e := T[i]!
      if r = 0 then some (e.dn, e.a + 5)
      else if r = 1 then some (e.up, (23 + e.D) / 3) else some (e.up, (23 + e.D) / 3)
    else none
  need i := T[i]!.K + 12
  low := low

/-- The machine comes from blank tape in state `q` to the stage with the prefix of rung `i` and the main block `M`. -/
def At (T : Array Rung) (q : St) (i M : Nat) : Prop :=
  ∃ (e : Bool) (t : Nat), steps t (blankCfg q) = some (Sk.mn (if e then .s3 else .s0) M T[i]!.L).cfg

theorem S_stage (M : Nat) (e : Bool) : S M (if e then .s3 else .s0) = 4 * M + 12 := by cases e <;> rfl

/-- The last part of a stage. -/
theorem last_rule {n : Nat} (τ : Tl) (L : List Nat) (h : n % 3 = 0) (h12 : 12 ≤ n) :
    ∃ e : Bool, rule (.mn τ n L) = some (.mn (if e then .s3 else .s0) (S n τ / 3 + 1 + hd L) (tl L)) := by
  refine ⟨decide (lastK n τ % 2 = 1), ?_⟩
  simp only [rule]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h12]
  by_cases hp : lastK n τ % 2 = 1 <;> simp [hp]

theorem lad_rule {T : Array Rung} (hT : good T = true) (q : St) (gap : Nat) : RadixWalk.Rule (lad T gap) (At T q) := by
  rintro i m r i' a hr hneed hn ⟨e, t, ht⟩
  simp only [lad, Nat.pow_one] at hr hneed hn ht ⊢
  split at hn
  case isFalse => cases hn
  next hi =>
  have hok : okAt T i = true := by
    simp only [good, List.all_eq_true, List.mem_range] at hT; exact hT i (by omega)
  simp only [okAt, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  generalize T[i]! = E at *
  -- the end of a stage
  have fin : ∀ (k n' : Nat) (τ' : Tl) (Q : List Nat) (j : Nat), rules k (.mn (if e then .s3 else .s0) (3 * m + r) E.L) = some (.mn τ' n' Q) →
      n' % 3 = 0 → 12 ≤ n' → T[j]!.L = tl Q → At T q j (S n' τ' / 3 + 1 + hd Q) := by
    intro k n' τ' Q j hk h0 h12 hj
    obtain ⟨e', he⟩ := last_rule τ' Q h0 h12
    obtain ⟨k', hk'⟩ := rules_one he
    obtain ⟨u, _, hu⟩ := rules_ok (rules_add hk hk')
    have h1 := steps_seq trans ht hu
    rw [← hj] at h1
    exact ⟨e', _, h1⟩
  have s0 : ∀ n' (τ' : Tl), n' % 3 = 0 → 3 * (S n' τ' / 3) = S n' τ' := by
    intro n' τ' h; simp only [S]; omega
  split at h3
  · cases h3
  next Q D K hc =>
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  obtain ⟨⟨h4, h5⟩, h6⟩ := h3
  obtain ⟨-, hc⟩ := climb_ok _ _ _ _ _ hc
  split at hn
  · next hr0 =>
    cases hn; subst hr0
    refine ⟨_, fin 0 _ _ _ _ rfl (by omega) (by omega) h2, ?_⟩
    rw [S_stage, h1]; omega
  split at hn
  · next hr1 =>
    cases hn; subst hr1
    generalize hτ : (if e then Tl.s3 else Tl.s0) = τ at *
    have hS : S (3 * m + 1) τ = 4 * (3 * m + 1) + 12 := by rw [← hτ]; exact S_stage _ _
    obtain ⟨a1, a2, a3⟩ := nx_one τ (show (3 * m + 1) % 3 = 1 by omega) (by omega)
    have hr : rule (.mn τ (3 * m + 1) E.L) = some (.mn (nxt τ) (nx (3 * m + 1) τ) E.L) := by
      simp only [rule]; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    obtain ⟨k₀, hk₀⟩ := rules_one hr
    obtain ⟨k, n', τ', b1, b2, b3, b4⟩ := hc _ (nxt τ) a1 (by omega)
    refine ⟨_, fin _ _ _ _ _ (rules_add hk₀ b1) b2 b3 h4, ?_⟩
    have := s0 n' τ' b2
    omega
  · next hr1 =>
    cases hn
    obtain rfl : r = 2 := by omega
    generalize hτ : (if e then Tl.s3 else Tl.s0) = τ at *
    have hS : S (3 * m + 2) τ = 4 * (3 * m + 2) + 12 := by rw [← hτ]; exact S_stage _ _
    obtain ⟨k, n', τ', b1, b2, b3, b4⟩ := hc _ τ (show (3 * m + 2) % 3 = 2 by omega) (by omega)
    refine ⟨_, fin _ _ _ _ _ b1 b2 b3 h4, ?_⟩
    have := s0 n' τ' b2
    omega

/-- `K` times `fast` from the prefix `P` and the main block `M`, to a stage on one of `N` rungs; then at most `f` jumps until the main block has at
least `B` binary digits. -/
def ladFar (K N gap f B E : Nat) (P : List Nat) (M : Nat) : Bool :=
  match frun K (.mn .s3 M P) with
  | some (.mn τ m L) =>
    let T := build N #[] []
    let i := (T.findIdx? (·.L == L)).getD 0
    (τ == .s0 || τ == .s3) && good T && T[i]!.L == L && match RadixWalk.run (lad T gap) B f i m with
      | none => false
      | some (_, n) => decide (10 ^ E < n)
  | _ => false

/-- **Bounded run** for this table, from the start state `q`. -/
theorem no_halt_of_far {K N gap f B E n M : Nat} {P : List Nat} {q : St} (hs : steps n (blankCfg q) = some (Sk.mn .s3 M P).cfg)
    (h : ladFar K N gap f B E P M = true) : ∀ t, t ≤ 10 ^ E → ∃ c, steps t (blankCfg q) = some c := by
  simp only [ladFar] at h
  split at h
  case h_2 => cases h
  next τ m₀ L hf =>
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hτ, h1⟩, h2⟩, h3⟩ := h
  generalize build N #[] [] = T at h1 h2 h3
  generalize (T.findIdx? (·.L == L)).getD 0 = i at h2 h3
  split at h3
  · cases h3
  next i' m hr =>
  have h3 := of_decide_eq_true h3
  obtain ⟨k, hk⟩ := frun_ok K _ _ hf
  obtain ⟨u, _, hu⟩ := rules_ok hk
  have hu := steps_seq trans hs hu
  have h0 : At T q i m₀ := by
    rcases hτ with rfl | rfl
    · exact ⟨false, _, by rw [h2]; exact hu⟩
    · exact ⟨true, _, by rw [h2]; exact hu⟩
  obtain ⟨⟨e, t₁, ht⟩, -⟩ := RadixWalk.run_sound (W := lad T gap) (show 0 < 3 by decide) (fun _ => show 0 < 4 by decide) (lad_rule h1 q gap) B
    _ _ _ _ _ hr h0
  have h4 := main_steps ht
  simp only [Sk.len] at h4
  generalize 10 ^ E = X at *
  exact TM.PowSieve.runs_to fun _ => ⟨_, _, by omega, ht⟩

/-! ## The three holdouts -/

theorem lead_walk {K N gap f B E : Nat} (h : ladFar K N gap f B E [1] 27 = true) : ∀ t, t ≤ 10 ^ E → ∃ c, steps t init = some c :=
  no_halt_of_far (q := .A) (by have := blank_start; rwa [pre_w] at this) h

theorem sister2_walk {K N gap f B E : Nat} (h : ladFar K N gap f B E [1] 167 = true) :
    ∀ t, t ≤ 10 ^ E → ∃ c, TM.steps sis2 t (blankCfg .A) = some c := fun t ht =>
  let ⟨c, hc⟩ := no_halt_of_far (q := .D) (by have := sister2_start; rwa [pre_w] at this) h t ht
  runs_map ren ren_step t _ c hc

theorem sister1_walk {K N gap f B E : Nat} (h : ladFar K N gap f B E [] 1034 = true) :
    ∀ t, t ≤ 10 ^ E → ∃ c, TM.steps sis1 t (blankCfg .A) = some c := fun t ht =>
  let ⟨c, hc⟩ := no_halt_of_far (q := .C) (by have := sister1_start; rwa [pre_w] at this) h t ht
  runs_map mir mir_step t _ c (by rw [mir_blank]; exact hc)

end H65352

#print axioms H65352.lead_walk
