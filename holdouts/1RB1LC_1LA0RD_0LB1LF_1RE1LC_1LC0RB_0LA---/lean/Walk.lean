import NestFast
import TM.RadixWalk

/-!
# The table 1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---: many stages at once

A stage starts where the head turns the `m` blocks of the main block into 1s (a knee, `cv` with no level).  The next knee has about `3 m / 2` blocks.
The constant and the word right of the head depend on the parity of `m` and on the word before, not on the size of `m` (`Ladder.lean`).  So the last binary digits of `m`
decide many stages, whatever the other digits are (`TM/RadixWalk.lean`).  Here the words are computed by the rules of `Nest.lean` and kept in a table.

* `vrun_ok`: a visit to a word, computed with some number of blocks, is the same with any larger number and any left end;
* `to_word`: the main block between a knee and the visit to the word;
* `stage_rule`: what a checked table (`good`) says about a stage;
* `no_halt_of_far`: a bound on the steps from a run on the table.
-/

set_option autoImplicit false

namespace H65944

open TM

/-! ## A visit with more blocks -/

/-- `u` more blocks in the main block, and the other left end if `b`. -/
def Lft.lift (u : Nat) (b : Bool) (l : Lft) : Lft := ⟨l.ls, l.m + u, l.e ^^ b⟩

def Sk.lift (u : Nat) (b : Bool) : Sk → Sk
  | .go l M L => .go (l.lift u b) M L
  | .cv l q L => .cv (l.lift u b) q L

theorem lift_add (u : Nat) (b : Bool) (l : Lft) : (l.lift u b).add = l.add.lift u b := by
  obtain ⟨ls, m, e⟩ := l
  cases ls with
  | nil => simp only [Lft.lift, Lft.add]; congr 1; omega
  | cons a ls => rfl

theorem lift_take (u : Nat) (b : Bool) {l l' : Lft} (h : l.take = some l') : (l.lift u b).take = some (l'.lift u b) := by
  obtain ⟨ls, m, e⟩ := l
  rcases ls with _ | ⟨⟨n, j⟩, ls⟩
  · cases m with
    | zero => cases h
    | succ m => cases h; simp only [Lft.lift]; rw [show m + 1 + u = m + u + 1 by omega]; rfl
  · cases n with
    | zero => cases h
    | succ n => cases h; rfl

theorem lift_push (u : Nat) (b : Bool) (l : Lft) (n : Nat) (j : J) : (l.lift u b).push n j = (l.push n j).lift u b := rfl

theorem lift_trip (u : Nat) (b : Bool) {l l' : Lft} (h : l.trip = some l') : (l.lift u b).trip = some (l'.lift u b) := by
  obtain ⟨ls, m, e⟩ := l
  rcases ls with _ | ⟨⟨n, _ | _ | _⟩, ls⟩
  · cases h; cases e <;> cases b <;> rfl
  · cases h; rfl
  · simp only [Lft.trip, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    show (Lft.take (Lft.lift u b ⟨ls, m, e⟩)).map (·.push n .t) = _
    rw [lift_take u b hp]; rfl
  · cases h; rfl

/-- The knee: no level left. -/
def Sk.knee : Sk → Bool
  | .cv ⟨[], _, _⟩ _ _ => true
  | _ => false

theorem lift_rule (u : Nat) (b : Bool) {s s' : Sk} (hk : s.knee = false) (h : rule s = some s') : rule (s.lift u b) = some (s'.lift u b) := by
  match s with
  | .go l 0 [] => cases h; rfl
  | .go l 1 [] => cases h; rfl
  | .go l 2 [] => cases h; show some (Sk.go (l.lift u b).add 0 []) = _; rw [lift_add]; rfl
  | .go l 0 (0 :: []) => cases h; rfl
  | .go l 0 (0 :: N :: L) => cases h; rfl
  | .go l 0 ((N + 1) :: L) => cases h; rfl
  | .go l 1 (N :: L) => cases h; show some (Sk.go (l.lift u b).add N L) = _; rw [lift_add]; rfl
  | .go l 2 (N :: L) =>
    have h1 : l.add.trip.map (Sk.go · 0 (N :: L)) = some s' := h
    simp only [Option.map_eq_some_iff] at h1
    obtain ⟨p, hp, rfl⟩ := h1
    show (l.lift u b).add.trip.map (Sk.go · 0 (N :: L)) = _
    rw [lift_add, lift_trip u b hp]; rfl
  | .go l (M + 3) L =>
    have h1 : l.add.trip.map (Sk.go · (M + 1) L) = some s' := by cases L <;> exact h
    simp only [Option.map_eq_some_iff] at h1
    obtain ⟨p, hp, rfl⟩ := h1
    have h2 : rule (.go (l.lift u b) (M + 3) L) = (l.lift u b).add.trip.map (Sk.go · (M + 1) L) := by cases L <;> rfl
    show rule (.go (l.lift u b) (M + 3) L) = _
    rw [h2, lift_add, lift_trip u b hp]; rfl
  | .cv ⟨[], m, e⟩ q L => cases hk
  | .cv ⟨(n, .z) :: ls, m, e⟩ q L =>
    have h1 : (Lft.trip ⟨ls, m, e⟩).map (Sk.go · 0 ((3 * n + q + 1) :: L)) = some s' := h
    simp only [Option.map_eq_some_iff] at h1
    obtain ⟨p, hp, rfl⟩ := h1
    show (Lft.trip (Lft.lift u b ⟨ls, m, e⟩)).map (Sk.go · 0 ((3 * n + q + 1) :: L)) = _
    rw [lift_trip u b hp]; rfl
  | .cv ⟨(n, .t) :: ls, m, e⟩ q L => cases h; rfl
  | .cv ⟨(n, .o) :: ls, m, e⟩ q L =>
    have h1 : (Lft.take ⟨ls, m, e⟩).map (fun l => Sk.go (l.push 0 .o) (3 * n + q + 3) L) = some s' := h
    simp only [Option.map_eq_some_iff] at h1
    obtain ⟨p, hp, rfl⟩ := h1
    show (Lft.take (Lft.lift u b ⟨ls, m, e⟩)).map (fun l => Sk.go (l.push 0 .o) (3 * n + q + 3) L) = _
    rw [lift_take u b hp]; rfl

theorem lift_fast (u : Nat) (b : Bool) {s s' : Sk} (hk : s.knee = false) (h : fast s = some s') :
    ∃ k, rules k (s.lift u b) = some (s'.lift u b) := by
  unfold fast at h
  split at h
  · rename_i m e M L
    cases h
    generalize hq : (M + 4) / 4 = q
    have := row_main q (m + u) (e ^^ b) (M + 4 - 4 * q) L
    rw [show 4 * q + (M + 4 - 4 * q + 1) = M + 5 by omega, show M + 4 - 4 * q + 1 = M + 5 - 4 * q by omega,
      show m + u + 2 * q = m + 2 * q + u by omega] at this
    exact ⟨_, this⟩
  · rename_i n j c e M L
    cases h
    generalize hq : min ((M + 6) / 6) (c + 1) = q
    have h1 : q ≤ (M + 6) / 6 := by omega
    have := row_top q n j (c + 1 - q + u) (e ^^ b) (M + 6 - 6 * q) L
    rw [show 6 * q + (M + 6 - 6 * q + 1) = M + 7 by omega, show M + 6 - 6 * q + 1 = M + 7 - 6 * q by omega,
      show c + 1 - q + u + q = c + 1 + u by omega] at this
    exact ⟨_, this⟩
  · rename_i n j c i ls m e M L
    cases h
    generalize hq : min ((M + 6) / 6) (c + 1) = q
    have h1 : q ≤ (M + 6) / 6 := by omega
    have := row q n j (c + 1 - q) i ls (m + u) (e ^^ b) (M + 6 - 6 * q) L
    rw [show 6 * q + (M + 6 - 6 * q + 1) = M + 7 by omega, show M + 6 - 6 * q + 1 = M + 7 - 6 * q by omega,
      show c + 1 - q + q = c + 1 by omega] at this
    exact ⟨_, this⟩
  · exact ⟨1, by simp only [rules, lift_rule u b hk h, Option.bind_some]⟩

/-- At most `f` times `fast`, to the next knee: its blocks and its word. -/
def vrun : Nat → Sk → Option (Nat × Nat × List Nat)
  | _, .cv ⟨[], m, _⟩ q L => some (m, q, L)
  | 0, _ => none
  | f + 1, s => match fast s with
    | none => none
    | some s' => vrun f s'

theorem knee_eq {s : Sk} (h : s.knee = true) : ∃ m e q L, s = .cv ⟨[], m, e⟩ q L := by
  match s with
  | .cv ⟨[], m, e⟩ q L => exact ⟨m, e, q, L, rfl⟩
  | .cv ⟨_ :: _, _, _⟩ _ _ => cases h
  | .go .. => cases h

theorem vrun_ok (u : Nat) (b : Bool) : ∀ (f : Nat) (s : Sk) (m q : Nat) (L : List Nat), vrun f s = some (m, q, L) →
    ∃ k e, rules k (s.lift u b) = some (.cv ⟨[], m + u, e⟩ q L) := by
  intro f
  induction f with
  | zero =>
    intro s m q L h
    unfold vrun at h
    split at h
    · cases h; exact ⟨0, _, rfl⟩
    · cases h
    · cases ‹0 = _ + 1›
  | succ f ih =>
    intro s m q L h
    cases hk : s.knee with
    | true =>
      obtain ⟨m', e, q', L', rfl⟩ := knee_eq hk
      cases h; exact ⟨0, _, rfl⟩
    | false =>
      have h1 : vrun (f + 1) s = match fast s with
          | none => none
          | some s' => vrun f s' := by
        match s with
        | .cv ⟨[], _, _⟩ _ _ => cases hk
        | .cv ⟨_ :: _, _, _⟩ _ _ => rfl
        | .go .. => rfl
      rw [h1] at h
      split at h
      · cases h
      · next s' e =>
        obtain ⟨k, hk⟩ := lift_fast u b hk e
        obtain ⟨k', e', hk'⟩ := ih s' m q L h
        exact ⟨k + k', e', rules_add hk hk'⟩

/-! ## A stage -/

theorem main_loop (ρ : Nat) (hρ : ρ < 2) (L : List Nat) : ∀ (k n : Nat) (e : Bool),
    ∃ e', rules k (.go ⟨[], n, e⟩ (2 * k + ρ) L) = some (.go ⟨[], n + k, e'⟩ ρ L) := by
  intro k
  induction k with
  | zero => intro n e; exact ⟨e, by rw [show 2 * 0 + ρ = ρ by omega]; rfl⟩
  | succ k ih =>
    intro n e
    by_cases h2 : 2 * k + ρ = 0 ∧ L = []
    · obtain ⟨h2, rfl⟩ := h2
      obtain ⟨rfl, rfl⟩ : k = 0 ∧ ρ = 0 := by omega
      exact ⟨e, rfl⟩
    · obtain ⟨e', h⟩ := ih (n + 1) (!e)
      refine ⟨e', ?_⟩
      have h1 : rule (.go ⟨[], n, e⟩ (2 * k + ρ + 2) L) = some (.go ⟨[], n + 1, !e⟩ (2 * k + ρ) L) := by
        cases L with
        | nil =>
          generalize 2 * k + ρ = x at h2
          cases x with
          | zero => exact absurd ⟨rfl, rfl⟩ h2
          | succ x => rfl
        | cons N L => generalize 2 * k + ρ = x; cases x <;> rfl
      rw [show 2 * (k + 1) + ρ = 2 * k + ρ + 2 by omega]
      simp only [rules, h1, Option.bind_some, h]
      congr 3; omega

/-- From a knee to the visit to its word. -/
theorem to_word {m q : Nat} (hm : 3 ≤ m) (e : Bool) (L : List Nat) :
    ∃ k e', rules k (.cv ⟨[], m, e⟩ q L) = some (.go ⟨[], (3 * m + 3 + q) / 2, e'⟩ ((m + 1 + q) % 2) L) := by
  cases e with
  | false =>
    have h1 : rule (.cv ⟨[], m, false⟩ q L) = some (.go ⟨[], 0, true⟩ (3 * m + 3 + q) L) := rfl
    obtain ⟨e', h2⟩ := main_loop ((m + 1 + q) % 2) (by omega) L ((3 * m + 3 + q) / 2) 0 true
    rw [show 2 * ((3 * m + 3 + q) / 2) + (m + 1 + q) % 2 = 3 * m + 3 + q by omega, Nat.zero_add] at h2
    exact ⟨1 + (3 * m + 3 + q) / 2, e', rules_add (by simp only [rules, h1, Option.bind_some]) h2⟩
  | true =>
    have h1 : rule (.cv ⟨[], m, true⟩ q L) = some (.go ⟨[], 2, false⟩ (3 * m - 1 + q) L) := by simp only [rule]; rw [ite_eq_left hm]
    obtain ⟨e', h2⟩ := main_loop ((m + 1 + q) % 2) (by omega) L ((3 * m - 1 + q) / 2) 2 false
    rw [show 2 * ((3 * m - 1 + q) / 2) + (m + 1 + q) % 2 = 3 * m - 1 + q by omega, show 2 + (3 * m - 1 + q) / 2 = (3 * m + 3 + q) / 2 by omega] at h2
    exact ⟨1 + (3 * m - 1 + q) / 2, e', rules_add (by simp only [rules, h1, Option.bind_some]) h2⟩

/-- The visit to the word `(q, L)` after a knee with `m = r` modulo 2, with `c` blocks: the next word, and the blocks left. -/
def visit (c q : Nat) (L : List Nat) (r : Nat) : Option (Nat × Nat × List Nat) := vrun 1000000 (.go ⟨[], c, false⟩ ((r + 1 + q) % 2) L)

theorem visit_ok {c q r h m' q' : Nat} {L L' : List Nat} (hv : visit c q L r = some (m', q', L')) (hm : c + 3 ≤ 2 * h + r) (e : Bool) :
    ∃ k e', rules k (.cv ⟨[], 2 * h + r, e⟩ q L) = some (.cv ⟨[], m' + (3 * h + (3 * r + 3 + q) / 2 - c), e'⟩ q' L') := by
  obtain ⟨k, e₁, h1⟩ := to_word (m := 2 * h + r) (q := q) (by omega) e L
  obtain ⟨k', e₂, h2⟩ := vrun_ok (3 * h + (3 * r + 3 + q) / 2 - c) e₁ _ _ _ _ _ hv
  refine ⟨k + k', e₂, rules_add h1 ?_⟩
  rw [← h2]
  simp only [Sk.lift, Lft.lift, Bool.false_xor]
  rw [show c + (3 * h + (3 * r + 3 + q) / 2 - c) = (3 * (2 * h + r) + 3 + q) / 2 by omega, show (2 * h + r + 1 + q) % 2 = (r + 1 + q) % 2 by omega]

/-! ## The words -/

/-- A word of a knee, the blocks a visit is computed with, and for even and odd `m` the next word and what is added. -/
structure Rung where
  q : Nat
  L : List Nat
  c : Nat
  n₀ : Nat
  a₀ : Int
  n₁ : Nat
  a₁ : Int
  deriving Inhabited

/-- One of the two entries is right. -/
def okTo (T : Array Rung) (e : Rung) (r n : Nat) (a : Int) : Bool :=
  match visit e.c e.q e.L r with
  | none => false
  | some (m', q', L') => T[n]!.q == q' && T[n]!.L == L' && a == ((3 * r + 3 + e.q) / 2 : Nat) + (m' : Int) - e.c

/-- The first `N` entries are right. -/
def good (T : Array Rung) (N : Nat) : Bool :=
  (List.range N).all fun i => let e := T[i]!; okTo T e 0 e.n₀ e.a₀ && okTo T e 1 e.n₁ e.a₁

/-- The place of a word in the table, at its end if it is new. -/
def place (T : Array Rung) (q : Nat) (L : List Nat) : Nat × Array Rung :=
  match T.findIdx? (fun e => e.q == q && e.L == L) with
  | some i => (i, T)
  | none => (T.size, T.push { q := q, L := L, c := 20 * L.sum + 200, n₀ := 0, a₀ := 0, n₁ := 0, a₁ := 0 })

/-- Fill the entries from `i` on, `f` of them. -/
def build : Nat → Nat → Array Rung → Array Rung
  | 0, _, T => T
  | f + 1, i, T =>
    let e := T[i]!
    match visit e.c e.q e.L 0, visit e.c e.q e.L 1 with
    | some (m₀, q₀, L₀), some (m₁, q₁, L₁) =>
      let (n₀, T) := place T q₀ L₀
      let (n₁, T) := place T q₁ L₁
      build f (i + 1) (T.set! i { e with
        n₀ := n₀, a₀ := ((3 + e.q) / 2 : Nat) + (m₀ : Int) - e.c, n₁ := n₁, a₁ := ((6 + e.q) / 2 : Nat) + (m₁ : Int) - e.c })
    | _, _ => T

/-! ## The walk -/

/-- The constants of the words are far below 0, and so are the numbers that the last digits alone give. -/
def low : Nat := 2 ^ 100

/-- A stage in base 2, on the first `N` entries of the table `T`. -/
def stg (T : Array Rung) (N gap : Nat) : RadixWalk.Walk Nat where
  p := 2
  lp := 1
  gap := gap
  digs _ := 1
  mul _ := 3
  nxt i r := if i < N then let e := T[i]!; if r = 0 then some (e.n₀, e.a₀) else some (e.n₁, e.a₁) else none
  need i := T[i]!.c + 3
  low := low

/-- The machine comes from blank tape in state `s` to the knee with the word `i` and `m` blocks. -/
def At (T : Array Rung) (s : St) (i m : Nat) : Prop :=
  ∃ (e : Bool) (t : Nat), steps t (blankCfg s) = some (Sk.cv ⟨[], m, e⟩ T[i]!.q T[i]!.L).cfg

theorem stage_rule {T : Array Rung} {N : Nat} (hT : good T N = true) (s : St) (gap : Nat) : RadixWalk.Rule (stg T N gap) (At T s) := by
  rintro i h r i' a hr hneed hn ⟨e, t, ht⟩
  simp only [stg, Nat.pow_one] at hr hneed hn ht ⊢
  split at hn
  case isFalse => cases hn
  next hi =>
  have hok := by
    simp only [good, List.all_eq_true, List.mem_range] at hT; exact hT i hi
  simp only [Bool.and_eq_true] at hok
  generalize T[i]! = E at *
  have key : ∀ n b, okTo T E r n b = true → ∃ n', At T s n n' ∧ (n' : Int) = 3 * h + b := by
    intro n b hb
    unfold okTo at hb
    split at hb
    · cases hb
    next m' q' L' hv =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨⟨h1, h2⟩, h3⟩ := hb
    obtain ⟨k, e', hk⟩ := visit_ok hv (by omega) e
    obtain ⟨u, _, hu⟩ := rules_ok hk
    have h4 := steps_seq trans ht hu
    rw [← h1, ← h2] at h4
    exact ⟨_, ⟨e', _, h4⟩, by omega⟩
  split at hn
  · next h0 => cases hn; subst h0; exact key _ _ hok.1
  · next h0 =>
    cases hn
    obtain rfl : r = 1 := by omega
    exact key _ _ hok.2

/-- `K` times `fast` to a knee; then at most `f` jumps on the table of the first `N` words from there on, until there are at least `B` binary digits. -/
def stFar (K N gap f B E : Nat) (s : Sk) : Bool :=
  match frun K s with
  | some (.cv ⟨[], m, _⟩ q L) =>
    let T := build N 0 #[{ q := q, L := L, c := 20 * L.sum + 200, n₀ := 0, a₀ := 0, n₁ := 0, a₁ := 0 }]
    good T N && T[0]!.q == q && T[0]!.L == L && match RadixWalk.run (stg T N gap) B f 0 m with
      | none => false
      | some (_, n) => decide (10 ^ E ≤ n) && decide (3 ≤ n)
  | _ => false

/-- **Bounded run** for this table, from the start state `q`. -/
theorem no_halt_of_far {K N gap f B E n : Nat} {q : St} {s : Sk} (hs : steps n (blankCfg q) = some s.cfg)
    (h : stFar K N gap f B E s = true) : ∀ t, t ≤ 10 ^ E → ∃ c, steps t (blankCfg q) = some c := by
  unfold stFar at h
  split at h
  case h_2 => cases h
  next m e₀ q₀ L hf =>
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h2'⟩, h3⟩ := h
  generalize build N 0 _ = T at h1 h2 h2' h3
  split at h3
  · cases h3
  next i' m' hr =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨k, hk⟩ := frun_ok K _ _ hf
  obtain ⟨u, _, hu⟩ := rules_ok hk
  have hu := steps_seq trans hs hu
  have h0 : At T q 0 m := ⟨e₀, _, by rw [h2, h2']; exact hu⟩
  obtain ⟨⟨e, t₁, ht⟩, -⟩ := RadixWalk.run_sound (W := stg T N gap) (show 0 < 2 by decide) (fun _ => show 0 < 3 by decide) (stage_rule h1 q gap) B
    _ _ _ _ _ hr h0
  have h4 : ∃ s' : Sk, rule (.cv ⟨[], m', e⟩ T[i']!.q T[i']!.L) = some s' ∧ m' ≤ s'.len := by
    cases e with
    | false => exact ⟨_, rfl, by simp only [Sk.len]; omega⟩
    | true => exact ⟨.go ⟨[], 2, false⟩ (3 * m' - 1 + T[i']!.q) T[i']!.L, by simp only [rule]; rw [ite_eq_left h3.2], by simp only [Sk.len]; omega⟩
  obtain ⟨s', hr', hl⟩ := h4
  obtain ⟨v, _, hv⟩ := rule_ok hr'
  have h5 := steps_seq trans ht hv
  have h6 := len_le h5
  generalize 10 ^ E = X at *
  exact TM.PowSieve.runs_to fun _ => ⟨_, _, by omega, h5⟩

/-! ## The three holdouts -/

theorem lead_walk {K N gap f B E : Nat} (h : stFar K N gap f B E (.cv (top 23 true) 1 []) = true) :
    ∀ t, t ≤ 10 ^ E → ∃ c, steps t init = some c := no_halt_of_far (q := .A) blank_start h

theorem sister1_walk {K N gap f B E : Nat} (h : stFar K N gap f B E (.cv (top 5 true) 1 []) = true) :
    ∀ t, t ≤ 10 ^ E → ∃ c, TM.steps sis1 t (blankCfg .A) = some c := fun t ht =>
  let ⟨c, hc⟩ := no_halt_of_far (q := .D) sister1_start h t ht
  runs_map ren ren_step t _ c hc

theorem sister2_walk {K N gap f B E : Nat} (h : stFar K N gap f B E (.cv (top 6 false) 1 []) = true) :
    ∀ t, t ≤ 10 ^ E → ∃ c, TM.steps sis2 t (blankCfg .A) = some c := fun t ht =>
  let ⟨c, hc⟩ := no_halt_of_far (q := .B) sister2_start h t ht
  runs_map mir mir_step t _ c (by rw [mir_blank]; exact hc)

end H65944

#print axioms H65944.lead_walk
