import CalmEngine
import StepPairs

/-!
# How long two of the paired machines run without halting

The table of `CalmMachine.lean` halts at the events of `StepPairs.lean`.  So as long as it runs from blank tape in
state B, table H (in state B) and table W (in state B of `StepPairs.lean`) run too: the machines
`1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` and `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF`.  Table H takes at most
three steps while table W takes one, so table W runs at least a third as many.

`far_ok k` runs the engine of `CalmEngine.lean` for `k` moves and finds how far from the head a 1 stands; the run has
taken more steps than that.
-/

namespace CalmPair

open TM StepPairs

/-! ## The stopped table is table H -/

/-- Forget the 0 that C has read. -/
def plain : Calm.St → H164391.St
  | .A => .A | .B => .B | .C => .C | .D => .D | .E => .E | .F => .F
  | .D' => .D | .E' => .E | .F' => .F | .A' => .A

theorem trans_plain (q : Calm.St) (b : Bool) (t : Bool × Dir × Calm.St) (h : Calm.trans q b = some t) :
    H164391.trans (plain q) b = some (t.1, t.2.1, plain t.2.2) := by
  cases q <;> cases b <;> simp only [Calm.trans, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

theorem step_plain {c c' : Cfg Calm.St} (h : step Calm.trans c = some c') :
    step transH (renameCfg plain c) = some (renameCfg plain c') := by
  unfold step at h
  split at h
  · cases h
  · next w s hd =>
    cases h
    simp only [step, renameCfg, transH, trans_plain _ _ _ hd]
  · next w s hd =>
    cases h
    simp only [step, renameCfg, transH, trans_plain _ _ _ hd]

theorem steps_plain : ∀ (n : Nat) {c c' : Cfg Calm.St}, steps Calm.trans n c = some c' →
    steps transH n (renameCfg plain c) = some (renameCfg plain c')
  | 0, c, c', h => by cases h; rfl
  | n + 1, c, c', h => by
    cases hs : step Calm.trans c with
    | none => simp [steps, hs] at h
    | some d =>
      rw [steps_succ_of_step _ _ hs] at h
      rw [steps_succ_of_step _ _ (step_plain hs)]
      exact steps_plain n h

/-- Every 0 that C reads in the first `N` steps starts `0 0 0` or `0 1 1 0`. -/
def CalmTo (q : H164391.St) (N : Nat) : Prop := ∀ n c, n ≤ N → steps transH n (blankCfg q) = some c → c.st = .C →
  c.r 0 = false → (c.r 1 = false ∧ c.r 2 = false) ∨ (c.r 1 = true ∧ c.r 2 = true ∧ c.r 3 = false)

theorem calm_window {c c' : Cfg Calm.St} (h : steps Calm.trans 4 c = some c') (hq : c.st = .C) (h0 : c.r 0 = false) :
    (c.r 1 = false ∧ c.r 2 = false) ∨ (c.r 1 = true ∧ c.r 2 = true ∧ c.r 3 = false) := by
  obtain ⟨l, r, q⟩ := c
  simp only at hq h0 ⊢
  subst hq
  cases h1 : r 1 <;> cases h2 : r 2 <;> cases h3 : r 3 <;>
    simp [steps, step, Calm.trans, h0, h1, h2, h3, tail] at h ⊢

theorem calm_of_run {q : Calm.St} {N : Nat} (h : ∃ c, steps Calm.trans (N + 4) (blankCfg q) = some c) :
    CalmTo (plain q) N := by
  intro n c hn hc hst h0
  obtain ⟨e, he⟩ := h
  have e1 : N + 4 = n + (4 + (N - n)) := by omega
  rw [e1] at he
  obtain ⟨d, hd⟩ := steps_le Calm.trans he
  rw [Sync.steps_add, hd] at he
  obtain ⟨d', hd'⟩ := steps_le Calm.trans (show steps Calm.trans (4 + (N - n)) d = some e from he)
  have h2 := steps_plain n hd
  have h3 : renameCfg plain d = c := by
    have : steps transH n (blankCfg (plain q)) = some (renameCfg plain d) := h2
    rw [hc] at this
    exact (Option.some.inj this).symm
  subst h3
  have hC : d.st = .C := by
    have key : ∀ q : Calm.St, plain q = .C → q = .C := by intro q; cases q <;> intro h <;> cases h <;> rfl
    exact key _ hst
  exact calm_window hd' hC h0

/-! ## Both runs last -/

theorem no_event_to {q : H164391.St} {N m : Nat} (h : CalmTo q N) (hm : m ≤ N) (x : Option (Cfg H164391.St)) :
    ¬ Event x (steps transH m (blankCfg q)) := by
  rintro ⟨E, hE, L, R, -, h2⟩
  simp only [events, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl <;> have := h _ _ hm h2 rfl rfl <;> simp [Sync.emb, app, cons] at this

/-- While table H is calm the two runs stay together, and table W makes at least one step for three of table H. -/
theorem lasts {p q : H164391.St} {n m N : Nat} (hc : CalmTo q N) (h : Start p q n m) (k : Nat) :
    ∃ n' m', min k (N + 1) ≤ m' ∧ m' ≤ 3 * n' + m ∧ Start p q n' m' := by
  induction k with
  | zero => exact ⟨n, m, by omega, by omega, h⟩
  | succ k ih =>
    obtain ⟨n', m', h1, h2, h3⟩ := ih
    by_cases hm : N + 1 ≤ m'
    · exact ⟨n', m', by omega, h2, h3⟩
    · obtain ⟨c, d, h4, h5, h6⟩ := h3
      rcases rel_next h6 with ⟨a, b, c', d', _, hb, hab, h7, h8, h9⟩ | he
      · exact ⟨n' + a, m' + b, by omega, by omega, c', d', steps_seq transW h4 h7, steps_seq transH h5 h8, h9⟩
      · exact (no_event_to hc (by omega : m' ≤ N) (some c) (by rw [h5]; exact he)).elim

/-- If the stopped table runs for `N` steps from blank tape in state `q`, table H runs as long, and table W a third
as long. -/
theorem both {p : H164391.St} {q : Calm.St} {n m N : Nat} (h : Start p (plain q) n m)
    (hr : ∃ c, steps Calm.trans N (blankCfg q) = some c) :
    (∀ t, t ≤ N → ∃ c, steps transH t (blankCfg (plain q)) = some c) ∧
      ∀ t, 3 * t + m + 4 ≤ N → ∃ c, steps transW t (blankCfg p) = some c := by
  constructor
  · intro t ht
    obtain ⟨c, hc⟩ := hr
    have e : N = t + (N - t) := by omega
    rw [e] at hc
    obtain ⟨d, hd⟩ := steps_le Calm.trans hc
    exact ⟨_, steps_plain t hd⟩
  · intro t ht
    have e : N = (N - 4) + 4 := by omega
    rw [e] at hr
    obtain ⟨n', m', h1, h2, c, d, h3, _⟩ := lasts (calm_of_run hr) h (N - 3)
    have e2 : n' = t + (n' - t) := by omega
    rw [e2] at h3
    exact steps_le transW h3

/-! ## A 1 far from the head takes long to write -/

section extent

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

/-- The left tape is blank from cell `N` on, and the right tape from cell `N + 1` on. -/
def Within (N : Nat) (c : Cfg Q) : Prop := (∀ i, N ≤ i → c.l i = false) ∧ ∀ i, N + 1 ≤ i → c.r i = false

theorem within_step {N : Nat} {c c' : Cfg Q} (h : step δ c = some c') (hc : Within N c) : Within (N + 1) c' := by
  obtain ⟨h1, h2⟩ := hc
  unfold step at h
  split at h
  · cases h
  · cases h
    constructor
    · intro i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact h1 j (by omega)
    · intro i hi
      exact h2 (i + 1) (by omega)
  · cases h
    constructor
    · intro i hi
      exact h1 (i + 1) (by omega)
    · intro i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      exact h2 (j + 1) (by omega)

theorem within_steps : ∀ (n N : Nat) {c c' : Cfg Q}, steps δ n c = some c' → Within N c → Within (N + n) c'
  | 0, N, c, c', h, hc => by cases h; exact hc
  | n + 1, N, c, c', h, hc => by
    cases hs : step δ c with
    | none => simp [steps, hs] at h
    | some d =>
      rw [steps_succ_of_step _ _ hs] at h
      have := within_steps n (N + 1) h (within_step δ hs hc)
      rwa [show N + (n + 1) = N + 1 + n by omega]

/-- After `T` steps from blank tape a 1 at cell `i` of the left tape says `i < T`. -/
theorem lt_of_one {q : Q} {T i : Nat} {c : Cfg Q} (h : steps δ T (blankCfg q) = some c) (h1 : c.l i = true) :
    i < T := by
  have := (within_steps δ T 0 h ⟨fun _ _ => rfl, fun _ _ => rfl⟩).1 i
  rw [h1] at this
  rcases Nat.lt_or_ge i T with hi | hi
  · exact hi
  · cases this (by omega)

end extent

/-! ## The place of a 1 in a list of items -/

open Calm

theorem app_length (w : List Bool) (T : Tape) (i : Nat) : app w T (w.length + i) = T i := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons, show w.length + 1 + i = (w.length + i) + 1 by omega]
    exact ih

def size : Item → Nat
  | .bits w => w.length
  | .run kd n k => k * (word kd n).length

theorem den_size (it : Item) (xs : List Item) (T : Tape) (i : Nat) : den (it :: xs) T (size it + i) = den xs T i := by
  cases it with
  | bits w => exact app_length w _ i
  | run kd n k =>
    show pw (wt kd n) k (den xs T) (k * (word kd n).length + i) = _
    induction k generalizing i with
    | zero => simp [pw]
    | succ k ih =>
      rw [show pw (wt kd n) (k + 1) (den xs T) = app (word kd n) (pw (wt kd n) k (den xs T)) by rw [app_word]; rfl,
        show (k + 1) * (word kd n).length + i = (word kd n).length + (k * (word kd n).length + i) by
          rw [Nat.succ_mul]; omega, app_length]
      exact ih i

/-- One more than the place of the first cell of the last item that starts with a 1, or 0. -/
def deep : List Item → Nat
  | [] => 0
  | it :: xs => if deep xs = 0 then (if (pop (it :: xs)).1 then 1 else 0) else size it + deep xs

theorem deep_spec (xs : List Item) : deep xs = 0 ∨ den xs blank (deep xs - 1) = true := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons it xs ih =>
    unfold deep
    by_cases h : deep xs = 0
    · rw [ite_eq_left h]
      by_cases h1 : (pop (it :: xs)).1 = true
      · rw [ite_eq_left h1]
        right
        show den (it :: xs) blank 0 = true
        rw [pop_spec, cons_zero, h1]
      · rw [ite_eq_right h1]; exact Or.inl rfl
    · rw [ite_eq_right h]
      right
      rw [show size it + deep xs - 1 = size it + (deep xs - 1) by omega, den_size]
      exact ih.resolve_left h

theorem run_reach : ∀ (k : Nat) {n n' : Node}, Calm.run k n = some n' → ∃ T, steps Calm.trans T n.cfg = some n'.cfg
  | 0, n, n', h => by cases h; exact ⟨0, rfl⟩
  | k + 1, n, n', h => by
    unfold Calm.run at h
    split at h
    · cases h
    · next m e =>
      obtain ⟨t, ht⟩ := F_sound e
      obtain ⟨T, hT⟩ := run_reach k h
      exact ⟨_, steps_seq _ ht hT⟩

/-- A node of the run with a 1 far to the left stands for a long run. -/
theorem long_of_reach {q : Calm.St} {N : Nat} {n : Node} (hn : ∃ T, steps Calm.trans T (blankCfg q) = some n.cfg)
    (hd : N ≤ deep n.L) : ∃ c, steps Calm.trans N (blankCfg q) = some c := by
  obtain ⟨T, hT⟩ := hn
  have : N ≤ T := by
    rcases deep_spec n.L with h1 | h1
    · omega
    · have := lt_of_one Calm.trans hT h1
      omega
  rw [show T = N + (T - N) by omega] at hT
  exact steps_le Calm.trans hT

/-- The test that is evaluated: `k` moves from `n0` reach a node with a 1 at least `N` cells to the left. -/
def far (k N : Nat) (n0 : Node) : Bool := ((Calm.run k n0).map fun n => decide (N ≤ deep n.L)).getD false

theorem long_of_far {k N : Nat} {n0 : Node} (h0 : n0.cfg = blankCfg n0.q) (h : far k N n0 = true) :
    ∃ c, steps Calm.trans N (blankCfg n0.q) = some c := by
  unfold far at h
  cases e : Calm.run k n0 with
  | none => rw [e] at h; cases h
  | some n =>
    rw [e] at h
    exact long_of_reach (by rw [← h0]; exact run_reach k e) (of_decide_eq_true h)

deriving instance DecidableEq for Node

/-- The test for a run in pieces: `k` moves lead from `n` to `m`. -/
def piece (k : Nat) (n m : Node) : Bool := decide (Calm.run k n = some m)

theorem reach_piece {q : Calm.St} {k : Nat} {n m : Node} (h : piece k n m = true)
    (hn : ∃ T, steps Calm.trans T (blankCfg q) = some n.cfg) : ∃ T, steps Calm.trans T (blankCfg q) = some m.cfg := by
  obtain ⟨T, hT⟩ := hn
  obtain ⟨t, ht⟩ := run_reach k (of_decide_eq_true h)
  exact ⟨_, steps_seq _ hT ht⟩

/-- The empty tape in state B. -/
def nodeB : Node := ⟨[], [], .B⟩

theorem cfg_nodeB : nodeB.cfg = blankCfg .B := rfl

theorem steps_rename {Q R : Type} [DecidableEq Q] {δ : Q → Bool → Option (Bool × Dir × Q)} {δ' : R → Bool → Option (Bool × Dir × R)}
    {ρ : Q → R} (h : ∀ q b, δ' (ρ q) b = (δ q b).map (fun t => (t.1, t.2.1, ρ t.2.2))) :
    ∀ (n : Nat) {c c' : Cfg Q}, steps δ n c = some c' → steps δ' n (renameCfg ρ c) = some (renameCfg ρ c')
  | 0, c, c', e => by cases e; rfl
  | n + 1, c, c', e => by
    cases hs : step δ c with
    | none => simp [TM.steps, hs] at e
    | some d =>
      rw [steps_succ_of_step _ _ hs] at e
      have h1 : step δ' (renameCfg ρ c) = some (renameCfg ρ d) := by
        have := step_renameCfg δ δ' ρ h c
        rw [hs] at this
        exact this
      rw [steps_succ_of_step _ _ h1]
      exact steps_rename h n e

/-- **What a run of the stopped table says about the two machines** `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` and
`1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF` from blank tape: the first runs as long, the second a third as long. -/
theorem pair_lasts {N : Nat} (h : ∃ c, steps Calm.trans N (blankCfg .B) = some c) :
    (∀ t, t ≤ N → ∃ c, steps PairJ.transY t (blankCfg .A) = some c) ∧
      ∀ t, 3 * t + 33 ≤ N → ∃ c, steps PairJ.transX t (blankCfg .A) = some c := by
  obtain ⟨h1, h2⟩ := both (p := .B) (q := .B) PairJ.start h
  constructor
  · intro t ht
    obtain ⟨c, hc⟩ := h1 t ht
    exact ⟨_, steps_rename PairJ.renY t hc⟩
  · intro t ht
    obtain ⟨c, hc⟩ := h2 t ht
    exact ⟨_, steps_rename PairJ.renX t hc⟩

end CalmPair

#print axioms CalmPair.pair_lasts
