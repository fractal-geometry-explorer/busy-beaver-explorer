import Epoch

/-!
# 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE: the epochs, and non-halting from a counter invariant

`epoch`: for every tape `B` and every `B'` with `Epoch B B'`, four rounds take `(00110)^m F B` to
`(00110)^(m+1) F B'`. `base`: the run from blank tape reaches `(00110)^6 F B7` (top visit 28).
`not_halts_of_inv`: any property of the counter that holds for `B7` and survives `Epoch` proves that the machine
never halts. What is left is a counter lemma: such a property (the candidate: pure token word, digits minus doublers
17, every proper prefix at most 16).
-/

namespace H130321

open TM

/-- `b` is reached from `a` in at least one step. -/
def Reach (a b : Config) : Prop := ∃ n, 0 < n ∧ steps n a = some b

theorem Reach.trans' {a b c : Config} (h1 : Reach a b) (h2 : Reach b c) : Reach a c := by
  obtain ⟨n1, p1, e1⟩ := h1
  obtain ⟨n2, _, e2⟩ := h2
  exact ⟨n1 + n2, by omega, steps_seq trans e1 e2⟩

/-- The round law, with its step count positive. -/
theorem round_top' {S S' : Tape} (h : Visit S S') : Reach (top S) (top (cons false S')) := by
  have h4 : app [true, true, true, false] blank = app [true, true, true] blank := by
    simp only [app, cons_false_blank]
  have h5 : app [true, true, true, false, false] blank = app [true, true, true] blank := by
    simp only [app, cons_false_blank]
  obtain ⟨n, e⟩ := h (app [true, true, true, false, false] blank)
  have g : steps 10 ⟨S', app [true, true, true, false, false] blank, .B⟩ =
      some ⟨S', cons false (app [true, true, true, false] blank), .F⟩ := rfl
  have e2 := steps_seq trans e g
  rw [h4, h5] at e2
  exact ⟨n + 10, by omega, e2⟩

/-- The prefix cell group `00110`. -/
def P : List Bool := [false, false, true, true, false]

theorem visit_rep : ∀ (m : Nat) {X X' : Tape}, Visit X X' →
    Visit (rep m P X) (rep m [false, true, true, false, false] X')
  | 0, _, _, h => h
  | m + 1, _, _, h => r5 _ _ (visit_rep m h)

theorem cons_rep : ∀ (m : Nat) (Y : Tape),
    cons false (rep m [false, true, true, false, false] Y) = rep m P (cons false Y)
  | 0, _ => rfl
  | m + 1, Y => by
    show cons false (app [false, true, true, false, false] (rep m [false, true, true, false, false] Y)) =
      app P (rep m P (cons false Y))
    rw [← cons_rep m Y]; rfl

/-- One round of the evaluator: a visit, then a new blank cell at the head. -/
def evR (N1 N2 : Nat) (x : List Bool × Nat) : Option (List Bool × Nat) :=
  (ev N1 N2 1000 1 x.1 x.2).map (fun y => (false :: y.1, y.2))

def evRn (N1 N2 : Nat) : Nat → List Bool × Nat → Option (List Bool × Nat)
  | 0, x => some x
  | j + 1, x => (evR N1 N2 x).bind (evRn N1 N2 j)

section
variable {N1 N2 : Nat} {T : Nat → Tape}

theorem reach_evR (hT : Chain N1 N2 T) (m : Nat) {x y : List Bool × Nat} (h : evR N1 N2 x = some y) :
    Reach (top (rep m P (app x.1 (T x.2)))) (top (rep m P (app y.1 (T y.2)))) := by
  unfold evR at h
  cases e : ev N1 N2 1000 1 x.1 x.2 with
  | none => rw [e] at h; cases h
  | some z =>
    rw [e] at h; cases h
    have r := round_top' (visit_rep m (VisitN.of_one (ev_sound hT 1000 1 x.1 x.2 z.1 z.2 e)))
    rw [cons_rep] at r
    exact r

theorem reach_evRn (hT : Chain N1 N2 T) (m : Nat) : ∀ (j : Nat) {x z : List Bool × Nat},
    evRn N1 N2 (j + 1) x = some z → Reach (top (rep m P (app x.1 (T x.2)))) (top (rep m P (app z.1 (T z.2))))
  | 0, x, z, h => by
    simp only [evRn, Option.bind_eq_some_iff] at h
    obtain ⟨y, h1, h2⟩ := h
    cases h2
    exact reach_evR hT m h1
  | j + 1, x, z, h => by
    simp only [evRn] at h
    cases e : evR N1 N2 x with
    | none => rw [e] at h; cases h
    | some y =>
      rw [e] at h
      exact (reach_evR hT m e).trans' (reach_evRn hT m j h)
end

/-! ## The epoch -/

/-- The front. -/
def F : List Bool := [false, false, true, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, true, false, false, true, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false]

/-- `Epoch B B'`: the counter visits of one epoch exist and lead from `B` to `B'`. -/
def Epoch (B B' : Tape) : Prop :=
  ∃ T : Nat → Tape, Chain 2047 253952 T ∧ T 0 = B ∧ T (2047 + 1 + 253952) = B'

/-- The front's four rounds, a closed computation. -/
theorem front_run : evRn 2047 253952 4 (F, 0) = some (P ++ F, 2047 + 1 + 253952) := by decide +kernel

/-- **The epoch lemma.** -/
theorem epoch (m : Nat) {B B' : Tape} (h : Epoch B B') :
    Reach (top (rep m P (app F B))) (top (rep (m + 1) P (app F B'))) := by
  obtain ⟨T, hT, rfl, rfl⟩ := h
  have r := reach_evRn hT m 3 front_run
  simp only at r
  rw [← app_app, rep_app_comm] at r
  exact r

/-! ## From blank tape to top visit 28 -/

/-- Drop trailing blank cells. -/
def trimZ : List Bool → List Bool
  | [] => []
  | a :: w => if trimZ w = [] ∧ a = false then [] else a :: trimZ w

theorem app_trimZ : ∀ w : List Bool, app (trimZ w) blank = app w blank
  | [] => rfl
  | a :: w => by
    have ih := app_trimZ w
    simp only [trimZ]
    split
    · rename_i h
      obtain ⟨h1, rfl⟩ := h
      rw [h1] at ih
      simp only [app_cons, ← ih, app_nil, cons_false_blank]
    · simp only [app_cons, ih]

/-- A round on a concrete tape (blank beyond it), with 128 blank cells of room. -/
def cR (c : List Bool) : Option (List Bool) :=
  (evR 0 0 (c ++ List.replicate 128 false, 1)).map (fun y => trimZ y.1)

def cRn : Nat → List Bool → Option (List Bool)
  | 0, c => some c
  | j + 1, c => (cR c).bind (cRn j)

theorem chain_blank : Chain 0 0 (fun _ => blank) :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.lt_irrefl 0), fun _ h1 h2 => by omega⟩

theorem reach_cR {c c' : List Bool} (h : cR c = some c') : Reach (top (app c blank)) (top (app c' blank)) := by
  unfold cR at h
  cases e : evR 0 0 (c ++ List.replicate 128 false, 1) with
  | none => rw [e] at h; cases h
  | some y =>
    rw [e] at h; cases h
    have r := reach_evR chain_blank 0 e
    simp only [rep_zero] at r
    rw [← app_app, app_zeros_blank _ (by simp)] at r
    rw [app_trimZ]
    exact r

theorem reach_cRn : ∀ (j : Nat) {c c' : List Bool}, cRn (j + 1) c = some c' →
    Reach (top (app c blank)) (top (app c' blank))
  | 0, c, c', h => by
    simp only [cRn, Option.bind_eq_some_iff] at h
    obtain ⟨y, h1, h2⟩ := h
    cases h2
    exact reach_cR h1
  | j + 1, c, c', h => by
    simp only [cRn] at h
    cases e : cR c with
    | none => rw [e] at h; cases h
    | some y =>
      rw [e] at h
      exact (reach_cR e).trans' (reach_cRn j h)

/-- The counter at top visit 28. -/
def B7 : List Bool := [false, true, true, false, false, false, true, false, false, true, true, false, false, false, true, false, false, false, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, true, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true]

theorem base_run : cRn 24 [false, false, true, true, true] = some (P ++ P ++ P ++ P ++ P ++ P ++ F ++ B7) := by
  decide +kernel

/-- From blank tape to top visit 28, `(00110)^6 F B7`. -/
theorem base : ∃ n, steps n init = some (top (rep 6 P (app F (app B7 blank)))) := by
  obtain ⟨n, _, e⟩ := reach_cRn 23 base_run
  have h : app (P ++ P ++ P ++ P ++ P ++ P ++ F ++ B7) blank = rep 6 P (app F (app B7 blank)) := by
    simp only [← app_app, rep_succ, rep_zero]
  rw [h] at e
  exact ⟨_, steps_seq trans start e⟩

/-- The counter at top visit 48 (epoch 12). -/
def B12 : List Bool := [false, true, true, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, true, true, false, false, false, true, true, false, false, true, true, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, false, true, true, false, false, true, true, false, true, true, false, false, false, true, true, false, true, true, false, false, false, true, true, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, false, true, true, false, false, true, true, false, false, true, true, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, false, true, true, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, false, true, true, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, false, true, true, false, false, false, true, false, false, false, true, false, true, true, false, false, false, true, true, false, false, false, true, false, false, true, true, false, false, false, true, false, false, false, true, false, false, false, true, false, true, true, false, false, true, true, false, false, false, true, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, true, true, false, false, false, true, false, false, false, true, false, false, false, true]

theorem base_run12 : cRn 44 [false, false, true, true, true] =
    some (P ++ P ++ P ++ P ++ P ++ P ++ P ++ P ++ P ++ P ++ P ++ F ++ B12) := by
  decide +kernel

/-- From blank tape to top visit 48, `(00110)^11 F B12`. -/
theorem base12 : ∃ n, steps n init = some (top (rep 11 P (app F (app B12 blank)))) := by
  obtain ⟨n, _, e⟩ := reach_cRn 43 base_run12
  have h : app (P ++ P ++ P ++ P ++ P ++ P ++ P ++ P ++ P ++ P ++ P ++ F ++ B12) blank =
      rep 11 P (app F (app B12 blank)) := by
    simp only [← app_app, rep_succ, rep_zero]
  rw [h] at e
  exact ⟨_, steps_seq trans start e⟩

/-! ## Non-halting from a counter invariant -/

/-- If the run reaches `(00110)^m0 F B0`, and some property of the counter holds for `B0` and is kept by `Epoch`
(the epoch's visits exist and the result has it again), the machine never halts. -/
theorem not_halts_of_inv (Inv : Tape → Prop) (m0 : Nat) (B0 : Tape)
    (hb : ∃ n, steps n init = some (top (rep m0 P (app F B0)))) (h0 : Inv B0)
    (hstep : ∀ B, Inv B → ∃ B', Epoch B B' ∧ Inv B') : ¬ HaltsFromBlank := by
  have key : ∀ e : Nat, ∃ B n, Inv B ∧ e ≤ n ∧ steps n init = some (top (rep (m0 + e) P (app F B))) := by
    intro e
    induction e with
    | zero =>
      obtain ⟨n, hn⟩ := hb
      exact ⟨_, n, h0, Nat.zero_le _, hn⟩
    | succ e ih =>
      obtain ⟨B, n, hB, hle, hn⟩ := ih
      obtain ⟨B', hE, hB'⟩ := hstep B hB
      obtain ⟨n1, p1, e1⟩ := epoch (m0 + e) hE
      exact ⟨B', n + n1, hB', by omega, steps_seq trans hn e1⟩
  apply not_halts_of_forall trans
  apply forall_of_unbounded trans (fun m => ∃ c', steps m init = some c')
  · intro n
    obtain ⟨B, m, _, hle, hm⟩ := key n
    exact ⟨m, hle, _, hm⟩
  · exact fun _ h => h


/-! ## Invariants that return after several epochs -/

/-- `n` epochs in a row. -/
inductive EpochN : Nat → Tape → Tape → Prop
  | zero (B : Tape) : EpochN 0 B B
  | succ {n : Nat} {B B1 B2 : Tape} : Epoch B B1 → EpochN n B1 B2 → EpochN (n + 1) B B2

theorem epochN_reach : ∀ {n : Nat} (m : Nat) {B B' : Tape}, EpochN n B B' →
    ∃ k, n ≤ k ∧ steps k (top (rep m P (app F B))) = some (top (rep (m + n) P (app F B')))
  | 0, m, B, _, .zero _ => ⟨0, Nat.le_refl 0, rfl⟩
  | n + 1, m, _, _, .succ h1 h2 => by
    obtain ⟨k1, p1, e1⟩ := epoch m h1
    obtain ⟨k2, p2, e2⟩ := epochN_reach (m + 1) h2
    refine ⟨k1 + k2, by omega, ?_⟩
    rw [show m + (n + 1) = m + 1 + n by omega]
    exact steps_seq trans e1 e2

/-- Like `not_halts_of_inv`, but the property only has to come back after some positive number of epochs. -/
theorem not_halts_of_inv' (Inv : Tape → Prop) (m0 : Nat) (B0 : Tape)
    (hb : ∃ n, steps n init = some (top (rep m0 P (app F B0)))) (h0 : Inv B0)
    (hstep : ∀ B, Inv B → ∃ n B', 0 < n ∧ EpochN n B B' ∧ Inv B') : ¬ HaltsFromBlank := by
  have key : ∀ e : Nat, ∃ B n m, Inv B ∧ e ≤ n ∧ steps n init = some (top (rep m P (app F B))) := by
    intro e
    induction e with
    | zero =>
      obtain ⟨n, hn⟩ := hb
      exact ⟨_, n, m0, h0, Nat.zero_le _, hn⟩
    | succ e ih =>
      obtain ⟨B, n, m, hB, hle, hn⟩ := ih
      obtain ⟨k, B', hk, hE, hB'⟩ := hstep B hB
      obtain ⟨n1, p1, e1⟩ := epochN_reach m hE
      exact ⟨B', n + n1, m + k, hB', by omega, steps_seq trans hn e1⟩
  apply not_halts_of_forall trans
  apply forall_of_unbounded trans (fun m => ∃ c', steps m init = some c')
  · intro n
    obtain ⟨B, m, _, _, hle, hm⟩ := key n
    exact ⟨m, hle, _, hm⟩
  · exact fun _ h => h

end H130321
