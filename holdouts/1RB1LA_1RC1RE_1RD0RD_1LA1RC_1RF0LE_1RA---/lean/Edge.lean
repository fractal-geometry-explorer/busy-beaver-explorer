import Machine
import Parity
import Inside
import Front

/-!
# No halt before the next visit to the left edge

Hand-written.  `halt_after_visit`: if the rest of the tape has no 01 at even heights and the cells back to the left edge are a row of
pairs, the machine does not halt before the head goes left of that edge.  Applied to two runs of this table on blank tape:

* `blank_edge`: started in A (this machine), from step 35,837 on, by the kernel;
* `sister_edge`: started in D, from step 48,737,243 on, by compiled evaluation.  In the mirror, this run is the run of the holdout
  1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA (`sister_halts_iff`), and the left edge is its right end.
-/

namespace H60438

open TM

/-- The head stands at height 0 after j steps from c and goes left; it did not go below height 0 before. -/
def Visit (m : Nat) (c : Config) (j : Nat) : Prop :=
  ∃ d w q, Above m c 0 d ∧ steps j c = some d ∧ trans d.st (d.r 0) = some (w, .L, q)

theorem steps_last : ∀ (n : Nat) (c e : Config), steps (n + 1) c = some e → ∃ d, steps n c = some d ∧ step d = some e
  | 0, c, e, h => by
    cases h1 : step c with
    | none => simp [steps, TM.steps, show TM.step trans c = none from h1] at h
    | some d =>
      simp only [steps, TM.steps, show TM.step trans c = some d from h1, Option.some.injEq] at h
      exact ⟨c, rfl, by rw [h1, h]⟩
  | n + 1, c, e, h => by
    cases h1 : step c with
    | none => simp [steps, TM.steps, show TM.step trans c = none from h1] at h
    | some d =>
      have h' : steps (n + 1) d = some e := by rw [← h]; exact (steps_succ_of_step trans (n + 1) h1).symm
      obtain ⟨x, hx, hy⟩ := steps_last n d e h'
      exact ⟨x, by rw [← hx]; exact steps_succ_of_step trans n h1, hy⟩

theorem above_or_visit {m : Nat} {c : Config} : ∀ (n : Nat) (c' : Config), steps n c = some c' →
    (∃ m', Above m c m' c') ∨ ∃ j, j < n ∧ Visit m c j
  | 0, c', h => by
    simp only [steps, TM.steps, Option.some.injEq] at h; subst h; exact .inl ⟨m, .refl m c⟩
  | n + 1, c', h => by
    obtain ⟨d, h1, h2⟩ := steps_last n c c' h
    rcases above_or_visit n d h1 with ⟨m1, ha⟩ | ⟨j, hj, hv⟩
    · cases ht : trans d.st (d.r 0) with
      | none => simp [step, TM.step, ht] at h2
      | some x =>
        obtain ⟨w, dir, q⟩ := x
        cases dir with
        | R =>
          simp only [step, TM.step, ht, Option.some.injEq] at h2; subst h2
          exact .inl ⟨m1 + 1, .right ha ht⟩
        | L =>
          simp only [step, TM.step, ht, Option.some.injEq] at h2; subst h2
          cases m1 with
          | zero => exact .inr ⟨n, by omega, d, w, q, ha, h1, ht⟩
          | succ m1 => exact .inl ⟨m1, .left ha ht⟩
    · exact .inr ⟨j, by omega, hv⟩

/-- A halt after a good configuration comes only after a visit to the left edge. -/
theorem halt_after_visit {m : Nat} {c d : Config} (hg : Good m c) {n : Nat} (h : steps n c = some d) (hh : step d = none) :
    ∃ j, j < n ∧ Visit m c j := by
  rcases above_or_visit n d h with ⟨m', ha⟩ | hv
  · have := no_halt_now (good_above ha hg)
    cases ht : trans d.st (d.r 0) with
    | none => exact absurd ht this
    | some x => obtain ⟨w, dir, q⟩ := x; cases dir <;> simp [step, TM.step, ht] at hh
  · exact hv

/-- The cells left of the head, nearest first, are m cells 1 b 1 b ... -/
def pairs : List Bool → Bool
  | [] => true
  | [_] => false
  | a :: _ :: t => a && pairs t

def no01 : List Bool → Bool
  | a :: b :: t => (a || !b) && no01 t
  | _ => true

theorem no01_app : ∀ r : List Bool, no01 r = true → No01 (app r TM.blank)
  | [], _ => fun _ _ => rfl
  | [a], _ => fun k _ => rfl
  | a :: b :: t, h => by
    simp only [no01, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    intro k
    cases k with
    | zero => intro h0; rcases h.1 with h1 | h1
              · exact absurd (h1.symm.trans h0) (by decide)
              · exact h1
    | succ k => exact no01_app t h.2 k

theorem pairs_left : ∀ (l : List Bool) (L : Tape), pairs l = true → ∃ i, (i = 2 ∨ i = 3) ∧ Left l.length i (app l L)
  | [], L, _ => ⟨2, .inl rfl, .floor 2 L (by omega)⟩
  | [_], _, h => by simp [pairs] at h
  | a :: b :: t, L, h => by
    simp only [pairs, Bool.and_eq_true] at h
    obtain ⟨rfl, ht⟩ := h
    obtain ⟨i, hi, hl⟩ := pairs_left t L ht
    have h1 : nextK i b = some (if b then 1 else 0) := by rcases hi with rfl | rfl <;> rfl
    have h2 : nextK (if b then 1 else 0) true = some (if b then 3 else 2) := by cases b <;> rfl
    exact ⟨if b then 3 else 2, by cases b <;> simp, .push true (.push b hl h1) h2⟩

def even3 : St → Bool
  | .A | .C | .E => true
  | _ => false

/-- The test on a list configuration: the first m cells on the left, the state, the right side. -/
def clean (m : Nat) (c : FCfg St) : Bool :=
  even3 c.st && (c.l.take m).length == m && pairs (c.l.take m) && no01 c.r

theorem app_split (m : Nat) (l : List Bool) (L : Tape) : app l L = app (l.take m) (app (l.drop m) L) := by
  rw [app_app, List.take_append_drop]

theorem clean_good {m : Nat} {c : FCfg St} (h : clean m c = true) : Good m c.toCfg := by
  simp only [clean, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨i, hi, hl⟩ := pairs_left (c.l.take m) (app (c.l.drop m) TM.blank) h3
  rw [h2, ← app_split] at hl
  refine ⟨i, hl, fun n => no01_safe n _ (no01_app c.r h4) _ ?_⟩
  show 6 * i + num c.st ∈ evens
  cases hs : c.st <;> simp [hs, even3] at h1 <;> rcases hi with rfl | rfl <;> simp [evens, num]

/-- After n steps from blank tape in state q the configuration is clean. -/
def cleanAt (q : St) (n m : Nat) : Bool :=
  match fsteps n (FCfg.blank q) with
  | some c => clean m c
  | none => false

theorem edge_of_clean {q : St} {n m : Nat} (h : cleanAt q n m = true) :
    ∃ c, steps n (blankCfg q) = some c ∧ ∀ k d, steps k c = some d → step d = none → ∃ j, j < k ∧ Visit m c j := by
  unfold cleanAt at h
  cases e : fsteps n (FCfg.blank q) with
  | none => simp [e] at h
  | some c =>
    simp only [e] at h
    exact ⟨c.toCfg, blank_reaches trans e, fun k d h1 h2 => halt_after_visit (clean_good h) h1 h2⟩

/-- This machine: after step 35,837 it does not halt before the next visit to the left edge. -/
theorem blank_edge : ∃ c, steps 35837 init = some c ∧
    ∀ k d, steps k c = some d → step d = none → ∃ j, j < k ∧ Visit 28 c j :=
  edge_of_clean (by decide +kernel)

/-- The same table started in D: after step 48,737,243 no halt before the next visit to the left edge. -/
theorem sister_edge : ∃ c, steps 48737243 (blankCfg .D) = some c ∧
    ∀ k d, steps k c = some d → step d = none → ∃ j, j < k ∧ Visit 0 c j :=
  edge_of_clean (by native_decide)

/-- The table of 1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA. -/
def sister : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .L, .F)
  | .B, false => some (true, .L, .C)
  | .B, true => some (true, .R, .B)
  | .C, false => some (true, .L, .F)
  | .C, true => some (true, .L, .D)
  | .D, false => some (true, .L, .E)
  | .D, true => some (false, .R, .D)
  | .E, false => some (true, .L, .B)
  | .E, true => none
  | .F, false => some (true, .L, .A)
  | .F, true => some (false, .L, .A)

def toSister : St → St
  | .A => .B | .B => .C | .C => .F | .D => .A | .E => .D | .F => .E

/-- The sister machine halts from blank tape exactly when this table halts from blank tape in state D. -/
theorem sister_halts_iff : TM.Halts sister (blankCfg .A) ↔ TM.Halts trans (blankCfg .D) := by
  have e : (blankCfg .A : Config) = mirrorCfg toSister (blankCfg .D) := (mirrorCfg_blank toSister .D).symm
  rw [e]
  exact (halts_of_map trans sister (mirrorCfg toSister)
    (step_mirrorCfg trans sister toSister (by intro q b; cases q <;> cases b <;> rfl)) _).symm

end H60438

#print axioms H60438.halt_after_visit
#print axioms H60438.blank_edge
#print axioms H60438.sister_edge
#print axioms H60438.sister_halts_iff
