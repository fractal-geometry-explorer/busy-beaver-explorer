import Run

/-!
# 1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA: the same run, three steps for one at most

This holdout (its folder has the full statement, `lean/Twin.lean` there) has the same table with renamed states, but for
one entry: its state D goes left on a 0 where the table here goes right.  D is only entered with a 1 on its right, and
then two more steps here lead to the same tape.  So one step of its run is one step here or three, and a run of `3 N`
steps here, from blank tape in state E, is a run of at least `N` steps there.
-/

namespace H159355

open TM

/-- The table of 1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA, with its own state names. -/
def sib : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .R, .E)
  | .B, false => some (true, .L, .C)
  | .B, true => some (true, .L, .F)
  | .C, false => some (true, .R, .A)
  | .C, true => some (true, .L, .D)
  | .D, false => some (false, .L, .B)
  | .D, true => none
  | .E, false => some (true, .R, .F)
  | .E, true => some (true, .L, .E)
  | .F, false => some (false, .L, .B)
  | .F, true => some (false, .R, .A)

/-- The name of one of its states in the table here. -/
def nm : St → St
  | .A => .E | .B => .C | .C => .D | .D => .F | .E => .A | .F => .B

theorem sib_sim {c d : Config} (hc : c.st = .D → c.r 1 = true) (h : TM.step sib c = some d) :
    (d.st = .D → d.r 1 = true) ∧ ∃ k, k ≤ 3 ∧ steps k ⟨c.l, c.r, nm c.st⟩ = some ⟨d.l, d.r, nm d.st⟩ := by
  have eta : ∀ s : Tape, s = cons (s 0) (tail s) := fun s => by funext n; cases n <;> rfl
  obtain ⟨l, r, q⟩ := c
  have e := eta r
  generalize r 0 = a at e
  generalize tail r = r' at e
  subst e
  cases q <;> cases a
  case D.false =>
    have e := eta r'
    rw [show r' 0 = true from hc rfl] at e
    generalize tail r' = r'' at e
    subst e
    cases h
    exact ⟨fun h => (nomatch h), 3, by omega, rfl⟩
  case D.true => cases h
  all_goals
    cases h
    refine ⟨?_, 1, by omega, rfl⟩
    first
      | exact fun _ => rfl
      | (intro h; cases h)

theorem sib_halt {c : Config} (h : TM.step sib c = none) : step ⟨c.l, c.r, nm c.st⟩ = none := by
  obtain ⟨l, r, q⟩ := c
  revert h
  show TM.step sib ⟨l, r, q⟩ = none → step ⟨l, r, nm q⟩ = none
  unfold step TM.step
  simp only
  generalize r 0 = a
  cases q <;> cases a <;> simp [sib, trans, nm]

theorem steps_add (m k : Nat) (c : Config) : TM.steps trans (m + k) c = (TM.steps trans m c).bind (TM.steps trans k) := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + k = (m + k) + 1 by omega]
    cases hs : TM.step trans c with
    | none => simp [TM.steps, hs]
    | some d => rw [TM.steps_succ_of_step trans _ hs, TM.steps_succ_of_step trans _ hs, ih d]

theorem sib_runs : ∀ (n : Nat) (c d : Config), (c.st = .D → c.r 1 = true) →
    steps (3 * n) ⟨c.l, c.r, nm c.st⟩ = some d → ∃ e, TM.steps sib n c = some e
  | 0, c, _, _, _ => ⟨c, rfl⟩
  | n + 1, c, d, hc, h => by
    cases hs : TM.step sib c with
    | none =>
      rw [show 3 * (n + 1) = (3 * n + 2) + 1 by omega] at h
      simp [TM.steps, sib_halt hs] at h
    | some e =>
      obtain ⟨he, k, hk, h1⟩ := sib_sim hc hs
      rw [show 3 * (n + 1) = k + (3 * n + (3 - k)) by omega] at h
      have h := (steps_add k _ _).symm.trans h
      rw [show TM.steps trans k _ = _ from h1] at h
      obtain ⟨d', h2⟩ := TM.steps_le trans (show steps (3 * n + (3 - k)) ⟨e.l, e.r, nm e.st⟩ = some d from h)
      obtain ⟨f, h3⟩ := sib_runs n e d' he h2
      exact ⟨f, by rw [TM.steps_succ_of_step sib n hs]; exact h3⟩

/-- The steps counted for this table, from blank tape in state E, divided by 3, are made by the other one. -/
theorem count_sib (s n : Nat) {N : Nat} (H : 3 * N ≤ count .E s n) : ∃ c, TM.steps sib N (blankCfg .A) = some c := by
  obtain ⟨d, h⟩ := count_sound .E s n H
  exact sib_runs N (blankCfg .A) d (fun h => nomatch h) h

end H159355
