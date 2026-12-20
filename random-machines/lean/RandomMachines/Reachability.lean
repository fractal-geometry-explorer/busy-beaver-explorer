import RandomMachines.Machine

/-!
# The reachability certificate

Draw a table as a directed graph on states: `q → q'` when some non-halting entry
of `q` moves to `q'`.  A running machine only ever visits states reachable from
the start state `0`.  So if every halting entry belongs to a state that is not
reachable, the machine never halts.

This is the deterministic half of the reachability ceiling.  The certificate is a
finite search through the table, which is why ZFC (indeed much less) proves
non-halting for every machine that has it.  The probabilistic half, that the
reachable set of a random 2-out digraph has size `θ n + o(n)` where
`θ = 1 - e^{-2θ}`, is the random-graph fact recorded (not proved) in
`RandomMachines.Theta`.
-/

namespace RandomMachines

variable {n : ℕ} [NeZero n]

namespace Table

/-- The edge relation of the transition graph. -/
def Edge (T : Table n) (q q' : Fin n) : Prop :=
  ∃ b : Bool, ∃ a : Act n, T (q, b) = some a ∧ a.2.2 = q'

/-- States reachable from the start state `0` in the transition graph. -/
def Reachable (T : Table n) (q : Fin n) : Prop :=
  Relation.ReflTransGen T.Edge 0 q

/-- The certificate: every halting entry belongs to an unreachable state. -/
def HaltsUnreachable (T : Table n) : Prop :=
  ∀ τ : Key n, T τ = none → ¬ T.Reachable τ.1

/-- Every state the machine is ever in is reachable. -/
lemma reachable_of_run (T : Table n) :
    ∀ k (c : Config n), T.run k = some c → T.Reachable c.state
  | 0, c, h => by
    simp only [run_zero, Option.some.injEq] at h
    subst h
    exact Relation.ReflTransGen.refl
  | k + 1, c, h => by
    simp only [run_succ] at h
    cases hk : T.run k with
    | none => simp [hk] at h
    | some c₀ =>
      simp only [hk, Option.bind_some, step] at h
      cases ha : T c₀.key with
      | none => simp [ha] at h
      | some a =>
        simp only [ha, Option.map_some, Option.some.injEq] at h
        subst h
        exact (reachable_of_run T k c₀ hk).tail ⟨c₀.tape c₀.head, a, ha, rfl⟩

/-- **Soundness of the reachability certificate:** a machine whose halting entries
are all at unreachable states never halts. -/
theorem not_halts_of_haltsUnreachable {T : Table n} (h : T.HaltsUnreachable) :
    ¬ T.Halts := by
  classical
  rintro hT
  have hk : ∃ k, T.run k = none := hT
  set k := Nat.find hk with hkdef
  have hspec : T.run k = none := Nat.find_spec hk
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0] at hspec
    simp at hspec
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hjrun : T.run j ≠ none := Nat.find_min hk (by omega)
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hjrun
  rw [hj, run_succ, hc, Option.bind_some, step] at hspec
  have hnone : T c.key = none := by simpa using hspec
  exact h c.key hnone (reachable_of_run T j c hc)

end Table

end RandomMachines
