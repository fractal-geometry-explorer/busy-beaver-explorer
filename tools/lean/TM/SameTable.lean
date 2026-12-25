import TM.Insert

/-!
# One table, many machines

Several holdouts have the same transition table up to the names of the states (and an exchange of left and right),
started in another state.  If a theorem says when the table halts from blank tape *in every state*, it settles all of
them at once.  Here: the two transfers.

* `halts_rename`: the states of `δ` renamed by `f` give `δ'`; then `δ'` halts from blank tape in state `f q` if and
  only if `δ` halts from blank tape in state `q`;
* `halts_mirror`: the same with left and right exchanged as well.

The hypotheses are finite checks (`cases q <;> cases b <;> rfl`).  Kernel only.
-/

namespace TM

variable {Q Q' : Type} [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q))
  (δ' : Q' → Bool → Option (Bool × Dir × Q'))

omit [DecidableEq Q] in
/-- Two machines that move in step halt together. -/
theorem halts_map (f : Cfg Q → Cfg Q') (h : ∀ c, step δ' (f c) = (step δ c).map f) (c : Cfg Q) :
    Halts δ' (f c) ↔ Halts δ c := by
  have hs : ∀ (n : Nat) (c : Cfg Q), steps δ' n (f c) = (steps δ n c).map f := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih =>
      intro c
      simp only [steps, h c]
      cases step δ c with
      | none => rfl
      | some c' => exact ih c'
  constructor
  · rintro ⟨n, d, h1, h2⟩
    rw [hs n c] at h1
    cases hc : steps δ n c with
    | none => rw [hc] at h1; cases h1
    | some e =>
      rw [hc] at h1
      cases h1
      refine ⟨n, e, hc, ?_⟩
      rw [h e] at h2
      cases h3 : step δ e with
      | none => rfl
      | some x => rw [h3] at h2; cases h2
  · rintro ⟨n, d, h1, h2⟩
    exact ⟨n, f d, by rw [hs n c, h1]; rfl, by rw [h d, h2]; rfl⟩

/-- The same table with the states renamed. -/
theorem halts_rename (f : Q → Q') (hδ : ∀ q b, δ' (f q) b = (δ q b).map (fun t => (t.1, t.2.1, f t.2.2))) (q : Q) :
    Halts δ' (blankCfg (f q)) ↔ Halts δ (blankCfg q) :=
  halts_map δ δ' (renameCfg f) (step_renameCfg δ δ' f hδ) (blankCfg q)

/-- The same table with the states renamed, and left and right exchanged. -/
theorem halts_mirror (f : Q → Q')
    (hδ : ∀ q b, δ' (f q) b = (δ q b).map (fun t => (t.1, t.2.1.flip, f t.2.2))) (q : Q) :
    Halts δ' (blankCfg (f q)) ↔ Halts δ (blankCfg q) := by
  have h := halts_map δ δ' (mirrorCfg f) (step_mirrorCfg δ δ' f hδ) (blankCfg q)
  have e : mirrorCfg f (blankCfg q) = blankCfg (f q) := by
    show (⟨tail blank, cons false blank, f q⟩ : Cfg Q') = ⟨blank, blank, f q⟩
    rw [cons_false_blank]; rfl
  rwa [e] at h

end TM
