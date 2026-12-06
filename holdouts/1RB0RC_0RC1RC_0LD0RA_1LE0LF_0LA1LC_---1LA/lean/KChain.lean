import ExecData

/-!
# Runs of the executor, glued end to end

`run_trans`: a run of `a` moves followed by a run of `b` moves is a run of `a + b` moves.  The kernel-only proofs
(`K*.lean`) check the long runs of `Period.lean`, `Arrive.lean` and the cycle rules in pieces of a few thousand
moves, each by the kernel alone (`decide +kernel`), and glue the pieces with this lemma.
-/

namespace H65826

open TM

/-- Short names for the two cells, used by the generated configurations. -/
def c0 : Tok := .cell false
def c1 : Tok := .cell true

theorem run_trans {T : Tbl} {a b : Nat} {S S' S'' : SCfg} (h₁ : run T a S = some S')
    (h₂ : run T b S' = some S'') : run T (a + b) S = some S'' := by
  induction a generalizing S with
  | zero =>
    simp only [run, Option.some.injEq] at h₁
    subst h₁
    simpa using h₂
  | succ k ih =>
    rw [Nat.add_right_comm]
    simp only [run] at h₁ ⊢
    split at h₁
    · cases h₁
    · exact ih h₁

/-- `run_trans` with the two ends of the middle configuration given as different terms, proved equal. -/
theorem run_glue {T : Tbl} {a b : Nat} {S S' S₁ S'' : SCfg} (h₁ : run T a S = some S') (e : S' = S₁)
    (h₂ : run T b S₁ = some S'') : run T (a + b) S = some S'' :=
  run_trans h₁ (e ▸ h₂)

theorem run_moves {T : Tbl} {n m : Nat} {S S' : SCfg} (h : run T n S = some S') (e : n = m) :
    run T m S = some S' :=
  e ▸ h

end H65826
