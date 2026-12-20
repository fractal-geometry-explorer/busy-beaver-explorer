import RandomMachines.Reachability

/-!
# The padding lower bound

Fix a `k`-state machine `M` (here `k = m + 1`).  An `n`-state table `T` *extends*
`M` along an injective relabelling `f : Fin k → Fin n` with `f 0 = 0` if
`T (f q, b)` is `M (q, b)` with its next state relabelled by `f`.  The other
`n - k` states of `T` are arbitrary.  Such a `T` runs exactly like `M`, step for
step (`run_of_extends`), so it halts iff `M` does.

If `M`'s non-halting is independent of ZFC, then so is `T`'s: ZFC proves
`T.Halts ↔ M.Halts` by this very argument.  Counting the padded tables
(`card_padded_ge`) gives the lower bound
`#padded / #tables ≥ (n-1)(n-2)⋯(n-m) · (4n+1)^(2(n-k)) / (4n+1)^(2n)`,
which is of order `n^{-(k+1)}`.  The count needs every state of `M` to be
reachable from its start state, which loses nothing: unreachable states of `M`
can be deleted first.
-/

set_option linter.unusedSectionVars false

namespace RandomMachines

variable {m n : ℕ} [NeZero n]

/-- Relabel the next state of an action. -/
def relAct (f : Fin (m + 1) → Fin n) (a : Act (m + 1)) : Act n := (a.1, a.2.1, f a.2.2)

/-- Relabel the state of a configuration. -/
def relCfg (f : Fin (m + 1) → Fin n) (c : Config (m + 1)) : Config n :=
  ⟨f c.state, c.tape, c.head⟩

/-- `T` copies `M` on the states `f 0, …, f m`. -/
def Extends (f : Fin (m + 1) → Fin n) (M : Table (m + 1)) (T : Table n) : Prop :=
  ∀ q b, T (f q, b) = (M (q, b)).map (relAct f)

lemma relCfg_apply (f : Fin (m + 1) → Fin n) (c : Config (m + 1)) (a : Act (m + 1)) :
    relCfg f (c.apply a) = (relCfg f c).apply (relAct f a) := by
  obtain ⟨w, d, q⟩ := a
  cases d <;> rfl

/-- **Simulation:** a table that extends `M` runs exactly like `M`. -/
theorem run_of_extends {f : Fin (m + 1) → Fin n} (hf0 : f 0 = 0) {M : Table (m + 1)}
    {T : Table n} (h : Extends f M T) : ∀ j, T.run j = (M.run j).map (relCfg f)
  | 0 => by simp [relCfg, Config.init, hf0]
  | j + 1 => by
    rw [Table.run_succ, Table.run_succ, run_of_extends hf0 h j]
    cases M.run j with
    | none => rfl
    | some c =>
      simp only [Option.map_some, Option.bind_some, Table.step]
      have hT : T (relCfg f c).key = (M c.key).map (relAct f) := h c.state (c.tape c.head)
      rw [hT]
      cases M c.key with
      | none => rfl
      | some a => simp [relCfg_apply]

theorem halts_iff_of_extends {f : Fin (m + 1) → Fin n} (hf0 : f 0 = 0) {M : Table (m + 1)}
    {T : Table n} (h : Extends f M T) : T.Halts ↔ M.Halts := by
  simp [Table.Halts, run_of_extends hf0 h]

/-- If every state of `M` is reachable, the relabelling is determined by `T`. -/
lemma extends_unique {f f' : Fin (m + 1) → Fin n} (hf : f 0 = 0) (hf' : f' 0 = 0)
    {M : Table (m + 1)} (hM : ∀ q, M.Reachable q) {T : Table n} (h : Extends f M T)
    (h' : Extends f' M T) : f = f' := by
  funext q
  induction hM q with
  | refl => rw [hf, hf']
  | @tail q₁ q₂ _ hstep ih =>
    obtain ⟨b, a, ha, rfl⟩ := hstep
    have e1 := h q₁ b
    have e2 := h' q₁ b
    rw [ih, e2, ha] at e1
    simp only [Option.map_some, Option.some.injEq, relAct, Prod.mk.injEq, true_and] at e1
    exact e1.symm

/-! ## Counting -/

/-- The number of tables extending `M` along a fixed injective `f`. -/
theorem card_extends {f : Fin (m + 1) → Fin n} (hf : Function.Injective f)
    (M : Table (m + 1)) [Fintype {T : Table n // Extends f M T}] :
    Fintype.card {T : Table n // Extends f M T} = (4 * n + 1) ^ (2 * (n - (m + 1))) := by
  classical
  let p : Key n → Prop := fun τ => τ.1 ∈ Set.range f
  let g0 : ∀ τ : Key n, p τ → Option (Act n) := fun τ hp =>
    (M (Classical.choose hp, τ.2)).map (relAct f)
  have hg0 : ∀ q b (hp : p (f q, b)), g0 (f q, b) hp = (M (q, b)).map (relAct f) := by
    intro q b hp
    have : Classical.choose hp = q := hf (Classical.choose_spec hp)
    simp only [g0, this]
  have hext : ∀ T : Table n, Extends f M T ↔ ∀ τ (hp : p τ), T τ = g0 τ hp := by
    intro T
    constructor
    · rintro h ⟨q', b⟩ hp
      obtain ⟨q, hq⟩ := id hp
      subst hq
      rw [h, hg0]
    · intro h q b
      exact (h (f q, b) ⟨q, rfl⟩).trans (hg0 q b _)
  let e : {T : Table n // Extends f M T} ≃ ({τ : Key n // ¬ p τ} → Option (Act n)) :=
    { toFun := fun T τ => T.1 τ.1
      invFun := fun h => ⟨fun τ => if hp : p τ then g0 τ hp else h ⟨τ, hp⟩,
        (hext _).2 fun τ hp => by simp [hp]⟩
      left_inv := by
        rintro ⟨T, hT⟩
        ext1
        funext τ
        by_cases hp : p τ
        · simp [hp, (hext T).1 hT τ hp]
        · simp [hp]
      right_inv := by
        intro h
        funext τ
        simp [τ.2] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_option, card_act]
  congr 1
  have hkey : Fintype.card {τ : Key n // ¬ p τ} =
      Fintype.card ({q : Fin n // q ∉ Set.range f} × Bool) :=
    Fintype.card_congr
      { toFun := fun τ => (⟨τ.1.1, τ.2⟩, τ.1.2)
        invFun := fun x => ⟨(x.1.1, x.2), x.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hkey, Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype_compl,
    Set.card_range_of_injective hf]
  simp only [Fintype.card_fin]
  ring

/-- The relabelling built from an embedding of the other `m` states into the
nonzero states of `Fin n`. -/
def consMap (g : Fin m ↪ {x : Fin n // x ≠ 0}) : Fin (m + 1) → Fin n :=
  Fin.cons 0 fun i => (g i).1

lemma consMap_zero (g : Fin m ↪ {x : Fin n // x ≠ 0}) : consMap g 0 = 0 := rfl

lemma consMap_injective (g : Fin m ↪ {x : Fin n // x ≠ 0}) : Function.Injective (consMap g) := by
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · exact absurd hij.symm (g _).2
  · exact absurd hij (g _).2
  · simp only [consMap, Fin.cons_succ] at hij
    exact congrArg Fin.succ (g.injective (Subtype.ext hij))

/-- `T` is a padded copy of `M`. -/
def Padded (M : Table (m + 1)) (T : Table n) : Prop :=
  ∃ g : Fin m ↪ {x : Fin n // x ≠ 0}, Extends (consMap g) M T

/-- Every padded copy of `M` halts iff `M` does. -/
theorem halts_iff_of_padded {M : Table (m + 1)} {T : Table n} (h : Padded M T) :
    T.Halts ↔ M.Halts := by
  obtain ⟨g, hg⟩ := h
  exact halts_iff_of_extends (consMap_zero g) hg

/-- **Padding count.**  If every state of `M` is reachable, at least
`(n-1)(n-2)⋯(n-m) · (4n+1)^(2(n-m-1))` of the `(4n+1)^(2n)` tables on `n` states are
padded copies of `M`. -/
theorem card_padded_ge (M : Table (m + 1)) (hM : ∀ q, M.Reachable q) :
    (n - 1).descFactorial m * (4 * n + 1) ^ (2 * (n - (m + 1))) ≤
      Nat.card {T : Table n // Padded M T} := by
  classical
  let F : (Σ g : Fin m ↪ {x : Fin n // x ≠ 0}, {T : Table n // Extends (consMap g) M T}) →
      {T : Table n // Padded M T} := fun x => ⟨x.2.1, x.1, x.2.2⟩
  have hF : Function.Injective F := by
    rintro ⟨g, T, hT⟩ ⟨g', T', hT'⟩ hEq
    have hTT : T = T' := congrArg Subtype.val hEq
    subst hTT
    have hf := extends_unique (consMap_zero g) (consMap_zero g') hM hT hT'
    have hgg : g = g' := by
      refine Function.Embedding.ext fun i => Subtype.ext ?_
      have := congrFun hf i.succ
      simpa [consMap] using this
    subst hgg
    rfl
  have hcard := Fintype.card_le_of_injective F hF
  rw [Fintype.card_sigma] at hcard
  simp_rw [card_extends (consMap_injective _) M] at hcard
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, smul_eq_mul] at hcard
  rw [Nat.card_eq_fintype_card]
  exact hcard

end RandomMachines
