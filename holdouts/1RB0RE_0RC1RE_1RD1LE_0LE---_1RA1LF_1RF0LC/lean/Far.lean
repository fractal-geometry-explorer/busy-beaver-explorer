import Count

/-!
# No halt for a long time: the three machines with this table

`far_ok` of `Count.lean` for `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC` (start A), and for the two machines of `Kin.lean`,
which are this table with the states renamed and started in E and in C.  Here the bounds that Lean's kernel evaluates itself;
the long runs are in `FarLong.lean`.
-/

namespace H18046

open TM

theorem no_halt_kernel : ∀ t, t ≤ 10 ^ 20 → ∃ c, TM.steps trans t (blankCfg .A) = some c :=
  far_ok (k := 1269) reach_w0 (by decide +kernel)

end H18046

namespace Kin18046

open TM

/-- A bounded run, carried over to the table with the states renamed. -/
theorem runs_rename (δ' : S6 → Bool → Option (Bool × Dir × S6)) (f : H18046.St → S6)
    (h : ∀ q b, δ' (f q) b = (H18046.trans q b).map (fun t => (t.1, t.2.1, f t.2.2))) {q : H18046.St} {B : Nat}
    (hB : ∀ t, t ≤ B → ∃ c, TM.steps H18046.trans t (blankCfg q) = some c) :
    ∀ t, t ≤ B → ∃ c, TM.steps δ' t (blankCfg (f q)) = some c := by
  have hs : ∀ (n : Nat) (c : Cfg H18046.St), TM.steps δ' n (renameCfg f c) = (TM.steps H18046.trans n c).map (renameCfg f) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih =>
      intro c
      simp only [TM.steps, step_renameCfg H18046.trans δ' f h c]
      cases TM.step H18046.trans c with
      | none => rfl
      | some c' => exact ih c'
  intro t ht
  obtain ⟨c, hc⟩ := hB t ht
  exact ⟨renameCfg f c, by rw [show blankCfg (f q) = renameCfg f (blankCfg q) from rfl, hs, hc]; rfl⟩

theorem no_halt_kernel_180268 : ∀ t, t ≤ 10 ^ 20 → ∃ c, TM.steps H180268 t (blankCfg S6.A) = some c :=
  runs_rename H180268 f1 rename1 (q := .E) (H18046.far_ok (k := 1307) H18046.reach_wE (by decide +kernel))

theorem no_halt_kernel_C : ∀ t, t ≤ 10 ^ 20 → ∃ c, TM.steps HC t (blankCfg S6.A) = some c :=
  runs_rename HC f2 rename2 (q := .C) (H18046.far_ok (k := 1513) H18046.reach_wC (by decide +kernel))

end Kin18046
