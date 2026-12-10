import Reduction

/-!
# The reduction without a hypothesis on the orbit

`halts_iff` of `Reduction.lean` assumes that the round map never answers `stuck`.  `stuck` has three causes:

1. `n < 7`;
2. the zone simulator meets the block in a way that no shift rule covers (`astep` answers `stuck`);
3. the fuel `fuel T` runs out.

Here the three are dealt with separately.

1. The left zone never gets shorter (`leftLen_astep`); it starts with 14 cells, so a round that ends leaves at least
   8 ones there and the next round start has `n' ≥ 8` (`roundMapF_ge`).
2. This is a safety statement about the zone simulator, `ZoneSafe` below: from `ini c T`, for every tail `T` and
   `c = 1, 2, 3`, `astep` never answers `stuck` before the round-end stop.  It is proved for every tail by an
   automatic certificate (exact pushdown reachability with an 8-cell window).
3. The fuel is a parameter, `roundMapF f`, and the theorem quantifies it.  A round that never ends is a run that
   never halts, so nothing is lost: with `ZoneSafe`, if the machine halts then some finite fuel computes every round
   up to the halting one (`arun_complete`, by induction on the halting time).

`halts_iff_safe`: assuming `ZoneSafe`,

    HaltsFromBlank ↔ ∃ f i, orbitF f i = .halt

where `orbitF f` is the orbit of `roundMapF f` from `(11, [])`; `orbitF (fuel)` with the old fuel is the old
`orbit` (`roundMap_eq`).  So halting is decided by whether the orbit of the round map, run with enough fuel, reaches
a round that the map answers with `halt`; there is no condition on the orbit.
-/

namespace H176107

open TM TM.Zone

/-! ## The safety statement -/

/-- Zone configurations reached from `ini c T` by `astep` before the round-end stop. -/
inductive ZReach (c : Nat) (T : List Bool) : ACfg St → Prop
  | ini : ZReach c T (ini c T)
  | step {x y : ACfg St} : ZReach c T x → (decode x).isSome = false →
      astep trans rulesR rulesL x = .next y → ZReach c T y

/-- The zone simulator never meets the block in a way no rule covers, for every tail and every `c = 1, 2, 3`. -/
def ZoneSafe : Prop :=
  ∀ (c : Nat) (T : List Bool), 1 ≤ c → c ≤ 3 → ∀ x, ZReach c T x → (decode x).isSome = false →
    astep trans rulesR rulesL x ≠ .stuck

/-! ## The round map with the fuel as a parameter -/

/-- `roundMap` with fuel `f`. -/
def roundMapF (f : Nat) (x : Nat × List Bool) : Res (Nat × List Bool) :=
  if x.1 < 7 then .stuck else
  match arun trans rulesR rulesL (fun c => (decode c).isSome) f (ini ((x.1 - 1) % 3 + 1) x.2) with
  | .next c' =>
    match decode c' with
    | some (N, T') => .next (4 * ((x.1 - 1) / 3 - 2) + N, T')
    | none => .stuck
  | .halt => .halt
  | .stuck => .stuck

theorem roundMap_eq (x : Nat × List Bool) : roundMap x = roundMapF (fuel x.2) x := rfl

theorem round_nextF {f : Nat} {x y : Nat × List Bool} (h : roundMapF f x = .next y) :
    ∃ s, 0 < s ∧ steps s (R0 x.1 x.2) = some (R0 y.1 y.2) := by
  unfold roundMapF at h
  split at h
  · cases h
  · next hn =>
    split at h
    · next c' hr =>
      split at h
      · next N T' hd =>
        simp only [Res.next.injEq] at h
        subst h
        obtain ⟨_, n2, h2⟩ := arun_sound rulesR_ok rulesL_ok ((x.1 - 1) / 3 - 2) _ _ _ _ hr
        rw [ini_spec, decode_spec _ hd] at h2
        obtain ⟨s1, hp, h1⟩ := to_end' x.2 (((x.1 - 1) / 3 - 2) + 2) ((x.1 - 1) % 3)
        rw [← decomp hn] at h1
        exact ⟨s1 + n2, by omega, steps_seq trans h1 h2⟩
      · cases h
    · cases h
    · cases h

theorem round_haltF {f : Nat} {x : Nat × List Bool} (h : roundMapF f x = .halt) : Halts trans (R0 x.1 x.2) := by
  unfold roundMapF at h
  split at h
  · cases h
  · next hn =>
    split at h
    · split at h <;> cases h
    · next hr =>
      obtain ⟨n2, c2, h2, h3⟩ := arun_halt rulesR_ok rulesL_ok ((x.1 - 1) / 3 - 2) _ _ _ hr
      rw [ini_spec] at h2
      obtain ⟨s1, _, h1⟩ := to_end' x.2 (((x.1 - 1) / 3 - 2) + 2) ((x.1 - 1) % 3)
      rw [← decomp hn] at h1
      exact ⟨_, c2, steps_seq trans h1 h2, h3⟩
    · cases h

/-! ## The orbit with fuel `f` -/

/-- `i` rounds of `roundMapF f` from `x`. -/
def iterF (f : Nat) (x : Nat × List Bool) : Nat → Res (Nat × List Bool)
  | 0 => .next x
  | i + 1 =>
    match iterF f x i with
    | .next y => roundMapF f y
    | r => r

/-- The orbit from `(11, [])`, the second round start of the run from blank tape. -/
def orbitF (f : Nat) (i : Nat) : Res (Nat × List Bool) := iterF f (11, []) i

theorem iterF_reach (f : Nat) (x : Nat × List Bool) : ∀ (i : Nat) (y : Nat × List Bool), iterF f x i = .next y →
    ∃ n, i ≤ n ∧ steps n (R0 x.1 x.2) = some (R0 y.1 y.2) := by
  intro i
  induction i with
  | zero =>
    intro y h
    simp only [iterF, Res.next.injEq] at h
    subst h
    exact ⟨0, Nat.le_refl 0, rfl⟩
  | succ i ih =>
    intro y h
    simp only [iterF] at h
    cases e : iterF f x i with
    | next z =>
      rw [e] at h
      obtain ⟨n, hn, h1⟩ := ih z e
      obtain ⟨s, hs, h2⟩ := round_nextF h
      exact ⟨n + s, by omega, steps_seq trans h1 h2⟩
    | halt => rw [e] at h; cases h
    | stuck => rw [e] at h; cases h

theorem halts_of_iterF (f : Nat) (x : Nat × List Bool) : ∀ i, iterF f x i = .halt → Halts trans (R0 x.1 x.2) := by
  intro i
  induction i with
  | zero => intro h; cases h
  | succ i ih =>
    intro h
    simp only [iterF] at h
    cases e : iterF f x i with
    | next y =>
      rw [e] at h
      obtain ⟨n, _, h1⟩ := iterF_reach f x i y e
      obtain ⟨n2, c2, h2, h3⟩ := round_haltF h
      exact ⟨_, c2, steps_seq trans h1 h2, h3⟩
    | halt => exact ih e
    | stuck => rw [e] at h; cases h

theorem halts_of_orbitF (f i : Nat) (h : orbitF f i = .halt) : HaltsFromBlank := by
  obtain ⟨n, hn⟩ := blank_to_11
  obtain ⟨m, c', h1, h2⟩ := halts_of_iterF f (11, []) i h
  exact ⟨n + m, c', steps_seq trans hn h1, h2⟩

/-! ## More fuel gives the same answers -/

theorem arun_mono (stop : ACfg St → Bool) : ∀ (f : Nat) (c : ACfg St) (r : Res (ACfg St)),
    arun trans rulesR rulesL stop f c = r → r ≠ .stuck → ∀ f', f ≤ f' → arun trans rulesR rulesL stop f' c = r := by
  intro f
  induction f with
  | zero => intro c r h hr; simp only [arun] at h; subst h; exact absurd rfl hr
  | succ f ih =>
    intro c r h hr f' hf
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    simp only [arun] at h ⊢
    cases e : astep trans rulesR rulesL c with
    | next d =>
      rw [e] at h
      by_cases hs : stop d = true
      · simpa only [hs, ite_true] using h
      · simp only [hs] at h ⊢
        exact ih d r h hr g (by omega)
    | halt => rw [e] at h; exact h
    | stuck => rw [e] at h; exact h

theorem roundMapF_mono {f : Nat} {x : Nat × List Bool} {r : Res (Nat × List Bool)} (h : roundMapF f x = r)
    (hr : r ≠ .stuck) {f' : Nat} (hf : f ≤ f') : roundMapF f' x = r := by
  unfold roundMapF at h ⊢
  split at h
  · subst h; exact absurd rfl hr
  · next hn =>
    rw [ite_eq_right_iff.mpr (fun h => absurd h hn)]
    cases e : arun trans rulesR rulesL (fun c => (decode c).isSome) f (ini ((x.1 - 1) % 3 + 1) x.2) with
    | stuck => rw [e] at h; subst h; exact absurd rfl hr
    | halt =>
      rw [e] at h
      rw [arun_mono _ f _ _ e (by intro h'; cases h') f' hf]
      exact h
    | next c' =>
      rw [e] at h
      rw [arun_mono _ f _ _ e (by intro h'; cases h') f' hf]
      exact h

theorem iterF_mono (x : Nat × List Bool) : ∀ (i f : Nat) (r : Res (Nat × List Bool)), iterF f x i = r →
    r ≠ .stuck → ∀ f', f ≤ f' → iterF f' x i = r := by
  intro i
  induction i with
  | zero => intro f r h _ f' _; exact h
  | succ i ih =>
    intro f r h hr f' hf
    simp only [iterF] at h ⊢
    cases e : iterF f x i with
    | next y =>
      rw [e] at h
      rw [ih f _ e (by intro h'; cases h') f' hf]
      exact roundMapF_mono h hr hf
    | halt =>
      rw [e] at h
      rw [ih f _ e (by intro h'; cases h') f' hf]
      exact h
    | stuck => rw [e] at h; subst h; exact absurd rfl hr

theorem iterF_succ (f : Nat) (x : Nat × List Bool) : ∀ i, iterF f x (i + 1) =
    match roundMapF f x with
    | .next y => iterF f y i
    | r => r := by
  intro i
  induction i with
  | zero =>
    simp only [iterF]
    cases roundMapF f x <;> rfl
  | succ i ih =>
    rw [iterF, ih]
    cases e : roundMapF f x with
    | next y => rfl
    | halt => rfl
    | stuck => rfl

/-! ## The left zone never gets shorter, so `n ≥ 7` holds after every round -/

/-- The number of cells of the left zone. -/
def leftLen (c : ACfg St) : Nat :=
  match c.z with
  | .L => c.a.length + c.b.length
  | .R => c.o.length

theorem rulesR_u : ∀ r ∈ rulesR, r.u = [] := by
  intro r hr
  simp only [rulesR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> rfl

theorem rulesL_u : ∀ r ∈ rulesL, r.u ≠ [] := by
  intro r hr
  simp only [rulesL, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simp

theorem leftLen_plainR {q : St} {a b m o : List Bool} {c' : ACfg St} (h : plainR trans q a b m o = .next c') :
    c'.z = .R ∧ c'.o = o := by
  unfold plainR at h
  split at h
  · cases h
  · simp only [Res.next.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  · split at h
    · cases h
    · simp only [Res.next.injEq] at h; subst h; exact ⟨rfl, rfl⟩

theorem leftLen_astep {c c' : ACfg St} (h : astep trans rulesR rulesL c = .next c') : leftLen c ≤ leftLen c' := by
  obtain ⟨z, a, b, m, o, q⟩ := c
  cases z with
  | L =>
    cases b with
    | nil =>
      simp only [astep] at h
      cases e : find rulesR q m a with
      | none => rw [e] at h; cases h
      | some p =>
        obtain ⟨r, t⟩ := p
        rw [e] at h
        simp only [Res.next.injEq] at h
        subst h
        obtain ⟨hm, _, _, hc⟩ := find_spec _ _ _ _ _ _ e
        rw [rulesR_u r hm] at hc
        simp only [List.nil_append] at hc
        subst hc
        simp [leftLen]
    | cons x b' =>
      simp only [astep] at h
      cases e : trans q x with
      | none => rw [e] at h; cases h
      | some tr =>
        obtain ⟨w, d, q'⟩ := tr
        rw [e] at h
        cases d with
        | R =>
          simp only [Res.next.injEq] at h
          subst h
          simp only [leftLen, List.length_cons]
          omega
        | L =>
          simp only [Res.next.injEq] at h
          subst h
          simp only [leftLen, List.length_cons, List.length_tail]
          omega
  | R =>
    cases a with
    | nil =>
      simp only [astep] at h
      cases e : find rulesL q m b with
      | none =>
        rw [e] at h
        obtain ⟨h1, h2⟩ := leftLen_plainR h
        simp only [leftLen, h1, h2]
        exact Nat.le_refl _
      | some p =>
        obtain ⟨r, t⟩ := p
        rw [e] at h
        simp only [Res.next.injEq] at h
        subst h
        simp only [leftLen]
        omega
    | cons x a' =>
      simp only [astep] at h
      obtain ⟨h1, h2⟩ := leftLen_plainR h
      simp only [leftLen, h1, h2]
      exact Nat.le_refl _

theorem leftLen_arun (stop : ACfg St → Bool) : ∀ (f : Nat) (c c' : ACfg St),
    arun trans rulesR rulesL stop f c = .next c' → leftLen c ≤ leftLen c' := by
  intro f
  induction f with
  | zero => intro c c' h; cases h
  | succ f ih =>
    intro c c' h
    simp only [arun] at h
    cases e : astep trans rulesR rulesL c with
    | next d =>
      rw [e] at h
      have h1 := leftLen_astep e
      by_cases hs : stop d = true
      · simp only [hs, ite_true, Res.next.injEq] at h
        subst h; exact h1
      · simp only [hs] at h
        exact Nat.le_trans h1 (ih d c' h)
    | halt => rw [e] at h; cases h
    | stuck => rw [e] at h; cases h

theorem ones_fst : ∀ (l : List Bool), (ones l).2 = [] → (ones l).1 = l.length
  | [] => fun _ => rfl
  | false :: l => fun h => by simp [ones] at h
  | true :: l => fun h => by
    simp only [ones, List.length_cons] at h ⊢
    rw [ones_fst l h]

theorem decode_ge {c : ACfg St} {N : Nat} {T : List Bool} (h : decode c = some (N, T)) : leftLen c ≤ N + 6 := by
  obtain ⟨z, a, b, m, o, q⟩ := c
  unfold decode at h
  split at h
  · next hc =>
    obtain ⟨rfl, rfl, rfl, rfl, hb, ho⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only at ho
    have := ones_fst _ ho
    simp only [leftLen, List.length_nil, Nat.zero_add, List.length_drop] at this ⊢
    omega
  · cases h

theorem roundMapF_ge {f : Nat} {x y : Nat × List Bool} (h : roundMapF f x = .next y) : 8 ≤ y.1 := by
  unfold roundMapF at h
  split at h
  · cases h
  · split at h
    · next c' hr =>
      split at h
      · next N T' hd =>
        simp only [Res.next.injEq] at h
        subst h
        have h1 := leftLen_arun _ _ _ _ hr
        have h2 := decode_ge hd
        have h3 : leftLen (ini ((x.1 - 1) % 3 + 1) x.2) = 14 := rfl
        simp only
        omega
      · cases h
    · cases h
    · cases h

/-! ## With `ZoneSafe`, enough fuel computes every round that the machine finishes -/

/-- Crossings that take no machine step (an empty block) are at most two in a row: this potential falls on them. -/
def rho (c : ACfg St) : Nat :=
  match c.z with
  | .L => if c.b = [] then 2 else 0
  | .R => if c.a = [] then 1 else 0

theorem astep_sound2 (k : Nat) {c c' : ACfg St} (h : astep trans rulesR rulesL c = .next c') :
    ∃ n, steps n (enc k c) = some (enc k c') ∧ (1 ≤ n ∨ rho c' < rho c) := by
  obtain ⟨z, a, b, m, o, q⟩ := c
  cases z with
  | L =>
    cases b with
    | nil =>
      simp only [astep] at h
      cases e : find rulesR q m a with
      | none => rw [e] at h; cases h
      | some p =>
        obtain ⟨r, t⟩ := p
        rw [e] at h
        simp only [Res.next.injEq] at h
        subst h
        obtain ⟨hm, rfl, rfl, rfl⟩ := find_spec _ _ _ _ _ _ e
        refine ⟨k * r.s, ?_, Or.inr ?_⟩
        · have := cross_r trans (rulesR_ok r hm) k (app t blank) (app o blank)
          simpa only [enc, app_nil, app_app] using this
        · simp [rho, rulesR_u r hm]
    | cons x b' =>
      simp only [astep] at h
      refine ⟨1, ?_, Or.inl (Nat.le_refl 1)⟩
      cases e : trans q x with
      | none => rw [e] at h; cases h
      | some t =>
        obtain ⟨w, d, q'⟩ := t
        rw [e] at h
        cases d with
        | R =>
          simp only [Res.next.injEq] at h
          subst h
          simp only [TM.steps, TM.step, enc, app_cons, cons_zero, e, tail_cons]
        | L =>
          simp only [Res.next.injEq] at h
          subst h
          simp only [TM.steps, TM.step, enc, app_cons, cons_zero, e, tail_cons, app_tail, app_head]
  | R =>
    cases a with
    | nil =>
      simp only [astep] at h
      cases e : find rulesL q m b with
      | none =>
        rw [e] at h
        exact ⟨1, plainR_sound k h, Or.inl (Nat.le_refl 1)⟩
      | some p =>
        obtain ⟨r, t⟩ := p
        rw [e] at h
        simp only [Res.next.injEq] at h
        subst h
        obtain ⟨hm, rfl, rfl, rfl⟩ := find_spec _ _ _ _ _ _ e
        refine ⟨k * r.s, ?_, Or.inr ?_⟩
        · have := cross_l trans (rulesL_ok r hm) k (app o blank) (app t blank)
          simpa only [enc, app_nil, app_app] using this
        · simp [rho, rulesL_u r hm]
    | cons x a' =>
      simp only [astep] at h
      exact ⟨1, plainR_sound k h, Or.inl (Nat.le_refl 1)⟩

/-- Splitting a run: after `a` steps the rest of a longer run continues from where those `a` steps end. -/
theorem steps_split : ∀ (a b : Nat) (c d : Config), TM.steps trans a c = some d →
    TM.steps trans (a + b) c = TM.steps trans b d := by
  intro a
  induction a with
  | zero => intro b c d h; simp only [TM.steps, Option.some.injEq] at h; subst h; simp
  | succ a ih =>
    intro b c d h
    cases hs : TM.step trans c with
    | none => simp [TM.steps, hs] at h
    | some c' =>
      rw [TM.steps_succ_of_step trans a hs] at h
      rw [show a + 1 + b = (a + b) + 1 by omega, TM.steps_succ_of_step trans (a + b) hs]
      exact ih b c' d h

/-- The machine halts after exactly `H` steps from `c`. -/
def HaltsAt (H : Nat) (c : Config) : Prop := ∃ c', steps H c = some c' ∧ step c' = none

/-- A run of `n` steps from a configuration that halts after `H` steps is no longer than `H`, and what remains
halts after `H - n` steps. -/
theorem haltsAt_after {H n : Nat} {c d : Config} (hH : HaltsAt H c) (hn : steps n c = some d) :
    n ≤ H ∧ HaltsAt (H - n) d := by
  obtain ⟨c', h1, h2⟩ := hH
  change TM.steps trans n c = some d at hn
  change TM.steps trans H c = some c' at h1
  by_cases hle : n ≤ H
  · refine ⟨hle, c', ?_, h2⟩
    have := steps_split n (H - n) c d hn
    rw [show n + (H - n) = H by omega, h1] at this
    exact this.symm
  · exfalso
    have := TM.steps_halt trans h1 h2 (n - H - 1)
    rw [show H + (n - H - 1 + 1) = n by omega, hn] at this
    cases this

/-- **Enough fuel finishes the zone run**, from a reachable configuration whose machine configuration halts. -/
theorem arun_complete (hs : ZoneSafe) {c : Nat} {T : List Bool} (h1 : 1 ≤ c) (h3 : c ≤ 3) (k : Nat) :
    ∀ μ H (x : ACfg St), 3 * H + rho x ≤ μ → ZReach c T x → (decode x).isSome = false → HaltsAt H (enc k x) →
      ∃ f, arun trans rulesR rulesL (fun c => (decode c).isSome) f x ≠ .stuck := by
  intro μ
  induction μ with
  | zero =>
    intro H x hμ hx hd hh
    have hH : H = 0 := by omega
    subst hH
    have hns := hs c T h1 h3 x hx hd
    cases e : astep trans rulesR rulesL x with
    | stuck => exact absurd e hns
    | halt => exact ⟨1, by simp [arun, e]⟩
    | next y =>
      obtain ⟨n, hn, hp⟩ := astep_sound2 k e
      obtain ⟨hle, hy⟩ := haltsAt_after hh hn
      have : n = 0 := by omega
      subst this
      have : rho y < rho x := by omega
      omega
  | succ μ ih =>
    intro H x hμ hx hd hh
    have hns := hs c T h1 h3 x hx hd
    cases e : astep trans rulesR rulesL x with
    | stuck => exact absurd e hns
    | halt => exact ⟨1, by simp [arun, e]⟩
    | next y =>
      by_cases hsy : (decode y).isSome = true
      · exact ⟨1, by simp [arun, e, hsy]⟩
      · have hsy' : (decode y).isSome = false := by simpa using hsy
        obtain ⟨n, hn, hp⟩ := astep_sound2 k e
        obtain ⟨hle, hy⟩ := haltsAt_after hh hn
        have hry : rho y ≤ 2 := by
          unfold rho; split <;> split <;> omega
        have hμ' : 3 * (H - n) + rho y ≤ μ := by omega
        obtain ⟨f, hf⟩ := ih (H - n) y hμ' (ZReach.step hx hd e) hsy' hy
        refine ⟨f + 1, ?_⟩
        simp only [arun, e]
        simp only [hsy, Bool.false_eq_true, ↓reduceIte]
        exact hf

theorem decode_ini (c : Nat) (T : List Bool) : (decode (ini c T)).isSome = false := by
  simp [decode, ini]

/-- **Enough fuel finishes every round that the machine finishes**: if the machine halts from a round start, some
fuel makes the map answer. -/
theorem roundMapF_complete (hs : ZoneSafe) {x : Nat × List Bool} (hx : 7 ≤ x.1) {H : Nat}
    (hh : HaltsAt H (R0 x.1 x.2)) : ∃ f, roundMapF f x ≠ .stuck := by
  obtain ⟨s1, _, h1⟩ := to_end' x.2 (((x.1 - 1) / 3 - 2) + 2) ((x.1 - 1) % 3)
  have hn : ¬ x.1 < 7 := by omega
  rw [← decomp hn] at h1
  obtain ⟨_, hX⟩ := haltsAt_after hh h1
  rw [← ini_spec] at hX
  have hc1 : 1 ≤ (x.1 - 1) % 3 + 1 := by omega
  have hc3 : (x.1 - 1) % 3 + 1 ≤ 3 := by omega
  obtain ⟨f, hf⟩ := arun_complete hs hc1 hc3 _ _ (H - s1) _ (Nat.le_refl _) ZReach.ini (decode_ini _ _) hX
  refine ⟨f, ?_⟩
  unfold roundMapF
  simp only [hn, ↓reduceIte]
  cases e : arun trans rulesR rulesL (fun c => (decode c).isSome) f (ini ((x.1 - 1) % 3 + 1) x.2) with
  | stuck => exact absurd e hf
  | halt => intro h; cases h
  | next c' =>
    obtain ⟨hstop0, _⟩ := arun_sound rulesR_ok rulesL_ok 0 _ _ _ _ e
    have hstop : (decode c').isSome = true := hstop0
    cases ed : decode c' with
    | none => rw [ed] at hstop; cases hstop
    | some p => obtain ⟨N, T'⟩ := p; simp only [ed]; intro h; cases h

/-- From a round start with `n ≥ 7` that halts, some fuel makes the orbit of the map reach a halting round. -/
theorem iterF_halts (hs : ZoneSafe) : ∀ B H (x : Nat × List Bool), H ≤ B → 7 ≤ x.1 → HaltsAt H (R0 x.1 x.2) →
    ∃ f i, iterF f x i = .halt := by
  intro B
  induction B with
  | zero =>
    intro H x hB hx hh
    obtain ⟨f0, hf0⟩ := roundMapF_complete hs hx hh
    cases e : roundMapF f0 x with
    | stuck => exact absurd e hf0
    | halt => exact ⟨f0, 1, by simp [iterF, e]⟩
    | next y =>
      obtain ⟨s, hs0, hst⟩ := round_nextF e
      obtain ⟨hle, _⟩ := haltsAt_after hh hst
      omega
  | succ B ih =>
    intro H x hB hx hh
    obtain ⟨f0, hf0⟩ := roundMapF_complete hs hx hh
    cases e : roundMapF f0 x with
    | stuck => exact absurd e hf0
    | halt => exact ⟨f0, 1, by simp [iterF, e]⟩
    | next y =>
      obtain ⟨s, hs0, hst⟩ := round_nextF e
      obtain ⟨hle, hy⟩ := haltsAt_after hh hst
      obtain ⟨f1, i1, hi⟩ := ih (H - s) y (by omega) (by have := roundMapF_ge e; omega) hy
      refine ⟨max f0 f1, i1 + 1, ?_⟩
      rw [iterF_succ, roundMapF_mono e (by intro h; cases h) (Nat.le_max_left f0 f1)]
      exact iterF_mono y i1 f1 _ hi (by intro h; cases h) _ (Nat.le_max_right f0 f1)

/-- **The reduction, with only the safety of the zone simulator assumed**: the machine halts from blank tape iff,
with enough fuel, the orbit of the round map from `(11, [])` reaches a round the map answers with `halt`. -/
theorem halts_iff_safe (hs : ZoneSafe) : HaltsFromBlank ↔ ∃ f i, orbitF f i = .halt := by
  constructor
  · rintro ⟨m, c', h1, h2⟩
    obtain ⟨n, hn⟩ := blank_to_11
    obtain ⟨_, hh⟩ := haltsAt_after ⟨c', h1, h2⟩ hn
    exact iterF_halts hs _ _ (11, []) (Nat.le_refl _) (by decide) hh
  · rintro ⟨f, i, h⟩
    exact halts_of_orbitF f i h

end H176107
