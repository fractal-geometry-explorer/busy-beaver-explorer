import Family

/-!
# The counter-list map run fast: all visits between two events at once

Between two rebuilds the counters are a binary odometer: each counter is reached by half of the carries that reach its
right neighbour, and loses one at the other half.  So the effect of `T` visits is known without making them.

* `one p ps`: one carry that comes to the list `ps` from a counter that is odd (`p`) or even, when it takes something
  from a counter and leaves it positive; the number returned is what the counter on the right loses.
* `adv ps T p`: `T` such carries, in closed form: one pass over the counters that are reached at all.
* `adv_succ`: the closed form is `T` single carries.  `adv_orbit`: so it is `T` steps of the map `visit`.
* `lim`: how many visits may be made at once (a proposal, `adv` checks it).  `sim`: jump as far as `lim` says, make the
  next visit with `visit`, repeat.  `sim_sound`: the number it returns is a number of visits without a halt.
* `run_from`: so the machine makes at least that many steps.  `twin_run` and the three after it say this for the four
  machines of `FourRuns.lean` from blank tape; `LongTwin.lean` and its three neighbours evaluate them.

Written by hand; kernel only.
-/

namespace H16609

open TM

abbrev Pairs := List (Bool × Nat)

def odd (n : Nat) : Bool := n % 2 == 1

def one : Bool → Pairs → Option (Nat × Pairs)
  | _, [] => none
  | p, (s, c) :: r =>
    if p && !s then
      match one (odd c) r with
      | none => none
      | some (e, r') => if e < c then some (0, (false, c - e) :: r') else none
    else if s && !p then if 0 < c then some (1, (false, c) :: r) else none
    else if 1 < c then some (0, (false, c - 1) :: r) else none

def adv : Pairs → Nat → Bool → Option (Nat × Pairs)
  | [], T, _ => if T = 0 then some (0, []) else none
  | (s, c) :: r, T, p =>
    if T = 0 then some (0, (s, c) :: r) else
      let q := p && !s
      let b := if s && p then 1 else 0
      let T1 := if s then T - 1 else T
      let A := if q then (T1 + 1) / 2 else T1 / 2
      match adv r A (if q then odd (c - b) else !odd (c - b)) with
      | none => none
      | some (e, r') =>
        let c' := c - (b + (T1 - A) + e)
        if 0 < c' then some (if s && !p then 1 else 0, (false, c') :: r') else none

theorem adv_zero (ps : Pairs) (p : Bool) : adv ps 0 p = some (0, ps) := by cases ps <;> simp [adv]

theorem one_e : ∀ {ps : Pairs} {p : Bool} {e : Nat} {ps' : Pairs}, one p ps = some (e, ps') →
    e = 0 ∨ (e = 1 ∧ p = false)
  | [], _, _, _, h => by simp [one] at h
  | (s, c) :: r, p, e, ps', h => by
    unfold one at h
    split at h
    · split at h
      · cases h
      · split at h
        · simp at h; omega
        · cases h
    · split at h
      · rename_i h2
        split at h
        · simp at h h2; exact .inr ⟨h.1.symm, h2.2⟩
        · cases h
      · split at h
        · simp at h; omega
        · cases h

theorem odd_pred {c : Nat} (h : 0 < c) : odd (c - 1) = !odd c := by
  unfold odd
  rcases Nat.mod_two_eq_zero_or_one c with h1 | h1
  · rw [h1, show (c - 1) % 2 = 1 by omega]; rfl
  · rw [h1, show (c - 1) % 2 = 0 by omega]; rfl

/-- What `T` further carries do to a list whose first separator is 0. -/
theorem adv_false (c : Nat) (r : Pairs) (T : Nat) (p : Bool) (e : Nat) (r' : Pairs)
    (h : adv r (if p then (T + 1) / 2 else T / 2) (if p then odd c else !odd c) = some (e, r'))
    (hc : 0 < c - ((T - (if p then (T + 1) / 2 else T / 2)) + e)) :
    adv ((false, c) :: r) T p = some (0, (false, c - ((T - (if p then (T + 1) / 2 else T / 2)) + e)) :: r') := by
  by_cases hT : T = 0
  · subst hT
    rw [adv_zero]
    have : (if p then (0 + 1) / 2 else 0 / 2) = 0 := by cases p <;> rfl
    rw [this, adv_zero] at h
    cases h
    simp
  · cases p <;> simp_all [adv]

/-- **The closed form is made of single carries.** -/
theorem adv_succ : ∀ (ps : Pairs) (T : Nat) (p : Bool) (e : Nat) (ps' : Pairs), adv ps (T + 1) p = some (e, ps') →
    ∃ e1 ps1 e2, one p ps = some (e1, ps1) ∧ adv ps1 T (!p && e1 == 0) = some (e2, ps') ∧ e = e1 + e2
  | [], T, p, e, ps', h => by simp [adv] at h
  | (s, c) :: r, T, p, e, ps', h => by
    cases s <;> cases p <;>
      simp only [adv, Nat.add_one_ne_zero, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_zero, Nat.zero_add] at h
    all_goals
      split at h
      · cases h
      rename_i e' r' hr
      split at h
      rotate_left
      · cases h
      rename_i hc
      obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using h
      clear h
    · -- separator 0, even: the counter loses one
      have h2 : 1 < c := by omega
      have k := adv_false (c - 1) r T true e' r' (by simpa [odd_pred (show 0 < c by omega)] using hr)
        (by simp only [↓reduceIte]; omega)
      refine ⟨0, (false, c - 1) :: r, 0, by simp [one, h2], ?_, rfl⟩
      simp only [↓reduceIte] at k
      simpa [show c - 1 - (T - (T + 1) / 2 + e') = c - (T + 1 - (T + 1) / 2 + e') by omega] using k
    · -- separator 0, odd: the carry goes on
      rw [show (T + 1 + 1) / 2 = T / 2 + 1 by omega] at hr hc ⊢
      obtain ⟨e1, r1, e2, h1, h2, h3⟩ := adv_succ r (T / 2) (odd c) e' r' hr
      subst h3
      have h4 : e1 < c := by omega
      have k := adv_false (c - e1) r1 T false e2 r' (by
        rcases one_e h1 with rfl | ⟨rfl, h5⟩
        · simpa using h2
        · rw [odd_pred (by omega)]; simpa [h5] using h2) (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      refine ⟨0, (false, c - e1) :: r1, 0, by simp [one, h1, h4], ?_, rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at k
      simpa [show c - e1 - (T - T / 2 + e2) = c - (T + 1 - (T / 2 + 1) + (e1 + e2)) by omega] using k
    · -- separator 1, even: the counter on the right loses one
      have h2 : 0 < c := by omega
      have k := adv_false c r T false e' r' (by simpa using hr) (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      refine ⟨1, (false, c) :: r, 0, by simp [one, h2], ?_, rfl⟩
      simpa using k
    · -- separator 1, odd: the counter loses one
      have h2 : 1 < c := by omega
      have k := adv_false (c - 1) r T false e' r' (by simpa using hr)
        (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      refine ⟨0, (false, c - 1) :: r, 0, by simp [one, h2], ?_, rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at k
      simpa [show c - 1 - (T - T / 2 + e') = c - (1 + (T - T / 2) + e') by omega] using k

/-! ## One carry is one visit -/

theorem one_NF : ∀ {ps : Pairs} {p : Bool} {e : Nat} {ps' : Pairs}, one p ps = some (e, ps') → NF ps → NF ps'
  | [], _, _, _, h, _ => by simp [one] at h
  | (s, c) :: r, p, e, ps', h, hn => by
    unfold one at h
    split at h
    · split at h
      · cases h
      · rename_i h1
        split at h
        · cases h; exact ⟨fun _ h => by omega, one_NF h1 hn.2⟩
        · cases h
    · split at h
      · split at h
        · cases h; exact ⟨fun _ h => by omega, hn.2⟩
        · cases h
      · split at h
        · cases h; exact ⟨fun _ h => by omega, hn.2⟩
        · cases h

theorem red_NF : ∀ (ps : Pairs) (c : Nat), NF ps → red c ps = (c, ps)
  | [], _, _ => rfl
  | (s, d) :: ps, c, h => by
    unfold red
    rw [red_NF ps d h.2]
    cases s with
    | true => rfl
    | false =>
      cases d with
      | succ d => rfl
      | zero => obtain ⟨a, r, rfl⟩ := h.1 rfl rfl; rfl

/-- The list after a carry that takes `e` from the counter it came from. -/
def put (k : Nat) (bl : List Nat) (e : Nat) (ps : Pairs) : Out :=
  match bl with
  | [] => .go (k + 3 - e) ps
  | v :: bl' => .go (k + 3) (back bl' ++ (false, v - e) :: ps)

theorem put_zero (k : Nat) (bl : List Nat) (ps : Pairs) : put k bl 0 ps = .go (k + 3) (back bl ++ ps) := by
  cases bl with
  | nil => rfl
  | cons v bl => simp [put, back]

theorem carry_one : ∀ (ps : Pairs) (k : Nat) (bl : List Nat) (e : Nat) (ps' : Pairs),
    one (odd (bl.headD k)) ps = some (e, ps') → e < bl.headD k → carry k bl ps = put k bl e ps'
  | [], _, _, _, _, h, _ => by simp [one] at h
  | (s, c) :: r, k, bl, e, ps', h, he => by
    unfold one at h
    have lose_put : ∀ c, 0 < bl.headD k → lose k bl c r = put k bl 1 ((false, c) :: r) := by
      intro c hv
      cases bl with
      | nil => rfl
      | cons v bl => simp at hv; simp [lose, put, show ¬ v = 0 by omega]
    cases s with
    | false =>
      by_cases hv : bl.headD k % 2 = 1
      · simp only [show odd (bl.headD k) = true by unfold odd; rw [hv]; rfl, Bool.not_false,
          Bool.and_self, ↓reduceIte] at h
        split at h
        · cases h
        · rename_i e1 r1 h1
          split at h
          · rename_i h2
            obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using h
            unfold carry
            rw [ite_eq_left hv, carry_one r k (c :: bl) e1 r1 h1 h2, put_zero]
            simp [put]
          · cases h
      · have ev : odd (bl.headD k) = false := by
          unfold odd; rw [show bl.headD k % 2 = 0 by omega]; rfl
        simp only [ev, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i h2
          obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using h
          obtain ⟨c, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
          unfold carry
          rw [ite_eq_right hv, put_zero]
          rfl
        · cases h
    | true =>
      by_cases hv : bl.headD k % 2 = 1
      · simp only [show odd (bl.headD k) = true by unfold odd; rw [hv]; rfl, Bool.not_true,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i h2
          obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using h
          obtain ⟨c, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
          unfold carry
          rw [ite_eq_left hv, put_zero]
          rfl
        · cases h
      · have ev : odd (bl.headD k) = false := by
          unfold odd; rw [show bl.headD k % 2 = 0 by omega]; rfl
        simp only [ev, Bool.not_false, Bool.and_true, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i h2
          obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using h
          obtain ⟨c, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
          unfold carry
          rw [ite_eq_right hv]
          exact lose_put _ (by omega)
        · cases h

theorem visit_one {k : Nat} {ps ps' : Pairs} {e : Nat} (hk : 1 ≤ k) (hn : NF ps) (h : one (odd k) ps = some (e, ps')) :
    visit k ps = .go (k + 3 - e) ps' := by
  have he : e < k := by
    rcases one_e h with rfl | ⟨rfl, h2⟩
    · exact hk
    · simp [odd] at h2; omega
  unfold visit
  rw [carry_one ps k [] e ps' h he]
  show Out.go (red (k + 3 - e) ps').1 (red (k + 3 - e) ps').2 = _
  rw [red_NF ps' _ (one_NF h hn)]

theorem adv_le : ∀ {T : Nat} {ps : Pairs} {p : Bool} {e : Nat} {ps' : Pairs}, adv ps T p = some (e, ps') → e ≤ T
  | 0, ps, p, _, _, h => by rw [adv_zero] at h; cases h; exact Nat.le_refl 0
  | T + 1, ps, p, _, _, h => by
    obtain ⟨e1, ps1, e2, h1, h2, h3⟩ := adv_succ _ _ _ _ _ h
    have := adv_le h2
    have := one_e h1
    omega

/-- **The closed form is `T` visits.** -/
theorem adv_orbit : ∀ (T k : Nat) (ps : Pairs) (e : Nat) (ps' : Pairs), 1 ≤ k → NF ps →
    adv ps T (odd k) = some (e, ps') → orbit T (.go k ps) = .go (k + 3 * T - e) ps' ∧ NF ps' ∧ 1 ≤ k + 3 * T - e
  | 0, k, ps, e, ps', hk, hn, h => by rw [adv_zero] at h; cases h; exact ⟨rfl, hn, hk⟩
  | T + 1, k, ps, e, ps', hk, hn, h => by
    obtain ⟨e1, ps1, e2, h1, h2, rfl⟩ := adv_succ _ _ _ _ _ h
    have hp : (!odd k && e1 == 0) = odd (k + 3 - e1) := by
      unfold odd
      rcases one_e h1 with rfl | ⟨rfl, h5⟩
      · rcases Nat.mod_two_eq_zero_or_one k with h | h
        · rw [h, show (k + 3 - 0) % 2 = 1 by omega]; rfl
        · rw [h, show (k + 3 - 0) % 2 = 0 by omega]; rfl
      · simp [odd] at h5
        rw [show (k + 3 - 1) % 2 = 0 by omega]; simp
    rw [hp] at h2
    have h3 := one_e h1
    have h4 := adv_le h2
    obtain ⟨g1, g2, g3⟩ := adv_orbit T (k + 3 - e1) ps1 e2 ps' (by omega) (one_NF h1 hn) h2
    refine ⟨?_, g2, by omega⟩
    show orbit T (visit k ps) = _
    rw [visit_one hk hn h1, g1]
    congr 1
    omega

/-! ## The run -/

/-- A number of carries that `adv` can take at once. -/
def lim : Pairs → Bool → Nat
  | [], _ => 0
  | (s, c) :: r, p =>
    let q := p && !s
    let b := if s && p then 1 else 0
    let odd1 := if q then odd (c - b) else !odd (c - b)
    let N := lim r odd1
    let e := match r with
      | (true, _) :: _ => if odd1 then 0 else 1
      | _ => 0
    let D := c - b - e - 1
    if c ≤ b then 0 else
    let T := if c ≤ b + e then 0 else if q then min (2 * N) (2 * D + 1) else min (2 * N + 1) (2 * D)
    if s then T + 1 else T

/-- Jump, make one visit, repeat; `t` counts the visits.  0 if anything goes wrong. -/
def sim (goal : Nat) : Nat → Nat → Nat → Pairs → Nat
  | 0, t, _, _ => t
  | f + 1, t, k, ps =>
    if goal ≤ t then t else
      let T := lim ps (odd k)
      match adv ps T (odd k) with
      | none => t
      | some (e, ps') =>
        match visit (k + 3 * T - e) ps' with
        | .go k2 ps2 => sim goal f (t + T + 1) k2 ps2
        | _ => t + T

/-- The run after `n` visits is still going. -/
def Going (o : Out) (n : Nat) : Prop := ∃ k ps, orbit n o = .go k ps

theorem sim_sound (goal : Nat) : ∀ (f t k : Nat) (ps : Pairs) (o : Out), 1 ≤ k → NF ps → orbit t o = .go k ps →
    Going o (sim goal f t k ps)
  | 0, t, k, ps, o, _, _, h => ⟨k, ps, h⟩
  | f + 1, t, k, ps, o, hk, hn, h => by
    unfold sim
    split
    · exact ⟨k, ps, h⟩
    · simp only
      generalize lim ps (odd k) = T
      split
      · exact ⟨k, ps, h⟩
      · rename_i e ps' ha
        obtain ⟨g1, g2, g3⟩ := adv_orbit T k ps e ps' hk hn ha
        have h2 : orbit (t + T) o = .go (k + 3 * T - e) ps' := by rw [orbit_add, h, g1]
        split
        · rename_i k2 ps2 hv
          have hg := visit_ok _ g3 ps' g2
          rw [hv] at hg
          exact sim_sound goal f _ k2 ps2 o hg.1 hg.2.1 (by rw [orbit_add, h2]; exact hv)
        · exact ⟨_, _, h2⟩

/-- `n` visits of the map are at least `n` steps of the machine. -/
theorem steps_of_orbit : ∀ (n k : Nat) (ps : Pairs), 1 ≤ k → NF ps → Going (.go k ps) n →
    ∃ m c, n ≤ m ∧ TM.steps trans m (V k ps) = some c
  | 0, k, ps, _, _, _ => ⟨0, V k ps, Nat.le_refl 0, rfl⟩
  | n + 1, k, ps, hk, hn, ⟨k', ps', h⟩ => by
    have hg := visit_ok k hk ps hn
    have h' : orbit n (visit k ps) = .go k' ps' := h
    cases hv : visit k ps with
    | go k1 ps1 =>
      rw [hv] at hg h'
      obtain ⟨h1, h2, j, hj⟩ := hg
      obtain ⟨m, c, h3, h4⟩ := steps_of_orbit n k1 ps1 h1 h2 ⟨k', ps', h'⟩
      exact ⟨j + 1 + m, c, by omega, steps_seq trans hj h4⟩
    | halt => rw [hv, orbit_halt] at h'; cases h'
    | stuck => rw [hv] at hg; exact hg.elim

/-- **A bound from the run**: `n` steps from `(k, ps)` without a halt, if the simulator gets that far. -/
theorem run_from {n f k : Nat} {ps : Pairs} (hk : 1 ≤ k) (hn : NF ps) (h : n ≤ sim n f 0 k ps) :
    ∃ c, TM.steps trans n (V k ps) = some c := by
  obtain ⟨m, c, h1, h2⟩ := steps_of_orbit _ k ps hk hn (sim_sound n f 0 k ps (.go k ps) hk hn rfl)
  exact steps_le trans (a := n) (b := m - n) (by rw [show n + (m - n) = m by omega]; exact h2)

section
variable {Q₁ : Type} {δ₁ : Q₁ → Bool → Option (Bool × Dir × Q₁)}

/-- The same for a machine that moves in step with this one. -/
theorem steps_map (f : Config → Cfg Q₁) (h : ∀ c, TM.step δ₁ (f c) = (TM.step trans c).map f) :
    ∀ (n : Nat) (c d : Config), TM.steps trans n c = some d → TM.steps δ₁ n (f c) = some (f d)
  | 0, c, d, hs => by cases hs; rfl
  | n + 1, c, d, hs => by
    cases hc : TM.step trans c with
    | none => simp [TM.steps, hc] at hs
    | some c1 =>
      rw [steps_succ_of_step trans n hc] at hs
      rw [steps_succ_of_step δ₁ n (by rw [h c, hc]; rfl)]
      exact steps_map f h n c1 d hs

/-- `n` steps from blank tape, from a start of `m` steps and `n` steps after it. -/
theorem from_blank {q : Q₁} {m n : Nat} {c d : Cfg Q₁} (h1 : TM.steps δ₁ m (blankCfg q) = some c)
    (h2 : TM.steps δ₁ n c = some d) : ∃ e, TM.steps δ₁ n (blankCfg q) = some e :=
  steps_le δ₁ (a := n) (b := m) (by rw [Nat.add_comm]; exact steps_seq δ₁ h1 h2)

end

/-- 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD--- -/
theorem twin_run {n f : Nat} (h : n ≤ sim n f 0 2 [(false, 2)]) : ∃ c, TM.steps trans n (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := run_from (k := 2) (ps := [(false, 2)]) (by omega) ⟨fun _ h => (by cases h), trivial⟩ h
  exact from_blank twin_start hc

/-- 1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC--- -/
theorem solid_run {n f : Nat} (h : n ≤ sim n f 0 1 []) : ∃ c, TM.steps solid n (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := run_from (k := 1) (ps := []) (by omega) trivial h
  exact from_blank solid_start (steps_map _ (step_mirrorCfg trans solid toSolid solid_mirror) _ _ _ hc)

/-- 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA--- -/
theorem sweep_run {n f : Nat} (h : n ≤ sim n f 0 2 []) : ∃ c, TM.steps sweep n (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := run_from (k := 2) (ps := []) (by omega) trivial h
  exact from_blank sweep_start (steps_map _ (step_mirrorCfg trans sweep toSweep sweep_mirror) _ _ _ hc)

/-- 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB--- -/
theorem drain_run {n f : Nat} (h : n ≤ sim n f 0 4 []) : ∃ c, TM.steps drain n (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := run_from (k := 4) (ps := []) (by omega) trivial h
  exact from_blank drain_start (steps_map _ (step_renameCfg trans drain toDrain drain_rename) _ _ _ hc)

/-! ## Short runs, by the kernel alone -/

theorem twin_kernel : ∃ c, TM.steps trans (10 ^ 12) (blankCfg .A) = some c := twin_run (f := 1000) (by decide +kernel)
theorem solid_kernel : ∃ c, TM.steps solid (10 ^ 12) (blankCfg .A) = some c := solid_run (f := 1000) (by decide +kernel)
theorem sweep_kernel : ∃ c, TM.steps sweep (10 ^ 12) (blankCfg .A) = some c := sweep_run (f := 1000) (by decide +kernel)
theorem drain_kernel : ∃ c, TM.steps drain (10 ^ 12) (blankCfg .A) = some c := drain_run (f := 1000) (by decide +kernel)

end H16609
