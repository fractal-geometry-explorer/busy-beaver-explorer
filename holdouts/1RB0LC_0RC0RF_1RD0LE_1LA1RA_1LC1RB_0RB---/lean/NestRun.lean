import NestVisits

/-!
# 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---: many cycles at once, gate by gate

One cycle of the run gives the part behind the first gate a few visits, a marker, and more visits.  Such a list of
operations (`Op`) can be written down for any number of cycles.  A gate turns the list that it gets into the list for
the part behind it (`gateRun`), and the end of the tape works its list off, until the marker splits it into a new
gate and a new end (`endRun`).  So `nestRun` goes through the tape once, from the left to the right, and not once for
every cycle.  Between two markers all visits are one operation (`emit`), because words that are taken off or put on
in front of a part change nothing (`Vis.frame`).

The result is a lower bound for the steps: `200 q^2` for every marker at the end of the tape that makes `q` laps.
`far_sound`: if `nestRun` succeeds on the list of `N + 1` cycles, these cycles are made, in at least so many steps.
Kernel only; `NestFar.lean` evaluates it.
-/

namespace H104920

open TM

/-! ## Operations -/

/-- An operation on a right part: one visit with the marker in front, or `a` visits, then `k` words off, `t` visits,
and `u` words put on. -/
inductive Op
  | mark
  | block (a k t u : Nat)

def Op.Sem : Op → Tape → Tape → Nat → Prop
  | .mark, W, W', m => Vis m (Joint.mark.put W) W'
  | .block a k t u, W, W', m => ∃ Z Z' m₁ m₂, ZZ Z ∧ Viss a W (rep k w Z) m₁ ∧ Viss t Z Z' m₂ ∧
      W' = rep u w Z' ∧ m = m₁ + m₂

theorem Op.Sem.zz {o : Op} {W W' : Tape} {m : Nat} (h : o.Sem W W' m) : ZZ W' := by
  cases o with
  | mark => exact h.2.1
  | block a k t u =>
    obtain ⟨Z, Z', _, _, hz, _, h, rfl, _⟩ := h
    exact zz_words u (h.zz hz)

/-- A list of operations, the first one first. -/
def Run : List Op → Tape → Tape → Nat → Prop
  | [], W, W', m => W' = W ∧ m = 0
  | o :: os, W, W', m => ∃ V m₁ m₂, o.Sem W V m₁ ∧ Run os V W' m₂ ∧ m = m₁ + m₂

/-- A list of operations, the last one first. -/
def RunR : List Op → Tape → Tape → Nat → Prop
  | [], W, W', m => W' = W ∧ m = 0
  | o :: os, W, W', m => ∃ V m₁ m₂, RunR os W V m₁ ∧ o.Sem V W' m₂ ∧ m = m₁ + m₂

theorem RunR.zz {os : List Op} {W W' : Tape} {m : Nat} (h : RunR os W W' m) (hz : ZZ W) : ZZ W' := by
  cases os with
  | nil => exact h.1 ▸ hz
  | cons o os => obtain ⟨_, _, _, _, h, _⟩ := h; exact h.zz

theorem runR_append : ∀ (acc os : List Op) {W V W' : Tape} {m₁ m₂ : Nat}, RunR acc W V m₁ → Run os V W' m₂ →
    RunR (os.reverse ++ acc) W W' (m₁ + m₂)
  | _, [], _, _, _, _, _, h, ⟨h1, h2⟩ => by subst h1; subst h2; simpa using h
  | acc, o :: os, _, _, _, m₁, _, h, ⟨X, n₁, n₂, ho, h', e⟩ => by
    rw [List.reverse_cons, List.append_assoc, e, ← Nat.add_assoc]
    exact runR_append (o :: acc) os ⟨_, m₁, n₁, h, ho, rfl⟩ h'

theorem run_append : ∀ (a b : List Op) {W V W' : Tape} {m₁ m₂ : Nat}, Run a W V m₁ → Run b V W' m₂ →
    Run (a ++ b) W W' (m₁ + m₂)
  | [], _, _, _, _, _, _, ⟨h1, h2⟩, h => by subst h1; subst h2; simpa using h
  | _ :: a, b, _, _, _, _, m₂, ⟨X, n₁, n₂, ho, h, e⟩, h' =>
    ⟨X, n₁, n₂ + m₂, ho, run_append a b h h', by omega⟩

theorem run_of_reverse : ∀ (acc : List Op) {W W' : Tape} {m : Nat}, Run acc.reverse W W' m → RunR acc W W' m
  | acc, W, W', m, h => by
    have := runR_append [] acc.reverse ⟨rfl, rfl⟩ h
    simpa using this

/-- `a + b` and `a - b`; most of the numbers `b` here are 0, and then no large number is copied. -/
def add0 (a b : Nat) : Nat := if b = 0 then a else if a = 0 then b else a + b
def sub0 (a b : Nat) : Nat := if b = 0 then a else a - b

theorem add0_eq (a b : Nat) : add0 a b = a + b := by unfold add0; split <;> (try split) <;> omega
theorem sub0_eq (a b : Nat) : sub0 a b = a - b := by unfold sub0; split <;> omega

/-- Add a block to a list (last one first); two blocks in a row become one. -/
def emit (acc : List Op) (a k t u : Nat) : List Op :=
  match acc with
  | .block a₁ k₁ t₁ u₁ :: r =>
    if k₁ = 0 ∧ u₁ = 0 then .block (add0 (add0 a₁ t₁) a) k t u :: r
    else if k ≤ u₁ then .block a₁ k₁ (add0 (add0 t₁ a) t) (u₁ - k + u) :: r
    else .block a₁ (k₁ + (k - u₁)) (add0 (add0 t₁ a) t) u :: r
  | _ => .block a k t u :: acc

theorem emit_sound {acc : List Op} {a k t u : Nat} {W W' : Tape} {m : Nat} (h0 : ZZ W)
    (h : RunR (emit acc a k t u) W W' m) :
    ∃ V m₁ m₂, RunR acc W V m₁ ∧ (Op.block a k t u).Sem V W' m₂ ∧ m = m₁ + m₂ := by
  unfold emit at h
  simp only [add0_eq] at h
  split at h
  · next a₁ k₁ t₁ u₁ r =>
    split at h
    · next hc =>
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨V, n₁, n₂, hr, ⟨Z, Z', m₁, m₂, hz, h1, h2, h3, rfl⟩, rfl⟩ := h
      obtain ⟨X₂, p₁, p₂, h4, h5, rfl⟩ := h1.split
      obtain ⟨X₁, q₁, q₂, h6, h7, rfl⟩ := h4.split
      exact ⟨X₂, n₁ + (q₁ + q₂), p₂ + m₂, ⟨V, n₁, q₁ + q₂, hr, ⟨X₁, X₂, q₁, q₂, h6.zz (hr.zz h0), h6, h7, rfl, rfl⟩,
        rfl⟩, ⟨Z, Z', p₂, m₂, hz, h5, h2, h3, rfl⟩, by omega⟩
    · split at h
      · next hk =>
        obtain ⟨V, n₁, n₂, hr, ⟨Z, Z', m₁, m₂, hz, h1, h2, rfl, rfl⟩, rfl⟩ := h
        obtain ⟨Z₂, p₁, p₂, h3, h4, rfl⟩ := h2.split
        obtain ⟨Z₁, q₁, q₂, h5, h6, rfl⟩ := h3.split
        refine ⟨rep u₁ w Z₁, n₁ + (m₁ + q₁), q₂ + p₂, ⟨V, n₁, m₁ + q₁, hr, ⟨Z, Z₁, m₁, q₁, hz, h1, h5, rfl, rfl⟩, rfl⟩,
          ⟨rep (u₁ - k) w Z₂, rep (u₁ - k) w Z', q₂, p₂, zz_words _ (h3.zz hz), ?_, h4.frames _, ?_, rfl⟩, by omega⟩
        · rw [← rep_add, show k + (u₁ - k) = u₁ by omega]; exact h6.frames _
        · rw [← rep_add, Nat.add_comm u]
      · next hk =>
        obtain ⟨V, n₁, n₂, hr, ⟨Z, Z', m₁, m₂, hz, h1, h2, rfl, rfl⟩, rfl⟩ := h
        obtain ⟨Z₂, p₁, p₂, h3, h4, rfl⟩ := h2.split
        obtain ⟨Z₁, q₁, q₂, h5, h6, rfl⟩ := h3.split
        refine ⟨rep u₁ w (rep (k - u₁) w Z₁), n₁ + (m₁ + q₁), q₂ + p₂, ⟨V, n₁, m₁ + q₁, hr,
          ⟨rep (k - u₁) w Z, rep (k - u₁) w Z₁, m₁, q₁, zz_words _ hz, by rw [← rep_add]; exact h1, h5.frames _, rfl,
            rfl⟩, rfl⟩, ⟨Z₂, Z', q₂, p₂, h3.zz hz, ?_, h4, rfl, rfl⟩, by omega⟩
        rw [← rep_add, show u₁ + (k - u₁) = k by omega]; exact h6.frames _
  · obtain ⟨V, n₁, n₂, hr, h, e⟩ := h
    exact ⟨V, n₁, n₂, hr, h, e⟩

/-! ## A gate -/

/-- Visits one by one while something stands behind the gate: visits left, flag, joint, and the operations made. -/
def jointRun : Nat → Nat → Bool → Joint → List Op → Nat × Bool × Joint × List Op
  | 0, t, f, j, acc => (t, f, j, acc)
  | _ + 1, 0, f, j, acc => (0, f, j, acc)
  | _ + 1, t + 1, f, .none, acc => (t + 1, f, .none, acc)
  | e + 1, t + 1, true, j, acc => jointRun e t false j acc
  | e + 1, t + 1, false, .mark, acc => jointRun e t true .none (.mark :: acc)
  | e + 1, t + 1, false, .wait0, acc => jointRun e t false .wait1 (emit acc 0 1 0 0)
  | e + 1, t + 1, false, .wait1, acc => jointRun e t false .wait2 acc
  | e + 1, t + 1, false, .wait2, acc => jointRun e t true .mark (emit acc 1 0 0 0)

theorem jointRun_sound {n : Nat} (hn : 1 ≤ n) {Y₀ : Tape} (h0 : ZZ Y₀) : ∀ (e t : Nat) (f : Bool) (j : Joint)
    (acc : List Op) (t' : Nat) (f' : Bool) (j' : Joint) (acc' : List Op) (Y' : Tape) (m : Nat),
    jointRun e t f j acc = (t', f', j', acc') → RunR acc' Y₀ Y' m →
    ∃ Y m₁ m₂ s, RunR acc Y₀ Y m₁ ∧ t = s + t' ∧ Viss s (gT n f j Y) (gT n f' j' Y') m₂ ∧ m = m₁ + m₂ := by
  intro e
  have stop : ∀ (t : Nat) (f : Bool) (j : Joint) (acc : List Op) (t' : Nat) (f' : Bool) (j' : Joint) (acc' : List Op)
      (Y' : Tape) (m : Nat), (t, f, j, acc) = (t', f', j', acc') → RunR acc' Y₀ Y' m →
      ∃ Y m₁ m₂ s, RunR acc Y₀ Y m₁ ∧ t = s + t' ∧ Viss s (gT n f j Y) (gT n f' j' Y') m₂ ∧ m = m₁ + m₂ := by
    intro t f j acc t' f' j' acc' Y' m h hr
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨Y', m, 0, 0, hr, by omega, ⟨rfl, rfl⟩, by omega⟩
  induction e with
  | zero => exact stop
  | succ e ih =>
    intro t f j acc t' f' j' acc' Y' m h hr
    cases t with
    | zero => exact stop _ _ _ _ _ _ _ _ _ _ (by simpa [jointRun] using h) hr
    | succ t =>
      -- one visit, then the rest
      have go : ∀ (f₁ : Bool) (j₁ : Joint) (acc₁ : List Op), jointRun e t f₁ j₁ acc₁ = (t', f', j', acc') →
          (∀ Y₁ m₁, RunR acc₁ Y₀ Y₁ m₁ → ∃ Y p₁ p₂, RunR acc Y₀ Y p₁ ∧ Vis p₂ (gT n f j Y) (gT n f₁ j₁ Y₁) ∧
            m₁ = p₁ + p₂) →
          ∃ Y m₁ m₂ s, RunR acc Y₀ Y m₁ ∧ t + 1 = s + t' ∧ Viss s (gT n f j Y) (gT n f' j' Y') m₂ ∧ m = m₁ + m₂ := by
        intro f₁ j₁ acc₁ h₁ hv
        obtain ⟨Y₁, m₁, m₂, s, hr₁, hs, h₂, rfl⟩ := ih _ _ _ _ _ _ _ _ _ _ h₁ hr
        obtain ⟨Y, p₁, p₂, hr₂, hv, rfl⟩ := hv Y₁ m₁ hr₁
        exact ⟨Y, p₁, p₂ + m₂, s + 1, hr₂, by omega, ⟨_, p₂, m₂, hv, h₂, rfl⟩, by omega⟩
      cases j with
      | none => exact stop _ _ _ _ _ _ _ _ _ _ (by cases f <;> simpa [jointRun] using h) hr
      | mark =>
        cases f with
        | true => exact go _ _ _ (by simpa [jointRun] using h) fun Y₁ m₁ h => ⟨Y₁, m₁, 0, h, gate_clear hn _ (h.zz h0), rfl⟩
        | false =>
          refine go _ _ _ (by simpa [jointRun] using h) fun Y₁ m₁ h => ?_
          obtain ⟨V, p₁, p₂, h1, h2, e⟩ := h
          exact ⟨V, p₁, p₂, h1, gate_mark hn h2, e⟩
      | wait0 =>
        cases f with
        | true => exact go _ _ _ (by simpa [jointRun] using h) fun Y₁ m₁ h => ⟨Y₁, m₁, 0, h, gate_clear hn _ (h.zz h0), rfl⟩
        | false =>
          refine go _ _ _ (by simpa [jointRun] using h) fun Y₁ m₁ h => ?_
          obtain ⟨V, p₁, p₂, h1, ⟨Z, Z', _, _, _, ⟨h2, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl⟩ := emit_sound h0 h
          obtain rfl := h2
          exact ⟨_, _, 0, h1, gate_wait0 hn _, rfl⟩
      | wait1 =>
        cases f with
        | true => exact go _ _ _ (by simpa [jointRun] using h) fun Y₁ m₁ h => ⟨Y₁, m₁, 0, h, gate_clear hn _ (h.zz h0), rfl⟩
        | false => exact go _ _ _ (by simpa [jointRun] using h) fun Y₁ m₁ h => ⟨Y₁, m₁, 0, h, gate_wait1 hn _, rfl⟩
      | wait2 =>
        cases f with
        | true => exact go _ _ _ (by simpa [jointRun] using h) fun Y₁ m₁ h => ⟨Y₁, m₁, 0, h, gate_clear hn _ (h.zz h0), rfl⟩
        | false =>
          refine go _ _ _ (by simpa [jointRun] using h) fun Y₁ m₁ h => ?_
          obtain ⟨V, p₁, _, h1, ⟨Z, Z', _, _, _, ⟨_, p₂, _, h2, ⟨h3, rfl⟩, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl⟩ := emit_sound h0 h
          exact ⟨V, _, _, h1, gate_wait2 hn (Y' := Y₁) (by rw [rep_zero] at h3; rw [h3]; exact h2), rfl⟩

/-- Of `t` visits to a gate with nothing behind it, those that are handed on. -/
def handed (t : Nat) (f : Bool) : Nat := if f then t / 2 else (t + 1) / 2

theorem gate_bulk {n : Nat} (hn : 1 ≤ n) : ∀ (t : Nat) (f : Bool) {Y Y' : Tape} {m : Nat}, ZZ Y →
    Viss (handed t f) Y Y' m → Viss t (gT n f .none Y) (gT n (f ^^ (t % 2 == 1)) .none Y') m
  | 0, f, Y, Y', m, _, h => by
    obtain ⟨h1, h2⟩ : Viss 0 Y Y' m := by cases f <;> exact h
    subst h1; subst h2
    exact ⟨by simp, rfl⟩
  | t + 1, true, Y, Y', m, hz, h => by
    refine ⟨_, 0, m, gate_clear hn _ hz, ?_, by omega⟩
    have := gate_bulk hn t false hz (m := m) (Y' := Y') h
    have e : (true ^^ ((t + 1) % 2 == 1)) = (false ^^ (t % 2 == 1)) := by
      rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [Nat.add_mod, h]
    rw [e]; exact this
  | t + 1, false, Y, Y', m, hz, h => by
    rw [show handed (t + 1) false = t / 2 + 1 by simp [handed]; omega] at h
    obtain ⟨V, m₁, m₂, hv, h, rfl⟩ := h
    refine ⟨_, m₁, m₂, gate_pass hn hv, ?_, rfl⟩
    have := gate_bulk hn t true hv.2.1 (m := m₂) (Y' := Y') h
    have e : (false ^^ ((t + 1) % 2 == 1)) = (true ^^ (t % 2 == 1)) := by
      rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [Nat.add_mod, h]
    rw [e]; exact this

/-- A gate: words, flag, joint. -/
structure GState where
  n : Nat
  f : Bool
  j : Joint

def GState.tape (s : GState) (Y : Tape) : Tape := gT s.n s.f s.j Y

/-- One operation on a gate: the gate, and the operations for the part behind it (last one first). -/
def gateStep (o : Op) (s : GState) (acc : List Op) : Option (GState × List Op) :=
  match o with
  | .mark =>
    if s.j = .none ∧ 1 ≤ s.n then
      some (if (s.n % 2 = 1) = (s.f = true) then ⟨s.n + 1, true, .mark⟩ else ⟨s.n + 2, false, .wait0⟩,
        emit acc 0 1 (crossVisits s.n s.f) 0)
    else none
  | .block a k t u =>
    if k + 1 ≤ s.n then
      let v := add0 a t
      let c := if v ≤ 12 then v else 12
      let r := jointRun 12 c s.f s.j acc
      let l := sub0 v (c - r.1)
      if l = 0 then some (⟨add0 (sub0 s.n k) u, r.2.1, r.2.2.1⟩, r.2.2.2)
      else if r.2.2.1 = .none then
        some (⟨add0 (sub0 s.n k) u, r.2.1 ^^ (l % 2 == 1), .none⟩, emit r.2.2.2 (handed l r.2.1) 0 0 0)
      else none
    else none

/-- Visits to the shorter gate are a block on the longer one. -/
theorem block_of_viss {n a k t u : Nat} (hk : k + 1 ≤ n) {f f' : Bool} {j j' : Joint} {Y Y' : Tape} {m : Nat}
    (h : Viss (a + t) (gT (n - k) f j Y) (gT (n - k) f' j' Y') m) :
    (Op.block a k t u).Sem (gT n f j Y) (gT (n - k + u) f' j' Y') m := by
  obtain ⟨V, m₁, m₂, h1, h2, rfl⟩ := h.split
  refine ⟨V, _, m₁, m₂, h1.zz (gT_zz (by omega) _ _ _), ?_, h2, ?_, rfl⟩
  · have := h1.frames k
    rwa [gT_words, show k + (n - k) = n by omega] at this
  · rw [gT_words, Nat.add_comm]

theorem gateStep_sound {o : Op} {s s' : GState} {acc acc' : List Op} (h : gateStep o s acc = some (s', acc'))
    {Y₀ Y' : Tape} (h0 : ZZ Y₀) {m : Nat} (hr : RunR acc' Y₀ Y' m) :
    ∃ Y m₁ m₂, RunR acc Y₀ Y m₁ ∧ o.Sem (s.tape Y) (s'.tape Y') m₂ ∧ m = m₁ + m₂ := by
  obtain ⟨n, f, j⟩ := s
  cases o with
  | mark =>
    simp only [gateStep] at h
    split at h
    · next hc =>
      obtain ⟨rfl, hn⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨V, m₁, _, h1, ⟨Z, Z', _, m₂, hz, ⟨h2, rfl⟩, h3, rfl, rfl⟩, rfl⟩ := emit_sound h0 hr
      obtain rfl := h2
      refine ⟨_, m₁, m₂, h1, ?_, by omega⟩
      have := gate_cross hn f hz h3
      split <;> rename_i hc
      · rw [ite_eq_left hc] at this; exact this
      · rw [ite_eq_right hc] at this; exact this
    · cases h
  | block a k t u =>
    simp only [gateStep] at h
    split at h
    · next hk =>
      simp only [add0_eq, sub0_eq] at h
      have hj := jointRun_sound (n := n - k) (by omega) h0 12 (if a + t ≤ 12 then a + t else 12) f j acc
      generalize hc : (if a + t ≤ 12 then a + t else 12) = c at h hj
      generalize jointRun 12 c f j acc = r at h hj
      obtain ⟨t₁, f₁, j₁, acc₁⟩ := r
      have hct : c ≤ a + t := by split at hc <;> omega
      split at h
      · next hl =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨Y, m₁, m₂, s, h1, h2, h3, e⟩ := hj _ _ _ _ _ _ rfl hr
        obtain rfl : s = a + t := by omega
        exact ⟨Y, m₁, m₂, h1, block_of_viss hk h3, e⟩
      · split at h
        · next hn =>
          subst hn
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨V, p₁, _, h4, ⟨Z, Z', p₂, _, _, h5, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl⟩ := emit_sound h0 hr
          obtain ⟨Y, m₁, m₂, s, h1, h2, h3, rfl⟩ := hj _ _ _ _ _ _ rfl h4
          have h6 := gate_bulk (n := n - k) (by omega) _ f₁ (h4.zz h0) h5
          refine ⟨Y, m₁, _, h1, block_of_viss hk (m := m₂ + _) ?_, Nat.add_assoc _ _ _⟩
          have e : a + t = s + (a + t - (c - t₁)) := by omega
          have h7 := h3.append h6
          rw [← e] at h7
          exact h7
        · cases h
    · cases h

/-- A list of operations on a gate: the operations for the part behind it, last one first. -/
def gateRun : List Op → GState → List Op → Option (List Op)
  | [], _, acc => some acc
  | o :: os, s, acc =>
    match gateStep o s acc with
    | none => none
    | some (s, acc) => gateRun os s acc

theorem gateRun_sound : ∀ (os : List Op) {s : GState} {acc acc' : List Op}, gateRun os s acc = some acc' →
    ∀ {Y₀ Y' : Tape}, ZZ Y₀ → ∀ {m : Nat}, RunR acc' Y₀ Y' m →
    ∃ s' Y m₁ m₂, RunR acc Y₀ Y m₁ ∧ Run os (s.tape Y) (GState.tape s' Y') m₂ ∧ m = m₁ + m₂
  | [], s, _, _, h, _, Y', _, m, hr => by
    simp only [gateRun, Option.some.injEq] at h
    subst h
    exact ⟨s, Y', m, 0, hr, ⟨rfl, rfl⟩, rfl⟩
  | o :: os, s, acc, acc', h, _, Y', h0, m, hr => by
    simp only [gateRun] at h
    split at h
    · cases h
    · next s₁ acc₁ h₁ =>
      obtain ⟨s', Y, m₁, m₂, h2, h3, rfl⟩ := gateRun_sound os h h0 hr
      obtain ⟨Y₁, p₁, p₂, h4, h5, rfl⟩ := gateStep_sound h₁ h0 h2
      exact ⟨s', Y₁, p₁, p₂ + m₂, h4, ⟨_, p₂, m₂, h5, h3, rfl⟩, by omega⟩

/-! ## The end of the tape -/

/-- `t` visits to the end, one by one: words and tail. -/
def endIter : Nat → Nat × Nat → Nat × Nat
  | 0, e => e
  | t + 1, e => endIter t (e.1 + (endStep e.2).2, (endStep e.2).1)

theorem endIter_visits : ∀ (t : Nat) (e : Nat × Nat), 1 ≤ e.1 →
    1 ≤ (endIter t e).1 ∧ Viss t (eT e.1 e.2) (eT (endIter t e).1 (endIter t e).2) 0
  | 0, _, h => ⟨h, rfl, rfl⟩
  | t + 1, e, h => by
    obtain ⟨h1, h2⟩ := endIter_visits t (e.1 + (endStep e.2).2, (endStep e.2).1) (by simp only; omega)
    exact ⟨h1, _, 0, 0, end_visit h _, h2, rfl⟩

theorem endIter_add : ∀ (a b : Nat) (e : Nat × Nat), endIter (a + b) e = endIter b (endIter a e)
  | 0, b, e => by rw [Nat.zero_add]; rfl
  | a + 1, b, e => by rw [show a + 1 + b = a + b + 1 by omega]; exact endIter_add a b _

theorem endIter_seven : ∀ (q n i : Nat), i < 7 → endIter (7 * q) (n, i) = (n + 2 * q, i)
  | 0, _, _, _ => rfl
  | q + 1, n, i, h => by
    rw [show 7 * (q + 1) = 7 + 7 * q by omega, endIter_add]
    have : endIter 7 (n, i) = (n + 2, i) := by
      match i, h with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp [endIter, endStep]
    rw [this, endIter_seven q _ _ h, show n + 2 + 2 * q = n + 2 * (q + 1) by omega]

/-- `t` visits to the end, seven at a time. -/
def endVisits (t : Nat) (e : Nat × Nat) : Nat × Nat :=
  if e.2 < 7 then endIter (t % 7) (e.1 + 2 * (t / 7), e.2)
  else if t < 4 then endIter t e
  else
    let e' := endIter 4 e
    if e'.2 < 7 then endIter ((t - 4) % 7) (e'.1 + 2 * ((t - 4) / 7), e'.2) else endIter (t - 4) e'

theorem endVisits_eq (t : Nat) (e : Nat × Nat) : endVisits t e = endIter t e := by
  have key : ∀ (t n i : Nat), i < 7 → endIter (t % 7) (n + 2 * (t / 7), i) = endIter t (n, i) := fun t n i h => by
    rw [← endIter_seven _ _ _ h, ← endIter_add, Nat.div_add_mod]
  unfold endVisits
  split
  · next h => exact key t e.1 e.2 h
  · split
    · rfl
    · have e4 : endIter t e = endIter (t - 4) (endIter 4 e) := by
        rw [← endIter_add, show 4 + (t - 4) = t by omega]
      rw [e4]
      dsimp only
      split
      · next h => exact key (t - 4) _ _ h
      · rfl

/-- How a list of operations on the end of the tape ends: worked off, or cut short by a marker that leaves a gate of
`g` words (flag 1) and behind it a new end of one word; with the bound so far. -/
inductive ERes
  | done (b : Nat)
  | split (g : Nat) (os : List Op) (b : Nat)

def endRun : List Op → Nat → Nat → Nat → Option ERes
  | [], _, _, b => some (.done b)
  | .mark :: os, n, i, b =>
    if i < 7 ∧ endNeed i + 1 ≤ n then
      let k := n - endNeed i
      let q := k / 5
      let a := 7 - i + 7 * q
      let b := b + 200 * (q * q)
      match k % 5 with
      | 0 => endRun os (a + 2) 4 b
      | 1 => endRun os (a + 4) 1 b
      | 2 => some (.split (a + 4) os b)
      | 3 => endRun os (a + 6) 3 b
      | _ => endRun os (a + 6) 7 b
    else none
  | .block a k t u :: os, n, i, b =>
    let e := endVisits a (n, i)
    if k + 1 ≤ e.1 then
      let e' := endVisits t (e.1 - k, e.2)
      endRun os (e'.1 + u) e'.2 b
    else none

/-- What a result of `endRun` means: if a new end is left, any run of the remaining operations on what the marker
left goes on. -/
def ERes.Good (os : List Op) (n i b : Nat) : ERes → Prop
  | .done b' => ∃ W' m, Run os (eT n i) W' m ∧ b' = b + m
  | .split g os' b' => ∀ W' m', Run os' (gT g true .none (eT 1 0)) W' m' → ∃ m, Run os (eT n i) W' m ∧ b' + m' = b + m

theorem ERes.Good.cons {o : Op} {os : List Op} {n i n' i' b m : Nat} {r : ERes}
    (h : o.Sem (eT n i) (eT n' i') m) (hr : r.Good os n' i' (b + m)) : r.Good (o :: os) n i b := by
  cases r with
  | done b' =>
    obtain ⟨W', m', h', e⟩ := hr
    exact ⟨W', m + m', ⟨_, m, m', h, h', rfl⟩, by omega⟩
  | split g os' b' =>
    intro W' m' h'
    obtain ⟨m₁, h1, e⟩ := hr W' m' h'
    exact ⟨m + m₁, ⟨_, m, m₁, h, h1, rfl⟩, by omega⟩

theorem endRun_sound : ∀ (os : List Op) (n i b : Nat) (r : ERes), 1 ≤ n → endRun os n i b = some r → r.Good os n i b
  | [], n, i, b, r, _, h => by
    simp only [endRun, Option.some.injEq] at h
    subst h
    exact ⟨_, 0, ⟨rfl, rfl⟩, rfl⟩
  | .mark :: os, n, i, b, r, hn, h => by
    simp only [endRun] at h
    split at h
    · next hc =>
      have hx := end_cross (n := n) (k := n - endNeed i) hc.1 (by omega) (by omega)
      generalize n - endNeed i = k at h hx
      generalize 7 - i + 7 * (k / 5) = a at h hx
      have hlt := Nat.mod_lt k (show 5 > 0 by omega)
      generalize k % 5 = l at h hx hlt
      match l, hlt with
      | 0, _ => exact .cons (o := .mark) (n' := a + 2) (i' := 4) hx (endRun_sound os _ _ _ r (by omega) h)
      | 1, _ => exact .cons (o := .mark) (n' := a + 4) (i' := 1) hx (endRun_sound os _ _ _ r (by omega) h)
      | 2, _ =>
        simp only [Option.some.injEq] at h
        subst h
        exact fun W' m' h' => ⟨_, ⟨_, _, m', hx, h', rfl⟩, by omega⟩
      | 3, _ => exact .cons (o := .mark) (n' := a + 6) (i' := 3) hx (endRun_sound os _ _ _ r (by omega) h)
      | 4, _ => exact .cons (o := .mark) (n' := a + 6) (i' := 7) hx (endRun_sound os _ _ _ r (by omega) h)
    · cases h
  | .block a k t u :: os, n, i, b, r, hn, h => by
    simp only [endRun, endVisits_eq] at h
    split at h
    · next hk =>
      obtain ⟨h1, h2⟩ := endIter_visits a (n, i) hn
      generalize endIter a (n, i) = e at h h1 h2 hk
      obtain ⟨h3, h4⟩ := endIter_visits t (e.1 - k, e.2) (by simp only; omega)
      generalize endIter t (e.1 - k, e.2) = e' at h h3 h4
      refine .cons (m := 0) ?_ (endRun_sound os _ _ _ r (by omega) h)
      refine ⟨_, _, 0, 0, eT_zz (by simp only; omega) _, ?_, h4, ?_, rfl⟩
      · have : rep k w (eT (e.1 - k) e.2) = eT e.1 e.2 := by
          rw [eT, ← rep_add, show k + (e.1 - k) = e.1 by omega, eT]
        simp only [this]; exact h2
      · rw [eT, eT, ← rep_add, Nat.add_comm]
    · cases h

/-- A list of operations on the end of the tape, through all the gates that come up: the lower bound. -/
def nestRun : Nat → List Op → Nat → Nat → Nat → Option Nat
  | 0, _, _, _, _ => none
  | e + 1, os, n, i, b =>
    match endRun os n i b with
    | none => none
    | some (.done b) => some b
    | some (.split g os b) =>
      match gateRun os ⟨g, true, .none⟩ [] with
      | none => none
      | some acc => nestRun e acc.reverse 1 0 b

theorem nestRun_sound : ∀ (e : Nat) (os : List Op) (n i b b' : Nat), 1 ≤ n → nestRun e os n i b = some b' →
    ∃ W' m, Run os (eT n i) W' m ∧ b' = b + m
  | 0, _, _, _, _, _, _, h => by simp [nestRun] at h
  | e + 1, os, n, i, b, b', hn, h => by
    simp only [nestRun] at h
    split at h
    · cases h
    · next b₁ h₁ =>
      simp only [Option.some.injEq] at h
      subst h
      exact endRun_sound os n i b _ hn h₁
    · next g os₁ b₁ h₁ =>
      have hs := endRun_sound os n i b _ hn h₁
      split at h
      · cases h
      · next acc h₂ =>
        obtain ⟨W', m, h3, rfl⟩ := nestRun_sound e _ _ _ _ _ (by omega) h
        obtain ⟨s', Y, m₁, m₂, ⟨h4, h5⟩, h6, rfl⟩ := gateRun_sound os₁ h₂ (eT_zz (by omega) 0) (run_of_reverse _ h3)
        subst h4; subst h5
        obtain ⟨m', h7, e⟩ := hs _ _ h6
        exact ⟨_, m', h7, by omega⟩

/-! ## The cycles -/

/-- The operations of `k` more cycles, from the marker's visit on. -/
def moreCycles : Nat → List Op → List Op
  | 0, acc => acc
  | k + 1, acc => moreCycles k (.block 45 1 318 0 :: .mark :: acc)

/-- The operations of `k + 1` cycles on the part behind the first gate. -/
def cycles (k : Nat) : List Op := .block 0 1 318 0 :: .mark :: moreCycles k [.block 45 0 0 0]

theorem one_cycle {Z Z' V Y' : Tape} {m₁ m₂ m₃ : Nat} (h1 : Viss 318 Z Z' m₁)
    (h2 : Vis m₂ (Joint.mark.put Z') V) (h3 : Viss 45 V Y' m₃) :
    ∃ n, m₁ + m₂ + m₃ ≤ n ∧ steps n (startOf (app w Z)) = some (startOf Y') := by
  obtain ⟨Z₁, p₁, p₂, hv, h, rfl⟩ := h1
  obtain ⟨n, hn, hs⟩ := cycle_ge hv.2.1 ⟨_, rfl⟩ hv.frame h ⟨_, m₂, m₃, h2, h3, rfl⟩
  exact ⟨n, by omega, hs⟩

/-- The operations from a marker's visit on: 45 visits end the cycle, and the next cycles follow. -/
def Tail (os : List Op) : Prop := ∀ V Y' m, Run os V Y' m →
  ∃ Y m₁ m₂, Viss 45 V Y m₁ ∧ (∃ n, m₂ ≤ n ∧ steps n (startOf Y) = some (startOf Y')) ∧ m = m₁ + m₂

theorem tail_more : ∀ (k : Nat) {acc : List Op}, Tail acc → Tail (moreCycles k acc)
  | 0, _, h => h
  | k + 1, acc, h => by
    refine tail_more k fun V Y' m hr => ?_
    obtain ⟨_, _, _, ⟨Z, Z', m₁, m₂, hz, h1, h2, rfl, rfl⟩, ⟨V', m₃, m₄, h3, h4, rfl⟩, rfl⟩ := hr
    obtain ⟨Y, p₁, p₂, h5, ⟨n, hn, h6⟩, rfl⟩ := h V' Y' m₄ h4
    obtain ⟨n', hn', h7⟩ := one_cycle h2 h3 h5
    exact ⟨_, m₁, m₂ + m₃ + p₁ + p₂, h1, ⟨n' + n, by omega, steps_seq trans h7 h6⟩, by omega⟩

theorem cycles_sound (k : Nat) {Y Y' : Tape} {m : Nat} (h : Run (cycles k) Y Y' m) :
    ∃ n, m ≤ n ∧ steps n (startOf Y) = some (startOf Y') := by
  have ht : Tail (moreCycles k [.block 45 0 0 0]) := by
    refine tail_more k fun V Y' m hr => ?_
    obtain ⟨_, _, _, ⟨Z, Z', m₁, _, hz, h1, ⟨rfl, rfl⟩, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := hr
    exact ⟨_, _, 0, h1, ⟨0, by omega, rfl⟩, by omega⟩
  obtain ⟨_, _, _, ⟨Z, Z', _, m₂, hz, ⟨h1, rfl⟩, h2, rfl, rfl⟩, ⟨V', m₃, m₄, h3, h4, rfl⟩, rfl⟩ := h
  obtain rfl := h1
  obtain ⟨Y, p₁, p₂, h5, ⟨n, hn, h6⟩, rfl⟩ := ht V' Y' m₄ h4
  obtain ⟨n', hn', h7⟩ := one_cycle h2 h3 h5
  exact ⟨n' + n, by omega, steps_seq trans h7 h6⟩

/-- `k + 1` cycles from a start form with the end `eT n i` behind the first gate. -/
theorem far_sound {e k n i b : Nat} (hn : 1 ≤ n) (h : nestRun e (cycles k) n i 0 = some b) :
    ∃ m c, b ≤ m ∧ steps m (startOf (eT n i)) = some c := by
  obtain ⟨W', m, h1, rfl⟩ := nestRun_sound _ _ _ _ _ _ hn h
  obtain ⟨m', hm, h2⟩ := cycles_sound k h1
  exact ⟨m', _, by omega, h2⟩

end H104920
