import Machine

/-!
# When 1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB halts: an exact condition at the left end

`halts_iff`: the machine halts from blank tape if and only if its run reaches a configuration `0^inf F> 1 x` for which the word `0 x`
is `Dead`: it is made of blocks `0 1` and `0 0 1` and then three 0s.  In words: a halt starts with a visit to the left end, when
the whole tape up to three 0s in a row is made of pairs `1 0` and single extra 0s.

The reason is a small invariant.  Left of the head two 0s in a row occur only where everything further left is blank (`NoGap`),
because the machine writes a 0 while moving right only behind a 1.  A halt needs the turn `0 0 F> 1`, so this turn is at the left end.
-/

namespace H39952

open TM

/-- The right side, read from the head in state E, runs into the halt: blocks `0 1` and `0 0 1`, then `0 0 0`. -/
inductive Dead : Tape → Prop
  | stop {y : Tape} : y 0 = false → y 1 = false → y 2 = false → Dead y
  | pair {y : Tape} : y 0 = false → y 1 = true → Dead (tail (tail y)) → Dead y
  | gap {y : Tape} : y 0 = false → y 1 = false → y 2 = true → Dead (tail (tail (tail y))) → Dead y

theorem Dead.zero {y : Tape} (h : Dead y) : y 0 = false := by cases h <;> assumption

/-- Two 0s in a row occur only where all further cells are 0. -/
def NoGap (l : Tape) : Prop := ∀ i, l i = false → l (i + 1) = false → ∀ j, i ≤ j → l j = false

theorem NoGap.tail {l : Tape} (h : NoGap l) : NoGap (tail l) := fun i h0 h1 j hj =>
  h (i + 1) h0 h1 (j + 1) (by omega)

theorem NoGap.cons {l : Tape} {w : Bool} (h : NoGap l) (hw : w = true ∨ l 0 = true) : NoGap (cons w l) := by
  intro i h0 h1 j hj
  cases i with
  | zero =>
    rcases hw with hw | hw
    · subst hw; cases h0
    · have h1' : l 0 = false := h1
      rw [hw] at h1'; cases h1'
  | succ i =>
    cases j with
    | zero => omega
    | succ j => exact h i h0 h1 j (by omega)

theorem NoGap.blank {l : Tape} (h : NoGap l) (h0 : l 0 = false) (h1 : l 1 = false) : l = blank :=
  funext fun j => h 0 h0 h1 j (Nat.zero_le j)

/-- The turn that leads to a halt: `0^inf F> 1 x` with `0 x` dead. -/
def Turn (c : Config) : Prop := c.st = .F ∧ c.l = blank ∧ c.r 0 = true ∧ Dead (cons false (tail c.r))

/-- What holds in each state as long as no such turn has happened. -/
def Safe (c : Config) : Prop :=
  match c.st with
  | .A => c.l 0 = true ∨ c.r 0 = false
  | .B => c.r 0 = true ∨ c.l 0 = true ∨ ¬ Dead (tail c.r)
  | .C => (c.r 1 = true ∧ (c.r 0 = true ∨ ¬ Dead (tail (tail c.r)))) ∨ (c.l 0 = false ∧ ¬ Dead (cons false c.r))
  | .D => c.r 0 = true ∧ ¬ Dead (tail c.r)
  | .E => c.l 0 = true ∧ ¬ Dead c.r
  | .F => c.r 0 = true → c.l 0 = true ∨ c.l 1 = true ∨ ¬ Dead (cons false (tail c.r))

theorem not_dead_of_one {y : Tape} (h : y 0 = true) : ¬ Dead y := fun d => by
  rw [d.zero] at h; cases h

theorem eta (y : Tape) : cons (y 0) (tail y) = y := by funext n; cases n <;> rfl

theorem safe_step {c : Config} (hg : NoGap c.l) (hs : Safe c) :
    ∃ c', step c = some c' ∧ NoGap c'.l ∧ (Safe c' ∨ Turn c') := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases h : r 0 <;> simp only [Safe, h] at hs
  · exact ⟨⟨cons true l, tail r, .B⟩, by simp [step, TM.step, trans, h], hg.cons (.inl rfl), .inl (.inr (.inl rfl))⟩
  · have hl : l 0 = true := by simpa using hs
    refine ⟨⟨cons false l, tail r, .F⟩, by simp [step, TM.step, trans, h], hg.cons (.inr hl), .inl ?_⟩
    exact fun _ => .inr (.inl hl)
  · refine ⟨⟨tail l, cons (l 0) (cons true (tail r)), .C⟩, by simp [step, TM.step, trans, h], hg.tail, .inl (.inl ⟨rfl, ?_⟩)⟩
    simpa using hs
  · refine ⟨⟨tail l, cons (l 0) (cons true (tail r)), .F⟩, by simp [step, TM.step, trans, h], hg.tail, ?_⟩
    by_cases h1 : l 1 = true
    · exact .inl fun _ => .inl h1
    by_cases h2 : l 2 = true
    · exact .inl fun _ => .inr (.inl h2)
    by_cases h3 : l 0 = true ∧ Dead (cons false (cons true (tail r)))
    · refine .inr ⟨rfl, hg.tail.blank ?_ ?_, h3.1, h3.2⟩
      · show l 1 = false
        simpa using h1
      · show l 2 = false
        simpa using h2
    · exact .inl fun h0 => .inr (.inr fun d => h3 ⟨h0, d⟩)
  · refine ⟨⟨cons true l, tail r, .D⟩, by simp [step, TM.step, trans, h], hg.cons (.inl rfl), .inl ?_⟩
    rcases hs with ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact ⟨h1, by simpa using h2⟩
    · cases h1 : r 1 with
      | false => exact absurd (Dead.stop rfl h h1) h2
      | true => exact ⟨h1, fun d => h2 (Dead.gap rfl h h1 d)⟩
  · refine ⟨⟨tail l, cons (l 0) (cons true (tail r)), .C⟩, by simp [step, TM.step, trans, h], hg.tail, .inl (.inl ⟨rfl, ?_⟩)⟩
    rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact .inr (not_dead_of_one h1)
    · exact .inr fun d => h2 (Dead.pair rfl h d)
  · exact absurd hs.1 (by simp)
  · exact ⟨⟨cons true l, tail r, .E⟩, by simp [step, TM.step, trans, h], hg.cons (.inl rfl), .inl ⟨rfl, hs.2⟩⟩
  · refine ⟨⟨cons false l, tail r, .C⟩, by simp [step, TM.step, trans, h], hg.cons (.inr hs.1), .inl (.inr ⟨rfl, ?_⟩)⟩
    have e : cons false (tail r) = r := by rw [← h]; exact eta r
    show ¬ Dead (cons false (tail r))
    rw [e]; exact hs.2
  · exact ⟨⟨cons true l, tail r, .F⟩, by simp [step, TM.step, trans, h], hg.cons (.inl rfl), .inl fun _ => .inl rfl⟩
  · exact ⟨⟨cons true l, tail r, .A⟩, by simp [step, TM.step, trans, h], hg.cons (.inl rfl), .inl (.inl rfl)⟩
  · refine ⟨⟨tail l, cons (l 0) (cons false (tail r)), .B⟩, by simp [step, TM.step, trans, h], hg.tail, .inl ?_⟩
    show l 0 = true ∨ l 1 = true ∨ ¬ Dead (cons false (tail r))
    simpa using hs

/-- From a safe configuration a halt passes through the turn at the left end. -/
theorem turn_of_halts {n : Nat} : ∀ {c c' : Config}, NoGap c.l → Safe c → steps n c = some c' → step c' = none →
    ∃ m d, steps m c = some d ∧ Turn d := by
  induction n with
  | zero =>
    intro c c' hg hs h h'
    cases h
    obtain ⟨d, hd, _⟩ := safe_step hg hs
    rw [h'] at hd; cases hd
  | succ n ih =>
    intro c c' hg hs h h'
    obtain ⟨d, hd, hg', hd'⟩ := safe_step hg hs
    rcases hd' with hd' | hd'
    · rw [steps, TM.steps_succ_of_step trans n hd] at h
      obtain ⟨m, e, he, ht⟩ := ih hg' hd' h h'
      exact ⟨m + 1, e, by rw [steps, TM.steps_succ_of_step trans m hd]; exact he, ht⟩
    · exact ⟨1, d, by rw [steps, TM.steps_succ_of_step trans 0 hd]; rfl, hd'⟩

theorem halts_of_steps {n : Nat} {c d : Config} (h : steps n c = some d) (hd : TM.Halts trans d) : TM.Halts trans c := by
  obtain ⟨m, e, h1, h2⟩ := hd
  exact ⟨n + m, e, steps_seq trans h h1, h2⟩

theorem eta3 (y : Tape) : y = cons (y 0) (cons (y 1) (cons (y 2) (tail (tail (tail y))))) := by
  funext n; rcases n with _ | _ | _ | n <;> rfl

theorem eta2 (y : Tape) : y = cons (y 0) (cons (y 1) (tail (tail y))) := by
  funext n; rcases n with _ | _ | n <;> rfl

/-- State E in front of a dead word halts, whatever is on the left. -/
theorem halts_of_dead {y : Tape} (h : Dead y) : ∀ l : Tape, TM.Halts trans ⟨l, y, .E⟩ := by
  induction h with
  | @stop y h0 h1 h2 =>
    intro l
    rw [eta3 y, h0, h1, h2]
    exact ⟨2, _, rfl, rfl⟩
  | @pair y h0 h1 _ ih =>
    intro l
    rw [eta2 y, h0, h1]
    exact halts_of_steps (n := 4) rfl (ih (cons true (cons true l)))
  | @gap y h0 h1 h2 _ ih =>
    intro l
    rw [eta3 y, h0, h1, h2]
    exact halts_of_steps (n := 3) rfl (ih (cons true (cons true (cons false l))))

theorem halts_of_turn {c : Config} (h : Turn c) : TM.Halts trans c := by
  obtain ⟨l, r, s⟩ := c
  obtain ⟨hs, hl, h0, hd⟩ := h
  simp only at hs hl h0 hd
  subst hs; subst hl
  rw [← eta r, h0]
  exact halts_of_steps (n := 4) rfl (halts_of_dead hd _)

/-- The condition for any start that is safe. -/
theorem halts_iff_of_safe {c : Config} (hg : NoGap c.l) (hs : Safe c) :
    TM.Halts trans c ↔ ∃ n d, steps n c = some d ∧ Turn d := by
  constructor
  · rintro ⟨n, d, h, h'⟩
    exact turn_of_halts hg hs h h'
  · rintro ⟨n, d, h, ht⟩
    exact halts_of_steps h (halts_of_turn ht)

/-- **The machine halts from blank tape exactly when its run makes the turn `0^inf F> 1 x` with `0 x` dead.** -/
theorem halts_iff : HaltsFromBlank ↔ ∃ n c, steps n init = some c ∧ Turn c :=
  halts_iff_of_safe (c := init) (fun _ _ _ _ _ => rfl) (.inr rfl)

/-- The same for the run of this table from blank tape in state F, which is the holdout
1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA with its states renamed. -/
theorem halts_iff_from_F : TM.Halts trans (TM.blankCfg .F) ↔ ∃ n c, steps n (TM.blankCfg .F) = some c ∧ Turn c :=
  halts_iff_of_safe (c := TM.blankCfg .F) (fun _ _ _ _ _ => rfl) (fun h => nomatch h)

end H39952
