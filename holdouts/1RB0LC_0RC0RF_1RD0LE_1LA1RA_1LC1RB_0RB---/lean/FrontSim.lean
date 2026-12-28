import NestRun

/-!
# 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---: the front of the tape run exactly, the part behind it unknown

`RoundD.lean` proves one round for every length of the front, as long as the first gate is long enough.  When that gate is
used up the front changes.  `Front.run` runs such a stretch with the front as a list of cells.  What stands behind the
front stays unknown: a visit to it is written down as an operation (`Op`), and the result is an unknown part again,
of which one word is known.  So one run gives the operations of the whole stretch, whatever stands behind.
-/

namespace H104920

open TM

/-- The front of the tape as lists: left of the head (nearest cell first), from the head on, the state, and the
operations that the part behind has got (last one first). -/
structure Front where
  l : List Bool
  r : List Bool
  q : St
  acc : List Op

/-- `r` as copies of the word `0010`: how many. -/
def words : List Bool → Nat → Option Nat
  | [], n => some n
  | false :: false :: true :: false :: r, n => words r (n + 1)
  | _, _ => none

/-- The marker `001010` and copies of the word `0010`: how many. -/
def markWords : List Bool → Option Nat
  | false :: false :: true :: false :: true :: false :: r => words r 0
  | _ => none

/-- A step of the machine in the front.  If the head has come to the end of the front, a word of the part behind is
added to the front.  Six sweeps go over a whole word at once. -/
def Front.plain : Front → Option Front
  | ⟨l, false :: false :: true :: false :: r, .B, acc⟩ => some ⟨true :: true :: true :: false :: l, r, .B, acc⟩
  | ⟨l, false :: true :: false :: false :: r, .C, acc⟩ => some ⟨false :: true :: true :: true :: l, r, .C, acc⟩
  | ⟨false :: true :: true :: true :: l, true :: r, .C, acc⟩ =>
    some ⟨l, true :: true :: false :: false :: false :: r, .C, acc⟩
  | ⟨true :: false :: true :: true :: l, true :: true :: r, .C, acc⟩ =>
    some ⟨l, true :: true :: false :: false :: true :: false :: r, .C, acc⟩
  | ⟨true :: true :: false :: true :: l, true :: true :: r, .C, acc⟩ =>
    some ⟨l, true :: true :: false :: true :: false :: false :: r, .C, acc⟩
  | ⟨true :: true :: true :: false :: l, false :: r, .E, acc⟩ =>
    some ⟨l, false :: false :: true :: false :: false :: r, .E, acc⟩
  | ⟨l, [], q, acc⟩ => some ⟨l, w, q, emit acc 0 1 0 0⟩
  | ⟨l, a :: r, q, acc⟩ =>
    match trans q a with
    | none => none
    | some (b, .R, q') => some ⟨b :: l, r, q', acc⟩
    | some (b, .L, q') =>
      match l with
      | [] => some ⟨[], false :: b :: r, q', acc⟩
      | c :: l => some ⟨l, c :: b :: r, q', acc⟩

/-- A step in the front, or a visit to the part behind it, with or without the marker.  After a visit one word of the
part behind is added to the front.  (First case: the head is crossing a block of words.  Whether they reach to the end
of the front was looked at before the first one, and looking again at every word would take too long.) -/
def Front.next : Front → Option Front
  | ⟨true :: true :: true :: false :: l, r, .B, acc⟩ => Front.plain ⟨true :: true :: true :: false :: l, r, .B, acc⟩
  | ⟨true :: l, r, .B, acc⟩ =>
    match words r 0 with
    | some j => some ⟨l, [true, true, false, true, false], .C, emit (emit acc 0 0 1 j) 0 1 0 0⟩
    | none =>
      match markWords r with
      | some j => some ⟨l, [true, true, false, true, false], .C, emit (.mark :: emit acc 0 0 0 j) 0 1 0 0⟩
      | none => Front.plain ⟨true :: l, r, .B, acc⟩
  | s => s.plain

def Front.run : Nat → Front → Option Front
  | 0, s => some s
  | n + 1, s =>
    match s.next with
    | none => none
    | some s => s.run n

/-- The front with the part `W` behind it. -/
def Front.cfg (s : Front) (W : Tape) : Config := ⟨app s.l blank, app s.r W, s.q⟩

/-- `s` leads to `s'`: if the operations written down in `s'` lead from `W₀` to `W'`, those of `s` lead to some `W`, and
the machine goes from the one to the other. -/
def Front.Leads (s s' : Front) : Prop :=
  ∀ {W₀ W' : Tape} {m : Nat}, ZZ W₀ → RunR s'.acc W₀ W' m →
    ∃ W m₁ m₂ n, RunR s.acc W₀ W m₁ ∧ m = m₁ + m₂ ∧ m₂ ≤ n ∧ steps n (s.cfg W) = some (s'.cfg W')

theorem Front.leads_steps {l l' r r' : List Bool} {q q' : St} {acc : List Op} (n : Nat)
    (h : ∀ W, steps n ⟨app l blank, app r W, q⟩ = some ⟨app l' blank, app r' W, q'⟩) :
    Front.Leads ⟨l, r, q, acc⟩ ⟨l', r', q', acc⟩ :=
  fun _ hr => ⟨_, _, 0, n, hr, rfl, Nat.zero_le _, h _⟩

theorem words_eq : ∀ (r : List Bool) (n j : Nat), words r n = some j → ∃ i, j = n + i ∧ ∀ W, app r W = rep i w W
  | [], n, j, h => ⟨0, by simpa [words] using h.symm, fun _ => rfl⟩
  | false :: false :: true :: false :: r, n, j, h => by
    obtain ⟨i, e, hi⟩ := words_eq r (n + 1) j h
    exact ⟨i + 1, by omega, fun W => congrArg (app w) (hi W)⟩
  | true :: _, _, _, h | [false], _, _, h | false :: true :: _, _, _, h | [false, false], _, _, h
  | false :: false :: false :: _, _, _, h | [false, false, true], _, _, h
  | false :: false :: true :: true :: _, _, _, h => by simp [words] at h

theorem word_off {acc : List Op} {W₀ W' : Tape} {m : Nat} (h0 : ZZ W₀) (h : RunR (emit acc 0 1 0 0) W₀ W' m) :
    RunR acc W₀ (app w W') m := by
  obtain ⟨V, m₁, _, h1, ⟨Z, _, _, _, _, ⟨e, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl⟩ := emit_sound h0 h
  subst e
  exact h1

theorem words_on {acc : List Op} {j : Nat} {W₀ V : Tape} {m : Nat} (h0 : ZZ W₀) (h : RunR (emit acc 0 0 0 j) W₀ V m) :
    ∃ W, RunR acc W₀ W m ∧ V = rep j w W := by
  obtain ⟨V, m₁, _, h1, ⟨Z, _, _, _, _, ⟨e, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl⟩ := emit_sound h0 h
  subst e
  exact ⟨_, h1, rfl⟩

theorem Front.plain_leads : ∀ {s s' : Front}, s.plain = some s' → s.Leads s' := by
  intro s s' h
  unfold Front.plain at h
  split at h
  · cases h; exact Front.leads_steps 4 fun _ => rfl
  · cases h; exact Front.leads_steps 4 fun _ => rfl
  · cases h; exact Front.leads_steps 12 fun _ => rfl
  · cases h; exact Front.leads_steps 12 fun _ => rfl
  · cases h; exact Front.leads_steps 12 fun _ => rfl
  · cases h; exact Front.leads_steps 12 fun _ => rfl
  · cases h
    intro W₀ W' m h0 hr
    exact ⟨_, m, 0, 0, word_off h0 hr, rfl, Nat.le_refl _, rfl⟩
  · next l a r q acc _ _ _ _ _ _ =>
    split at h
    · cases h
    · next b q' ht =>
      cases h
      exact Front.leads_steps 1 fun W => by
        simp only [steps, TM.steps, TM.step, app, cons_zero, ht]
        rfl
    · next b q' ht =>
      split at h
      · cases h
        exact Front.leads_steps 1 fun W => by
          simp only [steps, TM.steps, TM.step, app, cons_zero, ht]
          rfl
      · cases h
        exact Front.leads_steps 1 fun W => by
          simp only [steps, TM.steps, TM.step, app, cons_zero, ht]
          rfl

theorem Front.next_leads {s s' : Front} (h : s.next = some s') : s.Leads s' := by
  unfold Front.next at h
  split at h
  · exact Front.plain_leads h
  · next l r acc _ =>
    split at h
    · next j hj =>
      cases h
      obtain ⟨i, e, hi⟩ := words_eq r 0 j hj
      obtain rfl : j = i := by omega
      intro W₀ W' m h0 hr
      obtain ⟨V, m₁, m₂, h1, ⟨Z, Z', _, p, hz, ⟨e1, rfl⟩, hv, e2, rfl⟩, rfl⟩ := emit_sound h0 (word_off h0 hr)
      subst e1
      obtain ⟨U, q₁, q₂, hv, ⟨rfl, rfl⟩, rfl⟩ := hv
      obtain ⟨n, hn, hs⟩ := (hv.frames j).2.2 (app l blank)
      refine ⟨_, m₁, _, n, h1, rfl, by omega, ?_⟩
      show steps n ⟨cons true (app l blank), app r _, .B⟩ = _
      rw [hi]
      refine hs.trans ?_
      rw [← e2]
      rfl
    · split at h
      · next j hj =>
        cases h
        intro W₀ W' m h0 hr
        obtain ⟨V, m₁, m₂, h1, hv, rfl⟩ := word_off (acc := .mark :: emit acc 0 0 0 j) h0 hr
        obtain ⟨W, h2, rfl⟩ := words_on h0 h1
        obtain ⟨n, hn, hs⟩ := hv.2.2 (app l blank)
        refine ⟨W, m₁, m₂, n, h2, rfl, hn, ?_⟩
        unfold markWords at hj
        split at hj
        · next r₂ _ =>
          obtain ⟨i, e, hi⟩ := words_eq r₂ 0 j hj
          obtain rfl : j = i := by omega
          show steps n ⟨cons true (app l blank), app [false, false, true, false, true, false] (app r₂ W), .B⟩ = _
          rw [hi]
          exact hs
        · cases hj
      · exact Front.plain_leads h
  · exact Front.plain_leads h

theorem Front.run_leads : ∀ (n : Nat) {s s' : Front}, s.run n = some s' → s.Leads s'
  | 0, s, s', h => by
    cases h
    exact fun _ hr => ⟨_, _, 0, 0, hr, rfl, Nat.le_refl _, rfl⟩
  | n + 1, s, s', h => by
    simp only [Front.run] at h
    split at h
    · cases h
    · next s₁ h₁ =>
      intro h0 hr
      obtain ⟨V, m₁, m₂, n₂, h2, rfl, hn2, hs2⟩ := Front.run_leads n h h0 hr
      obtain ⟨W, p₁, p₂, n₁, h3, rfl, hn1, hs1⟩ := Front.next_leads h₁ h0 h2
      exact ⟨W, p₁, p₂ + m₂, n₁ + n₂, h3, by omega, by omega, steps_seq trans hs1 hs2⟩

end H104920
