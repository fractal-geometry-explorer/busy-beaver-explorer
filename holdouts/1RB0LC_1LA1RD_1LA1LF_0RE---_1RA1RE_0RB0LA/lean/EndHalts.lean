import RightEnd

/-!
# Right ends that halt the machine

In tapes that rounds have made, nearly all halts were found at the right end, and nearly half of them after the same few visits (`py/end_halts.py`).  `fatalEnd` is
the right end on that way after which nothing more has to come: five visits later the machine has halted, for every row of tokens in
front (`fatal_end`).  It does not say that the runs come to this end.
-/

namespace H124153

open TM

/-- Does the machine halt on given cells with a blank tape behind, before the head leaves them on the left? -/
def haltsEnd : Nat → List Bool → List Bool → St → Bool
  | 0, _, _, _ => false
  | n + 1, l, r, q =>
    match trans q (r.headD false) with
    | none => true
    | some (w, .R, q) => haltsEnd n (w :: l) r.tail q
    | some (w, .L, q) =>
      match l with
      | c :: l => haltsEnd n l (c :: w :: r.tail) q
      | [] => false

theorem haltsEnd_sound (n : Nat) : ∀ (l r : List Bool) (q : St), haltsEnd n l r q = true → ∀ L, Halts trans ⟨app l L, app r blank, q⟩ := by
  induction n with
  | zero => intro l r q h; cases h
  | succ n ih =>
    intro l r q h L
    have one : ∀ {c c' : Config}, step c = some c' → steps 1 c = some c' := by
      intro c c' h; exact TM.steps_succ_of_step trans 0 h
    rw [app_headD r]
    unfold haltsEnd at h
    split at h
    · rename_i ht
      exact ⟨0, _, rfl, by simp only [TM.step, cons_zero, ht]⟩
    · rename_i ht
      refine (halts_iff_of_steps' trans (one ?_)).mpr (ih _ _ _ h L)
      simp only [TM.step, cons_zero, ht]
      rfl
    · rename_i ht
      split at h
      · refine (halts_iff_of_steps' trans (one ?_)).mpr (ih _ _ _ h L)
        simp only [TM.step, app_cons, cons_zero, ht]
        rfl
      · cases h

/-- `k` visits to the end `S`, one after another. -/
def visitsEnd : Nat → List Bool → Option (List Bool)
  | 0, S => some S
  | k + 1, S => (runEnd 20000 [true, true, false] S .A).bind fun R => visitsEnd k ([false, true, false] ++ R)

theorem visitsEnd_sound (k : Nat) : ∀ {S S' : List Bool}, visitsEnd k S = some S' → Nexts k (app S blank) (app S' blank) := by
  induction k with
  | zero => intro S S' h; cases h; exact .zero _
  | succ k ih =>
    intro S S' h
    obtain ⟨R, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m, h3⟩ := runEnd_sound _ _ _ _ _ h1
    exact .succ ⟨app R blank, ⟨m, h3⟩, by rw [app_app]⟩ (ih h2)

/-- After `k` visits to the end `S` the next one halts the machine. -/
def haltsAfter (k : Nat) (S : List Bool) : Bool :=
  match visitsEnd k S with
  | some S => haltsEnd 20000 [true, true, false] S .A
  | none => false

/-- **The same with any tokens in front.** -/
theorem haltsAfter_sound {k : Nat} {S : List Bool} (h : haltsAfter k S = true) (js : List Nat) :
    ∃ R, Nexts k (app (tT js) (app S blank)) R ∧ ∀ L, Halts trans ⟨app [true, true, false] L, R, .A⟩ := by
  unfold haltsAfter at h
  split at h
  · rename_i S' e
    refine ⟨_, nexts_tokens js (visitsEnd_sound k e), fun L => ?_⟩
    obtain ⟨V, _, n, _, h1, _, _⟩ := pass_tokens js
    exact (halts_iff_of_steps' trans (h1 L _)).mpr (haltsEnd_sound _ _ _ _ h _)
  · cases h

/-- `01000101001010101010100100010110001` -/
def fatalEnd : List Bool :=
  [false, true, false, false, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false,
   true, false, false, true, false, false, false, true, false, true, true, false, false, false, true]

/-- **Four visits to this end, and the fifth one halts the machine**, whatever tokens stand in front of it. -/
theorem fatal_end (js : List Nat) :
    ∃ R, Nexts 4 (app (tT js) (app fatalEnd blank)) R ∧ ∀ L, Halts trans ⟨app [true, true, false] L, R, .A⟩ :=
  haltsAfter_sound (by decide +kernel) js

#print axioms fatal_end

end H124153
