import ModelRules

/-! # The run as a model on chunk lists: a halt needs a configuration the rules do not cover

`sweep` is one sweep of the machine as a function on chunk lists (`ModelBase.lean`), built from the rules of
`ModelRules.lean`: peel off the carried digits 3 at the bottom of the counter (`spanA`), then look at the chunk where
the carry stops (a turn word, an end, or an internal end followed by more digits 3 and a turn word).  `norm` merges
a chunk with no copies of `a` into the next one and an empty word into the block before it.  `iter k c0` is `k`
sweeps from the first sweep start of the run from blank tape (step 176, `start`).

`sweep_sound`: whenever the model makes a sweep, the machine goes from the one tape to the other in a positive
number of steps.  So (`not_halts_of_model`) if the model never gets stuck, the machine never halts; equivalently
(`halts_imp_stuck`) a halt from blank tape needs the run to reach a sweep start that none of the rules covers.
`py/model.py check` runs the same model in Python along the exact accelerated run and finds every simulated sweep
covered up to 10^300 steps, and `Far.lean` runs it past 10^100000 steps (and `model_runs` checks 20,000 sweeps of this Lean function itself).  The rules cover
every tape of the counter form, short timers included; what they do not cover are two irregular separators that
meet (a turn word the table does not have, or a digit `1` reached by a carry, where the machine halts). -/

namespace H175626

open TM

/-- Peel off the carried digits: chunks `0101 a^(x+1)` and `01010101 a^(x+1)` at the front. -/
def spanA : List Chunk → List (Nat × Nat) × List Chunk
  | [] => ([], [])
  | (w, 0) :: cs => ([], (w, 0) :: cs)
  | (w, x + 1) :: cs =>
    if w = [false, true, false, true] then ((0, x) :: (spanA cs).1, (spanA cs).2)
    else if w = [false, true, false, true, false, true, false, true] then ((1, x) :: (spanA cs).1, (spanA cs).2)
    else ([], (w, x + 1) :: cs)

theorem spanA_spec (cs : List Chunk) : carryA (spanA cs).1 ++ (spanA cs).2 = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨w, n⟩ := c
    cases n with
    | zero => rfl
    | succ x =>
      unfold spanA
      by_cases e0 : w = [false, true, false, true]
      · subst e0; simp only [↓reduceIte]
        show (wA 0, x + 1) :: (carryA (spanA cs).1 ++ (spanA cs).2) = _
        rw [ih]; rfl
      · by_cases e1 : w = [false, true, false, true, false, true, false, true]
        · subst e1; simp only [↓reduceIte]
          show (wA 1, x + 1) :: (carryA (spanA cs).1 ++ (spanA cs).2) = _
          rw [ih]; rfl
        · simp only [e0, e1, ↓reduceIte]; rfl

/-- Peel off the digits 3 after an internal end: chunks `0101 a^(z+1)`. -/
def spanB : List Chunk → List Nat × List Chunk
  | [] => ([], [])
  | (w, 0) :: cs => ([], (w, 0) :: cs)
  | (w, z + 1) :: cs =>
    if w = [false, true, false, true] then (z :: (spanB cs).1, (spanB cs).2) else ([], (w, z + 1) :: cs)

theorem spanB_spec (cs : List Chunk) : carryB (spanB cs).1 ++ (spanB cs).2 = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨w, n⟩ := c
    cases n with
    | zero => rfl
    | succ z =>
      unfold spanB
      by_cases e0 : w = [false, true, false, true]
      · subst e0; simp only [↓reduceIte]
        show ([false, true, false, true], z + 1) :: (carryB (spanB cs).1 ++ (spanB cs).2) = _
        rw [ih]
      · simp only [e0, ↓reduceIte]; rfl

/-- After the carried digits, with lead block `p + 2`: the chunk where the carry stops decides the rule. -/
def sweepE (p : Nat) (cs : List Chunk) : Option (List Chunk) :=
  match spanA cs with
  | (ts, []) => some (stdL p ts ++ [([false, true], 0)])
  | (ts, (w, n) :: rest) =>
    if n = 0 ∧ rest = [] then (endOut w).map (fun bo => leadOf bo.1 p ts ++ bo.2)
    else match turnOut w n with
      | some (b, out) => some (leadOf b p ts ++ out ++ rest)
      | none =>
        match n with
        | 0 => none
        | y + 1 =>
          if w = [false, true] then
            match spanB rest with
            | (us, (t, m) :: rest2) =>
              if t = [false, true] ∧ m = 0 ∧ rest2 = [] then
                some (stdL p ts ++ ([false], y + 2) :: outB us ++ [([false, true], 0)])
              else (iOut t m).map (fun out => rotL p ts ++ ([], y + 1) :: outB us ++ out ++ rest2)
            | (_, []) => none
          else if w = [false, true, false, true, false, true] then
            match spanB rest with
            | (us, (t, m) :: rest2) => (jOut t m).map (fun out => rotL p ts ++ ([false], y + 2) :: outB us ++ out ++ rest2)
            | (_, []) => none
          else none

/-- One sweep of the model; `none` where no rule applies. -/
def sweep : List Chunk → Option (List Chunk)
  | [] => none
  | (_, 0) :: _ => none
  | (_, 1) :: _ => none
  | (lead, p + 2) :: cs =>
    if lead = [true, false, true, false] then some (([], 2) :: ([false, true, true], p + 1) :: cs)
    else if lead = [] then sweepE p cs
    else none

theorem sweepE_sound {p : Nat} {cs cs' : List Chunk} (h : sweepE p cs = some cs') :
    ∃ k, 0 < k ∧ steps k (tape (([], p + 2) :: cs)) = some (tape cs') := by
  unfold sweepE at h
  rcases hsp : spanA cs with ⟨ts, r⟩
  rw [hsp] at h
  have e := spanA_spec cs
  rw [hsp] at e
  simp only at e
  subst e
  rcases r with _ | ⟨⟨w, n⟩, rest⟩
  · simp only [Option.some.injEq] at h; subst h
    exact g_E_none p ts
  · simp only at h
    by_cases hz : n = 0 ∧ rest = []
    · obtain ⟨rfl, rfl⟩ := hz
      simp only [and_self, ↓reduceIte] at h
      cases ho : endOut w with
      | none => rw [ho] at h; cases h
      | some bo =>
        rw [ho] at h
        simp only [Option.map_some, Option.some.injEq] at h; subst h
        exact endOut_sound ho p ts
    · simp only [hz, ↓reduceIte] at h
      cases ht : turnOut w n with
      | some bo =>
        obtain ⟨b, out⟩ := bo
        rw [ht] at h
        simp only [Option.some.injEq] at h; subst h
        exact turnOut_sound ht p ts rest
      | none =>
        rw [ht] at h
        cases n with
        | zero => cases h
        | succ y =>
          simp only at h
          rcases hsb : spanB rest with ⟨us, r2⟩
          have eb := spanB_spec rest
          rw [hsb] at eb
          simp only at eb
          by_cases w1 : w = [false, true]
          · subst w1
            simp only [↓reduceIte, hsb] at h
            subst eb
            rcases r2 with _ | ⟨⟨t, m⟩, rest2⟩
            · cases h
            · simp only at h
              by_cases he : t = [false, true] ∧ m = 0 ∧ rest2 = []
              · obtain ⟨rfl, rfl, rfl⟩ := he
                simp only [and_self, ↓reduceIte, Option.some.injEq] at h; subst h
                simpa only [List.cons_append, List.append_assoc] using g_I_end p y ts us
              simp only [he, ↓reduceIte] at h
              cases hi : iOut t m with
              | none => rw [hi] at h; cases h
              | some out =>
                rw [hi] at h
                simp only [Option.map_some, Option.some.injEq] at h; subst h
                simpa only [List.cons_append, List.append_assoc] using iOut_sound hi p y ts us rest2
          · by_cases w2 : w = [false, true, false, true, false, true]
            · subst w2
              simp only [w1, ↓reduceIte, hsb] at h
              subst eb
              rcases r2 with _ | ⟨⟨t, m⟩, rest2⟩
              · cases h
              · simp only at h
                cases hi : jOut t m with
                | none => rw [hi] at h; cases h
                | some out =>
                  rw [hi] at h
                  simp only [Option.map_some, Option.some.injEq] at h; subst h
                  simpa only [List.cons_append, List.append_assoc] using jOut_sound hi p y ts us rest2
            · simp only [w1, w2, ↓reduceIte] at h; cases h

/-- **One sweep of the model is a positive number of steps of the machine.** -/
theorem sweep_sound {cs cs' : List Chunk} (h : sweep cs = some cs') :
    ∃ k, 0 < k ∧ steps k (tape cs) = some (tape cs') := by
  match cs, h with
  | (lead, p + 2) :: cs, h =>
    unfold sweep at h
    by_cases e1 : lead = [true, false, true, false]
    · subst e1; simp only [↓reduceIte, Option.some.injEq] at h; subst h
      exact g_L p cs
    · by_cases e2 : lead = []
      · subst e2; simp only [↓reduceIte] at h
        exact sweepE_sound h
      · simp only [e1, e2, ↓reduceIte] at h; cases h

/-- Merge a chunk with no copies into the next chunk, and an empty word into the block before it. -/
def norm : List Chunk → List Chunk
  | (w1, n1) :: (w2, n2) :: r =>
    if n1 = 0 then norm ((w1 ++ w2, n2) :: r)
    else if w2 = [] then norm ((w1, n1 + n2) :: r)
    else (w1, n1) :: norm ((w2, n2) :: r)
  | cs => cs
termination_by cs => cs.length

theorem blk_norm : ∀ (cs : List Chunk) (R : Tape), blk (norm cs) R = blk cs R
  | (w1, n1) :: (w2, n2) :: r, R => by
    rw [norm]
    by_cases h1 : n1 = 0
    · simp only [h1, ↓reduceIte]
      rw [blk_norm ((w1 ++ w2, n2) :: r)]
      simp only [blk, rep_zero, app_app]
    · by_cases h2 : w2 = []
      · simp only [h1, h2, ↓reduceIte]
        rw [blk_norm ((w1, n1 + n2) :: r)]
        simp only [blk, app_nil, rep_add]
      · simp only [h1, h2, ↓reduceIte, blk]
        rw [blk_norm ((w2, n2) :: r)]
        rfl
  | [], R => by rw [norm]; all_goals simp
  | [c], R => by rw [norm]; all_goals simp
termination_by cs => cs.length

theorem tape_norm (cs : List Chunk) : tape (norm cs) = tape cs := by
  simp only [tape, blk_norm]

/-- `k` sweeps of the model; `none` if it gets stuck on the way. -/
def iter : Nat → List Chunk → Option (List Chunk)
  | 0, cs => some cs
  | k + 1, cs =>
    match sweep (norm cs) with
    | none => none
    | some cs' => iter k cs'

theorem iter_sound : ∀ (k : Nat) (cs cs' : List Chunk), iter k cs = some cs' →
    ∃ n, k ≤ n ∧ steps n (tape cs) = some (tape cs') := by
  intro k
  induction k with
  | zero => intro cs cs' h; simp only [iter, Option.some.injEq] at h; subst h; exact ⟨0, Nat.le_refl _, rfl⟩
  | succ k ih =>
    intro cs cs' h
    simp only [iter] at h
    cases hs : sweep (norm cs) with
    | none => rw [hs] at h; cases h
    | some c1 =>
      rw [hs] at h
      obtain ⟨a, ha, h1⟩ := sweep_sound hs
      obtain ⟨b, hb, h2⟩ := ih c1 cs' h
      rw [tape_norm] at h1
      exact ⟨a + b, by omega, steps_seq trans h1 h2⟩

/-- The first sweep start of the run from blank tape: `C> 1010 a^5 01` at step 176. -/
def c0 : List Chunk := [([true, false, true, false], 5), ([false, true], 0)]

theorem start : steps 176 init = some (tape c0) :=
  blank_reaches trans (q := .A) (c := ⟨[], [true, false, true, false, false, false, true, false, false, true,
    false, false, true, false, false, true, false, false, true, false, true], .C⟩) (by decide)

/-- **If the model never gets stuck, the machine never halts from blank tape.** -/
theorem not_halts_of_model (h : ∀ k, iter k c0 ≠ none) : ¬ HaltsFromBlank := by
  apply not_halts_of_forall
  apply forall_of_unbounded trans (fun n => ∃ c, steps n init = some c)
  · intro n
    have hk := h n
    cases e : iter n c0 with
    | none => exact absurd e hk
    | some cs =>
      obtain ⟨m, hm, hs⟩ := iter_sound n c0 cs e
      exact ⟨176 + m, by omega, _, steps_seq trans start hs⟩
  · intro m hm; exact hm

/-- **A halt from blank tape needs a sweep start that no rule covers.** -/
theorem halts_imp_stuck (h : HaltsFromBlank) : ∃ k, iter k c0 = none := by
  apply Classical.byContradiction
  intro hn
  exact not_halts_of_model (fun k e => hn ⟨k, e⟩) h

/-- The Lean function itself runs: 20,000 sweeps of the model from `c0` (compiled evaluation). -/
theorem model_runs : (iter 20000 c0).isSome := by native_decide

end H175626
