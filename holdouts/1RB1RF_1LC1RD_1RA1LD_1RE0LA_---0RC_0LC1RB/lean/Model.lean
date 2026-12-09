import ModelRules

/-! # The run as a model on chunk lists: a halt needs a configuration the rules do not cover

This machine writes the same tape as its twin 1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD at every sweep start (state D
at the left end, reading 0) up to 3·10^10 steps at least (observed); the model below is the twin's, word for word,
with this machine's own rule proofs in `ModelRules.lean`.

`sweep` is one sweep of the machine as a function on chunk lists (`ModelBase.lean`), built from the rules of
`ModelRules.lean`.  With the lead `0 b`: peel off the carried digits 3 (`spanC`), then the chunk where the carry
stops decides (`turnOut`): a digit `a`, `ab` or `b` (with a pair after it) is incremented; a digit `b` right
against the end `E4` is the overflow (the lead becomes `0 aa`), against `E3` it turns the end into `a E4`; a carry
into the end `E4` or `E1` leaves `b E1` or `E3`.  The four sweeps after an overflow are the lead rules.  `fix`
rewrites a digit `b` with no pair after it and the digit that follows into what the tape says they are (four tape
identities, no machine steps).  `mstep` is at most one `fix` and one sweep; `iter k c0` is `k` steps from the first
sweep start used (step 301 of the run from blank tape, `start`).

`mstep_sound`: whenever the model makes a step, the machine goes from the one tape to the other in a positive number
of steps.  So (`not_halts_of_model`) if the model never gets stuck, the machine never halts; equivalently
(`halts_imp_stuck`) a halt from blank tape needs the run to reach a sweep start that none of the rules covers.
`py/xmodel3.py` (in the folder of 1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD) runs the same model along the exact run
and finds every sweep covered up to 3·10^10 steps (and `model_runs` checks 20,000 steps of this Lean function).
-/

namespace H110862

open TM

set_option linter.unusedSimpArgs false

/-- Peel off the carried digits: chunks `bb (ba)^x` at the front. -/
def spanC : List Chunk → List Nat × List Chunk
  | [] => ([], [])
  | (w, x) :: cs => if w = wbb then (x :: (spanC cs).1, (spanC cs).2) else ([], (w, x) :: cs)

theorem spanC_spec (cs : List Chunk) : carry (spanC cs).1 ++ (spanC cs).2 = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨w, x⟩ := c
    unfold spanC
    by_cases e : w = wbb
    · subst e; simp only [↓reduceIte]
      show (wbb, x) :: (carry (spanC cs).1 ++ (spanC cs).2) = _
      rw [ih]
    · simp only [e, ↓reduceIte]; rfl

/-- The chunk `(w, y)` where the carry stops, and what follows it: the new lead word, the pair `d` the block before
it gains, and the chunks that replace it. -/
def turnOut (w : List Bool) (y : Nat) (rest : List Chunk) : Option (List Bool × Nat × List Chunk) :=
  if w = wa then some (Lb, 0, (wb, y) :: rest)
  else if w = wab then some (Lb, 0, (wbb, y) :: rest)
  else if w = wb then
    match y with
    | y + 1 => some (Lb, 1, (wab, y) :: rest)
    | 0 =>
      if rest = [(E4, 0)] then some (Laa, 1, [(wa, 0), (E4, 0)])
      else if rest = [(E3, 0)] then some (Lb, 1, [(wa, 0), (E4, 0)])
      else none
  else if w = E4 ∧ y = 0 ∧ rest = [] then some (Lb, 0, [(wb, 0), (E1, 0)])
  else if w = E1 ∧ y = 0 ∧ rest = [] then some (Lb, 0, [(E3, 0)])
  else none

theorem turnOut_sound {w : List Bool} {y : Nat} {rest : List Chunk} {l : List Bool} {d : Nat} {out : List Chunk}
    (h : turnOut w y rest = some (l, d, out)) (p : Nat) (xs : List Nat) :
    ∃ n, 0 < n ∧ steps n (tape ((Lb, p) :: carry xs ++ (w, y) :: rest)) = some (tape (shift l p xs d out)) := by
  unfold turnOut at h
  by_cases e1 : w = wa
  · subst e1; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact g_Ta p y xs rest
  by_cases e2 : w = wab
  · subst e2; simp only [e1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact g_Tab p y xs rest
  by_cases e3 : w = wb
  · subst e3; simp only [e1, e2, ↓reduceIte] at h
    cases y with
    | succ y =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact g_Tb p y xs rest
    | zero =>
      simp only at h
      by_cases r4 : rest = [(E4, 0)]
      · subst r4; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simpa only [List.cons_append, List.nil_append, List.append_assoc] using g_BE4 p xs
      · by_cases r3 : rest = [(E3, 0)]
        · subst r3; simp only [r4, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simpa only [List.cons_append, List.nil_append, List.append_assoc] using g_BE3 p xs
        · simp only [r4, r3, ↓reduceIte] at h; cases h
  by_cases e4 : w = E4 ∧ y = 0 ∧ rest = []
  · obtain ⟨rfl, rfl, rfl⟩ := e4
    simp only [e1, e2, e3, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact g_CE4 p xs
  by_cases e5 : w = E1 ∧ y = 0 ∧ rest = []
  · obtain ⟨rfl, rfl, rfl⟩ := e5
    simp only [e1, e2, e3, e4, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact g_CE1 p xs
  simp only [e1, e2, e3, e4, e5, ↓reduceIte] at h; cases h

/-- A sweep with the lead `0 b` and lead block `p`. -/
def turn (p : Nat) (cs : List Chunk) : Option (List Chunk) :=
  match spanC cs with
  | (_, []) => none
  | (xs, (w, y) :: rest) => (turnOut w y rest).map (fun o => shift o.1 p xs o.2.1 o.2.2)

theorem turn_sound {p : Nat} {cs cs' : List Chunk} (h : turn p cs = some cs') :
    ∃ n, 0 < n ∧ steps n (tape ((Lb, p) :: cs)) = some (tape cs') := by
  unfold turn at h
  rcases hsp : spanC cs with ⟨xs, r⟩
  rw [hsp] at h
  have e := spanC_spec cs
  rw [hsp] at e
  simp only at e
  subst e
  rcases r with _ | ⟨⟨w, y⟩, rest⟩
  · cases h
  · simp only at h
    cases ht : turnOut w y rest with
    | none => rw [ht] at h; cases h
    | some o =>
      obtain ⟨l, d, out⟩ := o
      rw [ht] at h
      simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact turnOut_sound ht p xs

/-- One sweep of the model; `none` where no rule applies. -/
def sweep : List Chunk → Option (List Chunk)
  | [] => none
  | (l, p) :: cs =>
    if l = Lb then turn p cs
    else if l = Laa then some ((L5, p) :: cs)
    else if l = L5 then
      match cs with
      | (w, y) :: rest => if w = wa then some ((L0, p + 1) :: (wb, y) :: rest) else none
      | [] => none
    else if l = L0 then
      match p with
      | q + 2 => some ((Lbb, q + 1) :: cs)
      | _ => none
    else if l = Lbb then
      match p with
      | q + 2 => some ((Lb, 1) :: (wab, q + 1) :: cs)
      | _ => none
    else none

/-- **One sweep of the model is a positive number of steps of the machine.** -/
theorem sweep_sound {cs cs' : List Chunk} (h : sweep cs = some cs') :
    ∃ k, 0 < k ∧ steps k (tape cs) = some (tape cs') := by
  match cs, h with
  | (l, p) :: cs, h =>
    unfold sweep at h
    by_cases e1 : l = Lb
    · subst e1; simp only [↓reduceIte] at h; exact turn_sound h
    by_cases e2 : l = Laa
    · subst e2; simp only [e1, ↓reduceIte, Option.some.injEq] at h; subst h; exact g_Laa p cs
    by_cases e3 : l = L5
    · subst e3; simp only [e1, e2, ↓reduceIte] at h
      rcases cs with _ | ⟨⟨w, y⟩, rest⟩
      · cases h
      · simp only at h
        by_cases ew : w = wa
        · subst ew; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact g_L5 p y rest
        · simp only [ew, ↓reduceIte] at h; cases h
    by_cases e4 : l = L0
    · subst e4; simp only [e1, e2, e3, ↓reduceIte] at h
      match p, h with
      | q + 2, h => simp only [Option.some.injEq] at h; subst h; exact g_L0 q cs
    by_cases e5 : l = Lbb
    · subst e5; simp only [e1, e2, e3, e4, ↓reduceIte] at h
      match p, h with
      | q + 2, h => simp only [Option.some.injEq] at h; subst h; exact g_Lbb q cs
    simp only [e1, e2, e3, e4, e5, ↓reduceIte] at h; cases h

/-- A digit `b` with no pair after it, and the digit after it, as the tape reads them: `b a` is a pair, `b b` is
`bb`, `b ab` is a pair and `b`, `b bb` is `bb b`.  The first place where this applies is rewritten. -/
def fix : List Chunk → Option (List Chunk)
  | c :: (b, n) :: (u, k) :: rest =>
    if b = wb ∧ n = 0 ∧ u = wa then some ((c.1, c.2 + 1 + k) :: rest)
    else if b = wb ∧ n = 0 ∧ u = wb then some (c :: (wbb, k) :: rest)
    else if b = wb ∧ n = 0 ∧ u = wab then some ((c.1, c.2 + 1) :: (wb, k) :: rest)
    else if b = wb ∧ n = 0 ∧ u = wbb then some (c :: (wbb, 0) :: (wb, k) :: rest)
    else (fix ((b, n) :: (u, k) :: rest)).map (fun r => c :: r)
  | _ => none

theorem blk_fix : ∀ (cs cs' : List Chunk), fix cs = some cs' → ∀ R, blk cs' R = blk cs R
  | c :: (b, n) :: (u, k) :: rest, cs', h, R => by
    obtain ⟨w, B⟩ := c
    unfold fix at h
    by_cases f1 : b = wb ∧ n = 0 ∧ u = wa
    · obtain ⟨rfl, rfl, rfl⟩ := f1
      simp only [and_self, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [blk, rep_zero, app_app]
      rw [show B + 1 + k = B + (k + 1) by omega, rep_add, rep_succ]; rfl
    by_cases f2 : b = wb ∧ n = 0 ∧ u = wb
    · obtain ⟨rfl, rfl, rfl⟩ := f2
      simp +decide only [f1, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [blk, rep_zero, app_app]; rfl
    by_cases f3 : b = wb ∧ n = 0 ∧ u = wab
    · obtain ⟨rfl, rfl, rfl⟩ := f3
      simp +decide only [f1, f2, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [blk, rep_zero, app_app]
      rw [← rep_app_comm, app_app]; rfl
    by_cases f4 : b = wb ∧ n = 0 ∧ u = wbb
    · obtain ⟨rfl, rfl, rfl⟩ := f4
      simp +decide only [f1, f2, f3, and_self, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [blk, rep_zero, app_app]; rfl
    simp only [f1, f2, f3, f4, ↓reduceIte] at h
    cases hf : fix ((b, n) :: (u, k) :: rest) with
    | none => rw [hf] at h; cases h
    | some r =>
      rw [hf] at h
      simp only [Option.map_some, Option.some.injEq] at h; subst h
      have := blk_fix _ _ hf R
      simp only [blk] at this ⊢
      rw [this]
  | [], _, h, _ => by cases h
  | [_], _, h, _ => by cases h
  | [_, _], _, h, _ => by cases h

/-- One step of the model: at most one `fix`, then one sweep. -/
def mstep (cs : List Chunk) : Option (List Chunk) :=
  match fix cs with
  | some cs' => sweep cs'
  | none => sweep cs

theorem mstep_sound {cs cs' : List Chunk} (h : mstep cs = some cs') :
    ∃ k, 0 < k ∧ steps k (tape cs) = some (tape cs') := by
  unfold mstep at h
  cases hf : fix cs with
  | none => rw [hf] at h; exact sweep_sound h
  | some c1 =>
    rw [hf] at h
    have e : tape c1 = tape cs := by simp only [tape, blk_fix cs c1 hf]
    rw [← e]; exact sweep_sound h

/-- `k` steps of the model; `none` if it gets stuck on the way. -/
def iter : Nat → List Chunk → Option (List Chunk)
  | 0, cs => some cs
  | k + 1, cs =>
    match mstep cs with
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
    cases hs : mstep cs with
    | none => rw [hs] at h; cases h
    | some c1 =>
      rw [hs] at h
      obtain ⟨a, ha, h1⟩ := mstep_sound hs
      obtain ⟨b, hb, h2⟩ := ih c1 cs' h
      exact ⟨a + b, by omega, steps_seq trans h1 h2⟩

/-- The first sweep start used: `D> 0 <5> (ba)^2 a E4` at step 301. -/
def c0 : List Chunk := [(L5, 2), (wa, 0), (E4, 0)]

theorem start : steps 301 init = some (tape c0) :=
  blank_reaches trans (q := .A) (c := ⟨[], [false, true, true, true, true, true, false, true, true, true, false, true,
    false, true, true, true, false, true, false, true, false, true, true, true, true], .D⟩) (by decide)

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
      exact ⟨301 + m, by omega, _, steps_seq trans start hs⟩
  · intro m hm; exact hm

/-- **A halt from blank tape needs a sweep start that no rule covers.** -/
theorem halts_imp_stuck (h : HaltsFromBlank) : ∃ k, iter k c0 = none := by
  apply Classical.byContradiction
  intro hn
  exact not_halts_of_model (fun k e => hn ⟨k, e⟩) h

/-- The Lean function itself runs: 20,000 steps of the model from `c0` (compiled evaluation). -/
theorem model_runs : (iter 20000 c0).isSome := by native_decide

end H110862
