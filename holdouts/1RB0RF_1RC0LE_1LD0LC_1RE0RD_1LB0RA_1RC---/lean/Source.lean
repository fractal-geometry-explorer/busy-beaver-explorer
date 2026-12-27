import Both

/-!
# 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---: where a dangerous fork can come from

Written by hand, on top of `Fork.lean` and `Both.lean`.

`Both.lean` says that a halt needs a fork with a dangerous word.  Here the fork is followed back.  Almost every way into a
fork is harmless, because the head has written the start of the word itself on the way there.  What remains are four
`sources`: short words on the stored side, met by the head on its way out.  Read towards the head they are
`11010010` or `10000010`, met in state C with `01101` from the head's cell on, or in state D with `10010`.

* `round`: from every configuration of the five classes in `marks`, with both sides clean and nothing on the watch list
  `watch`, the machine comes to such a configuration again, or to a source, after at least one step.
* `halt_needs_source`: if the machine halts from blank tape, it comes to a source before.
* `never_halts_of_no_source`: if the run from blank tape has no source, the machine never halts.

That the run has no source is measured, not proved.  The twin 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- has the same
theorems in a mirror.
-/

namespace H112382.Source

open TM Fork Both

set_option maxRecDepth 20000

/-- The four sources: the state, the nearest stored cells (nearest first), and the cells from the head's cell on. -/
def sources : List Cls :=
  [(.C, [false, true, false, false, true, false, true, true], [false, true, true, false, true]),
   (.C, [false, true, false, false, false, false, false, true], [false, true, true, false, true]),
   (.D, [false, true, false, false, true, false, true, true], [true, false, false, true, false]),
   (.D, [false, true, false, false, false, false, false, true], [true, false, false, true, false])]

/-- The configuration `c` starts with the cells of `p`. -/
def At (p : Cls) (c : Config) : Prop := ∃ L R, c = view p.1 (app p.2.1 L) (app p.2.2 R)

def Source (c : Config) : Prop := ∃ p ∈ sources, At p c

/-- The three marks, and two ways the head can stand while it moves out into the stored side. -/
def marks : List Cls :=
  [(.C, [], [false, true, true, false]), (.C, [], [true, true, true, false]), (.C, [false, false, false], []), (.D, [false], [true, false, false, true, false]),
   (.A, [false], [true, false, true, false, false, false])]

/-- What must not be at a mark: a dangerous fork, or a configuration that leads to one within a few moves. -/
def watch : List Cls :=
  [(.C, [false, true, true], [true, true, true, false, true, false, false, false, true]),
   (.C, [false, true, true], [true, true, true, false, true, false, false, true, false, true]),
   (.C, [false, true, true], [true, true, true, false, true, false, true, false, true]),
   (.C, [false, true, true], [true, true, true, false, true, false, true, true, false, true]),
   (.C, [false, true, true], [true, true, true, false, true, true, false, true]),
   (.C, [false, false, true], [true, true, true, false, false, false, false, false, true]),
   (.C, [false, false, true], [true, true, true, false, false, false, false, true, false, true]),
   (.C, [false, false, true], [true, true, true, false, false, false, true, false, true]),
   (.C, [false, false, true], [true, true, true, false, false, false, true, true, false, true]),
   (.C, [false, false, true], [true, true, true, false, false, true, false, true]),
   (.C, [false, false, true], [false, true, true, false, true, false, false, false, true]),
   (.C, [false, false, true], [false, true, true, false, true, false, false, true, false, true]),
   (.C, [false, false, true], [false, true, true, false, true, false, true, false, true]),
   (.C, [false, false, true], [false, true, true, false, true, false, true, true, false, true]),
   (.C, [false, false, true], [false, true, true, false, true, true, false, true]),
   (.C, [false, false, false, true], [true, true, false, false, false, false, false, true]),
   (.C, [false, false, false, true], [true, true, false, false, false, false, true, false, true]),
   (.C, [false, false, false, true], [true, true, false, false, false, true, false, true]),
   (.C, [false, false, false, true], [true, true, false, false, false, true, true, false, true]),
   (.C, [false, false, false, true], [true, true, false, false, true, false, true]),
   (.C, [false, false, false, false, true], [true, false, false, false, false, false, true]),
   (.C, [false, false, false, false, true], [true, false, false, false, false, true, false, true]),
   (.C, [false, false, false, false, true], [true, false, false, false, true, false, true]),
   (.C, [false, false, false, false, true], [true, false, false, false, true, true, false, true]),
   (.C, [false, false, false, false, true], [true, false, false, true, false, true]),
   (.C, [false, false, false, false, false, true], [false, false, false, false, false, true]),
   (.C, [false, false, false, false, false, true], [false, false, false, false, true, false, true]),
   (.C, [false, false, false, false, false, true], [false, false, false, true, false, true]),
   (.C, [false, false, false, false, false, true], [false, false, false, true, true, false, true]),
   (.C, [false, false, false, false, false, true], [false, false, true, false, true])]

/-- Nothing on the watch list. -/
def Free (s : St) (L R : Tape) : Prop :=
  ∀ p ∈ watch, p.1 = s → ¬ ∃ L' R', L = app p.2.1 L' ∧ R = app p.2.2 R'

/-- Two lists differ at a place that both of them have. -/
def clash : List Bool → List Bool → Bool
  | a :: p, b :: l => a != b || clash p l
  | _, _ => false

theorem clash_spec : ∀ {p l : List Bool}, clash p l = true → ∀ (X Y : Tape), app l X ≠ app p Y
  | a :: p, b :: l, h, X, Y, e => by
    have e0 : b = a := congrFun e 0
    have e1 : app l X = app p Y := by funext i; exact congrFun e (i + 1)
    simp only [clash, Bool.or_eq_true, bne_iff_ne] at h
    exact h.elim (fun n => n e0.symm) (fun h => clash_spec h X Y e1)
  | [], _, h, _, _, _ => by simp [clash] at h
  | _ :: _, [], h, _, _, _ => by simp [clash] at h

def free (s : St) (l r : List Bool) : Bool :=
  watch.all fun p => p.1 != s || clash p.2.1 l || clash p.2.2 r

theorem free_spec {s : St} {l r : List Bool} (h : free s l r = true) (L R : Tape) : Free s (app l L) (app r R) := by
  intro p hp hs ⟨L', R', e, e'⟩
  have := List.all_eq_true.1 h p hp
  simp only [Bool.or_eq_true, bne_iff_ne] at this
  rcases this with (n | h1) | h2
  · exact n hs
  · exact clash_spec h1 _ _ e
  · exact clash_spec h2 _ _ e'

/-- The known cells show one of the listed patterns. -/
def shows (ps : List Cls) (s : St) (l r : List Bool) : Bool :=
  ps.any fun p => p.1 == s && isPre p.2.1 l && isPre p.2.2 r

theorem shows_spec {ps : List Cls} {s : St} {l r : List Bool} (h : shows ps s l r = true) (L R : Tape) :
    ∃ p ∈ ps, p.1 = s ∧ ∃ L' R', app l L = app p.2.1 L' ∧ app r R = app p.2.2 R' := by
  simp only [shows, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨p, hp, ⟨hs, h1⟩, h2⟩ := h
  obtain ⟨q, hq⟩ := isPre_spec h1
  obtain ⟨q', hq'⟩ := isPre_spec h2
  exact ⟨p, hp, hs, app q L, app q' R, by rw [app_app, ← hq], by rw [app_app, ← hq']⟩

/-- The known cells lie in a class, both sides are clean, and nothing is on the watch list. -/
def arrived (s : St) (l₀ l r₀ r : List Bool) : Bool :=
  free s l r && marks.any fun q => q.1 == s && isPre q.2.1 l && isPre q.2.2 r && (kept l₀ l && kept r₀ (r.drop (off q)))

/-- Which unknown cell to look at next, if any (`true` for the stored side).  Only a guide, as in `Fork.lean`. -/
def ask (first : Bool) (s : St) (l₀ l r₀ r : List Bool) : Option Bool :=
  let here := shows marks s l r
  if first || here then
    if !first && !((low l).length == 3 && low l == low l₀) then some true
    else if !first && !(decide (4 ≤ r.length) && (low r₀).length == 3 && low r == low r₀) then some false
    else
      match (watch ++ if first then sources else []).find? fun p => p.1 == s && !clash p.2.1 l && !clash p.2.2 r with
      | none => none
      | some p => if isPre p.2.2 r then (if isPre p.2.1 l then none else some true) else some false
  else none

/-- Like `Both.follow`, with nothing on the watch list at the start. -/
def follow : Nat → Bool → St → List Bool → List Bool → List Bool → List Bool → Bool
  | 0, _, _, _, _, _, _ => false
  | n + 1, first, s, l₀, l, r₀, r =>
    let left := fun (_ : Unit) =>
      [false, true].all fun b => !clean (l₀ ++ [b]) || follow n first s (l₀ ++ [b]) (l ++ [b]) r₀ r
    let right := fun (_ : Unit) =>
      [false, true].all fun b => !clean (r₀ ++ [b]) || follow n first s l₀ l (r₀ ++ [b]) (r ++ [b])
    if !first && arrived s l₀ l r₀ r then true
    else if first && shows watch s l r then true
    else if shows sources s l r then true
    else match ask first s l₀ l r₀ r with
    | some true => left ()
    | some false => right ()
    | none =>
      match r with
      | [] => right ()
      | a :: r' =>
        match tr s a with
        | none => false
        | some (w, true, t) => follow n false t l₀ (w :: l) r₀ r'
        | some (w, false, t) =>
          match l with
          | [] => left ()
          | b :: l' => follow n false t l₀ l' r₀ (b :: w :: r')

/-- In a class, with both sides clean and nothing on the watch list. -/
def Inv (c : Config) : Prop :=
  ∃ q ∈ marks, ∃ L R, c = view q.1 (app q.2.1 L) (app q.2.2 R) ∧ Clean (app q.2.1 L) ∧
    Clean (app (q.2.2.drop (off q)) R) ∧ Free q.1 (app q.2.1 L) (app q.2.2 R)

/-- From `c` the machine comes to a source, or to a class (after a step, if `first`). -/
def Goes (first : Bool) (c : Config) : Prop :=
  (∃ n c', steps n c = some c' ∧ Source c') ∨ ∃ n c', steps n c = some c' ∧ Inv c' ∧ (first = true → 0 < n)

theorem Goes.step {first : Bool} {c c' : Config} (h : step c = some c') (g : Goes false c') : Goes first c := by
  have h1 : steps 1 c = some c' := steps_succ_of_step trans 0 h
  rcases g with ⟨n, d, e, b⟩ | ⟨n, d, e, i, _⟩
  · exact .inl ⟨1 + n, d, steps_seq trans h1 e, b⟩
  · exact .inr ⟨1 + n, d, steps_seq trans h1 e, i, fun _ => by omega⟩

theorem off_le : ∀ q ∈ marks, off q ≤ q.2.2.length := by decide

theorem arrived_inv {s : St} {l₀ l r₀ r : List Bool} (h : arrived s l₀ l r₀ r = true) (L R : Tape)
    (hL : Clean (app l₀ L)) (hR : Clean (app r₀ R)) : Inv (view s (app l L) (app r R)) := by
  simp only [arrived, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨hf, q, hq, ⟨⟨hs, h1⟩, h2⟩, h3, h4⟩ := h
  have cl := kept_clean h3 hL
  have cr := kept_clean h4 hR
  have fr := free_spec hf L R
  obtain ⟨p, hp⟩ := isPre_spec h1
  obtain ⟨p', hp'⟩ := isPre_spec h2
  refine ⟨q, hq, app p L, app p' R, ?_, ?_, ?_, ?_⟩
  · rw [app_app, app_app, ← hp, ← hp', hs]
  · rw [app_app, ← hp]; exact cl
  · rw [app_app, ← List.drop_append_of_le_length (off_le q hq), ← hp']; exact cr
  · rw [app_app, app_app, ← hp, ← hp', hs]; exact fr

theorem follow_sound : ∀ (n : Nat) (first : Bool) (s : St) (l₀ l r₀ r : List Bool), follow n first s l₀ l r₀ r = true →
    ∀ L R, Clean (app l₀ L) → Clean (app r₀ R) → (first = true → Free s (app l L) (app r R)) →
      Goes first (view s (app l L) (app r R))
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, first, s, l₀, l, r₀, r, h => by
    intro L R hL hR hF
    have left : ([false, true].all fun b => !clean (l₀ ++ [b]) || follow n first s (l₀ ++ [b]) (l ++ [b]) r₀ r) = true →
        Goes first (view s (app l L) (app r R)) := by
      intro h
      have hb := List.all_eq_true.1 h (L 0) (by cases L 0 <;> simp)
      rw [← app_snoc l₀ L] at hL
      rw [hL.clean, Bool.not_true, Bool.false_or] at hb
      have g := follow_sound n _ _ _ _ _ _ hb (tail L) R hL hR (by rw [app_snoc]; exact hF)
      rwa [app_snoc] at g
    have right : ([false, true].all fun b => !clean (r₀ ++ [b]) || follow n first s l₀ l (r₀ ++ [b]) (r ++ [b])) = true →
        Goes first (view s (app l L) (app r R)) := by
      intro h
      have hb := List.all_eq_true.1 h (R 0) (by cases R 0 <;> simp)
      rw [← app_snoc r₀ R] at hR
      rw [hR.clean, Bool.not_true, Bool.false_or] at hb
      have g := follow_sound n _ _ _ _ _ _ hb L (tail R) hL hR (by rw [app_snoc]; exact hF)
      rwa [app_snoc] at g
    have no : ∀ {p : Prop}, false = true → p := fun h => by cases h
    simp only [follow] at h
    split at h
    · rename_i ha
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
      exact .inr ⟨0, _, rfl, arrived_inv ha.2 L R hL hR, fun hf => by rw [ha.1] at hf; cases hf⟩
    · split at h
      · rename_i hw
        simp only [Bool.and_eq_true] at hw
        obtain ⟨p, hp, hs, e⟩ := shows_spec hw.2 L R
        exact absurd e (hF hw.1 p hp hs)
      · split at h
        · rename_i hb
          obtain ⟨p, hp, hs, L', R', e, e'⟩ := shows_spec hb L R
          exact .inl ⟨0, _, rfl, p, hp, L', R', by rw [e, e', hs]⟩
        · split at h
          · exact left h
          · exact right h
          · cases r with
            | nil => exact right h
            | cons a r' =>
              cases ht : tr s a with
              | none => simp [ht] at h
              | some x =>
                obtain ⟨w, d, t⟩ := x
                cases d with
                | true =>
                  simp only [ht] at h
                  exact .step (step_push ht (app l L) (app r' R)) (follow_sound n _ _ _ _ _ _ h L R hL hR no)
                | false =>
                  cases l with
                  | nil => simp only [ht] at h; exact left h
                  | cons b l' =>
                    simp only [ht] at h
                    exact .step (step_pop ht b (app l' L) (app r' R)) (follow_sound n _ _ _ _ _ _ h L R hL hR no)

/-- The check of all classes, by the kernel. -/
theorem marks_ok : (marks.all fun q => follow 300 true q.1 q.2.1 q.2.1 (q.2.2.drop (off q)) q.2.2) = true := by
  decide +kernel

/-! ## The theorems -/

/-- **One round.**  From a class, with both sides clean and nothing on the watch list, the machine comes to a source, or,
after at least one step, to such a configuration again. -/
theorem round {c : Config} (h : Inv c) : Goes true c := by
  obtain ⟨q, hq, L, R, rfl, hL, hR, hF⟩ := h
  exact follow_sound _ _ _ _ _ _ _ (List.all_eq_true.1 marks_ok q hq) L R hL hR (fun _ => hF)

/-- From such a configuration the machine never halts if it never comes to a source. -/
theorem never_halts_of_inv {c : Config} (h : Inv c) (hf : ∀ n c', steps n c = some c' → ¬ Source c') :
    ¬ Halts trans c := by
  refine not_halts_of_forall trans (forall_of_unbounded trans (fun m => ∃ d, steps m c = some d) (fun k => ?_)
    (fun _ hm => hm))
  have : ∃ m, k ≤ m ∧ ∃ d, steps m c = some d ∧ Inv d := by
    induction k with
    | zero => exact ⟨0, Nat.le_refl _, c, rfl, h⟩
    | succ k ih =>
      obtain ⟨m, hm, d, e, i⟩ := ih
      rcases round i with ⟨n, d', e', b⟩ | ⟨n, d', e', i', hn⟩
      · exact absurd b (hf _ _ (steps_seq trans e e'))
      · exact ⟨m + n, by have := hn rfl; omega, d', steps_seq trans e e', i'⟩
  obtain ⟨m, hm, d, e, _⟩ := this
  exact ⟨m, hm, d, e⟩

theorem blank_app : blank = app [false, false, false] (app [false, false, false] blank) := by simp [cons_false_blank]

/-- After two steps from blank tape the machine is in a class, with both sides clean and nothing on the watch list. -/
theorem init_inv : ∃ m c, steps m init = some c ∧ Inv c := by
  refine ⟨2, view .C blank (app [false, true, true, false, false, false, false, false] blank), ?_, (.C, [false, false, false], []), by decide, app [false, false, false] blank,
    app [false, true, true, false, false, false, false, false] blank, ?_, ?_, ?_, ?_⟩
  · change some _ = some _
    congr 1 <;> simp only [view, Cfg.mk.injEq, and_true]
    all_goals first
      | trivial
      | (constructor <;> funext i <;> rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl)
      | (funext i; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl)
  · exact congrArg (fun X => view .C X (app [false, true, true, false, false, false, false, false] blank)) blank_app
  · exact blank_app ▸ clean_blank
  · intro i
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl
  · exact free_spec (l := [false, false, false, false, false, false]) (r := [false, true, true, false, false, false, false, false]) (by decide) blank blank

/-- **If the run from blank tape has no source, the machine never halts.** -/
theorem never_halts_of_no_source (h : ∀ n c, steps n init = some c → ¬ Source c) : ¬ HaltsFromBlank := by
  obtain ⟨m, c, e, i⟩ := init_inv
  exact fun hh => never_halts_of_inv i (fun n c' e' => h (m + n) c' (steps_seq trans e e'))
    ((halts_iff_of_steps' trans e).1 hh)

/-- **A halt needs a source**: if the machine halts from blank tape, it is at a source at some time. -/
theorem halt_needs_source (h : HaltsFromBlank) : ∃ n c, steps n init = some c ∧ Source c :=
  Classical.byContradiction fun hn => never_halts_of_no_source (fun n c e d => hn ⟨n, c, e, d⟩) h

/-- The machine can halt after a source: with `110100101` stored just before the head and `0110100` from the head's cell on,
it is at a source after 3 steps, and it halts after 107 steps, whatever else is on the tape. -/
theorem source_can_halt (L R : Tape) :
    (∃ c, steps 3 (view .C (app [true, false, true, false, false, true, false, true, true] L) (app [false, true, true, false, true, false, false] R)) = some c ∧ Source c) ∧
    Halts trans (view .C (app [true, false, true, false, false, true, false, true, true] L) (app [false, true, true, false, true, false, false] R)) :=
  ⟨⟨_, rfl, (.D, [false, true, false, false, true, false, true, true], [true, false, false, true, false]), by decide, L, app [true, false, false] R, rfl⟩, ⟨107, _, rfl, rfl⟩⟩

end H112382.Source
