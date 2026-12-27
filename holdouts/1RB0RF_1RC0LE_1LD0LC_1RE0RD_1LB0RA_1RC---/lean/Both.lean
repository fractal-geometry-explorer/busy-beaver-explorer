import Fork

/-!
# 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---: both sides stay clean, and five dangerous words

Written by hand, on top of `Fork.lean` (the stored side, `Clean`, forks and `classes` are defined there).

The side of the tape that the head has not read yet stays clean too: read from the head outward, it has no `111` and no
`0011` (a `111` that starts at the head's cell of a mark `1110` does not count).  With this, only five beginnings of the
word after the `1110` of a fork are dangerous: `10001`, `100101`, `10101`, `101101` and `1101` (`danger`).

* `round`: from every configuration of the 60 `classes` with both sides clean the machine comes to such a configuration
  again, or to a dangerous fork, after at least one step.  Neither side of the tape is bounded.
* `halt_needs_danger`: if the machine halts from blank tape, it comes to a dangerous fork before.
* `never_halts_of_no_danger`: if the run from blank tape has no dangerous fork, the machine never halts.
* `danger_can_halt`: some dangerous forks do halt, after 99 and 83 steps, whatever else is on the tape.

That the run has no dangerous fork is measured, not proved.  The twin 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- has the same
theorems in a mirror.
-/

namespace H112382.Both

open TM Fork

set_option maxRecDepth 20000

/-- The dangerous beginnings of the word after the `1110` of a fork. -/
def danger : List (List Bool) :=
  [[true, false, false, false, true], [true, false, false, true, false, true], [true, false, true, false, true],
   [true, false, true, true, false, true], [true, true, false, true]]

/-- A fork with a dangerous word. -/
def Danger (c : Config) : Prop := ∃ w ∈ danger, ∃ L R, c = forkAt L (app w R)

/-- For the class `1110` cleanness starts one cell after the head, for all others at the head's cell. -/
def off (q : Cls) : Nat := if q == (.C, [], [true, true, true, false]) then 1 else 0

/-- `l` is clean and still has the last three known cells of `l₀`. -/
def kept (l₀ l : List Bool) : Bool := (low l).length == 3 && low l == low l₀ && clean l

theorem kept_clean {l₀ l : List Bool} (h : kept l₀ l = true) {L : Tape} (hL : Clean (app l₀ L)) : Clean (app l L) := by
  simp only [kept, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h3, h4⟩, h5⟩ := h
  have e : l = l.take (l.length - 3) ++ low l := (List.take_append_drop _ _).symm
  have e₀ : l₀ = l₀.take (l₀.length - 3) ++ low l₀ := (List.take_append_drop _ _).symm
  rw [e₀, ← app_app, ← h4] at hL
  have hd := hL.drop
  generalize low l = t at e h3 hd
  match t, h3 with
  | [x, y, z], _ =>
    rw [e] at h5 ⊢
    exact clean_app _ h5 hd

/-- The known cells lie in a class, and both sides are clean. -/
def arrived (s : St) (l₀ l r₀ r : List Bool) : Bool :=
  classes.any fun q => q.1 == s && isPre q.2.1 l && isPre q.2.2 r && (kept l₀ l && kept r₀ (r.drop (off q)))

def isDanger (s : St) (l r : List Bool) : Bool :=
  s == .C && isPre [false, true, true] l && isPre [true, true, true, false] r && danger.any fun w => isPre w (r.drop 4)

/-- Which unknown cell to look at next, if any (`true` for the stored side).  Only a guide, as in `Fork.lean`. -/
def ask (first : Bool) (s : St) (l₀ l r₀ r : List Bool) : Option Bool :=
  if !first && inClass s l r && !((low l).length == 3 && low l == low l₀) then some true
  else if !first && inClass s l r && !(decide (4 ≤ r.length) && (low r₀).length == 3 && low r == low r₀) then some false
  else if s == .C && isPre [true, true, true, false] r then
    if decide (l.length < 3) && isPre l [false, true, true] then some true
    else if isPre [false, true, true] l && danger.any (fun w => isPre (r.drop 4) w) then some false
    else none
  else none

/-- Like `Fork.follow`, with both sides clean at the start.  `r₀` is what the known cells of the unread side were at the
start, from the cell on where cleanness begins. -/
def follow : Nat → Bool → St → List Bool → List Bool → List Bool → List Bool → Bool
  | 0, _, _, _, _, _, _ => false
  | n + 1, first, s, l₀, l, r₀, r =>
    let left := fun (_ : Unit) =>
      [false, true].all fun b => !clean (l₀ ++ [b]) || follow n first s (l₀ ++ [b]) (l ++ [b]) r₀ r
    let right := fun (_ : Unit) =>
      [false, true].all fun b => !clean (r₀ ++ [b]) || follow n first s l₀ l (r₀ ++ [b]) (r ++ [b])
    if !first && arrived s l₀ l r₀ r then true
    else if isDanger s l r then true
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

/-- In a class, with both sides clean. -/
def Inv (c : Config) : Prop :=
  ∃ q ∈ classes, ∃ L R, c = view q.1 (app q.2.1 L) (app q.2.2 R) ∧ Clean (app q.2.1 L) ∧
    Clean (app (q.2.2.drop (off q)) R)

/-- From `c` the machine comes to a dangerous fork, or to a class (after a step, if `first`). -/
def Goes (first : Bool) (c : Config) : Prop :=
  (∃ n c', steps n c = some c' ∧ Danger c') ∨ ∃ n c', steps n c = some c' ∧ Inv c' ∧ (first = true → 0 < n)

theorem Goes.step {first : Bool} {c c' : Config} (h : step c = some c') (g : Goes false c') : Goes first c := by
  have h1 : steps 1 c = some c' := steps_succ_of_step trans 0 h
  rcases g with ⟨n, d, e, b⟩ | ⟨n, d, e, i, _⟩
  · exact .inl ⟨1 + n, d, steps_seq trans h1 e, b⟩
  · exact .inr ⟨1 + n, d, steps_seq trans h1 e, i, fun _ => by omega⟩

theorem off_le : ∀ q ∈ classes, off q ≤ q.2.2.length := by decide

theorem arrived_inv {s : St} {l₀ l r₀ r : List Bool} (h : arrived s l₀ l r₀ r = true) (L R : Tape)
    (hL : Clean (app l₀ L)) (hR : Clean (app r₀ R)) : Inv (view s (app l L) (app r R)) := by
  simp only [arrived, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨q, hq, ⟨⟨hs, h1⟩, h2⟩, h3, h4⟩ := h
  have cl := kept_clean h3 hL
  have cr := kept_clean h4 hR
  obtain ⟨p, hp⟩ := isPre_spec h1
  obtain ⟨p', hp'⟩ := isPre_spec h2
  refine ⟨q, hq, app p L, app p' R, ?_, ?_, ?_⟩
  · rw [app_app, app_app, ← hp, ← hp', hs]
  · rw [app_app, ← hp]; exact cl
  · rw [app_app, ← List.drop_append_of_le_length (off_le q hq), ← hp']; exact cr

theorem isDanger_spec {s : St} {l r : List Bool} (h : isDanger s l r = true) (L R : Tape) :
    Danger (view s (app l L) (app r R)) := by
  simp only [isDanger, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨rfl, h1⟩, h2⟩, w, hw, h3⟩ := h
  obtain ⟨p, rfl⟩ := isPre_spec h1
  obtain ⟨p', rfl⟩ := isPre_spec h2
  obtain ⟨p'', h4⟩ := isPre_spec h3
  have h5 : p' = w ++ p'' := h4
  subst h5
  exact ⟨w, hw, app p L, app p'' R, by rw [forkAt, app_app, app_app, app_app, List.append_assoc]⟩

theorem follow_sound : ∀ (n : Nat) (first : Bool) (s : St) (l₀ l r₀ r : List Bool), follow n first s l₀ l r₀ r = true →
    ∀ L R, Clean (app l₀ L) → Clean (app r₀ R) → Goes first (view s (app l L) (app r R))
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, first, s, l₀, l, r₀, r, h => by
    intro L R hL hR
    have left : ([false, true].all fun b => !clean (l₀ ++ [b]) || follow n first s (l₀ ++ [b]) (l ++ [b]) r₀ r) = true →
        Goes first (view s (app l L) (app r R)) := by
      intro h
      have hb := List.all_eq_true.1 h (L 0) (by cases L 0 <;> simp)
      rw [← app_snoc l₀ L] at hL
      rw [hL.clean, Bool.not_true, Bool.false_or] at hb
      have g := follow_sound n _ _ _ _ _ _ hb (tail L) R hL hR
      rwa [app_snoc] at g
    have right : ([false, true].all fun b => !clean (r₀ ++ [b]) || follow n first s l₀ l (r₀ ++ [b]) (r ++ [b])) = true →
        Goes first (view s (app l L) (app r R)) := by
      intro h
      have hb := List.all_eq_true.1 h (R 0) (by cases R 0 <;> simp)
      rw [← app_snoc r₀ R] at hR
      rw [hR.clean, Bool.not_true, Bool.false_or] at hb
      have g := follow_sound n _ _ _ _ _ _ hb L (tail R) hL hR
      rwa [app_snoc] at g
    simp only [follow] at h
    split at h
    · rename_i ha
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
      exact .inr ⟨0, _, rfl, arrived_inv ha.2 L R hL hR, fun hf => by rw [ha.1] at hf; cases hf⟩
    · split at h
      · rename_i hb
        exact .inl ⟨0, _, rfl, isDanger_spec hb L R⟩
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
                exact .step (step_push ht (app l L) (app r' R)) (follow_sound n _ _ _ _ _ _ h L R hL hR)
              | false =>
                cases l with
                | nil => simp only [ht] at h; exact left h
                | cons b l' =>
                  simp only [ht] at h
                  exact .step (step_pop ht b (app l' L) (app r' R)) (follow_sound n _ _ _ _ _ _ h L R hL hR)

/-- The check of all classes, by the kernel. -/
theorem classes_ok : (classes.all fun q => follow 200 true q.1 q.2.1 q.2.1 (q.2.2.drop (off q)) q.2.2) = true := by
  decide +kernel

/-- **One round.**  From a class with both sides clean the machine comes to a dangerous fork, or, after at least one
step, to a class with both sides clean again. -/
theorem round {c : Config} (h : Inv c) : Goes true c := by
  obtain ⟨q, hq, L, R, rfl, hL, hR⟩ := h
  exact follow_sound _ _ _ _ _ _ _ (List.all_eq_true.1 classes_ok q hq) L R hL hR

/-- From a class with both sides clean, the machine never halts if it never comes to a dangerous fork. -/
theorem never_halts_of_inv {c : Config} (h : Inv c) (hf : ∀ n c', steps n c = some c' → ¬ Danger c') :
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

theorem clean_start : Clean (app [false, true, true] blank) := by
  intro i
  rcases i with _ | _ | _ | i <;> rfl

/-- After two steps from blank tape the machine is in a class, with both sides clean. -/
theorem init_inv : ∃ m c, steps m init = some c ∧ Inv c := by
  refine ⟨2, view .C blank (app [false, true, true] blank), ?_, (.C, [false, false, false], []), by decide, blank, app [false, true, true] blank, ?_, ?_, clean_start⟩
  · change some _ = some _
    congr 1
    simp only [view, Cfg.mk.injEq, and_true]
    constructor <;> funext i <;> rcases i with _ | _ | _ | i <;> rfl
  · exact congrArg (fun X => view .C X (app [false, true, true] blank))
      (show blank = app [false, false, false] blank by simp [cons_false_blank])
  · rw [show app [false, false, false] blank = blank by simp [cons_false_blank]]; exact clean_blank

/-- **If the run from blank tape has no dangerous fork, the machine never halts.** -/
theorem never_halts_of_no_danger (h : ∀ n c, steps n init = some c → ¬ Danger c) : ¬ HaltsFromBlank := by
  obtain ⟨m, c, e, i⟩ := init_inv
  exact fun hh => never_halts_of_inv i (fun n c' e' => h (m + n) c' (steps_seq trans e e'))
    ((halts_iff_of_steps' trans e).1 hh)

/-- **A halt needs a dangerous fork**: if the machine halts from blank tape, it is at one at some time. -/
theorem halt_needs_danger (h : HaltsFromBlank) : ∃ n c, steps n init = some c ∧ Danger c :=
  Classical.byContradiction fun hn => never_halts_of_no_danger (fun n c e d => hn ⟨n, c, e, d⟩) h

/-- Two dangerous forks that halt, whatever else is on the tape: the words `100010100` and `110101100`. -/
theorem danger_can_halt (L R : Tape) :
    Halts trans (forkAt L (app [true, false, false, false, true, false, true, false, false] R)) ∧
    Halts trans (forkAt L (app [true, true, false, true, false, true, true, false, false] R)) :=
  ⟨⟨99, _, rfl, rfl⟩, ⟨83, _, rfl, rfl⟩⟩

end H112382.Both
