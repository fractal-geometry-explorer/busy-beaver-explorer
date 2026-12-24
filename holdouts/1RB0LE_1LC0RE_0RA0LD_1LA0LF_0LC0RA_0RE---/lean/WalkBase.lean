import StageReduction

/-! # Reaching an event through the left words: definitions and the increment

For `Walk.lean`, which is generated.  `RE c`: the run from `c` reaches an event (`Ev`).  `Good us`: the left words `us` are
digits and separators up to a top.  On such words an increment is always defined and keeps the number of separators
(`linc_total`), which is why the walk ends. -/

namespace H43701
open TM

/-- An event is reached. -/
def RE (c : Config) : Prop := ∃ t c', steps t c = some c' ∧ Ev c'

theorem RE.of {t : Nat} {c c' : Config} (h : steps t c = some c') (H : RE c') : RE c := by
  obtain ⟨s, d, e, v⟩ := H
  exact ⟨t + s, d, steps_seq trans h e, v⟩

/-- What follows the `0 11` of an event: zero digits of Q, then `01`. -/
inductive ER : Tape → Prop where
  | done (B : Tape) : ER (cons false (cons true B))
  | zero {s : Tape} : ER s → ER (cons false (cons false (cons false (cons true s))))

theorem ER.enc {s : Tape} (h : ER s) : ∃ (w : List Bool) (B : Tape), s = enc qd w (cons false (cons true B)) := by
  induction h with
  | done B => exact ⟨[], B, rfl⟩
  | zero _ ih => obtain ⟨w, B, e⟩ := ih; exact ⟨false :: w, B, by rw [e]; rfl⟩

theorem ER.run {s : Tape} (h : ER s) : ∀ n, ER (rep n [false, false, false, true] s)
  | 0 => h
  | n + 1 => ER.zero (ER.run h n)

theorem ER.ev {L s : Tape} (h : ER s) : Ev ⟨cons false L, cons false (cons true (cons true s)), .A⟩ := by
  obtain ⟨w, B, rfl⟩ := h.enc
  exact ⟨L, B, [.rest], [], [], (w, []), rfl⟩

theorem RE.ev {L s : Tape} (h : ER s) : RE ⟨cons false L, cons false (cons true (cons true s)), .A⟩ :=
  ⟨0, _, rfl, h.ev⟩

/-- Closes a goal `RE c` when `c` is an event as it stands. -/
macro "ev_tac" : tactic => `(tactic| (refine RE.ev ?_; repeat first | exact ER.done _ | refine ER.zero ?_ | refine ER.run ?_ _))

/-- Left words: digits and separators up to the top. -/
def Good : List LU → Prop
  | .top :: _ => True
  | .d0 :: r => Good r
  | .d1 :: r => Good r
  | .d2 :: r => Good r
  | .sep :: r => Good r
  | _ => False

/-- The separators below the top. -/
def seps : List LU → Nat
  | .d0 :: r => seps r
  | .d1 :: r => seps r
  | .d2 :: r => seps r
  | .sep :: r => seps r + 1
  | _ => 0

theorem linc_mono : ∀ (m : Nat) (us v : List LU), linc m us = some v → linc (m + 1) us = some v := by
  intro m
  induction m with
  | zero => intro us v h; simp [linc] at h
  | succ m ih =>
    intro us v h
    match us with
    | [] => simp [linc] at h
    | .d0 :: r => simpa [linc] using h
    | .d1 :: r => simpa [linc] using h
    | .top :: r => simpa [linc] using h
    | .rest :: r => simp [linc] at h
    | .d2 :: r =>
      cases e : linc m r with
      | none => simp [linc, e] at h
      | some a => simp only [linc, e] at h; rw [linc]; simp only [ih _ _ e]; exact h
    | .sep :: r =>
      cases e : linc m r with
      | none => simp [linc, e] at h
      | some a =>
        cases e2 : linc m a with
        | none => simp [linc, e, e2] at h
        | some b => simp only [linc, e, e2] at h; rw [linc]; simp only [ih _ _ e, ih _ _ e2]; exact h

theorem linc_le {m k : Nat} {us v : List LU} (h : linc m us = some v) : linc (m + k) us = some v := by
  induction k with
  | zero => exact h
  | succ k ih => exact linc_mono _ _ _ ih

/-- On left words with a top an increment is always defined, and keeps the number of separators. -/
theorem linc_total : ∀ (s : Nat) (us : List LU), Good us → seps us = s →
    ∃ m v, linc m us = some v ∧ Good v ∧ seps v = s := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s IH =>
    intro us
    induction us with
    | nil => intro g; exact absurd g id
    | cons u r ihr =>
      intro g hs
      cases u with
      | d0 => exact ⟨1, _, rfl, g, hs⟩
      | d1 => exact ⟨1, _, rfl, g, hs⟩
      | top => exact ⟨1, _, rfl, trivial, hs⟩
      | rest => exact absurd g id
      | d2 =>
        obtain ⟨m, v, h, gv, sv⟩ := ihr g hs
        exact ⟨m + 1, .d0 :: v, by simp [linc, h], gv, sv⟩
      | sep =>
        have hs' : seps r + 1 = s := hs
        obtain ⟨m, v, h, gv, sv⟩ := IH (seps r) (by omega) r g rfl
        obtain ⟨m2, v2, h2, gv2, sv2⟩ := IH (seps r) (by omega) v gv sv
        refine ⟨m + m2 + 1, .sep :: v2, ?_, gv2, by show seps v2 + 1 = s; omega⟩
        have a := linc_le (k := m2) h
        have b := linc_le (k := m) h2
        rw [Nat.add_comm m2 m] at b
        simp [linc, a, b]

/-- An event reached from state C on a 0 is reached from the configuration one step later. -/
theorem RE.back {L R : Tape} (H : RE ⟨L, cons false R, .C⟩) : RE ⟨cons false L, R, .A⟩ := by
  obtain ⟨t, d, e, v⟩ := H
  cases t with
  | zero =>
    cases Option.some.inj e
    obtain ⟨_, _, _, _, _, _, h⟩ := v
    cases congrArg TM.Cfg.st h
  | succ t => exact ⟨t, d, e, v⟩

/-- The digits before the first separator or the top. -/
def blk : List LU → Nat
  | .d0 :: r => blk r + 1
  | .d1 :: r => blk r + 1
  | .d2 :: r => blk r + 1
  | _ => 0

/-- Zero digits up to the top. -/
inductive Zeros : List LU → Prop where
  | top (r : List LU) : Zeros (.top :: r)
  | d0 {r : List LU} : Zeros r → Zeros (.d0 :: r)

/-- An increment keeps the length of the first block of digits, or leaves zero digits only. -/
theorem linc_blk (us : List LU) : Good us →
    ∃ m v, linc m us = some v ∧ Good v ∧ seps v = seps us ∧ (blk v = blk us ∨ Zeros v) := by
  induction us with
  | nil => intro g; exact absurd g id
  | cons u r ihr =>
    intro g
    cases u with
    | d0 => exact ⟨1, _, rfl, g, rfl, Or.inl rfl⟩
    | d1 => exact ⟨1, _, rfl, g, rfl, Or.inl rfl⟩
    | top => exact ⟨1, _, rfl, trivial, rfl, Or.inr (.d0 (.top _))⟩
    | rest => exact absurd g id
    | d2 =>
      obtain ⟨m, v, h, gv, sv, b⟩ := ihr g
      exact ⟨m + 1, .d0 :: v, by simp [linc, h], gv, sv, b.imp (fun b => congrArg (· + 1) b) .d0⟩
    | sep =>
      obtain ⟨m, v, h, gv, sv⟩ := linc_total _ (.sep :: r) g rfl
      refine ⟨m, v, h, gv, sv, Or.inl ?_⟩
      cases m with
      | zero => simp [linc] at h
      | succ m =>
        cases e : linc m r with
        | none => simp [linc, e] at h
        | some a =>
          cases e2 : linc m a with
          | none => simp [linc, e, e2] at h
          | some b => simp only [linc, e, e2] at h; cases h; rfl

end H43701
