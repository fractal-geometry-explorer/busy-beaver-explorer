import Sweeps

/-!
# The run from blank tape, many visits at once

At a visit of the left end the tape is `0011111 (00111)^a X` with the head on its first cell (`Cf`).  `X` is kept as passed words `P` (nearest to the head's
turning place first) and the rest `R`.  One visit only needs the last few words of `P` (`visit1`).  Four kinds of jumps take many visits at once: two counters
(`count`), the pour (`pourJump`), words `10111` turned into zeros (`drains`) and any cycle of visits that eats equal words (`cycleOk`).  What the program
looks for is not proved, only that each move is right (`go_ok`).  Steps are counted from below, `8 n (2 a + n)` for `n` visits.
-/

namespace H180438

open TM TM.Chunk TM.WordRuns

/-- The head at the left end. -/
def Cf (a : Nat) (X : Tape) : Config := ⟨blank, app [false, false, true, true, true, true, true] (rep a [false, false, true, true, true] X), .D⟩

theorem visit_cf {X X' : Tape} (a : Nat) (h : Visit X X') : ReachGe trans (Cf a X) (Cf (a + 1) X') (16 * a + 8) := by
  obtain ⟨h₁, _, h₃⟩ := h
  let Z : Tape := app [true, true, false, true, false, true, true, false, true] blank
  let W : Tape := rep a [true, true, false, true, false] Z
  have s₁ : ReachGe trans (Cf a X) ⟨Z, rep a [false, false, true, true, true] X, .E⟩ 8 := ⟨17, by omega, rfl⟩
  have s₂ : steps (a * 5) ⟨Z, rep a [false, false, true, true, true] X, .E⟩ = some ⟨W, X, .E⟩ :=
    cross_r trans (u := []) (w := [false, false, true, true, true]) (v := [true, true, false, true, false]) (q := .E) (s := 5) (fun _ _ => rfl) a Z X
  have s₃ : ReachGe trans ⟨W, X, .E⟩ ⟨cons true W, tail X, .E⟩ 0 := ⟨1, by omega, by rw [eq_cons h₁]; rfl⟩
  have s₄ : ReachGe trans (at' true (cons true W) (cons true X') .C) ⟨W, app [true] (cons true X'), .C⟩ 0 := ⟨0, by omega, rfl⟩
  have s₅ : steps (a * 11) ⟨W, app [true] (cons true X'), .C⟩ = some ⟨Z, app [true] (rep a [true, false, false, true, true] (cons true X')), .C⟩ :=
    cross_l trans (u := [true]) (w := [true, true, false, true, false]) (v := [true, false, false, true, true]) (q := .C) (s := 11) (fun _ _ => rfl) a Z _
  have r := rep_rotate a [true] [false, false, true, true, true] [true, false, false, true, true] rfl X'
  simp only [app_cons, app_nil] at r
  rw [← r] at s₅
  have s₆ : ReachGe trans ⟨Z, app [true] (cons true (rep a [false, false, true, true, true] X')), .C⟩ (Cf (a + 1) X') 0 := ⟨16, by omega, rfl⟩
  exact ((((((s₁.trans trans (.of_steps trans s₂)).trans trans s₃).trans trans (h₃ _)).trans trans s₄).trans trans (.of_steps trans s₅)).trans trans s₆).mono
    trans (by omega)

theorem visits_cf {X' : Tape} : ∀ {n : Nat} {X : Tape} (a : Nat), Visits n X X' →
    ReachGe trans (Cf a X) (Cf (a + n) X') (8 * (n * (2 * a + n))) := by
  intro n
  induction n with
  | zero => intro X a h; cases h; exact (ReachGe.refl trans _).mono trans (by simp)
  | succ n ih =>
    intro X a h
    obtain ⟨Y, h₁, h₂⟩ := h
    have := (visit_cf a h₁).trans trans (ih (a + 1) h₂)
    rw [show a + 1 + n = a + (n + 1) by omega] at this
    refine this.mono trans ?_
    have e : (n + 1) * (2 * a + (n + 1)) = n * (2 * (a + 1) + n) + (2 * a + 1) := by
      simp only [Nat.mul_add, Nat.add_mul]; omega
    omega

/-! ## Passed words -/

abbrev Words := List (Tok × Nat)

def den : Words → Tape → Tape
  | [], X => X
  | (t, n) :: P, X => den P (rep n t.cells X)

theorem Visits.reps {X X' : Tape} {n : Nat} (t : Tok) (h : Visits n X X') : ∀ c : Nat, Visits n (rep c t.cells X) (rep c t.cells X') := by
  intro c
  induction c with
  | zero => exact h
  | succ c ih => exact ih.tok t

theorem Visits.deep {n : Nat} : ∀ {P : Words} {X X' : Tape}, Visits n X X' → Visits n (den P X) (den P X')
  | [], _, _, h => h
  | (t, c) :: P, _, _, h => Visits.deep (P := P) (h.reps t c)

def code (t : Tok) : Nat := enc t.cells

theorem dec_code (t : Tok) : dec (code t) = t.cells := dec_enc _

def push (t : Tok) (n : Nat) : Words → Words
  | (t', m) :: P => if t = t' then (t', m + n) :: P else (t, n) :: (t', m) :: P
  | [] => [(t, n)]

theorem push_ok (t : Tok) (n : Nat) (P : Words) (X : Tape) : den (push t n P) X = den P (rep n t.cells X) := by
  unfold push
  split
  · split
    · next h => subst h; simp only [den, rep_add]
    · rfl
  · rfl

/-- The last `k` passed words go over to the rest. -/
def pull : Nat → Words → Runs → Words × Runs
  | _, [], R => ([], R)
  | k, (t, n) :: P, R => if n < k then pull (k - n) P ((code t, n) :: R) else ((t, n - k) :: P, (code t, k) :: R)

theorem pull_ok : ∀ (P : Words) (k : Nat) (R : Runs) (X : Tape), den (pull k P R).1 (on (pull k P R).2 X) = den P (on R X) := by
  intro P
  induction P with
  | nil => intro k R X; rfl
  | cons p P ih =>
    intro k R X
    obtain ⟨t, n⟩ := p
    simp only [pull]
    split
    · rw [ih]; simp only [on, dec_code, den]
    · next h => simp only [den, on, dec_code, ← rep_add]; rw [show n - k + k = n by omega]

/-- The runs without a first cell 1. -/
def behead : Runs → Option Runs
  | [] => none
  | (_, 0) :: s => behead s
  | (w, n + 1) :: s =>
    match dec w with
    | true :: v =>
      let s := if n = 0 then s else (w, n) :: s
      some (if v.isEmpty then s else (enc v, 1) :: s)
    | _ => none

theorem behead_ok : ∀ {R R' : Runs}, behead R = some R' → ∀ X : Tape, on R X = cons true (on R' X) := by
  intro R
  induction R with
  | nil => intro R' h; simp [behead] at h
  | cons p R ih =>
    intro R' h X
    obtain ⟨w, n⟩ := p
    cases n with
    | zero => exact ih h X
    | succ n =>
      simp only [behead] at h
      split at h
      · next v hv =>
        cases h
        simp only [on, rep_succ, hv, app_cons]
        congr 1
        cases v with
        | nil => simp only [List.isEmpty_nil, ite_true, app_nil, on_less, hv]
        | cons b v => simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, on, dec_enc, rep_one, on_less, hv]
      · cases h

/-- Runs with some cells in front. -/
def mk (x : List Bool) (s : Runs) : Runs := if x.isEmpty then s else (enc x, 1) :: s

theorem mk_ok (x : List Bool) (s : Runs) (X : Tape) : on (mk x s) X = app x (on s X) := by
  cases x with
  | nil => rfl
  | cons a x => simp [mk, on, dec_enc]

/-- Is the run `w` after the cells `x` made of copies of `v`, `l` in each word? -/
def copies (v x : List Bool) (w : Nat) : Option Nat :=
  let l := w.log2 / v.length
  if x ++ dec w == pow l v ++ x then some l else none

theorem copies_ok {v x : List Bool} {w l : Nat} (h : copies v x w = some l) (n : Nat) (X : Tape) :
    app x (rep n (dec w) X) = rep (n * l) v (app x X) := by
  unfold copies at h
  simp only at h
  split at h
  · next e =>
    cases h
    rw [rep_rotate n x (dec w) _ (by simpa using e)]
    generalize app x X = Y
    induction n with
    | zero => simp
    | succ n ih => rw [rep_succ, ih, app_pow, Nat.succ_mul, Nat.add_comm, rep_add]
  · cases h

/-- Copies of `v` at the front of `x` and `s`: their number is added to `n`. -/
def eat (v : List Bool) : Nat → Nat → List Bool → Runs → Nat × List Bool × Runs
  | 0, n, x, s => (n, x, s)
  | fuel + 1, n, x, s =>
    if x.take v.length == v then eat v fuel (n + 1) (x.drop v.length) s
    else if v.length ≤ x.length then (n, x, s) else
    match s with
    | [] => (n, x, s)
    | (_, 0) :: s => eat v fuel n x s
    | (w, m + 1) :: s =>
      match copies v x w with
      | some l => eat v fuel (n + (m + 1) * l) x s
      | none => eat v fuel n (x ++ dec w) (if m = 0 then s else (w, m) :: s)

theorem app_take {x v : List Bool} (h : (x.take v.length == v) = true) (X : Tape) : app x X = app v (app (x.drop v.length) X) := by
  have := List.take_append_drop v.length x
  rw [show x.take v.length = v by simpa using h] at this
  rw [← app_append, this]

theorem eat_ok (v : List Bool) : ∀ (fuel n : Nat) (x : List Bool) (s : Runs) (X : Tape),
    rep (eat v fuel n x s).1 v (app (eat v fuel n x s).2.1 (on (eat v fuel n x s).2.2 X)) = rep n v (app x (on s X)) := by
  intro fuel
  induction fuel with
  | zero => intro n x s X; rfl
  | succ fuel ih =>
    intro n x s X
    simp only [eat]
    split
    · next h => rw [ih, app_take h, rep_add, rep_one]
    · split
      · rfl
      · split
        · rfl
        · exact ih _ _ _ _
        · split
          · next h => rw [ih, on, copies_ok h, rep_add]
          · rw [ih, on_less, app_append, on, rep_succ]

/-- Passed words at the front of `x` and `s` go over to `P`. -/
def absorb : Nat → Words → List Bool → Runs → Words × Runs
  | 0, P, x, s => (P, mk x s)
  | fuel + 1, P, x, s =>
    if x.take 3 == Tok.o.cells then absorb fuel (push .o 1 P) (x.drop 3) s
    else if x.take 5 == Tok.i.cells then absorb fuel (push .i 1 P) (x.drop 5) s
    else if x.take 6 == Tok.m.cells then absorb fuel (push .m 1 P) (x.drop 6) s
    else if x.take 4 == Tok.e.cells then absorb fuel (push .e 1 P) (x.drop 4) s
    else if 6 ≤ x.length then (P, mk x s) else
    match s with
    | [] => (P, mk x s)
    | (_, 0) :: s => absorb fuel P x s
    | (w, m + 1) :: s =>
      match copies Tok.o.cells x w with
      | some l => absorb fuel (push .o ((m + 1) * l) P) x s
      | none =>
      match copies Tok.i.cells x w with
      | some l => absorb fuel (push .i ((m + 1) * l) P) x s
      | none =>
      match copies Tok.m.cells x w with
      | some l => absorb fuel (push .m ((m + 1) * l) P) x s
      | none =>
      match copies Tok.e.cells x w with
      | some l => absorb fuel (push .e ((m + 1) * l) P) x s
      | none => absorb fuel P (x ++ dec w) (if m = 0 then s else (w, m) :: s)

theorem absorb_ok : ∀ (fuel : Nat) (P : Words) (x : List Bool) (s : Runs) (X : Tape),
    den (absorb fuel P x s).1 (on (absorb fuel P x s).2 X) = den P (app x (on s X)) := by
  intro fuel
  induction fuel with
  | zero => intro P x s X; simp only [absorb, mk_ok]
  | succ fuel ih =>
    intro P x s X
    simp only [absorb]
    split
    · next h => rw [ih, push_ok, rep_one, app_take (v := Tok.o.cells) h]; rfl
    · split
      · next h => rw [ih, push_ok, rep_one, app_take (v := Tok.i.cells) h]; rfl
      · split
        · next h => rw [ih, push_ok, rep_one, app_take (v := Tok.m.cells) h]; rfl
        · split
          · next h => rw [ih, push_ok, rep_one, app_take (v := Tok.e.cells) h]; rfl
          · split
            · rw [mk_ok]
            · split
              · rw [mk_ok]
              · exact ih _ _ _ _
              · split
                · next h => rw [ih, push_ok, on, copies_ok h]
                · split
                  · next h => rw [ih, push_ok, on, copies_ok h]
                  · split
                    · next h => rw [ih, push_ok, on, copies_ok h]
                    · split
                      · next h => rw [ih, push_ok, on, copies_ok h]
                      · rw [ih, on_less, app_append, on, rep_succ]

/-- `absorb` with fuel enough. -/
@[irreducible] def settle (P : Words) (x : List Bool) (s : Runs) : Words × Runs := absorb 100000 P x s

theorem settle_ok (P : Words) (x : List Bool) (s : Runs) (X : Tape) : den (settle P x s).1 (on (settle P x s).2 X) = den P (app x (on s X)) := by
  unfold settle; exact absorb_ok _ _ _ _ _

/-! ## Blank cells at the end -/

def strip : List Bool → List Bool
  | [] => []
  | a :: v => match a, strip v with
    | false, [] => []
    | a, v' => a :: v'

theorem strip_ok (v : List Bool) : app (strip v) blank = app v blank := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    simp only [strip]
    split
    · next h => rw [h] at ih; rw [app_cons, ← ih, app_nil, cons_false_blank]
    · rw [app_cons, ih, app_cons]

def trim : Runs → Runs
  | [] => []
  | (w, n) :: s =>
    match trim s with
    | [] =>
      let v := strip (dec w)
      if n = 0 ∨ v.isEmpty then [] else
      if v == dec w then [(w, n)] else if n = 1 then [(enc v, 1)] else [(w, n - 1), (enc v, 1)]
    | s' => (w, n) :: s'

theorem trim_ok (s : Runs) : on (trim s) blank = on s blank := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨w, n⟩ := p
    simp only [trim]
    split
    · next h =>
      rw [h] at ih
      have e := strip_ok (dec w)
      split
      · next h =>
        show blank = rep n (dec w) (on s blank)
        rw [← ih]
        rcases h with h | h
        · rw [h]; rfl
        · rw [List.isEmpty_iff.mp h] at e
          simp only [on, app_nil] at e ⊢
          induction n with
          | zero => rfl
          | succ n ihn => rw [rep_succ, ← ihn, ← e]
      · next hn =>
        split
        · show rep n (dec w) (on [] blank) = rep n (dec w) (on s blank)
          rw [ih]
        · split
          · next h1 =>
            subst h1
            show rep 1 (dec (enc (strip (dec w)))) blank = rep 1 (dec w) (on s blank)
            rw [dec_enc, rep_one, rep_one, e, ← ih]; rfl
          · show rep (n - 1) (dec w) (rep 1 (dec (enc (strip (dec w)))) blank) = rep n (dec w) (on s blank)
            rw [dec_enc, rep_one, e, ← ih, rep_app_comm, show n - 1 + 1 = n by omega]; rfl
    · rw [on, on, ih]

/-! ## One visit -/

/-- What follows a visit, with the last `k` passed words within the head's reach. -/
def visit1 (k : Nat) (P : Words) (R : Runs) (S : Book trans) : Book trans × Option (Words × Runs) :=
  match behead (pull k P R).2 with
  | none => (S, none)
  | some R₂ =>
    match far 100000 false [] R₂ .E S with
    | (S, some (.C, rs)) =>
      match behead rs with
      | some R' => if (behead R').isSome then (S, some (settle (pull k P R).1 [] (trim R'))) else (S, none)
      | none => (S, none)
    | (S, _) => (S, none)

theorem visit1_ok {k : Nat} {P P' : Words} {R R' : Runs} {S S' : Book trans} (h : visit1 k P R S = (S', some (P', R'))) :
    Visits 1 (den P (on R blank)) (den P' (on R' blank)) := by
  unfold visit1 at h
  split at h
  · cases h
  · next R₂ h₂ =>
    split at h
    · next S₁ rs hf =>
      split at h
      · next R₃ h₃ =>
        split at h
        · next h₄ =>
          obtain ⟨R₄, h₄⟩ := Option.isSome_iff_exists.mp h₄
          have e := congrArg (fun p => den p.1 (on p.2 blank)) (Option.some.inj (Prod.mk.inj h).2)
          simp only [settle_ok, app_nil, trim_ok] at e
          rw [← e, ← pull_ok P k R blank]
          refine Visits.deep (Visit.once ⟨?_, ?_, fun L => ?_⟩)
          · rw [behead_ok h₂]; rfl
          · rw [behead_ok h₄]; rfl
          · have := far_ok _ _ _ _ _ _ hf L
            rw [behead_ok h₂, ← behead_ok h₃]
            exact this
        · cases h
      · cases h
    · cases h

/-- Several visits with nothing else in reach than `P` and `R`. -/
def visitN (k : Nat) : Nat → Words → Runs → Book trans → Book trans × Option (Words × Runs)
  | 0, P, R, S => (S, some (P, R))
  | n + 1, P, R, S =>
    match visit1 k P R S with
    | (S, some (P, R)) => visitN k n P R S
    | (S, none) => (S, none)

theorem visitN_ok {k : Nat} : ∀ {n : Nat} {P P' : Words} {R R' : Runs} {S S' : Book trans}, visitN k n P R S = (S', some (P', R')) →
    Visits n (den P (on R blank)) (den P' (on R' blank)) := by
  intro n
  induction n with
  | zero => intro P P' R R' S S' h; cases h; rfl
  | succ n ih =>
    intro P P' R R' S S' h
    simp only [visitN] at h
    split at h
    · next h₁ => rw [Nat.add_comm]; exact (visit1_ok h₁).trans (ih h)
    · cases h

/-! ## Jumps -/

/-- `p` visits turn `t^d R` into `R`. -/
def cycleOk (p : Nat) (t : Tok) (d : Nat) (R : Runs) (S : Book trans) : Book trans × Bool :=
  match visitN 1000 p [(t, d)] R S with
  | (S, some ([], R')) => (S, same 5000 R' [] R)
  | (S, some ([(_, 0)], R')) => (S, same 5000 R' [] R)
  | (S, _) => (S, false)

theorem cycle_ok {p d : Nat} {t : Tok} {R : Runs} {S S' : Book trans} (h : cycleOk p t d R S = (S', true)) (n : Nat) :
    Visits (n * p) (rep (n * d) t.cells (on R blank)) (on R blank) := by
  have one : Visits p (rep d t.cells (on R blank)) (on R blank) := by
    unfold cycleOk at h
    split at h
    · next h₁ => have := visitN_ok h₁; rw [same_sound _ _ _ _ (Prod.mk.inj h).2] at this; exact this
    · next h₁ => have := visitN_ok h₁; rw [show ∀ X, den [(_, 0)] X = X from fun _ => rfl, same_sound _ _ _ _ (Prod.mk.inj h).2] at this; exact this
    · cases (Prod.mk.inj h).2
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    have := (one.reps t (n * d)).trans ih
    rw [← rep_add] at this
    rw [Nat.succ_mul, Nat.succ_mul]
    exact this.cast (by omega)

theorem drains (T : Tape) : ∀ n : Nat, Visits n (rep n [true, false, true, true, true] T) (rep n Tok.o.cells T) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact ((drain _).once.trans (ih.tok .o)).cast (by omega)

/-- The digits `t` and marks at the end of `P`, at most `z` digits, no two marks side by side. -/
def takeRow (t : Tok) : Nat → Nat → Words → Row → Words × Row
  | 0, _, P, u => (P, u)
  | _ + 1, _, [], u => ([], u)
  | fuel + 1, z, (_, 0) :: P, u => takeRow t fuel z P u
  | fuel + 1, z, (t', n + 1) :: P, u =>
    if t' = t then (if z = 0 then ((t', n + 1) :: P, u) else takeRow t fuel (z - 1) ((t', n) :: P) (true :: u))
    else if t' = .m ∧ u.head? ≠ some false then takeRow t fuel z ((t', n) :: P) (false :: u)
    else ((t', n + 1) :: P, u)

theorem takeRow_ok (t : Tok) : ∀ (fuel z : Nat) (P : Words) (u : Row) (X : Tape),
    den (takeRow t fuel z P u).1 (row t (takeRow t fuel z P u).2 X) = den P (row t u X) := by
  have r : ∀ (n : Nat) (w : List Bool) (X : Tape), rep (n + 1) w X = rep n w (app w X) := fun n w X => (rep_app_comm n w X).symm
  intro fuel
  induction fuel with
  | zero => intro z P u X; rfl
  | succ fuel ih =>
    intro z P u X
    match P with
    | [] => rfl
    | (_, 0) :: P => exact ih _ _ _ _
    | (t', n + 1) :: P =>
      simp only [takeRow]
      split
      · next h =>
        subst h
        split
        · rfl
        · rw [ih]; simp only [den, row, r, ite_true]
      · split
        · next h => rw [ih, h.1]; simp only [den, row, r, Bool.false_eq_true, ite_false]
        · rfl

/-- The last word of `P`. -/
def popW : Words → Option (Tok × Words)
  | [] => none
  | (_, 0) :: P => popW P
  | (t, n + 1) :: P => some (t, (t, n) :: P)

theorem popW_ok : ∀ {P P' : Words} {t : Tok}, popW P = some (t, P') → ∀ X, den P X = den P' (app t.cells X)
  | (_, 0) :: P, _, _, h, X => popW_ok (P := P) h X
  | (t, n + 1) :: P, _, _, h, X => by cases h; simp only [den, rep_app_comm]

def pushRow (t : Tok) (u : Row) (P : Words) : Words := u.foldl (fun P b => push (if b then t else .m) 1 P) P

theorem pushRow_ok (t : Tok) : ∀ (u : Row) (P : Words) (X : Tape), den (pushRow t u P) X = den P (row t u X) := by
  intro u
  induction u with
  | nil => intro P X; rfl
  | cons b u ih => intro P X; simp only [pushRow, List.foldl_cons] at ih ⊢; rw [ih, push_ok, rep_one]; rfl

theorem marks_fuel (j : Nat) : app Tok.i.cells (rep j Tok.m.cells (app [true, true, true, true] blank)) = fuelT (j + 1) := by
  rw [← i_fuel, ← rep_app_comm]
  simp only [app_cons, app_nil, cons_false_blank, b51]; rfl

/-- Counting behind `P` with a right end that can be counted down `k` times: either one increment or all from zeros to ones; the new words, what is left of
`k`, the visits. -/
def count (P : Words) (k : Nat) : Option (Words × Nat × Nat) :=
  let (P₁, u) := takeRow .o 100000 (Nat.log2 (k + 1)) P []
  if digits u ≠ 0 then
    if alt u ∧ 2 ^ digits u ≤ k + 1 then
      match popW P₁ with
      | none => none
      | some (t, P₂) => some (pushRow .i u (push t 1 P₂), k - (2 ^ digits u - 1), 5 * 2 ^ digits u - digits u - 5)
    else none
  else
    let (P₁, u) := takeRow .i 100000 100000 P []
    if alt u ∧ 1 ≤ k then
      match popW P₁ with
      | some (.o, P₂) =>
        match popW P₂ with
        | none => none
        | some (t, P₃) => some (pushRow .o u (push .i 1 (push t 1 P₃)), k - 1, 4 + digits u)
      | _ => none
    else none

theorem count_ok {F : Nat → Tape} (c : Counter F) {P P' : Words} {k k' n : Nat} (h : count P k = some (P', k', n)) :
    Visits n (den P (F k)) (den P' (F k')) := by
  unfold count at h
  simp only at h
  have e₁ := takeRow_ok .o 100000 (Nat.log2 (k + 1)) P [] (F k)
  have e₂ := takeRow_ok .i 100000 100000 P [] (F k)
  split at h
  · split at h
    · next hu =>
      split at h
      · cases h
      · next t P₂ hp =>
        cases h
        rw [show den P (F k) = _ from e₁.symm, popW_ok hp, pushRow_ok, push_ok, rep_one]
        have := fill c (takeRow .o 100000 (Nat.log2 (k + 1)) P []).2 t (k - (2 ^ digits (takeRow .o 100000 (Nat.log2 (k + 1)) P []).2 - 1)) hu.1
        rw [Nat.sub_add_cancel (by omega)] at this
        exact this.deep
    · cases h
  · split at h
    · next hu =>
      split at h
      · next P₂ hp =>
        split at h
        · cases h
        · next t P₃ hq =>
          cases h
          rw [show den P (F k) = _ from e₂.symm, popW_ok hp, popW_ok hq, pushRow_ok, push_ok, rep_one, push_ok, rep_one]
          have := c t (k - 1) (takeRow .i 100000 100000 P []).2 hu.1
          rw [show k - 1 + 1 = k by omega] at this
          exact this.deep
      · cases h
    · cases h

def endW : Runs := [(enc [true, true, true, true], 1)]
def endV : Runs := [(enc [true, true, true], 1)]

theorem endW_ok : on endW blank = app [true, true, true, true] blank := by simp only [endW, on, dec_enc, rep_one]
theorem endV_ok : on endV blank = app [true, true, true] blank := by simp only [endV, on, dec_enc, rep_one]

/-- A jump behind marks and 1111: the first counter or a pour. -/
def marksJump (P : Words) : Option (Words × Nat) :=
  match P with
  | (.m, j + 1) :: (.i, c + 1) :: P =>
    match count (if c = 0 then P else (.i, c) :: P) j with
    | some (P', k', n) => some ((.m, k' + 1) :: push .i 1 P', n)
    | _ => none
  | (.m, j + 1) :: (.o, c) :: P =>
    let n := (c - 1) / 2
    if 1 ≤ n then some ((.m, j + 1 + n) :: (.o, c - 2 * n) :: P, 2 * n) else none
  | _ => none

/-- A jump behind marks and 111: the second counter. -/
def marksJumpB (P : Words) : Option (Words × Nat) :=
  match P with
  | (.m, j + 1) :: (.e, 1) :: (.m, 1) :: (.o, c + 1) :: P =>
    match count (if c = 0 then P else (.o, c) :: P) j with
    | some (P', k', n) => some ((.m, k' + 1) :: (.e, 1) :: (.m, 1) :: push .o 1 P', n)
    | _ => none
  | _ => none

theorem marksJumpB_ok {P P' : Words} {n : Nat} (h : marksJumpB P = some (P', n)) : Visits n (den P (on endV blank)) (den P' (on endV blank)) := by
  rw [endV_ok]
  unfold marksJumpB at h
  split at h
  · next j c P =>
    split at h
    · next P₁ k' n₁ hc =>
      cases h
      have := count_ok counterB hc
      simp only [den, push_ok, rep_one]
      rw [← rep_app_comm]
      split at this
      · next hc => subst hc; exact this
      · exact this
    · cases h
  · cases h

theorem marksJump_ok {P P' : Words} {n : Nat} (h : marksJump P = some (P', n)) : Visits n (den P (on endW blank)) (den P' (on endW blank)) := by
  rw [endW_ok]
  unfold marksJump at h
  split at h
  · next j c P =>
    split at h
    · next P₁ k' n₁ hc =>
      cases h
      have := count_ok counterA hc
      rw [← marks_fuel, ← marks_fuel] at this
      simp only [den, push_ok, rep_one]
      rw [← rep_app_comm]
      split at this
      · next hc => subst hc; exact this
      · exact this
    · cases h
  · next j c P =>
    simp only at h
    split at h
    · next hn =>
      cases h
      have := pours (c - 2 * ((c - 1) / 2) - 1) ((c - 1) / 2) j
      rw [show c - 2 * ((c - 1) / 2) - 1 + 1 + 2 * ((c - 1) / 2) = c by omega, show c - 2 * ((c - 1) / 2) - 1 + 1 = c - 2 * ((c - 1) / 2) by omega] at this
      exact this.deep
    · cases h
  · cases h

/-- What was seen some visits ago. -/
structure Seen where
  P : Words
  R : Runs
  at_ : Nat

/-- A cycle since then: the visits and the words eaten. -/
def period (o : Seen) (P : Words) (R : Runs) (v : Nat) : Option (Nat × Tok × Nat × Nat × Words) :=
  match P, o.P with
  | (t, c) :: P, (t', c') :: P' => if t = t' ∧ c < c' ∧ R == o.R ∧ P.length = P'.length then some (v - o.at_, t, c' - c, c, P) else none
  | _, _ => none

/-- One jump if there is one: the new words and rest, the visits. -/
def jump (o : Seen) (P : Words) (R : Runs) (v : Nat) (S : Book trans) : Book trans × Option (Words × Runs × Nat) :=
  match if same 20 R [] endW then marksJump P else none with
  | some (P', n) => (S, some (P', endW, n))
  | none =>
  match if same 20 R [] endV then marksJumpB P else none with
  | some (P', n) => (S, some (P', endV, n))
  | none =>
    match eat [true, false, true, true, true] 100 0 [] R with
    | (n, x, s) =>
      if 2 ≤ n then let (P', R') := settle (push .o n P) x s; (S, some (P', R', n)) else
      match period o P R v with
      | none => (S, none)
      | some (p, t, d, c, P') =>
        match cycleOk p t d R S with
        | (S, true) => let n := c / d; (S, some ((t, c - n * d) :: P', R, n * p))
        | (S, false) => (S, none)

theorem jump_ok {o : Seen} {P P' : Words} {R R' : Runs} {v n : Nat} {S S' : Book trans} (h : jump o P R v S = (S', some (P', R', n))) :
    Visits n (den P (on R blank)) (den P' (on R' blank)) := by
  unfold jump at h
  split at h
  · next hj =>
    split at hj
    · next hs =>
      cases h
      rw [same_sound _ _ _ _ hs blank]
      exact marksJump_ok hj
    · cases hj
  · split at h
    · next hj =>
      split at hj
      · next hs =>
        cases h
        rw [same_sound _ _ _ _ hs blank]
        exact marksJumpB_ok hj
      · cases hj
    · split at h
      next n₁ x s he =>
      split at h
      · cases h
        have e := eat_ok [true, false, true, true, true] 100 0 [] R blank
        rw [he] at e
        rw [settle_ok, push_ok, show on R blank = _ from e.symm]
        exact (drains _ _).deep
      · split at h
        · cases h
        · next p t d c P₁ hp =>
          split at h
          · next hc =>
            cases h
            have := cycle_ok hc (c / d)
            have k := (this.reps t (c - c / d * d)).deep (P := P₁)
            rw [← rep_add, Nat.sub_add_cancel (Nat.div_mul_le_self c d)] at k
            unfold period at hp
            split at hp
            · split at hp
              · cases hp
                exact k
              · cases hp
            · cases hp
          · cases h

/-! ## The program -/

/-- Is the tape right of the head that of a visit of the left end? -/
def parse (rs : Runs) : Option (Nat × Words × Runs) :=
  match take false 50 7 rs with
  | (x, s) =>
    if x.take 7 == [false, false, true, true, true, true, true] then
      match eat [false, false, true, true, true] 100000 0 (x.drop 7) s with
      | (a, x, s) => if (behead (mk x s)).isSome then match settle [] x (trim s) with | (P, R) => some (a, P, R) else none
    else none

theorem parse_ok {rs : Runs} {a : Nat} {P : Words} {R : Runs} (h : parse rs = some (a, P, R)) :
    (⟨blank, on rs blank, .D⟩ : Config) = Cf a (den P (on R blank)) := by
  unfold parse at h
  split at h
  next x s ht =>
  have e := take_ok 50 7 rs blank
  rw [ht] at e
  split at h
  · next hx =>
    split at h
    next a' x' s' he =>
    have f := eat_ok [false, false, true, true, true] 100000 0 (x.drop 7) s blank
    rw [he] at f
    split at h
    · split at h
      next P' R' hb =>
      cases h
      have g := settle_ok [] x' (trim s') blank
      rw [hb] at g
      simp only [den, trim_ok] at g
      simp only [rep_zero] at f
      rw [Cf, g, f, ← e, app_take (v := [false, false, true, true, true, true, true]) hx]
      rfl
    · cases h
  · cases h

/-- The words of `P` as runs, in front of `R`. -/
def toRuns : Words → Runs → Runs
  | [], R => R
  | (t, n) :: P, R => toRuns P ((code t, n) :: R)

theorem toRuns_ok : ∀ (P : Words) (R : Runs) (X : Tape), on (toRuns P R) X = den P (on R X)
  | [], _, _ => rfl
  | (t, n) :: P, R, X => by rw [toRuns, toRuns_ok P]; simp only [on, dec_code, den]

/-- The whole tape at a visit, without its first cell. -/
def whole (a : Nat) (P : Words) (R : Runs) : Runs :=
  (enc [false, true, true, true, true, true], 1) :: (enc [false, false, true, true, true], a) :: toRuns P R

theorem whole_ok (a : Nat) (P : Words) (R : Runs) : (⟨blank, cons false (on (whole a P R) blank), .D⟩ : Config) = Cf a (den P (on R blank)) := by
  simp only [whole, on, dec_enc, rep_one, toRuns_ok, Cf]; rfl

/-- One visit with 4, 32, 256, ... words in reach. -/
def visitAny : Nat → Nat → Words → Runs → Book trans → Book trans × Option (Words × Runs)
  | 0, _, _, _, S => (S, none)
  | fuel + 1, k, P, R, S =>
    match visit1 k P R S with
    | (S, some r) => (S, some r)
    | (S, none) => if P.foldl (fun n p => n + p.2) 0 < k then (S, none) else visitAny fuel (8 * k) P R S

theorem visitAny_ok : ∀ {fuel k : Nat} {P P' : Words} {R R' : Runs} {S S' : Book trans}, visitAny fuel k P R S = (S', some (P', R')) →
    Visits 1 (den P (on R blank)) (den P' (on R' blank)) := by
  intro fuel
  induction fuel with
  | zero => intro k P P' R R' S S' h; simp [visitAny] at h
  | succ fuel ih =>
    intro k P P' R R' S S' h
    simp only [visitAny] at h
    split at h
    · next h₁ => cases h; exact visit1_ok h₁
    · split at h
      · cases h
      · exact ih h

/-- Where the run is: at a visit of the left end, or left of a tape in some state. -/
inductive Pos
  | visit (a : Nat) (P : Words) (R : Runs)
  | left (q : St) (rs : Runs)

def Pos.cfg : Pos → Config
  | .visit a P R => Cf a (den P (on R blank))
  | .left q rs => ⟨blank, cons false (on rs blank), q⟩

theorem far_go {fuel : Nat} {rs rs' : Runs} {q q' : St} {S S' : Book trans} (h : far fuel false [] ((2, 1) :: rs) q S = (S', some (q', rs'))) :
    ReachGe trans ⟨blank, cons false (on rs blank), q⟩ ⟨blank, cons false (on rs' blank), q'⟩ 0 := by
  have := far_ok _ _ _ _ _ _ h blank
  simpa [at', onL, on, show dec 2 = [false] by simp [dec], app, tail_blank, show blank 0 = false from rfl] using this

/-- One move: the next place, the visits counted and a lower bound of the steps. -/
def move (o : Seen) (v : Nat) : Pos → Book trans → Book trans × Option (Pos × Nat × Nat)
  | .left q rs, S =>
    match if q = .D then parse ((2, 1) :: rs) else none with
    | some (a, P, R) => (S, some (.visit a P R, 0, 0))
    | none =>
      match far 100000000 false [] ((2, 1) :: rs) q S with
      | (S, some (q', rs')) => (S, some (.left q' (trim rs'), 0, 0))
      | (S, none) => (S, none)
  | .visit a P R, S =>
    match jump o P R v S with
    | (S, some (P', R', n)) => (S, some (.visit (a + n) P' R', n, 8 * (n * (2 * a + n))))
    | (S, none) =>
      match visitAny 40 4 P R S with
      | (S, some (P', R')) => (S, some (.visit (a + 1) P' R', 1, 8 * (1 * (2 * a + 1))))
      | (S, none) =>
        match far 100000000 false [] ((2, 1) :: whole a P R) .D S with
        | (S, some (q', rs')) => (S, some (.left q' (trim rs'), 1, 0))
        | (S, none) => (S, none)

theorem move_ok {o : Seen} {v n k : Nat} {p p' : Pos} {S S' : Book trans} (h : move o v p S = (S', some (p', n, k))) :
    ReachGe trans p.cfg p'.cfg k := by
  cases p with
  | left q rs =>
    simp only [move] at h
    split at h
    · next hp =>
      split at hp
      · next hq =>
        subst hq
        cases h
        have := parse_ok hp
        simp only [on, show dec 2 = [false] by simp [dec], rep_one] at this
        simp only [Pos.cfg, ← this]
        exact ReachGe.refl trans _
      · cases hp
    · split at h
      · next hf => cases h; simp only [Pos.cfg, trim_ok]; exact far_go hf
      · cases h
  | visit a P R =>
    simp only [move] at h
    split at h
    · next hj => cases h; exact visits_cf a (jump_ok hj)
    · split at h
      · next hv => cases h; exact visits_cf a (visitAny_ok hv)
      · split at h
        · next hf =>
          cases h
          have := far_go hf
          rw [whole_ok] at this
          simpa only [Pos.cfg, trim_ok] using this
        · cases h

/-- Moves until `M` steps are counted. -/
def go : Nat → Pos → Seen → Nat → Book trans → Nat → Nat → Nat
  | 0, _, _, _, _, k, _ => k
  | fuel + 1, p, o, v, S, k, M =>
    if M ≤ k then k else
    match move o v p S with
    | (S, some (p', n, k')) =>
      let o' := match p' with
        | .visit _ P R => if n ≠ 1 ∨ o.at_ + 40 ≤ v then ⟨P, R, v + n⟩ else o
        | _ => o
      go fuel p' o' (v + n) S (k + k') M
    | (_, none) => k

theorem go_ok {start : Config} : ∀ (fuel : Nat) (p : Pos) (o : Seen) (v : Nat) (S : Book trans) (k M : Nat),
    ReachGe trans start p.cfg k → ∃ c, steps (go fuel p o v S k M) start = some c := by
  intro fuel
  induction fuel with
  | zero => intro p o v S k M h; exact h.runs
  | succ fuel ih =>
    intro p o v S k M h
    simp only [go]
    split
    · exact h.runs
    · split
      · next hm => exact ih _ _ _ _ _ _ (h.trans trans (move_ok hm))
      · exact h.runs

def ix : St → Nat | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

/-- At least `N` steps counted from blank tape, started in state `q`. -/
def long (q : St) (N : Nat) : Bool := decide (N ≤ go 1000000000000 (.left q []) ⟨[], [], 0⟩ 0 (Book.new ix 131072) 0 N)

theorem long_sound {q : St} {N : Nat} (h : long q N = true) : ∃ c, steps N (blankCfg q) = some c := by
  have := go_ok 1000000000000 (.left q []) ⟨[], [], 0⟩ 0 (Book.new ix 131072) 0 N (start := blankCfg q) (by
    rw [Pos.cfg, show cons false (on [] blank) = blank from cons_false_blank]; exact ReachGe.refl trans _)
  obtain ⟨c, hc⟩ := this
  exact ReachGe.runs trans ⟨_, of_decide_eq_true h, hc⟩

end H180438
