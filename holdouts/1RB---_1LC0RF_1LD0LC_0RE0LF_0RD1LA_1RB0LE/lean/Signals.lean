import Machine

/-!
# The digits as a row of transducers with two signals

Between two visits to the left end the head goes in and out of the digits many times.  Seen from the edge between two
digits this is a conversation: the head comes over the edge to the right in some state and comes back in some state.
Only two conversations occur, and a digit answers each of them by a conversation of the same two kinds with the digit on
its right:

* signal `b`: in as B, back as C;
* signal `d`: in as D and back as F, or in as D, back as E, in as D, back as D, in as E, back as A; then four times signal `b`.

`tab` gives the new digit and the signals sent on, for all 32 digits and both signals.  No entry is missing, so a row
of digits never gets stuck and never halts, whatever digits it holds.  `digits_answer` proves this for the machine.
-/

namespace H30773.Signals

open TM

/-- The head goes right from the edge in state q, onto the tape R, and comes back over the edge in state t, leaving R'. -/
def Ex (q t : St) (R R' : Tape) : Prop :=
  ∀ L : Tape, ∃ n, steps n ⟨L, R, q⟩ = some ⟨tail L, cons (L 0) R', t⟩

/-- A conversation: a list of exchanges (state in, state back). -/
def Conv : List (St × St) → Tape → Tape → Prop
  | [], R, R' => R = R'
  | (q, t) :: w, R, R' => ∃ R₁, Ex q t R R₁ ∧ Conv w R₁ R'

theorem conv_append : ∀ (v w : List (St × St)) (R R₁ R₂ : Tape), Conv v R R₁ → Conv w R₁ R₂ → Conv (v ++ w) R R₂
  | [], _, _, _, _, h, h' => by cases h; exact h'
  | (_, _) :: v, w, _, _, _, ⟨S, e, h⟩, h' => ⟨S, e, conv_append v w _ _ _ h h'⟩

theorem conv_split : ∀ (v w : List (St × St)) (R R₂ : Tape), Conv (v ++ w) R R₂ → ∃ R₁, Conv v R R₁ ∧ Conv w R₁ R₂
  | [], _, R, _, h => ⟨R, rfl, h⟩
  | (_, _) :: v, w, _, _, ⟨S, e, h⟩ => let ⟨R₁, h1, h2⟩ := conv_split v w _ _ h; ⟨R₁, ⟨S, e, h1⟩, h2⟩

/-! ## A checker for a finite window

The window is the cells `l` (nearest first) left of the head and `r` from the head on.  When the head leaves it to the
right, the next exchange of the script `w` is used. -/

/-- Run until the head leaves the window to the left: the cells then, the state, and the rest of the script. -/
def win : Nat → List Bool → List Bool → St → List (St × St) → Option (List Bool × St × List (St × St))
  | 0, _, _, _, _ => none
  | _ + 1, _, [], _, [] => none
  | _ + 1, [], [], _, _ :: _ => none
  | k + 1, a :: l, [], q, (q', t) :: w => if q = q' then win k l [a] t w else none
  | k + 1, l, x :: r, q, w =>
    match trans q x with
    | none => none
    | some (y, .R, s) => win k (y :: l) r s w
    | some (y, .L, s) =>
      match l with
      | [] => some (y :: r, s, w)
      | a :: l => win k l (a :: y :: r) s w

theorem app_cons' (a : Bool) (w : List Bool) (s : Tape) : app (a :: w) s = cons a (app w s) := rfl

theorem win_sound : ∀ (k : Nat) (l r : List Bool) (q : St) (w : List (St × St)) (r' : List Bool) (t : St) (w' : List (St × St)),
    win k l r q w = some (r', t, w') → ∀ R R' : Tape, Conv w R R' → ∃ R₁, Conv w' R₁ R' ∧
      ∀ L : Tape, ∃ n, steps n ⟨app l L, app r R, q⟩ = some ⟨tail L, cons (L 0) (app r' R₁), t⟩ := by
  intro k
  induction k with
  | zero => intro l r q w r' t w' h; simp [win] at h
  | succ k ih =>
    intro l r q w r' t w' h R R' hw
    cases r with
    | nil =>
      cases l with
      | nil => cases w <;> simp [win] at h
      | cons a l =>
        cases w with
        | nil => simp [win] at h
        | cons e w =>
          obtain ⟨q', t'⟩ := e
          simp only [win] at h
          split at h
          case isTrue hq =>
            subst hq
            obtain ⟨S, hS, hw⟩ := hw
            obtain ⟨R₁, h1, h2⟩ := ih l [a] t' w r' t w' h S R' hw
            refine ⟨R₁, h1, fun L => ?_⟩
            obtain ⟨m, hm⟩ := hS (app (a :: l) L)
            obtain ⟨n, hn⟩ := h2 L
            exact ⟨m + n, steps_seq H30773.trans hm hn⟩
          case isFalse => simp at h
    | cons x r =>
      have key : ∀ y dir s, trans q x = some (y, dir, s) → ∀ L : Tape, step ⟨app l L, app (x :: r) R, q⟩ =
          some (match dir with
            | .R => ⟨cons y (app l L), app r R, s⟩
            | .L => ⟨tail (app l L), cons ((app l L) 0) (cons y (app r R)), s⟩) := by
        intro y dir s ht L
        show TM.step H30773.trans _ = _
        unfold TM.step
        simp only [app_cons', cons_zero, ht, tail_cons]
        cases dir <;> rfl
      cases ht : trans q x with
      | none => cases l <;> simp [win, ht] at h
      | some z =>
        obtain ⟨y, dir, s⟩ := z
        cases dir with
        | R =>
          have h : win k (y :: l) r s w = some (r', t, w') := by cases l <;> simpa [win, ht] using h
          obtain ⟨R₁, h1, h2⟩ := ih _ _ _ _ _ _ _ h R R' hw
          refine ⟨R₁, h1, fun L => ?_⟩
          obtain ⟨n, hn⟩ := h2 L
          exact ⟨n + 1, by rw [steps, TM.steps_succ_of_step _ _ (key y .R s ht L)]; exact hn⟩
        | L =>
          cases l with
          | nil =>
            simp only [win, ht, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨h1, h2, h3⟩ := h
            subst h1 h2 h3
            exact ⟨R, hw, fun L => ⟨1, by rw [steps, TM.steps_succ_of_step _ _ (key y .L s ht L)]; rfl⟩⟩
          | cons a l =>
            have h : win k l (a :: y :: r) s w = some (r', t, w') := by simpa [win, ht] using h
            obtain ⟨R₁, h1, h2⟩ := ih _ _ _ _ _ _ _ h R R' hw
            refine ⟨R₁, h1, fun L => ?_⟩
            obtain ⟨n, hn⟩ := h2 L
            exact ⟨n + 1, by rw [steps, TM.steps_succ_of_step _ _ (key y .L s ht L)]; exact hn⟩

/-- A window `r` answers the conversation `v` on its left and becomes `r'`, using up the script `w` on its right. -/
def chk (k : Nat) : List (St × St) → List Bool → List (St × St) → List Bool → Bool
  | [], r, w, r' => decide (r = r') && w.isEmpty
  | (q, t) :: v, r, w, r' =>
    match win k [] r q w with
    | some (r₁, t', w') => decide (t = t') && chk k v r₁ w' r'
    | none => false

theorem chk_sound (k : Nat) : ∀ (v : List (St × St)) (r : List Bool) (w : List (St × St)) (r' : List Bool),
    chk k v r w r' = true → ∀ R R' : Tape, Conv w R R' → Conv v (app r R) (app r' R') := by
  intro v
  induction v with
  | nil =>
    intro r w r' h R R' hw
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    cases hw; rfl
  | cons e v ih =>
    obtain ⟨q, t⟩ := e
    intro r w r' h R R' hw
    simp only [chk] at h
    split at h
    case h_1 r₁ t' w' hwin =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨R₁, h1, h2⟩ := win_sound _ _ _ _ _ _ _ _ hwin R R' hw
      exact ⟨app r₁ R₁, h2, ih _ _ _ h _ _ h1⟩
    case h_2 => simp at h

/-! ## Signals -/

inductive Sig where
  | b | d
  deriving DecidableEq, Repr

/-- The conversations that make up a signal. -/
def forms : Sig → List (List (St × St))
  | .b => [[(.B, .C)]]
  | .d => [[(.D, .F), (.B, .C), (.B, .C), (.B, .C), (.B, .C)],
           [(.D, .E), (.D, .D), (.E, .A), (.B, .C), (.B, .C), (.B, .C), (.B, .C)]]

/-- The tape R answers the signals w in order and becomes R'. -/
def Ans : List Sig → Tape → Tape → Prop
  | [], R, R' => R = R'
  | s :: w, R, R' => ∃ R₁, (∃ v ∈ forms s, Conv v R R₁) ∧ Ans w R₁ R'

theorem ans_append : ∀ (v w : List Sig) (R R₁ R₂ : Tape), Ans v R R₁ → Ans w R₁ R₂ → Ans (v ++ w) R R₂
  | [], _, _, _, _, h, h' => by cases h; exact h'
  | _ :: v, w, _, _, _, ⟨S, e, h⟩, h' => ⟨S, e, ans_append v w _ _ _ h h'⟩

theorem ans_split : ∀ (v w : List Sig) (R R₂ : Tape), Ans (v ++ w) R R₂ → ∃ R₁, Ans v R R₁ ∧ Ans w R₁ R₂
  | [], _, R, _, h => ⟨R, rfl, h⟩
  | _ :: v, w, _, _, ⟨S, e, h⟩ => let ⟨R₁, h1, h2⟩ := ans_split v w _ _ h; ⟨R₁, ⟨S, e, h1⟩, h2⟩

/-- All conversations a list of signals can take. -/
def allForms : List Sig → List (List (St × St))
  | [] => [[]]
  | s :: w => (forms s).flatMap fun v => (allForms w).map (v ++ ·)

theorem ans_form : ∀ (w : List Sig) (R R' : Tape), Ans w R R' → ∃ c ∈ allForms w, Conv c R R'
  | [], _, _, h => ⟨[], by simp [allForms], h⟩
  | s :: w, R, R', ⟨S, ⟨v, hv, hc⟩, h⟩ =>
    let ⟨c, hc', h'⟩ := ans_form w S R' h
    ⟨v ++ c, by simp only [allForms, List.mem_flatMap, List.mem_map]; exact ⟨v, hv, c, hc', rfl⟩, conv_append _ _ _ _ _ hc h'⟩

/-- A cell of the digit x: its free cells a b c d e are the binary digits of x, a the highest. -/
def bit (x i : Nat) : Bool := (x >>> i) % 2 == 1

/-- The 25 cells of a digit: `a110 b110 c011 0011 0d11 0e11 0`. -/
def cells (x : Nat) : List Bool :=
  [bit x 4, true, true, false, bit x 3, true, true, false, bit x 2, false, true, true, false, false, true, true, false,
   bit x 1, true, true, false, bit x 0, true, true, false]

/-- The new digit and the signals sent on, when a signal reaches a digit. -/
def tab : Sig → List (Nat × List Sig)
  | .b => [(16, []), (17, []), (18, []), (19, []), (20, []), (21, []), (22, []), (23, []), (24, []), (25, []), (26, []), (27, []), (28, []), (29, []), (30, []), (31, []), (8, []), (9, []), (10, []), (11, []), (12, []), (13, []), (14, []), (15, []), (4, []), (5, []), (6, []), (7, []), (3, [.d]), (2, [.b, .b]), (0, [.b]), (1, [.b])]
  | .d => [(29, [.d, .b]), (28, [.b, .b, .b]), (31, [.b, .d]), (30, [.b, .b, .b]), (25, [.d, .b]), (24, [.b, .b, .b]), (27, [.b, .d]), (26, [.b, .b, .b]), (19, [.d]), (18, [.b, .b]), (16, [.b]), (17, [.b]), (23, [.d]), (22, [.b, .b]), (20, [.b]), (21, [.b]), (4, []), (5, []), (6, []), (7, []), (3, [.d]), (2, [.b, .b]), (0, [.b]), (1, [.b]), (12, []), (13, []), (14, []), (15, []), (11, [.d]), (10, [.b, .b]), (8, [.b]), (9, [.b])]

def look (s : Sig) (x : Nat) : Nat × List Sig := (tab s).getD x (0, [])

/-- Every digit answers both signals as the table says, whichever form the answers from its right take. -/
def tabOK : Bool :=
  [Sig.b, .d].all fun s => (List.range 32).all fun x =>
    decide ((look s x).1 < 32) && (allForms (look s x).2).all fun w => (forms s).any fun v => chk 4000 v (cells x) w (cells (look s x).1)

theorem tab_ok : tabOK = true := by decide +kernel

theorem look_ok (s : Sig) (x : Nat) (hx : x < 32) : (look s x).1 < 32 ∧
    ∀ w ∈ allForms (look s x).2, ∃ v ∈ forms s, chk 4000 v (cells x) w (cells (look s x).1) = true := by
  have h := tab_ok
  simp only [tabOK, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at h
  exact h s (by cases s <;> simp) x hx

/-! ## A row of digits -/

/-- One digit takes a list of signals. -/
def digit : List Sig → Nat → Nat × List Sig
  | [], x => (x, [])
  | s :: w, x => let p := look s x; let q := digit w p.1; (q.1, p.2 ++ q.2)

/-- A row of digits takes a list of signals: the new row, and what leaves it at the far end. -/
def row : List Sig → List Nat → List Nat × List Sig
  | w, [] => ([], w)
  | w, x :: l => let p := digit w x; let q := row p.2 l; (p.1 :: q.1, q.2)

/-- The cells of a row of digits in front of R. -/
def tape : List Nat → Tape → Tape
  | [], R => R
  | x :: l, R => app (cells x) (tape l R)

theorem digit_answers : ∀ (w : List Sig) (x : Nat) (R R' : Tape), x < 32 → Ans (digit w x).2 R R' →
    (digit w x).1 < 32 ∧ Ans w (app (cells x) R) (app (cells (digit w x).1) R')
  | [], x, R, R', hx, h => by cases h; exact ⟨hx, rfl⟩
  | s :: w, x, R, R', hx, h => by
    obtain ⟨S, h1, h2⟩ := ans_split _ _ _ _ h
    obtain ⟨hy, hok⟩ := look_ok s x hx
    obtain ⟨c, hc, h1⟩ := ans_form _ _ _ h1
    obtain ⟨v, hv, hchk⟩ := hok c hc
    obtain ⟨h3, h4⟩ := digit_answers w _ S R' hy h2
    exact ⟨h3, _, ⟨v, hv, chk_sound _ _ _ _ _ hchk _ _ h1⟩, h4⟩

/-- **A row of digits answers every list of signals**, as the table says, if what stands right of it answers the signals
that leave the row.  There is no condition on the digits. -/
theorem digits_answer : ∀ (l : List Nat) (w : List Sig) (R R' : Tape), (∀ x ∈ l, x < 32) → Ans (row w l).2 R R' →
    (∀ x ∈ (row w l).1, x < 32) ∧ Ans w (tape l R) (tape (row w l).1 R')
  | [], _, _, _, _, h => ⟨by simp [row], h⟩
  | x :: l, w, R, R', hl, h => by
    obtain ⟨h1, h2⟩ := digits_answer l (digit w x).2 R R' (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h
    obtain ⟨h3, h4⟩ := digit_answers w x _ _ (hl x (List.mem_cons_self ..)) h2
    refine ⟨fun y hy => ?_, h4⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h3
    · exact h1 y hy

end H30773.Signals
