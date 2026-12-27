import Halt

/-!
# 1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB: the exact map from one right-end record to the next

The tape is read as a word in five tokens: `s = 10`, `T = 1110` (one car of a train), and the markers `m = 110110`,
`a = 11011110`, `b = 110100`.  A segment is `marker T^t s^j`; a state is the list of segments, nearest to the right end
first.  `next` is one trip of the head from the right end back to a new right-end cell:

* `dec`: the head runs left over plain segments to the nearest `T` or `a`; it turns `T` into `s s`, or `a` into `m s`;
* if it meets a `b` first, `b` becomes `a` and all plain segments right of it are rewritten in one pass (`reload`): rows of
  `s` become trains, two `s` to a car, and where a row ends out of step, three extra `dec` and a new `b` follow.

`next_run`: if `next g = some g'`, the machine goes from `g` to `g'`, whatever lies left of the word.  `never_halts_of_iter`:
if `next` stays defined along a run that starts at a word, the machine does not halt.  `start_A` and `start_E` bring the
run from blank tape in state A, and in state E (the same-table holdout 1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC), to words.
`bad_halts`: some words of the same kind do halt.
-/

namespace H79385

open TM

/-- Reachable. -/
def Rch (a b : Config) : Prop := ∃ n, steps n a = some b

theorem Rch.refl (a : Config) : Rch a a := ⟨0, rfl⟩

theorem Rch.trans {a b c : Config} (h : Rch a b) (h' : Rch b c) : Rch a c := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'; exact ⟨n + m, steps_seq H79385.trans h h'⟩

/-! ## Tokens and segments (cells nearest to the head first) -/

abbrev tS (X : Tape) : Tape := app [false, true] X
abbrev tT (X : Tape) : Tape := app [false, true, true, true] X
abbrev tM (X : Tape) : Tape := app [false, true, true, false, true, true] X
abbrev tA (X : Tape) : Tape := app [false, true, true, true, true, false, true, true] X
abbrev tB (X : Tape) : Tape := app [false, false, true, false, true, true] X

/-- The markers; `o` is the left end of the word (no marker). -/
inductive Mk where
  | m | a | b | o
  deriving DecidableEq, Repr

def Mk.enc : Mk → Tape → Tape
  | .m => tM
  | .a => tA
  | .b => tB
  | .o => id

/-- `marker T^t s^j`. -/
structure Seg where
  j : Nat
  t : Nat
  k : Mk
  deriving DecidableEq, Repr

abbrev eS (n : Nat) (X : Tape) : Tape := rep n [false, true] X
abbrev eT (n : Nat) (X : Tape) : Tape := rep n [false, true, true, true] X

def Seg.enc (g : Seg) (X : Tape) : Tape := eS g.j (eT g.t (g.k.enc X))

def enc : List Seg → Tape → Tape
  | [], X => X
  | g :: r, X => g.enc (enc r X)

/-- The head in F going right; the cell on its left is a 1. -/
def FF (L Z : Tape) : Config := ⟨cons true L, Z, .F⟩
/-- The head in F going left, on the last cell of `L`. -/
def LF (L Z : Tape) : Config := ⟨tail L, cons (L 0) Z, .F⟩
/-- The head in A going right. -/
def AA (L Z : Tape) : Config := ⟨L, Z, .A⟩

/-! ## The elementary moves -/

theorem l_s (L Z : Tape) : Rch (LF (tS L) Z) (LF L (app [false, true] Z)) := ⟨2, rfl⟩
theorem l_m' (L Z : Tape) : Rch (LF (tM (cons false L)) Z) (LF (cons false L) (app [false, true, true, false, true, true] Z)) :=
  ⟨22, rfl⟩
theorem l_T (L Z : Tape) : Rch (LF (tT L) Z) (FF (tS L) (cons true Z)) := ⟨8, rfl⟩
theorem l_a (L Z : Tape) : Rch (LF (tA L) Z) (FF (tM L) (cons true Z)) := ⟨8, rfl⟩
theorem l_b (L Z : Tape) : Rch (LF (tB L) (app [false, true] Z)) (AA (tA L) Z) := ⟨5, rfl⟩
theorem f_s (L Z : Tape) : Rch (FF L (app [true, false] Z)) (FF (tS L) Z) := ⟨6, rfl⟩
theorem f_m (L Z : Tape) : Rch (FF L (app [true, true, false, true, true, false] Z)) (FF (tM L) Z) := ⟨8, rfl⟩
theorem f_turn (L Z : Tape) : Rch (FF L (cons false Z)) (LF L (app [false, true] Z)) := ⟨2, rfl⟩
theorem f_111 (L Z : Tape) : Rch (FF (cons false L) (app [true, true, true] Z)) (LF (cons false L) (app [false, true, true, false] Z)) :=
  ⟨16, rfl⟩
theorem f_110 (L Z : Tape) : Rch (FF L (app [true, true, false, false, true] Z)) (AA (tB L) Z) := ⟨7, rfl⟩
theorem a_T (L Z : Tape) : Rch (AA L (app [false, true, false, true] Z)) (AA (tT L) Z) := ⟨4, rfl⟩
theorem a_m (L Z : Tape) : Rch (AA L (app [false, true, true, false, true, true] Z)) (AA (tM L) Z) := ⟨8, rfl⟩
theorem a_event (L Z : Tape) :
    Rch (AA L (app [false, true, false, true, true, false, true, true] Z)) (LF (tT L) (app [false, false, true, true] Z)) := ⟨5, rfl⟩

theorem f_end (L : Tape) : Rch (FF L (app [true, true, false, true] blank)) (FF (tM L) blank) := by
  refine ⟨10, ?_⟩
  have h : steps 10 (FF L (app [true, true, false, true] blank)) = some (FF (tM L) (tail (tail blank))) := rfl
  rw [h, tail_blank, tail_blank]
theorem a_end0 (L : Tape) : Rch (AA L blank) (FF (tS L) blank) := by
  refine ⟨7, ?_⟩
  have h : steps 7 (AA L blank) = some (FF (tS L) (tail (tail blank))) := rfl
  rw [h, tail_blank, tail_blank]
theorem a_end1' (L : Tape) :
    Rch (AA (cons false L) (app [false, true] blank)) (LF (cons false L) (app [false, true, true, false, true] blank)) := by
  refine ⟨19, ?_⟩
  have h : steps 19 (AA (cons false L) (app [false, true] blank)) =
      some (LF (cons false L) (app [false, true, true, false, true] (tail (tail blank)))) := rfl
  rw [h, tail_blank, tail_blank]

theorem head_form (L : Tape) (h : L 0 = false) : L = cons false (tail L) := by
  rw [← h]; exact (cons_head_tail L).symm

theorem l_m (L Z : Tape) (h : L 0 = false) : Rch (LF (tM L) Z) (LF L (app [false, true, true, false, true, true] Z)) := by
  rw [head_form L h]; exact l_m' _ _

theorem a_end1 (L : Tape) (h : L 0 = false) :
    Rch (AA L (app [false, true] blank)) (LF L (app [false, true, true, false, true] blank)) := by
  rw [head_form L h]; exact a_end1' _

/-! ## Rows of `s` and `T` -/

/-- `(01)^n` on the right side. -/
abbrev P (n : Nat) (Z : Tape) : Tape := rep n [false, true] Z
/-- A boundary on the right side. -/
abbrev Bd (Z : Tape) : Tape := app [false, true, true, false, true, true] Z

theorem P_succ (n : Nat) (Z : Tape) : P n (app [false, true] Z) = P (n + 1) Z := by
  induction n with
  | zero => rfl
  | succ n ih => show app [false, true] (P n (app [false, true] Z)) = _; rw [ih]; rfl

theorem eS_succ (n : Nat) (Z : Tape) : eS n (tS Z) = eS (n + 1) Z := P_succ n Z

theorem eT_succ (n : Nat) (Z : Tape) : eT n (tT Z) = eT (n + 1) Z := by
  induction n with
  | zero => rfl
  | succ n ih => show tT (eT n (tT Z)) = _; rw [ih]; rfl

theorem l_row (n : Nat) (L Z : Tape) : Rch (LF (eS n L) Z) (LF L (P n Z)) := by
  induction n generalizing Z with
  | zero => exact Rch.refl _
  | succ n ih => refine (l_s _ _).trans ?_; rw [← P_succ]; exact ih _

/-- Back over a row: every pair is restored and one more `s` appears. -/
theorem f_row (n : Nat) (L V : Tape) : Rch (FF L (cons true (P n (cons false V)))) (FF (eS (n + 1) L) V) := by
  induction n generalizing L with
  | zero => exact f_s L V
  | succ n ih => refine (f_s L (cons true (P n (cons false V)))).trans ?_; rw [← eS_succ]; exact ih _

/-- The same, entering inside the first pair. -/
theorem f_row' (n : Nat) (L V : Tape) : Rch (FF L (tail (P n (cons false V)))) (FF (eS n L) V) := by
  cases n with
  | zero => exact Rch.refl _
  | succ n => exact f_row n L V

theorem f_bd (n : Nat) (L V : Tape) :
    Rch (FF L (app [true, true, false, true, true] (P n (cons false V)))) (FF (eS n (tM L)) V) := by
  have h : P n (cons false V) = cons false (tail (P n (cons false V))) := by cases n <;> rfl
  rw [h]; exact (f_m L _).trans (f_row' n _ V)

theorem a_row (n : Nat) (L Z : Tape) : Rch (AA L (P (2 * n) Z)) (AA (eT n L) Z) := by
  induction n generalizing L with
  | zero => exact Rch.refl _
  | succ n ih =>
    refine (a_T L (P (2 * n) Z)).trans ?_
    rw [← eT_succ]; exact ih _

theorem eS_zero (n : Nat) (X : Tape) (h : X 0 = false) : eS n X 0 = false := by
  cases n with
  | zero => exact h
  | succ n => rfl
theorem eT_zero (n : Nat) (X : Tape) (h : X 0 = false) : eT n X 0 = false := by
  cases n with
  | zero => exact h
  | succ n => rfl
theorem k_zero (k : Mk) (X : Tape) (h : X 0 = false) : k.enc X 0 = false := by
  cases k with
  | o => exact h
  | _ => rfl
theorem enc_zero : ∀ (g : List Seg) (Y : Tape), Y 0 = false → enc g Y 0 = false
  | [], _, h => h
  | _ :: r, Y, h => eS_zero _ _ (eT_zero _ _ (k_zero _ _ (enc_zero r Y h)))

/-! ## One decrement -/

/-- The nearest `T` becomes `s s`, or the nearest `a` becomes `m s`; `none` if a `b` or the end of the list comes first. -/
def dec : List Seg → Option (List Seg)
  | [] => none
  | ⟨j, t + 1, k⟩ :: r => some (⟨j + 2, t, k⟩ :: r)
  | ⟨j, 0, .a⟩ :: r => some (⟨j + 1, 0, .m⟩ :: r)
  | ⟨_, 0, .b⟩ :: _ => none
  | ⟨_, 0, .o⟩ :: _ => none
  | ⟨j, 0, .m⟩ :: r => (dec r).map (⟨j, 0, .m⟩ :: ·)

theorem dec_run (Y : Tape) (hY : Y 0 = false) : ∀ (g g' : List Seg) (V : Tape), dec g = some g' →
    Rch (LF (enc g Y) (cons false V)) (FF (enc g' Y) V)
  | [], _, _, h => by simp [dec] at h
  | ⟨j, t + 1, k⟩ :: r, g', V, h => by
    simp only [dec, Option.some.injEq] at h; subst h
    refine (l_row j _ _).trans ((l_T _ _).trans ?_)
    have := f_row j (tS (eT t (k.enc (enc r Y)))) V
    rw [eS_succ] at this; exact this
  | ⟨j, 0, .a⟩ :: r, g', V, h => by
    simp only [dec, Option.some.injEq] at h; subst h
    exact (l_row j _ _).trans ((l_a _ _).trans (f_row j _ V))
  | ⟨_, 0, .b⟩ :: _, _, _, h => by simp [dec] at h
  | ⟨_, 0, .o⟩ :: _, _, _, h => by simp [dec] at h
  | ⟨j, 0, .m⟩ :: r, g', V, h => by
    simp only [dec, Option.map_eq_some_iff] at h
    obtain ⟨r', h1, rfl⟩ := h
    refine (l_row j _ _).trans ((l_m _ _ (enc_zero r Y hY)).trans ?_)
    exact (dec_run Y hY r r' _ h1).trans (f_bd j _ V)

/-! ## The reload -/

/-- A row that ends out of step: three decrements. -/
def dec3 (g : List Seg) : Option (List Seg) := (dec g).bind fun g => (dec g).bind dec

theorem event_run (Y : Tape) (hY : Y 0 = false) (g g' : List Seg) (Z : Tape) (h : dec3 g = some g') :
    Rch (LF (enc g Y) (app [false, false, true, true] (app [false, true] Z))) (AA (tB (enc g' Y)) Z) := by
  simp only [dec3, Option.bind_eq_some_iff] at h
  obtain ⟨g1, h1, g2, h2, h3⟩ := h
  refine (dec_run Y hY g g1 _ h1).trans ((f_turn _ _).trans ((dec_run Y hY g1 g2 _ h2).trans ?_))
  refine Rch.trans ?_ ((dec_run Y hY g2 g' _ h3).trans (f_110 _ Z))
  rw [head_form _ (enc_zero g2 Y hY)]
  exact f_111 _ _

/-- The plain segments right of the `b` that was hit, as rows on the right side. -/
def rows : List Nat → Tape
  | [] => blank
  | x :: r => Bd (P x (rows r))

/-- The pass to the right: marker `k`, a row of `y` pairs, further rows `r`, finished segments `g`. -/
def pass : Mk → Nat → List Nat → List Seg → Option (List Seg)
  | k, y, [], g =>
    if y % 2 = 0 then some (⟨1, y / 2, k⟩ :: g)
    else (dec (⟨0, y / 2, k⟩ :: g)).map (⟨0, 0, .m⟩ :: ·)
  | k, y, x :: r, g =>
    if y % 2 = 0 then pass .m x r (⟨0, y / 2, k⟩ :: g)
    else match x with
      | 0 => none
      | x + 1 => (dec3 (⟨0, y / 2 + 1, k⟩ :: g)).bind (pass .b x r)

theorem pass_run (Y : Tape) (hY : Y 0 = false) : ∀ (r : List Nat) (k : Mk) (y : Nat) (g g' : List Seg), pass k y r g = some g' →
    Rch (AA (k.enc (enc g Y)) (P y (rows r))) (FF (enc g' Y) blank)
  | [], k, y, g, g', h => by
    unfold pass at h
    by_cases e : y % 2 = 0
    · rw [ite_eq_left e, Option.some.injEq] at h; subst h
      have hy : y = 2 * (y / 2) := by omega
      have := (a_row (y / 2) (k.enc (enc g Y)) blank).trans (a_end0 _)
      rw [← hy] at this; exact this
    · rw [ite_eq_right e, Option.map_eq_some_iff] at h
      obtain ⟨g1, h1, rfl⟩ := h
      have hy : y = 2 * (y / 2) + 1 := by omega
      have := (a_row (y / 2) (k.enc (enc g Y)) (app [false, true] blank)).trans (a_end1 _ (eT_zero _ _ (k_zero _ _ (enc_zero g Y hY))))
      rw [P_succ, ← hy] at this
      exact this.trans ((dec_run Y hY _ g1 _ h1).trans (f_end _))
  | x :: r, k, y, g, g', h => by
    unfold pass at h
    by_cases e : y % 2 = 0
    · rw [ite_eq_left e] at h
      have hy : y = 2 * (y / 2) := by omega
      have := (a_row (y / 2) (k.enc (enc g Y)) (rows (x :: r))).trans (a_m _ _)
      rw [← hy] at this
      exact this.trans (pass_run Y hY r .m x (⟨0, y / 2, k⟩ :: g) g' h)
    · rw [ite_eq_right e] at h
      cases x with
      | zero => simp at h
      | succ x =>
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨g1, h1, h2⟩ := h
        have hy : y = 2 * (y / 2) + 1 := by omega
        have := (a_row (y / 2) (k.enc (enc g Y)) (app [false, true] (rows ((x + 1) :: r)))).trans (a_event _ _)
        rw [P_succ, ← hy] at this
        have e2 : tT (eT (y / 2) (k.enc (enc g Y))) = enc (⟨0, y / 2 + 1, k⟩ :: g) Y := rfl
        rw [e2] at this
        exact this.trans ((event_run Y hY _ g1 _ h1).trans (pass_run Y hY r .b x g1 g' h2))

/-- The plain rows right of the nearest `b` (the farthest row first) and what is left of that `b`;
`none` if something else than plain segments comes before it. -/
def split : List Seg → List Nat → Option (Nat × List Nat × List Seg)
  | ⟨j, 0, .b⟩ :: g, acc => some (j, acc, g)
  | ⟨j, 0, .m⟩ :: g, acc => split g (j :: acc)
  | _, _ => none

theorem split_run (Y : Tape) (hY : Y 0 = false) : ∀ (g : List Seg) (acc : List Nat) (x : Nat) (r : List Nat) (g' : List Seg),
    split g acc = some (x + 1, r, g') → Rch (LF (enc g Y) (rows acc)) (AA (tA (enc g' Y)) (P x (rows r)))
  | [], _, _, _, _, h => by simp [split] at h
  | ⟨j, 0, .b⟩ :: g, acc, x, r, g', h => by
    simp only [split, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact (l_row (x + 1) _ _).trans (l_b _ _)
  | ⟨j, 0, .m⟩ :: g, acc, x, r, g', h => by
    simp only [split] at h
    exact (l_row j _ _).trans ((l_m _ _ (enc_zero g Y hY)).trans (split_run Y hY g (j :: acc) x r g' h))
  | ⟨_, _ + 1, _⟩ :: _, _, _, _, _, h => by simp [split] at h
  | ⟨_, 0, .a⟩ :: _, _, _, _, _, h => by simp [split] at h
  | ⟨_, 0, .o⟩ :: _, _, _, _, _, h => by simp [split] at h

/-- The last segment gets one more `s`. -/
def bump : List Seg → List Seg
  | [] => []
  | g :: r => { g with j := g.j + 1 } :: r

/-- One trip of the head: from a new cell at the right end to the next one. -/
def next (g : List Seg) : Option (List Seg) :=
  match dec g with
  | some g' => some (bump g')
  | none => match split (bump g) [] with
    | some (x + 1, r, g') => pass .a x r g'
    | _ => none

/-- A word with the head in F on the first blank cell to its right. -/
def word (g : List Seg) (Y : Tape) : Config := FF (enc g Y) blank

theorem dec_ne_nil {g g' : List Seg} (h : dec g = some g') : g' ≠ [] := by
  intro e; subst e
  cases g with
  | nil => simp [dec] at h
  | cons a r => obtain ⟨j, t, k⟩ := a; cases t <;> cases k <;> simp [dec] at h

theorem enc_bump {g : List Seg} (h : g ≠ []) (Y : Tape) : enc (bump g) Y = tS (enc g Y) := by
  cases g with
  | nil => exact absurd rfl h
  | cons a r => rfl

/-- **One trip.** The machine follows `next`, whatever tape `Y` lies left of the word (`Y` starts with a 0). -/
theorem next_run (Y : Tape) (hY : Y 0 = false) {g g' : List Seg} (h : next g = some g') :
    ∃ n, steps (n + 2) (word g Y) = some (word g' Y) := by
  have h0 : steps 2 (word g Y) = some (LF (enc g Y) (app [false, true] blank)) := by
    have := (rfl : steps 2 (FF (enc g Y) (cons false blank)) = some (LF (enc g Y) (app [false, true] blank)))
    rw [cons_false_blank] at this; exact this
  suffices H : Rch (LF (enc g Y) (app [false, true] blank)) (word g' Y) by
    obtain ⟨n, hn⟩ := H
    exact ⟨n, steps_congr trans (by omega) (steps_seq trans h0 hn)⟩
  unfold next at h
  cases e : dec g with
  | some g1 =>
    rw [e] at h
    simp only [Option.some.injEq] at h; subst h
    have h1 := dec_run Y hY g g1 (app [true, false] blank) e
    have h2 := h1.trans (f_s _ _)
    unfold word; rw [enc_bump (dec_ne_nil e)]
    have e3 : cons false (app [true, false] blank) = app [false, true] blank := by
      show cons false (cons true (cons false blank)) = _; rw [cons_false_blank]; rfl
    rw [e3] at h2; exact h2
  | none =>
    rw [e] at h
    cases g with
    | nil => simp [bump, split] at h
    | cons s r =>
      obtain ⟨j, t, k⟩ := s
      cases t with
      | succ t => simp [dec] at e
      | zero =>
        cases k with
        | a => simp [dec] at e
        | o => simp [bump, split] at h
        | b =>
          simp only [bump, split] at h
          refine Rch.trans ?_ (pass_run Y hY [] .a j r g' h)
          have h1 := l_row j (tB (enc r Y)) (P 1 blank)
          rw [show P 1 blank = app [false, true] blank from rfl, P_succ] at h1
          exact h1.trans (l_b _ _)
        | m =>
          simp only [bump, split] at h
          revert h
          cases e1 : split r [j + 1] with
          | none => intro h; simp at h
          | some p =>
            obtain ⟨x, rr, g1⟩ := p
            cases x with
            | zero => intro h; simp at h
            | succ x =>
              intro h
              refine Rch.trans ?_ ((split_run Y hY r [j + 1] x rr g1 e1).trans (pass_run Y hY rr .a x g1 g' h))
              have h1 := l_row j (tM (enc r Y)) (P 1 blank)
              rw [show P 1 blank = app [false, true] blank from rfl, P_succ] at h1
              exact h1.trans (l_m _ _ (enc_zero r Y hY))

/-! ## Many trips -/

/-- `n` trips. -/
def iter : Nat → List Seg → Option (List Seg)
  | 0, g => some g
  | n + 1, g => (iter n g).bind next

theorem iter_run (Y : Tape) (hY : Y 0 = false) (g : List Seg) : ∀ (n : Nat) (g' : List Seg), iter n g = some g' →
    ∃ m, n ≤ m ∧ steps m (word g Y) = some (word g' Y)
  | 0, g', h => by simp only [iter, Option.some.injEq] at h; subst h; exact ⟨0, Nat.le_refl _, rfl⟩
  | n + 1, g', h => by
    simp only [iter, Option.bind_eq_some_iff] at h
    obtain ⟨g1, h1, h2⟩ := h
    obtain ⟨m, hm, e⟩ := iter_run Y hY g n g1 h1
    obtain ⟨k, e'⟩ := next_run Y hY h2
    exact ⟨m + (k + 2), by omega, steps_seq trans e e'⟩

/-- **If the map stays defined from the word `g`, no run that reaches `g` halts.** -/
theorem never_halts_of_iter {c : Config} {s : Nat} {g : List Seg} (h0 : steps s c = some (word g blank))
    (h : ∀ n, iter n g ≠ none) : ¬ Halts trans c := by
  refine not_halts_of_forall trans
    (forall_of_unbounded trans (fun m => ∃ c', steps m c = some c') (fun n => ?_) (fun _ h => h))
  cases e : iter n g with
  | none => exact absurd e (h n)
  | some g' =>
    obtain ⟨m, hm, hy⟩ := iter_run blank rfl g n g' e
    exact ⟨s + m, by omega, _, steps_seq trans h0 hy⟩

/-! ## A tape that halts -/

set_option maxRecDepth 100000 in
theorem bad_core (X Z : Tape) : Halts trans (LF (tM (tB (eS 6 (tB X)))) (app [false, true] Z)) := ⟨216, _, rfl, rfl⟩

/-- **A `b`, six `s`, a `b` and then only plain `s` up to the right end after one marker `m`: the machine halts**, for every
length `n` of the last row and whatever stands on the left. -/
theorem bad_halts (n : Nat) (X : Tape) : Halts trans (FF (eS n (tM (tB (eS 6 (tB X))))) blank) := by
  have h0 := f_turn (eS n (tM (tB (eS 6 (tB X))))) blank
  rw [cons_false_blank] at h0
  have h1 := l_row n (tM (tB (eS 6 (tB X)))) (P 1 blank)
  rw [show P 1 blank = app [false, true] blank from rfl, P_succ] at h1
  obtain ⟨k, hk⟩ := h0.trans h1
  obtain ⟨m, c, h2, h3⟩ := bad_core X (P n blank)
  exact ⟨k + m, c, steps_seq trans hk h2, h3⟩

/-! ## The two holdouts -/

/-- `T5 s6 b T3 m T1 s6 m s5 a T1 s6 b T4 m T1 s6 b T6 s2 m s1`: the run from blank tape in state A at step 14,025. -/
def gA : List Seg := [⟨0, 0, .m⟩, ⟨2, 6, .b⟩, ⟨6, 1, .m⟩, ⟨0, 4, .b⟩, ⟨6, 1, .a⟩, ⟨5, 0, .m⟩, ⟨6, 1, .m⟩, ⟨0, 3, .b⟩, ⟨6, 5, .o⟩]
/-- `T10 s6 b T4 m T1 s6 b T12 m T12 s2 m s1`: the run from blank tape in state E at step 21,931. -/
def gE : List Seg := [⟨0, 0, .m⟩, ⟨2, 12, .m⟩, ⟨0, 12, .b⟩, ⟨6, 1, .m⟩, ⟨0, 4, .b⟩, ⟨6, 10, .o⟩]

/-- The left side of `word g blank` as a list. -/
def encL (g : List Seg) : List Bool :=
  g.flatMap fun s => (List.replicate s.j [false, true]).flatten ++ (List.replicate s.t [false, true, true, true]).flatten ++
    (match s.k with
      | .m => [false, true, true, false, true, true]
      | .a => [false, true, true, true, true, false, true, true]
      | .b => [false, false, true, false, true, true]
      | .o => [])

set_option maxRecDepth 100000 in
/-- **From blank tape in state A.** -/
theorem start_A : steps 14025 init = some (word gA blank) := by
  have h : fsteps 14025 (FCfg.blank .A) = some ⟨true :: encL gA, [], .F⟩ := by decide +kernel
  exact blank_reaches trans h

set_option maxRecDepth 100000 in
/-- **From blank tape in state E** (this is the run of 1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC). -/
theorem start_E : steps 21931 (TM.blankCfg .E) = some (word gE blank) := by
  have h : fsteps 21931 (FCfg.blank .E) = some ⟨true :: encL gE, [], .F⟩ := by decide +kernel
  exact blank_reaches trans h

/-- If the map stays defined from `gA`, the machine never halts from blank tape. -/
theorem not_halts_A (h : ∀ n, iter n gA ≠ none) : ¬ HaltsFromBlank := never_halts_of_iter start_A h

/-- If the map stays defined from `gE`, the table started in state E never halts from blank tape. -/
theorem not_halts_E (h : ∀ n, iter n gE ≠ none) : ¬ Halts trans (TM.blankCfg .E) := never_halts_of_iter start_E h

/-- The map is defined for the first 2,000 trips of both runs. -/
theorem iter_2000 : (iter 2000 gA).isSome = true ∧ (iter 2000 gE).isSome = true := by decide +kernel

end H79385

#print axioms H79385.next_run
#print axioms H79385.not_halts_A
#print axioms H79385.not_halts_E
#print axioms H79385.iter_2000
#print axioms H79385.bad_halts
