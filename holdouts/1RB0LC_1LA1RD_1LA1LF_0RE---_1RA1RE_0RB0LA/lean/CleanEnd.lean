import Settled

/-!
# A clean right end stays clean

A tape *shows* the tokens `l` and then the right end (`Shown n l c R`; `n` bounds how far this is claimed) if the head finds these tokens one after the
other, whatever visits and walls come between.  The number `c` says how busy the right end is: `0` is the end at rest, `1` and `2` are the last two visits to a
wall that has come there, and `c + 2` means that a wall is `c` visits away.  Each visit takes one from `c`; the end at rest makes one token 1 a visit.

* `Sends l c l' c'`: **what one more wall does.**  It runs over the tokens in pairs, `x+1 y` becomes `x y+1` and `0 y` stays, until it stands in front of the end at rest.
  There it leaves `0 0`, and the end is busy.  It must not meet `0 0` in front of 0 (a bad meeting), nor a busy end.
* `Shown.front`: the machine does this.
* `sends`: a wall can be sent if there are no three tokens 0 in line with it (`InLine`) and the wall before it is far enough ahead.
* `sent_out_of_line`: **behind a wall there are no three tokens 0 in the other line**, whatever the tokens were.
* **`stays_clean`**: so the left end can send one wall after the other for ever, if the number is 0 or 1 and each wall is sent an odd number of tokens after the one
  before it.  All of them come to the end at rest as single walls.
-/

namespace H124153

open TM Piece

/-! ## The right end when a wall has come -/

def endT : Nat → Tape
  | 0 => E
  | 1 => app (pw 3 [false, true] ++ [false, false, true]) blank
  | _ => app [false, true] blank

/-- The token that a visit adds behind all others. -/
def made : Nat → List Nat
  | 0 => [1]
  | 1 => [1]
  | 2 => [0]
  | _ => []

theorem next_end1 : Next (endT 1) (app (tk 1) (endT 0)) :=
  isVisit_sound (S' := tT [1, 0]) (by decide +kernel)

theorem next_end2 : Next (endT 2) (app (tk 0) (endT 1)) :=
  isVisit_sound (S := [false, true]) (S' := tk 0 ++ (pw 3 [false, true] ++ [false, false, true])) (by decide +kernel)

/-- The wall that has come to the end at rest. -/
theorem reg_rest3 : Reg (app rest3 blank) 0 (endT 2) := by
  have e1 : app rest3 blank = app (rest3 ++ List.replicate 4 false) blank := (app_zeros _ _).symm
  have e2 : endT 2 = app ([false, true] ++ List.replicate 6 false) blank := (app_zeros _ _).symm
  rw [e1, e2]
  exact ⟨⟨16, fun _ => rfl⟩, ⟨16, fun _ => rfl⟩, ⟨31, fun _ => rfl⟩, ⟨15, fun _ => rfl⟩⟩

theorem next_endT : ∀ {c : Nat}, c ≤ 2 → ∃ z, made c = [z] ∧ Next (endT c) (app (tk z) (endT (c - 1)))
  | 0, _ => ⟨1, rfl, next_end⟩
  | 1, _ => ⟨1, rfl, next_end1⟩
  | 2, _ => ⟨0, rfl, next_end2⟩

set_option maxHeartbeats 1000000 in
/-- The end at rest turns a wall back. -/
theorem turn_E : Turn E (app rest3 blank) := by
  have e1 : E = app (tT [0] ++ List.replicate 4 false) blank := (app_zeros _ _).symm
  have e2 : app rest3 blank = app (rest3 ++ [false]) blank := (app_zeros rest3 1).symm
  rw [e1, e2]
  exact ⟨⟨21, fun _ => rfl⟩, ⟨19, fun _ => rfl⟩, ⟨19, fun _ => rfl⟩⟩

/-! ## What one wall does to the tokens -/

/-- One more wall is sent over the tokens `l` to the end `c`, which comes to rest before the wall is there. -/
inductive Sends : List Nat → Nat → List Nat → Nat → Prop
  | done : Sends [] 0 [0, 0] 3
  | pair {x y : Nat} {t t' l' : List Nat} {c c' : Nat} (e : t ++ made c = y :: t') (g : x = 0 → y = 0 → ∃ u r, t' = (u + 1) :: r)
      (h : Sends t' (c - 1) l' c') : Sends (x :: t) c ((x - 1) :: (if x = 0 then y else y + 1) :: l') (c' + 1)

theorem Sends.length {l l' : List Nat} {c c' : Nat} (h : Sends l c l' c') : (2 * c ≤ l.length + 2 ∧ (c = 1 → 1 ≤ l.length)) ∧ l'.length + 4 = 2 * c' ∧ 3 ≤ c' := by
  induction h with
  | done => decide
  | @pair x y t t' l' c c' e _ _ ih =>
    have h1 := congrArg List.length e
    have h2 : (c ≤ 2 → (made c).length = 1) ∧ (3 ≤ c → (made c).length = 0) := by
      match c with
      | 0 | 1 | 2 => simp [made]
      | c + 3 => simp [made]
    rw [List.length_append, List.length_cons] at h1
    simp only [List.length_cons]
    omega

/-! ## What a tape shows -/

def Shown : Nat → List Nat → Nat → Tape → Prop
  | 0, _, _, _ => True
  | _ + 1, [], c, R => c ≤ 2 ∧ R = endT c
  | n + 1, x :: t, c, R => ∃ y t', t ++ made c = y :: t' ∧ match x with
    | 0 => ∃ Z, Reg R y Z ∧ Shown n t' (c - 1) Z
    | u + 1 => (∃ Z, (∀ m V, Fronts m Z V → Next (rep m wall R) (app (tk (u + 1)) (app (tk (y + m)) V))) ∧ Shown n t' (c - 1) Z)
      ∧ ∀ l' c', Sends ((u + 1) :: t) c l' c' → ∃ F, Turn R F ∧ Shown n l' c' F

theorem Shown.less : ∀ {n : Nat} {l : List Nat} {c : Nat} {R : Tape}, Shown (n + 1) l c R → Shown n l c R
  | 0, _, _, _, _ => trivial
  | n + 1, [], _, _, h => h
  | n + 1, 0 :: t, c, R, ⟨y, t', e, Z, h1, h2⟩ => ⟨y, t', e, Z, h1, h2.less⟩
  | n + 1, (u + 1) :: t, c, R, ⟨y, t', e, ⟨Z, h1, h2⟩, h3⟩ => ⟨y, t', e, ⟨Z, h1, h2.less⟩, fun l' c' s => by
      obtain ⟨F, h4, h5⟩ := h3 l' c' s
      exact ⟨F, h4, h5.less⟩⟩

/-- **One more wall is sent into the tape.** -/
theorem Shown.front : ∀ {n : Nat} {l l' : List Nat} {c c' : Nat} {R : Tape}, Shown (n + 1) l c R → Sends l c l' c' →
    ∃ V, Front R V ∧ Shown n l' c' V := by
  intro n
  induction n with
  | zero =>
    intro l l' c c' R h s
    cases s with
    | done => obtain ⟨_, rfl⟩ := h; exact ⟨_, turn_E.front, trivial⟩
    | @pair x y t t' l' c c' e g s =>
      cases x with
      | zero => obtain ⟨_, _, _, Z, h1, _⟩ := h; exact ⟨_, h1.front, trivial⟩
      | succ u =>
        obtain ⟨_, _, _, _, h3⟩ := h
        obtain ⟨F, h4, _⟩ := h3 _ _ (.pair e g s)
        exact ⟨F, h4.front, trivial⟩
  | succ n ih =>
    intro l l' c c' R h s
    cases s with
    | done =>
      obtain ⟨_, rfl⟩ := h
      refine ⟨_, turn_E.front, 0, [], rfl, endT 2, reg_rest3, ?_⟩
      cases n with
      | zero => trivial
      | succ n => exact ⟨Nat.le_refl 2, rfl⟩
    | @pair x y t t' l' c c' e g s =>
      cases x with
      | succ u =>
        obtain ⟨_, _, _, _, h3⟩ := h
        obtain ⟨F, h4, h5⟩ := h3 _ _ (.pair e g s)
        exact ⟨F, h4.front, h5⟩
      | zero =>
        obtain ⟨y1, t1, e1, Z, h1, h2⟩ := h
        rw [e] at e1
        cases e1
        have m0 : made (c' + 1) = [] := by
          have := s.length.2.2
          match c', this with
          | c + 3, _ => rfl
        refine ⟨_, h1.front, y, l', by rw [m0, List.append_nil]; rfl, ?_⟩
        cases y with
        | succ w =>
          obtain ⟨V, h3, h4⟩ := ih h2 s
          exact ⟨V, reg_ahead w h3, h4⟩
        | zero =>
          obtain ⟨u, r, rfl⟩ := g rfl rfl
          obtain ⟨_, _, _, _, h3⟩ := h2
          obtain ⟨F, h4, h5⟩ := h3 _ _ s
          exact ⟨F, reg_ahead_zero h4, h5⟩

theorem made_busy {c : Nat} (h : 3 ≤ c) : made c = [] := by
  match c, h with
  | c + 3, _ => rfl

/-- **A wall that stands on the tape.** -/
theorem Shown.wall : ∀ {n x y : Nat} {t t' l' : List Nat} {c c' : Nat} {R : Tape}, Shown (n + 1) (x :: t) c R → t ++ made c = y :: t' →
    Sends t' (c - 1) l' c' → Shown n (x :: (y + 1) :: l') (c' + 1) (app wall R) := by
  intro n
  cases n with
  | zero => intros; trivial
  | succ n =>
    intro x y t t' l' c c' R h e s
    have m0 : made (c' + 1) = [] := made_busy (by have := s.length; omega)
    refine ⟨y + 1, l', by rw [m0, List.append_nil], ?_⟩
    cases x with
    | zero =>
      obtain ⟨y1, t1, e1, Z, h1, h2⟩ := h
      rw [e] at e1
      cases e1
      obtain ⟨V, h3, h4⟩ := h2.front s
      exact ⟨V, reg_wall h1 h3, h4⟩
    | succ u =>
      obtain ⟨y1, t1, e1, ⟨Z, h1, h2⟩, _⟩ := h
      rw [e] at e1
      cases e1
      obtain ⟨Z', h4, h5⟩ := h2.front s
      refine ⟨⟨Z', fun m V hV => ?_, h5⟩, fun l2 c2 s2 => ?_⟩
      · rw [rep_succ_right]
        have := h1 (m + 1) V (.succ h4 hV)
        rwa [show y + (m + 1) = y + 1 + m by omega] at this
      · have a := s.length
        have b := s2.length
        simp only [List.length_cons] at b
        omega

mutual
/-- **A token in front.** -/
theorem Shown.cons : ∀ (n x : Nat) {l : List Nat} {c : Nat} {R : Tape}, Shown (n + 1) l c R → Shown (n + 1) (x :: l) c (app (tk x) R)
  | n, 0, l, c, R, h => by
    obtain ⟨y, t', Z, e, h1, h2⟩ := Shown.next n h
    exact ⟨y, t', e, Z, reg_token h1, h2⟩
  | n, u + 1, l, c, R, h => by
    obtain ⟨y, t', Z, e, h1, h2⟩ := Shown.next n h
    refine ⟨y, t', e, ⟨Z, fun m V hV => next_token m (u + 1) y h1 hV, h2⟩, fun l' c' s => ⟨_, turn_take (app (tk u) R), ?_⟩⟩
    cases s with
    | @pair _ y2 _ t2 l' _ c' e2 g s =>
      exact Shown.wall (Shown.cons n u h) e2 s

/-- **A visit** finds the first token. -/
theorem Shown.next : ∀ (n : Nat) {l : List Nat} {c : Nat} {R : Tape}, Shown (n + 1) l c R →
    ∃ z r Z, l ++ made c = z :: r ∧ Next R (app (tk z) Z) ∧ Shown n r (c - 1) Z
  | n, [], c, R, h => by
    obtain ⟨hc, rfl⟩ := h
    obtain ⟨z, e, h⟩ := next_endT hc
    refine ⟨z, [], _, e, h, ?_⟩
    cases n with
    | zero => trivial
    | succ n => exact ⟨by omega, rfl⟩
  | n, x :: t, c, R, h => by
    have key : ∃ y t' Z, t ++ made c = y :: t' ∧ Next R (app (tk x) (app (tk y) Z)) ∧ Shown n t' (c - 1) Z := by
      cases x with
      | zero => obtain ⟨y, t', e, Z, h1, h2⟩ := h; exact ⟨y, t', Z, e, next_reg h1, h2⟩
      | succ u => obtain ⟨y, t', e, ⟨Z, h1, h2⟩, _⟩ := h; exact ⟨y, t', Z, e, h1 0 Z (.zero Z), h2⟩
    obtain ⟨y, t', Z, e, h1, h2⟩ := key
    refine ⟨x, y :: t', _, by rw [List.cons_append, e], h1, ?_⟩
    cases n with
    | zero => trivial
    | succ n => exact Shown.cons n y h2
end

/-! ## Tokens in line with a wall -/

/-- The tokens `l`, and those that the end adds up to the first token 1. -/
def full (l : List Nat) (c : Nat) : List Nat := l ++ if 2 ≤ c then [0, 1] else [1]

/-- No three tokens 0 in line with a wall that starts at the first token. -/
def InLine : List Nat → Prop
  | x :: y :: z :: t => (x = 0 → y = 0 → z ≠ 0) ∧ InLine (z :: t)
  | _ => True

theorem InLine.drop {x y : Nat} : ∀ {l : List Nat}, InLine (x :: y :: l) → InLine l
  | [], _ => trivial
  | _ :: _, h => h.2

theorem InLine.one : ∀ {l : List Nat}, InLine l → InLine (l ++ [1])
  | [], _ | [_], _ => trivial
  | [_, _], _ => ⟨fun _ _ => by decide, trivial⟩
  | _ :: _ :: z :: t, h => ⟨h.1, InLine.one (l := z :: t) h.2⟩

/-- A visit adds a token 1 at most. -/
theorem full_visit (l : List Nat) (c : Nat) : full (l ++ made c) (c - 1) = full l c ∨ full (l ++ made c) (c - 1) = full l c ++ [1] := by
  match c with
  | 0 | 1 => exact .inr rfl
  | 2 => left; simp [full, made]
  | c + 3 => left; simp [full, made]

theorem InLine.visit {l : List Nat} {c : Nat} (h : InLine (full l c)) : InLine (full (l ++ made c) (c - 1)) := by
  rcases full_visit l c with e | e <;> rw [e]
  · exact h
  · exact h.one

theorem InLine.visit_tail {l : List Nat} {c : Nat} (h : InLine (full l c).tail) : InLine (full (l ++ made c) (c - 1)).tail := by
  rcases full_visit l c with e | e <;> rw [e]
  · exact h
  · have : (full l c ++ [1]).tail = (full l c).tail ++ [1] := by
      cases l with
      | nil => simp only [full]; split <;> rfl
      | cons _ _ => rfl
    rw [this]; exact h.one

/-- **A wall can be sent** if no three tokens 0 are in line with it and the wall before it is three tokens or more ahead. -/
theorem sends : ∀ (k : Nat) {l : List Nat} {c : Nat}, l.length ≤ k → 2 * c ≤ l.length + 1 → InLine (full l c) → ∃ l' c', Sends l c l' c'
  | _, [], 0, _, _, _ => ⟨_, _, .done⟩
  | _, [], c + 1, _, h, _ => by simp only [List.length_nil] at h; omega
  | k + 1, x :: t, c, hk, hc, h => by
    have hl := InLine.visit h
    have made_len : (c ≤ 2 → (made c).length = 1) ∧ (3 ≤ c → (made c).length = 0) := by
      match c with
      | 0 | 1 | 2 => simp [made]
      | c + 3 => simp [made]
    simp only [List.length_cons] at hk hc
    cases e : t ++ made c with
    | nil =>
      have := congrArg List.length e
      rw [List.length_append, List.length_nil] at this
      omega
    | cons y t' =>
      have h1 := congrArg List.length e
      rw [List.length_append, List.length_cons] at h1
      rw [List.cons_append, e] at hl
      have ht : InLine (full t' (c - 1)) := InLine.drop (x := x) (y := y) hl
      obtain ⟨l', c', s⟩ := sends k (l := t') (c := c - 1) (by omega) (by omega) ht
      refine ⟨_, _, .pair e (fun ex ey => ?_) s⟩
      cases t' with
      | nil =>
        rw [List.length_nil] at h1
        match c, e with
        | 0, e | 1, e =>
          cases t with
          | nil => cases e; cases ey
          | cons a t => simp [made] at h1
        | 2, _ => have : (made 2).length = 1 := rfl; omega
        | c + 3, _ => omega
      | cons z r =>
        have := hl.1 ex ey
        match z, this with
        | u + 1, _ => exact ⟨u, r, rfl⟩

/-- **Behind a wall** no three tokens 0 stand in the other line. -/
theorem sent_out_of_line {l l' : List Nat} {c c' : Nat} (s : Sends l c l' c') : InLine (full l' c').tail := by
  induction s with
  | done => exact ⟨fun _ _ => by decide, trivial⟩
  | @pair x y t t' l' c c' e g s ih =>
    have hc := s.length.2.2
    generalize c - 1 = d at s
    have e1 : full ((x - 1) :: (if x = 0 then y else y + 1) :: l') (c' + 1) = (x - 1) :: (if x = 0 then y else y + 1) :: full l' c' := by
      simp only [full, List.cons_append, ite_eq_left (show 2 ≤ c' + 1 by omega), ite_eq_left (show 2 ≤ c' by omega)]
    rw [e1]
    show InLine ((if x = 0 then y else y + 1) :: full l' c')
    cases s with
    | done =>
      by_cases hx : x = 0
      · by_cases hy : y = 0
        · obtain ⟨_, _, h⟩ := g hx hy; cases h
        · exact ⟨fun h => by rw [ite_eq_left hx] at h; exact absurd h hy, ih⟩
      · exact ⟨fun h => by rw [ite_eq_right hx] at h; omega, ih⟩
    | @pair x2 y2 t2 t2' l2 _ c2 e2 g2 s2 =>
      refine ⟨fun h h2 => ?_, ih⟩
      by_cases hx : x = 0
      · rw [ite_eq_left hx] at h
        obtain ⟨u, r, h3⟩ := g hx h
        cases h3
        rw [ite_eq_right (by omega)]; omega
      · rw [ite_eq_right hx] at h; omega

/-! ## The left end sends one wall after the other -/

/-- No three tokens 0 in line with a wall that is sent behind the next token (`true`), or behind the one after it. -/
def Line (b : Bool) (L : List Nat) : Prop := InLine (if b then L.tail else L)

theorem Line.visit {b : Bool} {l : List Nat} {c : Nat} (h : Line b (full l c)) : Line b (full (l ++ made c) (c - 1)) := by
  cases b with
  | true => exact InLine.visit_tail h
  | false => exact InLine.visit h

/-- The tokens `l` and the end `c`, when a wall may be sent behind the next token (`true`), or behind the one after it: they are in order, and the last wall is
far enough ahead. -/
def Tidy (b : Bool) (l : List Nat) (c : Nat) : Prop := 2 * c ≤ l.length + 2 ∧ Line b (full l c)

theorem Tidy.eat {b : Bool} {l r : List Nat} {c z : Nat} (h : Tidy b l c) (e : l ++ made c = z :: r) : Tidy (!b) r (c - 1) := by
  obtain ⟨h1, h2⟩ := h
  have h3 := h2.visit
  have hl := congrArg List.length e
  rw [List.length_append, List.length_cons] at hl
  rw [e] at h3
  refine ⟨?_, ?_⟩
  · match c with
    | 0 | 1 | 2 => omega
    | c + 3 => rw [made_busy (by omega), List.length_nil] at hl; omega
  · cases b with
    | true => exact h3
    | false =>
      have h3 : InLine (z :: full r (c - 1)) := h3
      show InLine (full r (c - 1)).tail
      cases e2 : full r (c - 1) with
      | nil => trivial
      | cons y w => rw [e2] at h3; exact h3.drop

/-- The left end makes the tokens `0 x`, and two visits later `x` is the number. -/
theorem two_visits {n x : Nat} {l : List Nat} {c : Nat} {V : Tape} (h : Shown (n + 2) l c V) :
    ∃ k Z, steps (k + 1) (conf (some 0) (app (tT [0, x]) V)) = some (conf (some x) Z) ∧ Shown n (l ++ made c ++ made (c - 1)) (c - 2) Z := by
  obtain ⟨z, r, Z, e, h1, h2⟩ := (Shown.cons _ 0 (Shown.cons _ x h)).next
  cases e
  obtain ⟨z, r, Z', e, h3, h4⟩ := h2.next
  cases e
  have e1 : app (tT [0, x]) V = app (tk 0) (app (tk x) V) := by simp only [tT, List.append_nil, ← app_app]
  obtain ⟨k1, s1⟩ := move_some h1 (.zero Z)
  obtain ⟨k2, s2⟩ := move_none h3
  rw [← e1] at s1
  exact ⟨k1 + k2 + 1, Z', steps_congr trans (by omega) (steps_seq trans s1 s2), h4⟩

theorem two_visits_tidy {b : Bool} {l : List Nat} {c : Nat} (h1 : 2 * c ≤ l.length + 4) (h2 : Line b (full l c)) :
    Tidy b (l ++ made c ++ made (c - 1)) (c - 2) :=
  ⟨by simp only [List.length_append]; omega, h2.visit.visit⟩

/-- **One step of the left end** with the number `j` = 0 or 1 at a clean end; the number may be 1 only when a wall may be sent.  `z` is the next token.
If both are 0, the token behind it becomes the number, and the line stays the same.  If not, the number becomes `j + z - 1`.  The line changes if no wall was
sent; if one was sent, the next wall may be sent behind the token after the number.  **The end is clean again.** -/
theorem step_clean {n j : Nat} {b : Bool} {l : List Nat} {c : Nat} {R : Tape} (h : Shown (n + 4) l c R) (t : Tidy b l c)
    (hj : j = 0 ∨ j = 1 ∧ b = true) : ∃ z r, l ++ made c = z :: r ∧ ∃ k l' c' Z, Shown n l' c' Z ∧
      ((j = 0 ∧ z = 0 ∧ ∃ y r', r ++ made (c - 1) = y :: r' ∧ steps (k + 1) (conf (some j) R) = some (conf (some y) Z) ∧ Tidy b l' c') ∨
        ∃ x, z + j = x + 1 ∧ steps (k + 1) (conf (some j) R) = some (conf (some x) Z) ∧ Tidy (j == 1 || !b) l' c') := by
  obtain ⟨z, r, Z, e, h1, h2⟩ := h.next
  refine ⟨z, r, e, ?_⟩
  have t1 := t.eat e
  rcases hj with rfl | ⟨rfl, rfl⟩
  · obtain ⟨k1, s1⟩ := move_some h1 (.zero Z)
    cases z with
    | zero =>
      obtain ⟨y, r', Z', e', h3, h4⟩ := h2.next
      obtain ⟨k2, s2⟩ := move_none h3
      have t2 := t1.eat e'
      rw [Bool.not_not] at t2
      exact ⟨k1 + k2 + 1, r', _, Z', h4.less.less, .inl ⟨rfl, rfl, y, r', e', steps_congr trans (by omega) (steps_seq trans s1 s2), t2⟩⟩
    | succ x =>
      obtain ⟨k2, Z', s2, h3⟩ := two_visits (n := n) (x := x) h2.less
      exact ⟨k1 + k2 + 1, _, _, Z', h3, .inr ⟨x, rfl, steps_congr trans (by omega) (steps_seq trans s1 s2),
        two_visits_tidy (by have := t1.1; omega) t1.2⟩⟩
  · have hl := congrArg List.length e
    rw [List.length_append, List.length_cons] at hl
    have hs : 2 * (c - 1) ≤ r.length + 1 := by
      have := t.1
      match c with
      | 0 | 1 => omega
      | 2 => have : (made 2).length = 1 := rfl; omega
      | c + 3 => rw [made_busy (by omega), List.length_nil] at hl; omega
    obtain ⟨l', c', s⟩ := sends _ (Nat.le_refl _) hs t1.2
    obtain ⟨V, h3, h4⟩ := h2.front s
    obtain ⟨k1, s1⟩ := move_some h1 (.succ h3 (.zero V))
    obtain ⟨k2, Z', s2, h5⟩ := two_visits (n := n) (x := z) h4
    exact ⟨k1 + k2 + 1, _, _, Z', h5, .inr ⟨z, rfl, steps_congr trans (by omega) (steps_seq trans s1 s2),
      two_visits_tidy (by have := s.length; omega) (sent_out_of_line s)⟩⟩

/-- The left end goes on in the simple way: it sends no wall, or one wall when it may. -/
def Simple (j : Nat) (b : Bool) : Prop := j = 0 ∨ j = 1 ∧ b = true

/-- **A clean end stays clean** for `m` steps of the left end, or until the left end wants to send two walls at once, or one at the wrong place.  Every wall that
is sent before that comes alone to the end at rest (`Sends`). -/
theorem stays_clean {n : Nat} : ∀ (m : Nat) {j : Nat} {b : Bool} {l : List Nat} {c : Nat} {R : Tape}, Shown (n + 4 * m) l c R → Tidy b l c →
    ∃ i k j' b' l' c' Z, i ≤ m ∧ steps (k + i) (conf (some j) R) = some (conf (some j') Z) ∧ Shown n l' c' Z ∧ Tidy b' l' c' ∧ (i = m ∨ ¬ Simple j' b')
  | 0, j, b, l, c, R, h, t => ⟨0, 0, j, b, l, c, R, Nat.le_refl _, rfl, h, t, .inl rfl⟩
  | m + 1, j, b, l, c, R, h, t => by
    by_cases hj : Simple j b
    · obtain ⟨z, r, _, k, l1, c1, Z, h1, h2⟩ := step_clean (n := n + 4 * m) h t hj
      have h2 : ∃ x b1, steps (k + 1) (conf (some j) R) = some (conf (some x) Z) ∧ Tidy b1 l1 c1 := by
        rcases h2 with ⟨_, _, y, _, _, s, t⟩ | ⟨x, _, s, t⟩
        · exact ⟨y, b, s, t⟩
        · exact ⟨x, _, s, t⟩
      obtain ⟨x, b1, s1, t1⟩ := h2
      obtain ⟨i, k2, j', b', l', c', Z', hi, s2, h3, t3, e⟩ := stays_clean m (j := x) h1 t1
      exact ⟨i + 1, k + k2, j', b', l', c', Z', by omega, steps_congr trans (by omega) (steps_seq trans s1 s2), h3, t3,
        e.imp (by omega) id⟩
    · have less : ∀ (i : Nat), Shown (n + i) l c R → Shown n l c R := fun i => by
        induction i with
        | zero => exact id
        | succ i ih => exact fun h => ih h.less
      exact ⟨0, 0, j, b, l, c, R, by omega, rfl, less _ h, t, .inr hj⟩

/-- Any tokens and the end at rest are a start. -/
theorem shown_tokens (n : Nat) : ∀ js : List Nat, Shown (n + 1) js 0 (app (tT js) E)
  | [] => ⟨by decide, rfl⟩
  | x :: js => by
    show Shown (n + 1) (x :: js) 0 (app (tk x ++ tT js) E)
    rw [← app_app]
    exact Shown.cons n x (shown_tokens n js)

theorem tidy_tokens {b : Bool} {js : List Nat} (h : Line b (js ++ [1])) : Tidy b js 0 := ⟨by omega, h⟩

/-- For example any number of tokens 1. -/
theorem tidy_ones (b : Bool) (k : Nat) : Tidy b (List.replicate k 1) 0 := by
  have h : ∀ k, InLine (List.replicate k 1) := fun k => by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 | 1 | 2 => trivial
      | k + 3 => exact ⟨fun h => (by cases h), ih (k + 1) (by omega)⟩
  refine tidy_tokens ?_
  have e : List.replicate k 1 ++ [1] = List.replicate (k + 1) 1 := List.replicate_succ'.symm
  rw [e]
  cases b with
  | true => exact h k
  | false => exact h (k + 1)

#print axioms stays_clean
#print axioms tidy_ones

end H124153
