import Signals
import SweepPieces

/-!
# One sweep, and many sweeps at once

`wall n R` is the head in state C at the left end of `(01101)^n`, with R behind the block.

* `sweep`: if the tape R behind the 44 cells `H` answers the 15 signals `b d b b b, b d b b b, b d b b b` and becomes R', the
  machine goes from `wall n (H R)` to `wall (n+1) (H R')`, for every n.
* `sweeps`: k sweeps are 15 k signals, the periodic word `b d b b b` repeated 3 k times.
* `digit_wd`, `row_wd`: a digit turns every 40 signals of this word into 15 signals of the same word and is then back where it
  started, whatever digit it is and wherever the word starts.  So the effect of N signals on a row of digits needs only
  arithmetic on N (`rowN`), not N rounds.
* `epoch`: k sweeps at once, for any k, if the end of the wall answers the few signals that get there (`ansE`).
* `turn`: one sweep in which the end of the wall answers differently, by running the machine on the whole wall.
-/

namespace H30773.Signals

open TM

/-- The head in state C at the left end of the block `(01101)^n`, R behind it. -/
def wall (n : Nat) (R : Tape) : Config := ⟨blank, cons false (rep n [false, true, true, false, true] R), .C⟩

/-- What the block says to the tape behind it in an ordinary sweep. -/
def talk : List (St × St) := [(.F, .E), (.D, .D), (.E, .A), (.B, .C)]

/-- The conversations after which the block is one copy longer: the block asks F first; when it gets E back it asks D, when it
gets D back it asks E, and when it gets A or F back it asks B, gets C and closes the sweep. -/
def okTalk : St → List (St × St) → Bool
  | _, [] => false
  | q, (q', t) :: v => decide (q = q') &&
    match t with
    | .E => okTalk .D v
    | .D => okTalk .E v
    | .A | .F => decide (v = [(.B, .C)])
    | _ => false

/-- The last cell of the block, while the conversation goes on. -/
theorem close_talk (n : Nat) : ∀ (v : List (St × St)) (q : St) (R R' : Tape), okTalk q v = true → Conv v R R' →
    ∃ m, 27 * n + 15 ≤ m ∧ steps m ⟨cons false (cons true (rep n [false, true, true, false, true] blank)), R, q⟩ =
      some (wall (n + 1) R')
  | [], _, _, _, h, _ => by simp [okTalk] at h
  | (q', t) :: v, q, R, R', h, hc => by
    simp only [okTalk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨S, h1, h2⟩ := hc
    obtain ⟨m1, e1⟩ := h1 (cons false (cons true (rep n [false, true, true, false, true] blank)))
    have last : ∀ t', trans t' false = some (true, .R, .B) → t = t' → v = [(.B, .C)] →
        ∃ m, 27 * n + 15 ≤ m ∧ steps m ⟨cons false (cons true (rep n [false, true, true, false, true] blank)), R, q⟩ =
          some (wall (n + 1) R') := by
      intro t' ht e hv
      subst e hv
      obtain ⟨S', h3, rfl⟩ := h2
      obtain ⟨m2, e2⟩ := h3 (cons true (cons true (rep n [false, true, true, false, true] blank)))
      have s1 : steps 1 ⟨cons true (rep n [false, true, true, false, true] blank), cons false S, t⟩ =
          some ⟨cons true (cons true (rep n [false, true, true, false, true] blank)), S, .B⟩ := by
        cases t <;> first | rfl | exact absurd ht (by decide)
      exact ⟨_, by omega, steps_seq trans e1 (steps_seq trans s1 (steps_seq trans e2 (back n S')))⟩
    cases t with
    | E =>
      obtain ⟨m, hm, e⟩ := close_talk n v .D S R' h h2
      have s1 : steps 1 ⟨cons true (rep n [false, true, true, false, true] blank), cons false S, .E⟩ =
          some ⟨cons false (cons true (rep n [false, true, true, false, true] blank)), S, .D⟩ := rfl
      exact ⟨_, by omega, steps_seq trans e1 (steps_seq trans s1 e)⟩
    | D =>
      obtain ⟨m, hm, e⟩ := close_talk n v .E S R' h h2
      have s1 : steps 1 ⟨cons true (rep n [false, true, true, false, true] blank), cons false S, .D⟩ =
          some ⟨cons false (cons true (rep n [false, true, true, false, true] blank)), S, .E⟩ := rfl
      exact ⟨_, by omega, steps_seq trans e1 (steps_seq trans s1 e)⟩
    | A => exact last .A rfl rfl (by simpa using h)
    | F => exact last .F rfl rfl (by simpa using h)
    | B => simp at h
    | C => simp at h

/-- If the tape behind the block answers such a conversation, the block gets one copy longer. -/
theorem wall_of_talk (v : List (St × St)) (hv : okTalk .F v = true) (n : Nat) (R R' : Tape) (h : Conv v R R') :
    ∃ m, 44 * n + 20 ≤ m ∧ steps m (wall n R) = some (wall (n + 1) R') := by
  have hrot : rep n [false, true, false, true, true] (cons false (cons true blank)) =
      cons false (cons true (rep n [false, true, true, false, true] blank)) :=
    (rep_rotate n [false, true] [false, true, true, false, true] [false, true, false, true, true] rfl blank).symm
  have h0 := go n R
  rw [hrot] at h0
  obtain ⟨m, hm, e⟩ := close_talk n v .F R R' hv h
  exact ⟨_, by omega, steps_seq trans h0 e⟩

/-! ## The left part of the wall -/

/-- The 44 cells between the block and the digits. -/
def H : List Bool := [false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, true, true, false, false, true, true, false, true, false, true, true, false, false, true, true, false, true, true, true, false, false, true, true, false]

/-- The n-th signal of the periodic word `b d b b b …`. -/
def sg (n : Nat) : Sig := if n % 5 = 1 then .d else .b

/-- n signals of the periodic word, from position p on. -/
def wd (p : Nat) : Nat → List Sig
  | 0 => []
  | n + 1 => sg p :: wd (p + 1) n

theorem wd_add (p a b : Nat) : wd p (a + b) = wd p a ++ wd (p + a) b := by
  induction a generalizing p with
  | zero => simp [wd]
  | succ a ih => rw [Nat.succ_add]; simp only [wd, List.cons_append]; rw [ih, show p + 1 + a = p + (a + 1) by omega]

theorem wd_mod (p q n : Nat) (h : p % 5 = q % 5) : wd p n = wd q n := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih => simp only [wd]; rw [ih (p + 1) (q + 1) (by omega)]; simp only [sg, h]

theorem H_ok : (allForms (wd 0 15)).all (fun c => chk 4000 talk H c H) = true := by decide +kernel

/-- **One sweep**, for every length of the block. -/
theorem sweep (n : Nat) (R R' : Tape) (h : Ans (wd 0 15) R R') :
    ∃ m, 44 * n + 20 ≤ m ∧ steps m (wall n (app H R)) = some (wall (n + 1) (app H R')) := by
  obtain ⟨c, hc, h⟩ := ans_form _ _ _ h
  exact wall_of_talk talk rfl n _ _ (chk_sound _ _ _ _ _ (List.all_eq_true.mp H_ok c hc) _ _ h)

/-- k sweeps, with a lower bound for the number of steps. -/
theorem sweeps (k : Nat) : ∀ (n : Nat) (R R' : Tape), Ans (wd 0 (15 * k)) R R' →
    ∃ m, 22 * (k * (k - 1)) ≤ m ∧ steps m (wall n (app H R)) = some (wall (n + k) (app H R')) := by
  induction k with
  | zero => intro n R R' h; cases h; exact ⟨0, Nat.le_refl _, rfl⟩
  | succ k ih =>
    intro n R R' h
    rw [Nat.mul_succ, wd_add] at h
    obtain ⟨S, h1, h2⟩ := ans_split _ _ _ _ h
    rw [wd_mod (0 + 15 * k) 0 15 (by omega)] at h2
    obtain ⟨a, ha, ea⟩ := ih n R S h1
    obtain ⟨b, hb, eb⟩ := sweep (n + k) S R' h2
    refine ⟨a + b, ?_, steps_seq trans ea eb⟩
    have h1 : (k + 1) * (k + 1 - 1) = k * (k - 1) + 2 * k := by
      cases k with
      | zero => rfl
      | succ j => simp only [Nat.add_sub_cancel]; rw [Nat.mul_comm 2 (j + 1), ← Nat.mul_add, Nat.mul_comm]
    rw [h1]; omega

/-! ## Many signals at once -/

/-- Where the word starts that a digit sends on. -/
def ps (x : Nat) : Nat := [1, 3, 0, 2].getD (x % 4) 0

theorem digit_append : ∀ (v w : List Sig) (x : Nat), digit (v ++ w) x =
    ((digit w (digit v x).1).1, (digit v x).2 ++ (digit w (digit v x).1).2)
  | [], w, x => by simp [digit]
  | s :: v, w, x => by simp only [List.cons_append, digit]; rw [digit_append v w]; simp

/-- 40 signals of the word: the digit is back, and sends on 15 signals of the word. -/
theorem digit_40 : ∀ p < 5, ∀ x < 32, digit (wd p 40) x = (x, wd (ps x) 15) := by decide +kernel

/-- Fewer than 40 signals: the digit sends on the beginning of that word. -/
theorem digit_lt : ∀ p < 5, ∀ x < 32, ∀ r < 40, (digit (wd p r) x).2 = wd (ps x) (digit (wd p r) x).2.length := by
  decide +kernel

/-- The effect of N signals, from position p of the word on: the new digit and the number of signals sent on. -/
def digitN (p N x : Nat) : Nat × Nat :=
  let d := digit (wd (p % 5) (N % 40)) x
  (d.1, 15 * (N / 40) + d.2.length)

theorem digit_40q (p x : Nat) (hp : p < 5) (hx : x < 32) : ∀ q : Nat, digit (wd p (40 * q)) x = (x, wd (ps x) (15 * q))
  | 0 => rfl
  | q + 1 => by
    rw [Nat.mul_succ, wd_add, digit_append, digit_40q p x hp hx q, wd_mod (p + 40 * q) p 40 (by omega), digit_40 p hp x hx,
      Nat.mul_succ, wd_add, wd_mod (ps x + 15 * q) (ps x) 15 (by omega)]

theorem digit_wd (p N x : Nat) (hx : x < 32) : digit (wd p N) x = ((digitN p N x).1, wd (ps x) (digitN p N x).2) := by
  have hp : p % 5 < 5 := Nat.mod_lt _ (by decide)
  have hN : N = 40 * (N / 40) + N % 40 := by omega
  rw [wd_mod p (p % 5) N (by omega)]
  conv => lhs; rw [hN]
  rw [wd_add, digit_append, digit_40q _ x hp hx, wd_mod (p % 5 + 40 * (N / 40)) (p % 5) _ (by omega)]
  simp only [digitN]
  rw [wd_add, wd_mod (ps x + 15 * (N / 40)) (ps x) _ (by omega), ← digit_lt _ hp x hx _ (Nat.mod_lt _ (by decide))]

/-- The effect of N signals on a row of digits: the new row, and where the word that leaves it starts and how long it is. -/
def rowN : Nat → Nat → List Nat → List Nat × Nat × Nat
  | p, N, [] => ([], p, N)
  | p, N, x :: l => let d := digitN p N x; let r := rowN (ps x) d.2 l; (d.1 :: r.1, r.2)

theorem row_wd : ∀ (l : List Nat) (p N : Nat), (∀ x ∈ l, x < 32) →
    row (wd p N) l = ((rowN p N l).1, wd (rowN p N l).2.1 (rowN p N l).2.2)
  | [], _, _, _ => rfl
  | x :: l, p, N, h => by
    simp only [row, rowN]
    rw [digit_wd p N x (h x (List.mem_cons_self ..)), row_wd l _ _ (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-! ## The end of the wall -/

/-- Run a conversation on a window that the head never leaves to the right. -/
def runC (k : Nat) : List (St × St) → List Bool → Option (List Bool)
  | [], r => some r
  | (q, t) :: v, r =>
    match win k [] r q [] with
    | some (r₁, t', _) => if t = t' then runC k v r₁ else none
    | none => none

theorem runC_sound (k : Nat) : ∀ (v : List (St × St)) (r r' : List Bool), runC k v r = some r' →
    ∀ R : Tape, Conv v (app r R) (app r' R)
  | [], r, r', h, R => by cases h; rfl
  | (q, t) :: v, r, r', h, R => by
    simp only [runC] at h
    split at h
    case h_1 r₁ t' w' hwin =>
      split at h
      case isTrue ht =>
        subst ht
        obtain ⟨R₁, h1, h2⟩ := win_sound _ _ _ _ _ _ _ _ hwin R R rfl
        have hR : R₁ = R := by
          have hw' : w' = [] := by
            have aux : ∀ (k : Nat) (l r : List Bool) (q : St) (r' : List Bool) (t : St) (w' : List (St × St)),
                win k l r q [] = some (r', t, w') → w' = [] := by
              intro k
              induction k with
              | zero => intro l r q r' t w' h; simp [win] at h
              | succ k ih =>
                intro l r q r' t w' h
                cases r with
                | nil => cases l <;> simp [win] at h
                | cons x r =>
                  cases ht : trans q x with
                  | none => cases l <;> simp [win, ht] at h
                  | some z =>
                    obtain ⟨y, dir, s⟩ := z
                    cases dir <;> cases l <;> simp [win, ht] at h
                    · exact h.2.2
                    · exact ih _ _ _ _ _ _ h
                    · exact ih _ _ _ _ _ _ h
                    · exact ih _ _ _ _ _ _ h
            exact aux _ _ _ _ _ _ _ hwin
          subst hw'; exact h1
        subst hR
        exact ⟨_, h2, runC_sound k v _ _ h _⟩
      case isFalse => simp at h
    case h_2 => simp at h

/-- The end of the wall takes a list of signals. -/
def ansE : List Sig → List Bool → Option (List Bool)
  | [], r => some r
  | s :: w, r =>
    match (forms s).findSome? (fun v => runC 4000 v r) with
    | some r₁ => ansE w r₁
    | none => none

theorem ansE_sound : ∀ (w : List Sig) (r r' : List Bool), ansE w r = some r' → ∀ R : Tape, Ans w (app r R) (app r' R)
  | [], r, r', h, R => by cases h; rfl
  | s :: w, r, r', h, R => by
    simp only [ansE] at h
    split at h
    case h_1 r₁ hf =>
      obtain ⟨v, hv, hr⟩ := List.exists_of_findSome?_eq_some hf
      exact ⟨_, ⟨v, hv, runC_sound _ _ _ _ hr R⟩, ansE_sound w _ _ h R⟩
    case h_2 => simp at h

/-! ## A whole epoch -/

/-- The wall: `H`, the digits, the end. -/
def flat (l : List Nat) (e : List Bool) : List Bool := H ++ (l.flatMap cells ++ e)

theorem app_append (v w : List Bool) (s : Tape) : app (v ++ w) s = app v (app w s) := (app_app v w s).symm

theorem flat_tape (l : List Nat) (e : List Bool) (R : Tape) : app (flat l e) R = app H (tape l (app e R)) := by
  have h : ∀ l : List Nat, app (l.flatMap cells ++ e) R = tape l (app e R) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.flatMap_cons, List.append_assoc, app_append, ih]; rfl
  rw [flat, app_append, h]

/-- k sweeps at once, by arithmetic: the new digits and the new end. -/
def epoch (k : Nat) (l : List Nat) (e : List Bool) : Option (List Bool) :=
  if l.all (· < 32) then
    let r := rowN 0 (15 * k) l
    (ansE (wd r.2.1 r.2.2) e).map (flat r.1)
  else none

theorem epoch_sound (k : Nat) (l : List Nat) (e w : List Bool) (h : epoch k l e = some w) (n : Nat) (R : Tape) :
    ∃ m, 22 * (k * (k - 1)) ≤ m ∧ steps m (wall n (app (flat l e) R)) = some (wall (n + k) (app w R)) := by
  unfold epoch at h
  split at h
  case isTrue hl =>
    have hl : ∀ x ∈ l, x < 32 := by simpa [List.all_eq_true] using hl
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨e', he, rfl⟩ := h
    have h1 := ansE_sound _ _ _ he R
    have hr := row_wd l 0 (15 * k) hl
    have h2 := digits_answer l (wd 0 (15 * k)) (app e R) (app e' R) hl (by rw [hr]; exact h1)
    rw [hr] at h2
    rw [flat_tape, flat_tape]
    exact sweeps k n _ _ h2.2
  case isFalse => simp at h

/-- The conversations of the block that occur. -/
def talks : List (List (St × St)) := [talk, [(.F, .F), (.B, .C)], [(.F, .E), (.D, .F), (.B, .C)]]

/-- One sweep by running the machine on the whole wall. -/
def turn (w : List Bool) : Option (List Bool) := talks.findSome? fun v => runC 60000 v w

theorem turn_sound (w w' : List Bool) (h : turn w = some w') (n : Nat) (R : Tape) :
    ∃ m, 44 * n + 20 ≤ m ∧ steps m (wall n (app w R)) = some (wall (n + 1) (app w' R)) := by
  obtain ⟨v, hv, hr⟩ := List.exists_of_findSome?_eq_some h
  have ok : okTalk .F v = true := (by decide : ∀ v ∈ talks, okTalk .F v = true) v hv
  exact wall_of_talk v ok n _ _ (runC_sound _ _ _ _ hr R)

end H30773.Signals
