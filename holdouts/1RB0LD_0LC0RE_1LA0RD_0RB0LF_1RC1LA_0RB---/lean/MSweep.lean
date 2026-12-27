import MCell

/-! # Which left ends always lead to another event

Table 1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC---, the mirror of 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- with
states renamed.  Kernel only.  The lists `words`, `startWords` and `cert` are written by `py/msweep_gen.py`; the rest
is written by hand.

In `MCell.lean` three rules ask that a visit of the left tape ends well, and the rule for Q = 0 1^k holds for one left
end only.  Here the condition on the left tape is a finite list of patterns: if the left tape, read away from the event
cell, contains none of the 14 words `words` (`Clean`), then after the right side has been crossed the machine reaches
another event (`next_z0`, `next_unit`, `next_q1`), and for Q = 0 1^k as well if it does not start with one of the two
words `startWords` (`next_q2`).

The proof is a finite certificate, checked by the kernel.  The head sweeps to the left over cells it has not read yet.
A node of `cert` holds what is needed when the head is about to read the next one: the state, the cells just right of
it, from which states of the layout automaton (`ld`) the rest of the right side is accepted, and the last cells read.
Reading one more cell leads to an event, to a word that is not allowed, or to another node (`nodeOk`).  Beyond the left
end of the tape all cells are 0, and a chain of 0s has a decreasing rank, so an event always comes.

`not_halts_of_open_ends`: this machine never halts if every event of its run at which neither a rule of `MCell.lean`
nor one of these applies is followed by another event.  `c/mcell.cpp` checks the run: no such event in the first
5*10^9 steps. -/

namespace H55410M

open TM

/-! ## The layout, read cell by cell -/

/-- The automaton of `Z* 11 Q* 01`: 0 at a digit of Z, 5 at a digit of Q, 9 accepted, 10 rejected. -/
def ld : Nat → Bool → Nat
  | 0, false => 1 | 0, true => 2
  | 1, false => 3 | 1, true => 10
  | 2, false => 3 | 2, true => 5
  | 3, false => 10 | 3, true => 4
  | 4, false => 0 | 4, true => 10
  | 5, false => 6 | 5, true => 10
  | 6, false => 7 | 6, true => 9
  | 7, false => 8 | 7, true => 10
  | 8, false => 10 | 8, true => 5
  | 9, _ => 9
  | _, _ => 10

/-- Read `n` cells of a tape. -/
def lrun (s : Nat) (X : Tape) : Nat → Nat
  | 0 => s
  | n + 1 => lrun (ld s (X 0)) (tail X) n

/-- The automaton accepts the tape from state `s`. -/
def Acc (s : Nat) (X : Tape) : Prop := ∃ n, lrun s X n = 9

theorem acc_nine (X : Tape) : Acc 9 X := ⟨0, rfl⟩

theorem acc_app : ∀ (w : List Bool) (s : Nat) (X : Tape), Acc (w.foldl ld s) X → Acc s (app w X)
  | [], _, _, h => h
  | b :: w, s, X, h => by
    obtain ⟨n, hn⟩ := acc_app w (ld s b) X h
    exact ⟨n + 1, hn⟩

theorem lrun_ten (n : Nat) : ∀ X, lrun 10 X n ≠ 9 := by
  induction n with
  | zero => intro X h; exact absurd h (by simp [lrun])
  | succ n ih => intro X; exact ih (tail X)

theorem eq_cons (X : Tape) : X = cons (X 0) (tail X) := by
  funext n; cases n <;> rfl

/-- An accepted tape is in the layout. -/
theorem layout_of_lrun : ∀ (m n : Nat) (X : Tape), n ≤ m →
    (lrun 0 X n = 9 → ∃ (z q : List Bool) (B : Tape), X = enc zd z (encT B [] (q, []))) ∧
    (lrun 5 X n = 9 → ∃ (q : List Bool) (B : Tape), X = enc qd q (cons false (cons true B))) := by
  intro m
  induction m with
  | zero =>
    intro n X hn
    obtain rfl : n = 0 := by omega
    exact ⟨fun h => absurd h (by simp [lrun]), fun h => absurd h (by simp [lrun])⟩
  | succ m ih =>
    intro n X hn
    refine ⟨fun h => ?_, fun h => ?_⟩
    · match n with
      | 0 => exact absurd h (by simp [lrun])
      | 1 => cases h0 : X 0 <;> simp [lrun, h0, ld] at h
      | n + 2 =>
        cases h0 : X 0 <;> cases h1 : (tail X) 0 <;> simp only [lrun, h0, h1, ld] at h
        · match n with
          | 0 => exact absurd h (by simp [lrun])
          | 1 => cases h2 : (tail (tail X)) 0 <;> simp [lrun, h2, ld] at h
          | n + 2 =>
            cases h2 : (tail (tail X)) 0 <;> cases h3 : (tail (tail (tail X))) 0 <;> simp only [lrun, h2, h3, ld] at h
            · exact absurd h (lrun_ten _ _)
            · exact absurd h (lrun_ten _ _)
            · obtain ⟨z, q, B, e⟩ := (ih n _ (by omega)).1 h
              refine ⟨false :: z, q, B, ?_⟩
              rw [eq_cons X, eq_cons (tail X), eq_cons (tail (tail X)), eq_cons (tail (tail (tail X))), h0, h1, h2, h3, e]
              rfl
            · exact absurd h (lrun_ten _ _)
        · exact absurd h (lrun_ten _ _)
        · match n with
          | 0 => exact absurd h (by simp [lrun])
          | 1 => cases h2 : (tail (tail X)) 0 <;> simp [lrun, h2, ld] at h
          | n + 2 =>
            cases h2 : (tail (tail X)) 0 <;> cases h3 : (tail (tail (tail X))) 0 <;> simp only [lrun, h2, h3, ld] at h
            · exact absurd h (lrun_ten _ _)
            · exact absurd h (lrun_ten _ _)
            · obtain ⟨z, q, B, e⟩ := (ih n _ (by omega)).1 h
              refine ⟨true :: z, q, B, ?_⟩
              rw [eq_cons X, eq_cons (tail X), eq_cons (tail (tail X)), eq_cons (tail (tail (tail X))), h0, h1, h2, h3, e]
              rfl
            · exact absurd h (lrun_ten _ _)
        · obtain ⟨q, B, e⟩ := (ih n _ (by omega)).2 h
          refine ⟨[], q, B, ?_⟩
          rw [eq_cons X, eq_cons (tail X), h0, h1, e]
          rfl
    · match n with
      | 0 => exact absurd h (by simp [lrun])
      | 1 => cases h0 : X 0 <;> simp [lrun, h0, ld] at h
      | n + 2 =>
        cases h0 : X 0 <;> cases h1 : (tail X) 0 <;> simp only [lrun, h0, h1, ld] at h
        · match n with
          | 0 => exact absurd h (by simp [lrun])
          | 1 => cases h2 : (tail (tail X)) 0 <;> simp [lrun, h2, ld] at h
          | n + 2 =>
            cases h2 : (tail (tail X)) 0 <;> cases h3 : (tail (tail (tail X))) 0 <;> simp only [lrun, h2, h3, ld] at h
            · exact absurd h (lrun_ten _ _)
            · obtain ⟨q, B, e⟩ := (ih n _ (by omega)).2 h
              refine ⟨false :: q, B, ?_⟩
              rw [eq_cons X, eq_cons (tail X), eq_cons (tail (tail X)), eq_cons (tail (tail (tail X))), h0, h1, h2, h3, e]
              rfl
            · exact absurd h (lrun_ten _ _)
            · exact absurd h (lrun_ten _ _)
        · refine ⟨[], tail (tail X), ?_⟩
          rw [eq_cons X, eq_cons (tail X), h0, h1]
          rfl
        · exact absurd h (lrun_ten _ _)
        · exact absurd h (lrun_ten _ _)

theorem ev_of_acc {L X : Tape} (h : Acc 0 X) : Ev ⟨cons false L, cons false X, .A⟩ := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨z, q, B, rfl⟩ := (layout_of_lrun n n X (Nat.le_refl _)).1 hn
  exact ev_any L B z [] (q, [])

theorem acc_q (B : Tape) : ∀ q : List Bool, Acc 5 (enc qd q (cons false (cons true B)))
  | [] => ⟨2, rfl⟩
  | b :: q => by
    refine acc_app (qd b) 5 _ ?_
    cases b with
    | false => exact acc_q B q
    | true => exact acc_nine _

/-- The layout is accepted. -/
theorem acc_layout (B : Tape) (its : List Item) (l : Item) : ∀ z : List Bool, Acc 0 (enc zd z (encT B its l))
  | [] => by
    cases its with
    | nil => exact acc_app [true, true] 0 _ (acc_q _ l.1)
    | cons i r => exact acc_app [true, true] 0 _ (acc_q _ i.1)
  | b :: z => by
    refine acc_app (zd b) 0 _ ?_
    cases b <;> exact acc_layout B its l z

/-! ## The sweep over known cells -/

/-- What a run over known cells ends in: an event, or the head leaving to the left in a state, or neither. -/
inductive Out where
  | ev | left (q : St) (t : List Bool) | bad

/-- The automaton, started in `s`, accepts the known cells `w` followed by a tape accepted from the states in `r`. -/
def accB (r s : Nat) (w : List Bool) : Bool :=
  let x := w.foldl ld s
  x == 9 || (decide (x < 9) && r.testBit x)

/-- Is this an event? (`ls`: the known cells left of the head, nearest first; `rs`: from the head to the right.) -/
def isEv (r : Nat) (q : St) (ls rs : List Bool) : Bool :=
  match q, ls, rs with
  | .A, false :: _, false :: w => accB r 0 w
  | _, _, _ => false

/-- Run over known cells until an event or until the head leaves them to the left. -/
def sweep (r : Nat) : Nat → St → List Bool → List Bool → Out
  | 0, _, _, _ => .bad
  | n + 1, q, ls, rs =>
    match isEv r q ls rs with
    | true => .ev
    | false =>
      match rs with
      | [] => .bad
      | b :: rs =>
        match trans q b with
        | none => .bad
        | some (w, .R, p) => sweep r n p (w :: ls) rs
        | some (w, .L, p) =>
          match ls with
          | [] => .left p (w :: rs)
          | a :: ls => sweep r n p ls (a :: w :: rs)

/-- The tape is accepted from the states in `r`. -/
def Mask (r : Nat) (X : Tape) : Prop := ∀ s, s < 9 → r.testBit s = true → Acc s X

theorem acc_of_accB {r s : Nat} {w : List Bool} {X : Tape} (hX : Mask r X) (h : accB r s w = true) :
    Acc s (app w X) := by
  apply acc_app
  simp only [accB, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · rw [h]; exact acc_nine X
  · exact hX _ h.1 h.2

theorem ev_of_isEv {r : Nat} {q : St} {ls rs : List Bool} {X : Tape} (hX : Mask r X) (Y : Tape)
    (h : isEv r q ls rs = true) : Ev ⟨app ls Y, app rs X, q⟩ := by
  unfold isEv at h
  split at h
  · exact ev_of_acc (acc_of_accB hX h)
  · cases h

/-- An event, reached in any number of steps (also 0). -/
def Reach (c : Config) : Prop := ∃ s c', steps s c = some c' ∧ Ev c'

theorem reach_of_steps {s : Nat} {c c' : Config} (h : steps s c = some c') (h' : Reach c') : Reach c := by
  obtain ⟨t, d, ht, hd⟩ := h'
  exact ⟨s + t, d, steps_seq trans h ht, hd⟩

/-- What `sweep` says about the machine. -/
theorem sweep_sound {r : Nat} {X : Tape} (hX : Mask r X) (Y : Tape) :
    ∀ (n : Nat) (q : St) (ls rs : List Bool),
      match sweep r n q ls rs with
      | .ev => Reach ⟨app ls Y, app rs X, q⟩
      | .left p t => ∃ s, steps s ⟨app ls Y, app rs X, q⟩ = some ⟨tail Y, cons (Y 0) (app t X), p⟩
      | .bad => True := by
  intro n
  induction n with
  | zero => intro q ls rs; trivial
  | succ n ih =>
    intro q ls rs
    cases he : isEv r q ls rs with
    | true =>
      have e : sweep r (n + 1) q ls rs = .ev := by simp [sweep, he]
      rw [e]
      exact ⟨0, _, rfl, ev_of_isEv hX Y he⟩
    | false =>
      cases rs with
      | nil =>
        have e : sweep r (n + 1) q ls [] = .bad := by simp [sweep, he]
        rw [e]; trivial
      | cons b rs =>
        cases ht : trans q b with
        | none =>
          have e : sweep r (n + 1) q ls (b :: rs) = .bad := by simp [sweep, he, ht]
          rw [e]; trivial
        | some x =>
          obtain ⟨w, d, p⟩ := x
          cases d with
          | R =>
            have e : sweep r (n + 1) q ls (b :: rs) = sweep r n p (w :: ls) rs := by simp [sweep, he, ht]
            have h1 : steps 1 ⟨app ls Y, app (b :: rs) X, q⟩ = some ⟨app (w :: ls) Y, app rs X, p⟩ := by
              simp [steps, TM.steps, TM.step, ht]
            have h2 := ih p (w :: ls) rs
            rw [e]
            cases hs : sweep r n p (w :: ls) rs with
            | ev => rw [hs] at h2; exact reach_of_steps h1 h2
            | left p' t => rw [hs] at h2; obtain ⟨s, h2⟩ := h2; exact ⟨_, steps_seq trans h1 h2⟩
            | bad => trivial
          | L =>
            cases ls with
            | nil =>
              have e : sweep r (n + 1) q [] (b :: rs) = .left p (w :: rs) := by simp [sweep, he, ht]
              rw [e]
              exact ⟨1, by simp [steps, TM.steps, TM.step, ht]⟩
            | cons a ls =>
              have e : sweep r (n + 1) q (a :: ls) (b :: rs) = sweep r n p ls (a :: w :: rs) := by
                simp [sweep, he, ht]
              have h1 : steps 1 ⟨app (a :: ls) Y, app (b :: rs) X, q⟩ = some ⟨app ls Y, app (a :: w :: rs) X, p⟩ := by
                simp [steps, TM.steps, TM.step, ht]
              have h2 := ih p ls (a :: w :: rs)
              rw [e]
              cases hs : sweep r n p ls (a :: w :: rs) with
              | ev => rw [hs] at h2; exact reach_of_steps h1 h2
              | left p' t => rw [hs] at h2; obtain ⟨s, h2⟩ := h2; exact ⟨_, steps_seq trans h1 h2⟩
              | bad => trivial

/-! ## The certificate -/

/-- The head is about to read the next cell on the left, in state `q`; `w`: the known cells right of it; `r`: the
states from which the rest of the right side is accepted; `l`: the last cells read, in the order read (`an`: all the
cells read); `rank`: a bound for the chain of 0s; `h0`, `h1`: the node after reading a 0 or a 1. -/
structure Nd where
  q : St
  w : List Bool
  r : Nat
  an : Bool
  l : List Bool
  rank : Nat
  h0 : Nat
  h1 : Nat

/-- The words (read away from the event cell) that must not occur in the left tape. -/
def words : List (List Bool) := [
  [true, true, false, true, true, false, false, true, false, true, true, true],
  [false, false, true, false, false, false, true, false, true, true, true],
  [false, false, true, false, false, true, false, false, true, true, true],
  [true, false, true, false, false, false, true, false, true, true, true],
  [false, false, false, true, false, false, false, true, false, false],
  [true, false, true, true, false, false, true, false, false, false],
  [true, true, false, false, true, false, false, true, true, true],
  [false, false, true, true, true, false, true, false, true],
  [true, false, true, true, true, false, true, false, true],
  [true, true, false, false, true, true, true],
  [false, false, false, false, false, true],
  [true, true, true, false, false, false],
  [true, true, true, false, true, true],
  [true, true, true, true]]

/-- The left tape must not start with these when Q = 0 1^k. -/
def startWords : List (List Bool) := [
  [false, false, true, false, false, true, true, true, false, false],
  [false, false, true, true, true, false, false]]

/-- The certificate. -/
def cert : List Nd := [
  ⟨.A, [true, false], 1, false, [false], 0, 0, 3⟩,
  ⟨.C, [false, false], 332, false, [false], 1, 4, 5⟩,
  ⟨.A, [true, false, true, false, false], 324, true, [false], 2, 6, 7⟩,
  ⟨.E, [false, true, false], 1, false, [true], 2, 8, 0⟩,
  ⟨.A, [true, false], 65, false, [false, false], 0, 0, 9⟩,
  ⟨.D, [false, false, false], 332, false, [true], 1, 10, 11⟩,
  ⟨.D, [false, false, false], 332, true, [false, false], 1, 12, 13⟩,
  ⟨.E, [false, true, false, true, false, false], 324, false, [true], 2, 14, 15⟩,
  ⟨.C, [false, false, true, false], 1, false, [true, false], 1, 16, 17⟩,
  ⟨.E, [false, true, false], 65, false, [false, false, true], 2, 18, 0⟩,
  ⟨.A, [true, false], 65, false, [true, false], 0, 0, 19⟩,
  ⟨.D, [false, true, false, false], 332, false, [true, true], 3, 20, 21⟩,
  ⟨.A, [true, false], 65, false, [false, false, false], 0, 0, 22⟩,
  ⟨.D, [false, true, false, false], 332, true, [false, false, true], 3, 23, 24⟩,
  ⟨.C, [false, false, true, false, true, false, false], 324, false, [true, false], 1, 4, 25⟩,
  ⟨.A, [true, false], 65, false, [true, true], 0, 0, 26⟩,
  ⟨.A, [true, false, true, true, false], 1, false, [false, false], 0, 0, 27⟩,
  ⟨.D, [false, false, false, true, false], 1, false, [true, false, true], 1, 28, 29⟩,
  ⟨.C, [false, false], 332, false, [false, false, true, false], 1, 30, 31⟩,
  ⟨.E, [false, true, false], 1, false, [true, false, true], 2, 32, 0⟩,
  ⟨.A, [true, false, true, false, false], 324, false, [true, true, false], 2, 33, 34⟩,
  ⟨.D, [false, true, true, false, false], 332, false, [true, true, true], 1, 35, 0⟩,
  ⟨.E, [false, true, false], 65, false, [false, false, false, true], 2, 36, 0⟩,
  ⟨.A, [true, false, true, false, false], 332, true, [false, false, true, false], 2, 37, 38⟩,
  ⟨.D, [false, true, true, false, false], 332, true, [false, false, true, true], 1, 39, 40⟩,
  ⟨.D, [false, false, false, true, false, true, false, false], 324, false, [true, false, true], 4, 41, 42⟩,
  ⟨.E, [false], 332, false, [true, true, true], 2, 43, 0⟩,
  ⟨.E, [false, true, false, true, true, false], 1, false, [false, false, true], 2, 44, 0⟩,
  ⟨.A, [true, false], 1, false, [true, false, true, false], 0, 0, 19⟩,
  ⟨.D, [false, true, false, false, true, false], 1, false, [true, false, true, true], 6, 45, 46⟩,
  ⟨.A, [true, false], 65, false, [false, false, true, false, false], 0, 0, 47⟩,
  ⟨.D, [false, false, false], 332, false, [true, false, true], 1, 28, 42⟩,
  ⟨.C, [false, false, true, false], 1, false, [true, false, true, false], 1, 48, 17⟩,
  ⟨.D, [false, false, false], 332, false, [true, true, false, false], 1, 12, 49⟩,
  ⟨.E, [false, true, false, true, false, false], 324, false, [true, true, false, true], 2, 50, 51⟩,
  ⟨.A, [true, false, true, true, false, false], 332, false, [true, true, true, false], 0, 0, 52⟩,
  ⟨.C, [false, false], 332, false, [false, false, false, true, false], 1, 53, 31⟩,
  ⟨.D, [false, false, false], 332, true, [false, false, true, false, false], 1, 54, 55⟩,
  ⟨.E, [false, true, false, true, false, false], 324, false, [true, false, true], 2, 50, 56⟩,
  ⟨.A, [true, false, true, true, false, false], 324, false, [true, true, false], 0, 0, 57⟩,
  ⟨.D, [], 32, true, [false, false, true, true, true], 1, 58, 0⟩,
  ⟨.A, [true, false, false, false, true, false, true, false, false], 324, false, [true, false, true, false], 3, 59, 60⟩,
  ⟨.D, [false, true, false, false], 324, false, [true, false, true, true], 3, 61, 62⟩,
  ⟨.C, [false, false], 332, false, [true, true, true, false], 1, 63, 64⟩,
  ⟨.C, [false, false, true, false, true, true, false], 1, false, [false, false, true, false], 1, 30, 65⟩,
  ⟨.A, [true, false, true, false, false, true, false], 1, false, [true, false, true, true, false], 5, 66, 67⟩,
  ⟨.D, [false, true, true, false, false, true, false], 1, false, [true, false, true, true, true], 1, 68, 0⟩,
  ⟨.E, [false, true, false], 65, false, [false, false, true, false, false, true], 2, 69, 0⟩,
  ⟨.A, [true, false, true, true, false], 1, false, [true, false, true, false, false], 0, 0, 27⟩,
  ⟨.D, [false, true, false, false], 332, false, [true, true, false, false, true], 3, 70, 71⟩,
  ⟨.C, [false, false, true, false, true, false, false], 324, false, [true, false, true, false], 1, 72, 25⟩,
  ⟨.A, [true, false], 65, false, [true, true, false, true, true], 0, 0, 73⟩,
  ⟨.E, [false, true, false, true, true, false, false], 332, false, [true, true, true, false, true], 2, 74, 0⟩,
  ⟨.A, [true, false], 65, false, [false, false, false, true, false, false], 0, 0, 47⟩,
  ⟨.A, [true, false], 65, false, [false, false, true, false, false, false], 0, 0, 75⟩,
  ⟨.D, [false, true, false, false], 332, true, [false, false, true, false, false, true], 3, 76, 77⟩,
  ⟨.A, [true, false], 65, false, [true, false, true, true], 0, 0, 73⟩,
  ⟨.E, [false, true, false, true, true, false, false], 324, false, [true, true, false, true], 2, 74, 0⟩,
  ⟨.A, [], 324, true, [false, false, true, true, true, false], 0, 0, 78⟩,
  ⟨.E, [false, true, false, true, false, true, false, true, false, false], 324, false, [true, false, true, false, false], 2, 79, 80⟩,
  ⟨.E, [false, true, false, false, false, true, false, true, false, false], 324, false, [true, false, true], 2, 81, 82⟩,
  ⟨.A, [true, false, true, false, false], 324, false, [true, false, true, true, false], 2, 83, 34⟩,
  ⟨.D, [false, true, true, false, false], 324, false, [true, false, true, true, true], 1, 84, 0⟩,
  ⟨.A, [true, false], 65, false, [true, true, true, false, false], 0, 0, 85⟩,
  ⟨.D, [false], 65, false, [true, true, true, false, true], 1, 28, 0⟩,
  ⟨.D, [false, false, false, true, false, true, true, false], 1, false, [true, false, true], 4, 86, 42⟩,
  ⟨.D, [false, false, false, true, false, true, true, false], 1, false, [true, false, true, true, false, false], 4, 87, 88⟩,
  ⟨.E, [false, true, false, true, false, false, true, false], 1, false, [true, true, false, true], 2, 89, 90⟩,
  ⟨.A, [true, false, true, true, false, false, true, false], 1, false, [true, false, true, true, true, false], 0, 0, 91⟩,
  ⟨.C, [false, false], 332, false, [false, false, true, false, false, true, false], 1, 92, 31⟩,
  ⟨.A, [true, false, true, false, false], 332, false, [true, true, false, false, true, false], 2, 93, 38⟩,
  ⟨.D, [false, true, true, false, false], 324, false, [true, true, false, false, true, true], 1, 39, 0⟩,
  ⟨.A, [true, false], 65, false, [true, false, true, false, false], 0, 0, 9⟩,
  ⟨.E, [false], 332, false, [true, false, true, true, true], 2, 94, 0⟩,
  ⟨.C, [false, false, true, false, true, true, false, false], 324, false, [true, false, true, false], 1, 72, 95⟩,
  ⟨.E, [false, true, false], 65, false, [false, false, true, false, false, false, true], 2, 96, 0⟩,
  ⟨.A, [true, false, true, false, false], 332, false, [false, false, true, false, false, true, false], 2, 97, 38⟩,
  ⟨.D, [false, true, true, false, false], 332, true, [false, false, true, false, false, true, true], 1, 39, 98⟩,
  ⟨.E, [false], 324, false, [false, false, true, true, true, false, true], 2, 99, 0⟩,
  ⟨.C, [false, false, true, false, true, false, true, false, true, false, false], 324, false, [true, false, true, false, false, false], 1, 100, 101⟩,
  ⟨.A, [true, false], 65, false, [false, false, true], 0, 0, 102⟩,
  ⟨.C, [false, false, true, false, false], 160, false, [true, false, true, false], 1, 72, 103⟩,
  ⟨.C, [false, false, true, false, true, false, true, false, true, false, false], 324, false, [true, false, true, true], 1, 104, 105⟩,
  ⟨.D, [false, false, false], 332, false, [true, false, true, true, false, false], 1, 12, 88⟩,
  ⟨.A, [true, false, true, true, false, false], 324, false, [true, false, true, true, true, false], 0, 0, 91⟩,
  ⟨.E, [false, true, false], 65, false, [true, true, false, false, true], 2, 106, 0⟩,
  ⟨.A, [true, false, false, false, true, false, true, true, false], 1, false, [true, false, true, false], 3, 107, 108⟩,
  ⟨.A, [true, false, false, false, true, false, true, true, false], 1, false, [false, false, false], 3, 109, 110⟩,
  ⟨.D, [false, true, false, false], 324, false, [true, false, true, true, false, false, true], 2, 111, 71⟩,
  ⟨.C, [false, false, true, false, true, false, false], 72, false, [true, false, true, false], 1, 72, 112⟩,
  ⟨.A, [true, false, false, false, true, false, true, true, false], 1, false, [true, true, false, true, true], 3, 113, 114⟩,
  ⟨.E, [false], 324, false, [true, false, true, true, true, false, true], 2, 115, 0⟩,
  ⟨.A, [true, false], 65, false, [false, false, true, false, false, true, false, false], 0, 0, 116⟩,
  ⟨.D, [false, false, false], 332, false, [true, true, false, false, true, false, false], 1, 54, 117⟩,
  ⟨.C, [false, false], 332, false, [true, false, true, true, true, false], 1, 63, 118⟩,
  ⟨.D, [false, false, false, true, false, true, true, false, false], 324, false, [true, false, true], 4, 119, 42⟩,
  ⟨.C, [false, false], 332, false, [false, false, true, false, false, false, true, false], 1, 53, 120⟩,
  ⟨.D, [false, false, false], 332, false, [false, false, true, false, false, true, false, false], 1, 54, 121⟩,
  ⟨.D, [], 32, true, [false, false, true, false, false, true, true, true], 1, 122, 0⟩,
  ⟨.C, [false, false], 324, false, [false, false, true, true, true, false, true, false], 1, 72, 0⟩,
  ⟨.A, [true, false], 65, false, [false, false, false, false], 0, 0, 22⟩,
  ⟨.D, [false, false, false, true, false, true, false, true, false, true, false, false], 324, false, [true, false, true, false, false, false, true], 4, 123, 124⟩,
  ⟨.E, [false, true, false], 65, false, [false, false, true, true], 2, 125, 0⟩,
  ⟨.D, [false, false, false, true, false, false], 160, false, [true, false, true], 4, 126, 42⟩,
  ⟨.A, [true, false], 65, false, [true, false, true, true, false], 0, 0, 127⟩,
  ⟨.D, [false, false, false, true, false, true, false, true, false, true, false, false], 324, false, [true, false, true, true, true], 2, 128, 0⟩,
  ⟨.C, [false, false], 332, false, [true, true, false, false, true, false], 1, 129, 31⟩,
  ⟨.E, [false, true, false, true, false, true, false, true, true, false], 1, false, [true, false, true, false, false], 2, 130, 0⟩,
  ⟨.E, [false, true, false, false, false, true, false, true, true, false], 1, false, [true, false, true], 2, 81, 131⟩,
  ⟨.E, [false, true, false, true, false, true, false, true, true, false], 1, false, [false, false, false, false], 2, 132, 0⟩,
  ⟨.E, [false, true, false, false, false, true, false, true, true, false], 1, false, [false, false, false, true], 2, 133, 134⟩,
  ⟨.A, [true, false, true, false, false], 324, false, [true, false, true, true, false, false, true, false], 1, 135, 38⟩,
  ⟨.D, [false, false, false, true, false, true, false, false], 72, false, [true, false, true], 4, 136, 42⟩,
  ⟨.E, [false, true, false, true, false, true, false, true, true, false], 1, false, [true, true, false, true, true, false], 2, 137, 0⟩,
  ⟨.E, [false, true, false, false], 160, false, [true, false, true, true, true], 2, 138, 0⟩,
  ⟨.C, [false, false], 324, false, [true, false, true, true, true, false, true, false], 1, 72, 0⟩,
  ⟨.E, [false, true, false], 65, false, [false, false, true, false, false, true, false, false, true], 2, 69, 0⟩,
  ⟨.D, [false, true, false, false], 332, false, [true, true, false, false, true, false, false, true], 3, 76, 139⟩,
  ⟨.D, [false], 65, false, [true, false, true, true, true, false, true], 1, 140, 0⟩,
  ⟨.A, [true, false, false, false, true, false, true, true, false, false], 324, false, [true, false, true, false], 3, 141, 142⟩,
  ⟨.D, [false, false, false], 332, false, [false, false, true, false, false, false, true, false, true], 1, 28, 143⟩,
  ⟨.D, [false, true, false, false], 332, false, [false, false, true, false, false, true, false, false, true], 3, 76, 144⟩,
  ⟨.A, [], 324, true, [false, false, true, false, false, true, true, true, false], 0, 0, 78⟩,
  ⟨.A, [true, false, false, false, true, false, true, false, true, false, true, false, false], 324, false, [true, false, true, false, false, false, true, false], 3, 145, 146⟩,
  ⟨.D, [false, true, false, false], 324, false, [false, false, true, true], 3, 20, 147⟩,
  ⟨.C, [false, false], 332, false, [true, true, false], 1, 148, 149⟩,
  ⟨.A, [true, false, false, false, true, false, false], 160, false, [true, false, true, false], 3, 150, 151⟩,
  ⟨.E, [false, true, false], 65, false, [true, true, false, true], 2, 32, 0⟩,
  ⟨.A, [true, false, false, false, true, false, true, false, true, false, true, false, false], 324, false, [true, false, true, true, true, false], 1, 152, 91⟩,
  ⟨.A, [true, false], 65, false, [true, true, false, false, true, false, false], 0, 0, 153⟩,
  ⟨.C, [false, false, true, false, true, false, true, false, true, true, false], 1, false, [true, false, true, false, false, false], 1, 100, 154⟩,
  ⟨.C, [false, false, true, false, true, false, true, false, true, true, false], 1, false, [true, false, true, true], 1, 104, 155⟩,
  ⟨.C, [false, false], 324, false, [false, false, false, false, false], 1, 156, 0⟩,
  ⟨.C, [false, false, true, false, false], 160, false, [false, false, false, true, false], 1, 53, 103⟩,
  ⟨.C, [false, false, true, false, true, false, true, false, true, true, false], 1, false, [false, false, true, true], 1, 157, 158⟩,
  ⟨.D, [false, false, false], 332, false, [true, false, true, true, false, false, true, false, false], 0, 0, 117⟩,
  ⟨.A, [true, false, false, false, true, false, true, false, false], 72, false, [true, false, true, false], 3, 159, 160⟩,
  ⟨.C, [false, false, true, false, true, false, true, false, true, true, false], 1, false, [true, true, false, true, true, false, false], 1, 12, 161⟩,
  ⟨.C, [false, false, true, false, false], 160, false, [true, false, true, true, true, false], 1, 63, 162⟩,
  ⟨.D, [false, true, true, false, false], 332, false, [true, true, false, false, true, false, false, true, true], 1, 39, 0⟩,
  ⟨.A, [true, false], 65, false, [true, false, true, true, true, false, true, false], 0, 0, 0⟩,
  ⟨.E, [false, true, false, true, false, true, false, true, true, false, false], 324, false, [true, false, true, false, false], 2, 163, 0⟩,
  ⟨.E, [false, true, false, false, false, true, false, true, true, false, false], 324, false, [true, false, true], 2, 81, 164⟩,
  ⟨.D, [false, true, false, false], 332, false, [false, false, true, false, false, false, true, false, true, true], 3, 61, 0⟩,
  ⟨.D, [false, true, true, false, false], 332, false, [false, false, true, false, false, true, false, false, true, true], 1, 39, 0⟩,
  ⟨.E, [false, true, false, true, false, true, false, true, false, true, false, true, false, false], 324, false, [false, false, false, true, false, false], 2, 165, 166⟩,
  ⟨.E, [false, true, false, false], 160, false, [true, false, true, false, false, false, true, false, true], 2, 81, 167⟩,
  ⟨.D, [false, true, true, false, false], 324, false, [false, false, true, true, true], 1, 168, 0⟩,
  ⟨.A, [true, false], 65, false, [true, true, false, false], 0, 0, 85⟩,
  ⟨.D, [false, false, false], 332, false, [true, true, false, true], 1, 28, 169⟩,
  ⟨.E, [false, true, false, true, false, true, false, false], 160, false, [true, false, true, false, false], 2, 170, 171⟩,
  ⟨.E, [false, true, false, false, false, true, false, false], 160, false, [true, false, true], 2, 81, 172⟩,
  ⟨.E, [false, true, false, true, false, true, false, true, false, true, false, true, false, false], 324, false, [true, true, true, false, false], 0, 0, 173⟩,
  ⟨.E, [false, true, false], 65, false, [true, true, false, false, true, false, false, true], 2, 69, 0⟩,
  ⟨.D, [false, false, false, true, false, true, false, true, false, true, true, false], 1, false, [true, false, true, false, false, false, true], 4, 174, 124⟩,
  ⟨.D, [false, false, false, true, false, true, false, true, false, true, true, false], 1, false, [true, false, true, true, true], 2, 175, 0⟩,
  ⟨.A, [true, false], 65, false, [false, false, false, false, false], 0, 0, 0⟩,
  ⟨.A, [true, false], 65, false, [true, true, false], 0, 0, 127⟩,
  ⟨.D, [false, false, false, true, false, true, false, true, false, true, true, false], 1, false, [false, false, true, true, true], 2, 176, 0⟩,
  ⟨.E, [false, true, false, true, false, true, false, true, false, false], 72, false, [true, false, true, false, false], 2, 177, 178⟩,
  ⟨.E, [false, true, false, false, false, true, false, true, false, false], 72, false, [true, false, true], 2, 81, 179⟩,
  ⟨.D, [false, false, false, true, false, true, false, true, false, true, true, false], 1, false, [true, true, false, true, true, false, false, true], 2, 180, 181⟩,
  ⟨.D, [false, false, false, true, false, false], 160, false, [true, false, true, true, true, false, true], 4, 182, 0⟩,
  ⟨.C, [false, false, true, false, true, false, true, false, true, true, false, false], 324, false, [true, false, true, false, false, false], 1, 100, 183⟩,
  ⟨.C, [false, false, true, false, true, false, true, false, true, true, false, false], 324, false, [true, false, true, true], 1, 104, 184⟩,
  ⟨.C, [false, false], 324, false, [false, false, false, true, false, false, false], 1, 100, 185⟩,
  ⟨.A, [true, false], 65, false, [false, false, true, false, false, true], 0, 0, 102⟩,
  ⟨.C, [false, false], 324, false, [true, false, true, false, false, false, true, false, true, true], 1, 104, 0⟩,
  ⟨.A, [true, false, true, true, false, false], 324, false, [false, false, true, true, true, false], 0, 0, 78⟩,
  ⟨.D, [false, true, false, false], 324, false, [true, true, false, true, true], 3, 186, 62⟩,
  ⟨.C, [false, false, true, false, true, false, true, false, false], 160, false, [true, false, true, false, false, false], 1, 100, 187⟩,
  ⟨.C, [false, false, true, false, false], 160, false, [false, false, true], 1, 188, 189⟩,
  ⟨.C, [false, false, true, false, true, false, true, false, false], 160, false, [true, false, true, true], 1, 104, 190⟩,
  ⟨.A, [true, false], 65, false, [true, true, false, false, true], 0, 0, 191⟩,
  ⟨.A, [true, false, false, false, true, false, true, false, true, false, true, true, false], 1, false, [true, false, true, false, false, false, true, false], 3, 192, 146⟩,
  ⟨.A, [true, false, false, false, true, false, true, false, true, false, true, true, false], 1, false, [true, false, true, true, true, false], 1, 193, 91⟩,
  ⟨.A, [true, false, false, false, true, false, true, false, true, false, true, true, false], 1, false, [false, false, true, true, true, false], 1, 193, 78⟩,
  ⟨.C, [false, false, true, false, true, false, true, false, true, false, false], 72, false, [true, false, true, false, false, false], 1, 100, 194⟩,
  ⟨.A, [true, false, false, false, true, false, false], 160, false, [false, false, true], 3, 195, 196⟩,
  ⟨.C, [false, false, true, false, true, false, true, false, true, false, false], 72, false, [true, false, true, true], 1, 104, 197⟩,
  ⟨.A, [true, false, false, false, true, false, true, false, true, false, true, true, false], 1, false, [true, true, false, true, true, false, false, true, false], 1, 198, 199⟩,
  ⟨.D, [false, true, false, false], 324, false, [true, true, false, false, true, true], 3, 20, 0⟩,
  ⟨.A, [true, false, false, false, true, false, false], 160, false, [true, false, true, true, true, false, true, false], 3, 150, 0⟩,
  ⟨.D, [false, false, false, true, false, true, false, true, false, true, true, false, false], 324, false, [true, false, true, false, false, false, true], 4, 200, 124⟩,
  ⟨.D, [false, false, false, true, false, true, false, true, false, true, true, false, false], 324, false, [true, false, true, true, true], 2, 201, 0⟩,
  ⟨.D, [false, false, false], 324, false, [false, false, false, true, false, false, false, true], 1, 202, 124⟩,
  ⟨.A, [true, false, true, false, false], 324, false, [true, true, false, true, true, false], 2, 203, 34⟩,
  ⟨.D, [false, false, false, true, false, true, false, true, false, false], 160, false, [true, false, true, false, false, false, true], 4, 204, 124⟩,
  ⟨.A, [true, false], 65, false, [false, false, true, false], 0, 0, 19⟩,
  ⟨.D, [false, false, false, true, false, false], 160, false, [false, false, true, true], 4, 205, 206⟩,
  ⟨.D, [false, false, false, true, false, true, false, true, false, false], 160, false, [true, false, true, true, true], 2, 207, 0⟩,
  ⟨.E, [false], 332, false, [true, true, false, false, true, true], 2, 125, 0⟩,
  ⟨.E, [false, true, false, true, false, true, false, true, false, true, false, true, true, false], 1, false, [false, false, false, true, false, false], 2, 165, 0⟩,
  ⟨.E, [false, true, false, true, false, true, false, true, false, true, false, true, true, false], 1, false, [true, true, true, false, false], 0, 0, 0⟩,
  ⟨.D, [false, false, false, true, false, true, false, true, false, true, false, false], 72, false, [true, false, true, false, false, false, true], 4, 208, 124⟩,
  ⟨.E, [false, true, false, true, false, true, false, false], 160, false, [false, false, true, false], 2, 209, 210⟩,
  ⟨.E, [false, true, false, false], 160, false, [false, false, true, true], 2, 211, 212⟩,
  ⟨.D, [false, false, false, true, false, true, false, true, false, true, false, false], 72, false, [true, false, true, true, true], 2, 213, 0⟩,
  ⟨.E, [false, true, false, true, false, true, false, true, false, true, false, true, true, false], 1, false, [true, false, true, true, false, false, true, false, false], 0, 0, 0⟩,
  ⟨.E, [false, true, false, false], 160, false, [true, true, false, true, true, false, false, true, false, true], 2, 81, 214⟩,
  ⟨.A, [true, false, false, false, true, false, true, false, true, false, true, true, false, false], 324, false, [true, false, true, false, false, false, true, false], 3, 215, 146⟩,
  ⟨.A, [true, false, false, false, true, false, true, false, true, false, true, true, false, false], 324, false, [true, false, true, true, true, false], 1, 216, 91⟩,
  ⟨.A, [true, false, false], 160, false, [false, false, false, true, false, false, false, true, false], 0, 0, 217⟩,
  ⟨.D, [false, false, false], 332, false, [true, true, false, true, true, false, false], 1, 12, 218⟩,
  ⟨.A, [true, false, false, false, true, false, true, false, true, false, false], 160, false, [true, false, true, false, false, false, true, false], 3, 219, 146⟩,
  ⟨.A, [true, false, false, false, true, false, false], 160, false, [true, true, false], 3, 220, 221⟩,
  ⟨.D, [false, true, false, false], 324, false, [false, false, true, true, true], 2, 222, 0⟩,
  ⟨.A, [true, false, false, false, true, false, true, false, true, false, false], 160, false, [true, false, true, true, true, false], 1, 223, 91⟩,
  ⟨.A, [true, false, false, false, true, false, true, false, true, false, true, false, false], 72, false, [true, false, true, false, false, false, true, false], 3, 224, 146⟩,
  ⟨.C, [false, false, true, false, true, false, true, false, false], 160, false, [false, false, true, false, false], 1, 54, 225⟩,
  ⟨.C, [false, false, true, false, false], 160, false, [true, false, true], 1, 28, 226⟩,
  ⟨.C, [false, false, true, false, false], 160, false, [true, true, false], 1, 148, 227⟩,
  ⟨.C, [false, false], 324, false, [false, false, true, true, true], 1, 228, 0⟩,
  ⟨.A, [true, false, false, false, true, false, true, false, true, false, true, false, false], 72, false, [true, false, true, true, true, false], 1, 229, 91⟩,
  ⟨.C, [false, false], 324, false, [true, true, false, true, true, false, false, true, false, true, true], 1, 104, 0⟩,
  ⟨.E, [false, true, false, true, false, true, false, true, false, true, false, true, true, false, false], 324, false, [false, false, false, true, false, false], 2, 165, 0⟩,
  ⟨.E, [false, true, false, true, false, true, false, true, false, true, false, true, true, false, false], 324, false, [true, true, true, false, false], 0, 0, 0⟩,
  ⟨.E, [false, true, false, false], 160, false, [false, false, true, false, false, false, true, false, true], 2, 81, 230⟩,
  ⟨.D, [false, true, false, false], 332, false, [true, true, false, true, true, false, false, true], 2, 231, 71⟩,
  ⟨.E, [false, true, false, true, false, true, false, true, false, true, false, false], 160, false, [false, false, false, true, false, false], 2, 165, 232⟩,
  ⟨.E, [false, true, false, true, false, true, false, false], 160, false, [true, true, false, false], 2, 233, 234⟩,
  ⟨.E, [false, true, false, false, false, true, false, false], 160, false, [true, true, false, true], 2, 81, 235⟩,
  ⟨.A, [true, false, true, false, false], 324, false, [false, false, true, true, true, false], 1, 236, 78⟩,
  ⟨.E, [false, true, false, true, false, true, false, true, false, true, false, false], 160, false, [true, true, true, false, false], 0, 0, 234⟩,
  ⟨.E, [false, true, false, true, false, true, false, true, false, true, false, true, false, false], 72, false, [false, false, false, true, false, false], 2, 165, 237⟩,
  ⟨.D, [false, false, false, true, false, true, false, true, false, false], 160, false, [false, false, true, false, false, true], 4, 238, 124⟩,
  ⟨.D, [false, false, false, true, false, false], 160, false, [true, false, true, true], 4, 239, 240⟩,
  ⟨.D, [false, false, false, true, false, false], 160, false, [true, true, false, true], 4, 126, 169⟩,
  ⟨.A, [true, false], 65, false, [false, false, true, true, true, false], 0, 0, 78⟩,
  ⟨.E, [false, true, false, true, false, true, false, true, false, true, false, true, false, false], 72, false, [true, true, true, false, false], 0, 0, 241⟩,
  ⟨.C, [false, false], 324, false, [false, false, true, false, false, false, true, false, true, true], 1, 104, 0⟩,
  ⟨.A, [true, false, true, false, false], 332, false, [true, true, false, true, true, false, false, true, false], 1, 135, 242⟩,
  ⟨.C, [false, false, true, false, false], 160, false, [false, false, true, false, false, true], 1, 243, 189⟩,
  ⟨.C, [false, false, true, false, true, false, true, false, false], 160, false, [false, false, false], 1, 100, 244⟩,
  ⟨.C, [false, false, true, false, false], 160, false, [true, true, false, false, true], 1, 245, 246⟩,
  ⟨.C, [false, false, true, false, true, false, true, false, false], 160, false, [true, true, false, true, true], 1, 247, 190⟩,
  ⟨.D, [false, false, false], 332, false, [true, true, true, false, false], 0, 0, 49⟩,
  ⟨.A, [true, false, false, false, true, false, false], 160, false, [false, false, true, false, false, true], 3, 248, 196⟩,
  ⟨.A, [true, false, false, false, true, false, true, false, true, false, false], 160, false, [false, false, true, false, false, true, false], 3, 249, 250⟩,
  ⟨.A, [true, false, false, false, true, false, false], 160, false, [true, false, true, true, false], 3, 251, 221⟩,
  ⟨.D, [false, true, false, false], 324, false, [true, false, true, true, true], 2, 252, 0⟩,
  ⟨.A, [true, false, false, false, true, false, false], 160, false, [true, true, false, false, true], 3, 253, 254⟩,
  ⟨.E, [false, true, false, true, false, false], 332, false, [true, true, false, true, true, false, false, true, false, true], 2, 89, 255⟩,
  ⟨.A, [true, false], 65, false, [false, false, true, false, false, true, false], 0, 0, 19⟩,
  ⟨.D, [false, false, false, true, false, true, false, true, false, false], 160, false, [false, false, false, true], 4, 256, 124⟩,
  ⟨.A, [true, false], 65, false, [true, true, false, false, true, false], 0, 0, 19⟩,
  ⟨.D, [false, false, false, true, false, false], 160, false, [true, true, false, false, true, true], 4, 205, 0⟩,
  ⟨.A, [true, false], 65, false, [true, true, false, true, true, false], 0, 0, 127⟩,
  ⟨.E, [false, true, false, true, false, true, false, false], 160, false, [false, false, true, false, false, true, false], 2, 257, 210⟩,
  ⟨.E, [false, true, false, true, false, true, false, true, false, true, false, false], 160, false, [false, false, true, false, false, true, false, false], 2, 258, 259⟩,
  ⟨.E, [false, true, false, false, false, true, false, true, false, true, false, false], 160, false, [true, false, true], 2, 81, 260⟩,
  ⟨.E, [false, true, false, true, false, true, false, false], 160, false, [true, false, true, true, false, false], 2, 233, 261⟩,
  ⟨.A, [true, false, true, false, false], 324, false, [true, false, true, true, true, false], 1, 236, 91⟩,
  ⟨.E, [false, true, false, true, false, true, false, false], 160, false, [true, true, false, false, true, false], 2, 262, 210⟩,
  ⟨.E, [false, true, false, false], 160, false, [true, true, false, false, true, true], 2, 211, 0⟩,
  ⟨.A, [true, false], 65, false, [true, true, false, true, true, false, false, true, false, true, true], 0, 0, 0⟩,
  ⟨.A, [true, false, false, false, true, false, true, false, true, false, false], 160, false, [false, false, false, true, false], 3, 219, 250⟩,
  ⟨.C, [false, false, true, false, true, false, true, false, false], 160, false, [false, false, true, false, false, true, false, false], 1, 54, 263⟩,
  ⟨.C, [false, false, true, false, true, false, true, false, true, false, true, false, false], 160, false, [false, false, true, false, false, false], 1, 100, 264⟩,
  ⟨.C, [false, false, true, false, false], 160, false, [false, false, true, false, false, true, false, false, true], 1, 243, 265⟩,
  ⟨.C, [false, false, true, false, true, false, true, false, true, false, true, false, false], 160, false, [true, false, true, true], 1, 104, 266⟩,
  ⟨.C, [false, false, true, false, false], 160, false, [true, false, true, true, false, false, true], 1, 267, 246⟩,
  ⟨.C, [false, false, true, false, true, false, true, false, false], 160, false, [true, true, false, false, true, false, false], 1, 54, 268⟩,
  ⟨.D, [false, false, false, true, false, true, false, true, false, false], 160, false, [false, false, true, false, false, true, false, false, true], 4, 238, 269⟩,
  ⟨.D, [false, false, false, true, false, true, false, true, false, true, false, true, false, false], 160, false, [false, false, true, false, false, false, true], 4, 270, 124⟩,
  ⟨.D, [false, false, false, true, false, false], 160, false, [false, false, true, false, false, true, false, false, true, true], 4, 205, 0⟩,
  ⟨.D, [false, false, false, true, false, true, false, true, false, true, false, true, false, false], 160, false, [true, false, true, true, true], 2, 271, 0⟩,
  ⟨.A, [true, false], 65, false, [true, false, true, true, false, false, true, false], 0, 0, 19⟩,
  ⟨.D, [false, false, false, true, false, true, false, true, false, false], 160, false, [true, true, false, false, true, false, false, true], 4, 238, 272⟩,
  ⟨.D, [false, true, false, false], 324, false, [false, false, true, false, false, true, false, false, true, true], 3, 20, 0⟩,
  ⟨.A, [true, false, false, false, true, false, true, false, true, false, true, false, true, false, false], 160, false, [false, false, true, false, false, false, true, false], 3, 273, 217⟩,
  ⟨.A, [true, false, false, false, true, false, true, false, true, false, true, false, true, false, false], 160, false, [true, false, true, true, true, false], 1, 274, 91⟩,
  ⟨.D, [false, true, false, false], 324, false, [true, true, false, false, true, false, false, true, true], 3, 20, 0⟩,
  ⟨.E, [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false], 160, false, [false, false, false, true, false, false], 2, 165, 232⟩,
  ⟨.E, [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false], 160, false, [true, true, true, false, false], 0, 0, 234⟩]

/-- The first node again, so that `node` always gives a node that passes. -/
def node0 : Nd := ⟨.A, [true, false], 1, false, [false], 0, 0, 3⟩

def node (i : Nat) : Nd := (cert[i]?).getD node0

/-- Does the word end in `v`? -/
def endsIn (v w : List Bool) : Bool := v.isSuffixOf w

/-- The cells read so far (`w`, or ending in `w`) contain a word that is not allowed, as their end. -/
def deadB (an : Bool) (w : List Bool) : Bool := words.any (fun v => endsIn v w) || (an && startWords.contains w)

/-- After a sweep that ended in state `p` with the cells `t`, the node `m` applies. -/
def fits (r : Nat) (an : Bool) (l : List Bool) (p : St) (t : List Bool) (m : Nd) : Bool :=
  decide (m.q = p) && (m.w ++ t.drop m.w.length == t) &&
  ((List.range 9).all fun s => !m.r.testBit s || accB r s (t.drop m.w.length)) &&
  (if m.an then an && m.l == l else endsIn m.l l)

/-- Reading the cell `c` at node `n` is fine. -/
def readOk (n : Nd) (c : Bool) : Bool :=
  deadB n.an (n.l ++ [c]) ||
  match sweep n.r 100 n.q [] (c :: n.w) with
  | .ev => true
  | .bad => false
  | .left p t =>
    let m := node (if c then n.h1 else n.h0)
    fits n.r n.an (n.l ++ [c]) p t m && (c || decide (m.rank < n.rank))

def nodeOk (n : Nd) : Bool := readOk n false && readOk n true

set_option maxRecDepth 100000 in
theorem cert_ok : (cert.all nodeOk) = true := by decide +kernel

theorem all_getD {f : Nd → Bool} {d : Nd} (hd : f d = true) {L : List Nd} (h : L.all f = true) (i : Nat) :
    f ((L[i]?).getD d) = true := by
  cases e : L[i]? with
  | none => exact hd
  | some n => exact List.all_eq_true.mp h n (List.mem_of_getElem? e)

theorem node_ok (i : Nat) : nodeOk (node i) = true := all_getD (by decide +kernel : nodeOk node0 = true) cert_ok i

/-! ## Left tapes without the words -/

/-- No word of `words` occurs in the tape. -/
def Clean (L : Tape) : Prop := ∀ (u : List Bool) (Y : Tape), L = app u Y → ∀ v ∈ words, ¬ v <:+ u

/-- The tape does not start with a word of `startWords`. -/
def CleanStart (L : Tape) : Prop := ∀ (u : List Bool) (Y : Tape), L = app u Y → u ∉ startWords

/-- All cells from some place on are 0. -/
def Finite (L : Tape) : Prop := ∃ u, L = app u blank

/-- The node `n` applies at the unread tape `y` of the left tape `L`. -/
def Fits (L : Tape) (n : Nd) (y : Tape) : Prop :=
  ∃ u, L = app u y ∧ n.l <:+ u ∧ (n.an = true → n.l = u ∧ CleanStart L)

theorem not_dead {L y : Tape} (hL : Clean L) {an : Bool} {l : List Bool} (h : ∃ u, L = app u y ∧ l <:+ u ∧
    (an = true → l = u ∧ CleanStart L)) : deadB an l = false := by
  obtain ⟨u, e, hs, ha⟩ := h
  cases hd : deadB an l with
  | false => rfl
  | true =>
    simp only [deadB, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, endsIn, List.isSuffixOf_iff_suffix,
      List.contains_iff_mem] at hd
    rcases hd with ⟨v, hv, h⟩ | ⟨h1, h2⟩
    · exact absurd (h.trans hs) (hL u y e v hv)
    · obtain ⟨h3, h4⟩ := ha h1
      exact absurd (h3 ▸ h2) (h4 u y e)

theorem app_snoc (u : List Bool) (y : Tape) : app u y = app (u ++ [y 0]) (tail y) := by
  rw [← app_app]
  exact congrArg (app u) (eq_cons y)

/-- What `fits` gives: the run goes on from the node `m`. -/
theorem fits_sound {r : Nat} {X : Tape} (hX : Mask r X) {an : Bool} {l : List Bool} {p : St} {t : List Bool} {m : Nd}
    (h : fits r an l p t m = true) {L y : Tape}
    (hu : ∃ u, L = app u y ∧ l <:+ u ∧ (an = true → l = u ∧ CleanStart L)) :
    m.q = p ∧ Fits L m y ∧ ∃ X', app t X = app m.w X' ∧ Mask m.r X' := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨u, e, hs, ha⟩ := hu
  refine ⟨h1, ?_, app (t.drop m.w.length) X, ?_, ?_⟩
  · cases hm : m.an with
    | true =>
      simp only [hm, ite_true, Bool.and_eq_true, beq_iff_eq] at h4
      obtain ⟨h5, h6⟩ := h4
      exact ⟨u, e, h6 ▸ hs, fun _ => ⟨h6.trans (ha h5).1, (ha h5).2⟩⟩
    | false =>
      simp only [hm, Bool.false_eq_true, ite_false, endsIn, List.isSuffixOf_iff_suffix] at h4
      exact ⟨u, e, h4.trans hs, fun h => absurd h (by simp [hm])⟩
  · rw [app_app, h2]
  · intro s hs9 hb
    rcases h3 s hs9 with h | h
    · rw [hb] at h; cases h
    · exact acc_of_accB hX h

/-- Reading one more cell at a node: an event, or the next node (of smaller rank after a 0). -/
theorem read_sound {L : Tape} (hL : Clean L) (i : Nat) {y : Tape} (hf : Fits L (node i) y) {X : Tape}
    (hX : Mask (node i).r X) :
    Reach ⟨tail y, cons (y 0) (app (node i).w X), (node i).q⟩ ∨
    ∃ (j : Nat) (X' : Tape) (s : Nat), Fits L (node j) (tail y) ∧ Mask (node j).r X' ∧
      (y 0 = false → (node j).rank < (node i).rank) ∧
      steps s ⟨tail y, cons (y 0) (app (node i).w X), (node i).q⟩ =
        some ⟨tail (tail y), cons (tail y 0) (app (node j).w X'), (node j).q⟩ := by
  have hn := node_ok i
  generalize node i = n at *
  have hr : readOk n (y 0) = true := by
    simp only [nodeOk, Bool.and_eq_true] at hn
    cases y 0 with
    | false => exact hn.1
    | true => exact hn.2
  obtain ⟨u, e, hs, ha⟩ := hf
  have hu : ∃ u, L = app u (tail y) ∧ (n.l ++ [y 0]) <:+ u ∧ (n.an = true → n.l ++ [y 0] = u ∧ CleanStart L) := by
    refine ⟨u ++ [y 0], e.trans (app_snoc u y), ?_, fun h => ⟨by rw [(ha h).1], (ha h).2⟩⟩
    obtain ⟨p, hp⟩ := hs
    exact ⟨p, by rw [← List.append_assoc, hp]⟩
  have hd := not_dead hL hu
  simp only [readOk, hd, Bool.false_or] at hr
  have h := sweep_sound hX (tail y) 100 n.q [] (y 0 :: n.w)
  cases hw : sweep n.r 100 n.q [] (y 0 :: n.w) with
  | bad => rw [hw] at hr; cases hr
  | ev => rw [hw] at h; exact Or.inl h
  | left p t =>
    rw [hw] at h hr
    obtain ⟨s, h⟩ := h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
    obtain ⟨h1, h2⟩ := hr
    obtain ⟨hq, hf, X', ex, hm⟩ := fits_sound hX h1 hu
    refine Or.inr ⟨_, X', s, hf, hm, ?_, ?_⟩
    · intro h0
      rcases h2 with h2 | h2
      · rw [h0] at h2; cases h2
      · exact h2
    · rw [hq, ← ex]; exact h

/-- **From every node an event is reached**, if the left tape is clean and has finitely many 1s. -/
theorem reach_node {L : Tape} (hL : Clean L) : ∀ (v : List Bool) (i : Nat), Fits L (node i) (app v blank) →
    ∀ X, Mask (node i).r X →
    Reach ⟨tail (app v blank), cons (app v blank 0) (app (node i).w X), (node i).q⟩ := by
  intro v
  induction v with
  | nil =>
    have key : ∀ (k i : Nat), (node i).rank < k → Fits L (node i) blank → ∀ X, Mask (node i).r X →
        Reach ⟨tail blank, cons (blank 0) (app (node i).w X), (node i).q⟩ := by
      intro k
      induction k with
      | zero => intro i h; exact absurd h (Nat.not_lt_zero _)
      | succ k ih =>
        intro i hk hf X hX
        rcases read_sound hL i hf hX with h | ⟨j, X', s, hf', hX', hr, hs⟩
        · exact h
        · exact reach_of_steps hs (ih j (by have := hr rfl; omega) hf' X' hX')
    intro i hf X hX
    exact key _ i (Nat.lt_succ_self _) hf X hX
  | cons b v ih =>
    intro i hf X hX
    rcases read_sound hL i hf hX with h | ⟨j, X', s, hf', hX', _, hs⟩
    · exact h
    · exact reach_of_steps hs (ih j hf' X' hX')

/-- The start of a sweep: known cells, and the node that applies when the head leaves them to the left. -/
def startOk (r : Nat) (q : St) (ls rs : List Bool) (an : Bool) (i : Nat) : Bool :=
  match sweep r 100 q ls rs with
  | .left p t => fits r an [false] p t (node i)
  | _ => false

theorem reach_start {r : Nat} {q : St} {ls rs : List Bool} {an : Bool} {i : Nat} (h : startOk r q ls rs an i = true)
    {y X : Tape} (hL : Clean (cons false y)) (hs : an = true → CleanStart (cons false y)) (hy : Finite (cons false y))
    (hX : Mask r X) : Reach ⟨app ls y, app rs X, q⟩ := by
  have hy' : ∃ v, y = app v blank := by
    obtain ⟨u, e⟩ := hy
    cases u with
    | nil => exact ⟨[], congrArg tail e⟩
    | cons b u => exact ⟨u, congrArg tail e⟩
  obtain ⟨v, rfl⟩ := hy'
  have h1 := sweep_sound hX (app v blank) 100 q ls rs
  unfold startOk at h
  cases hw : sweep r 100 q ls rs with
  | ev => rw [hw] at h; cases h
  | bad => rw [hw] at h; cases h
  | left p t =>
    rw [hw] at h h1
    obtain ⟨s, h1⟩ := h1
    obtain ⟨hq, hf, X', ex, hm⟩ := fits_sound hX h
      (L := cons false (app v blank)) (y := app v blank) ⟨[false], rfl, List.suffix_refl _, fun h => ⟨rfl, hs h⟩⟩
    refine reach_of_steps h1 ?_
    rw [ex, ← hq]
    exact reach_node hL v i hf X' hm

/-! ## The rules -/

theorem next_of_reach {s : Nat} {c c' : Config} (h : steps (s + 1) c = some c') (h' : Reach c') : Next c := by
  obtain ⟨t, d, ht, hd⟩ := h'
  exact ⟨s + t, d, steps_congr trans (by omega) (steps_seq trans h ht), hd⟩

theorem mask_one {X : Tape} (h : Acc 0 X) : Mask 1 X := by
  intro s hs hb
  match s with
  | 0 => exact h
  | s + 1 => rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow] at hb; simp at hb

theorem mask_zero (X : Tape) : Mask 0 X := by
  intro s _ hb
  simp at hb

/-- `0100` repeated, then `0101`: accepted from the states 5 and 7. -/
theorem mask_rep (T : Tape) : ∀ k : Nat,
    Mask 160 (rep k [false, true, false, false] (cons false (cons true (cons false (cons true T))))) := by
  have h7 : ∀ k : Nat, Acc 7 (rep k [false, true, false, false] (cons false (cons true (cons false (cons true T))))) := by
    intro k
    induction k with
    | zero => exact ⟨4, rfl⟩
    | succ k ih => exact acc_app [false, true, false, false] 7 _ ih
  intro k s hs hb
  match s, hs, hb with
  | 5, _, _ =>
    cases k with
    | zero => exact ⟨2, rfl⟩
    | succ k => exact ⟨2, rfl⟩
  | 7, _, _ => exact h7 k
  | 0, _, hb => exact absurd hb (by decide)
  | 1, _, hb => exact absurd hb (by decide)
  | 2, _, hb => exact absurd hb (by decide)
  | 3, _, hb => exact absurd hb (by decide)
  | 4, _, hb => exact absurd hb (by decide)
  | 6, _, hb => exact absurd hb (by decide)
  | 8, _, hb => exact absurd hb (by decide)

/-- After the right half of an ordinary event. -/
theorem reach_left {y X : Tape} (hL : Clean (cons false y)) (hy : Finite (cons false y)) (hX : Acc 0 X) :
    Reach ⟨y, cons false (cons false X), .D⟩ :=
  reach_start (r := 1) (ls := []) (rs := [false, false]) (an := false) (i := 0) (by decide +kernel) hL
    (fun h => by cases h) hy (mask_one hX)

/-- Z starts with 0. -/
theorem next_z0 {y : Tape} (hL : Clean (cons false y)) (hy : Finite (cons false y)) (B : Tape) (z : List Bool)
    (its : List Item) (l : Item) : Next ⟨cons false y, cons false (enc zd (false :: z) (encT B its l)), .A⟩ := by
  obtain ⟨t1, h1⟩ := event_right (B := B) (show evNext (false :: z) its l = some (true :: z, its, l) from rfl) y
  cases t1 with
  | zero => cases congrArg TM.Cfg.st (Option.some.inj h1)
  | succ s => exact next_of_reach h1 (reach_left hL hy (acc_layout B its l (true :: z)))

/-- Z empty, the right side takes a unit. -/
theorem next_unit {y : Tape} (hL : Clean (cons false y)) (hy : Finite (cons false y)) {X B : Tape} {its : List Item}
    {l : Item} (h : UD X (encT B its l)) : Next ⟨cons false y, cons false X, .A⟩ := by
  obtain ⟨y1, y2, u1, ub, u2, u3⟩ := h
  have s0 : steps 1 ⟨cons false y, cons false X, .A⟩ = some ⟨cons true (cons false y), X, .B⟩ := rfl
  obtain ⟨t1, c1⟩ := u1 true (cons false y)
  have s1 : steps 1 ⟨cons false y, cons true y1, .E⟩ = some ⟨cons false (cons false y), y1, .F⟩ := rfl
  obtain ⟨t2, c2⟩ := ub false (cons false y)
  have s2 : steps 1 ⟨cons false y, cons false y1, .C⟩ = some ⟨cons false (cons false y), y1, .A⟩ := rfl
  obtain ⟨t3, c3⟩ := u2 false (cons false y)
  have s3 : steps 3 ⟨cons false y, cons false y2, .E⟩ = some ⟨cons true (cons false y), y2, .B⟩ := rfl
  obtain ⟨t4, c4⟩ := u3 true (cons false y)
  have s4 : steps 1 ⟨cons false y, cons true (encT B its l), .C⟩ =
      some ⟨y, cons false (cons false (encT B its l)), .D⟩ := rfl
  have H := steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3
    (steps_seq trans s3 (steps_seq trans c4 s4))))))
  exact next_of_reach (steps_congr trans (Nat.add_comm 1 _) (steps_seq trans s0 H))
    (reach_left hL hy (acc_layout B its l []))

/-- **Q = 1^w, then `01 00`, on every clean left tape.** -/
theorem next_q1 (w : Nat) {y : Tape} (hL : Clean (cons false y)) (hy : Finite (cons false y)) (T : Tape) :
    Next ⟨cons false y, cons false (cons true (cons true (rep w [false, true, false, true] (endT T)))), .A⟩ := by
  have s0 : steps 1 ⟨cons false y, cons false (cons true (cons true (rep w [false, true, false, true] (endT T)))), .A⟩ =
      some ⟨cons true (cons false y), cons true (cons true (rep w [false, true, false, true] (endT T))), .B⟩ := rfl
  have v : Vis .B (cons true (cons true (rep w [false, true, false, true] (endT T)))) .A
      (crossOut w (cons true (cons false (cons true T)))) := cross_end w (e_A_0100 T)
  obtain ⟨t1, c1⟩ := v true (cons false y)
  refine next_of_reach (steps_congr trans (Nat.add_comm 1 _) (steps_seq trans s0 c1)) ?_
  cases w with
  | zero =>
    exact reach_start (r := 0) (ls := [false]) (rs := [true, true, false, true, true, false, true]) (an := false)
      (i := 1) (by decide +kernel) hL (fun h => by cases h) hy (mask_zero T)
  | succ w =>
    exact reach_start (r := 160) (ls := [false]) (rs := [true, true, false, true, true, false, false]) (an := false)
      (i := 1) (by decide +kernel) hL (fun h => by cases h) hy (mask_rep T w)

/-- **Q = 0 1^k, then `01 00`, on every clean left tape that starts well.** -/
theorem next_q2 (k : Nat) {y : Tape} (hL : Clean (cons false y)) (hs : CleanStart (cons false y))
    (hy : Finite (cons false y)) (T : Tape) :
    Next ⟨cons false y, cons false (cons true (cons true (app [false, false, false, true]
        (rep k [false, true, false, true] (endT T))))), .A⟩ := by
  have s0 : steps 1 ⟨cons false y, cons false (cons true (cons true (app [false, false, false, true]
        (rep k [false, true, false, true] (endT T))))), .A⟩ =
      some ⟨cons true (cons false y), cons true (cons true (app [false, false, false, true]
        (rep k [false, true, false, true] (endT T)))), .B⟩ := rfl
  obtain ⟨t1, c1⟩ := hit_a2 k (e_A_0100 T) true (cons false y)
  generalize hR : cons false (rep (k + 1) [false, true, false, false] (cons false (cons true (cons false (cons true T))))) = R at c1
  have s1 : steps 3 ⟨cons false y, cons true (cons false R), .D⟩ =
      some ⟨y, cons false (cons false (cons true R)), .D⟩ := rfl
  refine next_of_reach (steps_congr trans (Nat.add_comm 1 _) (steps_seq trans s0 (steps_seq trans c1 s1))) ?_
  subst hR
  cases k with
  | zero =>
    exact reach_start (r := 0) (ls := [])
      (rs := [false, false, true, false, false, true, false, false, false, true, false, true]) (an := true)
      (i := 2) (by decide +kernel) hL (fun _ => hs) hy (mask_zero T)
  | succ k =>
    exact reach_start (r := 160) (ls := [])
      (rs := [false, false, true, false, false, true, false, false, false, true, false, false]) (an := true)
      (i := 2) (by decide +kernel) hL (fun _ => hs) hy (mask_rep T k)

/-! ## The condition that is left -/

/-- The left tape of every configuration of the run has finitely many 1s. -/
theorem finite_left : ∀ (t : Nat) (c c' : Config), Finite c.l → steps t c = some c' → Finite c'.l := by
  intro t
  induction t with
  | zero => intro c c' h e; cases (Option.some.inj e); exact h
  | succ t ih =>
    intro c c' h e
    cases hs : TM.step trans c with
    | none => simp [steps, TM.steps, hs] at e
    | some d =>
      have e' : steps t d = some c' := by
        have := TM.steps_succ_of_step trans t hs
        exact this.symm.trans e
      refine ih d c' ?_ e'
      obtain ⟨u, hu⟩ := h
      unfold TM.step at hs
      split at hs
      · cases hs
      · cases (Option.some.inj hs); exact ⟨_ :: u, by rw [hu]; rfl⟩
      · cases (Option.some.inj hs)
        cases u with
        | nil => exact ⟨[], by rw [hu]; rfl⟩
        | cons b u => exact ⟨u, by rw [hu]; rfl⟩

/-- One of the shapes of the right side that lead to another event on a clean left tape. -/
inductive Shape : Tape → Prop
  | z0 (B : Tape) (z : List Bool) (its : List Item) (l : Item) : Shape (enc zd (false :: z) (encT B its l))
  | unit (X B : Tape) (its : List Item) (l : Item) : UD X (encT B its l) → Shape X
  | q1 (w : Nat) (T : Tape) : Shape (cons true (cons true (rep w [false, true, false, true] (endT T))))

/-- Q = 0 1^k, then `01 00`. -/
def ShapeQ2 (X : Tape) : Prop := ∃ (k : Nat) (T : Tape), X = cons true (cons true (app [false, false, false, true]
  (rep k [false, true, false, true] (endT T))))

/-- The left tape has none of the words, and the right side one of the shapes. -/
def GoodEnd (c : Config) : Prop := ∃ y X : Tape, c = ⟨cons false y, cons false X, .A⟩ ∧ Clean (cons false y) ∧
  (Shape X ∨ (ShapeQ2 X ∧ CleanStart (cons false y)))

theorem GoodEnd.next {c : Config} (h : GoodEnd c) (hf : Finite c.l) : Next c := by
  obtain ⟨y, X, rfl, hL, hX⟩ := h
  rcases hX with hX | ⟨⟨k, T, rfl⟩, hs⟩
  · cases hX with
    | z0 B z its l => exact next_z0 hL hf B z its l
    | unit _ B its l h => exact next_unit hL hf h
    | q1 w T => exact next_q1 w hL hf T
  · exact next_q2 k hL hs hf T

/-- What is left of `OpenCells`: the events of the run at which neither a rule nor `GoodEnd` applies. -/
def OpenEnds : Prop :=
  (∃ t c, steps t init = some c ∧ Ev c) ∧
  ∀ (t : Nat) (c : Config), steps t init = some c → Ev c → ¬ Rule c → ¬ GoodEnd c → Next c

/-- **The reduction, with the left ends taken out.**  If every event of the run at which neither a rule applies nor
the left tape is free of the words (with one of the shapes on the right) is followed by another event, this machine
never halts from blank tape. -/
theorem not_halts_of_open_ends (H : OpenEnds) : ¬ H55410.HaltsFromBlank := by
  refine not_halts_of_open_cells ⟨H.1, fun t c ht hc hr => ?_⟩
  by_cases h : GoodEnd c
  · exact h.next (finite_left t init c ⟨[], rfl⟩ ht)
  · exact H.2 t c ht hc hr h

end H55410M
