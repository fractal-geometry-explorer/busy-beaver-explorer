import VisitSim

/-! # What the counter does to one pair, checked by a program

A *process* is what the part of the tape on the left does to the part on the right during one visit: it sends the head
in in a state, waits for it to come back in state B or D, and goes on (`go`), until it is `done`; `bad` marks an
answer that is not allowed.  `Act P X Y` says that the process `P` can be run on the tape `X` and turns it into `Y`.
`chk` runs the machine on the two cells `x 1` of one pair and checks that `P` turns them into `y 1` and does to the
rest of the tape what the process `c` does; `sect` is its soundness.  So a visit is a walk through a finite
automaton (`Table.lean`).  Written by hand; the same text for the two machines.  Kernel only. -/

namespace H181043

open TM

/-- The head enters `X` in state `q`, comes back in state `q'` and turns `X` into `Y`, whatever is on the left. -/
def In (q q' : St) (X Y : Tape) : Prop :=
  ∃ k, ∀ L : Tape, steps k ⟨L, X, q⟩ = some ⟨tail L, cons (L 0) Y, q'⟩

inductive Proc
  | done
  | bad
  | go (q : St) (onB onD : Proc)
  deriving DecidableEq

def Act : Proc → Tape → Tape → Prop
  | .done, X, Y => X = Y
  | .bad, _, _ => False
  | .go q pb pd, X, Y => (∃ Z, In q .B X Z ∧ Act pb Z Y) ∨ (∃ Z, In q .D X Z ∧ Act pd Z Y)

/-- The head on the first (`h = false`) or second cell of the pair `u v`, with `L` on the left and `X` on the right. -/
def pos (h u v : Bool) (q : St) (L X : Tape) : Config :=
  match h with
  | false => ⟨L, cons u (cons v X), q⟩
  | true => ⟨cons u L, cons v X, q⟩

/-- The run from this position leaves the pair on the left and ends as `pb` or `pd` do. -/
def Exits (pb pd : Proc) (h u v : Bool) (q : St) (X Y : Tape) : Prop :=
  (∃ Z, (∃ k, ∀ L : Tape, steps k (pos h u v q L X) = some ⟨tail L, cons (L 0) Z, .B⟩) ∧ Act pb Z Y) ∨
  (∃ Z, (∃ k, ∀ L : Tape, steps k (pos h u v q L X) = some ⟨tail L, cons (L 0) Z, .D⟩) ∧ Act pd Z Y)

theorem Exits.later {pb pd : Proc} {h u v h' u' v' : Bool} {q q' : St} {X X' Y : Tape} (k : Nat)
    (hs : ∀ L, steps k (pos h u v q L X) = some (pos h' u' v' q' L X')) (H : Exits pb pd h' u' v' q' X' Y) :
    Exits pb pd h u v q X Y := by
  rcases H with ⟨Z, ⟨m, hm⟩, hZ⟩ | ⟨Z, ⟨m, hm⟩, hZ⟩
  · exact .inl ⟨Z, ⟨k + m, fun L => steps_seq trans (hs L) (hm L)⟩, hZ⟩
  · exact .inr ⟨Z, ⟨k + m, fun L => steps_seq trans (hs L) (hm L)⟩, hZ⟩

mutual
/-- Run the pair from the position `h u v q`; `pb pd` is what the left does when the head leaves, `c` is the process
that the right must see, `y` the first cell at the end. -/
def chk : Nat → Proc → Proc → Bool → Bool → Bool → St → Proc → Bool → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | f + 1, pb, pd, h, u, v, q, c, y =>
    match trans q (if h then v else u) with
    | none => false
    | some (w, .R, q') =>
      match h with
      | false => chk f pb pd true w v q' c y
      | true =>
        match c with
        | .go r cb cd => decide (r = q') && back f pb pd u w .B cb y && back f pb pd u w .D cd y
        | _ => false
    | some (w, .L, q') =>
      match h with
      | true => chk f pb pd false u w q' c y
      | false =>
        match q' with
        | .B => leave f pb w v c y
        | .D => leave f pd w v c y
        | _ => false
/-- The head comes back from the right in state `q`. -/
def back : Nat → Proc → Proc → Bool → Bool → St → Proc → Bool → Bool
  | _, _, _, _, _, _, .bad, _ => true
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, pb, pd, u, v, q, c, y => chk f pb pd true u v q c y
/-- The head has left on the left. -/
def leave : Nat → Proc → Bool → Bool → Proc → Bool → Bool
  | _, .done, u, v, c, y => decide (c = .done) && (u == y) && v
  | _, .bad, _, _, _, _ => false
  | 0, .go _ _ _, _, _, _, _ => false
  | f + 1, .go q pb pd, u, v, c, y => chk f pb pd false u v q c y
end

theorem leave_done {f : Nat} {u v y : Bool} {c : Proc} {X Y : Tape} (h : leave f .done u v c y = true) (hc : Act c X Y) :
    Act .done (cons u (cons v X)) (cons y (cons true Y)) := by
  have h' : (decide (c = .done) && (u == y) && v) = true := by cases f <;> simpa [leave] using h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
  have hc' : X = Y := hc
  subst hc'; rfl

/-- The exit law for `leave`: what the left goes on to do on the pair `u v` with `X` behind. -/
theorem chk_all (f : Nat) :
    (∀ pb pd h u v q c y, chk f pb pd h u v q c y = true → ∀ X Y, Act c X Y →
      Exits pb pd h u v q X (cons y (cons true Y))) ∧
    (∀ pb pd u v q c y, back f pb pd u v q c y = true → ∀ X Y, Act c X Y →
      Exits pb pd true u v q X (cons y (cons true Y))) ∧
    (∀ p u v c y, leave f p u v c y = true → ∀ X Y, Act c X Y →
      Act p (cons u (cons v X)) (cons y (cons true Y))) := by
  induction f with
  | zero =>
    refine ⟨fun _ _ _ _ _ _ _ _ h => by simp [chk] at h, ?_, ?_⟩
    · intro pb pd u v q c y h X Y hc
      cases c with
      | bad => exact hc.elim
      | done => simp [back] at h
      | go _ _ _ => simp [back] at h
    · intro p u v c y h X Y hc
      cases p with
      | done => exact leave_done h hc
      | bad => simp [leave] at h
      | go _ _ _ => simp [leave] at h
  | succ f ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro pb pd h u v q c y hk X Y hc
      simp only [chk] at hk
      split at hk
      · cases hk
      · rename_i w q' ht
        cases h with
        | false =>
          exact (ih1 _ _ _ _ _ _ _ _ hk X Y hc).later 1 fun L => by
            simp only [Bool.false_eq_true, ite_false] at ht
            simp [pos, TM.steps, TM.step, ht, cons_zero, tail_cons]
        | true =>
          simp only [ite_true] at ht
          cases c with
          | done => cases hk
          | bad => exact hc.elim
          | go r cb cd =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
            obtain ⟨⟨rfl, hb⟩, hd⟩ := hk
            rcases hc with ⟨Z, ⟨k, hZ⟩, hA⟩ | ⟨Z, ⟨k, hZ⟩, hA⟩
            · refine (ih2 _ _ _ _ _ _ _ hb Z Y hA).later (1 + k) fun L => ?_
              refine steps_seq trans (c' := ⟨cons w (cons u L), X, r⟩) ?_ (hZ _)
              simp [pos, TM.steps, TM.step, ht, cons_zero, tail_cons]
            · refine (ih2 _ _ _ _ _ _ _ hd Z Y hA).later (1 + k) fun L => ?_
              refine steps_seq trans (c' := ⟨cons w (cons u L), X, r⟩) ?_ (hZ _)
              simp [pos, TM.steps, TM.step, ht, cons_zero, tail_cons]
      · rename_i w q' ht
        cases h with
        | true =>
          simp only [ite_true] at ht
          exact (ih1 _ _ _ _ _ _ _ _ hk X Y hc).later 1 fun L => by
            simp [pos, TM.steps, TM.step, ht, cons_zero, tail_cons]
        | false =>
          simp only [Bool.false_eq_true, ite_false] at ht
          cases q' with
          | B => exact .inl ⟨_, ⟨1, fun L => by simp [pos, TM.steps, TM.step, ht, cons_zero, tail_cons]⟩, ih3 _ _ _ _ _ hk X Y hc⟩
          | D => exact .inr ⟨_, ⟨1, fun L => by simp [pos, TM.steps, TM.step, ht, cons_zero, tail_cons]⟩, ih3 _ _ _ _ _ hk X Y hc⟩
          | A => cases hk
          | C => cases hk
          | E => cases hk
          | F => cases hk
    · intro pb pd u v q c y h X Y hc
      cases c with
      | bad => exact hc.elim
      | done => exact ih1 _ _ _ _ _ _ _ _ (by simpa [back] using h) X Y hc
      | go _ _ _ => exact ih1 _ _ _ _ _ _ _ _ (by simpa [back] using h) X Y hc
    · intro p u v c y h X Y hc
      cases p with
      | done => exact leave_done h hc
      | bad => simp [leave] at h
      | go q pb pd => exact ih1 _ _ _ _ _ _ _ _ (by simpa [leave] using h) X Y hc

/-- The process `p` on the pair `u v`, with `X` behind it, given what it does to `X`. -/
theorem sect {f : Nat} {p c : Proc} {u v y : Bool} (h : leave f p u v c y = true) {X Y : Tape} (hc : Act c X Y) :
    Act p (cons u (cons v X)) (cons y (cons true Y)) := (chk_all f).2.2 _ _ _ _ _ h X Y hc

/-! ## A visit -/

/-- What the block does to the region: in A out B, in E out B. -/
def first : Proc := .go .A (.go .E .done .bad) .bad

/-- A visit with at least two pairs in the block, in which the region answers `first`: one more pair in the block. -/
theorem visit_act {n : Nat} {X Y : Tape} (h : Act first X Y) :
    ∃ k, 6 * n ≤ k ∧ steps k (visit (n + 2) X) = some (visit (n + 3) Y) := by
  rcases h with ⟨Z, ⟨k1, h1⟩, ⟨Y', ⟨k2, h2⟩, rfl⟩ | ⟨_, _, h⟩⟩ | ⟨_, _, h⟩
  · have hv := visit_next_j (j := 1) (m := n) (k := k1 + (1 + (k2 + 2))) (R := X) (R' := cons true (cons true Y'))
      fun L => steps_seq trans (h1 _) (steps_seq trans (c' := ⟨cons false (cons false (cons true L)), Z, .E⟩) rfl
        (steps_seq trans (h2 _) rfl))
    rw [show 1 + n + 1 = n + 2 by omega] at hv
    refine ⟨_, ?_, hv.trans ?_⟩
    · omega
    · show some (⟨blank, cons false (rep (n + 2) [true, true] (rep 1 [true, true] Y')), .D⟩ : Config) = _
      rw [← rep_add]; rfl
  · exact h.elim
  · exact h.elim

/-- The same with one pair in the block. -/
theorem visit_act_one {X Y : Tape} (h : Act first X Y) : ∃ k, steps k (visit 1 X) = some (visit 2 Y) := by
  rcases h with ⟨Z, ⟨k1, h1⟩, ⟨Y', ⟨k2, h2⟩, rfl⟩ | ⟨_, _, h⟩⟩ | ⟨_, _, h⟩
  · have hv := visit_top (n := 1) (k := k1 + (1 + (k2 + 2))) (R := X) (R' := cons true (cons true Y'))
      (steps_seq trans (h1 _) (steps_seq trans (c' := ⟨cons false (cons false (cons true blank)), Z, .E⟩) rfl
        (steps_seq trans (h2 _) rfl)))
    exact ⟨_, hv⟩
  · exact h.elim
  · exact h.elim

end H181043
