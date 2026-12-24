import Machine
import TM.RLE

/-! # The complementing pass to the left of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC

Five of the twelve transitions move left: C0, D1, B1, F0, F1. Each writes the complement of the cell it read. So
as long as the head keeps meeting one of these five pairs, it runs left one cell per step and leaves the complement
of what it passed. This is the pass that turns the complemented list on the left back into the list on the right.
Which cells it can cross is decided by a five-state automaton (`nxt`); `sw` runs it over a word, and `sw_spec` says
that the machine does the same. Nothing is assumed about the word. -/

namespace H29687

open TM

/-- The state after a step to the left, when state and cell allow one. -/
def nxt : St → Bool → Option St
  | .C, false => some .D
  | .D, true => some .B
  | .B, true => some .F
  | .F, false => some .B
  | .F, true => some .C
  | _, _ => none

theorem nxt_step {q q' : St} {a : Bool} (h : nxt q a = some q') (b : Bool) (L R : Tape) :
    steps 1 ⟨cons b L, cons a R, q⟩ = some ⟨L, cons b (cons (!a) R), q'⟩ := by
  cases q <;> cases a <;> simp [nxt] at h <;> subst h <;> rfl

/-- Run the pass over the cells `w` left of the head (nearest first), from state `q` reading `a`. Returns the
state, the cell under the head, the complemented cells now right of the head (nearest first, after `acc`), and the
cells of `w` not reached. -/
def sw : List Bool → St → Bool → List Bool → St × Bool × List Bool × List Bool
  | [], q, a, acc => (q, a, acc, [])
  | b :: w, q, a, acc =>
    match nxt q a with
    | some q2 => sw w q2 b ((!a) :: acc)
    | none => (q, a, acc, b :: w)

theorem sw_spec : ∀ (w : List Bool) (q : St) (a : Bool) (acc : List Bool) (L R : Tape),
    ∃ n, n + acc.length = (sw w q a acc).2.2.1.length ∧
      steps n ⟨app w L, cons a (app acc R), q⟩ =
        some ⟨app (sw w q a acc).2.2.2 L, cons (sw w q a acc).2.1 (app (sw w q a acc).2.2.1 R), (sw w q a acc).1⟩
  | [], q, a, acc, L, R => ⟨0, by simp [sw], rfl⟩
  | b :: w, q, a, acc, L, R => by
    unfold sw
    split
    · next q2 h =>
      obtain ⟨n, hn, hs⟩ := sw_spec w q2 b ((!a) :: acc) L R
      have h1 := nxt_step h b (app w L) (app acc R)
      exact ⟨1 + n, by simp only [List.length_cons] at hn; omega, steps_seq trans h1 hs⟩
    · exact ⟨0, by simp, rfl⟩

end H29687
