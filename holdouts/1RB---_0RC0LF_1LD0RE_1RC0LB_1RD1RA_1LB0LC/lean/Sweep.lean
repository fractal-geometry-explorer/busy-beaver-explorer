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

/-! ## The pass to the right

The other six transitions that are defined move right: A0, B0, C1, D0, E0, E1. (The twelfth, A1, is the halting
one.) So every step of the machine is a step of a pass to the left or of a pass to the right, and a pass to the
right ends either at a cell where the machine turns or at the halting transition. Three of the six (C1, E0, D0)
write the complement: they turn a run of `100` into a run of `011`. -/

/-- The state after a step to the right and the cell it writes, when state and cell allow one. -/
def nxtR : St → Bool → Option (St × Bool)
  | .A, false => some (.B, true)
  | .B, false => some (.C, false)
  | .C, true => some (.E, false)
  | .D, false => some (.C, true)
  | .E, false => some (.D, true)
  | .E, true => some (.A, true)
  | _, _ => none

theorem nxtR_step {q q' : St} {a b : Bool} (h : nxtR q a = some (q', b)) (L R : Tape) :
    steps 1 ⟨L, cons a R, q⟩ = some ⟨cons b L, R, q'⟩ := by
  cases q <;> cases a <;> simp [nxtR] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl

/-- Run the pass to the right over the cells `w` (the cell under the head first), from state `q`. Returns the
state, the cells written, now left of the head (nearest first, before `acc`), and the cells of `w` not reached. -/
def swR : List Bool → St → List Bool → St × List Bool × List Bool
  | [], q, acc => (q, acc, [])
  | a :: w, q, acc =>
    match nxtR q a with
    | some (q2, b) => swR w q2 (b :: acc)
    | none => (q, acc, a :: w)

theorem swR_spec : ∀ (w : List Bool) (q : St) (acc : List Bool) (L R : Tape),
    ∃ n, n + acc.length = (swR w q acc).2.1.length ∧
      steps n ⟨app acc L, app w R, q⟩ =
        some ⟨app (swR w q acc).2.1 L, app (swR w q acc).2.2 R, (swR w q acc).1⟩
  | [], q, acc, L, R => ⟨0, by simp [swR], rfl⟩
  | a :: w, q, acc, L, R => by
    unfold swR
    split
    · next q2 b h =>
      obtain ⟨n, hn, hs⟩ := swR_spec w q2 (b :: acc) L R
      have h1 := nxtR_step h (app acc L) (app w R)
      exact ⟨1 + n, by simp only [List.length_cons] at hn; omega, steps_seq trans h1 hs⟩
    · exact ⟨0, by simp, rfl⟩

end H29687
