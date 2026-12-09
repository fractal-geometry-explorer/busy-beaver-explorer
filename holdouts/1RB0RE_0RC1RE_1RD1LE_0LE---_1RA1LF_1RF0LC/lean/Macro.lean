import Rules

/-! # The visit rule of 1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC: a binary counter of domain walls

At a *visit* the head is in F at the left end of the tape, on a 0, and the tape is the word

    F> 0 1 (10)^a0 s1 (10)^a1 s2 (10)^a2 ... sn (10)^an 0^inf

where each `s_i` is a single extra cell: `s_i = 0` is a domain wall `00` (bit 1), `s_i = 1` a wall `11` (bit 0).
A visit runs right from the left end through the leading walls `0` (bit 1) and turns at the first wall `1`
(bit 0); on the way back it rewrites the tape so that

    0 1 (10)^a0 [0] (10)^b1 ... [0] (10)^bk [1] (10)^(c+1) R   becomes
    0 1 (10)^(a0+2) [1] (10)^b1 ... [1] (10)^bk [0] (10)^c R

in `6 (a0 + b1 + ... + bk) + 16` steps: the walls count in binary (least significant bit on the left), the left
end grows by two cells, and the gap behind the wall that turns from 1 to 0 shrinks by one.  `visit` proves this
for every `a0`, every list of gaps `b_i >= 1` (written `m_i + 1`), every `c` and every rest of the tape `R`.

The right sweep (E/A) crosses `(01)^p` (`e_cross`) and passes a wall `0` as `E> 0 0 1 -> 1 1 1 E>` (`pass`); the
left sweep (E/F/C) undoes it token by token: `E> 1` with `0 1` on its left (`el_pair`) or `1 1 1` on its left
(`el_ones`).  Hand-written for the first decode (9 December 2026); checked by the kernel, no `native_decide`. -/

namespace H18046

open TM

/-- Walls `0` (bit 1) with the gaps behind them: `[0] (10)^(m+1)` for each `m`. -/
def Wp : List Nat → Tape → Tape
  | [], X => X
  | m :: ms, X => cons false (rep (m + 1) [true, false] (Wp ms X))

/-- The same gaps behind walls `1` (bit 0): `[1] (10)^(m+1)` for each `m`. -/
def Wq : List Nat → Tape → Tape
  | [], X => X
  | m :: ms, X => cons true (rep (m + 1) [true, false] (Wq ms X))

/-- What the left sweep writes over the passed walls `ms`, in front of `Y` (what the turn wrote). -/
def QW : List Nat → Tape → Tape
  | [], Y => Y
  | m :: ms, Y => app [true, false, true] (rep m [true, false] (QW ms Y))

/-- The number of steps of a round trip from the `p` pairs in front of the walls `ms` to the turn and back. -/
def cost : List Nat → Nat → Nat
  | [], p => 6 * p + 6
  | m :: ms, p => 6 * p + 6 + cost ms m

theorem cost_eq (ms : List Nat) (p : Nat) : cost ms p = 6 * (p + (ms.map (· + 1)).sum) + 6 := by
  induction ms generalizing p with
  | nil => simp [cost]
  | cons m ms ih => simp [cost, ih]; omega

/-- Right sweep: E passes a wall `00` and changes phase. -/
theorem pass (L R : Tape) :
    steps 3 ⟨L, cons false (cons false (cons true R)), .E⟩ = some ⟨cons true (cons true (cons true L)), R, .E⟩ :=
  rfl

/-- Left sweep over a pair `0 1` (written nearest first) on the left of `E> 1`. -/
theorem el_pair (n : Nat) (L R : Tape) :
    steps (n * 4) ⟨rep n [false, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (rep n [true, false] R), .E⟩ := by
  have c : ∀ L R : Tape, steps 4 ⟨app [false, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, false] R), .E⟩ :=
    fun _ _ => rfl
  exact cross_l trans c n L R

/-- Left sweep over the three 1s that a pass left behind. -/
theorem el_ones (L R : Tape) :
    steps 3 ⟨app [true, true, true] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [true, false, true] R), .E⟩ :=
  rfl

/-- The left sweep in the other phase (*D-mode*, after a `000` pair or an overflow): `E> 1` with `1 0` on its left
goes through C0 and D0 (four steps per pair, like the normal phase). -/
theorem el_dpair (n : Nat) (L R : Tape) :
    steps (n * 4) ⟨rep n [true, false] L, app [true] R, .E⟩ = some ⟨L, app [true] (rep n [false, true] R), .E⟩ := by
  have c : ∀ L R : Tape, steps 4 ⟨app [true, false] L, app [true] R, .E⟩ = some ⟨L, app [true] (app [false, true] R), .E⟩ :=
    fun _ _ => rfl
  exact cross_l trans c n L R

theorem zero_rot (m : Nat) (X : Tape) : cons false (rep m [true, false] X) = rep m [false, true] (cons false X) :=
  rep_rotate m [false] [true, false] [false, true] rfl X

/-- A *turn* `X → Y`: E in front of `(01)^p 0 X` runs to the turn and comes back to its cell, now a 1, with
`(10)^p Y` behind it, in `6 p + 6` steps, whatever `p` and the left part. -/
def Turn (X Y : Tape) : Prop :=
  ∀ (p : Nat) (L : Tape), steps (6 * p + 6) ⟨L, rep p [false, true] (cons false X), .E⟩
    = some ⟨L, app [true] (rep p [true, false] Y), .E⟩

/-- The wall `1` with gap `c + 1` behind it turns (it becomes a wall `0`, the gap shrinks by one). -/
theorem turn_one (c : Nat) (R : Tape) :
    Turn (cons true (rep (c + 1) [true, false] R)) (app [true, false] (cons false (rep c [true, false] R))) := by
  intro p L
  have e1 : rep p [false, true] (cons false (cons true (rep (c + 1) [true, false] R)))
      = rep (p + 1) [false, true] (app [true] (cons false (rep c [true, false] R))) := by
    rw [← rep_app_comm p [false, true]]; rfl
  rw [e1, rep_app_comm p [true, false]]
  have h1 := e_cross (p + 1) L (app [true] (cons false (rep c [true, false] R)))
  have h2 := el_pair (p + 1) L (cons false (rep c [true, false] R))
  refine steps_congr trans ?_ (steps_seq trans h1 h2)
  omega

/-- Two walls `0 1` with no gap between them annihilate; the gaps on both sides merge. -/
theorem turn_annihilate (c : Nat) (R : Tape) :
    Turn (cons false (cons true (rep (c + 1) [true, false] R))) (app [true, false] (rep (c + 1) [true, false] R)) := by
  intro p L
  have h1 := e_cross p L (cons false (cons false (cons true (rep (c + 1) [true, false] R))))
  have h2 := pass (rep p [false, true] L) (rep (c + 1) [true, false] R)
  have h3 := el_ones (rep p [false, true] L) (cons false (rep c [true, false] R))
  have h4 := el_pair p L (app [true, false, true] (cons false (rep c [true, false] R)))
  have h := steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4))
  refine steps_congr trans ?_ h
  omega

/-- The round trip through the walls `ms` (all bit 1, passed) to a turn and back. -/
theorem round {X Y : Tape} (ht : Turn X Y) (ms : List Nat) : ∀ (p : Nat) (L : Tape),
    steps (cost ms p) ⟨L, rep p [false, true] (cons false (Wp ms X)), .E⟩
      = some ⟨L, app [true] (rep p [true, false] (QW ms Y)), .E⟩ := by
  induction ms with
  | nil => intro p L; exact ht p L
  | cons m ms ih =>
    intro p L
    have h1 := e_cross p L (cons false (cons false (cons true (cons false (rep m [true, false] (Wp ms X))))))
    have h2 : steps 3 ⟨rep p [false, true] L, cons false (cons false (cons true (cons false
        (rep m [true, false] (Wp ms X))))), .E⟩
        = some ⟨cons true (cons true (cons true (rep p [false, true] L))), rep m [false, true] (cons false (Wp ms X)), .E⟩ := by
      rw [← zero_rot]; exact pass _ _
    have h3 := ih m (cons true (cons true (cons true (rep p [false, true] L))))
    have h4 := el_ones (rep p [false, true] L) (rep m [true, false] (QW ms Y))
    have h5 := el_pair p L (app [true, false, true] (rep m [true, false] (QW ms Y)))
    have h := steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 h5)))
    refine steps_congr trans ?_ h
    simp [cost]; omega

theorem qw_eq (ms : List Nat) : ∀ (p : Nat) (X : Tape),
    rep p [true, false] (QW ms (app [true, false] X)) = rep (p + 1) [true, false] (Wq ms X) := by
  induction ms with
  | nil => intro p X; exact rep_app_comm p [true, false] X
  | cons m ms ih =>
    intro p X
    show rep p [true, false] (app [true, false, true] (rep m [true, false] (QW ms (app [true, false] X))))
      = rep (p + 1) [true, false] (cons true (rep (m + 1) [true, false] (Wq ms X)))
    rw [ih m X, ← rep_app_comm p [true, false]]
    rfl

/-- A visit that ends in a turn `X → (10) Y`: the left end grows by two cells, the walls passed become walls `1`. -/
theorem visit_of_turn {X Y : Tape} (ht : Turn X (app [true, false] Y)) (a0 : Nat) (ms : List Nat) (L : Tape) :
    steps (6 * (a0 + (ms.map (· + 1)).sum) + 16)
      ⟨cons false (cons false L), cons false (cons true (rep a0 [true, false] (Wp ms X))), .F⟩
      = some ⟨L, cons false (cons true (rep (a0 + 2) [true, false] (Wq ms Y))), .F⟩ := by
  have h0 : steps 3 ⟨cons false (cons false L), cons false (cons true (rep a0 [true, false] (Wp ms X))), .F⟩
      = some ⟨cons false L, cons false (cons true (cons false (rep a0 [true, false] (Wp ms X)))), .E⟩ := rfl
  rw [zero_rot] at h0
  have h1 := round ht ms (a0 + 1) (cons false L)
  have h2 : steps 1 ⟨cons false L, app [true] (rep (a0 + 1) [true, false] (QW ms (app [true, false] Y))), .E⟩
      = some ⟨L, cons false (cons true (rep (a0 + 1) [true, false] (QW ms (app [true, false] Y)))), .F⟩ := rfl
  have h := steps_seq trans h0 (steps_seq trans h1 h2)
  rw [qw_eq] at h
  refine steps_congr trans ?_ h
  rw [cost_eq]; omega

/-- **The visit rule (counting).**  From `F> 0 1 (10)^a0 [0] (10)^(m1+1) ... [0] (10)^(mk+1) [1] (10)^(c+1) R`
(two blank cells on the left) the machine reaches `F> 0 1 (10)^(a0+2) [1] (10)^(m1+1) ... [1] (10)^(mk+1) [0]
(10)^c R`, two cells further left, in `6 (a0 + (m1+1) + ... + (mk+1)) + 16` steps. -/
theorem visit (a0 : Nat) (ms : List Nat) (c : Nat) (L R : Tape) :
    steps (6 * (a0 + (ms.map (· + 1)).sum) + 16)
      ⟨cons false (cons false L), cons false (cons true (rep a0 [true, false] (Wp ms (cons true (rep (c + 1) [true, false] R))))), .F⟩
      = some ⟨L, cons false (cons true (rep (a0 + 2) [true, false] (Wq ms (cons false (rep c [true, false] R))))), .F⟩ :=
  visit_of_turn (turn_one c R) a0 ms L

/-- **The visit rule (annihilation).**  When the carry reaches two walls `[0] [1]` with no gap between them, both
disappear and the gaps on their two sides merge: `... [0] (10)^(mk+1) [0] [1] (10)^(c+1) R` becomes
`... [1] (10)^(mk+1) (10)^(c+1) R`, in the same number of steps as a counting visit. -/
theorem visit_annihilate (a0 : Nat) (ms : List Nat) (c : Nat) (L R : Tape) :
    steps (6 * (a0 + (ms.map (· + 1)).sum) + 16)
      ⟨cons false (cons false L), cons false (cons true (rep a0 [true, false] (Wp ms (cons false (cons true (rep (c + 1) [true, false] R)))))), .F⟩
      = some ⟨L, cons false (cons true (rep (a0 + 2) [true, false] (Wq ms (rep (c + 1) [true, false] R)))), .F⟩ :=
  visit_of_turn (turn_annihilate c R) a0 ms L

end H18046
