import RoundMap

/-!
# 1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA: no halt while the blocks last

The machine halts when F reads 0.  Over a stack of blocks `011` on the left that never happens, **whatever stands on the
right**: the cells between the blocks and the head only ever spell words that fall into 12 classes (`cls`), and in each
class only some pairs (state, symbol read) are possible (`good`; F reading 0 is possible in none).  So

* `run_ne_halt`, `core_or_short`: a round either ends in the next round or uses up its whole main run;
* `halts_needs_short`: if the machine halts from blank tape, some round of the run uses up its whole main run.
-/

namespace H30875

open TM

/-- The class of `c :: L` from the class of `L`. -/
def next (s : Fin 12) : Bool → Fin 12
  | false => ([1, 2, 3, 3, 5, 3, 3, 9, 10, 3, 3, 9] : List (Fin 12)).getD s 3
  | true => ([0, 0, 4, 3, 6, 7, 8, 8, 6, 11, 6, 3] : List (Fin 12)).getD s 3

/-- The class of the word between the blocks and the head. -/
def cls : List Bool → Fin 12
  | [] => 0
  | c :: L => next (cls L) c

/-- The classes in which the machine can be in state `q` reading `b`. -/
def goodClasses : St → Bool → List (Fin 12)
  | .A, false => [0, 1]
  | .A, true => [0, 1, 4, 5, 8, 10]
  | .B, false => [0, 1, 4, 7, 11]
  | .B, true => [0]
  | .C, false => [0]
  | .C, true => [0, 1, 2, 5, 9]
  | .D, false => [0, 1, 4, 7, 11]
  | .D, true => [0, 1]
  | .E, false => [0, 4, 8]
  | .E, true => [0, 1, 2, 6, 7]
  | .F, false => []
  | .F, true => [0, 1, 2, 6, 7]

def good (q : St) (b : Bool) (s : Fin 12) : Bool := (goodClasses q b).contains s

/-- A step to the right that writes `w` and goes to `q'`, whatever is read next. -/
def okR (q : St) (b w : Bool) (q' : St) : Prop :=
  ∀ s, good q b s = true → ∀ b', good q' b' (next s w) = true

/-- A step to the left, onto a cell of the word. -/
def okL (q : St) (b : Bool) (q' : St) : Prop := ∀ s c, good q b (next s c) = true → good q' c s = true

instance (q b w q') : Decidable (okR q b w q') := by unfold okR; infer_instance
instance (q b q') : Decidable (okL q b q') := by unfold okL; infer_instance

/-- **No halt over the blocks**, for every word `R` on the right. -/
theorem run_ne_halt : ∀ f k L R q, good q (R.headD false) (cls L) = true → run f k L R q ≠ .halt := by
  intro f
  induction f with
  | zero => intro k L R q _ h; cases h
  | succ f ih =>
    intro k L R q
    unfold run
    generalize R.headD false = b
    generalize R.tail = Q
    have right : ∀ {q b} w q', okR q b w q' → good q b (cls L) = true → run f k (w :: L) Q q' ≠ .halt :=
      fun w q' h hg => ih k (w :: L) Q q' (h _ hg _)
    have left : ∀ {q b} w q' c L', okL q b q' → good q b (cls (c :: L')) = true →
        run f k L' (c :: w :: Q) q' ≠ .halt := fun w q' c L' h hg => ih k L' (c :: w :: Q) q' (h _ _ hg)
    cases q <;> cases b <;> simp only []
    case A.false => exact right _ _ (by decide)
    case B.true => exact right _ _ (by decide)
    case C.false => exact right _ _ (by decide)
    case D.true => exact right _ _ (by decide)
    case F.false => intro h; exact absurd h ((by decide : ∀ s, good .F false s ≠ true) _)
    case A.true =>
      by_cases h : (!Q.headD false && (blk L).isSome) = true
      · rw [ite_eq_left h]; intro _ e; cases e
      · rw [ite_eq_right h]
        cases L with
        | cons c L' => exact left _ _ c L' (by decide)
        | nil => exact fun _ => ih k [false] (false :: Q) .D (by rw [List.headD_cons]; decide)
    case E.false =>
      cases L with
      | cons c L' => exact left _ _ c L' (by decide)
      | nil => exact fun _ => ih k [false] (true :: Q) .D (by rw [List.headD_cons]; decide)
    all_goals
      cases L with
      | cons c L' => exact left _ _ c L' (by decide)
      | nil =>
        cases k with
        | zero => intro _ e; cases e
        | succ k => intro hg; exact ih k [true, false] _ _ (by rw [List.headD_cons]; revert hg; decide)

theorem middle_ne_halt (f m : Nat) (T : List Bool) : middle f m T ≠ .halt :=
  run_ne_halt f _ _ _ _ (by
    show good .A _ (cls [true, false, true, false]) = true
    cases (ones (m % 3) T).headD false <;> decide)

/-- A round that halts has used up its whole main run first. -/
theorem round_halt_short {f m : Nat} {T : List Bool} (h : round f m T = .halt) :
    ∃ L R q, middle f m T = .short L R q := by
  rw [round] at h
  cases hm : middle f m T with
  | halt => exact absurd hm (middle_ne_halt f m T)
  | out => rw [hm] at h; cases h
  | short L R q => exact ⟨L, R, q, rfl⟩
  | done J R => rw [hm] at h; cases h

/-- **Where it can halt.**  If the machine halts from blank tape, then the run comes to a round, with main run `m` and
tail `T`, in which the whole main run is used up before the tail is done with. -/
theorem halts_needs_short (h : HaltsFromBlank) :
    ∃ f n m T, rounds f n 11 T₀ = .ok m T ∧ ∃ L R q, middle f m T = .short L R q := by
  obtain ⟨f, n, hn⟩ := halts_iff.1 h
  suffices H : ∀ n m T, rounds f n m T = .halt →
      ∃ i m' T', rounds f i m T = .ok m' T' ∧ round f m' T' = .halt by
    obtain ⟨i, m, T, h1, h2⟩ := H n 11 T₀ hn
    exact ⟨f, i, m, T, h1, round_halt_short h2⟩
  intro n
  induction n with
  | zero => intro m T h; cases h
  | succ n ih =>
    intro m T h
    rw [rounds] at h
    cases hr : round f m T with
    | halt => exact ⟨0, m, T, rfl, hr⟩
    | out => rw [hr] at h; cases h
    | ok m₁ T₁ =>
      rw [hr] at h
      obtain ⟨i, m', T', h1, h2⟩ := ih m₁ T₁ h
      exact ⟨i + 1, m', T', by rw [rounds, hr]; exact h1, h2⟩

end H30875
