import ListMachine

/-!
# 1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF: a halt needs the right end

The machine on two lists (`ListMachine.lean`) halts when a trip to the left uses up the left list in state D or D3. Here is a set of
**safe** situations that no rule leaves, whatever the letters on the right are, as long as the head does not come to the blank right
end (`next_safe`). No situation in it halts. Only the left list, the state and the ones behind the head count; the letters on the right do not.

* `cls`: a left list is in one of six classes. What matters is how it begins at the far left end: with an odd number of runs of a
  single 1 and then a run of two or more, the class is `z` for ever, whatever comes on top (`cls_append`), and every situation with such a
  list is safe (`safe_of_z`), also right after a turn at the right end (`right_end_z`).
* `halts_needs`: **if the machine halts from blank tape, then at some moment the head is at the blank right end and the left list is
  not of class `z`.**

So the tapes that halt are those on which the head runs from near the left end to the blank right end on a list that begins in one
of the few other ways. Nothing is proved about whether the run from blank tape comes to such a moment. The bad values below were found by a
fixpoint computation over all letters; the proof needs only that they are closed.
-/

namespace H111009

open TM

set_option linter.unusedSimpArgs false

/-- The classes of left lists. `e` is the empty list, `b` and `d` are lists of single 1s (odd and even in number), `z` is absorbing;
in the rest only the parity of the number of even runs counts. -/
inductive Cls where
  | z | a | f | b | d | e
  deriving DecidableEq, Repr

/-- One more run, of `n + 1` ones, on the near side. -/
def Cls.add : Cls → Nat → Cls
  | .z, _ => .z
  | .a, n => if n % 2 = 0 then .a else .f
  | .f, n => if n % 2 = 0 then .f else .a
  | .b, 0 => .d
  | .b, _ + 1 => .z
  | .d, 0 => .b
  | .d, n + 1 => if n % 2 = 0 then .a else .f
  | .e, 0 => .b
  | .e, n + 1 => if n % 2 = 0 then .a else .f

def cls : List Nat → Cls
  | [] => .e
  | n :: L => (cls L).add n

/-- The states in which a trip to the left must not come to a list of this class. -/
def Cls.badL : Cls → LS → Bool
  | .z, _ => false
  | .a, s => s == .A
  | .f, s => s != .A
  | .b, s => s == .B
  | .d, s => s == .D || s == .D3
  | .e, s => s == .D || s == .D3

/-- The states in which an even number of ones behind the head counts like an odd number in the others. -/
def shift : RS → Nat
  | .C | .F5 => 1
  | _ => 0

/-- The states and numbers of ones behind the head that a trip to the right must not have on a list of this class. -/
def Cls.badR : Cls → RS → Nat → Prop
  | .z, _, _ => False
  | .a, s, m => (m + shift s) % 2 = 1
  | .f, s, m => (m + shift s) % 2 = 0
  | .b, s, m => m = 0 ∧ (s = .A ∨ s = .B ∨ s = .F4)
  | _, s, m => (m + shift s) % 2 = 0 ∧ ¬(s = .F4 ∧ m = 0)

/-- The safe situations. The letters on the right do not count. -/
def Safe : Two → Prop
  | .l s L _ => (cls L).badL s = false
  | .r s m L _ => ¬(cls L).badR s m

/-- The class after three more ones in the first run. -/
def Cls.gl : Cls → Cls
  | .z => .z | .a => .f | .f => .a | .b => .a | .d => .z | .e => .f

theorem flip (n : Nat) (x y : Cls) : (if (n + 3) % 2 = 0 then x else y) = if n % 2 = 0 then y else x := by
  split <;> split <;> first | rfl | omega

theorem add_three (c : Cls) (n : Nat) : c.add (n + 3) = (c.add n).gl := by
  have key (n : Nat) (x y : Cls) (hx : x.gl = y) (hy : y.gl = x) : (if (n + 3) % 2 = 0 then x else y) = (if n % 2 = 0 then x else y).gl := by
    rw [flip]; split <;> simp [hx, hy]
  cases c
  · rfl
  · exact key n .a .f rfl rfl
  · exact key n .f .a rfl rfl
  · cases n <;> rfl
  · cases n with
    | zero => rfl
    | succ n => exact key n .a .f rfl rfl
  · cases n with
    | zero => rfl
    | succ n => exact key n .a .f rfl rfl

theorem cls_glue : ∀ L : List Nat, cls (glue L) = (cls L).gl
  | [] => rfl
  | n :: L => add_three (cls L) n

theorem three (m : Nat) : m = 0 ∨ ∃ j, m = 2 * j + 1 ∨ m = 2 * j + 2 := by
  obtain ⟨j, h | h⟩ := two_mul_or m
  · rcases j with _ | j
    · exact .inl h
    · exact .inr ⟨j, .inr (by omega)⟩
  · exact .inr ⟨j, .inl h⟩

theorem five (n : Nat) : n = 0 ∨ n = 1 ∨ n = 2 ∨ ∃ j, n = 2 * j + 3 ∨ n = 2 * j + 4 := by
  rcases n with _ | _ | n
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · obtain h | ⟨j, h⟩ := three n
    · exact .inr (.inr (.inl (by omega)))
    · exact .inr (.inr (.inr ⟨j, by omega⟩))

/-- One run of a trip to the left, or the turn at the left end: from a safe situation to a safe one, and no halt. -/
theorem nextL_safe {s : LS} {L : List Nat} (R : List Lt) (h : (cls L).badL s = false) : ∃ t, nextL s L R = some t ∧ Safe t := by
  rcases L with _ | ⟨n, L⟩
  · cases s <;> first | (simp [cls, Cls.badL] at h; done) | exact ⟨_, rfl, by simp [Safe, cls, Cls.add, Cls.badR, shift]⟩
  · rw [cls] at h
    have g := cls_glue L
    generalize e : cls L = c at h g
    rcases five n with rfl | rfl | rfl | ⟨j, rfl | rfl⟩ <;> cases s <;> cases c <;>
      simp [Cls.add, Cls.badL, Nat.add_assoc, Nat.mul_add_mod] at h <;>
      simp [nextL, Safe, cls, e, g, Cls.add, Cls.gl, Cls.badL, Cls.badR, shift, Nat.add_assoc, Nat.mul_add_mod] <;>
      rcases j with _ | j <;> simp [Cls.add, Nat.mul_add, Nat.add_assoc, Nat.add_mod]

/-- **No rule leaves the safe situations** and none of them halts, for every tape on the right, unless the head is at the blank right end. -/
theorem next_safe {t : Two} (h : Safe t) (hr : ∀ s m L, t ≠ .r s m L []) : ∃ t', next t = some t' ∧ Safe t' := by
  rcases t with ⟨s, m, L, _ | ⟨x, R⟩⟩ | ⟨s, L, R⟩
  · exact absurd rfl (hr s m L)
  · have turnD : s = .F4 → (cls (m :: L)).badL .D = false := by
      rintro rfl; revert h; simp only [Safe, cls]
      rcases three m with rfl | ⟨j, rfl | rfl⟩ <;> cases cls L <;>
        simp [Cls.add, Cls.badL, Cls.badR, shift, Nat.add_assoc, Nat.mul_add_mod] <;> (try omega)
    have turnB : s = .F6 → (cls (m :: L)).badL .B = false := by
      rintro rfl; revert h; simp only [Safe, cls]
      rcases three m with rfl | ⟨j, rfl | rfl⟩ <;> cases cls L <;>
        simp [Cls.add, Cls.badL, Cls.badR, shift, Nat.add_assoc, Nat.mul_add_mod] <;> (try omega)
    cases s <;> cases x <;> first
      | exact nextL_safe _ (turnD rfl)
      | exact nextL_safe _ (turnB rfl)
      | (refine ⟨_, rfl, ?_⟩
         clear turnD turnB
         revert h; simp only [Safe, cls]
         rcases three m with rfl | ⟨j, rfl | rfl⟩ <;> cases cls L <;>
           simp [Cls.add, Cls.badR, shift, Nat.add_assoc, Nat.mul_add_mod] <;> (try omega))
  · exact nextL_safe R h

/-! ## The right end, and the run from blank tape -/

/-- On a list of class `z` everything is safe. -/
theorem safe_of_z : ∀ {t : Two}, (match t with | .l _ L _ => cls L | .r _ _ L _ => cls L) = .z → Safe t
  | .l _ _ _, h => by simp only at h; simp [Safe, h, Cls.badL]
  | .r _ _ _ _, h => by simp only at h; simp [Safe, h, Cls.badR]

/-- On a list of class `z` the right end does no harm. -/
theorem right_end_z {s : RS} {m : Nat} {L : List Nat} (h : cls L = .z) : ∃ t, next (.r s m L []) = some t ∧ Safe t := by
  cases s <;> exact ⟨_, rfl, safe_of_z (by simp [cls, h, Cls.add])⟩

/-- **The class is settled at the far left end**: an odd number `2 j + 1` of runs of a single 1, then a run of two or more. -/
theorem cls_append (n j : Nat) : ∀ L : List Nat, cls (L ++ (n + 1) :: List.replicate (2 * j + 1) 0) = .z
  | [] => by
    have ones : ∀ j, cls (List.replicate (2 * j + 1) 0) = .b := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega, List.replicate_succ, List.replicate_succ, cls, cls, ih]; rfl
    show (cls _).add (n + 1) = .z
    rw [ones]; rfl
  | x :: L => by rw [List.cons_append, cls, cls_append n j L]; rfl

theorem start_safe : Safe start := by rfl

/-- **If the machine halts from blank tape, then at some moment the head is at the blank right end and the left list is not of class
`z`.** -/
theorem halts_needs (h : HaltsFromBlank) : ∃ n s m L, orbit next start n = some (.r s m L []) ∧ cls L ≠ .z := by
  refine Classical.byContradiction fun hno => ?_
  have all : ∀ n, ∃ t, orbit next start n = some t ∧ Safe t := fun n => by
    induction n with
    | zero => exact ⟨_, rfl, start_safe⟩
    | succ n ih =>
      obtain ⟨t, ht, hs⟩ := ih
      have go : ∃ t', next t = some t' ∧ Safe t' := by
        by_cases hr : ∀ s m L, t ≠ .r s m L []
        · exact next_safe hs hr
        · simp only [Classical.not_forall, Decidable.not_not] at hr
          obtain ⟨s, m, L, rfl⟩ := hr
          exact right_end_z (Decidable.byContradiction fun hz => hno ⟨n, s, m, L, ht, hz⟩)
      obtain ⟨t', h', hs'⟩ := go
      exact ⟨t', by simp only [orbit, ht]; exact h', hs'⟩
  obtain ⟨n, s, R, hn, hs⟩ := halts_iff.1 h
  obtain ⟨t, ht, hsafe⟩ := all n
  rw [hn] at ht; cases ht
  rcases hs with rfl | rfl <;> cases hsafe

end H111009
