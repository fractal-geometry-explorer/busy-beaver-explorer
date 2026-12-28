import Machine

/-!
# 1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA: six rules, and why the middle of the tape never halts

The machine alternates between two kinds of moments.

* **Anchor**: the head is in D on the 0 in front of a run of ones.  What happens next depends only on the end of
  the tape left of the head (`anchor_011` ... `anchor_001`); if that ends in 0 the machine halts (`anchor_0`).
* **Sweep**: the head is in B on the first cell of a run of m ones.  It crosses the run three cells at a time
  (`sweep_three`), and the rest of m modulo 3 decides what it does at the end (`sweep_0`, `sweep_1`, `sweep_2`,
  and `last_0`, `last_1` and again `sweep_2` for the last run on the tape).

**The theorem** (`never_halts`).  Cut the tape left of the head into pairs of cells.  Suppose that no pair is
`00` and that every `10` is followed by `11` and then by `01`, as far as the pairs go (`Good`), and that the tape
to the right consists of runs of ones of odd length at least 3, separated by single zeros, without end (`Runs`).
Then the machine never halts, whatever the pairs and the lengths are.  Every rule keeps this shape, and a halt needs a
top pair `10`, which the shape forbids.

The tape of the theorem has no blank end on either side.  For the run from blank tape it says that a halt can only come
after the head has used the left end or the last run.  It does not decide the machine.
-/

namespace H176216

open TM

/-! ## The rules, for every tape around the cells shown (left words nearest cell first) -/

/-- `Y 011 [0>` becomes `Y 1 [0> 11`. -/
theorem anchor_011 (L R : Tape) :
    steps 6 ⟨app [true, true, false] L, cons false R, .D⟩ = some ⟨cons true L, app [false, true, true] R, .D⟩ := rfl

/-- `Z 0111 [0>` becomes `Z [0> 1 0 11`. -/
theorem anchor_0111 (L R : Tape) :
    steps 4 ⟨app [true, true, true, false] L, cons false R, .D⟩ = some ⟨L, app [false, true, false, true, true] R, .D⟩ := rfl

/-- `Z 1111 [0>` becomes `Z 010 [B> 11`. -/
theorem anchor_1111 (L R : Tape) :
    steps 9 ⟨app [true, true, true, true] L, cons false R, .D⟩ = some ⟨app [false, true, false] L, app [true, true] R, .B⟩ := rfl

/-- `Z 101 [0>` becomes `Z 1 [0> 11`. -/
theorem anchor_101 (L R : Tape) :
    steps 4 ⟨app [true, false, true] L, cons false R, .D⟩ = some ⟨cons true L, app [false, true, true] R, .D⟩ := rfl

/-- `Z 001 [0>` becomes `Z 11 [B> 11`. -/
theorem anchor_001 (L R : Tape) :
    steps 5 ⟨app [true, false, false] L, cons false R, .D⟩ = some ⟨app [true, true] L, app [true, true] R, .B⟩ := rfl

/-- `X 0 [0>` halts after one more step. -/
theorem anchor_0 (L R : Tape) : Halts trans ⟨cons false L, cons false R, .D⟩ :=
  ⟨1, _, rfl, rfl⟩

/-- Three ones become `110`. -/
theorem sweep_three (L R : Tape) :
    steps 3 ⟨L, app [true, true, true] R, .B⟩ = some ⟨app [false, true, true] L, R, .B⟩ := rfl

/-- The end of a run with nothing left over: the last three ones and the gap become `1111`. -/
theorem sweep_0 (L R : Tape) :
    steps 6 ⟨L, app [true, true, true, false] R, .B⟩ = some ⟨app [true, true, true, true] L, R, .B⟩ := rfl

/-- One cell left over, and another run follows: `1 0` stays, and the next run is swept. -/
theorem sweep_1 (L R : Tape) :
    steps 4 ⟨L, app [true, false, true] R, .B⟩ = some ⟨app [false, true] L, cons true R, .B⟩ := rfl

/-- Two cells left over: an anchor on the gap. -/
theorem sweep_2 (L R : Tape) :
    steps 2 ⟨L, app [true, true, false] R, .B⟩ = some ⟨app [true, true] L, cons false R, .D⟩ := rfl

/-- The end of the last run, nothing left over. -/
theorem last_0 (L R : Tape) :
    steps 8 ⟨L, app [true, true, true, false, false] R, .B⟩ = some ⟨app [true, true, true, true] L, cons false R, .D⟩ := rfl

/-- The end of the last run, one cell left over. -/
theorem last_1 (L R : Tape) :
    steps 5 ⟨L, app [true, false, false, false] R, .B⟩ = some ⟨app [true, true, true] L, cons false R, .D⟩ := rfl

/-! ## Good tapes -/

/-- The condition on three pairs in a row.  `a b`, `c d`, `e f` are the cells nearest first, so the pair `a b` reads
`b a` on the tape: it is not `00`; if the pair before it is `10` it is `11`; if the one before that is `10` it is `01`. -/
def ok (a b c d e f : Bool) : Bool :=
  (a || b) && (!(!c && d) || (a && b)) && (!(!e && f) || (a && !b))

/-- Every three pairs in a row satisfy `ok`. -/
def Good (s : Tape) : Prop :=
  ∀ i, ok (s (2 * i)) (s (2 * i + 1)) (s (2 * i + 2)) (s (2 * i + 3)) (s (2 * i + 4)) (s (2 * i + 5)) = true

theorem good_cons {a b : Bool} {s : Tape} (h : ok a b (s 0) (s 1) (s 2) (s 3) = true) (g : Good s) :
    Good (cons a (cons b s)) := fun i =>
  match i with
  | 0 => h
  | i + 1 => g i

theorem good_uncons {a b : Bool} {s : Tape} (g : Good (cons a (cons b s))) :
    ok a b (s 0) (s 1) (s 2) (s 3) = true ∧ Good s :=
  ⟨g 0, fun i => g (i + 1)⟩

/-- Runs of ones of odd length at least 3, separated by single zeros, without end. -/
def Runs (r : Tape) : Prop :=
  ∃ Q : Tape → Prop, Q r ∧ ∀ s, Q s → ∃ i s', s = rep (2 * i + 3) [true] (cons false s') ∧ Q s'

theorem runs_uncons {r : Tape} (h : Runs r) : ∃ i s, r = rep (2 * i + 3) [true] (cons false s) ∧ Runs s := by
  obtain ⟨Q, h0, hQ⟩ := h
  obtain ⟨i, s, e, hs⟩ := hQ r h0
  exact ⟨i, s, e, Q, hs, hQ⟩

theorem runs_cons {r : Tape} (h : Runs r) (i : Nat) : Runs (rep (2 * i + 3) [true] (cons false r)) := by
  refine ⟨fun s => Runs s ∨ s = rep (2 * i + 3) [true] (cons false r), .inr rfl, ?_⟩
  rintro s (hs | rfl)
  · obtain ⟨j, t, e, ht⟩ := runs_uncons hs
    exact ⟨j, t, e, .inl ht⟩
  · exact ⟨i, r, rfl, .inl h⟩

/-- The condition at a sweep.  The head stands after a single cell `h`, the first half of the next pair.  The pair before
it is not `10`; after `10 11` the cell `h` is 0; and `h` is 0 only after `01` or after `10 11`. -/
def sok (h a b c d : Bool) : Bool :=
  (a || !b) && (!(a && b && !c && d) || !h) && (h || (a && !b) || (a && b && !c && d))

/-- The configurations of the theorem. -/
inductive Inv : Config → Prop
  | anchor (L R : Tape) (i : Nat) : Good L → (L 0 || !L 1) = true → Runs R →
      Inv ⟨L, cons false (rep (2 * i + 1) [true] (cons false R)), .D⟩
  | sweep (h : Bool) (L R : Tape) (i : Nat) : Good L → sok h (L 0) (L 1) (L 2) (L 3) = true → Runs R →
      Inv ⟨cons h L, rep (2 * i + 3) [true] (cons false R), .B⟩

theorem uncons (s : Tape) : s = cons (s 0) (tail s) := by
  funext n; cases n <;> rfl

/-- From an anchor. -/
theorem next_anchor (L R : Tape) (i : Nat) (g : Good L) (h : (L 0 || !L 1) = true) (hR : Runs R) :
    ∃ n c, 0 < n ∧ steps n ⟨L, cons false (rep (2 * i + 1) [true] (cons false R)), .D⟩ = some c ∧ Inv c := by
  obtain ⟨a, b, c, d, M, rfl⟩ : ∃ a b c d M, L = cons a (cons b (cons c (cons d M))) :=
    ⟨_, _, _, _, _, by rw [← uncons, ← uncons, ← uncons, ← uncons]⟩
  obtain ⟨h1, g1⟩ := good_uncons g
  obtain ⟨h2, g2⟩ := good_uncons g1
  simp only [cons_zero, cons_succ] at h h1 h2
  cases a <;> cases b <;> cases c <;> cases d <;> try (simp [ok] at h h1 h2; done)
  -- `10 01` cannot occur, so only four of the rules are left
  · refine ⟨4, _, by decide, anchor_101 (cons false M) _, .anchor _ R (i + 1) (good_cons ?_ g2) rfl hR⟩
    revert h1 h2; try simp only [app_nil]
    generalize M 0 = x, M 1 = y, M 2 = z, M 3 = w; revert x y z w; decide
  · refine ⟨4, _, by decide, anchor_101 (cons true M) _, .anchor _ R (i + 1) (good_cons ?_ g2) rfl hR⟩
    revert h1 h2; try simp only [app_nil]
    generalize M 0 = x, M 1 = y, M 2 = z, M 3 = w; revert x y z w; decide
  · refine ⟨6, _, by decide, anchor_011 (cons true M) _, .anchor _ R (i + 1) (good_cons ?_ g2) rfl hR⟩
    revert h1 h2; try simp only [app_nil]
    generalize M 0 = x, M 1 = y, M 2 = z, M 3 = w; revert x y z w; decide
  · refine ⟨4, _, by decide, anchor_0111 M _, .anchor _ _ 0 g2 ?_ (runs_cons hR i)⟩
    revert h1 h2; try simp only [app_nil]
    generalize M 0 = x, M 1 = y, M 2 = z, M 3 = w; revert x y z w; decide
  · refine ⟨9, _, by decide, anchor_1111 M _, .sweep false _ R i (good_cons ?_ g2) rfl hR⟩
    revert h1 h2; try simp only [app_nil]
    generalize M 0 = x, M 1 = y, M 2 = z, M 3 = w; revert x y z w; decide

/-- From a sweep. -/
theorem next_sweep (h : Bool) (L R : Tape) (i : Nat) (g : Good L) (hs : sok h (L 0) (L 1) (L 2) (L 3) = true)
    (hR : Runs R) :
    ∃ n c, 0 < n ∧ steps n ⟨cons h L, rep (2 * i + 3) [true] (cons false R), .B⟩ = some c ∧ Inv c := by
  have h0 := g 0
  have g1 : Good (cons true (cons h L)) := by
    refine good_cons ?_ g
    clear hR g; revert hs h0; simp only [Nat.mul_zero, Nat.zero_add]
    generalize L 0 = x, L 1 = y, L 2 = z, L 3 = w, L 4 = u, L 5 = v; revert h x y z w u v; decide
  -- the pairs `11`, `10 11`, `10 11 01` on top of `h1`
  have g2 : Good (cons true (cons true (cons true (cons h L)))) := by
    refine good_cons ?_ g1
    clear g1 h0; revert hs; simp only [cons_zero, cons_succ]
    generalize L 0 = x, L 1 = y, L 2 = z, L 3 = w; revert h x y z w; decide
  have g3 : Good (cons true (cons true (cons false (cons true (cons true (cons h L)))))) := by
    refine good_cons ?_ (good_cons ?_ g1) <;>
    · clear g2 g1 h0; revert hs; simp only [cons_zero, cons_succ]
      generalize L 0 = x, L 1 = y, L 2 = z, L 3 = w; revert h x y z w; decide
  match i with
  | 0 =>
    obtain ⟨j, R', rfl, hR'⟩ := runs_uncons hR
    exact ⟨6, _, by decide, sweep_0 _ _, .sweep true _ R' j g2 (by cases h <;> rfl) hR'⟩
  | 1 =>
    obtain ⟨j, R', rfl, hR'⟩ := runs_uncons hR
    exact ⟨5, _, by decide, steps_seq trans (a := 3) (b := 2) (sweep_three _ _) (sweep_2 _ _),
      .anchor _ R' (j + 1) g3 rfl hR'⟩
  | 2 =>
    obtain ⟨j, R', rfl, hR'⟩ := runs_uncons hR
    exact ⟨10, _, by decide,
      steps_seq trans (a := 6) (b := 4) (steps_seq trans (a := 3) (b := 3) (sweep_three _ _) (sweep_three _ _)) (sweep_1 _ _),
      .sweep false _ R' j (good_cons (by rfl) g3) rfl hR'⟩
  | i + 3 =>
    exact ⟨6, _, by decide, steps_seq trans (a := 3) (b := 3) (sweep_three _ _) (sweep_three _ _),
      .sweep false _ R i g3 rfl hR⟩

theorem inv_next {c : Config} (h : Inv c) : ∃ n c', 0 < n ∧ steps n c = some c' ∧ Inv c' := by
  cases h with
  | anchor L R i g h hR => exact next_anchor L R i g h hR
  | sweep h L R i g hs hR => exact next_sweep h L R i g hs hR

/-- **The middle of the tape never halts**: every good left half, every list of odd runs of length at least 3. -/
theorem never_halts {c : Config} (h : Inv c) : ¬ Halts trans c := by
  have run : ∀ k, ∃ n c', k ≤ n ∧ steps n c = some c' ∧ Inv c' := by
    intro k
    induction k with
    | zero => exact ⟨0, c, Nat.le_refl _, rfl, h⟩
    | succ k ih =>
      obtain ⟨n, c', hn, e, hi⟩ := ih
      obtain ⟨m, c'', hm, e', hi'⟩ := inv_next hi
      exact ⟨n + m, c'', by omega, steps_seq trans e e', hi'⟩
  apply not_halts_of_forall
  intro n
  obtain ⟨m, c', hm, e, _⟩ := run n
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨x, hx⟩ := steps_le trans e
  exact ⟨x, hx⟩

/-- The left half `... 11 11 11` and the right half `7, 7, 7, ...` satisfy the conditions, so the theorem is not empty. -/
theorem inv_example : ∃ c, Inv c := by
  let s : Tape := fun n => n % 8 != 7
  have e : ∀ t, (s = t) → ∃ i s', t = rep (2 * i + 3) [true] (cons false s') ∧ s = s' := by
    rintro t rfl
    refine ⟨2, s, ?_, rfl⟩
    funext n
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | n + 8 => show ((n + 8) % 8 != 7) = (n % 8 != 7); rw [Nat.add_mod_right]
  exact ⟨_, .sweep true (fun _ => true) s 0 (fun _ => rfl) rfl ⟨_, rfl, e⟩⟩

end H176216
