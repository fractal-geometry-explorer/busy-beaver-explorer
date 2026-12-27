import Pass
import StagePieces

/-! # The stage map of 1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---, for every prefix

A *stage* is a configuration `X 0 1^M 0 1^e C> 0^∞` with `e` = 0 or 3 (`stage X M e`): `M` is the main block and the tape
`X` is the prefix, any tape at all.  This file proves what one stage does, for every `X`.

* Between two sweeps over the main block the head visits the prefix.  A visit (`Visit X c Y r`) starts on the 0 between
  prefix and main block, uses exactly `c` triples of the main block, and comes back with the prefix changed to `Y` and
  `r` new 1s.  What lies beyond these `c` triples is never read, so a visit does not see how long the main block is.
* What happens at the right end has seven forms (`Tl`).  In every one of them the main block changes so that `n mod 3`
  goes up by 1, and `S = 4n + 3φ` (`φ` a number attached to the form) goes up by 4.
* `Climb X ρ Y K g l`: the chain of visits that starts at the prefix `X` with a main block `ρ` mod 3 and ends when the
  main block is divisible by 3.  It is a finite object about `X` alone.  `climb_run`: it is what the machine does for
  every main block of length at least `K`, whatever the form of the right end.
* `last_run`: with the main block divisible by 3 the zig-zag takes over and the next stage has main block `S/3 + 1`,
  joined to the last block of `Y`.

`stage_run` puts the three together; `stage_drop` is the case without a visit: `X 0 1^L 0 1^M` with `3 ∣ M` goes to
`X 0 1^(4M/3 + L + 5)`.  All proofs are by the kernel. -/

namespace H65352

open TM

/-! ## Runs and blocks -/

/-- `c` runs to `c'` in some number of steps. -/
def Rch (c c' : Config) : Prop := ∃ t, steps t c = some c'

theorem Rch.refl (c : Config) : Rch c c := ⟨0, rfl⟩

theorem Rch.trans {a b c : Config} (h : Rch a b) (h' : Rch b c) : Rch a c := by
  obtain ⟨t, h⟩ := h; obtain ⟨u, h'⟩ := h'
  exact ⟨_, steps_seq H65352.trans h h'⟩

/-- `c` runs to `c'` in at least one step. -/
def Adv (c c' : Config) : Prop := ∃ u, 0 < u ∧ steps u c = some c'

theorem Adv.toRch {a b : Config} (h : Adv a b) : Rch a b := by
  obtain ⟨t, _, h⟩ := h; exact ⟨t, h⟩

theorem Adv.rch {a b c : Config} (h : Adv a b) (h' : Rch b c) : Adv a c := by
  obtain ⟨t, ht, h⟩ := h; obtain ⟨u, h'⟩ := h'
  exact ⟨t + u, by omega, steps_seq H65352.trans h h'⟩

/-- A block of `n` 1s in front of the tape `X`. -/
def ones (n : Nat) (X : Tape) : Tape := rep n [true] X

theorem ones_succ (n : Nat) (X : Tape) : ones (n + 1) X = cons true (ones n X) := rfl

theorem ones_add (a b : Nat) (X : Tape) : ones (a + b) X = ones a (ones b X) := rep_add a b _ X

theorem ones_three (k : Nat) (X : Tape) : ones (3 * k) X = rep k [true, true, true] X := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show ones (3 * k + 1 + 1 + 1) X = _
    rw [ones_succ, ones_succ, ones_succ, ih]; rfl

theorem ones_comm (n : Nat) (X : Tape) : ones n (cons true X) = cons true (ones n X) := by
  show ones n (ones 1 X) = ones 1 (ones n X)
  rw [← ones_add, ← ones_add, Nat.add_comm]

/-! ## The right end -/

/-- The forms of the right end of the main block.  `s0`, `s3` are the two forms of a stage (head in C); in the others
the head is in B on the first cell right of the main block. -/
inductive Tl where
  | s0 | s3 | t0 | t1 | t2 | one | z1
  deriving DecidableEq

/-- The cells right of the main block, for the forms with the head in B. -/
def rt : Tl → Tape
  | .t0 => cons true (cons true (cons false (cons true blank)))
  | .t1 => cons false (cons true (cons false (cons true (cons false (cons true blank)))))
  | .t2 => cons false (cons true (cons false (cons false (cons true blank))))
  | .z1 => cons false (cons true blank)
  | _ => cons true blank

/-- The number attached to a form. -/
def phi : Tl → Nat
  | .one => 0
  | .t1 | .t2 => 8
  | _ => 4

/-- Main block `n` behind the prefix `X`, right end of the form `τ`. -/
def hub (X : Tape) (n : Nat) : Tl → Config
  | .s0 => ⟨cons false (ones n (cons false X)), blank, .C⟩
  | .s3 => ⟨cons true (cons true (cons true (cons false (ones n (cons false X))))), blank, .C⟩
  | τ => ⟨ones n (cons false X), rt τ, .B⟩

/-- The conserved quantity: 4 more after every turn at the right end. -/
def S (n : Nat) (τ : Tl) : Nat := 4 * n + 3 * phi τ

/-- The form after `τ`. -/
def nxt : Tl → Tl
  | .s0 => .one | .s3 => .t0 | .t0 => .t1 | .t1 => .t2 | .t2 => .one | .one => .z1 | .z1 => .one

theorem hub_nxt (X : Tape) (n : Nat) (τ : Tl) : hub X n (nxt τ) = ⟨ones n (cons false X), rt (nxt τ), .B⟩ := by
  cases τ <;> rfl

theorem S_bounds (n : Nat) (τ : Tl) : 4 * n ≤ S n τ ∧ S n τ ≤ 4 * n + 24 := by
  cases τ <;> simp only [S, phi] <;> omega

/-- The start of a visit: the head in B on the 0 between the prefix and `(010)^k`. -/
def door (X : Tape) (k : Nat) (T : Tape) : Config := ⟨X, cons false (rep k [false, true, false] T), .B⟩

theorem to_door (X : Tape) {n : Nat} {τ : Tl} (h : n % 3 = 2) :
    ∃ k, Adv (hub X n τ) (door X k (rt (nxt τ))) ∧ S (3 * k) (nxt τ) = S n τ + 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
  have e : ones (3 * k + 2) (cons false X) = cons true (cons true (rep k [true, true, true] (cons false X))) := by
    show cons true (cons true (ones (3 * k) _)) = _
    rw [ones_three]
  have sh : ∀ (j : Nat) (R : Tape), cons false (cons true (cons false (rep j [false, true, false] R))) =
      rep (j + 1) [false, true, false] R := fun _ _ => rfl
  cases τ
  case s0 =>
    refine ⟨k + 2, ⟨3 * k + 12, by omega, ?_⟩, by simp only [S, phi, nxt]; omega⟩
    simp only [hub, door, e, w_s0 k X]
    rw [← sh (k + 1), ← rep_app_comm k]; rfl
  case s3 =>
    refine ⟨k + 1, ⟨3 * k + 9, by omega, ?_⟩, by simp only [S, phi, nxt]; omega⟩
    simp only [hub, door, e, w_s3 k X]; rfl
  case t0 =>
    refine ⟨k, ⟨3 * k + 3, by omega, ?_⟩, by simp only [S, phi, nxt]; omega⟩
    simp only [hub, door, e]
    refine (w_t0 k X).trans ?_
    show some (⟨X, cons false (rep (k + 1) [false, true, false] _), St.B⟩ : Config) = _
    rw [← rep_app_comm k]; rfl
  case t1 =>
    refine ⟨k + 1, ⟨3 * k + 9, by omega, ?_⟩, by simp only [S, phi, nxt]; omega⟩
    simp only [hub, door, e]
    exact (w_t1 k X).trans rfl
  case t2 =>
    refine ⟨k + 3, ⟨3 * k + 17, by omega, ?_⟩, by simp only [S, phi, nxt]; omega⟩
    simp only [hub, door, e]
    refine (w_t2 k X).trans ?_
    rw [← sh (k + 2), ← rep_app_comm (k + 1), ← rep_app_comm k]; rfl
  case one =>
    refine ⟨k, ⟨3 * k + 3, by omega, ?_⟩, by simp only [S, phi, nxt]; omega⟩
    simp only [hub, door, e]
    refine (w_one k X).trans ?_
    show some (⟨X, cons false (rep (k + 1) [false, true, false] _), St.B⟩ : Config) = _
    rw [← rep_app_comm k]
    show _ = some (⟨X, cons false (rep k _ (cons false (cons true blank))), St.B⟩ : Config)
    rw [show app [false, true, false] blank = cons false (cons true blank) by
      simp only [app_cons, app_nil, cons_false_blank]]
  case z1 =>
    refine ⟨k + 2, ⟨3 * k + 11, by omega, ?_⟩, by simp only [S, phi, nxt]; omega⟩
    simp only [hub, door, e]
    refine (w_z1 k X).trans ?_
    rw [← sh (k + 1), ← rep_app_comm k]; rfl

/-- With `n = 1 mod 3` the sweep comes back without changing the prefix. -/
theorem idle_run (X : Tape) {n : Nat} {τ : Tl} (h : n % 3 = 1) (h4 : 4 ≤ n) :
    ∃ n', Adv (hub X n τ) (hub X n' (nxt τ)) ∧ n' % 3 = 2 ∧ S n' (nxt τ) = S n τ + 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 * (k + 1) + 1 := ⟨n / 3 - 1, by omega⟩
  have e : ∀ j, ones (3 * j + 1) (cons false X) = cons true (rep j [true, true, true] (cons false X)) := by
    intro j; show cons true (ones (3 * j) _) = _; rw [ones_three]
  have e2 : ∀ j, rep j [true, true, true] (cons true (cons false X)) = ones (3 * j + 1) (cons false X) := by
    intro j; rw [← ones_three, ones_comm]; rfl
  -- the return sweep, in phase C
  have c : ∀ (R : Tape), Rch ⟨cons false X, cons true (cons false (rep k [false, true, false] R)), .C⟩
      ⟨ones (3 * k + 2) (cons false X), R, .B⟩ := by
    intro R
    refine ⟨2 + 3 * k, steps_seq trans (rfl : steps 2 _ = some ⟨cons true (cons true (cons false X)),
      rep k [false, true, false] R, .B⟩) ?_⟩
    refine (b_right k _ R).trans ?_
    rw [← ones_three, ones_add]; rfl
  cases τ
  case s0 =>
    refine ⟨3 * (k + 1) + 5, ⟨6 * (k + 1) + 17, by omega, ?_⟩, by omega, by simp only [S, phi, nxt]; omega⟩
    simp only [hub, e]
    refine (r_s0 (k + 1) X).trans ?_
    rw [e2]; rfl
  case s3 =>
    refine ⟨3 * (k + 1) + 2, ⟨6 * (k + 1) + 11, by omega, ?_⟩, by omega, by simp only [S, phi, nxt]; omega⟩
    simp only [hub, e]
    refine (r_s3 (k + 1) X).trans ?_
    rw [← ones_three]; rfl
  case t0 =>
    refine ⟨3 * k + 2, ?_, by omega, by simp only [S, phi, nxt]; omega⟩
    simp only [hub, e, nxt]
    refine Adv.rch ⟨_, by omega, q_t0 k X⟩ ?_
    rw [← rep_app_comm k]
    exact c (rt .t1)
  case t1 =>
    refine ⟨3 * (k + 1) + 2, ⟨6 * (k + 1) + 11, by omega, ?_⟩, by omega, by simp only [S, phi, nxt]; omega⟩
    simp only [hub, e]
    refine (r_t1 (k + 1) X).trans ?_
    rw [e2]; rfl
  case t2 =>
    refine ⟨3 * (k + 1) + 8, ⟨6 * (k + 1) + 25, by omega, ?_⟩, by omega, by simp only [S, phi, nxt]; omega⟩
    simp only [hub, e]
    refine (r_t2 (k + 1) X).trans ?_
    rw [e2]; rfl
  case one =>
    refine ⟨3 * k + 2, ?_, by omega, by simp only [S, phi, nxt]; omega⟩
    simp only [hub, e, nxt]
    refine Adv.rch ⟨_, by omega, q_one k X⟩ ?_
    rw [← rep_app_comm k, show app [false, true, false] blank = rt .z1 by
      simp only [app_cons, app_nil, cons_false_blank, rt]]
    exact c (rt .z1)
  case z1 =>
    refine ⟨3 * (k + 1) + 5, ⟨6 * (k + 1) + 16, by omega, ?_⟩, by omega, by simp only [S, phi, nxt]; omega⟩
    simp only [hub, e]
    refine (r_z1 (k + 1) X).trans ?_
    rw [e2]; rfl

/-! ## Visits to the prefix -/

/-- A visit: from the 0 between the prefix `X` and `(010)^c`, the head comes out right of these `c` triples in state B,
the prefix having become `Y` followed by a 0 and `r` 1s.  For every tape `T` beyond: the visit never reads it. -/
def Visit (X : Tape) (c : Nat) (Y : Tape) (r : Nat) : Prop :=
  ∀ T, Rch ⟨X, cons false (rep c [false, true, false] T), .B⟩ ⟨ones r (cons false Y), T, .B⟩

/-- The chain of visits from the prefix `X` with a main block `ρ` mod 3 to the prefix `Y` with a main block divisible
by 3.  `K`: how long a main block it needs.  `g`, `l`: what it adds to and takes from `S`. -/
inductive Climb : Tape → Nat → Tape → Nat → Nat → Nat → Prop where
  | done (X : Tape) : Climb X 0 X 12 0 0
  | idle {X Y : Tape} {K g l : Nat} : Climb X 2 Y K g l → Climb X 1 Y (K + 5) (g + 4) l
  | visit {X Y Z : Tape} {c r K g l : Nat} : Visit X c Y r → Climb Y (r % 3) Z K g l →
      Climb X 2 Z (K + 3 * c + 5) (g + 4 + 4 * r) (l + 12 * c)

/-- **The visits of a stage.**  For every main block of length at least `K` and every form of the right end. -/
theorem climb_run {X Y : Tape} {ρ K g l : Nat} (h : Climb X ρ Y K g l) :
    ∀ (n : Nat) (τ : Tl), n % 3 = ρ → K ≤ n →
      ∃ n' τ', Rch (hub X n τ) (hub Y n' τ') ∧ n' % 3 = 0 ∧ 12 ≤ n' ∧ S n' τ' + l = S n τ + g := by
  induction h with
  | done X => intro n τ h0 h1; exact ⟨n, τ, Rch.refl _, h0, h1, by omega⟩
  | idle _ ih =>
    intro n τ h0 h1
    obtain ⟨n1, r1, m1, s1⟩ := idle_run _ (τ := τ) h0 (by omega)
    have b1 := S_bounds n1 (nxt τ)
    have b2 := S_bounds n τ
    obtain ⟨n', τ', r2, m2, k2, s2⟩ := ih n1 (nxt τ) m1 (by omega)
    exact ⟨n', τ', r1.toRch.trans r2, m2, k2, by omega⟩
  | @visit X Y Z c r K g l hv _ ih =>
    intro n τ h0 h1
    obtain ⟨k, r1, s1⟩ := to_door X (τ := τ) h0
    have b1 := S_bounds (3 * k) (nxt τ)
    have b2 := S_bounds n τ
    obtain ⟨j, rfl⟩ : ∃ j, k = c + j := ⟨k - c, by omega⟩
    have r2 : Rch (door X (c + j) (rt (nxt τ))) (hub Y (3 * j + r) (nxt τ)) := by
      rw [hub_nxt, door, rep_add]
      refine (hv _).trans ⟨3 * j, (b_right j _ _).trans ?_⟩
      rw [← ones_three, ones_add]
    have s2 : S (3 * j + r) (nxt τ) + 12 * c = S (3 * (c + j)) (nxt τ) + 4 * r := by
      simp only [S]; omega
    obtain ⟨n', τ', r3, m3, k3, s3⟩ := ih (3 * j + r) (nxt τ) (by omega) (by omega)
    exact ⟨n', τ', (r1.toRch.trans r2).trans r3, m3, k3, by omega⟩

/-! ## The end of a stage -/

/-- A stage: prefix `X`, main block `M`, last block 0 (`e = false`) or 3 (`e = true`). -/
def stage (X : Tape) (M : Nat) (e : Bool) : Config := hub X M (if e then .s3 else .s0)

/-- The zig-zag to its end: two bounces for every 6 cells of the gap. -/
theorem zigzag (Y : Tape) : ∀ (k : Nat), ∃ (e : Bool) (t : Nat), e = decide (k % 2 = 1) ∧ 0 < t ∧
    steps t ⟨ones (3 * k) (cons false Y), rt .one, .B⟩ = some
      ⟨if e then cons true (cons true (cons true (cons false (ones (4 * k + 1) Y)))) else cons false (ones (4 * k + 1) Y),
        blank, .C⟩ := by
  intro k
  obtain ⟨j, hj⟩ : ∃ j, k = 0 + 2 * j ∨ k = 1 + 2 * j := ⟨k / 2, by omega⟩
  have w : ∀ (j : Nat) (X : Tape), rep j w8 X = ones (8 * j) X := by
    intro j X
    induction j with
    | zero => rfl
    | succ j ih => rw [rep_succ, ih, show 8 * (j + 1) = 8 * j + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]; rfl
  rcases hj with rfl | rfl
  · obtain ⟨t, h⟩ := z_pass j 0 Y
    refine ⟨false, t + 3, by simp, by omega, ?_⟩
    rw [ones_three]
    refine steps_seq trans h ((zero _).trans ?_)
    rw [w]; rw [show 4 * (0 + 2 * j) + 1 = 8 * j + 1 by omega]; rfl
  · obtain ⟨t, h⟩ := z_pass j 1 Y
    refine ⟨true, t + 19, by simp, by omega, ?_⟩
    rw [ones_three]
    refine steps_seq trans h ((three _).trans ?_)
    rw [w]; rw [show 4 * (1 + 2 * j) + 1 = 8 * j + 1 + 1 + 1 + 1 + 1 by omega]; rfl

/-- How many times three 1s the last zig-zag starts with; its parity decides the last block. -/
def lastK (n : Nat) : Tl → Nat
  | .s3 => n / 3 - 3
  | .t0 => n / 3 - 2
  | .t2 => n / 3 + 1
  | _ => n / 3

/-- **The last part of a stage**: from a main block divisible by 3 the machine reaches the next stage; the new main
block is `S / 3 + 1`, joined to the last block of `Y`. -/
theorem last_run (Y : Tape) {n : Nat} {τ : Tl} (h : n % 3 = 0) (h12 : 12 ≤ n) :
    ∃ (m : Nat) (e : Bool) (t : Nat), e = decide (lastK n τ % 2 = 1) ∧ 0 < t ∧ 3 * m = S n τ + 3 ∧
      steps t (hub Y n τ) = some
        ⟨if e then cons true (cons true (cons true (cons false (ones m Y)))) else cons false (ones m Y), blank, .C⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 * (k + 4) := ⟨n / 3 - 4, by omega⟩
  suffices H : ∃ (a j : Nat), j = lastK (3 * (k + 4)) τ ∧ 3 * (a + 4 * j) = S (3 * (k + 4)) τ ∧
      Rch (hub Y (3 * (k + 4)) τ) ⟨ones (3 * j) (cons false (ones a Y)), rt .one, .B⟩ by
    obtain ⟨a, j, hj, hs, u, hu⟩ := H
    obtain ⟨e, t, he, ht, hz⟩ := zigzag (ones a Y) j
    refine ⟨4 * j + 1 + a, e, u + t, by rw [he, hj], by omega, by omega, ?_⟩
    rw [ones_add]; exact steps_seq trans hu hz
  have q : ∀ (j : Nat) (X : Tape), ones (3 * (j + 1)) X = cons true (cons true (cons true (rep j [true, true, true] X))) := by
    intro j X; rw [ones_three]; rfl
  cases τ
  case s0 =>
    refine ⟨4, k + 4, by simp only [lastK]; omega, by simp only [S, phi]; omega, 6 * (k + 3) + 23, ?_⟩
    simp only [hub]; rw [ones_three, q]; exact f_s0 (k + 3) Y
  case s3 =>
    refine ⟨16, k + 1, by simp only [lastK]; omega, by simp only [S, phi]; omega, 24 * k + 97, ?_⟩
    simp only [hub]; rw [ones_three, q]; exact f_s3 k Y
  case t0 =>
    refine ⟨12, k + 2, by simp only [lastK]; omega, by simp only [S, phi]; omega, 18 * (k + 1) + 62, ?_⟩
    simp only [hub]; rw [ones_three, q]; exact f_t0 (k + 1) Y
  case t1 =>
    refine ⟨8, k + 4, by simp only [lastK]; omega, by simp only [S, phi]; omega, 12 * (k + 2) + 54, ?_⟩
    simp only [hub]; rw [ones_three, ones_three]; exact f_t1 (k + 2) Y
  case t2 =>
    refine ⟨4, k + 5, by simp only [lastK]; omega, by simp only [S, phi]; omega, 6 * (k + 3) + 31, ?_⟩
    simp only [hub]; rw [ones_three, ones_three]; exact f_t2 (k + 3) Y
  case one =>
    exact ⟨0, k + 4, by simp only [lastK]; omega, by simp only [S, phi]; omega, 0, rfl⟩
  case z1 =>
    refine ⟨4, k + 4, by simp only [lastK]; omega, by simp only [S, phi]; omega, 6 * (k + 3) + 22, ?_⟩
    simp only [hub]; rw [ones_three, ones_three]; exact f_z1 (k + 3) Y

/-- **One stage, for every prefix.**  If the visits lead from `X` to `Q 0 1^a`, then for every main block `M ≥ K` with
that remainder the next stage has the prefix `Q` and the main block `(4M + 15 + 3a + g - l) / 3`. -/
theorem stage_run {X Q : Tape} {ρ a K g l : Nat} (h : Climb X ρ (ones a (cons false Q)) K g l) {M : Nat} (e : Bool)
    (hM : M % 3 = ρ) (hK : K ≤ M) :
    ∃ (M' : Nat) (e' : Bool) (t : Nat), 0 < t ∧ 3 * M' + l = 4 * M + 15 + 3 * a + g ∧
      steps t (stage X M e) = some (stage Q M' e') := by
  obtain ⟨n, τ, ⟨u, hu⟩, m0, k0, s0⟩ := climb_run h M (if e then .s3 else .s0) hM hK
  obtain ⟨m, e', t, _, ht, hm, hr⟩ := last_run (ones a (cons false Q)) (τ := τ) m0 k0
  have hS : S M (if e then .s3 else .s0) = 4 * M + 12 := by cases e <;> rfl
  refine ⟨m + a, e', u + t, by omega, by omega, (steps_seq trans hu hr).trans ?_⟩
  cases e' <;> simp only [stage, hub, ones_add, ite_true, ite_false, Bool.false_eq_true]

/-- **The drop rule.**  A main block divisible by 3: `X 0 1^L 0 1^M` goes to `X 0 1^(4M/3 + L + 5)`, whatever `X` is. -/
theorem stage_drop (X : Tape) (L : Nat) {M : Nat} (e : Bool) (hM : M % 3 = 0) (h12 : 12 ≤ M) :
    ∃ (e' : Bool) (t : Nat), 0 < t ∧
      steps t (stage (ones L (cons false X)) M e) = some (stage X (4 * M / 3 + L + 5) e') := by
  obtain ⟨M', e', t, ht, hm, hr⟩ := stage_run (.done (ones L (cons false X))) e hM h12
  refine ⟨e', t, ht, ?_⟩
  rw [hr, show M' = 4 * M / 3 + L + 5 by omega]

end H65352
