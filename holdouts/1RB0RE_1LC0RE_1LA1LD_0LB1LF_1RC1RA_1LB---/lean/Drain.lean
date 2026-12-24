import Machine

/-! # 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---: the drain step of the list of blocks

The local sweep lemmas below are proved by symbolic runs (`tools/py/bbtools/symtm.py`); the induction over the list follows them.  Written by the folder's `py/drain.py`; do not edit by hand. -/

namespace H59536

open TM

/-- The turn at the right end: the end marker `0011` and the last two copies of `01` become `0 1 0 111111`. -/
theorem enter (L R : Tape) :
    steps (7) ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (L)))))))), cons false (R), .B⟩ = some ⟨cons false (L), cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (R)))))))), .B⟩ := by
  have hn : 7 = 7 := by omega
  have h0 : steps 7 ⟨cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false (L)))))))), cons false (R), .B⟩ = some ⟨cons false (L), cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (R)))))))), .B⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Going left, B and C take two copies of `01` at a time and leave four ones, eight steps per pair. -/
theorem zz (n : Nat) (L R : Tape) :
    steps (8 * n) ⟨cons false (rep (n) [true, false, true, false] (L)), cons true (cons false (cons true (R))), .B⟩ = some ⟨cons false (L), cons true (cons false (cons true (rep (n) [true, true, true, true] (R)))), .B⟩ := by
  have hn : 0 + ((n) * 8) = 8 * n := by omega
  have h0 : steps 0 ⟨cons false (rep (n) [true, false, true, false] (L)), cons true (cons false (cons true (R))), .B⟩ = some ⟨rep (n) [false, true, false, true] (cons false (L)), cons true (cons false (cons true (R))), .B⟩ := by
    simp only [steps_zero, show cons false (rep (n) [true, false, true, false] (L)) = rep (n) [false, true, false, true] (cons false (L)) from
      rep_rotate (n) [false] [true, false, true, false] [false, true, false, true] rfl (L)]
  have c1 : ∀ L R : Tape, steps 8 ⟨app [false, true, false, true] L, app [true, false, true] R, .B⟩ = some ⟨L, app [true, false, true] (app [true, true, true, true] R), .B⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 8) ⟨rep n [false, true, false, true] L, (cons true (cons false (cons true (R)))), .B⟩ = some ⟨L, (cons true (cons false (cons true (rep n [true, true, true, true] R)))), .B⟩ := fun n => cross_l trans c1 n
  have h1 : steps ((n) * 8) ⟨rep (n) [false, true, false, true] (cons false (L)), cons true (cons false (cons true (R))), .B⟩ = some ⟨cons false (L), cons true (cons false (cons true (rep (n) [true, true, true, true] (R)))), .B⟩ :=
    g1 (n) (cons false (L)) (R)
  exact steps_congr trans hn (steps_seq trans h0 (h1))

/-- One copy of `01` left in the block (it was odd): the head crosses the separator and takes two copies from the next block. -/
theorem pass (L R : Tape) :
    steps (11) ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (L)))))))), cons true (cons false (cons true (R))), .B⟩ = some ⟨cons false (L), cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (R)))))))))), .B⟩ := by
  have hn : 11 = 11 := by omega
  have h0 : steps 11 ⟨cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (L)))))))), cons true (cons false (cons true (R))), .B⟩ = some ⟨cons false (L), cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (R)))))))))), .B⟩ := rfl
  exact steps_congr trans hn (h0)

/-- No copy left in the block (it was even): the head takes one copy of `01` from the next block and turns right. -/
theorem stop (L R : Tape) :
    steps (7) ⟨cons false (cons false (cons true (cons false (L)))), cons true (cons false (cons true (R))), .B⟩ = some ⟨cons false (L), cons true (cons true (cons true (cons true (cons true (cons true (R)))))), .A⟩ := by
  have hn : 7 = 7 := by omega
  have h0 : steps 7 ⟨cons false (cons false (cons true (cons false (L)))), cons true (cons false (cons true (R))), .B⟩ = some ⟨cons false (L), cons true (cons true (cons true (cons true (cons true (cons true (R)))))), .A⟩ := rfl
  exact steps_congr trans hn (h0)

/-- No copy left in the block and a separator 1 on its left: the head takes that 1 and two copies of `01` from the next block and turns right. -/
theorem stop1 (L R : Tape) :
    steps (9) ⟨cons false (cons true (cons true (cons false (cons true (cons false (L)))))), cons true (cons false (cons true (R))), .B⟩ = some ⟨cons false (L), cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (R)))))))), .B⟩ := by
  have hn : 9 = 9 := by omega
  have h0 : steps 9 ⟨cons false (cons true (cons true (cons false (cons true (cons false (L)))))), cons true (cons false (cons true (R))), .B⟩ = some ⟨cons false (L), cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (R)))))))), .B⟩ := rfl
  exact steps_congr trans hn (h0)

/-- One copy left in the block and a separator 1 on its left: the head takes that copy, the 1 and one copy of `01` from the next block and turns right. -/
theorem stopodd (L R : Tape) :
    steps (13) ⟨cons false (cons true (cons false (cons true (cons true (cons false (L)))))), cons true (cons false (cons true (R))), .B⟩ = some ⟨cons false (L), cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (R)))))))), .B⟩ := by
  have hn : 13 = 13 := by omega
  have h0 : steps 13 ⟨cons false (cons true (cons false (cons true (cons true (cons false (L)))))), cons true (cons false (cons true (R))), .B⟩ = some ⟨cons false (L), cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (R)))))))), .B⟩ := rfl
  exact steps_congr trans hn (h0)

/-- Going right, a run of 2m+3 ones before a 0 becomes the block `(01)^m`, a separator and three ones (start in A). -/
theorem rpA (m : Nat) (L R : Tape) :
    steps (2 * m + 7) ⟨cons false (L), cons true (rep (m) [true, true] (cons true (cons true (cons false (cons true (R)))))), .A⟩ = some ⟨cons false (rep (m) [true, false] (cons false (L))), cons true (cons true (cons true (cons true (R)))), .B⟩ := by
  have hn : 0 + ((m) * 2 + (7)) = 2 * m + 7 := by omega
  have h0 : steps 0 ⟨cons false (L), cons true (rep (m) [true, true] (cons true (cons true (cons false (cons true (R)))))), .A⟩ = some ⟨cons false (L), rep (m) [true, true] (cons true (cons true (cons true (cons false (cons true (R)))))), .A⟩ := by
    simp only [steps_zero, show cons true (rep (m) [true, true] (cons true (cons true (cons false (cons true (R)))))) = rep (m) [true, true] (cons true (cons true (cons true (cons false (cons true (R)))))) from
      rep_rotate (m) [true] [true, true] [true, true] rfl (cons true (cons true (cons false (cons true (R)))))]
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .A⟩ = some ⟨app [] (app [true, false] L), R, .A⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [true, true] R, .A⟩ = some ⟨(rep n [true, false] L), R, .A⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((m) * 2) ⟨cons false (L), rep (m) [true, true] (cons true (cons true (cons true (cons false (cons true (R)))))), .A⟩ = some ⟨rep (m) [true, false] (cons false (L)), cons true (cons true (cons true (cons false (cons true (R))))), .A⟩ :=
    g1 (m) (cons false (L)) (cons true (cons true (cons true (cons false (cons true (R))))))
  have h2 : steps 7 ⟨rep (m) [true, false] (cons false (L)), cons true (cons true (cons true (cons false (cons true (R))))), .A⟩ = some ⟨cons false (rep (m) [true, false] (cons false (L))), cons true (cons true (cons true (cons true (R)))), .B⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- Going right, a run of 2m+3 ones before a 0 becomes the block `(01)^m`, a separator and three ones (start in B). -/
theorem rpB (m : Nat) (L R : Tape) :
    steps (2 * m + 7) ⟨cons false (L), cons true (rep (m) [true, true] (cons true (cons true (cons false (cons true (R)))))), .B⟩ = some ⟨rep (m) [false, true] (cons false (cons false (L))), cons true (cons true (cons true (cons true (R)))), .B⟩ := by
  have hn : 1 + ((m) * 2 + (6)) = 2 * m + 7 := by omega
  have h0 : steps 1 ⟨cons false (L), cons true (rep (m) [true, true] (cons true (cons true (cons false (cons true (R)))))), .B⟩ = some ⟨cons false (cons false (L)), rep (m) [true, true] (cons true (cons true (cons false (cons true (R))))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .E⟩ = some ⟨app [] (app [false, true] L), R, .E⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [true, true] R, .E⟩ = some ⟨(rep n [false, true] L), R, .E⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((m) * 2) ⟨cons false (cons false (L)), rep (m) [true, true] (cons true (cons true (cons false (cons true (R))))), .E⟩ = some ⟨rep (m) [false, true] (cons false (cons false (L))), cons true (cons true (cons false (cons true (R)))), .E⟩ :=
    g1 (m) (cons false (cons false (L))) (cons true (cons true (cons false (cons true (R)))))
  have h2 : steps 6 ⟨rep (m) [false, true] (cons false (cons false (L))), cons true (cons true (cons false (cons true (R)))), .E⟩ = some ⟨rep (m) [false, true] (cons false (cons false (L))), cons true (cons true (cons true (cons true (R)))), .B⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- The last run of ones, 2m+3 of them before blank tape, becomes the block `(01)^(m+1)` and the end marker (start in A). -/
theorem finA (m : Nat) (L : Tape) :
    steps (2 * m + 8) ⟨cons false (L), cons true (rep (m) [true, true] (cons true (cons true (blank)))), .A⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (rep (m) [true, false] (cons false (L)))))))), blank, .B⟩ := by
  have hn : 0 + ((m) * 2 + (8)) = 2 * m + 8 := by omega
  have h0 : steps 0 ⟨cons false (L), cons true (rep (m) [true, true] (cons true (cons true (blank)))), .A⟩ = some ⟨cons false (L), rep (m) [true, true] (cons true (cons true (cons true (blank)))), .A⟩ := by
    simp only [steps_zero, show cons true (rep (m) [true, true] (cons true (cons true (blank)))) = rep (m) [true, true] (cons true (cons true (cons true (blank)))) from
      rep_rotate (m) [true] [true, true] [true, true] rfl (cons true (cons true (blank)))]
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .A⟩ = some ⟨app [] (app [true, false] L), R, .A⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [true, true] R, .A⟩ = some ⟨(rep n [true, false] L), R, .A⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((m) * 2) ⟨cons false (L), rep (m) [true, true] (cons true (cons true (cons true (blank)))), .A⟩ = some ⟨rep (m) [true, false] (cons false (L)), cons true (cons true (cons true (blank))), .A⟩ :=
    g1 (m) (cons false (L)) (cons true (cons true (cons true (blank))))
  have h2 : steps 8 ⟨rep (m) [true, false] (cons false (L)), cons true (cons true (cons true (blank))), .A⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (cons false (rep (m) [true, false] (cons false (L)))))))), blank, .B⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-- The last run of ones, 2m+3 of them before blank tape, becomes the block `(01)^(m+1)` and the end marker (start in B). -/
theorem finB (m : Nat) (L : Tape) :
    steps (2 * m + 8) ⟨cons false (L), cons true (rep (m) [true, true] (cons true (cons true (blank)))), .B⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (rep (m) [false, true] (cons false (cons false (L)))))))), blank, .B⟩ := by
  have hn : 1 + ((m) * 2 + (7)) = 2 * m + 8 := by omega
  have h0 : steps 1 ⟨cons false (L), cons true (rep (m) [true, true] (cons true (cons true (blank)))), .B⟩ = some ⟨cons false (cons false (L)), rep (m) [true, true] (cons true (cons true (blank))), .E⟩ := rfl
  have c1 : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, true] R, .E⟩ = some ⟨app [] (app [false, true] L), R, .E⟩ := fun _ _ => rfl
  have g1 : ∀ (n : Nat) (L R : Tape), steps (n * 2) ⟨(L), rep n [true, true] R, .E⟩ = some ⟨(rep n [false, true] L), R, .E⟩ := fun n => cross_r trans c1 n
  have h1 : steps ((m) * 2) ⟨cons false (cons false (L)), rep (m) [true, true] (cons true (cons true (blank))), .E⟩ = some ⟨rep (m) [false, true] (cons false (cons false (L))), cons true (cons true (blank)), .E⟩ :=
    g1 (m) (cons false (cons false (L))) (cons true (cons true (blank)))
  have h2 : steps 7 ⟨rep (m) [false, true] (cons false (cons false (L))), cons true (cons true (blank)), .E⟩ = some ⟨cons true (cons true (cons false (cons false (cons true (rep (m) [false, true] (cons false (cons false (L)))))))), blank, .B⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (h2)))

/-! ## The list of blocks

At a visit of the head to the right end the tape is `... (01)^b₁ 0 (01)^b₂ 0 ... 0 (01)^bₖ 0011 B>` on blank tape:
blocks `(01)^bᵢ` separated by single 0s, and an end marker.  The parities of the blocks are the digits of a binary
counter, lowest digit last.  One trip of the head adds one to it: the head crosses the odd blocks at the right end,
stops in the first even block, takes one copy of `01` from the block left of that one (the drain), and on the way
back rebuilds every block it crossed; the last block gains three copies.  `drain_even` is the case where the last
block is even, `drain_odd` the case of any number of odd blocks after the even one.

Tapes on the left of the head are written nearest cell first, so a block with the separator on its far side is
`rep b [true, false] (cons false L)`. -/

/-- `c` reaches `c'` in some number of steps. -/
def Reach (c c' : Config) : Prop := ∃ n, steps n c = some c'

theorem Reach.of_steps {n : Nat} {c c' : Config} (h : steps n c = some c') : Reach c c' := ⟨n, h⟩

theorem Reach.refl (c : Config) : Reach c c := ⟨0, rfl⟩

theorem Reach.trans {c₁ c₂ c₃ : Config} (h₁ : Reach c₁ c₂) (h₂ : Reach c₂ c₃) : Reach c₁ c₃ := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exact ⟨a + b, TM.steps_seq H59536.trans ha hb⟩

/-- The odd blocks the head crosses, left of the head: `(01)^(2c+3) 0` for each `c` of the list, in tape order
(the last one of the list is nearest to the head). -/
def OL : List Nat → Tape → Tape
  | [], L => L
  | c :: cs, L => OL cs (rep (2 * c + 3) [true, false] (cons false L))

/-- What the crossed blocks look like on the right of the head during the trip: for each block,
`(1111)^c 1 0 11111`. -/
def RW : List Nat → Tape → Tape
  | [], V => V
  | c :: cs, V => rep c [true, true, true, true]
      (cons true (cons false (cons true (cons true (cons true (cons true (cons true (RW cs V))))))))

theorem twos (n : Nat) (w : List Bool) (s : Tape) : rep (2 * n) w s = rep n (w ++ w) s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, rep_succ, rep_succ, ih, rep_succ, app_app]

theorem blk_odd (c : Nat) (X : Tape) : rep (2 * c + 3) [true, false] X
    = cons true (cons false (cons true (cons false (rep c [true, false, true, false] (cons true (cons false X)))))) := by
  rw [show 2 * c + 3 = 2 + (2 * c + 1) by omega, rep_add, rep_add, twos]; rfl

theorem blk_even (n : Nat) (X : Tape) : rep (2 * n + 2) [true, false] X
    = cons true (cons false (cons true (cons false (rep n [true, false, true, false] X)))) := by
  rw [show 2 * n + 2 = 2 + 2 * n by omega, rep_add, twos]; rfl

theorem ones_two (n : Nat) (s : Tape) : rep n [true, true] s = rep (2 * n) [true] s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega]; rfl

theorem ones_four (n : Nat) (s : Tape) : rep n [true, true, true, true] s = rep (4 * n) [true] s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih, show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega]; rfl

theorem ones_eq {a b : Nat} (h : a = b) (s : Tape) : rep a [true] s = rep b [true] s := by rw [h]

/-- Counting ones: `k` ones, `n` copies of `1111` and `j` more ones are `m` copies of `11` and two ones. -/
theorem ones_norm (k n j m : Nat) (X : Tape) (h : k + 4 * n + j = 2 * m + 2) :
    rep k [true] (rep n [true, true, true, true] (rep j [true] X)) = rep m [true, true] (rep 2 [true] X) := by
  rw [ones_four, ones_two]
  simp only [← rep_add]
  exact ones_eq (by omega) X

theorem rot_ft (n : Nat) (T : Tape) : cons false (rep n [true, false] T) = rep n [false, true] (cons false T) :=
  rep_rotate n [false] [true, false] [false, true] rfl T

/-- The way left: the head crosses every listed odd block.  It starts with one copy of `01` left in the block it
is in. -/
theorem descend (cs : List Nat) : ∀ (L V : Tape),
    Reach ⟨cons false (cons true (cons false (cons false (OL cs L)))), cons true (cons false (cons true V)), .B⟩
      ⟨cons false (cons true (cons false (cons false L))), cons true (cons false (cons true (RW cs V))), .B⟩ := by
  induction cs with
  | nil => intro L V; exact Reach.refl _
  | cons c cs ih =>
    intro L V
    have h0 := ih (rep (2 * c + 3) [true, false] (cons false L)) V
    have h1 := pass (rep c [true, false, true, false] (cons true (cons false (cons false L)))) (RW cs V)
    rw [← blk_odd] at h1
    have h2 := zz c (cons true (cons false (cons false L)))
      (cons true (cons false (cons true (cons true (cons true (cons true (cons true (RW cs V))))))))
    exact h0.trans ((Reach.of_steps h1).trans (Reach.of_steps h2))

/-- The way right: the head rebuilds every listed block. -/
theorem ascend (cs : List Nat) : ∀ (X V : Tape),
    Reach ⟨cons false X, rep 8 [true] (RW cs V), .B⟩ ⟨cons false (OL cs X), rep 8 [true] V, .B⟩ := by
  induction cs with
  | nil => intro X V; exact Reach.refl _
  | cons c cs ih =>
    intro X V
    have h1 := rpB (2 * c + 3) X (rep 4 [true] (RW cs V))
    have e : cons true (rep (2 * c + 3) [true, true] (cons true (cons true (cons false (cons true
        (rep 4 [true] (RW cs V)))))))
        = rep 8 [true] (RW (c :: cs) V) :=
      congrArg (cons true) (ones_norm 7 c 1 (2 * c + 3) _ (by omega)).symm
    rw [e, ← rot_ft] at h1
    exact (Reach.of_steps h1).trans (ih _ V)

/-- The turn in the even block `(01)^(2n+2)`: the block on its left loses one copy of `01`. -/
theorem turn (n d : Nat) (L V : Tape) :
    Reach ⟨cons false (cons true (cons false (cons false (rep (2 * n + 2) [true, false]
        (cons false (rep (d + 1) [true, false] L)))))), cons true (cons false (cons true V)), .B⟩
      ⟨cons false (rep (2 * n + 2) [true, false] (cons false (rep d [true, false] L))), rep 8 [true] V, .B⟩ := by
  have h1 := pass (rep n [true, false, true, false] (cons false (rep (d + 1) [true, false] L))) V
  rw [← blk_even] at h1
  have h2 := zz n (cons false (cons true (cons false (rep d [true, false] L))))
    (cons true (cons false (cons true (cons true (cons true (cons true (cons true V)))))))
  have h3 := stop (rep d [true, false] L)
    (rep n [true, true, true, true] (cons true (cons false (cons true (cons true (cons true (cons true (cons true V))))))))
  have h4 := rpA (2 * n + 2) (rep d [true, false] L) (rep 4 [true] V)
  have e : cons true (rep (2 * n + 2) [true, true] (cons true (cons true (cons false (cons true (rep 4 [true] V))))))
      = cons true (cons true (cons true (cons true (cons true (cons true (rep n [true, true, true, true]
        (cons true (cons false (cons true (cons true (cons true (cons true (cons true V))))))))))))) :=
    congrArg (cons true) (ones_norm 5 n 1 (2 * n + 2) _ (by omega)).symm
  rw [e] at h4
  exact (Reach.of_steps h1).trans ((Reach.of_steps h2).trans ((Reach.of_steps h3).trans (Reach.of_steps h4)))

/-- **The drain step, last block even.**  From `L (01)^(d+1) 0 (01)^(2n+2) 0011 B>` on blank tape the head comes
back to the right end with `L (01)^d 0 (01)^(2n+5) 0011 B>`. -/
theorem drain_even (n d : Nat) (L : Tape) :
    Reach ⟨cons true (cons true (cons false (cons false (rep (2 * n + 2) [true, false]
        (cons false (rep (d + 1) [true, false] L)))))), blank, .B⟩
      ⟨cons true (cons true (cons false (cons false (rep (2 * n + 5) [true, false]
        (cons false (rep d [true, false] L)))))), blank, .B⟩ := by
  have h1 := enter (rep n [true, false, true, false] (cons false (rep (d + 1) [true, false] L))) blank
  rw [← blk_even, cons_false_blank] at h1
  have h2 := zz n (cons false (cons true (cons false (rep d [true, false] L)))) (rep 5 [true] blank)
  have h3 := stop (rep d [true, false] L) (rep n [true, true, true, true] (rep 5 [true] blank))
  have h4 := finA (2 * n + 4) (rep d [true, false] L)
  have e : cons true (rep (2 * n + 4) [true, true] (cons true (cons true blank)))
      = cons true (cons true (cons true (cons true (cons true (cons true (rep n [true, true, true, true]
        (rep 5 [true] blank))))))) :=
    congrArg (cons true) (ones_norm 5 n 5 (2 * n + 4) _ (by omega)).symm
  rw [e] at h4
  have e2 : cons true (cons true (cons false (cons false (cons true (cons false
      (rep (2 * n + 4) [true, false] (cons false (rep d [true, false] L))))))))
      = cons true (cons true (cons false (cons false (rep (2 * n + 5) [true, false]
        (cons false (rep d [true, false] L)))))) := rfl
  rw [e2] at h4
  exact (Reach.of_steps h1).trans ((Reach.of_steps h2).trans ((Reach.of_steps h3).trans (Reach.of_steps h4)))

/-- **The drain step for any number of odd blocks at the right end.**  From
`L (01)^(d+1) 0 (01)^(2n+2) 0 (01)^(2c₁+3) 0 ... (01)^(2cₖ+3) 0 (01)^(2c+3) 0011 B>` on blank tape the head comes back
to the right end with `L (01)^d 0 (01)^(2n+2) 0 (01)^(2c₁+3) 0 ... (01)^(2cₖ+3) 0 (01)^(2c+6) 0011 B>`: the block left
of the even one has lost one copy, the last block has gained three, the others are as before. -/
theorem drain_odd (cs : List Nat) (c n d : Nat) (L : Tape) :
    Reach ⟨cons true (cons true (cons false (cons false (rep (2 * c + 3) [true, false] (cons false
        (OL cs (rep (2 * n + 2) [true, false] (cons false (rep (d + 1) [true, false] L))))))))), blank, .B⟩
      ⟨cons true (cons true (cons false (cons false (rep (2 * c + 6) [true, false] (cons false
        (OL cs (rep (2 * n + 2) [true, false] (cons false (rep d [true, false] L))))))))), blank, .B⟩ := by
  have h1 := enter (rep c [true, false, true, false] (cons true (cons false (cons false
    (OL cs (rep (2 * n + 2) [true, false] (cons false (rep (d + 1) [true, false] L)))))))) blank
  rw [← blk_odd, cons_false_blank] at h1
  have h2 := zz c (cons true (cons false (cons false
    (OL cs (rep (2 * n + 2) [true, false] (cons false (rep (d + 1) [true, false] L))))))) (rep 5 [true] blank)
  have h3 := descend cs (rep (2 * n + 2) [true, false] (cons false (rep (d + 1) [true, false] L)))
    (rep c [true, true, true, true] (rep 5 [true] blank))
  have h4 := turn n d L (RW cs (rep c [true, true, true, true] (rep 5 [true] blank)))
  have h5 := ascend cs (rep (2 * n + 2) [true, false] (cons false (rep d [true, false] L)))
    (rep c [true, true, true, true] (rep 5 [true] blank))
  have h6 := finB (2 * c + 5) (OL cs (rep (2 * n + 2) [true, false] (cons false (rep d [true, false] L))))
  have e : cons true (rep (2 * c + 5) [true, true] (cons true (cons true blank)))
      = rep 8 [true] (rep c [true, true, true, true] (rep 5 [true] blank)) :=
    congrArg (cons true) (ones_norm 7 c 5 (2 * c + 5) _ (by omega)).symm
  rw [e, ← rot_ft] at h6
  have e2 : ∀ X : Tape, cons true (cons true (cons false (cons false (cons true (cons false
      (rep (2 * c + 5) [true, false] (cons false X)))))))
      = cons true (cons true (cons false (cons false (rep (2 * c + 6) [true, false] (cons false X))))) :=
    fun _ => rfl
  rw [e2] at h6
  exact (Reach.of_steps h1).trans ((Reach.of_steps h2).trans (h3.trans (h4.trans (h5.trans (Reach.of_steps h6)))))

/-! ## Trips across a separator 1

Overflow and rebuild trips leave separators 1 in the list.  The first trip that stops at such a separator clears
it: if the block behind it is even the block on its left loses two copies and the even block gains one (`drain2`);
if it is odd the block on its left loses one (`drain_odd1`).  `trip_of_turn` is the part all trips share. -/

/-- The trip around any turn: the head crosses the last block and the listed odd blocks, turns in `X` leaving
`X'`, and rebuilds what it crossed; the last block gains three copies. -/
theorem trip_of_turn (cs : List Nat) (c : Nat) (X X' : Tape)
    (hturn : ∀ V : Tape, Reach ⟨cons false (cons true (cons false (cons false X))), cons true (cons false (cons true V)), .B⟩
      ⟨cons false X', rep 8 [true] V, .B⟩) :
    Reach ⟨cons true (cons true (cons false (cons false (rep (2 * c + 3) [true, false] (cons false (OL cs X)))))), blank, .B⟩
      ⟨cons true (cons true (cons false (cons false (rep (2 * c + 6) [true, false] (cons false (OL cs X')))))), blank, .B⟩ := by
  have h1 := enter (rep c [true, false, true, false] (cons true (cons false (cons false (OL cs X))))) blank
  rw [← blk_odd, cons_false_blank] at h1
  have h2 := zz c (cons true (cons false (cons false (OL cs X)))) (rep 5 [true] blank)
  have h3 := descend cs X (rep c [true, true, true, true] (rep 5 [true] blank))
  have h4 := hturn (RW cs (rep c [true, true, true, true] (rep 5 [true] blank)))
  have h5 := ascend cs X' (rep c [true, true, true, true] (rep 5 [true] blank))
  have h6 := finB (2 * c + 5) (OL cs X')
  have e : cons true (rep (2 * c + 5) [true, true] (cons true (cons true blank)))
      = rep 8 [true] (rep c [true, true, true, true] (rep 5 [true] blank)) :=
    congrArg (cons true) (ones_norm 7 c 5 (2 * c + 5) _ (by omega)).symm
  rw [e, ← rot_ft] at h6
  exact (Reach.of_steps h1).trans ((Reach.of_steps h2).trans (h3.trans (h4.trans (h5.trans (Reach.of_steps h6)))))

/-- The turn in an even block `(01)^(2n+2)` behind a separator 1: the block on its left loses two copies, the
separator becomes 0 and the even block gains one copy. -/
theorem turn2 (n d : Nat) (L V : Tape) :
    Reach ⟨cons false (cons true (cons false (cons false (rep (2 * n + 2) [true, false]
        (cons true (rep (d + 2) [true, false] L)))))), cons true (cons false (cons true V)), .B⟩
      ⟨cons false (rep (2 * n + 3) [true, false] (cons false (rep d [true, false] L))), rep 8 [true] V, .B⟩ := by
  have h1 := pass (rep n [true, false, true, false] (cons true (rep (d + 2) [true, false] L))) V
  rw [← blk_even] at h1
  have h2 := zz n (cons true (rep (d + 2) [true, false] L))
    (cons true (cons false (cons true (cons true (cons true (cons true (cons true V)))))))
  have h3 := stop1 (rep d [true, false] L)
    (rep n [true, true, true, true] (cons true (cons false (cons true (cons true (cons true (cons true (cons true V))))))))
  have h4 := rpB (2 * n + 3) (rep d [true, false] L) (rep 4 [true] V)
  have e : cons true (rep (2 * n + 3) [true, true] (cons true (cons true (cons false (cons true (rep 4 [true] V))))))
      = cons true (rep 7 [true] (rep n [true, true, true, true]
        (cons true (cons false (cons true (cons true (cons true (cons true (cons true V)))))))))  :=
    congrArg (cons true) (ones_norm 7 n 1 (2 * n + 3) _ (by omega)).symm
  rw [e, ← rot_ft] at h4
  exact (Reach.of_steps h1).trans ((Reach.of_steps h2).trans ((Reach.of_steps h3).trans (Reach.of_steps h4)))

/-- The turn at an odd block `(01)^(2c+3)` behind a separator 1: the block on its left loses one copy and the
separator becomes 0. -/
theorem turn3 (c d : Nat) (L V : Tape) :
    Reach ⟨cons false (cons true (cons false (cons false (rep (2 * c + 3) [true, false]
        (cons true (rep (d + 1) [true, false] L)))))), cons true (cons false (cons true V)), .B⟩
      ⟨cons false (rep (2 * c + 3) [true, false] (cons false (rep d [true, false] L))), rep 8 [true] V, .B⟩ := by
  have h1 := pass (rep c [true, false, true, false] (cons true (cons false (cons true (rep (d + 1) [true, false] L))))) V
  rw [← blk_odd] at h1
  have h2 := zz c (cons true (cons false (cons true (rep (d + 1) [true, false] L))))
    (cons true (cons false (cons true (cons true (cons true (cons true (cons true V)))))))
  have h3 := stopodd (rep d [true, false] L)
    (rep c [true, true, true, true] (cons true (cons false (cons true (cons true (cons true (cons true (cons true V))))))))
  have h4 := rpB (2 * c + 3) (rep d [true, false] L) (rep 4 [true] V)
  have e : cons true (rep (2 * c + 3) [true, true] (cons true (cons true (cons false (cons true (rep 4 [true] V))))))
      = cons true (rep 7 [true] (rep c [true, true, true, true]
        (cons true (cons false (cons true (cons true (cons true (cons true (cons true V)))))))))  :=
    congrArg (cons true) (ones_norm 7 c 1 (2 * c + 3) _ (by omega)).symm
  rw [e, ← rot_ft] at h4
  exact (Reach.of_steps h1).trans ((Reach.of_steps h2).trans ((Reach.of_steps h3).trans (Reach.of_steps h4)))

/-- **drain2, any number of odd blocks at the right end.**  From
`L (01)^(d+2) 1 (01)^(2n+2) 0 (01)^(2c₁+3) 0 ... 0 (01)^(2c+3) 0011 B>` on blank tape the head comes back to the right end
with `L (01)^d 0 (01)^(2n+3) 0 (01)^(2c₁+3) 0 ... 0 (01)^(2c+6) 0011 B>`. -/
theorem drain2 (cs : List Nat) (c n d : Nat) (L : Tape) :
    Reach ⟨cons true (cons true (cons false (cons false (rep (2 * c + 3) [true, false] (cons false
        (OL cs (rep (2 * n + 2) [true, false] (cons true (rep (d + 2) [true, false] L))))))))), blank, .B⟩
      ⟨cons true (cons true (cons false (cons false (rep (2 * c + 6) [true, false] (cons false
        (OL cs (rep (2 * n + 3) [true, false] (cons false (rep d [true, false] L))))))))), blank, .B⟩ :=
  trip_of_turn cs c _ _ (turn2 n d L)

/-- **drain-odd1, any number of odd blocks at the right end.**  From
`L (01)^(d+1) 1 (01)^(2c'+3) 0 (01)^(2c₁+3) 0 ... 0 (01)^(2c+3) 0011 B>` on blank tape the head comes back to the right
end with `L (01)^d 0 (01)^(2c'+3) 0 (01)^(2c₁+3) 0 ... 0 (01)^(2c+6) 0011 B>`. -/
theorem drain_odd1 (cs : List Nat) (c c' d : Nat) (L : Tape) :
    Reach ⟨cons true (cons true (cons false (cons false (rep (2 * c + 3) [true, false] (cons false
        (OL cs (rep (2 * c' + 3) [true, false] (cons true (rep (d + 1) [true, false] L))))))))), blank, .B⟩
      ⟨cons true (cons true (cons false (cons false (rep (2 * c + 6) [true, false] (cons false
        (OL cs (rep (2 * c' + 3) [true, false] (cons false (rep d [true, false] L))))))))), blank, .B⟩ :=
  trip_of_turn cs c _ _ (turn3 c' d L)

/-- **drain2, last block even.**  From `L (01)^(d+2) 1 (01)^(2n+2) 0011 B>` on blank tape the head comes back to the
right end with `L (01)^d 0 (01)^(2n+6) 0011 B>`. -/
theorem drain2_last (n d : Nat) (L : Tape) :
    Reach ⟨cons true (cons true (cons false (cons false (rep (2 * n + 2) [true, false]
        (cons true (rep (d + 2) [true, false] L)))))), blank, .B⟩
      ⟨cons true (cons true (cons false (cons false (rep (2 * n + 6) [true, false]
        (cons false (rep d [true, false] L)))))), blank, .B⟩ := by
  have h1 := enter (rep n [true, false, true, false] (cons true (rep (d + 2) [true, false] L))) blank
  rw [← blk_even, cons_false_blank] at h1
  have h2 := zz n (cons true (rep (d + 2) [true, false] L)) (rep 5 [true] blank)
  have h3 := stop1 (rep d [true, false] L) (rep n [true, true, true, true] (rep 5 [true] blank))
  have h4 := finB (2 * n + 5) (rep d [true, false] L)
  have e : cons true (rep (2 * n + 5) [true, true] (cons true (cons true blank)))
      = cons true (rep 7 [true] (rep n [true, true, true, true] (rep 5 [true] blank))) :=
    congrArg (cons true) (ones_norm 7 n 5 (2 * n + 5) _ (by omega)).symm
  rw [e, ← rot_ft] at h4
  exact (Reach.of_steps h1).trans ((Reach.of_steps h2).trans ((Reach.of_steps h3).trans (Reach.of_steps h4)))

/-- **drain-odd1, the last block itself.**  From `L (01)^(d+1) 1 (01)^(2c+3) 0011 B>` on blank tape the head comes
back to the right end with `L (01)^d 0 (01)^(2c+6) 0011 B>`. -/
theorem drain_odd1_last (c d : Nat) (L : Tape) :
    Reach ⟨cons true (cons true (cons false (cons false (rep (2 * c + 3) [true, false]
        (cons true (rep (d + 1) [true, false] L)))))), blank, .B⟩
      ⟨cons true (cons true (cons false (cons false (rep (2 * c + 6) [true, false]
        (cons false (rep d [true, false] L)))))), blank, .B⟩ := by
  have h1 := enter (rep c [true, false, true, false] (cons true (cons false (cons true (rep (d + 1) [true, false] L))))) blank
  rw [← blk_odd, cons_false_blank] at h1
  have h2 := zz c (cons true (cons false (cons true (rep (d + 1) [true, false] L)))) (rep 5 [true] blank)
  have h3 := stopodd (rep d [true, false] L) (rep c [true, true, true, true] (rep 5 [true] blank))
  have h4 := finB (2 * c + 5) (rep d [true, false] L)
  have e : cons true (rep (2 * c + 5) [true, true] (cons true (cons true blank)))
      = cons true (rep 7 [true] (rep c [true, true, true, true] (rep 5 [true] blank))) :=
    congrArg (cons true) (ones_norm 7 c 5 (2 * c + 5) _ (by omega)).symm
  rw [e, ← rot_ft] at h4
  exact (Reach.of_steps h1).trans ((Reach.of_steps h2).trans ((Reach.of_steps h3).trans (Reach.of_steps h4)))

end H59536
