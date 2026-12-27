import Machine

/-!
# 1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---: the two call rules, for all block sizes

At the moments the head is in A on the first blank right of everything, the tape is a list of blocks of 1s separated
by single 0s that ends in a block of length 1.  `py/blocksim.py` computes rounds on that list with two rules about
"calls".  This file proves both rules, for every block size and every surrounding tape.

A *call* on the tape `l` left of a separator starts in `K l R`: the head is in C on the separator, and the cells right
of it are `0 1` and then `R`.  It is *done* in `Dn l' R`: the head is in A on a 0, the two cells left of it are `0 1`,
further left is the new tape `l'`, and `R` is untouched.  `Call l l'` says this happens for every `R`.

* `odd_call`: a call on a block of length 6m+5 fills the separator left of it, lengthening the block on its left
  by 6, and leaves m blocks of length 5.  Nothing left of that separator is read.
* `even_call`: a call on a block of length 6m+2 makes two calls on the tape left of it and then leaves a block of
  length 2 and m blocks of length 5.
* `round`: a call on the list is one round of the run; the round appends a block of length 2.
* `odd_merge`: 2^m calls in a row merge a block of length 6m+5 into the block on its left.
* `even_period`: 2^m calls in a row on a block of length 6m+2 make two calls on the tape left of it and leave the
  block as it was.
* `head_fills`, `head_collapse`: the head `6 2 6 5 5 5 5` becomes `6 2 30` in fifteen calls; the sixteenth call,
  made while an 8 behind the head is in its second call and the block behind that in its first, rebuilds the head as
  `6 2 6 5 5 5 5`, four cells further left, followed by `8 2 9`, without halting.

What is not proved here: that every sixteenth call finds those two pending blocks, and what the block of length 9
does afterwards.

Left tapes are written nearest cell first, as everywhere in the library.
-/

namespace H27795

open TM

/-- Some number of steps leads from `c` to `c'`. -/
def Reach (c c' : Config) : Prop := ∃ n, steps n c = some c'

theorem Reach.refl (c : Config) : Reach c c := ⟨0, rfl⟩

theorem Reach.seq {a b c : Config} (h₁ : Reach a b) (h₂ : Reach b c) : Reach a c := by
  obtain ⟨n, hn⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ⟨n + m, steps_seq trans hn hm⟩

theorem Reach.of_steps {n : Nat} {a b : Config} (h : steps n a = some b) : Reach a b := ⟨n, h⟩

/-- The start of a call on `l`: C on the separator, then `0 1`, then `R`. -/
def K (l R : Tape) : Config := ⟨l, cons false (cons false (cons true R)), .C⟩

/-- A finished call that left `l`: A on a 0 with `0 1` on its left, then `R`. -/
def Dn (l R : Tape) : Config := ⟨cons true (cons false l), cons false R, .A⟩

/-- A call turns `l` into `l'`, whatever is on the right. -/
def Call (l l' : Tape) : Prop := ∀ R : Tape, Reach (K l R) (Dn l' R)

/-- `n` calls in a row. -/
inductive CallN : Nat → Tape → Tape → Prop
  | zero (l : Tape) : CallN 0 l l
  | succ {n : Nat} {l l' l'' : Tape} : Call l l' → CallN n l' l'' → CallN (n + 1) l l''

theorem CallN.one {l l' : Tape} (h : Call l l') : CallN 1 l l' := .succ h (.zero _)

theorem CallN.add {a b : Nat} {l l' l'' : Tape} (h₁ : CallN a l l') (h₂ : CallN b l' l'') :
    CallN (a + b) l l'' := by
  induction h₁ with
  | zero l => simpa using h₂
  | @succ n _ _ _ hc _ ih =>
    have e : n + 1 + b = (n + b) + 1 := by omega
    rw [e]
    exact .succ hc (ih h₂)

theorem CallN.cast {a b : Nat} {l l' : Tape} (e : a = b) (h : CallN a l l') : CallN b l l' := e ▸ h

/-! ## Words -/

theorem rep_two (k : Nat) (s : Tape) : rep (2 * k) [true] s = rep k [true, true] s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [e, rep_succ, rep_succ, ih]; rfl

theorem rep_three (m : Nat) (s : Tape) :
    rep (3 * m) [false, true] s = rep m [false, true, false, true, false, true] s := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : 3 * (m + 1) = ((3 * m + 1) + 1) + 1 := by omega
    rw [e, rep_succ, rep_succ, rep_succ, ih]; rfl

theorem rep_ones_add (a b : Nat) (s : Tape) : rep a [true] (rep b [true] s) = rep (a + b) [true] s :=
  (rep_add a b [true] s).symm

/-- A block of five 1s and its separator, nearest cell first. -/
abbrev five : List Bool := [true, true, true, true, true, false]

/-! ## Finite pieces (checked by evaluation, for every surrounding tape) -/

/-- The call starts: the separator and the cell right of it become 1, the next cell 0. -/
theorem start (L R : Tape) :
    steps 5 ⟨cons true L, cons false (cons false (cons true R)), .C⟩
      = some ⟨cons true (cons true L), cons true (cons false R), .C⟩ := rfl

/-- Going left over two 1s leaves `0 1`. -/
theorem zig1 (L R : Tape) :
    steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [false, true] R), .C⟩ := rfl

theorem zig (k : Nat) (L R : Tape) :
    steps (k * 2) ⟨rep k [true, true] L, cons true R, .C⟩ = some ⟨L, cons true (rep k [false, true] R), .C⟩ :=
  cross_l trans (u := [true]) zig1 k L R

/-- Odd block: at its left end the head fills the separator and turns round. -/
theorem turn (L R : Tape) :
    steps 5 ⟨cons false L, cons true (cons false (cons true R)), .C⟩
      = some ⟨cons false (cons true (cons true (cons true L))), R, .E⟩ := rfl

/-- Three more cells join the block. -/
theorem eatA (L R : Tape) :
    steps 12 ⟨cons false L, cons false (cons true (cons false (cons true R))), .E⟩
      = some ⟨cons true (cons false (cons true (cons true (cons true L)))), R, .A⟩ := rfl

/-- Six cells `0 1 0 1 0 1` become a block of five 1s and its separator. -/
theorem five1 (L R : Tape) :
    steps 14 ⟨app [true, false] L, app [false, true, false, true, false, true] R, .A⟩
      = some ⟨app [true, false] (app five L), R, .A⟩ := rfl

theorem fives (m : Nat) (L R : Tape) :
    steps (m * 14) ⟨cons true (cons false L), rep m [false, true, false, true, false, true] R, .A⟩
      = some ⟨cons true (cons false (rep m five L)), R, .A⟩ :=
  cross_r trans (u := [true, false]) five1 m L R

/-- Even block: at its left end the head is on the next separator, and a call on the rest starts. -/
theorem turn2 (L R : Tape) :
    steps 2 ⟨cons true (cons false L), cons true R, .C⟩ = some ⟨L, cons false (cons false (cons true R)), .C⟩ := rfl

/-- After the first call of a block comes its second call. -/
theorem second (L R : Tape) : steps 4 (Dn L (cons false R)) = some (K L (cons true R)) := rfl

/-- After the second call the block comes back as a block of length 2. -/
theorem back (L R : Tape) :
    steps 3 (Dn L (cons true (cons true R))) = some ⟨cons true (cons false (cons true (cons true (cons false L)))), R, .A⟩ :=
  rfl

/-! ## The two rules -/

/-- A call on a block of length 6m+5: the separator left of it is filled, the block on its left grows by 6
(`rep 6 [true] L` is the old separator and five more cells), and m blocks of length 5 remain. -/
theorem odd_call (m : Nat) (L : Tape) :
    Call (rep (6 * m + 5) [true] (cons false L)) (rep m five (rep 6 [true] L)) := by
  intro R
  have h1 : steps 5 (K (rep (6 * m + 5) [true] (cons false L)) R)
      = some ⟨cons true (cons true (rep (6 * m + 4) [true] (cons false L))), cons true (cons false R), .C⟩ :=
    start (rep (6 * m + 4) [true] (cons false L)) R
  have e : cons true (cons true (rep (6 * m + 4) [true] (cons false L)))
      = rep (3 * m + 3) [true, true] (cons false L) := by
    rw [← rep_two]
    have e2 : 2 * (3 * m + 3) = (6 * m + 4) + 1 + 1 := by omega
    rw [e2]; rfl
  rw [e] at h1
  have h2 := zig (3 * m + 3) (cons false L) (cons false R)
  have h3 : steps 5 ⟨cons false L, cons true (rep (3 * m + 3) [false, true] (cons false R)), .C⟩
      = some ⟨cons false (cons true (cons true (cons true L))), rep (3 * m + 2) [false, true] (cons false R), .E⟩ :=
    turn L (rep (3 * m + 2) [false, true] (cons false R))
  have h4 : steps 12 ⟨cons false (cons true (cons true (cons true L))), rep (3 * m + 2) [false, true] (cons false R), .E⟩
      = some ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true L))))))),
          rep (3 * m) [false, true] (cons false R), .A⟩ :=
    eatA (cons true (cons true (cons true L))) (rep (3 * m) [false, true] (cons false R))
  rw [rep_three] at h4
  have h5 := fives m (cons true (cons true (cons true (cons true (cons true (cons true L)))))) (cons false R)
  exact (Reach.of_steps h1).seq ((Reach.of_steps h2).seq ((Reach.of_steps h3).seq
    ((Reach.of_steps h4).seq (Reach.of_steps h5))))

/-- The start of a call on a block of length 6m+2 is the start of a call on the tape left of it: the block is now
written right of the head as `0`, then `1 0` 3m+1 times (as `1`, `0 1` 3m times, `0`). -/
theorem push (m : Nat) (l R : Tape) :
    Reach (K (rep (6 * m + 2) [true] (cons false l)) R)
      (K l (cons false (cons true (rep (3 * m) [false, true] (cons false R))))) := by
  have h1 : steps 5 (K (rep (6 * m + 2) [true] (cons false l)) R)
      = some ⟨cons true (cons true (rep (6 * m + 1) [true] (cons false l))), cons true (cons false R), .C⟩ :=
    start (rep (6 * m + 1) [true] (cons false l)) R
  have e : cons true (cons true (rep (6 * m + 1) [true] (cons false l)))
      = rep (3 * m + 1) [true, true] (cons true (cons false l)) := by
    rw [← rep_two]
    have e2 : 2 * (3 * m + 1) = 6 * m + 1 + 1 := by omega
    rw [e2]
    have e3 : cons true (cons false l) = rep 1 [true] (cons false l) := rfl
    rw [e3, rep_ones_add]; rfl
  rw [e] at h1
  have h2 := zig (3 * m + 1) (cons true (cons false l)) (cons false R)
  have h3 : steps 2 ⟨cons true (cons false l), cons true (rep (3 * m + 1) [false, true] (cons false R)), .C⟩
      = some (K l (rep (3 * m + 1) [false, true] (cons false R))) :=
    turn2 l (rep (3 * m + 1) [false, true] (cons false R))
  exact (Reach.of_steps h1).seq ((Reach.of_steps h2).seq (Reach.of_steps h3))

/-- After its second call, a block pushed by `push` comes back as a block of length 2 and m blocks of length 5,
and the call that pushed it is done. -/
theorem pop (m : Nat) (l R : Tape) :
    Reach (Dn l (cons true (cons true (rep (3 * m) [false, true] (cons false R)))))
      (Dn (rep m five (cons true (cons true (cons false l)))) R) := by
  rw [rep_three]
  have h1 := back l (rep m [false, true, false, true, false, true] (cons false R))
  have h2 := fives m (cons true (cons true (cons false l))) (cons false R)
  exact (Reach.of_steps h1).seq (Reach.of_steps h2)

/-- A call on a block of length 6m+2 makes two calls on the tape left of it, then leaves a block of length 2 and m
blocks of length 5. -/
theorem even_call (m : Nat) {l l₁ l₂ : Tape} (c₁ : Call l l₁) (c₂ : Call l₁ l₂) :
    Call (rep (6 * m + 2) [true] (cons false l)) (rep m five (cons true (cons true (cons false l₂)))) := by
  intro R
  have h1 := push m l R
  have h2 := c₁ (cons false (cons true (rep (3 * m) [false, true] (cons false R))))
  have h3 : Reach (Dn l₁ (cons false (cons true (rep (3 * m) [false, true] (cons false R)))))
      (K l₁ (cons true (cons true (rep (3 * m) [false, true] (cons false R))))) :=
    Reach.of_steps (second l₁ _)
  have h4 := c₂ (cons true (cons true (rep (3 * m) [false, true] (cons false R))))
  have h5 := pop m l₂ R
  exact h1.seq (h2.seq (h3.seq (h4.seq h5)))

/-- One round of the run is one call: from the head in A on the first blank right of a final block of length 1 to
the next such moment, with one more block of length 2 in front of the final 1. -/
theorem round {l l' : Tape} (c : Call l l') :
    Reach ⟨cons true (cons false l), blank, .A⟩
      ⟨cons true (cons false (cons true (cons true (cons false l')))), blank, .A⟩ := by
  have b1 : (blank : Tape) = cons false (cons false blank) := by rw [cons_false_blank, cons_false_blank]
  have h1 : steps 4 (Dn l (cons false blank)) = some (K l (cons true blank)) := second l blank
  have h2 := c (cons true blank)
  -- the round's own frame has blank cells behind it: the three steps of `back`, on blank tape
  have h3' : steps 3 (Dn l' (cons true blank))
      = some ⟨cons true (cons false (cons true (cons true (cons false l')))), tail blank, .A⟩ := rfl
  rw [tail_blank] at h3'
  have e0 : (⟨cons true (cons false l), blank, .A⟩ : Config) = Dn l (cons false blank) := by
    show (⟨cons true (cons false l), blank, .A⟩ : Config) = ⟨cons true (cons false l), cons false (cons false blank), .A⟩
    rw [← b1]
  rw [e0]
  exact (Reach.of_steps h1).seq (h2.seq (Reach.of_steps h3'))

/-! ## Calls in bulk -/

/-- A block of length 6i+5 with j blocks of length 5 on its left. -/
abbrev W (i j : Nat) (X : Tape) : Tape := rep (6 * i + 5) [true] (cons false (rep j five X))

/-- 2^m calls merge a block of length 6m+5 into the block on its left. -/
def Merge (m : Nat) : Prop := ∀ L : Tape, CallN (2 ^ m) (rep (6 * m + 5) [true] (cons false L)) (rep (6 * m + 6) [true] L)

theorem W_succ (i j : Nat) (X : Tape) : rep (6 * i + 6) [true] (rep (j + 1) five X) = W (i + 1) j X := by
  show rep (6 * i + 6) [true] (rep 5 [true] (cons false (rep j five X))) = _
  rw [rep_ones_add]
  have e : 6 * i + 6 + 5 = 6 * (i + 1) + 5 := by omega
  rw [e]

/-- The blocks of length 5 merge into the block right of them one after the other. -/
theorem collapse (n : Nat) (hn : ∀ k, k < n → Merge k) :
    ∀ (j i : Nat) (X : Tape), i + j ≤ n → ∃ c, c + 2 ^ i = 2 ^ (i + j) ∧ CallN c (W i j X) (W (i + j) 0 X) := by
  intro j
  induction j with
  | zero => intro i X _; exact ⟨0, by simp, .zero _⟩
  | succ j ih =>
    intro i X hij
    have h1 := hn i (by omega) (rep (j + 1) five X)
    rw [W_succ] at h1
    obtain ⟨c, hc, h2⟩ := ih (i + 1) X (by omega)
    have e : i + 1 + j = i + (j + 1) := by omega
    rw [e] at hc h2
    refine ⟨2 ^ i + c, ?_, h1.add h2⟩
    have p : 2 ^ (i + 1) = 2 ^ i * 2 := by rw [Nat.pow_succ]
    omega

theorem merge_all : ∀ m, Merge m := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro L
    cases m with
    | zero => exact CallN.one (odd_call 0 L)
    | succ m =>
      have h1 : Call (rep (6 * (m + 1) + 5) [true] (cons false L)) (W 0 m (rep 6 [true] L)) := odd_call (m + 1) L
      obtain ⟨c, hc, h2⟩ := collapse m (fun k hk => ih k (by omega)) m 0 (rep 6 [true] L) (by omega)
      have h3 := ih m (by omega) (rep 6 [true] L)
      rw [rep_ones_add] at h3
      have e0 : 0 + m = m := by omega
      rw [e0] at hc h2
      have e : 6 * m + 6 + 6 = 6 * (m + 1) + 6 := by omega
      rw [e] at h3
      have p : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [Nat.pow_succ]
      have p0 : 2 ^ 0 = 1 := rfl
      exact CallN.cast (by omega) ((CallN.one h1).add (h2.add h3))

/-- 2^m calls in a row merge a block of length 6m+5 into the block on its left: its separator is filled. -/
theorem odd_merge (m : Nat) (L : Tape) :
    CallN (2 ^ m) (rep (6 * m + 5) [true] (cons false L)) (rep (6 * m + 6) [true] L) := merge_all m L

/-- 2^m calls in a row on a block of length 6m+2 make two calls on the tape left of it and leave the block as it
was. -/
theorem even_period (m : Nat) {l l₁ l₂ : Tape} (c₁ : Call l l₁) (c₂ : Call l₁ l₂) :
    CallN (2 ^ m) (rep (6 * m + 2) [true] (cons false l)) (rep (6 * m + 2) [true] (cons false l₂)) := by
  have h1 := even_call m c₁ c₂
  cases m with
  | zero => exact CallN.one h1
  | succ m =>
    have h1' : Call (rep (6 * (m + 1) + 2) [true] (cons false l)) (W 0 m (cons true (cons true (cons false l₂)))) := h1
    obtain ⟨c, hc, h2⟩ := collapse m (fun k _ => merge_all k) m 0 (cons true (cons true (cons false l₂))) (by omega)
    have h3 := merge_all m (cons true (cons true (cons false l₂)))
    have e0 : 0 + m = m := by omega
    rw [e0] at hc h2
    have e3 : rep (6 * m + 6) [true] (cons true (cons true (cons false l₂)))
        = rep (6 * (m + 1) + 2) [true] (cons false l₂) := by
      have e4 : cons true (cons true (cons false l₂)) = rep 2 [true] (cons false l₂) := rfl
      rw [e4, rep_ones_add]
      have e5 : 6 * m + 6 + 2 = 6 * (m + 1) + 2 := by omega
      rw [e5]
    rw [e3] at h3
    have p : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [Nat.pow_succ]
    have p0 : 2 ^ 0 = 1 := rfl
    exact CallN.cast (by omega) ((CallN.one h1').add (h2.add h3))

/-- j blocks of length 5 merge into the block on their left in 2^j - 1 calls. -/
theorem fives_merge (j : Nat) (X : Tape) : ∃ c, c + 1 = 2 ^ j ∧ CallN c (rep j five X) (rep (6 * j) [true] X) := by
  cases j with
  | zero => exact ⟨0, rfl, .zero _⟩
  | succ j =>
    obtain ⟨c, hc, h1⟩ := collapse j (fun k _ => merge_all k) j 0 X (by omega)
    have h1' : CallN c (rep (j + 1) five X) (rep (6 * j + 5) [true] (cons false X)) := by
      have e0 : 0 + j = j := by omega
      rw [e0] at h1
      exact h1
    have h2 := merge_all j X
    have e : 6 * j + 6 = 6 * (j + 1) := by omega
    rw [e] at h2
    have e0 : 0 + j = j := by omega
    rw [e0] at hc
    have p : 2 ^ (j + 1) = 2 ^ j * 2 := by rw [Nat.pow_succ]
    have p0 : 2 ^ 0 = 1 := rfl
    exact ⟨c + 2 ^ j, by omega, h1'.add h2⟩

/-! ## The head

The head of the list is `6 2 6` followed by four blocks of length 5.  Fifteen calls merge the four blocks into the
last 6, which makes the head `6 2 30`; the sixteenth call finds nothing to merge and the head collapses.
-/

/-- Fifteen calls turn `6 5 5 5 5` into `30` (the 6 is the last block of the head; `X` is what is left of it). -/
theorem head_fills (X : Tape) : CallN 15 (rep 4 five (rep 6 [true] X)) (rep 30 [true] X) := by
  obtain ⟨c, hc, h⟩ := fives_merge 4 (rep 6 [true] X)
  have p : (2 : Nat) ^ 4 = 16 := rfl
  have e : c = 15 := by omega
  subst e
  rw [rep_ones_add] at h
  exact h

/-- The head collapse.  The head `6 2 30` with four blank cells on its left is called while the block behind it, an
8, is in its second call and the block behind that is in its first call (cells right of the separator: `0 1 1`,
`1 0` three times, `1 0 0`, `1 0` three times, `1`).  After 278 steps the head is `6 2 6 5 5 5 5` again, four
cells further left, followed by the blocks `8 2 9`; the head is in A on the next cell, in the walking configuration
of `fives`, and nothing right of the twenty cells was read.  No halt happens on the way. -/
theorem head_collapse (L R : Tape) :
    steps 278 ⟨cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons false (L)))))))))))))))))))))))))))))))))))))))))))), cons false (cons false (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (R)))))))))))))))))))), .C⟩
      = some ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (L)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), R, .A⟩ := by
  have h0 : steps 40 ⟨cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons false (L)))))))))))))))))))))))))))))))))))))))))))), cons false (cons false (cons true (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (R)))))))))))))))))))), .C⟩
      = some ⟨cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons false (L)))))))))))))), cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (R)))))))))))))))))))))))))))))))))))))))))))))))))), .F⟩ := rfl
  have h1 : steps 40 ⟨cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons false (L)))))))))))))), cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (R)))))))))))))))))))))))))))))))))))))))))))))))))), .F⟩
      = some ⟨cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons false (L)))))))), cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (R)))))))))))))))))))))))))))))))))))))))))))))))))))))))), .C⟩ := rfl
  have h2 : steps 40 ⟨cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons false (L)))))))), cons true (cons false (cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (R)))))))))))))))))))))))))))))))))))))))))))))))))))))))), .C⟩
      = some ⟨cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (L)))))))))))))), cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (R)))))))))))))))))))))))))))))))))))))))))))))))))), .E⟩ := rfl
  have h3 : steps 40 ⟨cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (L)))))))))))))), cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (R)))))))))))))))))))))))))))))))))))))))))))))))))), .E⟩
      = some ⟨cons false (cons true (cons true (cons true (L)))), cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (R)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), .C⟩ := rfl
  have h4 : steps 40 ⟨cons false (cons true (cons true (cons true (L)))), cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (R)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), .C⟩
      = some ⟨cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (L)))))))))))))))))))))))))), cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (R)))))))))))))))))))))))))))))))))))))), .E⟩ := rfl
  have h5 : steps 40 ⟨cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (L)))))))))))))))))))))))))), cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (R)))))))))))))))))))))))))))))))))))))), .E⟩
      = some ⟨cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (L)))))))))))))))))))))))))))))))))))))))))))), cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (R)))))))))))))))))))), .C⟩ := rfl
  have h6 : steps 38 ⟨cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (L)))))))))))))))))))))))))))))))))))))))))))), cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons true (cons false (cons true (cons false (cons true (cons false (cons true (R)))))))))))))))))))), .C⟩
      = some ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons true (cons true (cons true (cons true (L)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), R, .A⟩ := rfl
  exact steps_congr trans (by omega) (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h5 (h6)))))))

end H27795
