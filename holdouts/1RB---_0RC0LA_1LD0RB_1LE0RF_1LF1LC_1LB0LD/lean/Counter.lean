import Machine

/-!
# 1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD: the sweeps are a binary counter

Cut the tape into 3-cell units `P = 111` and `Q = 110`.  At each return of the head to the left end (state F on the
blank cell at the left end of the visited tape) the tape reads, as units,

    F>0  Q (P Q)^n  λ  D

with a growing block `Q (P Q)^n`, a low part `λ` of two or three units, and above it binary digits in Manchester
code, least significant first: digit 1 is `Q P = 110111`, digit 0 is `P Q = 111110` (the word of the block).
Each sweep is one of four rules, proved below for every `n`, every `k` and every tape `R` to the right
(`s0`, `s1`, `s2`, `s3`):

    S0:  Q (PQ)^n  Q Q            R   ->  Q (PQ)^n      P P Q              R      16n + 21 steps
    S1:  Q (PQ)^n  P P Q          R   ->  Q (PQ)^(n+1)  Q P                R      16n + 41 steps
    S2:  Q (PQ)^n  Q P            R   ->  Q (PQ)^n      P P P              R      16n + 21 steps
    S3:  Q (PQ)^n  P P P (QP)^k PQ R  ->  Q (PQ)^(n+1)  Q Q (PQ)^k Q P     R      16n + 61 + 16k steps

Four sweeps in a row add one to the counter `D` (`counter_step`): the `k` lowest digits 1 become 0 and the next
digit 0 becomes 1, while the block grows by two words.  Every rule is a chain of concrete runs checked by the kernel
(`rfl`) and of the shift rules `cross_r` / `cross_l` over the 6-cell words of the block.
-/

namespace H19442

open TM

/-! ## The block: the turn at the left end and the two crossings -/

/-- The turn at the left end: F writes the new cell, B and C start the right pass. -/
theorem turn_left (Y : Tape) :
    steps 2 ⟨blank, app [false] (app [true, true, false] Y), .F⟩ =
      some ⟨app [false] blank, app [true, true, true, false] Y, .C⟩ := rfl

/-- The end of the left pass: F, D and E write the next unit `Q` and F stands on the new left end. -/
theorem end_left (Y : Tape) :
    steps 3 ⟨app [false] blank, app [true] Y, .F⟩ =
      some ⟨blank, app [false] (app [true, true, false] Y), .F⟩ := rfl

/-- C runs right over `111011`, leaving `100010` (10 steps a word). -/
theorem c_right : ∀ L R : Tape,
    steps 10 ⟨app [] L, app [true, true, true, false, true, true] R, .C⟩ =
      some ⟨app [] (app [false, true, false, false, false, true] L), R, .C⟩ := fun _ _ => rfl

/-- F, on a 1, runs left over `100010`, leaving `111110 = P Q` (6 steps a word). -/
theorem f_left : ∀ L R : Tape,
    steps 6 ⟨app [false, true, false, false, false, true] L, app [true] R, .F⟩ =
      some ⟨L, app [true] (app [true, true, true, true, true, false] R), .F⟩ := fun _ _ => rfl

/-- C runs right over `101111` (a digit 1 seen from its second cell), leaving `001010` (10 steps a word). -/
theorem c_right_digit : ∀ L R : Tape,
    steps 10 ⟨app [] L, app [true, false, true, true, true, true] R, .C⟩ =
      some ⟨app [] (app [false, true, false, true, false, false] L), R, .C⟩ := fun _ _ => rfl

/-- One sweep over the block `Q (P Q)^n`, given what happens beyond it: the head arrives in state C after the
block, and (`hmid`) comes back to the same cell in state F reading a 1 without looking at the block. -/
theorem sweep_of_mid {m : Nat} {X OUT : Tape}
    (hmid : ∀ L : Tape, steps m ⟨L, app [true, true, true, false] X, .C⟩ = some ⟨L, app [true] OUT, .F⟩)
    (n : Nat) :
    steps (16 * n + 5 + m) ⟨blank, app [false] (app [true, true, false] (rep n [true, true, true, true, true, false] X)), .F⟩ =
      some ⟨blank, app [false] (app [true, true, false] (rep n [true, true, true, true, true, false] OUT)), .F⟩ := by
  have h1 := turn_left (rep n [true, true, true, true, true, false] X)
  rw [rep_rotate n [true, true, true, false] [true, true, true, true, true, false]
    [true, true, true, false, true, true] rfl X] at h1
  have h2 := cross_r trans c_right n (app [false] blank) (app [true, true, true, false] X)
  have h3 := hmid (rep n [false, true, false, false, false, true] (app [false] blank))
  have h4 := cross_l trans f_left n (app [false] blank) OUT
  have h5 := end_left (rep n [true, true, true, true, true, false] OUT)
  exact steps_congr trans (by omega)
    (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 h5))))

/-! ## The four sweeps -/

/-- The part of sweep S0 beyond the block. -/
theorem mid0 (R : Tape) : ∀ L : Tape,
    steps 16 ⟨L, app [true, true, true, false] (app [true, true, false, true, true, false] R), .C⟩ =
      some ⟨L, app [true] (app [true, true, true, true, true, true, true, true, false] R), .F⟩ := fun _ => rfl

/-- The part of sweep S1 beyond the block. -/
theorem mid1 (R : Tape) : ∀ L : Tape,
    steps 36 ⟨L, app [true, true, true, false] (app [true, true, true, true, true, true, true, true, false] R), .C⟩ =
      some ⟨L, app [true] (app [true, true, true, true, true, false, true, true, false, true, true, true] R), .F⟩ :=
  fun _ => rfl

/-- The part of sweep S2 beyond the block. -/
theorem mid2 (R : Tape) : ∀ L : Tape,
    steps 16 ⟨L, app [true, true, true, false] (app [true, true, false, true, true, true] R), .C⟩ =
      some ⟨L, app [true] (app [true, true, true, true, true, true, true, true, true] R), .F⟩ := fun _ => rfl

/-- Sweep S0: `Q (PQ)^n Q Q R` becomes `Q (PQ)^n P P Q R`. -/
theorem s0 (n : Nat) (R : Tape) :
    steps (16 * n + 21) ⟨blank, app [false] (app [true, true, false] (rep n [true, true, true, true, true, false]
      (app [true, true, false, true, true, false] R))), .F⟩ =
    some ⟨blank, app [false] (app [true, true, false] (rep n [true, true, true, true, true, false]
      (app [true, true, true, true, true, true, true, true, false] R))), .F⟩ :=
  sweep_of_mid (mid0 R) n

/-- Sweep S1: `Q (PQ)^n P P Q R` becomes `Q (PQ)^(n+1) Q P R`. -/
theorem s1 (n : Nat) (R : Tape) :
    steps (16 * n + 41) ⟨blank, app [false] (app [true, true, false] (rep n [true, true, true, true, true, false]
      (app [true, true, true, true, true, true, true, true, false] R))), .F⟩ =
    some ⟨blank, app [false] (app [true, true, false] (rep (n + 1) [true, true, true, true, true, false]
      (app [true, true, false, true, true, true] R))), .F⟩ := by
  have h := sweep_of_mid (mid1 R) n
  rw [show app [true, true, true, true, true, false, true, true, false, true, true, true] R =
    app [true, true, true, true, true, false] (app [true, true, false, true, true, true] R) from rfl,
    rep_app_comm] at h
  exact h

/-- Sweep S2: `Q (PQ)^n Q P R` becomes `Q (PQ)^n P P P R`. -/
theorem s2 (n : Nat) (R : Tape) :
    steps (16 * n + 21) ⟨blank, app [false] (app [true, true, false] (rep n [true, true, true, true, true, false]
      (app [true, true, false, true, true, true] R))), .F⟩ =
    some ⟨blank, app [false] (app [true, true, false] (rep n [true, true, true, true, true, false]
      (app [true, true, true, true, true, true, true, true, true] R))), .F⟩ :=
  sweep_of_mid (mid2 R) n

/-- S3, first piece: from the block to the first digit. -/
theorem m3a : ∀ L R : Tape,
    steps 26 ⟨L, app [true, true, true, false] (app [true, true, true, true, true, true, true, true, true]
      (app [true] R)), .C⟩ =
    some ⟨app [false, true, false, true, false, true, false, true, false, true, false, false, false, true] L, R, .C⟩ :=
  fun _ _ => rfl

/-- S3, the turn on the first digit 0. -/
theorem m3c : ∀ L R : Tape,
    steps 16 ⟨app [false, true] L, app [true, true, true, true, false] R, .C⟩ =
      some ⟨L, app [true] (app [true, true, false, true, true, true] R), .F⟩ := fun _ _ => rfl

/-- S3, last piece: back from the digits to the block. -/
theorem m3e : ∀ L Y : Tape,
    steps 14 ⟨app [false, true, false, true, false, true, false, true, false, false, false, true] L, app [true] Y, .F⟩ =
      some ⟨L, app [true] (app [true, true, true, true, true, false, true, true, false, true, true, false] Y), .F⟩ :=
  fun _ _ => rfl

/-- The part of sweep S3 beyond the block: the carry over `k` digits 1. -/
theorem mid3 (k : Nat) (R : Tape) : ∀ L : Tape,
    steps (56 + 16 * k) ⟨L, app [true, true, true, false] (app [true, true, true, true, true, true, true, true, true]
      (rep k [true, true, false, true, true, true] (app [true, true, true, true, true, false] R))), .C⟩ =
    some ⟨L, app [true] (app [true, true, true, true, true, false, true, true, false, true, true, false]
      (rep k [true, true, true, true, true, false] (app [true, true, false, true, true, true] R))), .F⟩ := by
  intro L
  have e1 : rep k [true, true, false, true, true, true] (app [true, true, true, true, true, false] R) =
      app [true] (rep k [true, false, true, true, true, true] (app [true, true, true, true, false] R)) :=
    (rep_rotate k [true] [true, false, true, true, true, true] [true, true, false, true, true, true] rfl _).symm
  rw [e1]
  have ha := m3a L (rep k [true, false, true, true, true, true] (app [true, true, true, true, false] R))
  have hb := cross_r trans c_right_digit k
    (app [false, true, false, true, false, true, false, true, false, true, false, false, false, true] L)
    (app [true, true, true, true, false] R)
  have e2 : rep k [false, true, false, true, false, false]
      (app [false, true, false, true, false, true, false, true, false, true, false, false, false, true] L) =
      app [false, true] (rep k [false, true, false, false, false, true]
        (app [false, true, false, true, false, true, false, true, false, false, false, true] L)) :=
    (rep_rotate k [false, true] [false, true, false, false, false, true] [false, true, false, true, false, false]
      rfl (app [false, true, false, true, false, true, false, true, false, false, false, true] L)).symm
  simp only [app_nil] at hb
  rw [e2] at hb
  have hc := m3c (rep k [false, true, false, false, false, true]
    (app [false, true, false, true, false, true, false, true, false, false, false, true] L))
    R
  have hd := cross_l trans f_left k
    (app [false, true, false, true, false, true, false, true, false, false, false, true] L)
    (app [true, true, false, true, true, true] R)
  have he := m3e L (rep k [true, true, true, true, true, false] (app [true, true, false, true, true, true] R))
  exact steps_congr trans (by omega)
    (steps_seq trans ha (steps_seq trans hb (steps_seq trans hc (steps_seq trans hd he))))

/-- Sweep S3 (the carry): `Q (PQ)^n P P P (QP)^k PQ R` becomes `Q (PQ)^(n+1) Q Q (PQ)^k QP R`. -/
theorem s3 (n k : Nat) (R : Tape) :
    steps (16 * n + 61 + 16 * k) ⟨blank, app [false] (app [true, true, false] (rep n [true, true, true, true, true, false]
      (app [true, true, true, true, true, true, true, true, true]
        (rep k [true, true, false, true, true, true] (app [true, true, true, true, true, false] R))))), .F⟩ =
    some ⟨blank, app [false] (app [true, true, false] (rep (n + 1) [true, true, true, true, true, false]
      (app [true, true, false, true, true, false]
        (rep k [true, true, true, true, true, false] (app [true, true, false, true, true, true] R))))), .F⟩ := by
  have h := sweep_of_mid (mid3 k R) n
  rw [show app [true, true, true, true, true, false, true, true, false, true, true, false]
      (rep k [true, true, true, true, true, false] (app [true, true, false, true, true, true] R)) =
    app [true, true, true, true, true, false] (app [true, true, false, true, true, false]
      (rep k [true, true, true, true, true, false] (app [true, true, false, true, true, true] R))) from rfl,
    rep_app_comm] at h
  exact steps_congr trans (by omega) h

/-! ## The counter -/

/-- Binary digits, least significant first, in Manchester code: 1 is `Q P = 110111`, 0 is `P Q = 111110`. -/
def enc : List Bool → Tape → Tape
  | [], s => s
  | true :: d, s => app [true, true, false, true, true, true] (enc d s)
  | false :: d, s => app [true, true, true, true, true, false] (enc d s)

theorem enc_ones (k : Nat) (d : List Bool) (s : Tape) :
    enc (List.replicate k true ++ d) s = rep k [true, true, false, true, true, true] (enc d s) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.cons_append, enc, ih, rep_succ]

theorem enc_zeros (k : Nat) (d : List Bool) (s : Tape) :
    enc (List.replicate k false ++ d) s = rep k [true, true, true, true, true, false] (enc d s) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.cons_append, enc, ih, rep_succ]

/-- The tape at a return of the head to the left end, at the start of a 4-sweep cycle: block `Q (PQ)^n`, low part
`Q Q`, the digits `d` of the counter, and any tape `R` beyond them. -/
def cfg (n : Nat) (d : List Bool) (R : Tape) : Config :=
  ⟨blank, app [false] (app [true, true, false] (rep n [true, true, true, true, true, false]
    (app [true, true, false, true, true, false] (enc d R)))), .F⟩

/-- **The counter step.** Four sweeps add one to the counter: if its `k` lowest digits are 1 and the next one is 0,
they become `k` digits 0 and a 1, and the block grows by two words. -/
theorem counter_step (n k : Nat) (d : List Bool) (R : Tape) :
    steps (64 * n + 176 + 16 * k) (cfg n (List.replicate k true ++ false :: d) R) =
      some (cfg (n + 2) (List.replicate k false ++ true :: d) R) := by
  unfold cfg
  rw [enc_ones, enc_zeros]
  simp only [enc]
  have h0 := s0 n (rep k [true, true, false, true, true, true] (app [true, true, true, true, true, false] (enc d R)))
  have h1 := s1 n (rep k [true, true, false, true, true, true] (app [true, true, true, true, true, false] (enc d R)))
  have h2 := s2 (n + 1) (rep k [true, true, false, true, true, true] (app [true, true, true, true, true, false] (enc d R)))
  have h3 := s3 (n + 1) k (enc d R)
  exact steps_congr trans (by omega)
    (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 h3)))

end H19442
