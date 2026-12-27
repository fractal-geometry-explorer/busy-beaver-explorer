import GrayRuns
import ResetExc
import SymSim

/-!
# 1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---: the tail is a counter, so many carries are one addition

`ResetMap.lean` proves the reset map for the head part of the tape, given that every carry into the tail comes back.
`TailHash.lean` checks the carries by a memo of proved transforms, which reaches 130 phases.  Here the rule behind the
carries is proved, and a phase costs little more than one addition per block.

Read the tail as blocks `(10)^D s`.  Call a block *right* when `D` is even and `s = 1`, or `D` is odd and `s = 0`.

* `J_odd`, `J_even`: a carry flips `s` of a right first block.  On `s = 0` it turns there and puts a `10` in front of the
  next block; on `s = 1` it goes on into the next block as the same kind of carry.
* `even_ops`: so any number of carries of a right block is one addition, and half as many carries of the next block.
* `go`, `go_spec`: the program for `n` carries.  At a block that is not right it runs one carry on the runs of cells, with
  the proved simulator of `SymSim.lean`.  `phase`, `phase_spec`: a whole phase, with a lower bound `low X` for its steps.
* `far_own`, `far_twin`: if `far N k` evaluates to `true`, the machine (or its twin 1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---)
  makes `N` steps from blank tape without a halt.  `GrayTailRuns.lean` evaluates it.
-/

namespace H129771.Gray

open TM H129771

set_option maxRecDepth 20000

/-! ## One carry -/

/-- One carry `J` into the tail `T`: the excursion of `Hg` comes back, and `T'` is what it leaves with one `10` in
front (the piece `g` puts another `10` in front of that). -/
def J (T T' : Tape) : Prop :=
  ∃ T1, Exc [false, false, true, true] .A .D [false, false, true, false] T T1 ∧ T' = P 1 T1

theorem r2' (n : Nat) (X : Tape) : cons true (rep n [false, true, false, true] X) = P (2 * n) (cons true X) := by
  rw [← r4]; exact rep_rotate n [true] [false, true, false, true] [true, false, true, false] rfl X

/-- A block with an odd count that ends in 0: the carry turns there. -/
theorem J_odd (d : Nat) (R : Tape) :
    J (P (2 * d + 1) (cons false R)) (P (2 * d + 1) (cons true (P 1 R))) := by
  have e : P (2 * d + 1) (cons false R) = rep d [true, false, true, false] (cons true (cons false (cons false R))) := by
    rw [r4, ← F2]; rfl
  refine ⟨P (2 * d) (cons true (P 1 R)), ⟨12 * d + 12 + 1, fun L => ?_⟩, by rw [F2, Nat.add_comm]⟩
  have h := steps_seq trans (odd_run d L R) (show steps 1 _ = some ⟨tail L, cons (L 0) (app [false, false, true, false]
    (cons true (rep d [false, true, false, true] (cons true (cons false R))))), .D⟩ from rfl)
  rw [r2', ← e] at h
  exact h

/-- A block with an even count that ends in 1: the carry goes on into the next block. -/
theorem J_even (d : Nat) {R R' : Tape} (h : J R R') :
    J (P (2 * d + 2) (cons true R)) (P (2 * d + 2) (cons false R')) := by
  obtain ⟨R1, ⟨n, hn⟩, rfl⟩ := h
  have e : P (2 * d + 2) (cons true R) = rep (d + 1) [true, false, true, false] (cons true R) := by
    rw [r4, Nat.mul_add]
  have e' : cons true (rep d [false, true, false, true] (cons false (cons false (P 1 R1)))) =
      P (2 * d + 1) (cons false (P 1 R1)) := by
    rw [r2', ← F2]; rfl
  refine ⟨P (2 * d + 1) (cons false (P 1 R1)), ⟨8 * d + 13 + (n + (4 * d + 4 + 1)), fun L => ?_⟩, by
    rw [F2, show 1 + (2 * d + 1) = 2 * d + 2 by omega]⟩
  have a := even_in d L R
  have b := hn (cons false (cons false (cons true (rep d [true, false, false, true] (cons true (cons true L))))))
  have h := steps_seq trans a (steps_seq trans b (steps_seq trans (even_out d L R1)
    (show steps 1 _ = some ⟨tail L, cons (L 0) (app [false, false, true, false] (cons true (rep d
      [false, true, false, true] (cons false (cons false (P 1 R1)))))), .D⟩ from rfl)))
  rw [e', ← e] at h
  exact h

/-! ## Many carries -/

/-- `n` carries in a row, each followed by the `10` of the piece `g`. -/
def Cs : Nat → Tape → Tape → Prop
  | 0, T, T' => T = T'
  | n + 1, T, T' => ∃ U, J T U ∧ Cs n (P 1 U) T'

/-- `n` carries and, for `e = true`, one more `J` without the `10`. -/
def Ops (n : Nat) (e : Bool) (T T' : Tape) : Prop := ∃ U, Cs n T U ∧ (if e then J U T' else U = T')

theorem Cs.add : ∀ {a b : Nat} {T U V : Tape}, Cs a T U → Cs b U V → Cs (a + b) T V
  | 0, b, T, U, V, h1, h2 => by cases h1; simpa using h2
  | a + 1, b, T, U, V, ⟨W, hw, h1⟩, h2 => by
    rw [Nat.add_right_comm]; exact ⟨W, hw, h1.add h2⟩

theorem Cs.one {T U : Tape} (h : J T U) : Cs 1 T (P 1 U) := ⟨U, h, rfl⟩

theorem Cs.snoc : ∀ {n : Nat} {T V : Tape}, Cs (n + 1) T V → ∃ U W, Cs n T U ∧ J U W ∧ V = P 1 W
  | 0, T, V, ⟨U, h, e⟩ => ⟨T, U, rfl, h, e.symm⟩
  | n + 1, T, V, ⟨U, h, hs⟩ => by
    obtain ⟨U', W, h1, h2, h3⟩ := Cs.snoc hs
    exact ⟨U', W, ⟨U, h, h1⟩, h2, h3⟩

/-- The carries of a phase, from `Cs`. -/
theorem Cs.gen : ∀ {n : Nat} {T T' : Tape} {K : Tape → Prop}, Cs n T T' → K T' → Gen n T K
  | 0, _, _, _, h, hK => by cases h; exact hK
  | n + 1, T, T', K, ⟨U, ⟨T1, h1, e⟩, h2⟩, hK => ⟨T1, h1, by
      show Gen n (app [true, false, true, false] T1) K
      rw [show app [true, false, true, false] T1 = P 1 U by rw [e]; rfl]
      exact h2.gen hK⟩

/-! ## The carries of a block, from the carries of the next one

A block `(10)^D s` is *right* when `D` is even and `s = 1`, or `D` odd and `s = 0`.  Every carry flips `s`; only every
second one goes on into the next block, and the ones between put a `10` in front of it.  So `2q` carries of a right
block are `q` carries of the next one. -/

/-- A flip 1 → 0, the carry of the next block, and `10`: the block is odd and ends in 0. -/
theorem even_one (d : Nat) {R R' : Tape} (h : J R R') :
    Cs 1 (P (2 * d + 2) (cons true R)) (P (2 * d + 3) (cons false R')) := by
  have := Cs.one (J_even d h)
  rwa [F2, show 1 + (2 * d + 2) = 2 * d + 3 by omega] at this

/-- A flip 0 → 1 and `10`: the block is even and ends in 1; the next block has gained a `10`. -/
theorem odd_one (d : Nat) (R : Tape) :
    Cs 1 (P (2 * d + 1) (cons false R)) (P (2 * d + 2) (cons true (P 1 R))) := by
  have := Cs.one (J_odd d R)
  rwa [F2, show 1 + (2 * d + 1) = 2 * d + 2 by omega] at this

theorem even_two (d : Nat) {R R' : Tape} (h : J R R') :
    Cs 2 (P (2 * d + 2) (cons true R)) (P (2 * (d + 1) + 2) (cons true (P 1 R'))) :=
  (even_one d h).add (odd_one (d + 1) R')

/-- `2q` carries of an even block are `q` carries of the next block. -/
theorem even_many : ∀ (q d : Nat) {R R' : Tape}, Cs q R R' →
    Cs (2 * q) (P (2 * d + 2) (cons true R)) (P (2 * (d + q) + 2) (cons true R'))
  | 0, _, _, _, h => by cases h; exact rfl
  | q + 1, d, R, R', ⟨U, h, hs⟩ => by
    have := (even_two d h).add (even_many q (d + 1) hs)
    rwa [show 2 + 2 * q = 2 * (q + 1) by omega, show d + 1 + q = d + (q + 1) by omega] at this

/-- The operations of an even block ending in 1 (`t = n + e` flips), from those of the next block. -/
theorem even_ops (n : Nat) (e : Bool) (d : Nat) {R R' : Tape}
    (h : Ops ((n + e.toNat) / 2) ((n + e.toNat) % 2 == 1) R R') :
    Ops n e (P (2 * d + 2) (cons true R))
      (P (2 * d + 2 + n) (cons ((n + e.toNat) % 2 == 0) R')) := by
  obtain ⟨U, h1, h2⟩ := h
  cases e with
  | false =>
    simp only [Bool.toNat_false, Nat.add_zero] at h1 h2 ⊢
    refine ⟨_, ?_, rfl⟩
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm
    · simp only [hm, Nat.zero_ne_one, beq_iff_eq, ↓reduceIte, beq_self_eq_true] at h2 ⊢
      cases h2
      have := even_many (n / 2) d h1
      rwa [show 2 * (n / 2) = n by omega, show 2 * (d + n / 2) + 2 = 2 * d + 2 + n by omega] at this
    · simp only [hm, beq_self_eq_true, ↓reduceIte] at h2
      have := (even_many (n / 2) d h1).add (even_one (d + n / 2) h2)
      rw [show 2 * (n / 2) + 1 = n by omega, show 2 * (d + n / 2) + 3 = 2 * d + 2 + n by omega] at this
      simpa [hm] using this
  | true =>
    simp only [Bool.toNat_true] at h1 h2 ⊢
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm
    · have hm' : (n + 1) % 2 = 1 := by omega
      simp only [hm', beq_self_eq_true, ↓reduceIte] at h2
      rw [show (n + 1) / 2 = n / 2 by omega] at h1
      have a := even_many (n / 2) d h1
      have b := J_even (d + n / 2) h2
      rw [show 2 * (n / 2) = n by omega] at a
      refine ⟨_, a, ?_⟩
      rw [show 2 * (d + n / 2) + 2 = 2 * d + 2 + n by omega] at b ⊢
      simpa [hm'] using b
    · have hm' : (n + 1) % 2 = 0 := by omega
      simp only [hm', Nat.zero_ne_one, beq_iff_eq, ↓reduceIte] at h2
      cases h2
      rw [show (n + 1) / 2 = n / 2 + 1 by omega] at h1
      obtain ⟨V, W, hV, hW, rfl⟩ := h1.snoc
      have a := (even_many (n / 2) d hV).add (even_one (d + n / 2) hW)
      have b := J_odd (d + n / 2 + 1) W
      rw [show 2 * (n / 2) + 1 = n by omega] at a
      rw [show 2 * (d + n / 2 + 1) + 1 = 2 * d + 2 + n by omega] at b
      rw [show 2 * (d + n / 2) + 3 = 2 * d + 2 + n by omega] at a
      refine ⟨_, a, ?_⟩
      simpa [hm'] using b

/-! ## Tails as lists of blocks -/

/-- A block `(10)^D s`. -/
abbrev Blk := Nat × Bool

/-- The blocks in front of the tape `b`. -/
def bt (b : Tape) : List Blk → Tape
  | [] => b
  | (D, s) :: l => P D (cons s (bt b l))

/-- `n` more copies of `10` in front (of blocks that stand in front of blank tape). -/
def inc (n : Nat) : List Blk → List Blk
  | [] => [(n, false)]
  | (D, s) :: l => (n + D, s) :: l

theorem bt_inc (n : Nat) (l : List Blk) : bt blank (inc n l) = P n (bt blank l) := by
  cases l with
  | nil => show P n (cons false blank) = P n blank; rw [cons_false_blank]
  | cons x l => exact (F2 _ _ _).symm

/-- The first `m` blocks as runs, and the other blocks. -/
def runs : Nat → List Blk → TM.SX.SSide × List Blk
  | 0, l => ([], l)
  | m + 1, [] => let r := runs m []; (([false], TM.SX.Lin.k 1) :: r.1, r.2)
  | m + 1, (D, s) :: l =>
    let r := runs m l
    ((if D % 2 = 0 then [([true, false, true, false], TM.SX.Lin.k (D / 2))]
      else [([true], TM.SX.Lin.k 1), ([false], TM.SX.Lin.k 1), ([true, false, true, false], TM.SX.Lin.k (D / 2))])
      ++ ([s], TM.SX.Lin.k 1) :: r.1, r.2)

/-- The counts of the simulator are constants here. -/
def env0 : Nat → Int := fun _ => 0

open TM.SX in
theorem runs_spec : ∀ (m : Nat) (l : List Blk), den env0 (bt blank (runs m l).2) (runs m l).1 = bt blank l
  | 0, l => rfl
  | m + 1, [] => by
    have ih := runs_spec m []
    simp only [runs, SX.den_cons, Lin.cnt_k, ih, rep_one]
    exact cons_false_blank
  | m + 1, (D, s) :: l => by
    have ih := runs_spec m l
    unfold runs
    simp only
    split
    · rename_i h
      simp only [List.cons_append, List.nil_append, SX.den_cons, Lin.cnt_k, ih, r4, rep_one, app_cons, app_nil,
        show 2 * (D / 2) = D by omega]
      rfl
    · rename_i h
      simp only [List.cons_append, List.nil_append, SX.den_cons, Lin.cnt_k, ih, r4, rep_one, app_cons, app_nil, F1, F2,
        show 1 + 2 * (D / 2) = D by omega]
      rfl

/-- Read cells into blocks: `D` copies of `10` and, with `p`, a 1 stand in front.  Returns the new blocks and what is
still in front. -/
def readCells : List Bool → Nat → Bool → List Blk × Nat × Bool
  | [], D, p => ([], D, p)
  | true :: w, D, true => let r := readCells w 0 true; ((D, true) :: r.1, r.2)
  | false :: w, D, true => readCells w (D + 1) false
  | true :: w, D, false => readCells w D true
  | false :: w, D, false => let r := readCells w 0 false; ((D, false) :: r.1, r.2)

/-- `D` copies of `10` and, with `p`, a 1 in front of `T`. -/
def lead (D : Nat) (p : Bool) (T : Tape) : Tape := P D (if p then cons true T else T)

theorem bt_app (b : Tape) : ∀ (l l' : List Blk), bt b (l ++ l') = bt (bt b l') l
  | [], _ => rfl
  | (D, s) :: l, l' => by simp only [List.cons_append, bt, bt_app b l l']

theorem readCells_spec : ∀ (w : List Bool) (D : Nat) (p : Bool) (T : Tape),
    lead D p (app w T) = bt (lead (readCells w D p).2.1 (readCells w D p).2.2 T) (readCells w D p).1
  | [], _, _, _ => rfl
  | true :: w, D, true, T => by
    have := readCells_spec w 0 true T
    simp only [readCells, bt, ← this]; rfl
  | false :: w, D, true, T => by
    have := readCells_spec w (D + 1) false T
    simp only [readCells, ← this]
    show P D (P 1 (app w T)) = P (D + 1) (app w T)
    rw [F2]
  | true :: w, D, false, T => readCells_spec w D true T
  | false :: w, D, false, T => by
    have := readCells_spec w 0 false T
    simp only [readCells, bt, ← this]; rfl

/-- The word `w` `n` times. -/
def reps : Nat → List Bool → List Bool
  | 0, _ => []
  | n + 1, w => w ++ reps n w

theorem app_append (u w : List Bool) (T : Tape) : app (u ++ w) T = app u (app w T) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append, app_cons, ih, app_cons]

theorem app_reps (w : List Bool) (T : Tape) : ∀ n, app (reps n w) T = rep n w T
  | 0 => rfl
  | n + 1 => by rw [reps, app_append, app_reps w T n]; rfl

open TM.SX in
/-- Read runs into blocks, in front of the blocks `l`.  Long runs must be runs of `10` or `01`. -/
def read : SSide → Nat → Bool → List Blk → Option (List Blk)
  | [], D, false, l => some (inc D l)
  | [], D, true, l => some ((D, true) :: l)
  | (w, n) :: s, D, p, l =>
    if w = [!p, p, !p, p] then read s (D + 2 * n.cnt env0) p l
    else if w = [p, !p, p, !p] ∧ n.cnt env0 ≠ 0 then
      let r := readCells [!p, p, !p] (2 * (n.cnt env0 - 1)) p
      match read s r.2.1 r.2.2 l with
      | some l' => some ((D, p) :: (r.1 ++ l'))
      | none => none
    else if n.cnt env0 ≤ 64 then
      let r := readCells (reps (n.cnt env0) w) D p
      match read s r.2.1 r.2.2 l with
      | some l' => some (r.1 ++ l')
      | none => none
    else none

open TM.SX in
theorem read_spec : ∀ (s : SSide) (D : Nat) (p : Bool) (l l' : List Blk), read s D p l = some l' →
    bt blank l' = lead D p (den env0 (bt blank l) s)
  | [], D, false, l, l', h => by
    simp only [read, Option.some.injEq] at h; subst h; exact bt_inc _ _
  | [], D, true, l, l', h => by
    simp only [read, Option.some.injEq] at h; subst h; rfl
  | (w, n) :: s, D, p, l, l', h => by
    unfold read at h
    split at h
    · rename_i hw
      rw [read_spec s _ _ _ _ h, hw]
      cases p with
      | false => show P _ _ = P D (rep _ [true, false, true, false] _); rw [r4, F2]; rfl
      | true =>
        show P _ (cons true _) = P D (cons true (rep _ [false, true, false, true] _))
        rw [r2', F2]
    · split at h
      · rename_i hw
        obtain ⟨hw, hn⟩ := hw
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
        simp only at h
        split at h
        · rename_i hr
          simp only [Option.some.injEq] at h
          subst h
          rw [bt, bt_app, read_spec s _ _ _ _ hr, ← readCells_spec, hw, SX.den_cons, hm]
          cases p with
          | false =>
            show P D (cons false (P (2 * m) (app [true, false, true] _))) = P D (rep (m + 1) [false, true, false, true] _)
            rw [← r4, rep_add m 1, rep_one]
            exact congrArg _ (rep_rotate m [false] [true, false, true, false] [false, true, false, true] rfl _)
          | true =>
            show P D (cons true (P (2 * m) (app [true, false, true, false] _))) =
              P D (cons true (rep (m + 1) [true, false, true, false] _))
            rw [← r4, rep_add m 1, rep_one]
        · cases h
      · split at h
        · simp only at h
          split at h
          · rename_i hr
            simp only [Option.some.injEq] at h
            subst h
            rw [bt_app, read_spec s _ _ _ _ hr, ← readCells_spec, app_reps]
            rfl
          · cases h
        · cases h

/-! ## An excursion on blocks -/

open TM.SX in
/-- An excursion that reads at most the first `m` blocks. -/
def excB (m : Nat) (u : List Bool) (q q' : St) (v : List Bool) (l : List Blk) : Option (List Blk) :=
  let r := runs m l
  match exc trans ws env0 false FUEL u q q' v r.1 with
  | some (s, cs) => if cs.all (fun e => decide (0 ≤ e.ev env0)) then read s 0 false r.2 else none
  | none => none

open TM.SX in
theorem excB_spec {m : Nat} {u : List Bool} {q q' : St} {v : List Bool} {l l' : List Blk}
    (h : excB m u q q' v l = some l') : Exc u q q' v (bt blank l) (bt blank l') := by
  unfold excB at h
  simp only at h
  split at h
  · rename_i s cs he
    split at h
    · rename_i hc
      have hc' : Holds env0 cs := fun e hm => by simpa using List.all_eq_true.1 hc e hm
      obtain ⟨n, hn⟩ := exc_spec trans ws env0 false FUEL u q q' v _ _ _ he env0 hc' (bt blank (runs m l).2)
        (by simp)
      refine ⟨n, fun L => ?_⟩
      have := hn L
      rw [runs_spec] at this
      exact this.trans (by rw [read_spec _ _ _ _ _ h]; rfl)
    · cases h
  · cases h

/-- With 6 blocks, or else with 40. -/
def excT (u : List Bool) (q q' : St) (v : List Bool) (l : List Blk) : Option (List Blk) :=
  match excB 6 u q q' v l with
  | some l' => some l'
  | none => excB 40 u q q' v l

theorem excT_spec {u : List Bool} {q q' : St} {v : List Bool} {l l' : List Blk}
    (h : excT u q q' v l = some l') : Exc u q q' v (bt blank l) (bt blank l') := by
  unfold excT at h
  split at h
  · rename_i h1; simp only [Option.some.injEq] at h; subst h; exact excB_spec h1
  · exact excB_spec h

/-- One carry, run on the blocks. -/
def simJ (l : List Blk) : Option (List Blk) :=
  (excT [false, false, true, true] .A .D [false, false, true, false] l).map (inc 1)

theorem simJ_spec {l l' : List Blk} (h : simJ l = some l') : J (bt blank l) (bt blank l') := by
  unfold simJ at h
  cases e : excT [false, false, true, true] .A .D [false, false, true, false] l with
  | none => rw [e] at h; cases h
  | some x =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨_, excT_spec e, bt_inc _ _⟩

/-! ## The fast carries -/

/-- One carry run on the blocks `y`, after `k` others and before the `m` (and `e`) that `next` makes. -/
def slow (next : Nat → List Blk → Nat × Bool × List Blk) (e : Bool) (k m : Nat) (y : List Blk) :
    Nat × Bool × List Blk :=
  match simJ y with
  | none => (k, false, y)
  | some x =>
    match m with
    | 0 => if e then (k, true, x) else (k, false, y)
    | m + 1 => let r := next m (inc 1 x); (k + 1 + r.1, r.2)

/-- `n` carries and, for `e = true`, one more `J`, on the blocks `l`.  A right block costs one addition, and half of
the operations go on into the next block; at any other block one carry is run on the runs of cells.  Returns
`(_, true, l')` when all is done, and `(k, false, l')` when only `k` carries are done and the next one, started at this
block, does not come back as `J` asks (then the caller runs it from its own block).  `f` is fuel. -/
def go : Nat → Bool → Nat → List Blk → Nat × Bool × List Blk
  | 0, _, _, l => (0, false, l)
  | f + 1, e, n, l =>
    if n = 0 ∧ e = false then (0, true, l)
    else
      match l with
      | (D + 1, s) :: r =>
        if D % 2 = 1 ∧ s = true then
          match go f ((n + e.toNat) % 2 == 1) ((n + e.toNat) / 2) r with
          | (_, true, r') => (n, true, (D + 1 + n, (n + e.toNat) % 2 == 0) :: r')
          | (k, false, r') =>
            if 2 * k ≤ n then slow (go f e) e (2 * k) (n - 2 * k) ((D + 1 + 2 * k, true) :: r') else (0, false, l)
        else if D % 2 = 0 ∧ s = false then
          match n with
          | 0 => (0, true, (D + 1, true) :: inc 1 r)
          | n + 1 => let x := go f e n ((D + 2, true) :: inc 1 r); (1 + x.1, x.2)
        else slow (go f e) e 0 n l
      | _ => slow (go f e) e 0 n l

/-- What a result of `go` means. -/
def Res (n : Nat) (e : Bool) (l : List Blk) (r : Nat × Bool × List Blk) : Prop :=
  if r.2.1 then Ops n e (bt blank l) (bt blank r.2.2) else Cs r.1 (bt blank l) (bt blank r.2.2)

theorem Ops.pre {k n : Nat} {e : Bool} {T U V : Tape} (h : Cs k T U) (h2 : Ops n e U V) : Ops (k + n) e T V := by
  obtain ⟨W, hW, hV⟩ := h2; exact ⟨W, h.add hW, hV⟩

theorem slow_spec {next : Nat → List Blk → Nat × Bool × List Blk} {e : Bool} (hn : ∀ n l, Res n e l (next n l))
    {k m : Nat} {l y : List Blk} (h : Cs k (bt blank l) (bt blank y)) : Res (k + m) e l (slow next e k m y) := by
  unfold slow
  split
  · exact h
  · rename_i x hx
    have hj := simJ_spec hx
    split
    · split
      · rename_i he; exact ⟨_, h, by simpa [he] using hj⟩
      · exact h
    · rename_i m
      have h1 := h.add (Cs.one hj)
      rw [← bt_inc] at h1
      have h2 := hn m (inc 1 x)
      unfold Res at h2 ⊢
      simp only
      split
      · rename_i hr; rw [ite_eq_left hr] at h2
        have := h2.pre h1
        rwa [show k + 1 + m = k + (m + 1) by omega] at this
      · rename_i hr; rw [ite_eq_right hr] at h2; exact h1.add h2

theorem go_spec : ∀ (f : Nat) (e : Bool) (n : Nat) (l : List Blk), Res n e l (go f e n l)
  | 0, _, _, _ => rfl
  | f + 1, e, n, l => by
    have ih := go_spec f
    have hs : Res n e l (slow (go f e) e 0 n l) := by simpa using slow_spec (ih e) (k := 0) (m := n) (l := l) rfl
    unfold go
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, rfl, rfl⟩
    · split
      · rename_i D s r
        split
        · rename_i h
          obtain ⟨hD, rfl⟩ := h
          obtain ⟨d, rfl⟩ : ∃ d, D = 2 * d + 1 := ⟨D / 2, by omega⟩
          have h1 := ih ((n + e.toNat) % 2 == 1) ((n + e.toNat) / 2) r
          split
          · rename_i r' hg
            rw [hg] at h1
            exact even_ops n e d h1
          · rename_i k r' hg
            rw [hg] at h1
            split
            · rename_i hk
              have h2 := even_many k d (R := bt blank r) (R' := bt blank r') h1
              have h3 := slow_spec (ih e) (k := 2 * k) (m := n - 2 * k) (l := (2 * d + 1 + 1, true) :: r)
                (y := (2 * d + 1 + 1 + 2 * k, true) :: r') (by
                  rw [show 2 * (d + k) + 2 = 2 * d + 1 + 1 + 2 * k by omega] at h2; exact h2)
              rwa [show 2 * k + (n - 2 * k) = n by omega] at h3
            · exact rfl
        · split
          · rename_i h
            obtain ⟨hD, rfl⟩ := h
            obtain ⟨d, rfl⟩ : ∃ d, D = 2 * d := ⟨D / 2, by omega⟩
            split
            · rename_i h0
              cases e with
              | false => simp at h0
              | true =>
                refine ⟨_, rfl, ?_⟩
                show J _ (P _ (cons true (bt blank (inc 1 r))))
                rw [bt_inc]; exact J_odd d _
            · rename_i n _
              have h1 : Cs 1 (bt blank ((2 * d + 1, false) :: r)) (bt blank ((2 * d + 2, true) :: inc 1 r)) := by
                show Cs 1 _ (P _ (cons true (bt blank (inc 1 r))))
                rw [bt_inc]; exact odd_one d _
              have h2 := ih e n ((2 * d + 2, true) :: inc 1 r)
              unfold Res at h2 ⊢
              simp only
              split
              · rename_i hr; rw [ite_eq_left hr] at h2
                have := h2.pre h1
                rwa [Nat.add_comm] at this
              · rename_i hr; rw [ite_eq_right hr] at h2; exact h1.add h2
          · exact hs
      · exact hs

/-! ## Phases, with a lower bound for the steps -/

/-- One double increment (`g_run`), with its number of steps. -/
theorem g_count (d b : Nat) {T T1 : Tape} (h : J T T1) :
    ∃ n, 24 * b ≤ n ∧ steps n (S (d + 2) b T) = some (S d (b + 3) (P 1 T1)) := by
  obtain ⟨T2, ⟨n1, e1⟩, rfl⟩ := h
  refine ⟨8 * b + 20 * d + 168 + (n1 + (16 * b + 28 * d + 249)), by omega, ?_⟩
  have h := steps_seq trans (g_s0 b d T) (steps_seq trans (e1 _) (g_s1 b d T2))
  refine (congrArg (steps _) ?_).trans (h.trans (congrArg some ?_))
  · tape_norm
  · tape_norm

theorem Cs.count : ∀ (j d b : Nat) {T T' : Tape}, Cs j T T' →
    ∃ n, 24 * (b * j) + 36 * (j * j) ≤ n + 36 * j ∧ steps n (S (2 * j + d) b T) = some (S d (b + 3 * j) T')
  | 0, d, b, T, T', h => by cases h; exact ⟨0, by omega, by simp⟩
  | j + 1, d, b, T, T', ⟨U, h, hs⟩ => by
    obtain ⟨n, hn, h1⟩ := g_count (2 * j + d) b h
    obtain ⟨m, hm, h2⟩ := Cs.count j d (b + 3) hs
    refine ⟨n + m, ?_, ?_⟩
    · simp only [Nat.mul_add, Nat.add_mul] at hm ⊢; omega
    · rw [show 2 * (j + 1) + d = 2 * j + d + 2 by omega, show b + 3 * (j + 1) = b + 3 + 3 * j by omega]
      exact steps_seq trans h1 h2

/-- A list of excursions (as in `HC`), then the cells `w` in front, on blocks. -/
def ccB : List Sig → List Bool → List Blk → Option (List Blk)
  | [], w, l => read [(w, TM.SX.Lin.k 1)] 0 false l
  | (u, q, q', v) :: es, w, l =>
    match excT u q q' v l with
    | none => none
    | some l1 => ccB es w l1

theorem ccB_spec : ∀ (es : List Sig) (w : List Bool) (l l' : List Blk), ccB es w l = some l' →
    HC es w (bt blank l) (fun T => T = bt blank l')
  | [], w, l, l', h => by
    have := read_spec _ _ _ _ _ h
    show app w (bt blank l) = _
    rw [this]
    simp only [lead, TM.SX.den_cons, TM.SX.Lin.cnt_k, rep_one, TM.SX.den_nil]
    rfl
  | (u, q, q', v) :: es, w, l, l', h => by
    simp only [ccB] at h
    split at h
    · cases h
    · rename_i l1 e; exact ⟨_, excT_spec e, ccB_spec es w l1 l' h⟩

/-- Fuel for `go`. -/
def GF : Nat := 1000000000000

/-- A phase from its countdown `e` on. -/
def rest (e : Nat) (l : List Blk) : Option (List Blk) :=
  match go GF false (e / 2) l with
  | (_, true, l1) => if e % 2 = 0 then ccB Eg we0 l1 else ccB Ee1 we1 l1
  | (_, false, _) => none

/-- A whole phase from `Reset X`. -/
def phase (X : Nat) (l : List Blk) : Option (List Blk) :=
  if X % 2 = 0 then (ccB Ere wre l).bind (rest (X / 2 - 18 + 11))
  else (ccB Ero wro l).bind (rest (X / 2 - 18 + 12))

/-- A lower bound for the steps of a phase. -/
def low (X : Nat) : Nat := let j := (X / 2 - 7) / 2; 36 * (j * j) - 36 * j

theorem rest_spec {e : Nat} {l l' : List Blk} (h : rest e l = some l') :
    ∃ n, 36 * (e / 2 * (e / 2)) ≤ n + 36 * (e / 2) ∧ steps n (S e 1 (bt blank l)) =
      some (Reset (6 * (e / 2) + (if e % 2 = 0 then 22 else 25)) (bt blank l')) := by
  unfold rest at h
  split at h
  · rename_i k l1 hg
    have h1 := go_spec GF false (e / 2) l
    rw [hg] at h1
    obtain ⟨U, hU, h2⟩ := h1
    cases h2
    obtain ⟨n, hn, h3⟩ := Cs.count (e / 2) (e % 2) 1 hU
    rw [show 2 * (e / 2) + e % 2 = e by omega] at h3
    split at h
    · rename_i he
      obtain ⟨T2, rfl, ⟨m, hm⟩⟩ := e0_run (1 + 3 * (e / 2)) _ _ (He0_eq _ _ ▸ ccB_spec _ _ _ _ h)
      rw [he] at h3
      refine ⟨n + (m + 1), by omega, ?_⟩
      have := steps_seq trans h3 hm
      rw [show 2 * (1 + 3 * (e / 2)) + 20 = 6 * (e / 2) + 22 by omega] at this
      rw [ite_eq_left he]; exact this
    · rename_i he
      obtain ⟨T2, rfl, ⟨m, hm⟩⟩ := e1_run (1 + 3 * (e / 2)) _ _ (He1_eq _ _ ▸ ccB_spec _ _ _ _ h)
      rw [show e % 2 = 1 by omega] at h3
      refine ⟨n + (m + 1), by omega, ?_⟩
      have := steps_seq trans h3 hm
      rw [show 2 * (1 + 3 * (e / 2)) + 23 = 6 * (e / 2) + 25 by omega] at this
      rw [ite_eq_right he]; exact this
  · cases h

theorem low_le {X e n : Nat} (he : X / 2 - 7 ≤ e) (hn : 36 * (e / 2 * (e / 2)) ≤ n + 36 * (e / 2)) : low X ≤ n := by
  unfold low
  simp only
  have h1 : (X / 2 - 7) / 2 ≤ e / 2 := by omega
  generalize (X / 2 - 7) / 2 = a at *
  generalize e / 2 = b at *
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h1
  simp only [Nat.mul_add, Nat.add_mul] at hn ⊢
  have : c ≤ c * c := Nat.le_mul_self c
  omega

theorem phase_spec {X : Nat} (hX : 36 ≤ X) {l l' : List Blk} (h : phase X l = some l') :
    ∃ n, low X ≤ n ∧ steps n (Reset X (bt blank l)) = some (Reset (f X) (bt blank l')) := by
  unfold phase at h
  split at h
  · rename_i hp
    obtain ⟨l1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, rfl, ⟨a, ha⟩⟩ := re_run (X / 2 - 18) _ _ (Hre_eq _ _ ▸ ccB_spec _ _ _ _ h1)
    obtain ⟨n, hn, hb⟩ := rest_spec h2
    refine ⟨a + 1 + n, Nat.le_trans (low_le (by omega) hn) (by omega), ?_⟩
    have := steps_seq trans ha hb
    rw [show 2 * (X / 2 - 18) + 36 = X by omega] at this
    refine this.trans ?_; congr 2; simp only [f, hp, ↓reduceIte]; split <;> omega
  · rename_i hp
    obtain ⟨l1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, rfl, ⟨a, ha⟩⟩ := ro_run (X / 2 - 18) _ _ (Hro_eq _ _ ▸ ccB_spec _ _ _ _ h1)
    obtain ⟨n, hn, hb⟩ := rest_spec h2
    refine ⟨a + 1 + n, Nat.le_trans (low_le (by omega) hn) (by omega), ?_⟩
    have := steps_seq trans ha hb
    rw [show 2 * (X / 2 - 18) + 37 = X by omega] at this
    refine this.trans ?_; congr 2; simp only [f, hp, ↓reduceIte]; split <;> omega

theorem steps_some_of_le {N n : Nat} (h : N ≤ n) {c c' : Config} (hs : steps n c = some c') : ∃ d, steps N c = some d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  exact steps_le trans hs

/-- `k` phases, and then one more that is at least `N` steps long. -/
def far (N : Nat) : Nat → Nat → List Blk → Bool
  | 0, X, l => decide (N ≤ low X) && (phase X l).isSome
  | k + 1, X, l =>
    match phase X l with
    | none => false
    | some l' => far N k (f X) l'

theorem far_spec {N : Nat} : ∀ (k X : Nat) (l : List Blk), 36 ≤ X → far N k X l = true →
    ∃ d, steps N (Reset X (bt blank l)) = some d
  | 0, X, l, hX, h => by
    simp only [far, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h
    obtain ⟨hN, l', hl⟩ := h
    obtain ⟨n, hn, hs⟩ := phase_spec hX hl
    exact steps_some_of_le (Nat.le_trans hN hn) hs
  | k + 1, X, l, hX, h => by
    simp only [far] at h
    split at h
    · cases h
    · rename_i l' hl
      obtain ⟨n, -, hs⟩ := phase_spec hX hl
      obtain ⟨d, hd⟩ := far_spec k (f X) l' (Nat.le_trans hX (le_f X)) h
      exact steps_some_of_le (Nat.le_add_left N n) (steps_seq trans hs hd)

/-! ## The two runs -/

/-- The first tail of this machine, as blocks. -/
def B0own : List Blk := let r := readCells L0own 0 false; r.1 ++ [(r.2.1, r.2.2)]

/-- The first tail of the twin. -/
def B0twin : List Blk := let r := readCells L0twin 0 false; r.1 ++ [(r.2.1, r.2.2)]

theorem B0_eq (w : List Bool) : app w blank =
    bt blank ((readCells w 0 false).1 ++ [((readCells w 0 false).2.1, (readCells w 0 false).2.2)]) := by
  rw [bt_app, show app w blank = lead 0 false (app w blank) from rfl, readCells_spec]
  congr 1
  show P _ _ = P _ (cons _ blank)
  cases (readCells w 0 false).2.2 with
  | false => rw [cons_false_blank]; rfl
  | true => rfl

/-- This machine makes `N` steps from blank tape if `far` says so for some number of phases. -/
theorem far_own {N : Nat} (k : Nat) (h : far N k 40 B0own = true) : ∃ d, steps N init = some d := by
  obtain ⟨d, hd⟩ := far_spec k 40 B0own (by omega) h
  rw [show bt blank B0own = T0own from (B0_eq L0own).symm] at hd
  exact steps_some_of_le (Nat.le_add_left N _) (steps_seq trans reach_own hd)

/-- The same for the twin, which is this table started in D. -/
theorem far_twin {N : Nat} (k : Nat) (h : far N k 52 B0twin = true) : ∃ d, steps N (blankCfg .D) = some d := by
  obtain ⟨d, hd⟩ := far_spec k 52 B0twin (by omega) h
  rw [show bt blank B0twin = T0twin from (B0_eq L0twin).symm] at hd
  exact steps_some_of_le (Nat.le_add_left N _) (steps_seq trans reach_twin hd)

/-- The twin on its own table. -/
theorem far_twin' {N : Nat} (k : Nat) (h : far N k 52 B0twin = true) :
    ∃ d, TM.steps H29537.trans N (blankCfg H29537.St.A) = some d := by
  obtain ⟨d, hd⟩ := far_twin k h
  rw [← twin_blank] at hd
  have := (mirror_steps' H29537.is_mirror N (blankCfg H29537.St.A)).symm.trans hd
  obtain ⟨c, hc, -⟩ := Option.map_eq_some_iff.1 this
  exact ⟨c, hc⟩

end H129771.Gray
