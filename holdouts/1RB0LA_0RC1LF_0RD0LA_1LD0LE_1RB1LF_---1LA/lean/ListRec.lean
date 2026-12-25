import Machine

/-!
# The machine as a recursion on the list of block lengths, and the split of its right end

Between two turns the tape is a row of blocks of 1s separated by single 0s, so it is a list of block lengths; the
lists here run from the head leftwards.  `Dc L R` is the tape with the blocks `L`, two 0s, then the head in state D on
`R`.  A turn of the machine at a 0 (`Turn L o`) ends in the same shape three cells further left, with a new list, or
halts.  Two moves on lists describe every turn: `s` (turn after the nearest block grew by one) and `h` (turn with a
block 3 in front).  Each is computed block by block (`ev`): a block changes and hands a short word of moves
(`s`, `h`, or `p k`: add k) to the list further left, and nothing ever comes back.

* `ev_sound`: the block-by-block rule is right for the machine, whatever lies further left.
* `split`: four turns at the right end give the core `K` back, lengthen the lattice of 3s by two, and apply the
  word `Phi = s s s h s h` to the rest of the list, or halt if that word breaks.
* `settled`: from step 16,063 the run has this form, with ten blocks left over.
* `not_halts_of_orbit`, `halts_of_break`: the machine runs forever if `Phi` can be applied to those ten blocks again
  and again, and halts if some application breaks.
* `run_sound`, `rounds_ok`: with the rules for the leftmost block added, the moves are a program on finite lists.
-/

namespace H45336

open TM

/-- `c` reaches `d` in one step or more. -/
def Go (c d : Config) : Prop := ∃ n, 0 < n ∧ steps n c = some d

theorem Go.andThen {a b c : Config} (h : Go a b) (k : Go b c) : Go a c := by
  obtain ⟨n, hn, h⟩ := h; obtain ⟨m, _, k⟩ := k
  exact ⟨n + m, by omega, steps_seq trans h k⟩

theorem Go.halts {a b : Config} (h : Go a b) (k : TM.Halts trans b) : TM.Halts trans a := by
  obtain ⟨n, _, h⟩ := h; obtain ⟨m, c, k, e⟩ := k
  exact ⟨n + m, c, steps_seq trans h k, e⟩

/-- The blocks of a list, nearest first, each followed by a 0, on blank tape. -/
def E : List Nat → Tape
  | [] => blank
  | j :: L => rep j [true] (cons false (E L))

/-- The blocks `L`, two 0s, and D on the first cell of `R`. -/
def Dc (L : List Nat) (R : Tape) : Config := ⟨cons false (cons false (E L)), R, .D⟩

/-- `r` 1s and then `0111`: what a turn leaves on its right. -/
def tl (r : Nat) (R : Tape) : Tape := rep r [true] (cons false (rep 3 [true] R))

/-- A on the last 1 of a block of `k + 1`, the blocks `M` further left. -/
def Ak (r k : Nat) (M : List Nat) (R : Tape) : Config :=
  ⟨rep k [true] (cons false (E M)), cons true (tl r R), .A⟩

/-! ## The machine's moves -/

theorem turn_big (k : Nat) (M : List Nat) (R : Tape) : Go (Dc ((k + 4) :: M) (cons false R)) (Ak 2 k M R) :=
  ⟨6, by omega, rfl⟩

theorem turn_three (k : Nat) (M : List Nat) (R : Tape) :
    Go (Dc (3 :: (k + 1) :: M) (cons false R)) (Ak 3 k M R) := ⟨9, by omega, rfl⟩

theorem turn_two (M : List Nat) (R : Tape) : TM.Halts trans (Dc (2 :: M) (cons false R)) := ⟨5, _, rfl, rfl⟩

/-- A erases a block, and the 0 on its left becomes a 1. -/
theorem erase (k : Nat) (X R : Tape) :
    steps (k + 2) ⟨rep k [true] (cons false X), cons true R, .A⟩ = some ⟨cons true X, rep (k + 1) [false] R, .B⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h1 : steps 1 ⟨rep (k + 1) [true] (cons false X), cons true R, .A⟩
        = some ⟨rep k [true] (cons false X), cons true (cons false R), .A⟩ := rfl
    have h2 := ih (cons false R)
    rw [show cons false R = app [false] R from rfl, rep_app_comm] at h2
    exact steps_congr trans (by omega) (steps_seq trans h1 h2)

theorem erase_go {k n : Nat} {X R : Tape} {d : Config}
    (h : steps n ⟨cons true X, rep (k + 1) [false] R, .B⟩ = some d) :
    Go ⟨rep k [true] (cons false X), cons true R, .A⟩ d :=
  ⟨k + 2 + n, by omega, steps_seq trans (erase k X R) h⟩

/-- The rows a turn can leave: two or three 1s before `0111`. -/
def Tl (r : Nat) : Prop := r = 2 ∨ r = 3

theorem A_one {r : Nat} (hr : Tl r) (j : Nat) (M : List Nat) (R : Tape) :
    Go (Ak r 0 (j :: M) R) (Dc ((j + (1 + r)) :: M) (rep 3 [true] R)) := by
  rcases hr with rfl | rfl
  · exact erase_go (k := 0) (n := 8) (X := E (j :: M)) rfl
  · exact erase_go (k := 0) (n := 11) (X := E (j :: M)) rfl

theorem A_two {r : Nat} (hr : Tl r) (j : Nat) (M : List Nat) (R : Tape) :
    Go (Ak r 1 (j :: M) R) (Dc (r :: (j + 1) :: M) (rep 3 [true] R)) := by
  rcases hr with rfl | rfl
  · exact erase_go (k := 1) (n := 9) (X := E (j :: M)) rfl
  · exact erase_go (k := 1) (n := 12) (X := E (j :: M)) rfl

theorem A_big (r z j : Nat) (M : List Nat) (R : Tape) :
    Go (Ak r (z + 2) (j :: M) R) (Dc ((j + 1) :: M) (cons false (rep z [false] (tl r R)))) :=
  erase_go (k := z + 2) (n := 2) (X := E (j :: M)) rfl

theorem cross_zero {r : Nat} (hr : Tl r) (X : List Nat) (R : Tape) :
    Go (Dc X (rep 3 [true] (tl r R))) (Dc ((3 + r) :: X) (rep 3 [true] R)) := by
  rcases hr with rfl | rfl
  · exact ⟨16, by omega, rfl⟩
  · exact ⟨19, by omega, rfl⟩

theorem cross_one {r : Nat} (hr : Tl r) (X : List Nat) (R : Tape) :
    Go (Dc X (rep 3 [true] (cons false (tl r R)))) (Dc (r :: 3 :: X) (rep 3 [true] R)) := by
  rcases hr with rfl | rfl
  · exact ⟨17, by omega, rfl⟩
  · exact ⟨20, by omega, rfl⟩

theorem cross_three (X : List Nat) (R : Tape) :
    Go (Dc X (rep 3 [true] (cons false R))) (Dc (3 :: X) R) := ⟨10, by omega, rfl⟩

/-! ## Turns and moves -/

/-- From every tape `f R` the machine ends a turn with the list `L'` (`some L'`), or halts (`none`). -/
def Res (f : Tape → Config) : Option (List Nat) → Prop
  | some L => ∀ R, Go (f R) (Dc L (rep 3 [true] R))
  | none => ∀ R, TM.Halts trans (f R)

theorem Res.pre {f g : Tape → Config} {o : Option (List Nat)} (u : Tape → Tape)
    (h : ∀ R, Go (f R) (g (u R))) (k : Res g o) (hu : ∀ L, o = some L → ∀ R, u R = R) : Res f o := by
  cases o with
  | none => intro R; exact (h R).halts (k _)
  | some L => intro R; have := (h R).andThen (k _); rwa [hu L rfl R] at this

/-- The turn of the machine on the list `L`. -/
def Turn (L : List Nat) (o : Option (List Nat)) : Prop := Res (fun R => Dc L (cons false R)) o

/-- Add `k` to the nearest block. -/
def inc (k : Nat) : List Nat → List Nat
  | [] => []
  | j :: L => (j + k) :: L

/-- The moves: a turn with the nearest block one longer, a turn with a 3 in front, and adding `k`. -/
inductive Op where
  | s | h | p (k : Nat)
  deriving DecidableEq, Repr

/-- The move `a` on the nonempty list `L` has the outcome `o`. -/
def Do (a : Op) (L : List Nat) (o : Option (List Nat)) : Prop :=
  L ≠ [] ∧ (∀ L', o = some L' → L' ≠ []) ∧
    match a with
    | .s => Turn (inc 1 L) o
    | .h => Turn (3 :: L) o
    | .p k => o = some (inc k L)

/-- A word of moves, first letter first; it halts if one of its moves does. -/
def Wd : List Op → List Nat → Option (List Nat) → Prop
  | [], L, o => o = some L
  | a :: w, L, o => (Do a L none ∧ o = none) ∨ ∃ L', Do a L (some L') ∧ Wd w L' o

theorem Wd.append {v w : List Op} {L : List Nat} {o : Option (List Nat)} (h : Wd (v ++ w) L o) :
    (Wd v L none ∧ o = none) ∨ ∃ L', Wd v L (some L') ∧ Wd w L' o := by
  induction v generalizing L with
  | nil => exact .inr ⟨L, rfl, h⟩
  | cons a v ih =>
    rcases h with ⟨h, e⟩ | ⟨L1, h, k⟩
    · exact .inl ⟨.inl ⟨h, rfl⟩, e⟩
    · rcases ih k with ⟨k, e⟩ | ⟨L2, k, m⟩
      · exact .inl ⟨.inr ⟨L1, h, k⟩, e⟩
      · exact .inr ⟨L2, .inr ⟨L1, h, k⟩, m⟩

theorem Wd.ne {w : List Op} {L L' : List Nat} (h : Wd w L (some L')) (hL : L ≠ []) : L' ≠ [] := by
  induction w generalizing L with
  | nil => cases h; exact hL
  | cons a w ih =>
    rcases h with ⟨_, e⟩ | ⟨L1, h, k⟩
    · cases e
    · exact ih k (h.2.1 _ rfl)

/-! ## The block-by-block rule -/

mutual
/-- The move `a` on the blocks `W` with an unknown nonempty list further left: the word handed on, and the new
blocks.  `none` if the fuel runs out or a block 0 or 1 is met. -/
def ev : Nat → Op → List Nat → Option (List Op × List Nat)
  | 0, _, _ => none
  | _ + 1, a, [] => some ([a], [])
  | _ + 1, .p k, j :: W => some ([], (j + k) :: W)
  | f + 1, .s, 2 :: W => ev f .h W
  | f + 1, .s, (k + 3) :: W => evA f 2 k W
  | f + 1, .h, (k + 1) :: W => evA f 3 k W
  | _ + 1, _, _ => none
/-- A erases a block of `k + 1` with `r` 1s on its right. -/
def evA : Nat → Nat → Nat → List Nat → Option (List Op × List Nat)
  | 0, _, _, _ => none
  | f + 1, r, 0, W => ev f (.p (1 + r)) W
  | f + 1, r, 1, W => (ev f (.p 1) W).map fun x => (x.1, r :: x.2)
  | f + 1, r, z + 2, W =>
    match ev f .s W with
    | none => none
    | some (v, X) => (evL f r z X).map fun y => (v ++ y.1, y.2)
/-- D walks right again over the `z` 0s the block left. -/
def evL : Nat → Nat → Nat → List Nat → Option (List Op × List Nat)
  | 0, _, _, _ => none
  | _ + 1, r, 0, X => some ([], (3 + r) :: X)
  | _ + 1, r, 1, X => some ([], r :: 3 :: X)
  | f + 1, r, z + 2, X =>
    match ev f .h X with
    | none => none
    | some (v, Y) => (evL f r z Y).map fun y => (v ++ y.1, y.2)
end

/-- What the erasing head does, as an outcome. -/
def DoA (r k : Nat) (L : List Nat) (o : Option (List Nat)) : Prop := Res (Ak r k L) o
/-- What the walk back does, as an outcome. -/
def DoL (r z : Nat) (L : List Nat) (o : Option (List Nat)) : Prop :=
  Res (fun R => Dc L (rep 3 [true] (rep z [false] (tl r R)))) o

theorem DoL_zero {r : Nat} (hr : Tl r) (L : List Nat) : DoL r 0 L (some ((3 + r) :: L)) := cross_zero hr L
theorem DoL_one {r : Nat} (hr : Tl r) (L : List Nat) : DoL r 1 L (some (r :: 3 :: L)) := cross_one hr L

theorem DoL_halt {r z : Nat} {L : List Nat} (h : Do .h L none) : DoL r (z + 2) L none :=
  fun _ => (cross_three L _).halts (h.2.2 _)
theorem DoL_step {r z : Nat} {L L' : List Nat} {o : Option (List Nat)} (h : Do .h L (some L'))
    (k : DoL r z L' o) : DoL r (z + 2) L o := by
  have g : ∀ R, Go (Dc L (rep 3 [true] (rep (z + 2) [false] (tl r R))))
      (Dc L' (rep 3 [true] (rep z [false] (tl r R)))) := fun R => (cross_three L _).andThen (h.2.2 _)
  exact Res.pre id g k fun _ _ _ => rfl

theorem DoA_one {r : Nat} (hr : Tl r) {L : List Nat} (hL : L ≠ []) : DoA r 0 L (some (inc (1 + r) L)) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons j M => exact A_one hr j M
theorem DoA_two {r : Nat} (hr : Tl r) {L : List Nat} (hL : L ≠ []) : DoA r 1 L (some (r :: inc 1 L)) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons j M => exact A_two hr j M

theorem A_big' (r z : Nat) {L : List Nat} (hL : L ≠ []) (R : Tape) :
    Go (Ak r (z + 2) L R) (Dc (inc 1 L) (cons false (rep z [false] (tl r R)))) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons j M => exact A_big r z j M R

theorem DoA_halt {r z : Nat} {L : List Nat} (h : Do .s L none) : DoA r (z + 2) L none :=
  fun R => (A_big' r z h.1 R).halts (h.2.2 _)
theorem DoA_step {r z : Nat} {L L' : List Nat} {o : Option (List Nat)} (h : Do .s L (some L'))
    (k : DoL r z L' o) : DoA r (z + 2) L o := by
  have g : ∀ R, Go (Ak r (z + 2) L R) (Dc L' (rep 3 [true] (rep z [false] (tl r R)))) :=
    fun R => (A_big' r z h.1 R).andThen (h.2.2 _)
  exact Res.pre id g k fun _ _ _ => rfl

/-- The outcome with the blocks `W` put in front. -/
def put (W : List Nat) (o : Option (List Nat)) : Option (List Nat) := o.map (W ++ ·)

theorem put_ne {W : List Nat} {w : List Op} {L : List Nat} {o : Option (List Nat)} (hL : L ≠ []) (h : Wd w L o) :
    ∀ L', put W o = some L' → L' ≠ [] := by
  intro L' e
  cases o with
  | none => cases e
  | some X =>
    have := h.ne hL
    simp only [put, Option.map_some, Option.some.injEq] at e
    subst e; simp [this]

theorem Do.s_of {k : Nat} {M : List Nat} {o : Option (List Nat)} (h : DoA 2 k M o)
    (hn : ∀ L', o = some L' → L' ≠ []) : Do .s ((k + 3) :: M) o :=
  ⟨by simp, hn, Res.pre id (fun R => turn_big k M R) h fun _ _ _ => rfl⟩
theorem Do.h_of {k : Nat} {M : List Nat} {o : Option (List Nat)} (h : DoA 3 k M o)
    (hn : ∀ L', o = some L' → L' ≠ []) : Do .h ((k + 1) :: M) o :=
  ⟨by simp, hn, Res.pre id (fun R => turn_three k M R) h fun _ _ _ => rfl⟩
theorem Do.s_two {M : List Nat} {o : Option (List Nat)} (h : Do .h M o) : Do .s (2 :: M) o :=
  ⟨by simp, h.2.1, h.2.2⟩

/-- **The block-by-block rule is right.**  If `a` on `W` hands on the word `w` and leaves `W'`, then on `W ++ L` it
has the outcome of `w` on `L`, with `W'` in front. -/
theorem ev_sound_all (f : Nat) :
    (∀ a W w W', ev f a W = some (w, W') → ∀ L o, L ≠ [] → Wd w L o → Do a (W ++ L) (put W' o)) ∧
    (∀ r k W w W', Tl r → evA f r k W = some (w, W') → ∀ L o, L ≠ [] → Wd w L o → DoA r k (W ++ L) (put W' o)) ∧
    (∀ r z W w W', Tl r → evL f r z W = some (w, W') → ∀ L o, L ≠ [] → Wd w L o → DoL r z (W ++ L) (put W' o)) := by
  induction f with
  | zero => exact ⟨fun _ _ _ _ h => by simp [ev] at h, fun _ _ _ _ _ _ h => by simp [evA] at h,
      fun _ _ _ _ _ _ h => by simp [evL] at h⟩
  | succ f ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro a W w W' h L o hL hw
      have hn := put_ne (W := W') hL hw
      cases W with
      | nil =>
        simp only [ev, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have e : put [] o = o := by cases o <;> rfl
        rw [e]
        rcases hw with ⟨h, rfl⟩ | ⟨L1, h, k⟩
        · exact h
        · cases k; exact h
      | cons j W =>
        cases a with
        | p k =>
          simp only [ev, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          cases hw
          exact ⟨by simp, hn, rfl⟩
        | s =>
          match j, h with
          | 0, h => simp [ev] at h
          | 1, h => simp [ev] at h
          | 2, h => simp only [ev] at h; exact Do.s_two (i1 _ _ _ _ h L o hL hw)
          | k + 3, h => simp only [ev] at h; exact Do.s_of (i2 _ _ _ _ _ (.inl rfl) h L o hL hw) hn
        | h =>
          match j, h with
          | 0, h => simp [ev] at h
          | k + 1, h => simp only [ev] at h; exact Do.h_of (i2 _ _ _ _ _ (.inr rfl) h L o hL hw) hn
    · intro r k W w W' hr h L o hL hw
      have hne : W ++ L ≠ [] := by simp [hL]
      match k, h with
      | 0, h =>
        simp only [evA] at h
        have := (i1 _ _ _ _ h L o hL hw).2.2
        simp only at this
        rw [this]; exact DoA_one hr hne
      | 1, h =>
        simp only [evA, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨v, X⟩, h1, rfl, rfl⟩ := h
        have := (i1 _ _ _ _ h1 L o hL hw).2.2
        simp only at this
        cases o with
        | none => cases this
        | some Y =>
          simp only [put, Option.map_some, Option.some.injEq] at this ⊢
          rw [List.cons_append, this]; exact DoA_two hr hne
      | z + 2, h =>
        simp only [evA] at h
        split at h
        · cases h
        · rename_i v X hv
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨⟨v', Y⟩, h0, rfl, rfl⟩ := h
          rcases hw.append with ⟨h1, rfl⟩ | ⟨L1, h1, h2⟩
          · exact DoA_halt (i1 _ _ _ _ hv L none hL h1)
          · exact DoA_step (i1 _ _ _ _ hv L _ hL h1) (i3 _ _ _ _ _ hr h0 L1 o (h1.ne hL) h2)
    · intro r z W w W' hr h L o hL hw
      match z, h with
      | 0, h =>
        simp only [evL, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases hw; exact DoL_zero hr _
      | 1, h =>
        simp only [evL, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases hw; exact DoL_one hr _
      | z + 2, h =>
        simp only [evL] at h
        split at h
        · cases h
        · rename_i v X hv
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨⟨v', Y⟩, h0, rfl, rfl⟩ := h
          rcases hw.append with ⟨h1, rfl⟩ | ⟨L1, h1, h2⟩
          · exact DoL_halt (i1 _ _ _ _ hv L none hL h1)
          · exact DoL_step (i1 _ _ _ _ hv L _ hL h1) (i3 _ _ _ _ _ hr h0 L1 o (h1.ne hL) h2)

theorem ev_sound {f : Nat} {a : Op} {W W' : List Nat} {w : List Op} (h : ev f a W = some (w, W'))
    {L : List Nat} {o : Option (List Nat)} (hL : L ≠ []) (hw : Wd w L o) : Do a (W ++ L) (put W' o) :=
  (ev_sound_all f).1 _ _ _ _ h L o hL hw

/-! ## The split at the right end -/

/-- The word that four turns hand to the list left of the core. -/
def Phi : List Op := [.s, .s, .s, .h, .s, .h]

/-- The core at the right end, nearest block first. -/
def K : List Nat := [6, 9, 3, 4, 2, 3, 2, 3, 3, 2, 3, 6, 4, 7, 5, 6]

/-- The tape with the head arriving at blank cells on the right: a 3, then the blocks `M`. -/
def Right (M : List Nat) : Config := Dc (3 :: M) blank

theorem Right.turn {M M' : List Nat} (h : Do .h M (some M')) : Go (Right M) (Right M') := by
  have h1 := h.2.2 blank
  have h2 := cross_three M' blank
  simp only [cons_false_blank] at h1 h2
  exact h1.andThen h2

theorem Right.halts {M : List Nat} (h : Do .h M none) : TM.Halts trans (Right M) := by
  have h1 := h.2.2 blank
  simp only [cons_false_blank] at h1
  exact h1

/-- The four lists the core runs through; only the first turn hands anything on. -/
theorem core_turns : ∃ K1 K2 K3, ev 60 .h K = some (Phi, K1) ∧ ev 60 .h K1 = some ([], K2) ∧
    ev 60 .h K2 = some ([], K3) ∧ ev 60 .h K3 = some ([], K ++ [3, 3]) :=
  ⟨[3, 3, 6, 3, 3, 6, 6, 6, 3, 3, 4, 7, 5, 6, 3, 3], [6, 9, 3, 3, 6, 6, 6, 3, 3, 4, 7, 5, 6, 3, 3],
    [3, 3, 6, 3, 4, 2, 3, 2, 3, 3, 2, 3, 6, 4, 7, 5, 6, 3, 3],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Four turns: the core comes back, two 3s are added on its left, and the rest `L` goes through `Phi`. -/
theorem split_core {L L' : List Nat} (hL : L ≠ []) (h : Wd Phi L (some L')) :
    Go (Right (K ++ L)) (Right (K ++ ([3, 3] ++ L'))) := by
  obtain ⟨K1, K2, K3, h1, h2, h3, h4⟩ := core_turns
  have n := h.ne hL
  have a := (Right.turn (ev_sound h1 hL h)).andThen ((Right.turn (ev_sound h2 n rfl)).andThen
    ((Right.turn (ev_sound h3 n rfl)).andThen (Right.turn (ev_sound h4 n rfl))))
  have e : ∀ X : List Nat, (K ++ [3, 3]) ++ X = K ++ ([3, 3] ++ X) := fun X => List.append_assoc _ _ _
  exact (e L') ▸ a

theorem split_core_halts {L : List Nat} (hL : L ≠ []) (h : Wd Phi L none) : TM.Halts trans (Right (K ++ L)) := by
  obtain ⟨K1, _, _, h1, _⟩ := core_turns
  exact Right.halts (ev_sound h1 hL h)

/-- The lattice: `2 n` blocks of 3 in front of `L`. -/
def threes : Nat → List Nat → List Nat
  | 0, L => L
  | n + 1, L => [3, 3] ++ threes n L

theorem threes_ne {n : Nat} {L : List Nat} (hL : L ≠ []) : threes n L ≠ [] := by
  cases n <;> simp [threes, hL]

/-- Running a word of moves block by block. -/
def evW (f : Nat) : List Op → List Nat → Option (List Op × List Nat)
  | [], W => some ([], W)
  | a :: w, W =>
    match ev f a W with
    | none => none
    | some (v, X) => (evW f w X).map fun y => (v ++ y.1, y.2)

theorem Do.ne {a : Op} {L L' : List Nat} (h : Do a L (some L')) : L' ≠ [] := h.2.1 _ rfl

theorem evW_sound {f : Nat} {u : List Op} {W W' : List Nat} {w : List Op} (h : evW f u W = some (w, W'))
    {L : List Nat} {o : Option (List Nat)} (hL : L ≠ []) (hw : Wd w L o) : Wd u (W ++ L) (put W' o) := by
  induction u generalizing W w L with
  | nil =>
    simp only [evW, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases hw; rfl
  | cons a u ih =>
    simp only [evW] at h
    split at h
    · cases h
    · rename_i v X hv
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨v', Y⟩, h0, rfl, rfl⟩ := h
      rcases hw.append with ⟨h1, rfl⟩ | ⟨L1, h1, h2⟩
      · exact .inl ⟨ev_sound hv hL h1, rfl⟩
      · exact .inr ⟨X ++ L1, ev_sound hv hL h1, ih h0 (h1.ne hL) h2⟩

/-- `Phi` goes through a pair of 3s unchanged and leaves it as it was. -/
theorem lattice_pair : evW 30 Phi [3, 3] = some (Phi, [3, 3]) := by decide +kernel

theorem lattice (n : Nat) {L : List Nat} {o : Option (List Nat)} (hL : L ≠ []) (h : Wd Phi L o) :
    Wd Phi (threes n L) (o.map (threes n)) := by
  induction n with
  | zero => cases o <;> exact h
  | succ n ih =>
    have := evW_sound lattice_pair (threes_ne hL) ih
    cases o <;> exact this

/-- The settled form: `n` pairs of 3s between the core and the left list. -/
def Settled (n : Nat) (L : List Nat) : Config := Right (K ++ threes n L)

theorem threes_comm (n : Nat) (L : List Nat) : [3, 3] ++ threes n L = threes (n + 1) L := rfl

/-- **The split.**  Four turns lengthen the lattice by two 3s and apply `Phi` to the left list. -/
theorem split (n : Nat) {L L' : List Nat} (hL : L ≠ []) (h : Wd Phi L (some L')) :
    Go (Settled n L) (Settled (n + 1) L') := split_core (threes_ne hL) (lattice n hL h)

/-- If `Phi` breaks on the left list, the machine halts. -/
theorem split_halts (n : Nat) {L : List Nat} (hL : L ≠ []) (h : Wd Phi L none) :
    TM.Halts trans (Settled n L) := split_core_halts (threes_ne hL) (lattice n hL h)

/-! ## The run from blank tape -/

/-- The left list when the run settles, nearest block first. -/
def L0 : List Nat := [6, 6, 6, 3, 3, 4, 6, 6, 5, 3]

/-- The blocks as a finite word. -/
def enc : List Nat → List Bool
  | [] => []
  | j :: L => List.replicate j true ++ false :: enc L

theorem E_enc (L : List Nat) : E L = app (enc L) blank := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    have : ∀ (n : Nat) (w : List Bool), app (List.replicate n true ++ w) blank = rep n [true] (app w blank) := by
      intro n w
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, rep, ih]
    simp only [E, enc, this, ih]; rfl

theorem app_false (w : List Bool) : app (w ++ [false]) blank = app w blank := by
  induction w with
  | nil => exact cons_false_blank
  | cons a w ih => simp only [List.cons_append, app_cons, ih]

/-- The run at step 16,063 on the list simulator: D on a new cell at the right. -/
theorem settled_run : (fsteps 16063 (FCfg.blank .A)).map (fun c => (c.l ++ [false], c.r, c.st))
    = some (false :: false :: enc (3 :: (K ++ L0)), [], .D) := by
  decide +kernel

/-- From step 16,063 the run has the settled form. -/
theorem settled : Go init (Settled 0 L0) := by
  refine ⟨16063, by omega, ?_⟩
  obtain ⟨⟨l, r, q⟩, h, e⟩ := Option.map_eq_some_iff.1 settled_run
  simp only [Prod.mk.injEq] at e
  obtain ⟨e, rfl, rfl⟩ := e
  have h2 := blank_reaches trans h
  have e2 : Settled 0 L0 = FCfg.toCfg ⟨l, [], .D⟩ := by
    simp only [Settled, Right, Dc, FCfg.toCfg, threes, E_enc, ← app_false l, e]; rfl
  rw [e2]; exact h2

theorem Go.steps_ge {c : Nat → Config} (h : ∀ k, Go (c k) (c (k + 1))) (k : Nat) :
    ∃ n, k ≤ n ∧ steps n (c 0) = some (c k) := by
  induction k with
  | zero => exact ⟨0, by omega, rfl⟩
  | succ k ih =>
    obtain ⟨n, hn, e⟩ := ih; obtain ⟨m, hm, e'⟩ := h k
    exact ⟨n + m, by omega, steps_seq trans e e'⟩

/-- **If `Phi` can be applied to the ten blocks for ever, the machine never halts.** -/
theorem not_halts_of_orbit (l : Nat → List Nat) (h0 : l 0 = L0) (h : ∀ k, Wd Phi (l k) (some (l (k + 1)))) :
    ¬ HaltsFromBlank := by
  have hn : ∀ k, l k ≠ [] := by
    intro k
    induction k with
    | zero => rw [h0]; decide
    | succ k ih => exact (h k).ne ih
  have g := Go.steps_ge (c := fun k => Settled k (l k)) fun k => split k (hn k) (h k)
  obtain ⟨n0, _, e0⟩ := settled
  apply not_halts_of_forall
  refine forall_of_unbounded trans (fun m => ∃ k n, m = n0 + n ∧ steps n (Settled 0 (l 0)) = some (Settled k (l k)))
    ?_ ?_
  · intro m
    obtain ⟨n, hn, e⟩ := g m
    exact ⟨n0 + n, by omega, m, n, rfl, e⟩
  · rintro m ⟨k, n, rfl, e⟩
    rw [h0] at e
    exact ⟨_, steps_seq trans e0 e⟩

/-- **If some application of `Phi` breaks, the machine halts.** -/
theorem halts_of_break (l : Nat → List Nat) (h0 : l 0 = L0) (k : Nat)
    (h : ∀ i, i < k → Wd Phi (l i) (some (l (i + 1)))) (hb : Wd Phi (l k) none) : HaltsFromBlank := by
  have g : ∀ i, i ≤ k → l i ≠ [] ∧ Go init (Settled i (l i)) := by
    intro i
    induction i with
    | zero => intro _; rw [h0]; exact ⟨by decide, settled⟩
    | succ i ih =>
      intro hi
      obtain ⟨n, g⟩ := ih (by omega)
      exact ⟨(h i (by omega)).ne n, g.andThen (split i n (h i (by omega)))⟩
  obtain ⟨n, g⟩ := g k (Nat.le_refl k)
  exact g.halts (split_halts k n hb)

/-! ## The moves as a program on finite lists -/

/-- An outcome that is not the empty list. -/
def Ne (o : Option (List Nat)) : Prop := ∀ L', o = some L' → L' ≠ []

theorem ne_cons (j : Nat) (L : List Nat) : Ne (some (j :: L)) := by rintro _ ⟨⟩; simp

theorem inc_ne (k : Nat) {L : List Nat} (h : L ≠ []) : Ne (some (inc k L)) := by
  cases L with
  | nil => exact absurd rfl h
  | cons j L => exact ne_cons _ _

theorem Ak_tip (r k : Nat) (R : Tape) :
    Ak r k [] R = ⟨rep k [true] (cons false (cons false (cons false blank))), cons true (tl r R), .A⟩ := by
  simp only [Ak, E, cons_false_blank]

theorem tip_zero {r : Nat} (hr : Tl r) : DoA r 0 [] (some [1 + r]) := by
  intro R
  rw [Ak_tip, cons_false_blank]
  rcases hr with rfl | rfl
  · exact erase_go (k := 0) (n := 8) rfl
  · exact erase_go (k := 0) (n := 11) rfl
theorem tip_one {r : Nat} (hr : Tl r) : DoA r 1 [] (some [r, 1]) := by
  intro R
  rw [Ak_tip, cons_false_blank]
  rcases hr with rfl | rfl
  · exact erase_go (k := 1) (n := 9) rfl
  · exact erase_go (k := 1) (n := 12) rfl
theorem tip_two {r : Nat} (hr : Tl r) : DoA r 2 [] (some [4 + r]) := by
  intro R
  rw [Ak_tip]
  rcases hr with rfl | rfl
  · exact erase_go (k := 2) (n := 24) rfl
  · exact erase_go (k := 2) (n := 27) rfl
theorem tip_three {r : Nat} (hr : Tl r) : DoA r 3 [] (some [r, 4]) := by
  intro R
  rw [Ak_tip]
  rcases hr with rfl | rfl
  · exact erase_go (k := 3) (n := 25) rfl
  · exact erase_go (k := 3) (n := 28) rfl
theorem tip_four (r z : Nat) (R : Tape) : Go (Ak r (z + 4) [] R) (Dc [4] (cons false (rep z [false] (tl r R)))) := by
  rw [Ak_tip]
  exact erase_go (k := z + 4) (n := 18) rfl

theorem s_three : Do .s [3] (some [3]) :=
  Do.s_of (tip_zero (.inl rfl)) (ne_cons _ _)

theorem tip_big {r z : Nat} {o : Option (List Nat)} (h : DoL r z [3] o) : DoA r (z + 4) [] o := by
  have g : ∀ R, Go (Ak r (z + 4) [] R) (Dc [3] (rep 3 [true] (rep z [false] (tl r R)))) :=
    fun R => (tip_four r z R).andThen (s_three.2.2 _)
  exact Res.pre id g h fun _ _ _ => rfl

mutual
/-- The move `a` on a finite list, the leftmost block included: `some (some L)` is the new list, `some none` a halt,
`none` means out of fuel or running left for ever. -/
def run : Nat → Op → List Nat → Option (Option (List Nat))
  | 0, _, _ => none
  | _ + 1, .p k, j :: W => some (some ((j + k) :: W))
  | _ + 1, .s, 1 :: _ => some none
  | f + 1, .s, 2 :: W => run f .h W
  | f + 1, .s, (k + 3) :: W => runA f 2 k W
  | f + 1, .h, (k + 1) :: W => runA f 3 k W
  | _ + 1, _, _ => none
def runA : Nat → Nat → Nat → List Nat → Option (Option (List Nat))
  | 0, _, _, _ => none
  | f + 1, r, k, [] =>
    match k with
    | 0 => some (some [1 + r])
    | 1 => some (some [r, 1])
    | 2 => some (some [4 + r])
    | 3 => some (some [r, 4])
    | z + 4 => runL f r z [3]
  | f + 1, r, k, j :: W =>
    match k with
    | 0 => some (some (inc (1 + r) (j :: W)))
    | 1 => some (some (r :: inc 1 (j :: W)))
    | z + 2 =>
      match run f .s (j :: W) with
      | none => none
      | some none => some none
      | some (some X) => runL f r z X
def runL : Nat → Nat → Nat → List Nat → Option (Option (List Nat))
  | 0, _, _, _ => none
  | _ + 1, r, 0, X => some (some ((3 + r) :: X))
  | _ + 1, r, 1, X => some (some (r :: 3 :: X))
  | f + 1, r, z + 2, X =>
    match run f .h X with
    | none => none
    | some none => some none
    | some (some Y) => runL f r z Y
end

theorem run_sound_all (f : Nat) :
    (∀ a L o, run f a L = some o → Do a L o) ∧
    (∀ r k L o, Tl r → runA f r k L = some o → DoA r k L o ∧ Ne o) ∧
    (∀ r z L o, Tl r → runL f r z L = some o → DoL r z L o ∧ Ne o) := by
  induction f with
  | zero => exact ⟨fun _ _ _ h => by simp [run] at h, fun _ _ _ _ _ h => by simp [runA] at h,
      fun _ _ _ _ _ h => by simp [runL] at h⟩
  | succ f ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro a L o h
      cases L with
      | nil => cases a <;> simp [run] at h
      | cons j W =>
        cases a with
        | p k => simp only [run, Option.some.injEq] at h; subst h; exact ⟨by simp, ne_cons _ _, rfl⟩
        | s =>
          match j, h with
          | 0, h => simp [run] at h
          | 1, h =>
            simp only [run, Option.some.injEq] at h; subst h
            exact ⟨by simp, by simp, fun R => turn_two W R⟩
          | 2, h => simp only [run] at h; exact Do.s_two (i1 _ _ _ h)
          | k + 3, h => simp only [run] at h; have := i2 _ _ _ _ (.inl rfl) h; exact Do.s_of this.1 this.2
        | h =>
          match j, h with
          | 0, h => simp [run] at h
          | k + 1, h => simp only [run] at h; have := i2 _ _ _ _ (.inr rfl) h; exact Do.h_of this.1 this.2
    · intro r k L o hr h
      cases L with
      | nil =>
        rcases k with _ | _ | _ | _ | z <;> simp only [runA, Option.some.injEq] at h
        · subst h; exact ⟨tip_zero hr, ne_cons _ _⟩
        · subst h; exact ⟨tip_one hr, ne_cons _ _⟩
        · subst h; exact ⟨tip_two hr, ne_cons _ _⟩
        · subst h; exact ⟨tip_three hr, ne_cons _ _⟩
        · have := i3 _ _ _ _ hr h; exact ⟨tip_big this.1, this.2⟩
      | cons j W =>
        have hne : j :: W ≠ [] := List.cons_ne_nil _ _
        rcases k with _ | _ | z <;> simp only [runA, Option.some.injEq] at h
        · subst h; exact ⟨DoA_one hr hne, inc_ne _ hne⟩
        · subst h; exact ⟨DoA_two hr hne, ne_cons _ _⟩
        · split at h
          · cases h
          · rename_i hv; cases h; exact ⟨DoA_halt (i1 _ _ _ hv), by simp [Ne]⟩
          · rename_i X hv
            have := i3 _ _ _ _ hr h
            exact ⟨DoA_step (i1 _ _ _ hv) this.1, this.2⟩
    · intro r z L o hr h
      match z, h with
      | 0, h => simp only [runL, Option.some.injEq] at h; subst h; exact ⟨DoL_zero hr _, ne_cons _ _⟩
      | 1, h => simp only [runL, Option.some.injEq] at h; subst h; exact ⟨DoL_one hr _, ne_cons _ _⟩
      | z + 2, h =>
        simp only [runL] at h
        split at h
        · cases h
        · rename_i hv; cases h; exact ⟨DoL_halt (i1 _ _ _ hv), by simp [Ne]⟩
        · rename_i X hv
          have := i3 _ _ _ _ hr h
          exact ⟨DoL_step (i1 _ _ _ hv) this.1, this.2⟩

/-- **The program is right**: what `run` computes is what the machine does. -/
theorem run_sound {f : Nat} {a : Op} {L : List Nat} {o : Option (List Nat)} (h : run f a L = some o) : Do a L o :=
  (run_sound_all f).1 _ _ _ h

/-- A word of moves on a finite list; `none` unless all of them succeed. -/
def runW (f : Nat) : List Op → List Nat → Option (List Nat)
  | [], L => some L
  | a :: w, L =>
    match run f a L with
    | some (some L') => runW f w L'
    | _ => none

theorem runW_sound {f : Nat} {w : List Op} {L L' : List Nat} (h : runW f w L = some L') : Wd w L (some L') := by
  induction w generalizing L with
  | nil => simp only [runW, Option.some.injEq] at h; subst h; rfl
  | cons a w ih =>
    simp only [runW] at h
    split at h
    · rename_i L1 hv; exact .inr ⟨L1, run_sound hv, ih h⟩
    · cases h

/-- `n` rounds of `Phi`. -/
def rounds (f : Nat) : Nat → List Nat → Option (List Nat)
  | 0, L => some L
  | n + 1, L =>
    match runW f Phi L with
    | some L' => rounds f n L'
    | none => none

theorem rounds_reach {f n m : Nat} {L L' : List Nat} (hL : L ≠ []) (h : rounds f n L = some L')
    (g : Go init (Settled m L)) : Go init (Settled (m + n) L') := by
  induction n generalizing m L with
  | zero => simp only [rounds, Option.some.injEq] at h; subst h; exact g
  | succ n ih =>
    simp only [rounds] at h
    split at h
    · rename_i L1 hv
      have hw := runW_sound hv
      have := ih (hw.ne hL) h (g.andThen (split m hL hw))
      rwa [show m + (n + 1) = m + 1 + n by omega]
    · cases h

/-- The first 100 rounds succeed, checked by Lean's kernel. -/
theorem rounds_ok : ∃ L, Go init (Settled 100 L) := by
  have h : (rounds 400 100 L0).isSome := by decide +kernel
  obtain ⟨L, h⟩ := Option.isSome_iff_exists.1 h
  exact ⟨L, by have := rounds_reach (by decide) h settled; rwa [Nat.zero_add] at this⟩

/-- The first 2,000 rounds succeed, by compiled evaluation (`native_decide`). -/
theorem rounds_ok_native : ∃ L, Go init (Settled 2000 L) := by
  have h : (rounds 20000 2000 L0).isSome := by native_decide
  obtain ⟨L, h⟩ := Option.isSome_iff_exists.1 h
  exact ⟨L, by have := rounds_reach (by decide) h settled; rwa [Nat.zero_add] at this⟩

/-! ## The left list as a medium with travelling moves

A block 5, a block 6 and a pair 2, 3 let `s` through, 6 and 2, 3 taking turns; a lone `h` followed by enough `s`
passes each of them and leaves such a block again.  The leftmost block 3 turns each lone `h` into a new block 5. -/

theorem medium_s : ev 30 .s [5] = some ([.s], [5]) ∧ ev 30 .s [6] = some ([.s], [2, 3]) ∧
    ev 30 .s [2, 3] = some ([.s], [6]) := by decide +kernel

theorem medium_h : ev 30 .h [5] = some ([.s, .h], [6]) ∧ evW 30 [.h, .s] [6] = some ([.s, .h], [6]) ∧
    evW 30 [.h, .s, .s] [2, 3] = some ([.s, .h], [5]) := by decide +kernel

theorem left_end : run 30 .s [3] = some (some [3]) ∧ runW 30 [.h, .s] [3] = some [5, 3] := by decide +kernel

end H45336
