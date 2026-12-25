import CycleMap

/-!
# 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---: long gaps inside the word are walls

`CycleMap.lean` treats the word `P` of a cycle start `P 0^K 1 E>0` as a whole.  Here `P` ends in a long gap and an
island, `P = A 0^g 1 1 1`.  While the head is left of the last gap, the tape to its right is

    f (10)^n 00 (10)^m1 00 (10)^m2 00 ... (10)^mk 1        (`Sym` for the front, `right [m1, ..., mk]` for the rest).

The gap `0^g` is filled just like the big one, four zeros per sweep, but three pairs are gained in the front block and one is
lost in the block behind it (`sweep`).  When fewer than four zeros are left, the head works on `A` exactly as if the
front block were the big one (`wrun_trip`).

`Trip r P n P' n' t`: with `r` zeros left right of `P` and `n` pairs in the front block, the head comes out in state D with
`P'` to its left and `n'` pairs, and `t` pairs of the next block used up.

* `wrun_trip`: one finite symbolic run gives a trip for every larger `n`.
* `trip_start`: a trip is a cycle of the machine.
* `gap_trip`: a trip for `A` gives a trip for `A 0^g 1 1 1` when `r` is 1 or 3, so for any number of gaps, one after another.
* `stay0`, `stay2`: when `r` is 0 or 2, the head turns inside the gap and `A` is not touched.

`gap_law` puts the first three together.  Kernel only.
-/

namespace H70977

open TM

/-- Some number of steps leads from `c` to `c'`. -/
def Reach (c c' : Config) : Prop := ∃ m, steps m c = some c'

theorem Reach.trans {a b c : Config} (h : Reach a b) (h' : Reach b c) : Reach a c := by
  obtain ⟨m, h⟩ := h
  obtain ⟨m', h'⟩ := h'
  exact ⟨m + m', steps_seq H70977.trans h h'⟩

/-- `00 (10)^m1 00 (10)^m2 ... 1`, blank to the right. -/
def right : List Nat → Tape
  | [] => cons true blank
  | m :: bs => cons false (cons false (rep m [true, false] (right bs)))

/-- `l q> f (10)^a Y`. -/
def Sym.on (s : Sym) (Y : Tape) : Config := ⟨app s.l blank, app s.f (rep s.a [true, false] Y), s.q⟩

/-! ### The symbolic run of the front block -/

/-- One step, except where state C meets the pairs. -/
theorem sstep_on {s s' : Sym} (h : sstep s = .run s') (hC : ¬(s.f = [] ∧ s.q = .C)) (Y : Tape) :
    Reach (s.on Y) (s'.on Y) := by
  obtain ⟨l, f, a, q⟩ := s
  have key : ∀ (x : Bool) (f : List Bool) (a : Nat) (q : St), tick l x f a q = .run s' →
      steps 1 (Sym.on ⟨l, x :: f, a, q⟩ Y) = some (s'.on Y) := by
    intro x f a q h
    have e := app_headD l
    cases q <;> cases x <;> cases h <;>
      first
        | rfl
        | (show steps 1 ⟨app l blank, _, _⟩ = _
           rw [e]; rfl)
  cases f with
  | cons x f => exact ⟨1, key x f a q h⟩
  | nil =>
    cases q with
    | D => cases h
    | C => exact absurd ⟨rfl, rfl⟩ hC
    | _ => cases a with
      | zero => cases h
      | succ a =>
        first
          | exact ⟨1, key true [false] a .A h⟩
          | exact ⟨1, key true [false] a .B h⟩
          | exact ⟨1, key true [false] a .E h⟩
          | exact ⟨1, key true [false] a .F h⟩

/-- State C runs over the front block and comes back; the front block gains a pair, the next one loses one. -/
def Sym.turn (s : Sym) : Sym := ⟨s.l.tail, [s.l.headD false], s.a + 1, .A⟩

/-- State C runs to the right over pairs. -/
theorem c_right (a : Nat) (L R : Tape) :
    steps (a * 2) ⟨L, rep a [true, false] R, .C⟩ = some ⟨rep a [true, false] L, R, .C⟩ :=
  cross_r H70977.trans (u := []) (fun _ _ => rfl) a L R

theorem turn_on (l : List Bool) (a : Nat) (Y : Tape) :
    Reach (Sym.on ⟨l, [], a, .C⟩ (cons false (cons false (cons true (cons false Y)))))
      ((Sym.turn ⟨l, [], a, .C⟩).on (cons false (cons false Y))) := by
  have h1 := c_right a (app l blank) (cons false (cons false (cons true (cons false Y))))
  have h2 : steps 3 ⟨rep a [true, false] (app l blank), cons false (cons false (cons true (cons false Y))), .C⟩ =
      some ⟨cons false (rep a [true, false] (app l blank)), app [true] (cons false (cons false Y)), .A⟩ := rfl
  have e : cons false (rep a [true, false] (app l blank)) = rep a [false, true] (cons false (app l blank)) :=
    rep_rotate a [false] [true, false] [false, true] rfl (app l blank)
  have c : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .A⟩ =
      some ⟨L, app [true] (app [true, false] R), .A⟩ := fun _ _ => rfl
  have h3 := cross_l H70977.trans c a (cons false (app l blank)) (cons false (cons false Y))
  have h4 : steps 2 ⟨cons false (app l blank), app [true] (rep a [true, false] (cons false (cons false Y))), .A⟩ =
      some ⟨tail (app l blank), cons (app l blank 0) (rep (a + 1) [true, false] (cons false (cons false Y))), .A⟩ := rfl
  rw [e] at h2
  have h := steps_seq H70977.trans h1 (steps_seq H70977.trans h2 (steps_seq H70977.trans h3 h4))
  have e0 := app_headD l
  refine ⟨_, h.trans ?_⟩
  rw [e0]; rfl

theorem turn_main (l : List Bool) (a : Nat) :
    Reach (Sym.on ⟨l, [], a, .C⟩ (right [])) ((Sym.turn ⟨l, [], a + 1, .C⟩).on (right [])) := by
  have h1 := H70977.turn l a
  have h2 : steps 2 (Sym.cfg ⟨false :: l, [true], a + 1, .A⟩) =
      some ⟨tail (app l blank), cons (app l blank 0) (rep (a + 2) [true, false] (right [])), .A⟩ := rfl
  have e0 := app_headD l
  refine ⟨_, (steps_seq H70977.trans h1 h2).trans ?_⟩
  rw [e0]; rfl

/-- The symbolic run until state D meets the pairs: the word on the left, the pairs, and the number of turns. -/
def wrun : Nat → Sym → Option (List Bool × Nat × Nat)
  | 0, _ => none
  | N + 1, s =>
    if s.f = [] ∧ s.q = .C then (wrun N s.turn).map fun x => (x.1, x.2.1, x.2.2 + 1)
    else
      match sstep s with
      | .run s' => wrun N s'
      | .done l a => some (l, a, 0)
      | _ => none

/-- What `wrun` finds holds with any number `j` of further pairs, in front of another block or of the right end. -/
theorem wrun_reach {N : Nat} {s : Sym} {l : List Bool} {a t : Nat} (h : wrun N s = some (l, a, t)) (j : Nat) :
    (∀ m bs, Reach ((s.add j).on (right ((m + t) :: bs))) (Sym.on ⟨l, [], a + j, .D⟩ (right (m :: bs)))) ∧
    Reach ((s.add j).on (right [])) (Sym.on ⟨l, [], a + t + j, .D⟩ (right [])) := by
  induction N generalizing s t j with
  | zero => cases h
  | succ N ih =>
    unfold wrun at h
    split at h
    · rename_i hC
      obtain ⟨l0, f0, a0, q0⟩ := s
      obtain ⟨rfl, rfl⟩ : f0 = [] ∧ q0 = .C := hC
      cases e : wrun N (Sym.turn ⟨l0, [], a0, .C⟩) with
      | none => rw [e] at h; cases h
      | some x =>
        obtain ⟨l1, a1, t1⟩ := x
        rw [e] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have es : ∀ i, (Sym.turn ⟨l0, [], a0, .C⟩).add i = Sym.turn ⟨l0, [], a0 + i, .C⟩ := by
          intro i
          show Sym.mk _ _ (a0 + 1 + i) _ = Sym.mk _ _ (a0 + i + 1) _
          rw [show a0 + 1 + i = a0 + i + 1 by omega]; rfl
        constructor
        · intro m bs
          have h2 := (ih e j).1 m bs
          rw [es] at h2
          exact (turn_on l0 (a0 + j) (rep (m + t1) [true, false] (right bs))).trans h2
        · have h2 := (ih e (j + 1)).2
          rw [es, show a1 + t1 + (j + 1) = a1 + (t1 + 1) + j by omega] at h2
          exact (turn_main l0 (a0 + j)).trans h2
    · rename_i hC
      have hne : sstep s ≠ .stuck := by intro e; rw [e] at h; cases h
      have ha := sstep_add s j hne
      cases e : sstep s with
      | run s' =>
        rw [e] at h ha
        have h1 := fun Y => sstep_on ha (show ¬((s.add j).f = [] ∧ (s.add j).q = .C) from hC) Y
        have h2 := ih h j
        exact ⟨fun m bs => (h1 _).trans (h2.1 m bs), (h1 _).trans h2.2⟩
      | done l1 a1 =>
        rw [e] at h
        cases h
        rw [sstep_done e]
        exact ⟨fun m bs => ⟨0, rfl⟩, ⟨0, rfl⟩⟩
      | halt => rw [e] at h; cases h
      | stuck => exact absurd e hne

/-! ### Trips -/

/-- The head goes into `P 0^r 1 0 1 1 1 0` with `n` pairs behind it and comes out in state D: `P'`, `n'` pairs, and
`t` pairs of the next block used up.  At the right end there is no next block, and the `t` pairs are gained instead. -/
def Trip (r : Nat) (P : List Bool) (n : Nat) (P' : List Bool) (n' t : Nat) : Prop :=
  (∀ m bs, Reach ((enter r P n).on (right ((m + t) :: bs))) (Sym.on ⟨P', [], n', .D⟩ (right (m :: bs)))) ∧
  Reach ((enter r P n).on (right [])) (Sym.on ⟨P', [], n' + t, .D⟩ (right []))

theorem wrun_trip {N r n n' t : Nat} {P P' : List Bool} (h : wrun N (enter r P n) = some (P', n', t)) (j : Nat) :
    Trip r P (n + j) P' (n' + j) t := by
  have h1 := wrun_reach h j
  rw [show n' + t + j = n' + j + t by omega] at h1
  exact h1

/-- A trip is a cycle. -/
theorem trip_start {r i n' t : Nat} {P P' : List Bool} (h : Trip r P (2 + 4 * i) P' n' t) :
    Reach (start (r + 4 + 4 * i) P) (start (2 * (n' + t) + 2) P') := by
  obtain ⟨m, _, e⟩ := start_enter r i P
  exact Reach.trans ⟨m, e⟩ (h.2.trans ⟨_, conv P' (n' + t)⟩)

/-! ### Filling a gap inside the word -/

theorem enter_on (r : Nat) (P : List Bool) (n : Nat) (Y : Tape) :
    (enter r P n).on Y = ⟨app [false, true, true, true, false, true] (rep r [false] (app P blank)),
      cons true (rep n [true, false] Y), .A⟩ := by
  show Cfg.mk (app [false, true, true, true, false, true] (app (List.replicate r false ++ P) blank)) _ _ = _
  rw [app_replicate]; rfl

/-- One sweep in a gap inside the word: three pairs more in front, one less behind. -/
theorem sweep (z n m : Nat) (A : List Bool) (bs : List Nat) :
    Reach ((enter (z + 4) A n).on (right ((m + 1) :: bs))) ((enter z A (n + 3)).on (right (m :: bs))) := by
  rw [enter_on, enter_on]
  let L := rep z [false] (app A blank)
  have h1 : steps 35 ⟨app [false, true, true, true, false, true] (rep (z + 4) [false] (app A blank)),
      cons true (rep n [true, false] (right ((m + 1) :: bs))), .A⟩ =
      some ⟨app [true, false, true, false, true, false, true, true, true, false, true] L,
        rep n [true, false] (right ((m + 1) :: bs)), .C⟩ := rfl
  have h2 := c_right n (app [true, false, true, false, true, false, true, true, true, false, true] L) (right ((m + 1) :: bs))
  have h3 : steps 3 ⟨rep n [true, false] (app [true, false, true, false, true, false, true, true, true, false, true] L),
      right ((m + 1) :: bs), .C⟩ =
      some ⟨app [false] (rep n [true, false] (app [true, false, true, false, true, false, true, true, true, false, true] L)),
        app [true] (right (m :: bs)), .A⟩ := rfl
  rw [rep_rotate n [false] [true, false] [false, true] rfl] at h3
  have c : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .A⟩ =
      some ⟨L, app [true] (app [true, false] R), .A⟩ := fun _ _ => rfl
  have h4 := cross_l H70977.trans c n
    (app [false] (app [true, false, true, false, true, false, true, true, true, false, true] L)) (right (m :: bs))
  have h5 : steps 6 ⟨app [false] (app [true, false, true, false, true, false, true, true, true, false, true] L),
      app [true] (rep n [true, false] (right (m :: bs))), .A⟩ =
      some ⟨app [false, true, true, true, false, true] L, cons true (rep (n + 3) [true, false] (right (m :: bs))), .A⟩ := rfl
  exact ⟨_, steps_seq H70977.trans h1 (steps_seq H70977.trans h2 (steps_seq H70977.trans h3 (steps_seq H70977.trans h4 h5)))⟩

/-- `k` sweeps. -/
theorem sweeps (k z n m : Nat) (A : List Bool) (bs : List Nat) :
    Reach ((enter (z + 4 * k) A n).on (right ((m + k) :: bs))) ((enter z A (n + 3 * k)).on (right (m :: bs))) := by
  induction k generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have h1 := sweep (z + 4 * k) n (m + k) A bs
    have h2 := ih (n + 3)
    rw [show n + 3 + 3 * k = n + 3 * (k + 1) by omega] at h2
    exact h1.trans h2

/-- State D turns the front block into zeros and goes on to the next one. -/
theorem next_block (l : List Bool) (p m : Nat) (bs : List Nat) :
    Reach (Sym.on ⟨l, [], p + 1, .D⟩ (right (m :: bs)))
      (Sym.on ⟨false :: true :: true :: true :: (List.replicate (2 * p) false ++ l), [], m, .D⟩ (right bs)) := by
  have c : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .D⟩ = some ⟨app [] (app [false, false] L), R, .D⟩ :=
    fun _ _ => rfl
  have h1 := cross_r H70977.trans c (p + 1) (app l blank) (right (m :: bs))
  have h2 : steps 12 ⟨app [] (rep (p + 1) [false, false] (app l blank)), right (m :: bs), .D⟩ =
      some ⟨app [false, true, true, true] (rep p [false, false] (app l blank)), rep m [true, false] (right bs), .D⟩ := rfl
  have e : ∀ a : Nat, rep a [false, false] (app l blank) = rep (2 * a) [false] (app l blank) := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih => rw [rep_succ, ih, show 2 * (a + 1) = (2 * a + 1) + 1 by omega]; rfl
  rw [e p, ← app_replicate] at h2
  exact ⟨_, steps_seq H70977.trans h1 h2⟩

/-! ### Passing the island `1 1 1` -/

/-- The word `A 0^g 1 1 1`, nearest cell first. -/
def gapWord (g : Nat) (A : List Bool) : List Bool := true :: true :: true :: (List.replicate g false ++ A)

theorem gapWord_app (g : Nat) (A : List Bool) :
    app (gapWord g A) blank = app [true, true, true] (rep g [false] (app A blank)) := by
  show app [true, true, true] (app (List.replicate g false ++ A) blank) = _
  rw [app_replicate]

/-- With one zero left, the head passes the island `1 1 1` and starts to fill the gap behind it. -/
theorem island1 (z n : Nat) (A : List Bool) (Y : Tape) :
    Reach ((enter 1 (gapWord (z + 2) A) n).on Y)
      ((enter z A 2).on (cons false (cons false (rep n [true, false] Y)))) := by
  rw [enter_on, enter_on, gapWord_app]
  exact ⟨28, rfl⟩

set_option maxRecDepth 4000 in
/-- The same with three zeros left. -/
theorem island3 (z n : Nat) (A : List Bool) (Y : Tape) :
    Reach ((enter 3 (gapWord (z + 10) A) n).on Y)
      ((enter z A 7).on (cons false (cons false (rep n [true, false] Y)))) := by
  rw [enter_on, enter_on, gapWord_app]
  exact ⟨148, rfl⟩

/-- **A long gap is a wall.**  A trip for `A` with remainder `s` gives a trip for `A 0^g 1 1 1`: the part `A` goes through the
trip it would make alone, and the gap becomes `0^(2p)`.  `(r, c, b)` is `(1, 2, 2)` or `(3, 10, 7)`. -/
theorem gap_trip {r c b s k n m p t : Nat} {A A' : List Bool} (hr : (r = 1 ∧ c = 2 ∧ b = 2) ∨ (r = 3 ∧ c = 10 ∧ b = 7))
    (h : Trip s A (b + 3 * k) A' (p + 1) t) (hn : n = m + t + k) :
    Trip r (gapWord (s + 4 * k + c) A) n (false :: gapWord (2 * p) A') m 0 := by
  have h0 : ∀ bs, Reach ((enter r (gapWord (s + 4 * k + c) A) n).on (right bs))
      ((enter (s + 4 * k) A b).on (right (n :: bs))) := by
    intro bs
    obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := hr
    · exact island1 (s + 4 * k) n A (right bs)
    · exact island3 (s + 4 * k) n A (right bs)
  have h1 : ∀ bs, Reach ((enter r (gapWord (s + 4 * k + c) A) n).on (right bs))
      (Sym.on ⟨false :: gapWord (2 * p) A', [], m, .D⟩ (right bs)) := by
    intro bs
    have h2 := sweeps k s b (m + t) A bs
    rw [← hn] at h2
    exact (h0 bs).trans (h2.trans ((h.1 m bs).trans (next_block A' p m bs)))
  exact ⟨fun m' bs => h1 (m' :: bs), h1 []⟩

/-- **The rule for a gap inside the word.**  Suppose the symbolic run for the word `A` alone, with `s` zeros left and `n0`
pairs, ends with `A'`, `n1` pairs and `t` turns.  Then the cycle start `A 0^g 1 1 1 0^K 1 E>0` with `K = r + 4 + 4 i`, `r` = 1 or 3, and
`g = s + 4 k + c` leads to `A' 0^(2p) 1 1 1 0^(2m+3) 1 E>0`, where `p + 1 = n1 + (b + 3 k - n0)` and `m = 2 + 4 i - t - k`: the new part
`A'` depends only on `A` and `g mod 4`, `g' = 3g/2 + const` and `K' = 2 K - g/2 + const`. -/
theorem gap_law {N r c b s n0 n1 t : Nat} {A A' : List Bool} (hr : (r = 1 ∧ c = 2 ∧ b = 2) ∨ (r = 3 ∧ c = 10 ∧ b = 7))
    (h : wrun N (enter s A n0) = some (A', n1, t)) (i k p m : Nat) (hk : n0 ≤ b + 3 * k)
    (hp : p + 1 + n0 = n1 + b + 3 * k) (hm : 2 + 4 * i = m + t + k) :
    Reach (start (r + 4 + 4 * i) (gapWord (s + 4 * k + c) A)) (start (2 * m + 3) (gapWord (2 * p) A')) := by
  have h1 := wrun_trip h (b + 3 * k - n0)
  rw [show n0 + (b + 3 * k - n0) = b + 3 * k by omega, show n1 + (b + 3 * k - n0) = p + 1 by omega] at h1
  have h2 := trip_start (gap_trip hr h1 hm)
  rw [start_zero] at h2
  exact h2

/-! ### Even remainders: the head turns inside the gap -/

/-- `r = 0`: `Z 0 0 0 1 1 1` becomes `Z 1 1 0 0 0 1 1 1 0 0 0 0 0`, for every `Z`. -/
theorem stay0 (Z : List Bool) (j : Nat) :
    Trip 0 (gapWord 3 Z) (1 + j) (List.replicate 5 false ++ gapWord 3 (true :: true :: Z)) (2 + j) 1 :=
  wrun_trip (N := 200) (n := 1) (n' := 2) (by rfl) j

/-- `r = 2`: `Z 0 0 0 1 1 1` becomes `Z 1 1 0 1 1 1 0^9`, for every `Z`. -/
theorem stay2 (Z : List Bool) (j : Nat) :
    Trip 2 (gapWord 3 Z) (1 + j) (List.replicate 9 false ++ gapWord 1 (true :: true :: Z)) (2 + j) 1 :=
  wrun_trip (N := 200) (n := 1) (n' := 2) (by rfl) j

end H70977
