import Whole
import Family

/-!
# The whole machine as a map

Whenever the head is about to visit the row `R` of tokens and walls, the tape to its left is almost empty.  It is a number `j` or
one special state:

* `some j`: `1 (011111)^j 011` stands left of the row, with blank tape further to the left;
* `none`: `11 011` stands there.

One visit turns `R` into a token `z` and a rest `Z`.  Then

* from `none` the number becomes `z` and the row `Z`: the token is eaten;
* from `some j` each of `j` walls acts once on `Z` (`Fronts j Z V`), and with `z + j = 0` the next state is `none` with `V`,
  with `z + j = x + 1` it is `some 0` with the tokens `0`, `x` and `V`.

`move` computes this for any row, and `move_sound` is the proof.  Both machines of `Family.lean` are orbits of this map, of the
rows `0 1 0` and `0 0` with the number 0: one that never gets stuck is a machine that never halts (`runs_forever`).
-/

namespace H124153

open TM Piece

/-- The tape left of `011` for the number `j`. -/
def leftTape (j : Nat) : Tape := passed j (app [true] blank)

def conf : Option Nat → Tape → Config
  | some j, R => ⟨app cT (leftTape j), R, .A⟩
  | none, R => ⟨app cT (app [true, true] blank), R, .A⟩

/-! ## The left end -/

/-- The left end `none` takes the token `z`. -/
theorem left_eats (z : Nat) (Z : Tape) :
    ∃ n, steps (n + 1) (lcfg (app [true, true] blank) (rep (3 * z + 1) [true, false] Z) .A) = some (conf (some z) Z) := by
  have b1 : app [true, true] blank = app ([true, true] ++ List.replicate 6 false) blank := (app_zeros _ _).symm
  have b2 : ∀ w : List Bool, app (w ++ [false]) blank = app w blank := fun w => app_zeros w 1
  cases z with
  | zero =>
    refine ⟨6, ?_⟩
    rw [b1]
    show some (⟨app ([true, true, false, true] ++ List.replicate 6 false) blank, Z, .A⟩ : Config) = _
    rw [app_zeros]; rfl
  | succ z =>
    have s1 : steps 20 (lcfg (app ([true, true] ++ List.replicate 6 false) blank) (rep (3 * (z + 1) + 1) [true, false] Z) .A)
        = some ⟨app cU (app [true, false] (app (List.replicate 5 false) blank)), app [false] (rep (3 * z + 2) [true, false] Z), .A⟩ := rfl
    have e : app [false] (rep (3 * z + 2) [true, false] Z) = rep z w6 (app (tk 0) Z) := by
      rw [rep_add, ← rep_six]
      exact rep_rotate z [false] [true, false, true, false, true, false] w6 rfl (app [true, false, true, false] Z)
    obtain ⟨n, h⟩ := climb z (app (tk 0) Z) 0
    have h := h (app (List.replicate 5 false) blank)
    rw [Nat.zero_add] at h
    rw [e] at s1
    have s3 : ∀ Y : Tape, steps 5 ⟨app cU Y, app (tk 0) Z, .A⟩ = some ⟨app cT (app [true, true, true, true, true, false] Y), Z, .A⟩ :=
      fun _ => rfl
    refine ⟨20 + n + 4, ?_⟩
    rw [b1]
    refine (steps_seq trans (steps_seq trans s1 h) (s3 _)).trans ?_
    show _ = some (⟨app cT (app [true, true, true, true, true, false] (passed z (app [true] blank))), Z, .A⟩ : Config)
    have e5 : app [true, false] (app (List.replicate 5 false) blank) = app [true] blank := app_zeros [true] 6
    rw [e5]

/-- The left end with the number 0 turns a token 0 into the state `none`, and splits a token `x + 1` into `0` and `x`. -/
theorem left_zero (Z : Tape) : steps 7 (lcfg (app [true] blank) (rep (3 * 0 + 1) [true, false] Z) .A) = some (conf none Z) := by
  have b1 : app [true] blank = app ([true] ++ List.replicate 6 false) blank := (app_zeros _ _).symm
  rw [b1]
  show some (⟨app ([true, true, false, true, true] ++ List.replicate 4 false) blank, Z, .A⟩ : Config) = _
  rw [app_zeros]; rfl

theorem left_succ (x : Nat) (Z : Tape) :
    steps 37 (lcfg (app [true] blank) (rep (3 * (x + 1) + 1) [true, false] Z) .A) = some (conf (some 0) (app (tT [0, x]) Z)) := by
  have b1 : app [true] blank = app ([true] ++ List.replicate 9 false) blank := (app_zeros _ _).symm
  have e : app (tT [0, x]) Z = app (tk 0) (app [false, true, false] (rep (3 * x + 1) [true, false] Z)) := by
    rw [← token_cells]; simp only [tT, List.append_nil, ← app_app]
  have s : ∀ Y : Tape, steps 37 (lcfg (app ([true] ++ List.replicate 9 false) blank) (app [true, false, true, false, true, false] Y) .A)
      = some ⟨app cT (app ([true] ++ List.replicate 4 false) blank), app (tk 0) (app [false, true, false] Y), .A⟩ := fun _ => rfl
  rw [b1, e]
  refine (s _).trans ?_
  rw [app_zeros]; rfl

/-! ## One move -/

/-- **From `none`** the visit gives the next number. -/
theorem move_none {R Z : Tape} {z : Nat} (h : Next R (app (tk z) Z)) : ∃ n, steps (n + 1) (conf none R) = some (conf (some z) Z) := by
  obtain ⟨n, h⟩ := h.raw
  obtain ⟨m, h'⟩ := left_eats z Z
  exact ⟨n + m, steps_congr trans (by omega) (steps_seq trans (h (app [true, true] blank)) h')⟩

/-- **From `some j`**: the `j` walls that stand on the left act on the rest. -/
theorem move_some {j z : Nat} {R Z V : Tape} (h : Next R (app (tk z) Z)) (hV : Fronts j Z V) : ∃ n, steps (n + 1) (conf (some j) R)
    = some (match z + j with | 0 => conf none V | x + 1 => conf (some 0) (app (tT [0, x]) V)) := by
  obtain ⟨n, h⟩ := h.raw
  obtain ⟨m, h'⟩ := walls_back hV z
  have s : steps (n + m) (conf (some j) R) = _ := steps_seq trans (h (leftTape j)) (h' (app [true] blank))
  cases e : z + j with
  | zero => rw [e] at s; exact ⟨n + m + 6, steps_congr trans (by omega) (steps_seq trans s (left_zero V))⟩
  | succ x => rw [e] at s; exact ⟨n + m + 36, steps_congr trans (by omega) (steps_seq trans s (left_succ x V))⟩

/-! ## The map on rows -/

/-- The left end, the row, and the last cells before the blank tape. -/
abbrev Queue := Option Nat × Row × List Bool

def Queue.on (q : Queue) : Config := conf q.1 (right q.2)

/-- What the left end does with the row that a visit gave; `n` bounds what is run step by step at the right end. -/
def leftEnd (n : Nat) : Option Nat → Row × List Bool → Option Queue
  | none, (tok z :: Z, s) => some (some z, Z, s)
  | some j, (tok z :: Z, s) => (frontsOf (blankEnd n) (info (blankEnd n) (Z.length + 400)) j Z s).map fun b =>
    match z + j with
    | 0 => (none, b)
    | x + 1 => (some 0, tok 0 :: tok x :: b.1, b.2)
  | _, _ => none

/-- One move: a visit, then the left end. -/
def move (n : Nat) (q : Queue) : Option Queue := (visitRow n q.2).bind (leftEnd n q.1)

theorem leftEnd_sound {n : Nat} {j : Option Nat} {R : Tape} {a : Row × List Bool} {q : Queue} (ha : Next R (right a))
    (h : leftEnd n j a = some q) : ∃ m, steps (m + 1) (conf j R) = some q.on := by
  unfold leftEnd at h
  split at h
  · cases h
    exact move_none ha
  · obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.mp h
    have hb := frontsOf_sound (blankEnd_sound n) (sound (blankEnd_sound n) _).1 _ _ _ _ hb
    obtain ⟨m, hm⟩ := move_some ha hb
    refine ⟨m, hm.trans ?_⟩
    split at h <;> cases h
    · rfl
    · show _ = some (conf (some 0) (app (tk 0) (app (tk _) _)))
      simp only [tT, List.append_nil, ← app_app]
      rfl
  · cases h

theorem move_sound {n : Nat} {q q' : Queue} (h : move n q = some q') : ∃ m, steps (m + 1) q.on = some q'.on := by
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  exact leftEnd_sound (whole_visit ha) h

/-- `k` moves. -/
def moves (n : Nat) : Nat → Queue → Option Queue
  | 0, q => some q
  | k + 1, q => (move n q).bind (moves n k)

theorem moves_sound {n : Nat} (k : Nat) : ∀ {q q' : Queue}, moves n k q = some q' → ∃ m, steps (m + k) q.on = some q'.on := by
  induction k with
  | zero => intro q q' h; cases h; exact ⟨0, rfl⟩
  | succ k ih =>
    intro q q' h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m, hm⟩ := move_sound hr
    obtain ⟨m', hm'⟩ := ih h
    exact ⟨m + m', steps_congr trans (by omega) (steps_seq trans hm hm')⟩

/-- If the map can always go on, the machine never halts. -/
theorem not_halts {q : Queue} (h : ∀ k, ∃ n q', moves n k q = some q') : ¬ Halts trans q.on := by
  apply not_halts_of_forall
  intro k
  obtain ⟨n, q', hq⟩ := h k
  obtain ⟨m, hm⟩ := moves_sound k hq
  exact steps_le trans (steps_congr trans (Nat.add_comm m k) hm)

/-! ## The two machines from blank tape -/

def startA : Queue := (some 0, [tok 0, tok 1, tok 0], [])
def startB : Queue := (some 0, [tok 0, tok 0], [])

theorem halts_iff_start {b : St} {n : Nat} {l r : List Bool} {q : Queue} (h : fsteps n (FCfg.blank b) = some ⟨l, r, .A⟩)
    (e : (⟨app l blank, app r blank, .A⟩ : Config) = q.on) : Halts trans (blankCfg b) ↔ Halts trans q.on := by
  have h := blank_reaches trans h
  simp only [FCfg.toCfg, e] at h
  exact halts_iff_of_steps' trans h

/-- The first machine is the orbit of the row `0 1 0`. -/
theorem halts_iff_start_A : HaltsFromBlank ↔ Halts trans startA.on := by
  refine halts_iff_start (n := 288) (l := cT ++ [true] ++ [false]) (r := tT [0, 1, 0]) (by decide +kernel) ?_
  show (⟨app (cT ++ [true] ++ List.replicate 1 false) blank, _, _⟩ : Config) = _
  rw [app_zeros]; rfl

/-- From state B the shared table, and so the second machine, is the orbit of the row `0 0`. -/
theorem halts_iff_start_B : Halts trans (blankCfg .B) ↔ Halts trans startB.on := by
  refine halts_iff_start (n := 95) (l := cT ++ [true] ++ [false]) (r := (tT [0, 0]).dropLast) (by decide +kernel) ?_
  rw [show app (cT ++ [true] ++ [false]) blank = _ from app_zeros (cT ++ [true]) 1,
    ← show app ((tT [0, 0]).dropLast ++ [false]) blank = _ from app_zeros _ 1]
  rfl

/-- The map runs: 60 moves from both rows. -/
example : ((moves 1000 60 startA).isSome && (moves 1000 60 startB).isSome) = true := by decide +kernel

/-- **What is left to prove for the first machine.** -/
theorem runs_forever (h : ∀ k, ∃ n q, moves n k startA = some q) : ¬ HaltsFromBlank :=
  fun c => not_halts h (halts_iff_start_A.mp c)

#print axioms runs_forever

end H124153

namespace H107251

open H124153 (moves startB)

/-- **What is left to prove for the second machine.** -/
theorem runs_forever (h : ∀ k, ∃ n q, moves n k startB = some q) : ¬ HaltsFromBlank :=
  fun c => H124153.not_halts h (H124153.halts_iff_start_B.mp (halts_iff_table.mp c))

#print axioms runs_forever

end H107251
