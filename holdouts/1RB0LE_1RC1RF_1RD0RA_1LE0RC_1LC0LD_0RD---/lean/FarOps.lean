import Tokens

/-!
# The program that follows the twelve machines, and its proof

`next` makes one move of the tape at the start of a round (state A at the left end): many rounds without a cursor at
once, a cursor crossing whole blocks of runs, a cursor walking inside a run, or, when none of these fits, one round
followed cell by cell (`loop`), where separated runs before a cursor and the units at the end are passed at once.
Every function returns `none` when it has no answer, and otherwise the theorem next to it says that the machine
really gets there.  `far` puts it together: if `goes K n q` is true, the table started in state `q` on blank tape
makes more than `10^K` steps.
-/

namespace Cursor

set_option linter.unusedSectionVars false

open TM

variable [Tab]

/-! ## One round, cell by cell -/

/-- What may be assumed of a function that says how the head turns at a cursor. -/
def TurnOk (T : Nat → List Tok → Option (List Tok)) : Prop :=
  ∀ a C W, T a C = some W → Turn a (den blank C) (den blank W)

/-- Runs `xs` before a cursor that stands after `a` pairs of the next run, with `C` behind. -/
def farTry (T : Nat → List Tok → Option (List Tok)) (xs : List (List Nat × Nat)) (a : Nat) (C : List Tok) :
    Option (List Tok) :=
  match T a C with
  | none => none
  | some W =>
    match xs with
    | [] => some W
    | (x :: p, k) :: ys =>
      if k = 0 then none else
      some (pushR (x - 2) (unsplit (p.map fun y => ([y], 1)) (unsplit [(x :: p, k - 1)] (unsplit ys (pushP 2 W)))))
    | ([], _) :: _ => none

/-- The head passes runs, turns at the cursor behind them, and comes back over the runs. -/
def Passes (R W : Tape) : Prop :=
  ∀ L, ∃ n Z, steps n ⟨L, R, .A⟩ = some ⟨sl L, cons true Z, .A⟩ ∧ cons false Z = W

theorem flat_map_one (p : List Nat) : flat (p.map fun y => ([y], 1)) = p := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [flat, blk_one, ih]

theorem passes_of_turn {a : Nat} {C W : Tape} {xs : List Nat} (hx : ∀ x ∈ xs, 2 ≤ x) (t : Turn a C W) :
    Passes (Ch xs (P a C)) (sq H (xs.map (· - 2)) W) := by
  intro L
  rw [← unmap hx]
  generalize xs.map (· - 2) = ys
  obtain ⟨n2, Z, h2, e⟩ := go_turn ys L t
  obtain ⟨n3, h3⟩ := back_list ys (sl L) Z
  refine ⟨_, _, steps_seq Cursor.trans h2 h3, ?_⟩
  rw [back_chain ys W Z e]
  congr 1
  simp [List.map_map, Function.comp_def]

theorem farTry_ok {T} (hT : TurnOk T) {xs : List (List Nat × Nat)} {a : Nat} {C W : List Tok}
    (hx : ∀ x ∈ flat xs, 2 ≤ x) (h : farTry T xs a C = some W) :
    Passes (Ch (flat xs) (P a (den blank C))) (den blank W) := by
  unfold farTry at h
  split at h
  · cases h
  · rename_i W' hW
    have t := passes_of_turn hx (hT _ _ _ hW)
    split at h
    · cases h; exact t
    · rename_i x p k ys
      split at h
      · cases h
      · cases h
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have e : flat ((x :: p, k + 1) :: ys) = x :: (p ++ (flat [(x :: p, k)] ++ flat ys)) := by
          simp [flat, blk_succ]
        have hx2 : ∀ y ∈ p ++ (flat [(x :: p, k)] ++ flat ys), 2 ≤ y := by
          intro y hy; exact hx y (by rw [e]; exact List.mem_cons_of_mem _ hy)
        rw [e] at t ⊢
        refine cast (congrArg _ ?_) t
        symm
        rw [den_pushR, den_unsplit, den_unsplit, den_unsplit, den_pushP, flat_map_one, Nat.add_sub_cancel,
          List.map_cons, sq_cons, ← Ch_app, ← Ch_app]
        simp only [H, app_sqH, unmap hx2, List.append_assoc]
        rfl
    · cases h

/-- Runs and a cursor behind them, found in a list. -/
def passes (T : Nat → List Tok → Option (List Tok)) (R : List Tok) : Option (List Tok) :=
  let (xs, C) := split R
  let first :=
    match C with
    | .c (a :: p) k :: D => if k = 0 ∨ D = [] then none else farTry T xs a (sing p (cop (a :: p) (k - 1) D))
    | _ => none
  match first with
  | some W => some W
  | none =>
    match peel xs with
    | none => none
    | some (ys, a) => farTry T ys a C

theorem passes_ok {T} (hT : TurnOk T) {R W : List Tok} (h : passes T R = some W) :
    Passes (den blank R) (den blank W) := by
  have hs := den_split blank R
  unfold passes at h
  revert h hs
  rcases split R with ⟨xs, C⟩
  intro h hs
  simp only at h hs
  rw [hs.1]
  split at h
  · rename_i W' hW
    cases h
    split at hW
    · rename_i a p k D
      split at hW
      · cases hW
      · have := farTry_ok hT hs.2 hW
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp only [den_sing, den_cop, Nat.add_sub_cancel] at this
        simp only [den, one, blk_succ, Ch_app]; exact this
    · cases hW
  · split at h
    · cases h
    · rename_i ys a hp
      have e := flat_peel _ _ _ hp
      have := farTry_ok hT (fun x hx => hs.2 x (by rw [e]; exact List.mem_append_left _ hx)) h
      rw [e, Ch_app]; exact this

/-- A cell written on the left. -/
def lpush (bd w : Bool) (L : List Tok) : List Tok :=
  if w then .i :: L else
  match L with
  | .i :: t => pushR 1 t
  | [] => if bd then [.o] else []
  | _ => .o :: L

/-- A cell taken from the left. -/
def lpop (bd : Bool) (L : List Tok) : Option (Bool × List Tok) :=
  match L with
  | [] => if bd then none else some (false, [])
  | _ => popc L

theorem den_lpush {bd : Bool} {b : Tape} (hb : bd = false → b = blank) (w : Bool) (L : List Tok) :
    den b (lpush bd w L) = cons w (den b L) := by
  unfold lpush
  cases w
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rw [den_pushR]; rfl
    · split
      · rfl
      · rename_i h; rw [hb (by simpa using h)]; exact cons_false_blank.symm
    · rfl
  · rfl

theorem den_lpop {bd : Bool} {b : Tape} (hb : bd = false → b = blank) {L L' : List Tok} {y : Bool}
    (h : lpop bd L = some (y, L')) : den b L = cons y (den b L') := by
  unfold lpop at h
  split at h
  · split at h
    · cases h
    · rename_i h'; cases h; rw [hb (by simpa using h')]; exact cons_false_blank.symm
  · exact den_popc _ _ _ _ h

/-- One machine step. -/
def cell (bd : Bool) (L R : List Tok) (q : St) : Option (List Tok × List Tok × St) :=
  match popB R with
  | none => none
  | some (x, R') =>
    match trans q x with
    | none => none
    | some (w, .R, q') => some (lpush bd w L, R', q')
    | some (w, .L, q') =>
      match lpop bd L with
      | none => none
      | some (y, L') => some (L', bitR y (bitR w R'), q')

theorem cell_ok {bd : Bool} {b : Tape} (hb : bd = false → b = blank) {L R L' R' : List Tok} {q q' : St}
    (h : cell bd L R q = some (L', R', q')) :
    Reach ⟨den b L, den blank R, q⟩ ⟨den b L', den blank R', q'⟩ := by
  unfold cell at h
  split at h
  · cases h
  · rename_i x R1 hR
    rw [den_popB _ _ _ hR]
    split at h
    · cases h
    · rename_i w q1 ht
      cases h
      refine ⟨1, ?_⟩
      rw [den_lpush hb]
      simp only [steps, TM.steps, step, cons_zero, ht, tail_cons]
    · rename_i w q1 ht
      split at h
      · cases h
      · rename_i y L1 hL
        cases h
        refine ⟨1, ?_⟩
        rw [den_lpop hb hL, den_bitR, den_bitR]
        simp only [steps, TM.steps, step, cons_zero, ht, tail_cons]

/-- One move: a run or a list of runs passed, the turn at the end of the tape, or one machine step. -/
def move (T : Nat → List Tok → Option (List Tok)) (bd : Bool) (L R : List Tok) (q : St) :
    Option (List Tok × List Tok × St) :=
  if q = .A then
    match R with
    | .r n :: R' => some (pushR n L, R', .A)
    | .i :: R' =>
      match L with
      | .r a :: L' => if a = 0 then cell bd L R q else some (L', .i :: .i :: pushR (a - 1) (bitB R'), .A)
      | _ => cell bd L R q
    | [] => some (.i :: L, [.i, .i], .A)
    | [.c [1] K] => some (.i :: L, [.i, .i, .c [1] K], .A)
    | .c _ _ :: _ =>
      match passes T R with
      | none => cell bd L R q
      | some W =>
        match popB W with
        | some (false, Z) => some (.r 2 :: .i :: L, .i :: Z, .A)
        | _ => none
    | _ => cell bd L R q
  else cell bd L R q

theorem blk_ones (K : Nat) : blk [1] K = List.replicate K 1 := by
  induction K with
  | zero => rfl
  | succ K ih => rw [blk_succ, ih]; rfl

theorem cons_inj {x y : Bool} {X Y : Tape} (h : cons x X = cons y Y) : X = Y := by
  funext n; exact congrFun h (n + 1)

/-- The end of the tape: the head turns after the last unit and comes back over the units. -/
theorem ones_turn (K : Nat) (L : Tape) :
    Reach ⟨L, ones K, .A⟩ ⟨cons true L, cons true (cons true (ones K)), .A⟩ := by
  obtain ⟨n1, h1⟩ := pass_list (List.replicate K 1) L blank
  have h2 : ∀ L', steps 3 ⟨L', blank, .A⟩ = some ⟨cons true L', cons true (cons true blank), .A⟩ := by
    intro L'
    have := R2 0 L' blank
    simpa only [rep_zero, cons_false_blank] using this
  cases K with
  | zero => exact ⟨3, h2 L⟩
  | succ K =>
    obtain ⟨n3, X', h3, e3⟩ := back_ones (K + 1) L (cons true blank) blank rfl
    refine ⟨_, (steps_seq Cursor.trans h1 (steps_seq Cursor.trans (h2 _) h3)).trans ?_⟩
    have e : X' = cons true (ones (K + 1)) := by
      have h : app [false, false, true, true, false] (cons false X') =
          app [false, false, true, true, false] (cons false (cons true (ones (K + 1)))) := by
        rw [e3]; rfl
      exact cons_inj (cons_inj (cons_inj (cons_inj (cons_inj (cons_inj h)))))
    rw [e]

theorem move_ok {T} (hT : TurnOk T) {bd : Bool} {b : Tape} (hb : bd = false → b = blank) {L R L' R' : List Tok}
    {q q' : St} (h : move T bd L R q = some (L', R', q')) :
    Reach ⟨den b L, den blank R, q⟩ ⟨den b L', den blank R', q'⟩ := by
  unfold move at h
  split at h
  · rename_i hq; subst hq
    split at h
    · cases h
      rw [den_pushR]; exact ⟨_, pass_run _ _ _⟩
    · split at h
      · split at h
        · exact cell_ok hb h
        · rename_i a L1 ha
          cases h
          obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
          refine ⟨_, (back_run (a + 1) (den b L') _).trans ?_⟩
          simp only [den, one, den_pushR, den_bitB, Nat.add_sub_cancel, rep_succ]
          rw [← zero_rep]; rfl
      · exact cell_ok hb h
    · cases h; exact ones_turn 0 _
    · rename_i K; cases h
      have := ones_turn K (den b L)
      simp only [ones, ← blk_ones] at this; exact this
    · split at h
      · exact cell_ok hb h
      · rename_i W hW
        split at h
        · rename_i Z hZ
          cases h
          obtain ⟨n, Z', h1, e⟩ := passes_ok hT hW (den b L)
          refine ⟨n, h1.trans ?_⟩
          rw [den_popB _ _ _ hZ] at e
          rw [cons_inj e]; rfl
        · cases h
    · exact cell_ok hb h
  · exact cell_ok hb h

/-- The head reads 1. -/
def startsOne : List Tok → Bool
  | .i :: _ => true
  | _ => false

/-- Moves until the head is in state A at the left end of the list, reading 1 (`bd`) or not (blank tape there). -/
def loop (T : Nat → List Tok → Option (List Tok)) (bd : Bool) : Nat → List Tok → List Tok → St → Option (List Tok)
  | 0, _, _, _ => none
  | n + 1, L, R, q =>
    match move T bd L R q with
    | none => none
    | some (L', R', q') =>
      if q' = .A ∧ L' = [] ∧ startsOne R' = bd then some R'
      else loop T bd n L' R' q'

theorem loop_ok {T} (hT : TurnOk T) {bd : Bool} {b : Tape} (hb : bd = false → b = blank) (n : Nat) :
    ∀ {L R W : List Tok} {q : St}, loop T bd n L R q = some W →
      Reach ⟨den b L, den blank R, q⟩ ⟨b, den blank W, .A⟩ := by
  induction n with
  | zero => intro L R W q h; cases h
  | succ n ih =>
    intro L R W q h
    unfold loop at h
    split at h
    · cases h
    · rename_i L' R' q' hm
      have h1 := move_ok hT hb hm
      split at h
      · rename_i hc
        cases h
        obtain ⟨rfl, rfl, _⟩ := hc
        exact h1
      · exact Reach.trans h1 (ih h)

/-- How the head turns at a cursor: followed move by move, with at most `d` cursors inside each other. -/
def turn : Nat → Nat → List Tok → Option (List Tok)
  | 0, _, _ => none
  | d + 1, a, C =>
    match loop (turn d) true 400 (pushR a []) C .A with
    | some (.i :: Z) => some (bitB Z)
    | _ => none

theorem turn_ok (d : Nat) : TurnOk (turn d) := by
  induction d with
  | zero => intro a C W h; cases h
  | succ d ih =>
    intro a C W h L
    unfold turn at h
    split at h
    · rename_i Z hZ
      cases h
      obtain ⟨n, h1⟩ := loop_ok ih (bd := true) (b := L) (by simp) _ hZ
      rw [den_pushR] at h1
      exact ⟨n, _, h1, (den_bitB Z).symm⟩
    · cases h

/-- One round. -/
def oneRound (R : List Tok) : Option (List Tok) := loop (turn 20) false 400 [] R .A

theorem oneRound_ok {R W : List Tok} (h : oneRound R = some W) : Reach (E (den blank R)) (E (den blank W)) :=
  loop_ok (turn_ok 20) (bd := false) (b := blank) (fun _ => rfl) _ h

end Cursor
