import Steady

/-!
# A wall on its way through the tokens

The tape is a list of tokens `t_(3j+2)`, `j = 0, 1, 2, ...` (11 + 6(j - 1) cells), and of walls `010110`: two cells `11` in a
row.  One visit is a sweep to the right and back.

* `Pass S S'`: a visit turns the piece `S` of the tape into `S'`, whatever lies to its left and right.  Pieces that pass
  stand side by side without noticing each other (`Pass.append`), so far-away parts of a tape evolve on their own.
* `pass_wall`: a wall in front of `x y z+1` leaves `x y+1` behind it and stands in front of `z`, for all `x`, `y`, `z`.
* `cross`: so a wall crosses `2n` tokens in `n` visits, on any tape on which every second token is not `t_2`.
-/

namespace H124153

open TM

/-- One visit turns `S` into `S'` on any tape: the head comes from the left in state `A` behind `011`, leaves to the
right in the same way, comes back in state `A` and leaves to the left; everything is shifted by `010` as in `wt`. -/
def Pass (S S' : List Bool) : Prop :=
  ∃ V W n m, (∀ L R : Tape, steps n ⟨app [true, true, false] L, app S R, .A⟩
      = some ⟨app [true, true, false] (app V L), R, .A⟩) ∧
    (∀ L R : Tape, steps m (lcfg (app V L) R .A) = some (lcfg L (app W R) .A)) ∧
    [false, true, false] ++ W = S' ++ [false, true, false]

/-- Two pieces side by side change independently of each other. -/
theorem Pass.append {S S' T T' : List Bool} : Pass S S' → Pass T T' → Pass (S ++ T) (S' ++ T') := by
  rintro ⟨V, W, n, m, h1, h2, h3⟩ ⟨V', W', n', m', h1', h2', h3'⟩
  refine ⟨V' ++ V, W ++ W', n + n', m' + m, ?_, ?_, ?_⟩
  · intro L R
    rw [← app_app, ← app_app]
    exact steps_seq trans (h1 L _) (h1' _ R)
  · intro L R
    rw [← app_app, ← app_app]
    exact steps_seq trans (h2' _ R) (h2 L _)
  · rw [← List.append_assoc, h3, List.append_assoc, h3', List.append_assoc]

theorem wt_list (js : List Nat) : [false, true, false] ++ tW js = tT js ++ [false, true, false] := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [tW, tT, ← List.append_assoc, wt_tok, List.append_assoc, ih, List.append_assoc]

/-- Tokens without a wall stay as they are. -/
theorem pass_tokens (js : List Nat) : Pass (tT js) (tT js) :=
  ⟨tV js, tW js, rcost js, lcost js, rsweep js, lsweep js, wt_list js⟩

/-- A wall. -/
def wall : List Bool := [false, true, false, true, true, false]

/-- What a wall and the token `x` behind it become after the sweep to the right (nearest cell first). -/
def wv (x : Nat) : List Bool :=
  [true, true, true, true, true, false, true, true, true, true, false] ++ pw x [true, false, true, false, true, false]

theorem wall_right (x : Nat) : ∀ L R : Tape, steps (46 * x + 11) ⟨app [true, true, false] L, app (wall ++ tk x) R, .A⟩
    = some ⟨app [true, true, false] (app (wv x) L), R, .A⟩ := by
  have c0 : ∀ L R : Tape, steps 46 ⟨app [true, true, false] L, app wall (app w6 R), .A⟩
      = some ⟨app [true, true, false] (app [true, false, true, false, true, false] L), app wall R, .A⟩ := fun _ _ => rfl
  have c1 : ∀ L R : Tape, steps 11 ⟨app [true, true, false] L, app wall (app [false, true, false, true, false] R), .A⟩
      = some ⟨app [true, true, false] (app [true, true, true, true, true, false, true, true, true, true, false] L), R, .A⟩ :=
    fun _ _ => rfl
  induction x with
  | zero => intro L R; rw [← app_app]; exact c1 L R
  | succ x ih =>
    intro L R
    have h := steps_seq trans (c0 L (app (tk x) R)) (by rw [app_app wall]; exact ih _ R)
    have e1 : app (wall ++ tk (x + 1)) R = app wall (app w6 (app (tk x) R)) := by
      simp only [tk, pw, List.append_assoc, app_app]
    have e2 : ∀ L : Tape, app (wv x) (app [true, false, true, false, true, false] L) = app (wv (x + 1)) L := by
      intro L
      simp only [wv, ← app_app, app_pw']
      rw [rep_app_comm]
    rw [e1, ← e2]
    exact steps_congr trans (by omega) h

/-- The head going left turns each `01` into `10`. -/
theorem left_pairs (k : Nat) (L R : Tape) :
    steps (k * 2) (lcfg (rep k [true, false] L) R .A) = some (lcfg L (rep k [true, false] R) .A) := by
  have c : ∀ L R : Tape, steps 2 (lcfg (app [true, false] L) (app [] R) .A)
      = some (lcfg L (app [] (app [true, false] R)) .A) := fun _ _ => rfl
  exact cross_ml trans c k L R

theorem left_111 (L R : Tape) :
    steps 3 (lcfg (app [true, true, true] L) R .A) = some (lcfg L (app [false, true, false] R) .A) := rfl

/-- The head carries `0100` to the right through pairs `10`. -/
theorem carry (k : Nat) : ∀ L R : Tape, steps (k * 6) ⟨L, app [false, true, false, false] (rep k [true, false] R), .F⟩
    = some ⟨rep k [true, false] L, app [false, true, false, false] R, .F⟩ := by
  have c : ∀ L R : Tape, steps 6 ⟨L, app [false, true, false, false] (app [true, false] R), .F⟩
      = some ⟨app [true, false] L, app [false, true, false, false] R, .F⟩ := fun _ _ => rfl
  induction k with
  | zero => intro L R; rfl
  | succ k ih =>
    intro L R
    have h := steps_seq trans (c L (rep k [true, false] R)) (ih _ R)
    rw [rep_app_comm] at h
    exact steps_congr trans (by omega) h

theorem rep_six (x : Nat) (R : Tape) : rep x [true, false, true, false, true, false] R = rep (3 * x) [true, false] R := by
  induction x with
  | zero => rfl
  | succ x ih => rw [show 3 * (x + 1) = 3 * x + 3 by omega, rep_succ, ih]; rfl

/-- The way back over a wall, `x`, `y` and `z + 1`, once the head has come to the wall. -/
theorem wall_left (x y z : Nat) (L R : Tape) :
    steps (6 * x + 24 * y + 47) (lcfg (app (wv x) L) (app (wk y ++ wk (z + 1)) R) .A)
      = some (lcfg L (app (wk x ++ wk (y + 1) ++ [true, true, false, false] ++ pw (3 * z + 2) [true, false] ++
          [false, true, false]) R) .A) := by
  let L0 := rep (3 * x) [true, false] L
  let R0 := rep (3 * z + 2) [true, false] (app [false, true, false] R)
  have s1 : steps 5 (lcfg (app [true, true, true, true, true, false] (app [true, true, true, true, false] L0))
        (rep (3 * y + 1) [true, false] (app [false, true, false, true, false, true, false] R0)) .A)
      = some ⟨app [true, true, true, true, false] L0,
        app [false, true, false, false] (rep (3 * y + 2) [true, false] (app [false, true, false, true, false, true, false] R0)), .F⟩ := rfl
  have s2 := carry (3 * y + 2) (app [true, true, true, true, false] L0) (app [false, true, false, true, false, true, false] R0)
  have s3 : ∀ L R : Tape, steps 14 ⟨L, app [false, true, false, false] (app [false, true, false, true, false, true, false] R), .F⟩
      = some (lcfg (app [true, true, true, true, false, true, false] L) (app [true, true, false, false] R) .A) := fun _ _ => rfl
  have s4 := left_111 (app [true, false, true, false] (rep (3 * y + 2) [true, false] (app [true, true, true, true, false] L0)))
    (app [true, true, false, false] R0)
  have s5 := left_pairs (3 * y + 4) (app [true, true, true, true, false] L0)
    (app [false, true, false] (app [true, true, false, false] R0))
  have s6 := left_111 (rep (3 * x + 1) [true, false] L)
    (rep (3 * y + 4) [true, false] (app [false, true, false] (app [true, true, false, false] R0)))
  have s7 := left_pairs (3 * x + 1) L (app [false, true, false]
    (rep (3 * y + 4) [true, false] (app [false, true, false] (app [true, true, false, false] R0))))
  have h := steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans
    s1 s2) (s3 _ R0)) s4) s5) s6) s7
  have e1 : app (wv x) L = app [true, true, true, true, true, false] (app [true, true, true, true, false] L0) := by
    simp only [wv, ← app_app, app_pw', rep_six]; rfl
  have e2 : app (wk y ++ wk (z + 1)) R
      = rep (3 * y + 1) [true, false] (app [false, true, false, true, false, true, false] R0) := by
    rw [show wk (z + 1) = [true, false, true, false] ++ pw (3 * z + 2) [true, false] ++ [false, true, false] from rfl]
    simp only [wk, ← app_app, app_pw']; rfl
  rw [e1, e2]
  refine steps_congr trans (by omega) (h.trans ?_)
  simp only [wk, ← app_app, app_pw']
  rfl

/-- **A wall steps over two tokens**: on any tape a visit turns wall, `x`, `y`, `z + 1` into `x`, `y + 1`, wall, `z`. -/
theorem pass_wall (x y z : Nat) : Pass (wall ++ tT [x, y, z + 1]) (tT [x, y + 1] ++ wall ++ tT [z]) := by
  refine ⟨tV [y, z + 1] ++ wv x, wk x ++ wk (y + 1) ++ [true, true, false, false] ++ pw (3 * z + 2) [true, false] ++
    [false, true, false], (46 * x + 11) + rcost [y, z + 1], lcost [y, z + 1] + (6 * x + 24 * y + 47), ?_, ?_, ?_⟩
  · intro L R
    have e : wall ++ tT [x, y, z + 1] = (wall ++ tk x) ++ tT [y, z + 1] := by
      rw [tT, List.append_assoc]
    rw [e, ← app_app, ← app_app (tV [y, z + 1])]
    exact steps_seq trans (wall_right x L (app (tT [y, z + 1]) R)) (rsweep [y, z + 1] (app (wv x) L) R)
  · intro L R
    have e : wk y ++ wk (z + 1) = tW [y, z + 1] := by rw [tW, tW, tW, List.append_nil]
    have h := wall_left x y z L R
    rw [e] at h
    rw [← app_app (tV [y, z + 1])]
    exact steps_seq trans (lsweep [y, z + 1] (app (wv x) L) R) h
  · have h : [false, true, false] ++ (wk x ++ wk (y + 1)) = tT [x, y + 1] ++ [false, true, false] := by
      simpa [tW] using wt_list [x, y + 1]
    have h' : [false, true, false] ++ ([true, true, false, false] ++ pw (3 * z + 2) [true, false] ++ [false, true, false])
        = wall ++ (tT [z] ++ [false, true, false]) := by
      rw [← wt_list [z]]; simp [tW, wk, wall, pw]
    calc _ = ([false, true, false] ++ (wk x ++ wk (y + 1))) ++
          ([true, true, false, false] ++ pw (3 * z + 2) [true, false] ++ [false, true, false]) := by simp only [List.append_assoc]
      _ = tT [x, y + 1] ++ ([false, true, false] ++
          ([true, true, false, false] ++ pw (3 * z + 2) [true, false] ++ [false, true, false])) := by rw [h]; simp only [List.append_assoc]
      _ = _ := by rw [h']; simp only [List.append_assoc]

/-- `n` visits. -/
inductive Passes : Nat → List Bool → List Bool → Prop
  | zero (S : List Bool) : Passes 0 S S
  | succ {n : Nat} {S S' S'' : List Bool} : Pass S S' → Passes n S' S'' → Passes (n + 1) S S''

theorem Passes.append {n : Nat} {S S' T T' : List Bool} (h : Passes n S S') (h' : Passes n T T') :
    Passes n (S ++ T) (S' ++ T') := by
  induction h generalizing T with
  | zero => cases h'; exact .zero _
  | succ p _ ih => cases h' with | succ p' h' => exact .succ (p.append p') (ih h')

theorem passes_tokens (n : Nat) (js : List Nat) : Passes n (tT js) (tT js) := by
  induction n with
  | zero => exact .zero _
  | succ n ih => exact .succ (pass_tokens js) ih

/-- The tokens `x, y₁, z₁ + 1, y₂, z₂ + 1, ...` in front of a wall, `ps` the list of the pairs `(y, z)`. -/
def before (x : Nat) : List (Nat × Nat) → List Nat
  | [] => [x]
  | (y, z) :: ps => x :: y :: before (z + 1) ps

/-- What the wall leaves behind: each `z + 1` has given one to the `y` in front of it. -/
def behind (x : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (y, z) :: ps => x :: (y + 1) :: behind z ps

/-- The token the wall then stands in front of. -/
def last (x : Nat) : List (Nat × Nat) → Nat
  | [] => x
  | (_, z) :: ps => last z ps
theorem before_eq (ps : List (Nat × Nat)) : ∃ js, ∀ x, before x ps = x :: js := by
  cases ps with
  | nil => exact ⟨[], fun _ => rfl⟩
  | cons p ps => exact ⟨p.1 :: before (p.2 + 1) ps, fun _ => rfl⟩

/-- **A wall crosses `2n` tokens in `n` visits**, on any tape, if every second one of them is not `t_2`. -/
theorem cross (ps : List (Nat × Nat)) : ∀ x, Passes ps.length (wall ++ tT (before x ps))
    (tT (behind x ps) ++ (wall ++ tT [last x ps])) := by
  induction ps with
  | nil => intro x; exact .zero _
  | cons p ps ih =>
    obtain ⟨y, z⟩ := p
    intro x
    obtain ⟨js, hjs⟩ := before_eq ps
    have h := (pass_wall x y z).append (pass_tokens js)
    have e1 : wall ++ tT [x, y, z + 1] ++ tT js = wall ++ tT (before x ((y, z) :: ps)) := by
      rw [before, hjs, List.append_assoc, ← tT_append]; rfl
    have e2 : tT [x, y + 1] ++ wall ++ tT [z] ++ tT js = tT [x, y + 1] ++ (wall ++ tT (before z ps)) := by
      rw [hjs]; simp only [List.append_assoc, ← tT_append]; rfl
    have e3 : tT (behind x ((y, z) :: ps)) = tT [x, y + 1] ++ tT (behind z ps) := by
      rw [behind, ← tT_append]; rfl
    rw [e1, e2] at h
    rw [e3, List.append_assoc]
    exact .succ h ((passes_tokens _ _).append (ih z))

/-! ## While the left end eats a gap -/

/-- `gl A> t_2^3 S t_2`, blank beyond: the two ends of the steady regime (`Steady.lean`) with any piece `S` between them. -/
def Z (S : List Bool) : Config := ⟨app gl blank, app (tT [0, 0, 0] ++ S ++ tT [0]) blank, .A⟩

theorem X_eq_Z (a : Nat) (M : List Nat) (b : Nat) :
    X a M b = Z (tT (List.replicate a 1 ++ M ++ List.replicate b 1)) := by
  simp only [X, Z, tT_append, List.append_assoc]

/-- One cycle of the regime: three visits, one `t_5` eaten on the left and three written on the right. -/
theorem cycle_passes {S S' : List Bool} (h : Passes 3 S S') :
    ∃ n, steps n (Z (tT [1] ++ S)) = some (Z (S' ++ tT [1, 1, 1])) := by
  have tape : ∀ {S' W : List Bool}, [false, true, false] ++ W = S' ++ [false, true, false] →
      ∀ R : Tape, app [false, true, false] (app W R) = app S' (app [false, true, false] R) := by
    intro S' W e R; rw [app_app, e, app_app]
  obtain _ | @⟨_, _, S1, _, ⟨V0, W0, n0, m0, r0, l0, w0⟩, h⟩ := h
  obtain _ | @⟨_, _, S2, _, ⟨V1, W1, n1, m1, r1, l1, w1⟩, h⟩ := h
  obtain _ | @⟨_, _, S3, _, ⟨V2, W2, n2, m2, r2, l2, w2⟩, h⟩ := h
  cases h
  have h := cycle_pass r0 l0 (tape w0) r1 l1 (tape w1) r2 l2 (tape w2)
  refine ⟨1389 + (n0 + m0 + n1 + m1 + n2 + m2), ?_⟩
  have e1 : tT [0, 0, 0] ++ (tT [1] ++ S) ++ tT [0] = tT [0, 0, 0, 1] ++ (S ++ tT [0]) := by
    rw [← List.append_assoc, ← tT_append, List.append_assoc]; rfl
  have e2 : tT [0, 0, 0] ++ (S' ++ tT [1, 1, 1]) ++ tT [0] = tT [0, 0, 0] ++ (S' ++ tT [1, 1, 1, 0]) := by
    simp only [List.append_assoc, ← tT_append]; rfl
  rw [Z, Z, e1, e2, ← app_app, ← app_app, ← app_app, ← app_app]
  exact h

theorem Passes.split {a b : Nat} {S S' : List Bool} (h : Passes (a + b) S S') : ∃ T, Passes a S T ∧ Passes b T S' := by
  induction a generalizing S with
  | zero => rw [Nat.zero_add] at h; exact ⟨S, .zero _, h⟩
  | succ a ih =>
    rw [show a + 1 + b = a + b + 1 by omega] at h
    cases h with
    | succ p h => obtain ⟨T, h1, h2⟩ := ih h; exact ⟨T, .succ p h1, h2⟩

/-- **While the left end eats `m` tokens `t_5`, the rest of the tape makes `3m` visits on its own**: whatever `S` turns
into in `3m` visits is what stands on the tape afterwards, with `3m` new `t_5` behind it. -/
theorem eat_gap (m : Nat) : ∀ S S' : List Bool, Passes (3 * m) S S' →
    ∃ n, steps n (Z (tT (List.replicate m 1) ++ S)) = some (Z (S' ++ tT (List.replicate (3 * m) 1))) := by
  induction m with
  | zero => intro S S' h; cases h; exact ⟨0, by simp [tT]⟩
  | succ m ih =>
    intro S S' h
    obtain ⟨S1, h1, h2⟩ := Passes.split (a := 3) (b := 3 * m) (by rwa [show 3 + 3 * m = 3 * (m + 1) by omega])
    obtain ⟨n1, r1⟩ := cycle_passes ((passes_tokens 3 (List.replicate m 1)).append h1)
    obtain ⟨n2, r2⟩ := ih (S1 ++ tT [1, 1, 1]) (S' ++ tT [1, 1, 1]) (h2.append (passes_tokens _ _))
    refine ⟨n1 + n2, ?_⟩
    have e1 : tT (List.replicate (m + 1) 1) ++ S = tT [1] ++ (tT (List.replicate m 1) ++ S) := by
      rw [← List.append_assoc, ← tT_append]; rfl
    have e2 : tT (List.replicate (3 * (m + 1)) 1) = tT [1, 1, 1] ++ tT (List.replicate (3 * m) 1) := by
      rw [← tT_append, show 3 * (m + 1) = 3 * m + 3 by omega]; rfl
    rw [e1, e2, ← List.append_assoc S']
    rw [List.append_assoc _ S1] at r1
    exact steps_seq trans r1 r2

/-- A wall with `6m` tokens in front of it has crossed them when the left end has eaten `m` tokens `t_5`. -/
theorem wall_leaves (m : Nat) (js : List Nat) (x : Nat) (ps : List (Nat × Nat)) (h : ps.length = 3 * m) :
    ∃ n, steps n (Z (tT (List.replicate m 1) ++ (tT js ++ (wall ++ tT (before x ps)))))
      = some (Z (tT js ++ (tT (behind x ps) ++ (wall ++ tT [last x ps])) ++ tT (List.replicate (3 * m) 1))) :=
  eat_gap m _ _ ((passes_tokens _ js).append (h ▸ cross ps x))

end H124153
