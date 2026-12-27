import PortsGen

/-!
# Never halts, if every round word keeps its shape

The tokens are the doubler `1010` and the digits `100`, `010`, `110` (`Tok`); any number of calls on tokens passes
calls on to what follows (`gears`). A *defect* is `10`, `0` or `1` in a row of tokens. `main`: any number of calls on
a row of tokens with one defect returns. Most cases are only another reading of the same cells (`10·1010 = 1010·10`);
`0` takes its call by becoming `1`; a defect in front of a run of `110` is one of the ports in `PortsGen.lean`.

`never_halts_of_shape`: if every round word is a row of tokens with at most one defect (`Shape`), the machine never
halts. That the shape holds in every round is not proved here: `py/shapeall.py` checks it for the first rounds.
-/

namespace H3919

open TM

/-- Any number of calls on `X` return. -/
def Safe (X : Tape) : Prop := ∀ k, ∃ Y, Calls k X Y

inductive Tok
  | D
  | dg (i : Fin 3)

def tok : Tok → List Bool
  | .D => [true, false, true, false]
  | .dg i => digit i

def passT : Tok → Nat → Nat
  | .D, k => 2 * k
  | .dg i, k => pass i k

def advT : Tok → Nat → Tok
  | .D, _ => .D
  | .dg i, k => .dg (adv i k)

theorem calls_tok (t : Tok) (k : Nat) {X Y : Tape} (h : Calls (passT t k) X Y) :
    Calls k (app (tok t) X) (app (tok (advT t k)) Y) := by
  cases t with
  | D => exact calls_D k h
  | dg i => exact calls_digit k i h

/-- Tokens in front of a tape. -/
def W (G : List Tok) (X : Tape) : Tape := G.foldr (fun t Y => app (tok t) Y) X

/-- A row of tokens followed by blank tape. -/
abbrev R (ts : List Tok) : Tape := W ts blank

theorem W_append : ∀ (G G' : List Tok) (X : Tape), W (G ++ G') X = W G (W G' X)
  | [], _, _ => rfl
  | t :: G, G', X => congrArg (app (tok t)) (W_append G G' X)

theorem W_rep (t : Tok) : ∀ (m : Nat) (X : Tape), W (List.replicate m t) X = rep m (tok t) X
  | 0, _ => rfl
  | m + 1, X => congrArg (app (tok t)) (W_rep t m X)

/-- **Gears**: `k` calls on tokens in front of `X` pass some number `J` of calls on to `X`. -/
theorem gears : ∀ (G : List Tok) (k : Nat), ∃ J G', ∀ X Y, Calls J X Y → Calls k (W G X) (W G' Y)
  | [], k => ⟨k, [], fun _ _ h => h⟩
  | t :: G, k => by
    obtain ⟨J, G', h⟩ := gears G (passT t k)
    exact ⟨J, advT t k :: G', fun X Y hc => calls_tok t k (h X Y hc)⟩

theorem Safe.gears {X : Tape} (hX : Safe X) (G : List Tok) : Safe (W G X) := by
  intro k
  obtain ⟨J, G', h⟩ := H3919.gears G k
  obtain ⟨Y, hY⟩ := hX J
  exact ⟨_, h _ _ hY⟩

theorem Safe.back {X X' : Tape} (c : Call X X') (h : Safe X') : Safe X := by
  intro k
  cases k with
  | zero => exact ⟨X, .zero X⟩
  | succ k =>
    obtain ⟨Y, hY⟩ := h k
    exact ⟨Y, Calls.trans (Calls.one c) hY |> fun h' => by simpa [Nat.add_comm] using h'⟩

/-- A letter `P` whose call makes `n` nested calls on `X0` and leaves tokens `G` in front of the result. -/
theorem safe_port {X0 P : Tape} (hs : Safe X0) (G : List Tok) (n : Nat)
    (h : ∀ X1, Calls n X0 X1 → Call P (W G X1)) : Safe P := by
  intro k
  cases k with
  | zero => exact ⟨P, .zero P⟩
  | succ k =>
    obtain ⟨J, G', hg⟩ := H3919.gears G k
    obtain ⟨Y, hY⟩ := hs (n + J)
    obtain ⟨X1, h1, h2⟩ := Calls.split hY
    exact ⟨_, Calls.trans (Calls.one (h X1 h1)) (hg _ _ h2) |> fun h' => by simpa [Nat.add_comm] using h'⟩

theorem safe_blank : Safe blank := fun k => by
  obtain ⟨Y, _, h⟩ := blank_calls k k (Nat.le_refl k)
  exact ⟨Y, h⟩

theorem safe_row (ts : List Tok) : Safe (R ts) := safe_blank.gears ts

theorem safeZ {X : Tape} (h : Safe (app [true] X)) : Safe (app [false] X) := Safe.back (l_Z X) h

theorem calls_one {X Y : Tape} (h : Calls 1 X Y) : Call X Y := by
  cases h with
  | succ c h => cases h with
    | zero => exact c

theorem calls_two {X Y : Tape} (h : Calls 2 X Y) : ∃ Z, Call X Z ∧ Call Z Y := by
  obtain ⟨Z, h1, h2⟩ := Calls.split (m := 1) (n := 1) h
  exact ⟨Z, calls_one h1, calls_one h2⟩

theorem calls_four {X Y : Tape} (h : Calls 4 X Y) : ∃ Z1 Z2 Z3, Call X Z1 ∧ Call Z1 Z2 ∧ Call Z2 Z3 ∧ Call Z3 Y := by
  obtain ⟨Z2, h1, h2⟩ := Calls.split (m := 2) (n := 2) h
  obtain ⟨Z1, c1, c2⟩ := calls_two h1
  obtain ⟨Z3, c3, c4⟩ := calls_two h2
  exact ⟨Z1, Z2, Z3, c1, c2, c3, c4⟩

/-! Re-reading a run of `110`, and the tokens the ports leave. -/

theorem run (m : Nat) (X : Tape) :
    rep (m + 1) [true, true, false] X = app [true, true] (rep m [false, true, true] (app [false] X)) := by
  show app [true, true] (app [false] (rep m [true, true, false] X)) = _
  rw [rep_rotate m [false] [true, true, false] [false, true, true] rfl X]

theorem outP (m : Nat) (X : Tape) :
    W (.D :: .dg 2 :: List.replicate m (.dg 1)) X = app [true, false, true, false, true, true, false] (rep m [false, true, false] X) := by
  show app [true, false, true, false] (app [true, true, false] (W (List.replicate m (.dg 1)) X)) = _
  rw [W_rep]; rfl

theorem outO (m : Nat) (X : Tape) :
    W (.dg 0 :: .dg 1 :: List.replicate m (.dg 1)) X = app [true, false, false, false, true, false] (rep m [false, true, false] X) := by
  show app [true, false, false] (app [false, true, false] (W (List.replicate m (.dg 1)) X)) = _
  rw [W_rep]; rfl

/-- The defect `10` or `1` in front of `m` copies of `110` and a row. -/
abbrev Yb (m : Nat) (ts : List Tok) : Tape := rep m [true, true, false] (R ts)

theorem hrun (m : Nat) (X : Tape) :
    app [true, false] (rep (m + 1) [true, true, false] X) = app [true, false, true, true] (rep m [false, true, true] (app [false] X)) := by
  rw [run]; rfl

theorem orun (m : Nat) (X : Tape) :
    app [true] (rep (m + 1) [true, true, false] X) = app [true, true, true] (rep m [false, true, true] (app [false] X)) := by
  rw [run]; rfl

theorem shift (m : Nat) (Y : Tape) : rep (m + 1) [false, true, true] Y = rep m [false, true, true] (app [false, true, true] Y) :=
  (rep_app_comm m _ Y).symm

/-- **One defect is harmless**: any number of calls on a row of tokens with the defect `10` or `1` (and so `0`), even in
front of a run of `110`, returns. -/
theorem main : ∀ (ts : List Tok) (m : Nat), Safe (app [true, false] (Yb m ts)) ∧ Safe (app [true] (Yb m ts))
  | [], 0 => by
    have e1 : app [true, false] (Yb 0 []) = W [.dg 0] blank := by
      show cons true (cons false blank) = cons true (cons false (cons false blank)); simp only [← blank_eq]
    have e2 : app [true] (Yb 0 []) = W [.dg 0] blank := by
      show cons true blank = cons true (cons false (cons false blank)); simp only [← blank_eq]
    rw [e1, e2]; exact ⟨safe_row _, safe_row _⟩
  | [], 1 => by
    have e1 : app [true, false] (Yb 1 []) = app [true, false, true, true, false, false, false] blank := by
      show app [true, false, true, true] (app [false] blank) = app [true, false, true, true] (app [false, false, false] blank)
      simp only [app, ← blank_eq]
    have e2 : app [true] (Yb 1 []) = app [true, true, true, false, false, false] blank := by
      show app [true, true, true] (app [false] blank) = app [true, true, true] (app [false, false, false] blank)
      simp only [app, ← blank_eq]
    rw [e1, e2]
    exact ⟨safe_port safe_blank [.D, .dg 2] 1 fun X1 h => l_PB0 _ X1 (calls_one h),
      safe_port safe_blank [.dg 0, .dg 1] 1 fun X1 h => l_OB0 _ X1 (calls_one h)⟩
  | [], m + 2 => by
    have e0 : app [false] (R []) = app [false, false, false] blank := by
      show app [false] blank = app [false, false, false] blank; simp only [app, ← blank_eq]
    have e1 : app [true, false] (Yb (m + 2) []) =
        app [true, false, true, true] (rep m [false, true, true] (app [false, true, true, false, false, false] blank)) := by
      rw [Yb, hrun, shift, e0]; rfl
    have e2 : app [true] (Yb (m + 2) []) =
        app [true, true, true] (rep m [false, true, true] (app [false, true, true, false, false, false] blank)) := by
      rw [Yb, orun, shift, e0]; rfl
    rw [e1, e2]
    refine ⟨safe_port safe_blank (.D :: .dg 2 :: List.replicate m (.dg 1) ++ [.dg 1]) 1 fun X1 h => ?_,
      safe_port safe_blank (.dg 0 :: .dg 1 :: List.replicate m (.dg 1) ++ [.dg 1]) 1 fun X1 h => ?_⟩
    · rw [W_append, outP]; exact l_PBs m _ _ (calls_one h)
    · rw [W_append, outO]; exact l_OBs m _ _ (calls_one h)
  | .dg 2 :: r, m => by
    have ih := main r (m + 1)
    have e : Yb m (.dg 2 :: r) = Yb (m + 1) r := rep_app_comm m [true, true, false] (R r)
    rw [e]; exact ih
  | .D :: r, m => by
    have ih := main r 0
    match m with
    | 0 =>
      exact ⟨ih.1.gears [.D], ih.1.gears [.dg 2]⟩
    | m + 1 =>
      rw [Yb, hrun, orun]
      exact ⟨safe_port ih.1 (.D :: .dg 2 :: List.replicate m (.dg 1)) 1 fun X1 h => by
          rw [outP]; exact l_Pm m _ _ (calls_one h),
        safe_port ih.1 (.dg 0 :: .dg 1 :: List.replicate m (.dg 1)) 1 fun X1 h => by
          rw [outO]; exact l_Om m _ _ (calls_one h)⟩
  | .dg 0 :: r, m => by
    have ih := main r 0
    have hz := safeZ ih.2
    match m with
    | 0 =>
      exact ⟨hz.gears [.D], hz.gears [.dg 2]⟩
    | m + 1 =>
      rw [Yb, hrun, orun]
      exact ⟨safe_port hz (.D :: .dg 2 :: List.replicate m (.dg 1)) 1 fun X1 h => by
          rw [outP]; exact l_Pm m _ _ (calls_one h),
        safe_port hz (.dg 0 :: .dg 1 :: List.replicate m (.dg 1)) 1 fun X1 h => by
          rw [outO]; exact l_Om m _ _ (calls_one h)⟩
  | .dg 1 :: r, 0 => by
    have ih := main r 0
    exact ⟨ih.1.gears [.dg 0], (safe_row r).gears [.D]⟩
  | .dg 1 :: r, 1 => by
    refine ⟨safe_port (safe_row r) [.D, .D] 4 fun X4 h => ?_, safe_port (safe_row r) [.dg 0, .D] 2 fun X2 h => ?_⟩
    · obtain ⟨X1, X2, X3, c1, c2, c3, c4⟩ := calls_four h
      exact l_Q0 _ X1 X2 X3 X4 c1 c2 c3 c4
    · obtain ⟨X1, c1, c2⟩ := calls_two h
      exact l_OQ0 _ X1 X2 c1 c2
  | .dg 1 :: r, m + 2 => by
    rw [Yb, hrun, orun, shift]
    refine ⟨safe_port (safe_row r) (.D :: .dg 2 :: List.replicate m (.dg 1) ++ [.D]) 2 fun X2 h => ?_,
      safe_port (safe_row r) (.dg 0 :: .dg 1 :: List.replicate m (.dg 1) ++ [.D]) 2 fun X2 h => ?_⟩
    · obtain ⟨X1, c1, c2⟩ := calls_two h
      rw [W_append, outP]; exact l_Qs m _ X1 X2 c1 c2
    · obtain ⟨X1, c1, c2⟩ := calls_two h
      rw [W_append, outO]; exact l_OQs m _ X1 X2 c1 c2

/-- A round word of the expected shape: tokens, at most one defect (`10`, `0` or `1`), tokens, blank tape. -/
def Shape (w : Tape) : Prop :=
  ∃ (G ts : List Tok) (d : List Bool), (d = [] ∨ d = [true, false] ∨ d = [false] ∨ d = [true]) ∧ w = W G (app d (R ts))

theorem shape_safe {w : Tape} (h : Shape w) : Safe w := by
  obtain ⟨G, ts, d, hd, rfl⟩ := h
  apply Safe.gears
  rcases hd with rfl | rfl | rfl | rfl
  · exact safe_row ts
  · exact (main ts 0).1
  · exact safeZ (main ts 0).2
  · exact (main ts 0).2

/-- **Conditional theorem**: if every round word has the expected shape, the machine never halts. -/
theorem never_halts_of_shape (H : ∀ k w, Orbit k w → Shape w) : ¬ HaltsFromBlank := by
  apply not_halts_of_rounds
  intro k
  induction k with
  | zero => exact ⟨blank, .zero⟩
  | succ k ih =>
    obtain ⟨w, o⟩ := ih
    obtain ⟨Y, hY⟩ := shape_safe (H k w o) 1
    exact ⟨_, .succ o (calls_one hY)⟩

end H3919

#print axioms H3919.never_halts_of_shape
