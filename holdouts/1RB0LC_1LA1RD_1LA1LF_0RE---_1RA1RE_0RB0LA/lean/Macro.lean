import Machine

/-!
# 1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA: the sweeps over runs of `01`

The tape is a list of tokens `t_k = (01)^k 0`.  A sweep to the right in state `A`, with `011` just behind the head,
crosses a token `t_k` with `k = 3j + 2` and leaves `v_k = (01)^(k-1) 111` behind it, again with `011` behind the head
(`rsweep_tok`, `32 j + 5` steps).  A sweep to the left in state `A` turns each `01` into `10` and each `111` into
`010`, so it turns `v_k` into `w_k = (10)^(k-1) 010` (`lsweep_tok`, `6 j + 5` steps).  The two sweeps cross any list
of such tokens (`rsweep`, `lsweep`), and `010 w_k = t_k 010` (`wt`): a round trip gives the token list back,
shifted.  Left words are written nearest cell first, as everywhere in the library.
-/

namespace H124153

open TM

/-- `n` copies of the word `w`, as a list. -/
def pw : Nat → List Bool → List Bool
  | 0, _ => []
  | n + 1, w => w ++ pw n w

/-- `010101`. -/
abbrev w6 : List Bool := [false, true, false, true, false, true]

/-- The token `t_(3j+2) = (01)^(3j+2) 0`. -/
def tk (j : Nat) : List Bool := pw j w6 ++ [false, true, false, true, false]

/-- `v_(3j+2) = (01)^(3j+1) 111` as it lies on the left of the head (nearest cell first). -/
def vrev (j : Nat) : List Bool := [true, true, true, true, false] ++ pw j [true, false, true, false, true, false]

/-- `w_(3j+2) = (10)^(3j+1) 010`. -/
def wk (j : Nat) : List Bool := pw (3 * j + 1) [true, false] ++ [false, true, false]

/-- A list of tokens `t_(3j+2)`, one for each `j` of the list, in reading order. -/
def tT : List Nat → List Bool
  | [] => []
  | j :: js => tk j ++ tT js

/-- The same tokens after a sweep to the right, as they lie on the left of the head (nearest cell first). -/
def tV : List Nat → List Bool
  | [] => []
  | j :: js => tV js ++ vrev j

/-- The same tokens after the sweep back to the left, in reading order. -/
def tW : List Nat → List Bool
  | [] => []
  | j :: js => wk j ++ tW js

/-- Steps of a sweep to the right over `tT js`. -/
def rcost : List Nat → Nat
  | [] => 0
  | j :: js => (32 * j + 5) + rcost js

/-- Steps of a sweep to the left over `tV js`. -/
def lcost : List Nat → Nat
  | [] => 0
  | j :: js => (6 * j + 5) + lcost js

theorem app_pw (n : Nat) (w x : List Bool) (R : Tape) : app (pw n w ++ x) R = rep n w (app x R) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pw, List.append_assoc, ← app_app, ih, rep_succ]

theorem app_pw' (n : Nat) (w : List Bool) (R : Tape) : app (pw n w) R = rep n w R := by
  have := app_pw n w [] R; simpa using this

theorem pw_three (j : Nat) : [true, false] ++ pw j [true, false, true, false, true, false] = pw (3 * j + 1) [true, false] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : 3 * (j + 1) + 1 = (3 * j + 1) + 3 := by omega
    rw [e]
    have h3 : ∀ n, pw (n + 3) [true, false] = [true, false, true, false, true, false] ++ pw n [true, false] := by
      intro n; simp [pw]
    rw [h3, ← ih]; simp [pw]

/-- One token to the right: `011 A> t_k` becomes `v_k 011 A>`. -/
theorem rsweep_tok (j : Nat) (L R : Tape) :
    steps (32 * j + 5) ⟨app [true, true, false] L, app (tk j) R, .A⟩
      = some ⟨app [true, true, false] (app (vrev j) L), R, .A⟩ := by
  have c0 : ∀ L R : Tape, steps 32 ⟨app [true, true, false] L, app w6 R, .A⟩
      = some ⟨app [true, true, false] (app [true, false, true, false, true, false] L), R, .A⟩ := fun _ _ => rfl
  have c1 : ∀ L R : Tape, steps 5 ⟨app [true, true, false] L, app [false, true, false, true, false] R, .A⟩
      = some ⟨app [true, true, false] (app [true, true, true, true, false] L), R, .A⟩ := fun _ _ => rfl
  have h0 := cross_r trans c0 j L (app [false, true, false, true, false] R)
  have h1 := c1 (rep j [true, false, true, false, true, false] L) R
  have h := steps_seq trans h0 h1
  rw [tk, app_pw, vrev, ← app_app, app_pw']
  exact steps_congr trans (a := j * 32 + 5) (by omega) h

/-- A list of tokens to the right. -/
theorem rsweep (js : List Nat) : ∀ L R : Tape,
    steps (rcost js) ⟨app [true, true, false] L, app (tT js) R, .A⟩
      = some ⟨app [true, true, false] (app (tV js) L), R, .A⟩ := by
  induction js with
  | nil => intro L R; rfl
  | cons j js ih =>
    intro L R
    have h0 := rsweep_tok j L (app (tT js) R)
    have h1 := ih (app (vrev j) L) R
    rw [tT, tV, rcost, ← app_app, ← app_app]
    exact steps_seq trans h0 h1

/-- One token to the left (the head on the last cell of `v_k`): `v_k <A` becomes `<A w_k`. -/
theorem lsweep_tok (j : Nat) (L R : Tape) :
    steps (6 * j + 5) (lcfg (app (vrev j) L) R .A) = some (lcfg L (app (wk j) R) .A) := by
  have c0 : ∀ L R : Tape, steps 3 (lcfg (app [true, true, true] L) R .A)
      = some (lcfg L (app [false, true, false] R) .A) := fun _ _ => rfl
  have c1 : ∀ L R : Tape, steps 2 (lcfg (app [true, false] L) (app [] R) .A)
      = some (lcfg L (app [] (app [true, false] R)) .A) := fun _ _ => rfl
  have h1 := cross_ml trans c1 (3 * j + 1) L (app [false, true, false] R)
  have h0 := c0 (rep (3 * j + 1) [true, false] L) R
  have h := steps_seq trans h0 h1
  have e : app (vrev j) L = app [true, true, true] (rep (3 * j + 1) [true, false] L) := by
    rw [← app_pw', ← pw_three, app_app]; rfl
  rw [e, wk, app_pw]
  exact steps_congr trans (a := 3 + (3 * j + 1) * 2) (by omega) h

/-- A list of tokens to the left. -/
theorem lsweep (js : List Nat) : ∀ L R : Tape,
    steps (lcost js) (lcfg (app (tV js) L) R .A) = some (lcfg L (app (tW js) R) .A) := by
  induction js with
  | nil => intro L R; rfl
  | cons j js ih =>
    intro L R
    have h0 := ih (app (vrev j) L) R
    have h1 := lsweep_tok j L (app (tW js) R)
    rw [tV, tW, lcost, ← app_app, ← app_app]
    exact steps_congr trans (a := lcost js + (6 * j + 5)) (by omega) (steps_seq trans h0 h1)

/-- `010 w_k = t_k 010`. -/
theorem wt_tok (j : Nat) : [false, true, false] ++ wk j = tk j ++ [false, true, false] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : 3 * (j + 1) + 1 = (3 * j + 1) + 3 := by omega
    have h3 : ∀ n, pw (n + 3) [true, false] = [true, false, true, false, true, false] ++ pw n [true, false] := by
      intro n; simp [pw]
    simp only [wk, tk, e, h3] at ih ⊢
    simp only [pw]
    have := congrArg (fun x => [false, true, false, true, false, true] ++ x) ih
    simp at this ⊢
    exact this

/-- After a round trip the token list is the same, shifted: `010 tW js = tT js 010`. -/
theorem wt (js : List Nat) (R : Tape) :
    app [false, true, false] (app (tW js) R) = app (tT js) (app [false, true, false] R) := by
  induction js generalizing R with
  | nil => rfl
  | cons j js ih =>
    rw [tW, tT, ← app_app, app_app [false, true, false], wt_tok, ← app_app, ih, app_app]

end H124153
