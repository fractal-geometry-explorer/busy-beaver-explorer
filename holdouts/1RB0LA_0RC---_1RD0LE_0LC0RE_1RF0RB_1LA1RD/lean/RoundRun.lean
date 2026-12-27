import Safe
import Timed
import TM.RLE

/-!
# Whole rounds at once: a proved simulator

`go` makes `k` calls on a word, letter by letter: a doubler or a digit takes all its calls in closed form (`calls_D`,
`calls_digit`), a port takes one call by the rule of `Timed.lean` and the rest as the tokens it leaves, a `0` becomes `1`.
The numbers of calls are natural numbers of any size. `rounds` repeats this round after round and adds up a lower bound
on the steps: one step for every call, nested calls included. `rounds_sound`: the number it returns is a number of
steps the machine makes from blank tape without a halt. A word with no rule only stops the count.
-/

namespace H3919

open TM

/-- `k` calls one after the other turn `w` into `w'` and take at least `S` steps. -/
inductive CallsT : Nat → Nat → Tape → Tape → Prop
  | zero (w : Tape) : CallsT 0 0 w w
  | succ {a T S k : Nat} {w w₁ w₂ : Tape} : CallT a w w₁ → CallsT T k w₁ w₂ → S ≤ a + T → CallsT S (k + 1) w w₂

theorem CallT.mono {a b : Nat} {w w' : Tape} (h : CallT a w w') (hb : b ≤ a) : CallT b w w' := fun c L => by
  obtain ⟨t, h1, h2⟩ := h c L
  exact ⟨t, by omega, h2⟩

theorem CallsT.mono {S S' k : Nat} {w w' : Tape} (h : CallsT S k w w') (hb : S' ≤ S) : CallsT S' k w w' := by
  cases h with
  | zero => obtain rfl : S' = 0 := by omega
            exact .zero _
  | succ c r hs => exact .succ c r (by omega)

theorem CallsT.split : ∀ {m n S : Nat} {u w : Tape}, CallsT S (m + n) u w →
    ∃ v S1 S2, CallsT S1 m u v ∧ CallsT S2 n v w ∧ S ≤ S1 + S2
  | 0, n, S, u, w, h => ⟨u, 0, S, .zero u, by simpa using h, by omega⟩
  | m + 1, n, S, u, w, h => by
    rw [Nat.add_right_comm] at h
    cases h with
    | succ c h' hs =>
      obtain ⟨v, S1, S2, h1, h2, h3⟩ := CallsT.split h'
      exact ⟨v, _, S2, .succ c h1 (Nat.le_refl _), h2, by omega⟩

theorem CallsT.one {S : Nat} {w w' : Tape} (h : CallsT S 1 w w') : CallT S w w' := by
  cases h with
  | succ c r hs => cases r with
    | zero => exact c.mono (by omega)

theorem CallsT.two {S : Nat} {u w : Tape} (h : CallsT S 2 u w) :
    ∃ v S1 S2, CallT S1 u v ∧ CallT S2 v w ∧ S ≤ S1 + S2 := by
  obtain ⟨v, S1, S2, h1, h2, h3⟩ := CallsT.split (m := 1) (n := 1) h
  exact ⟨v, S1, S2, h1.one, h2.one, h3⟩

/-! ## Tokens -/

theorem callsT_D : ∀ (k : Nat) {S : Nat} {X Y : Tape}, CallsT S (2 * k) X Y →
    CallsT (S + k) k (app [true, false, true, false] X) (app [true, false, true, false] Y)
  | 0, S, X, Y, h => by cases h; exact .zero _
  | k + 1, S, X, Y, h => by
    have h' : CallsT S (2 + 2 * k) X Y := by simpa [Nat.mul_succ, Nat.add_comm] using h
    obtain ⟨Z, S1, S2, h1, h2, h3⟩ := CallsT.split h'
    obtain ⟨V, a, b, c1, c2, c3⟩ := h1.two
    exact .succ (l_DT _ _ _ c1 c2) (callsT_D k h2) (by omega)

theorem digit_oneT (i : Fin 3) {S : Nat} {X Y : Tape} (h : CallsT S (pass1 i) X Y) :
    CallT (S + 1) (app (digit i) X) (app (digit (i + 1)) Y) := by
  match i, h with
  | 0, h => exact l_aT _ _ h.one
  | 1, h => cases h with
    | zero => exact l_cT _
  | 2, h => exact l_bT _ _ h.one

theorem callsT_digit : ∀ (k : Nat) (i : Fin 3) {S : Nat} {X Y : Tape}, CallsT S (pass i k) X Y →
    CallsT (S + k) k (app (digit i) X) (app (digit (adv i k)) Y)
  | 0, i, S, X, Y, h => by cases h; exact .zero _
  | k + 1, i, S, X, Y, h => by
    obtain ⟨Z, S1, S2, h1, h2, h3⟩ := CallsT.split (m := pass1 i) (n := pass (i + 1) k) h
    exact .succ (digit_oneT i h1) (callsT_digit k (i + 1) h2) (by omega)

theorem pass_turn (i : Fin 3) (k : Nat) : pass i (k + 3) = 2 + pass i k ∧ adv i (k + 3) = adv i k := by
  match i with
  | 0 => exact ⟨by show 1 + (0 + (1 + pass 0 k)) = _; omega, rfl⟩
  | 1 => exact ⟨by show 0 + (1 + (1 + pass 1 k)) = _; omega, rfl⟩
  | 2 => exact ⟨by show 1 + (1 + (0 + pass 2 k)) = _; omega, rfl⟩

theorem pass_div (i : Fin 3) (r : Nat) : ∀ q : Nat, pass i (r + 3 * q) = 2 * q + pass i r ∧ adv i (r + 3 * q) = adv i r
  | 0 => ⟨by simp, rfl⟩
  | q + 1 => by
    have h1 := pass_turn i (r + 3 * q)
    have h2 := pass_div i r q
    rw [show r + 3 * (q + 1) = r + 3 * q + 3 by omega]
    exact ⟨by rw [h1.1, h2.1]; omega, by rw [h1.2, h2.2]⟩

/-- Calls passed on by `k` calls on a token, and the token they leave. -/
@[inline] def tk (t : Tok) (k : Nat) : Nat × Tok :=
  match t with
  | .D => (2 * k, .D)
  | .dg i =>
    let r := k % 3
    let q := 2 * (k / 3)
    match i with
    | 0 => if r = 0 then (q, .dg 0) else if r = 1 then (q + 1, .dg 1) else (q + 1, .dg 2)
    | 1 => if r = 0 then (q, .dg 1) else if r = 1 then (q, .dg 2) else (q + 1, .dg 0)
    | 2 => if r = 0 then (q, .dg 2) else if r = 1 then (q + 1, .dg 0) else (q + 2, .dg 1)

theorem tk_digit (i : Fin 3) (k : Nat) : tk (.dg i) k = (2 * (k / 3) + pass i (k % 3), .dg (adv i (k % 3))) := by
  have h : k % 3 < 3 := Nat.mod_lt _ (by decide)
  unfold tk
  dsimp only
  generalize k % 3 = r at h ⊢
  match i, r, h with
  | 0, 0, _ => rfl
  | 0, 1, _ => rfl
  | 0, 2, _ => rfl
  | 1, 0, _ => rfl
  | 1, 1, _ => rfl
  | 1, 2, _ => rfl
  | 2, 0, _ => rfl
  | 2, 1, _ => rfl
  | 2, 2, _ => rfl

theorem tk_sound (t : Tok) (k : Nat) {S : Nat} {X Y : Tape} (h : CallsT S (tk t k).1 X Y) :
    CallsT (S + k) k (app (tok t) X) (app (tok (tk t k).2) Y) := by
  cases t with
  | D => exact callsT_D k h
  | dg i =>
    have e := pass_div i (k % 3) (k / 3)
    rw [Nat.mod_add_div] at e
    rw [tk_digit] at h ⊢
    dsimp only at h ⊢
    rw [← e.1] at h
    rw [← e.2]
    exact callsT_digit k i h

/-- The cells of a token, put reversed in front of `out`. -/
@[inline] def outT (t : Tok) (out : List Bool) : List Bool :=
  match t with
  | .D => false :: true :: false :: true :: out
  | .dg 0 => false :: false :: true :: out
  | .dg 1 => false :: true :: false :: out
  | .dg 2 => false :: true :: true :: out

theorem outT_eq (t : Tok) (out : List Bool) : outT t out = (tok t).reverse ++ out := by
  match t with
  | .D => rfl
  | .dg 0 => rfl
  | .dg 1 => rfl
  | .dg 2 => rfl

/-- `k` calls on a row of tokens: the cells left (reversed, in front of `out`), the calls passed on, the step count. -/
def runG : List Tok → Nat → List Bool → Nat → List Bool × Nat × Nat
  | [], k, out, T => (out, k, T)
  | t :: G, k, out, T => let p := tk t k; runG G p.1 (outT p.2 out) (T + k)

theorem runG_sound : ∀ (G : List Tok) (k : Nat) (out : List Bool) (T : Nat), ∃ o T1,
    (runG G k out T).1 = o.reverse ++ out ∧ (runG G k out T).2.2 = T + T1 ∧
    ∀ S X Y, CallsT S (runG G k out T).2.1 X Y → CallsT (S + T1) k (W G X) (app o Y)
  | [], k, out, T => ⟨[], 0, rfl, rfl, fun S X Y h => h⟩
  | t :: G, k, out, T => by
    obtain ⟨o, T1, h1, h2, h3⟩ := runG_sound G (tk t k).1 (outT (tk t k).2 out) (T + k)
    refine ⟨tok (tk t k).2 ++ o, k + T1, ?_, by show (runG G _ _ _).2.2 = _; omega, fun S X Y h => ?_⟩
    · show (runG G _ _ _).1 = _
      rw [h1, outT_eq, List.reverse_append, List.append_assoc]
    · have := tk_sound t k (h3 S X Y h)
      rw [← app_app]
      exact this.mono (by omega)

/-! ## Ports -/

/-- A port `P` whose one call makes `n` nested calls on `X` and leaves the tokens `G`. -/
def Port (P : Tape) (G : List Tok) (n : Nat) (X : Tape) : Prop :=
  ∀ S X1, CallsT S n X X1 → CallT (S + 1) P (W G X1)

/-- Strip blocks `011`. -/
def strip : List Bool → Nat → Nat × List Bool
  | false :: true :: true :: r, m => strip r (m + 1)
  | r, m => (m, r)

theorem strip_sound (r : List Bool) (m : Nat) (X : Tape) :
    rep m [false, true, true] (app r X) = rep (strip r m).1 [false, true, true] (app (strip r m).2 X) := by
  fun_induction strip r m with
  | case1 r m ih => rw [← ih]; exact rep_app_comm m _ _
  | case2 => rfl

/-- Four blank cells more when fewer than four are left. -/
def pad : List Bool → List Bool
  | r@(_ :: _ :: _ :: _ :: _) => r
  | r => r ++ [false, false, false, false]

theorem app_zeros4 (r : List Bool) : app (r ++ [false, false, false, false]) blank = app r blank := by
  rw [← app_app]; simp only [app, ← blank_eq]

theorem pad_sound (r : List Bool) : app (pad r) blank = app r blank := by
  unfold pad; split
  · rfl
  · exact app_zeros4 _

/-- The ports `1011(011)^m …`: tokens left, nested calls, the rest of the word. -/
def portP (r : List Bool) : Option (List Tok × Nat × List Bool) :=
  let p := strip r 0
  match pad p.2 with
  | false :: true :: false :: x => some (.D :: .dg 2 :: List.replicate p.1 (.dg 1), 1, x)
  | false :: false :: false :: x => some (.D :: .dg 2 :: List.replicate p.1 (.dg 1), 1, x)
  | false :: false :: true :: false :: x =>
    match p.1 with
    | 0 => some ([.D, .D], 4, x)
    | m + 1 => some (.D :: .dg 2 :: List.replicate m (.dg 1) ++ [.D], 2, x)
  | _ => none

/-- The ports `111(011)^m …`. -/
def portO (r : List Bool) : Option (List Tok × Nat × List Bool) :=
  let p := strip r 0
  match pad p.2 with
  | false :: true :: false :: x => some (.dg 0 :: .dg 1 :: List.replicate p.1 (.dg 1), 1, x)
  | false :: false :: false :: x => some (.dg 0 :: .dg 1 :: List.replicate p.1 (.dg 1), 1, x)
  | false :: false :: true :: false :: x =>
    match p.1 with
    | 0 => some ([.dg 0, .D], 2, x)
    | m + 1 => some (.dg 0 :: .dg 1 :: List.replicate m (.dg 1) ++ [.D], 2, x)
  | _ => none

theorem rep_snoc_tok (m : Nat) : List.replicate (m + 1) (Tok.dg 1) = List.replicate m (.dg 1) ++ [.dg 1] :=
  List.replicate_succ'

theorem port_word (r : List Bool) (P : List Bool) : app (P ++ r) blank =
    app P (rep (strip r 0).1 [false, true, true] (app (pad (strip r 0).2) blank)) := by
  rw [pad_sound, ← strip_sound, ← app_app]; rfl

theorem portP_sound {r x : List Bool} {G : List Tok} {n : Nat} (H : portP r = some (G, n, x)) :
    Port (app (true :: false :: true :: true :: r) blank) G n (app x blank) := by
  have e := port_word r [true, false, true, true]
  rw [show true :: false :: true :: true :: r = [true, false, true, true] ++ r from rfl, e]
  unfold portP at H
  dsimp only at H
  generalize (strip r 0).1 = M at H ⊢
  generalize pad (strip r 0).2 = q at H ⊢
  split at H
  · cases H; intro S X1 h
    rw [outP]; exact l_PmT M _ _ h.one
  · cases H; intro S X1 h
    cases M with
    | zero => exact l_PB0T _ _ h.one
    | succ m =>
      rw [rep_snoc_tok, show ∀ l : List Tok, Tok.D :: Tok.dg 2 :: (l ++ [.dg 1]) = (Tok.D :: Tok.dg 2 :: l) ++ [.dg 1] from fun _ => rfl,
        W_append, outP, shift]
      exact l_PBsT m _ _ h.one
  · split at H
    · cases H; intro S X1 h
      obtain ⟨Z2, a, b, h1, h2, h3⟩ := CallsT.split (m := 2) (n := 2) h
      obtain ⟨Z1, a1, a2, c1, c2, h4⟩ := h1.two
      obtain ⟨Z3, a3, a4, c3, c4, h5⟩ := h2.two
      exact (l_Q0T _ _ _ _ _ c1 c2 c3 c4).mono (by omega)
    · cases H; intro S X1 h
      obtain ⟨Z1, a1, a2, c1, c2, h4⟩ := h.two
      rw [show ∀ l : List Tok, Tok.D :: Tok.dg 2 :: l ++ [.D] = (Tok.D :: Tok.dg 2 :: l) ++ [.D] from fun _ => rfl,
        W_append, outP, shift]
      exact (l_QsT _ _ _ _ c1 c2).mono (by omega)
  · cases H

theorem portO_sound {r x : List Bool} {G : List Tok} {n : Nat} (H : portO r = some (G, n, x)) :
    Port (app (true :: true :: true :: r) blank) G n (app x blank) := by
  have e := port_word r [true, true, true]
  rw [show true :: true :: true :: r = [true, true, true] ++ r from rfl, e]
  unfold portO at H
  dsimp only at H
  generalize (strip r 0).1 = M at H ⊢
  generalize pad (strip r 0).2 = q at H ⊢
  split at H
  · cases H; intro S X1 h
    rw [outO]; exact l_OmT M _ _ h.one
  · cases H; intro S X1 h
    cases M with
    | zero => exact l_OB0T _ _ h.one
    | succ m =>
      rw [rep_snoc_tok, show ∀ l : List Tok, Tok.dg 0 :: Tok.dg 1 :: (l ++ [.dg 1]) = (Tok.dg 0 :: Tok.dg 1 :: l) ++ [.dg 1] from fun _ => rfl,
        W_append, outO, shift]
      exact l_OBsT m _ _ h.one
  · split at H
    · cases H; intro S X1 h
      obtain ⟨Z1, a1, a2, c1, c2, h4⟩ := h.two
      exact (l_OQ0T _ _ _ c1 c2).mono (by omega)
    · cases H; intro S X1 h
      obtain ⟨Z1, a1, a2, c1, c2, h4⟩ := h.two
      rw [show ∀ l : List Tok, Tok.dg 0 :: Tok.dg 1 :: l ++ [.D] = (Tok.dg 0 :: Tok.dg 1 :: l) ++ [.D] from fun _ => rfl,
        W_append, outO, shift]
      exact (l_OQsT _ _ _ _ c1 c2).mono (by omega)
  · cases H

/-- `k + 1` calls on a port: the first by the port's rule, the others on the tokens it leaves; what follows takes all
its calls in one go. -/
theorem port_calls {P X Y : Tape} {G : List Tok} {n k J S T1 : Nat} {o : List Bool} (hp : Port P G n X)
    (hg : ∀ S X Y, CallsT S J X Y → CallsT (S + T1) k (W G X) (app o Y)) (h : CallsT S (n + J) X Y) :
    CallsT (S + (T1 + 1)) (k + 1) P (app o Y) := by
  obtain ⟨Z, S1, S2, h1, h2, h3⟩ := CallsT.split h
  exact .succ (hp _ _ h1) (hg _ _ _ h2) (by omega)

/-! ## Rows of doublers and rows of digits -/

/-- Take the doublers in front: the rest of the word, the cells taken (reversed, in front of `out`), their number. -/
def dbls : List Bool → List Bool → Nat → List Bool × List Bool × Nat
  | true :: false :: true :: false :: r, out, n => dbls r (false :: true :: false :: true :: out) (n + 1)
  | w, out, n => (w, out, n)

theorem dbls_sound (w out : List Bool) (n : Nat) : ∃ o m, (dbls w out n).2.1 = o.reverse ++ out ∧
    (dbls w out n).2.2 = n + m ∧ ∀ k S Y, CallsT S (2 ^ m * k) (app (dbls w out n).1 blank) Y →
      CallsT (S + (2 ^ m * k - k)) k (app w blank) (app o Y) := by
  fun_induction dbls w out n with
  | case1 out n r ih =>
    obtain ⟨o, m, h1, h2, h3⟩ := ih
    refine ⟨[true, false, true, false] ++ o, m + 1, by rw [h1]; simp, by omega, fun k S Y h => ?_⟩
    have e : 2 ^ (m + 1) * k = 2 ^ m * (2 * k) := by rw [Nat.pow_succ, Nat.mul_assoc]
    rw [e] at h ⊢
    have h4 := callsT_D k (h3 (2 * k) S Y h)
    have h5 : 2 * k ≤ 2 ^ m * (2 * k) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos m)
    rw [← app_app]
    exact h4.mono (by omega)
  | case2 out n w => exact ⟨[], 0, rfl, rfl, fun k S Y h => by simpa using h⟩

/-- At most `f` digits in front with `k` calls: the rest of the word, the calls passed on, the cells left (reversed, in
front of `out`), and how many of the `f` were not used. -/
def digs : Nat → List Bool → Nat → List Bool → List Bool × Nat × List Bool × Nat
  | f + 1, true :: false :: false :: r, k, out => let p := tk (.dg 0) k; digs f r p.1 (outT p.2 out)
  | f + 1, false :: true :: false :: r, k, out => let p := tk (.dg 1) k; digs f r p.1 (outT p.2 out)
  | f + 1, true :: true :: false :: r, k, out => let p := tk (.dg 2) k; digs f r p.1 (outT p.2 out)
  | f, w, k, out => (w, k, out, f)

/-- `3 ^ f` calls on `f` digits change nothing and pass on `2 ^ f`, so `k` can be taken modulo `3 ^ f`. -/
def DigsOK (f : Nat) (w : List Bool) (k : Nat) (out : List Bool) (p : List Bool × Nat × List Bool × Nat) : Prop :=
  ∃ o n, f = n + p.2.2.2 ∧ p.2.2.1 = o.reverse ++ out ∧
    ∀ q S Y, CallsT S (2 ^ n * 3 ^ p.2.2.2 * q + p.2.1) (app p.1 blank) Y → CallsT S (3 ^ f * q + k) (app w blank) (app o Y)

theorem digs_step (i : Fin 3) {f : Nat} {r : List Bool} {k : Nat} {out : List Bool} {p : List Bool × Nat × List Bool × Nat}
    (h : DigsOK f r (tk (.dg i) k).1 (outT (tk (.dg i) k).2 out) p) : DigsOK (f + 1) (digit i ++ r) k out p := by
  obtain ⟨o, n, h1, h2, h3⟩ := h
  refine ⟨tok (tk (.dg i) k).2 ++ o, n + 1, by omega, ?_, fun q S Y h => ?_⟩
  · rw [h2, outT_eq, List.reverse_append, List.append_assoc]
  · have h4 := h3 (2 * q) S Y (by
      rwa [show 2 ^ n * 3 ^ p.2.2.2 * (2 * q) = 2 ^ (n + 1) * 3 ^ p.2.2.2 * q by
        rw [Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_comm]])
    have e : 3 ^ (f + 1) * q + k = k + 3 * (3 ^ f * q) := by
      rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm _ 3]; omega
    have e1 := pass_div i k (3 ^ f * q)
    have e2 := pass_div i (k % 3) (k / 3)
    rw [Nat.mod_add_div] at e2
    have e3 : 3 ^ f * (2 * q) + (tk (.dg i) k).1 = pass i (k + 3 * (3 ^ f * q)) := by
      rw [e1.1, Nat.mul_left_comm, e2.1, tk_digit]
    rw [e3] at h4
    have h5 := callsT_digit _ i h4
    rw [e, ← app_app, ← app_app]
    have e4 : tok (tk (.dg i) k).2 = digit (adv i (k + 3 * (3 ^ f * q))) := by
      rw [e1.2, e2.2, tk_digit]; rfl
    rw [e4]
    exact h5.mono (by omega)

theorem digs_sound (f : Nat) (w : List Bool) (k : Nat) (out : List Bool) : DigsOK f w k out (digs f w k out) := by
  fun_induction digs f w k out with
  | case1 _ _ _ _ _ ih => exact digs_step 0 ih
  | case2 _ _ _ _ _ ih => exact digs_step 1 ih
  | case3 _ _ _ _ _ ih => exact digs_step 2 ih
  | case4 f w k out => exact ⟨[], 0, by simp, rfl, fun q S Y h => by simpa using h⟩

/-! ## The calls on a word -/

/-- `k` calls on the word `w` in front of blank tape. Returns the word left, reversed, in front of `out`, and `T` plus a
lower bound on the steps; `none` if no rule fits or the fuel runs out. -/
def go : Nat → List Bool → Nat → List Bool → Nat → Option (List Bool × Nat)
  | 0, _, _, _, _ => none
  | f + 1, w, k, out, T =>
    if k = 0 then some (w.reverseAux out, T) else
    let digits := fun (_ : Unit) =>
      let p := digs 39 w (k % 4052555153018976267) out
      go f p.1 (2 ^ (39 - p.2.2.2) * 3 ^ p.2.2.2 * (k / 4052555153018976267) + p.2.1) p.2.2.1 T
    match w with
    | true :: false :: true :: false :: _ =>
      let p := dbls w out 0
      let k' := k <<< p.2.2
      go f p.1 k' p.2.1 (T + (k' - k))
    | true :: false :: false :: _ => digits ()
    | false :: true :: false :: _ => digits ()
    | true :: true :: false :: _ => digits ()
    | true :: false :: true :: true :: r =>
      match portP r with
      | none => none
      | some (G, n, x) => let p := runG G (k - 1) out T; go f x (n + p.2.1) p.1 (p.2.2 + 1)
    | true :: true :: true :: r =>
      match portO r with
      | none => none
      | some (G, n, x) => let p := runG G (k - 1) out T; go f x (n + p.2.1) p.1 (p.2.2 + 1)
    | false :: r => go f (true :: r) (k - 1) out (T + 1)
    | w => go f (w ++ [false, false, false, false]) k out T

/-- What `go` returns, said of the machine. -/
def Good (w : List Bool) (k : Nat) (out : List Bool) (T : Nat) (p : List Bool × Nat) : Prop :=
  ∃ o T1, p.1 = o.reverse ++ out ∧ p.2 = T + T1 ∧ CallsT T1 k (app w blank) (app o blank)

theorem good_digs {w : List Bool} {k : Nat} {out : List Bool} {T : Nat} {p : List Bool × Nat}
    (h : Good (digs 39 w (k % 4052555153018976267) out).1
      (2 ^ (39 - (digs 39 w (k % 4052555153018976267) out).2.2.2) * 3 ^ (digs 39 w (k % 4052555153018976267) out).2.2.2 *
        (k / 4052555153018976267) + (digs 39 w (k % 4052555153018976267) out).2.1)
      (digs 39 w (k % 4052555153018976267) out).2.2.1 T p) : Good w k out T p := by
  obtain ⟨o, T1, h1, h2, h3⟩ := h
  obtain ⟨o', n, g1, g2, g3⟩ := digs_sound 39 w (k % 4052555153018976267) out
  rw [show 39 - (digs 39 w (k % 4052555153018976267) out).2.2.2 = n by omega] at h3
  have h4 := g3 _ _ _ h3
  rw [show (3 : Nat) ^ 39 = 4052555153018976267 by decide, Nat.div_add_mod, app_app] at h4
  exact ⟨o' ++ o, T1, by rw [h1, g2, List.reverse_append, List.append_assoc], h2, h4⟩

theorem good_dbls {w : List Bool} {k : Nat} {out : List Bool} {T : Nat} {p : List Bool × Nat}
    (h : Good (dbls w out 0).1 (k <<< (dbls w out 0).2.2) (dbls w out 0).2.1 (T + (k <<< (dbls w out 0).2.2 - k)) p) :
    Good w k out T p := by
  obtain ⟨o, T1, h1, h2, h3⟩ := h
  obtain ⟨o', n, g1, g2, g3⟩ := dbls_sound w out 0
  rw [Nat.zero_add] at g2
  rw [g2, Nat.shiftLeft_eq, Nat.mul_comm] at h2 h3
  have h4 := g3 _ _ _ h3
  rw [app_app] at h4
  exact ⟨o' ++ o, _, by rw [h1, g1, List.reverse_append, List.append_assoc], by omega, h4⟩

theorem good_port {w x : List Bool} {G : List Tok} {n k : Nat} {out : List Bool} {T : Nat} {p : List Bool × Nat}
    (hk : ¬ k = 0) (hp : Port (app w blank) G n (app x blank))
    (h : Good x (n + (runG G (k - 1) out T).2.1) (runG G (k - 1) out T).1 ((runG G (k - 1) out T).2.2 + 1) p) :
    Good w k out T p := by
  obtain ⟨o, T1, h1, h2, h3⟩ := h
  obtain ⟨o', T2, g1, g2, g3⟩ := runG_sound G (k - 1) out T
  refine ⟨o' ++ o, T1 + (T2 + 1), ?_, by omega, ?_⟩
  · rw [h1, g1, List.reverse_append, List.append_assoc]
  · have := port_calls hp g3 h3
    rw [← app_app]
    rwa [Nat.sub_add_cancel (by omega)] at this

theorem go_sound : ∀ (f : Nat) (w : List Bool) (k : Nat) (out : List Bool) (T : Nat) (p : List Bool × Nat),
    go f w k out T = some p → Good w k out T p
  | 0, _, _, _, _, _, H => by cases H
  | f + 1, w, k, out, T, p, H => by
    unfold go at H
    split at H
    · rename_i hk
      subst hk
      cases H
      exact ⟨w, 0, List.reverseAux_eq, rfl, .zero _⟩
    · rename_i hk
      split at H
      · exact good_dbls (go_sound f _ _ _ _ _ H)
      · exact good_digs (go_sound f _ _ _ _ _ H)
      · exact good_digs (go_sound f _ _ _ _ _ H)
      · exact good_digs (go_sound f _ _ _ _ _ H)
      · split at H
        · cases H
        · rename_i hp; exact good_port hk (portP_sound hp) (go_sound f _ _ _ _ _ H)
      · split at H
        · cases H
        · rename_i hp; exact good_port hk (portO_sound hp) (go_sound f _ _ _ _ _ H)
      · obtain ⟨o, T1, h1, h2, h3⟩ := go_sound f _ _ _ _ _ H
        refine ⟨o, T1 + 1, h1, by omega, ?_⟩
        have := CallsT.succ (S := T1 + 1) (l_ZT (app _ blank)) h3 (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at this
      · obtain ⟨o, T1, h1, h2, h3⟩ := go_sound f _ _ _ _ _ H
        rw [app_zeros4] at h3
        exact ⟨o, T1, h1, h2, h3⟩

/-! ## Rounds -/

theorem roundT {S : Nat} {w w' : Tape} (h : CallT S w w') : ReachGe trans (rc w) (rc (cons true (cons false w'))) S := by
  obtain ⟨t, hb, ht⟩ := h true (cons false (cons true blank))
  exact ⟨t + 25, by omega, steps_seq trans ht (after_call w')⟩

/-- Drop blank cells in front (the far end of a reversed word). -/
def drop0 : List Bool → List Bool
  | false :: l => drop0 l
  | l => l

theorem drop0_sound (l : List Bool) : app (drop0 l).reverse blank = app l.reverse blank := by
  fun_induction drop0 l with
  | case1 l ih =>
    rw [ih, List.reverse_cons, ← app_app]
    show _ = app l.reverse (cons false blank)
    rw [← blank_eq]
  | case2 => rfl

/-- `n` rounds from the word `w`; returns `T` plus a lower bound on the steps of the rounds made. -/
def rounds : Nat → List Bool → Nat → Nat
  | 0, _, T => T
  | n + 1, w, T =>
    match go 1000000000 w 1 [] T with
    | none => T
    | some (o, T') => rounds n (true :: false :: (drop0 o).reverse) T'

theorem rounds_sound (c : Config) : ∀ (n : Nat) (w : List Bool) (T : Nat), ReachGe trans c (rc (app w blank)) T →
    ∃ d, steps (rounds n w T) c = some d
  | 0, _, _, h => h.runs trans
  | n + 1, w, T, h => by
    unfold rounds
    split
    · exact h.runs trans
    · rename_i o T' e
      obtain ⟨o', T1, h1, h2, h3⟩ := go_sound _ _ _ _ _ _ e
      apply rounds_sound c n
      simp only at h1 h2
      have e1 : app (true :: false :: (drop0 o).reverse) blank = cons true (cons false (app o' blank)) := by
        show cons true (cons false (app (drop0 o).reverse blank)) = _
        rw [drop0_sound, h1, List.append_nil, List.reverse_reverse]
      rw [e1, h2]
      exact h.trans trans (roundT h3.one)

/-- What the simulator counts in `n` rounds from blank tape. -/
def count (n : Nat) : Nat := rounds n [] 0

theorem count_sound (n : Nat) {N : Nat} (H : N ≤ count n) : ∃ c, steps N init = some c := by
  obtain ⟨c, hc⟩ := rounds_sound init n [] 0 ⟨14, by omega, start⟩
  have e : count n = N + (count n - N) := by omega
  unfold count at e
  rw [e] at hc
  exact steps_le trans hc

end H3919
