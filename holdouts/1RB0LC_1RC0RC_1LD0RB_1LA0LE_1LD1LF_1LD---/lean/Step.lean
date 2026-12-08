import Rules

/-!
# `absm.step` as a Lean function, proved sound

`astep its a b` is `py/abs/absm.py`'s `step` (with `normalize` before and after): one special sweep on an item
list.  It returns `none` where `absm` raises, and also where a hypothesis of the rule theorems fails (a wall with
`V = 0`, `WM` at the top of the tape, an item above an O-Z blocker that does not end in 1, `a = 0` or `b = 0`).

`astep_sound`: if `astep its a b = some (its', a', b')`, the machine goes from `Kc its a b` to `Kc its' a' b'`.
-/

namespace H83065

open TM

/-! ## The passed digits -/

/-- A digit that E passes, `d1 (x + 2) (y + 1)`, as `(x, y)`. -/
def passOf : It → Option (Nat × Nat)
  | .d true (x + 2) (y + 1) => some (x, y)
  | _ => none

theorem passOf_pd {x : It} {o : Nat × Nat} (h : passOf x = some o) : x = pd o := by
  match x, h with
  | .d true (x + 2) (y + 1), h => simp [passOf] at h; subst h; rfl

/-- Split a list given least significant first into the passed digits and the rest (blocker first). -/
def spl : List It → List (Nat × Nat) × List It
  | [] => ([], [])
  | x :: xs =>
    match passOf x with
    | some o => (o :: (spl xs).1, (spl xs).2)
    | none => ([], x :: xs)

theorem spl_eq (r : List It) : r = ((spl r).1.map pd) ++ (spl r).2 := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    simp only [spl]
    cases h : passOf x with
    | none => rfl
    | some o => simp only [List.map_cons, List.cons_append]; rw [← ih, passOf_pd h]

theorem items_split (its : List It) :
    its = ((spl its.reverse).2.reverse) ++ ((spl its.reverse).1.map pd).reverse := by
  have h := spl_eq its.reverse
  have h2 := congrArg List.reverse h
  rw [List.reverse_reverse, List.reverse_append] at h2
  exact h2

/-! ## The rules -/

/-- `ins` with the item list given least significant first. -/
def insR (prevR : List It) : Option (List It) := ins prevR.reverse

/-- Does the encoding of `P` start (on the tape: end) with a 1? -/
def ends1L (P : List It) : Bool :=
  match P.getLast? with
  | some x => (iwm x).isSome
  | none => false

theorem ends1L_tape (P : List It) (h : ends1L P = true) : ∃ PP, enc P blank = cons true PP := by
  unfold ends1L at h
  cases hl : P.getLast? with
  | none => simp [hl] at h
  | some x =>
    simp [hl] at h
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨Q, rfl⟩ : ∃ Q, P = Q ++ [x] := by
      have hne : P ≠ [] := by intro hP; simp [hP] at hl
      refine ⟨P.dropLast, ?_⟩
      have := List.dropLast_concat_getLast hne
      rw [List.getLast?_eq_getLast hne] at hl
      simp at hl; rw [← hl]; exact this.symm
    exact ⟨f (enc Q blank), by rw [enc_snoc, iw_ends1 x f hf]⟩

/-- The result of a step: items and blocks. -/
abbrev Res := List It × Nat × Nat

/-- The walk of O-M1/WM1, after `M` and the first walked digit `d1 (u + 2) (v + 1)`. -/
def stepWalk (os : List (Nat × Nat)) (u v : Nat) (W : List (Nat × Nat)) (rest2 : List It) (a b : Nat) : Option Res :=
  match rest2 with
  | .d false x (y + 2) :: prevR3 =>
    some (prevR3.reverse ++ [.d true (x + 1) (y + 1)] ++ (((u, v + 1) :: W).map cd).reverse ++ (bsh 0 os).1
      ++ [.d true ((bsh 0 os).2 + 1) (a + 1)], b + 4, 1)
  | .d true 1 (V + 1) :: prevR3 =>
    match insR prevR3 with
    | none => none
    | some P' => some (P' ++ (bsh V ((u, v + 1) :: W)).1 ++ [.d false (v + 1) 0] ++ (os.map cd).reverse, a + 2, b + 3)
  | _ => none

/-- The blocker is `M`; `prevR` is what lies above it, least significant first. -/
def stepM (os : List (Nat × Nat)) (prevR : List It) (a b : Nat) : Option Res :=
  match prevR with
  | .d true 1 (V + 1) :: prevR2 =>
    if prevR2 = [] then none else
    match insR prevR2 with
    | none => none
    | some P' => some (P' ++ [.d false (V + 1) 0] ++ (os.map cd).reverse, a + 2, b + 3)
  | .d false u (v + 1) :: prevR2 =>
    some (prevR2.reverse ++ [.d true (u + 1) (v + 1)] ++ (bsh 0 os).1 ++ [.d true ((bsh 0 os).2 + 1) (a + 1)], b + 4, 1)
  | .d true (u + 2) (v + 1) :: prevR2 => stepWalk os u v (spl prevR2).1 (spl prevR2).2 a b
  | _ => none

/-- The rule for the blocker `blk`, below `prevR` (least significant first), above the passed digits `os`. -/
def stepB (os : List (Nat × Nat)) (blk : It) (prevR : List It) (a b : Nat) : Option Res :=
  match blk with
  | .d false u (v + 1) => some (prevR.reverse ++ [.d true (u + 1) v] ++ (os.map cd).reverse, a + 2, b + 3)
  | .d true 1 (V + 1) =>
    match insR prevR with
    | none => none
    | some P' => some (P' ++ (bsh V os).1 ++ [.d true ((bsh V os).2 + 1) (a + 1)], b + 4, 1)
  | .d false (u + 1) 0 =>
    match os.getLast? with
    | none => none
    | some top =>
      if ends1L prevR.reverse then
        some (prevR.reverse ++ [.Y u, .d true 1 (top.1 + 2)] ++ (bsh top.2 os.dropLast).1
          ++ [.d true ((bsh top.2 os.dropLast).2 + 1) (a + 1)], b + 4, 1)
      else none
  | .M => stepM os prevR a b
  | _ => none

/-- No blocker: O-top. -/
def stepTop (os : List (Nat × Nat)) (a b : Nat) : Option Res :=
  match os.getLast? with
  | none => none
  | some top =>
    some ([.d true 1 (top.1 + 2)] ++ (bsh top.2 os.dropLast).1 ++ [.d true ((bsh top.2 os.dropLast).2 + 1) (a + 1)], b + 4, 1)

def stepR (os : List (Nat × Nat)) (rest : List It) (a b : Nat) : Option Res :=
  match rest with
  | [] => stepTop os a b
  | blk :: prevR => stepB os blk prevR a b

/-- One special sweep (`absm._step`), on blocks `a + 1`, `b + 1`. -/
def step0 (its : List It) (a b : Nat) : Option Res := stepR (spl its.reverse).1 (spl its.reverse).2 a b

theorem getLast_split {α : Type} (os : List α) (top : α) (hl : os.getLast? = some top) : os = os.dropLast ++ [top] := by
  have hne : os ≠ [] := by intro h0; simp [h0] at hl
  rw [List.getLast?_eq_some_getLast hne] at hl; simp at hl
  rw [← hl]; exact (List.dropLast_concat_getLast hne).symm

theorem stepTop_sound (os : List (Nat × Nat)) (a b : Nat) (r : Res) (h : stepTop os a b = some r) :
    Reach (Kc (os.map pd).reverse (a + 1) (b + 1)) (Kc r.1 r.2.1 r.2.2) := by
  unfold stepTop at h
  cases hl : os.getLast? with
  | none => simp [hl] at h
  | some top =>
    simp only [hl, Option.some.injEq] at h; subst h
    have h' := r_otop top os.dropLast a b
    rw [← getLast_split os top hl] at h'
    exact h'

theorem stepWalk_sound (os : List (Nat × Nat)) (u v : Nat) (W : List (Nat × Nat)) (rest2 : List It) (a b : Nat)
    (r : Res) (h : stepWalk os u v W rest2 a b = some r) :
    Reach (Kc (((W.map pd) ++ rest2).reverse ++ [.d true (u + 2) (v + 1), .M] ++ (os.map pd).reverse) (a + 1) (b + 1))
      (Kc r.1 r.2.1 r.2.2) := by
  match rest2, h with
  | .d false x (y + 2) :: prevR3, h =>
    simp only [stepWalk, Option.some.injEq] at h; subst h
    have h' := r_om1 prevR3.reverse x y W u v os a b
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h' ⊢
    exact h'
  | .d true 1 (V + 1) :: prevR3, h =>
    simp only [stepWalk] at h
    cases hP : insR prevR3 with
    | none => simp [hP] at h
    | some P' =>
      simp only [hP, Option.some.injEq] at h; subst h
      have h' := r_wm1 prevR3.reverse P' V hP W u v os a b
      simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h' ⊢
      exact h'
  | [], h => simp [stepWalk] at h
  | .d false x 0 :: _, h => simp [stepWalk] at h
  | .d false x 1 :: _, h => simp [stepWalk] at h
  | .d true 0 _ :: _, h => simp [stepWalk] at h
  | .d true 1 0 :: _, h => simp [stepWalk] at h
  | .d true (_ + 2) _ :: _, h => simp [stepWalk] at h
  | .M :: _, h => simp [stepWalk] at h
  | .Y _ :: _, h => simp [stepWalk] at h
  | .I :: _, h => simp [stepWalk] at h

theorem stepM_sound (os : List (Nat × Nat)) (prevR : List It) (a b : Nat) (r : Res) (h : stepM os prevR a b = some r) :
    Reach (Kc (prevR.reverse ++ [.M] ++ (os.map pd).reverse) (a + 1) (b + 1)) (Kc r.1 r.2.1 r.2.2) := by
  match prevR, h with
  | .d true 1 (V + 1) :: prevR2, h =>
    simp only [stepM] at h
    by_cases hne : prevR2 = []
    · simp [hne] at h
    · simp only [hne, if_false] at h
      cases hP : insR prevR2 with
      | none => simp [hP] at h
      | some P' =>
        simp only [hP, Option.some.injEq] at h; subst h
        have hne' : prevR2.reverse ≠ [] := by simpa using hne
        have h' := r_wm _ P' V hP hne' os a b
        simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h' ⊢
        exact h'
  | .d false u (v + 1) :: prevR2, h =>
    simp only [stepM, Option.some.injEq] at h; subst h
    have h' := r_om0 prevR2.reverse u v os a b
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h' ⊢
    exact h'
  | .d true (u + 2) (v + 1) :: prevR2, h =>
    simp only [stepM] at h
    have h' := stepWalk_sound os u v _ _ a b r h
    rw [← spl_eq prevR2] at h'
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h' ⊢
    exact h'
  | [], h => simp [stepM] at h
  | .d false _ 0 :: _, h => simp [stepM] at h
  | .d true 0 _ :: _, h => simp [stepM] at h
  | .d true 1 0 :: _, h => simp [stepM] at h
  | .d true (_ + 2) 0 :: _, h => simp [stepM] at h
  | .M :: _, h => simp [stepM] at h
  | .Y _ :: _, h => simp [stepM] at h
  | .I :: _, h => simp [stepM] at h

theorem stepB_sound (os : List (Nat × Nat)) (blk : It) (prevR : List It) (a b : Nat) (r : Res)
    (h : stepB os blk prevR a b = some r) :
    Reach (Kc (prevR.reverse ++ [blk] ++ (os.map pd).reverse) (a + 1) (b + 1)) (Kc r.1 r.2.1 r.2.2) := by
  match blk, h with
  | .d false u (v + 1), h =>
    simp only [stepB, Option.some.injEq] at h; subst h
    exact r_carry _ u v os a b
  | .d true 1 (V + 1), h =>
    simp only [stepB] at h
    cases hP : insR prevR with
    | none => simp [hP] at h
    | some P' =>
      simp only [hP, Option.some.injEq] at h; subst h
      exact r_wall _ P' V hP os a b
  | .d false (u + 1) 0, h =>
    simp only [stepB] at h
    cases hl : os.getLast? with
    | none => simp [hl] at h
    | some top =>
      simp only [hl] at h
      by_cases he : ends1L prevR.reverse = true
      · simp only [he, if_true, Option.some.injEq] at h; subst h
        obtain ⟨PP, hPP⟩ := ends1L_tape _ he
        have h' := r_oz _ PP hPP u top os.dropLast a b
        rw [← getLast_split os top hl] at h'
        exact h'
      · simp [he] at h
  | .M, h => exact stepM_sound os prevR a b r h
  | .d false 0 0, h => simp [stepB] at h
  | .d true 0 _, h => simp [stepB] at h
  | .d true 1 0, h => simp [stepB] at h
  | .d true (_ + 2) _, h => simp [stepB] at h
  | .Y _, h => simp [stepB] at h
  | .I, h => simp [stepB] at h

theorem step0_sound (its : List It) (a b : Nat) (r : Res) (h : step0 its a b = some r) :
    Reach (Kc its (a + 1) (b + 1)) (Kc r.1 r.2.1 r.2.2) := by
  have hits := items_split its
  unfold step0 at h
  generalize (spl its.reverse).1 = os at h hits
  generalize (spl its.reverse).2 = rest at h hits
  rw [hits]
  match rest, h with
  | [], h => simpa using stepTop_sound os a b r h
  | blk :: prevR, h =>
    simp only [List.reverse_cons]
    exact stepB_sound os blk prevR a b r h


/-! ## `normalize` -/

/-- One merge of `absm.normalize`'s scan (from the most significant item; the first item is never merged upward). -/
def scan : List It → Nat → Option (List It × Nat)
  | [], _ => none
  | [.d true u 0], a => some ([], a + u)
  | .d true u 0 :: .d k u' v' :: r, a => some (.d k (u' + u) v' :: r, a)
  | .d k u' v' :: .d true 0 0 :: .d k2 u2 v2 :: r, a => some (.d k u' v' :: .d k2 u2 v2 :: r, a)
  | .d k u' v' :: [.d true 0 0], a => some ([.d k u' v'], a)
  | .d k u' v' :: .d true 0 v :: r, a => some (.d k u' (v' + v) :: r, a)
  | x :: r, a => (scan r a).map fun l => (x :: l.1, l.2)

/-- One change of `absm.normalize`. -/
def norm1 (its : List It) (a : Nat) : Option (List It × Nat) :=
  match its with
  | .I :: r => some (.d false 0 1 :: r, a)
  | .d true 1 0 :: .M :: r => some (.d false 0 1 :: .d false 0 1 :: r, a)
  | _ => scan its a

/-- `absm.normalize`, at most `n` changes. -/
def norm : Nat → List It → Nat → List It × Nat
  | 0, its, a => (its, a)
  | n + 1, its, a =>
    match norm1 its a with
    | none => (its, a)
    | some (its', a') => norm n its' a'

theorem iw_d_zero (k : Bool) (u u' v' : Nat) (X : Tape) :
    iw (.d k u' v') (iw (.d true u 0) X) = iw (.d k (u' + u) v') X := by
  cases k <;> simp only [iw, rep_zero] <;> rw [rep_add]

theorem iw_d_zero' (k : Bool) (u' v' v : Nat) (X : Tape) :
    iw (.d true 0 v) (iw (.d k u' v') X) = iw (.d k u' (v' + v)) X := by
  cases k <;> simp only [iw, rep_zero] <;> rw [Nat.add_comm v' v, rep_add]

theorem scan_tape (xs : List It) (a : Nat) :
    ∀ r, scan xs a = some r → ∀ X, rep r.2 [false, true] (enc r.1 X) = rep a [false, true] (enc xs X) := by
  fun_induction scan xs a with
  | case1 => intro r h; simp at h
  | case2 =>
    intro r h X; simp only [Option.some.injEq] at h; subst h
    simp only [enc, iw, rep_zero]; rw [rep_add]
  | case3 =>
    intro r h X; simp only [Option.some.injEq] at h; subst h
    simp only [enc]; rw [iw_d_zero]
  | case4 =>
    intro r h X; simp only [Option.some.injEq] at h; subst h
    simp only [enc]; rfl
  | case5 =>
    intro r h X; simp only [Option.some.injEq] at h; subst h
    simp only [enc, iw, rep_zero]
  | case6 =>
    intro r h X; simp only [Option.some.injEq] at h; subst h
    simp only [enc]; rw [iw_d_zero']
  | case7 x rr a _ _ _ _ _ ih =>
    intro r h X
    cases hs : scan rr a with
    | none => simp [hs] at h
    | some l =>
      simp only [hs, Option.map_some, Option.some.injEq] at h; subst h
      exact ih l hs (iw x X)

theorem norm1_tape (its : List It) (a : Nat) (r : List It × Nat) (h : norm1 its a = some r) (b : Nat) :
    Kc r.1 r.2 b = Kc its a b := by
  unfold norm1 at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    have e : rep 1 [true, false] (cons false (cons false blank)) = cons true blank := by
      show cons true (cons false (cons false (cons false blank))) = cons true blank
      rw [cons_false_blank, cons_false_blank, cons_false_blank]
    simp only [Kc, enc, iw, rep_zero]; rw [e]
  · simp only [Option.some.injEq] at h; subst h
    have e : rep 1 [true, false] (cons false (cons false (rep 1 [true, false] (cons false (cons false blank)))))
        = cons true (cons false (cons false (rep 1 [false, true] blank))) := by
      show cons true (cons false (cons false (cons false (cons true (cons false (cons false (cons false blank)))))))
        = cons true (cons false (cons false (cons false (cons true blank))))
      rw [cons_false_blank, cons_false_blank, cons_false_blank]
    simp only [Kc, enc, iw, rep_zero]; rw [e]
  · simp only [Kc]; rw [scan_tape its a r h blank]

theorem norm_tape (n : Nat) (its : List It) (a b : Nat) : Kc (norm n its a).1 (norm n its a).2 b = Kc its a b := by
  induction n generalizing its a with
  | zero => rfl
  | succ n ih =>
    simp only [norm]
    cases h : norm1 its a with
    | none => rfl
    | some r => simp only; rw [ih]; exact norm1_tape its a r h b

/-! ## The step -/

/-- `absm.step`: `normalize`, one special sweep, `normalize`.  `none` where `absm` raises or a rule's hypothesis fails. -/
def astep (its : List It) (a b : Nat) : Option Res :=
  let n0 := norm (its.length + 3) its a
  match n0.2, b with
  | a1 + 1, b1 + 1 =>
    match step0 n0.1 a1 b1 with
    | none => none
    | some r =>
      let n1 := norm (r.1.length + 3) r.1 r.2.1
      some (n1.1, n1.2, r.2.2)
  | _, _ => none

theorem astep_sound (its : List It) (a b : Nat) (r : Res) (h : astep its a b = some r) :
    Reach (Kc its a b) (Kc r.1 r.2.1 r.2.2) := by
  unfold astep at h
  have e0 := norm_tape (its.length + 3) its a b
  generalize norm (its.length + 3) its a = n0 at h e0
  obtain ⟨its1, a1⟩ := n0
  simp only at h e0
  match a1, b, h, e0 with
  | a1 + 1, b1 + 1, h, e0 =>
    simp only at h
    cases hs : step0 its1 a1 b1 with
    | none => simp [hs] at h
    | some r0 =>
      simp only [hs, Option.some.injEq] at h; subst h
      rw [← e0]
      refine (step0_sound its1 a1 b1 r0 hs).trans ?_
      rw [norm_tape]; exact Reach.refl _
  | 0, _, h, _ => simp at h
  | _ + 1, 0, h, _ => simp at h

end H83065
