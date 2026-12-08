import Items

/-!
# Every special sweep of `py/abs/absm.py`, for every list of digits

Each theorem is one rule of `absm.step`, stated on item lists (most significant first) with the passed digits
`os` least significant first: `pd (x, y)` is the digit `d1 (x + 2) (y + 1)`, which E passes.  The blocks right of
the digits are `a + 1` and `b + 1` (every sweep needs both nonempty).

* `r_carry`: the blocker is `d0 u (v + 1)`; it becomes `d1 (u + 1) v` and the passed digits become `cd`.
  With `v = 0` this is the *drop* (the `d1 (u + 1) 0` merges with its neighbour, `normalize`).
* `r_wall`: the blocker is a wall `d1 1 (V + 1)` below an item ending in 1 (`ins`), or at the top.
* `r_oz`, `r_otop`: the blocker is `d0 (u + 1) 0`, or there is none (every digit is passed).
* `r_om0`, `r_wm`: the blocker is `M`, below `d0 u (v + 1)` or below a wall.
* `r_om1`, `r_wm1`: the blocker is `M` below digits `d1` with first block at least 2, and those below `d0 x (y + 2)`
  or below a wall.
-/

namespace H83065

open TM

/-! ## `ins`: a carry deferred onto the item above a wall -/

/-- `absm.ins` on the last item: `none` where `absm` raises. -/
def insLast : It → Option (List It)
  | .M => some [.d false 0 1]
  | .Y n => some [.d true n 1]
  | .d k u (v + 1) => some [.d k u v, .M]
  | _ => none

/-- `absm.ins`. -/
def ins (P : List It) : Option (List It) :=
  match P.getLast? with
  | none => some [.d true 1 1]
  | some x => (insLast x).map (P.dropLast ++ ·)

theorem insLast_tape (x : It) (l : List It) (hx : insLast x = some l) :
    ∃ g, iwm x = some g ∧ ∀ X, enc l X = cons true (cons false (g X)) := by
  match x, hx with
  | .M, hx => simp [insLast] at hx; subst hx; exact ⟨_, rfl, fun X => rfl⟩
  | .Y n, hx => simp [insLast] at hx; subst hx; exact ⟨_, rfl, fun X => rfl⟩
  | .d true u (v + 1), hx =>
    simp [insLast] at hx; subst hx
    exact ⟨_, rfl, fun X => by simp only [enc, iw]; rw [rot0]⟩
  | .d false u (v + 1), hx =>
    simp [insLast] at hx; subst hx
    exact ⟨_, rfl, fun X => by simp only [enc, iw]; rw [rot0]⟩

/-- The tape of `ins P`: the last cell of `P`, a 1, gets a 0 in front of it. -/
theorem ins_tape (P P' : List It) (h : ins P = some P') (hne : P ≠ []) :
    ∃ g, enc P blank = cons true (g) ∧ enc P' blank = cons true (cons false g) := by
  obtain ⟨Q, x, rfl⟩ : ∃ Q x, P = Q ++ [x] := ⟨P.dropLast, P.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
  simp only [ins, List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat] at h
  cases hx : insLast x with
  | none => simp [hx] at h
  | some l =>
    simp [hx] at h; subst h
    obtain ⟨g, hg, he⟩ := insLast_tape x l hx
    refine ⟨g (enc Q blank), ?_, ?_⟩
    · rw [enc_snoc, iw_ends1 x g hg]
    · rw [enc_append, he]


/-! ## Carry and drop -/

theorem r_carry (P : List It) (u v : Nat) (os : List (Nat × Nat)) (a b : Nat) :
    Reach (Kc (P ++ [.d false u (v + 1)] ++ (os.map pd).reverse) (a + 1) (b + 1))
      (Kc (P ++ [.d true (u + 1) v] ++ (os.map cd).reverse) (a + 2) (b + 3)) := by
  have hc : Reach ⟨cons false (cons false (enc (P ++ [.d true (u + 1) v]) blank)), lfo os (RA a b), .C⟩
      (Kc (P ++ [.d true (u + 1) v] ++ (os.map cd).reverse) (a + 2) (b + 3)) := by
    refine (cchain os _ _).trans ?_
    rw [cfold_eq, ← enc_append]
    exact cend' _ a b
  cases v with
  | zero =>
    refine (start P _ _ rfl os a b).trans ((Reach.of (lstop0 u (enc P blank) _)).trans ?_)
    have e : cons false (cons true (rep u [false, true] (enc P blank))) = enc (P ++ [.d true (u + 1) 0]) blank := by
      rw [enc_snoc]; rfl
    rw [e]; exact hc
  | succ w =>
    refine (start P _ _ rfl os a b).trans ((Reach.of (lstopS u w (enc P blank) _)).trans ?_)
    have e : rep w [true, false] (cons true (cons false (cons false (cons true (rep u [false, true] (enc P blank))))))
        = enc (P ++ [.d true (u + 1) (w + 1)]) blank := by
      rw [enc_snoc]; simp only [iw]; rw [rep_cons2 w true false]; rfl
    rw [e]; exact hc

/-! ## Overflows -/

/-- The common end of every overflow: the rebuild below the open first block `y0`, then `bend`. -/
theorem b_tail (Q : List It) (y0 : Nat) (os : List (Nat × Nat)) (a b : Nat) :
    Reach ⟨bt y0 (enc Q blank), lfo os (RA a b), .B⟩
      (Kc (Q ++ (bsh y0 os).1 ++ [.d true ((bsh y0 os).2 + 1) (a + 1)]) (b + 4) 1) := by
  refine (bchain os _ _).trans ?_
  rw [bfold_eq, ← enc_append]
  exact bend' _ _ a b

/-- The common end of every carry-type sweep. -/
theorem c_tail (Q : List It) (os : List (Nat × Nat)) (a b : Nat) :
    Reach ⟨cons false (cons false (enc Q blank)), lfo os (RA a b), .C⟩ (Kc (Q ++ (os.map cd).reverse) (a + 2) (b + 3)) := by
  refine (cchain os _ _).trans ?_
  rw [cfold_eq, ← enc_append]
  exact cend' _ a b

/-- The turn at a wall `d1 1 (V + 1)` whose upper neighbour ends in 1 (`P'` is `ins P`), or which is at the top. -/
theorem wall_turn (P P' : List It) (V : Nat) (h : ins P = some P') (R : Tape) :
    Reach ⟨(iwm (.d true 1 (V + 1))).get rfl (enc P blank), cons true R, .E⟩ ⟨bt V (enc P' blank), R, .B⟩ := by
  by_cases hP : P = []
  · subst hP
    simp [ins] at h; subst h
    cases V with
    | zero => exact Reach.of (walltop0 R)
    | succ w =>
      have h := walltopS w R
      refine Reach.of (h.trans ?_)
      simp only [bt, enc, iw]; rw [rep_cons2 w false true]; rfl
  · obtain ⟨g, hg, hg'⟩ := ins_tape P P' h hP
    rw [hg, hg']
    cases V with
    | zero => exact Reach.of (wall0 g R)
    | succ w =>
      have h := wallS w g R
      refine Reach.of (h.trans ?_)
      simp only [bt]; rw [rep_cons2 w false true]

theorem r_wall (P P' : List It) (V : Nat) (h : ins P = some P') (os : List (Nat × Nat)) (a b : Nat) :
    Reach (Kc (P ++ [.d true 1 (V + 1)] ++ (os.map pd).reverse) (a + 1) (b + 1))
      (Kc (P' ++ (bsh V os).1 ++ [.d true ((bsh V os).2 + 1) (a + 1)]) (b + 4) 1) :=
  (start P _ _ rfl os a b).trans ((wall_turn P P' V h _).trans (b_tail P' V os a b))


theorem iwm_pd (o : Nat × Nat) : iwm (pd o) = some (pdm o) := rfl

/-- O-Z: the blocker `d0 (u + 1) 0` becomes `Y u`; the top passed digit `pd top` becomes `d1 1 (top.1 + 2)`. -/
theorem r_oz (P : List It) (u : Nat) (top : Nat × Nat)
    (os : List (Nat × Nat)) (a b : Nat) :
    Reach (Kc (P ++ [It.d false (u + 1) 0] ++ ((os ++ [top]).map pd).reverse) (a + 1) (b + 1))
      (Kc (P ++ [.Y u, .d true 1 (top.1 + 2)] ++ (bsh top.2 os).1 ++ [.d true ((bsh top.2 os).2 + 1) (a + 1)]) (b + 4) 1) := by
  have e : P ++ [It.d false (u + 1) 0] ++ ((os ++ [top]).map pd).reverse = (P ++ [It.d false (u + 1) 0]) ++ [pd top] ++ (os.map pd).reverse := by
    simp
  rw [e]
  refine (start _ (pd top) (pdm top) rfl os a b).trans (Reach.trans ?_ (b_tail _ top.2 os a b))
  obtain ⟨x, y⟩ := top
  have eP : enc (P ++ [.d false (u + 1) 0]) blank = cons false (cons false (rep (u + 1) [false, true] (enc P blank))) := by
    rw [enc_snoc]; rfl
  have eQ : enc (P ++ [.Y u, .d true 1 (x + 2)]) blank
      = cons true (cons false (rep (x + 1) [true, false] (cons false (cons true (cons true (rep u [false, true] (enc P blank))))))) := by
    rw [enc_append]; rfl
  simp only [pdm]
  rw [eP, eQ]
  cases y with
  | zero =>
    have h := oz0 u x (enc P blank) (lfo os (RA a b))
    refine Reach.of (h.trans ?_)
    simp only [bt]; rw [rep_cons2 x true false]; rfl
  | succ y =>
    have h := ozS u x y (enc P blank) (lfo os (RA a b))
    refine Reach.of (h.trans ?_)
    simp only [bt]; rw [rep_cons2 x true false, rep_cons2 y false true]

/-- O-top: every digit is passed; the top one, `pd top`, becomes `d1 1 (top.1 + 2)`. -/
theorem r_otop (top : Nat × Nat) (os : List (Nat × Nat)) (a b : Nat) :
    Reach (Kc ((os ++ [top]).map pd).reverse (a + 1) (b + 1))
      (Kc ([.d true 1 (top.1 + 2)] ++ (bsh top.2 os).1 ++ [.d true ((bsh top.2 os).2 + 1) (a + 1)]) (b + 4) 1) := by
  have e : ((os ++ [top]).map pd).reverse = ([] : List It) ++ [pd top] ++ (os.map pd).reverse := by simp
  rw [e]
  refine (start [] (pd top) (pdm top) rfl os a b).trans (Reach.trans ?_ (b_tail _ top.2 os a b))
  obtain ⟨x, y⟩ := top
  have eQ : iw (.d true 1 (x + 2)) blank
      = cons true (cons false (rep (x + 1) [true, false] (cons false (cons true blank)))) := rfl
  simp only [pdm, enc]
  rw [eQ]
  cases y with
  | zero =>
    have h := otop0 x (lfo os (RA a b))
    refine Reach.of (h.trans ?_)
    simp only [bt]; rw [rep_cons2 x true false]; rfl
  | succ y =>
    have h := otopS x y (lfo os (RA a b))
    refine Reach.of (h.trans ?_)
    simp only [bt]; rw [rep_cons2 x true false, rep_cons2 y false true]

/-- O-M0: the blocker `M` below `d0 u (v + 1)`; that digit becomes `d1 (u + 1) (v + 1)`, the `M` is used up. -/
theorem r_om0 (P : List It) (u v : Nat) (os : List (Nat × Nat)) (a b : Nat) :
    Reach (Kc (P ++ [.d false u (v + 1), .M] ++ (os.map pd).reverse) (a + 1) (b + 1))
      (Kc (P ++ [.d true (u + 1) (v + 1)] ++ (bsh 0 os).1 ++ [.d true ((bsh 0 os).2 + 1) (a + 1)]) (b + 4) 1) := by
  have e : P ++ [.d false u (v + 1), .M] ++ (os.map pd).reverse = (P ++ [.d false u (v + 1)]) ++ [.M] ++ (os.map pd).reverse := by
    simp
  rw [e]
  refine (start _ .M _ rfl os a b).trans (Reach.trans ?_ (b_tail _ 0 os a b))
  rw [enc_snoc, enc_snoc]
  cases v with
  | zero => exact Reach.of (om00 u (enc P blank) _)
  | succ w =>
    simp only [iw]; rw [rot1]
    have h := om0S u w (enc P blank) (lfo os (RA a b))
    refine Reach.of (h.trans ?_)
    simp only [bt]; rw [rep_cons2 w true false]; rfl

/-- WM: the blocker `M` below a wall `d1 1 (V + 1)`, below a nonempty `P`: the carry is deferred to `ins P`. -/
theorem r_wm (P P' : List It) (V : Nat) (h : ins P = some P') (hne : P ≠ []) (os : List (Nat × Nat)) (a b : Nat) :
    Reach (Kc (P ++ [.d true 1 (V + 1), .M] ++ (os.map pd).reverse) (a + 1) (b + 1))
      (Kc (P' ++ [.d false (V + 1) 0] ++ (os.map cd).reverse) (a + 2) (b + 3)) := by
  have e : P ++ [.d true 1 (V + 1), .M] ++ (os.map pd).reverse = (P ++ [.d true 1 (V + 1)]) ++ [.M] ++ (os.map pd).reverse := by
    simp
  rw [e]
  refine (start _ .M _ rfl os a b).trans (Reach.trans ?_ (c_tail _ os a b))
  obtain ⟨g, hg, hg'⟩ := ins_tape P P' h hne
  rw [enc_snoc, enc_snoc, hg, hg']
  cases V with
  | zero => exact Reach.of (wm0 g _)
  | succ w =>
    simp only [iw]; rw [rot1]
    have h := wmS w g (lfo os (RA a b))
    refine Reach.of (h.trans ?_)
    rw [rep_cons2 w false true]; rfl

/-- WM at the top of the tape: as `r_wm` with `P = []`; `ins [] = [d1 1 1]`. -/
theorem r_wmtop (V : Nat) (os : List (Nat × Nat)) (a b : Nat) :
    Reach (Kc ([.d true 1 (V + 1), .M] ++ (os.map pd).reverse) (a + 1) (b + 1))
      (Kc ([.d true 1 1, .d false (V + 1) 0] ++ (os.map cd).reverse) (a + 2) (b + 3)) := by
  have e : [.d true 1 (V + 1), .M] ++ (os.map pd).reverse = ([] ++ [.d true 1 (V + 1)]) ++ [.M] ++ (os.map pd).reverse := by
    simp
  rw [e]
  refine (start _ .M _ rfl os a b).trans (Reach.trans ?_ (c_tail _ os a b))
  cases V with
  | zero => exact Reach.of (wmtop0 _)
  | succ w =>
    simp only [List.nil_append, enc, iw]; rw [rot1]
    have h := wmtopS w (lfo os (RA a b))
    refine Reach.of (h.trans ?_)
    rw [rep_cons2 w false true]; rfl

/-- `M` below `d1 1 0` (what the fatal deferral leaves): the pair becomes `I, d1 1 0`, and C returns as in a carry. -/
theorem r_wmz (P : List It) (PP : Tape) (hP : enc P blank = cons true PP) (os : List (Nat × Nat)) (a b : Nat) :
    Reach (Kc (P ++ [.d true 1 0, .M] ++ (os.map pd).reverse) (a + 1) (b + 1))
      (Kc (P ++ [.I, .d true 1 0] ++ (os.map cd).reverse) (a + 2) (b + 3)) := by
  have e : P ++ [.d true 1 0, .M] ++ (os.map pd).reverse = (P ++ [.d true 1 0]) ++ [.M] ++ (os.map pd).reverse := by
    simp
  rw [e]
  refine (start _ .M _ rfl os a b).trans (Reach.trans ?_ (c_tail _ os a b))
  have e1 : enc (P ++ [.d true 1 0]) blank = cons false (cons true (cons true PP)) := by rw [enc_snoc, hP]; rfl
  have e2 : enc (P ++ [.I, .d true 1 0]) blank = cons false (cons true (cons true (cons true PP))) := by
    rw [enc_append, hP]; rfl
  rw [e1, e2]
  exact Reach.of (wmz PP _)

/-- The halt: E passes the digits below `I` and reads `I`'s 1 with a 1 to its left; F reads that 1 (F1 is the halting
transition). -/
theorem r_haltI (P : List It) (PP : Tape) (hP : enc P blank = cons true PP) (os : List (Nat × Nat)) (a b : Nat) :
    TM.Halts trans (Kc (P ++ [.I] ++ (os.map pd).reverse) (a + 1) (b + 1)) := by
  have h := start P .I (fun X => X) rfl os a b
  rw [hP] at h
  generalize lfo os (RA a b) = R at h
  have h1 : Reach ⟨cons true PP, cons true R, .E⟩ ⟨PP, cons true (cons true R), .F⟩ := Reach.of (n := 1) rfl
  exact (h.trans h1).halts rfl

/-- The walk of O-M1 and WM1: E passes `M`, the digit `d1 (u + 2) (v + 1)` above it and the digits `W` above that,
and reaches the last cell of `stop`. -/
theorem walk (P : List It) (stop : It) (f : Tape → Tape) (hf : iwm stop = some f) (W : List (Nat × Nat))
    (u v : Nat) (os : List (Nat × Nat)) (a b : Nat) :
    Reach (Kc (P ++ [stop] ++ (W.map pd).reverse ++ [.d true (u + 2) (v + 1), .M] ++ (os.map pd).reverse) (a + 1) (b + 1))
      ⟨f (enc P blank), cons true (lfo ((u, v + 1) :: W) (cons true (lfo os (RA a b)))), .E⟩ := by
  have e : P ++ [stop] ++ (W.map pd).reverse ++ [.d true (u + 2) (v + 1), .M] ++ (os.map pd).reverse
      = (P ++ [stop] ++ (W.map pd).reverse ++ [.d true (u + 2) (v + 1)]) ++ [.M] ++ (os.map pd).reverse := by simp
  rw [e]
  refine (start _ .M _ rfl os a b).trans ?_
  rw [enc_snoc]
  -- the tape above the first walked digit ends in 1
  have hQ : ∃ PP, enc (P ++ [stop] ++ (W.map pd).reverse) blank = cons true PP ∧
      Reach ⟨PP, cons true (lo u (v + 1) (cons true (lfo os (RA a b)))), .E⟩
        ⟨f (enc P blank), cons true (lfo ((u, v + 1) :: W) (cons true (lfo os (RA a b)))), .E⟩ := by
    cases W with
    | nil =>
      refine ⟨f (enc P blank), ?_, Reach.refl _⟩
      simp only [List.map_nil, List.reverse_nil, List.append_nil]
      rw [enc_snoc, iw_ends1 stop f hf]
    | cons w0 W' =>
      refine ⟨pdm w0 (enc (W'.map pd).reverse (cons true (f (enc P blank)))), ?_, ?_⟩
      · simp only [List.map_cons, List.reverse_cons, ← List.append_assoc]
        rw [enc_snoc, iw_pd, enc_append, enc_snoc, iw_ends1 stop f hf]
      · exact left_chain W' w0 _ _
  obtain ⟨PP, hPP, hr⟩ := hQ
  rw [hPP]
  refine Reach.trans ?_ hr
  simp only [iw]; rw [rot1]
  cases v with
  | zero => exact Reach.of (mwalk0 u PP _)
  | succ w =>
    have h := mwalkS u w PP (lfo os (RA a b))
    refine Reach.of (h.trans ?_)
    rw [rot false true w, rep_cons2 (w + 1) false true]; rfl

/-- O-M1: the walk stops at `d0 x (y + 2)`, which becomes `d1 (x + 1) (y + 1)`; the walked digits are carried, the
`M` is used up and the digits below it are rebuilt. -/
theorem r_om1 (P : List It) (x y : Nat) (W : List (Nat × Nat)) (u v : Nat) (os : List (Nat × Nat)) (a b : Nat) :
    Reach (Kc (P ++ [.d false x (y + 2)] ++ (W.map pd).reverse ++ [.d true (u + 2) (v + 1), .M] ++ (os.map pd).reverse) (a + 1) (b + 1))
      (Kc (P ++ [.d true (x + 1) (y + 1)] ++ (((u, v + 1) :: W).map cd).reverse ++ (bsh 0 os).1
        ++ [.d true ((bsh 0 os).2 + 1) (a + 1)]) (b + 4) 1) := by
  refine (walk P _ _ rfl W u v os a b).trans ?_
  refine (Reach.of (lstopS x y (enc P blank) _)).trans ?_
  have e : rep y [true, false] (cons true (cons false (cons false (cons true (rep x [false, true] (enc P blank))))))
      = enc (P ++ [.d true (x + 1) (y + 1)]) blank := by
    rw [enc_snoc]; simp only [iw]; rw [rep_cons2 y true false]; rfl
  rw [e]
  refine (cchain _ _ _).trans ?_
  refine (Reach.of (csw _ _)).trans ?_
  rw [cfold_eq, ← enc_append]
  exact b_tail _ 0 os a b

/-- WM1: the walk stops at a wall `d1 1 (V + 1)`; the carry is deferred to `ins P`, the walked digits are rebuilt
(shifted), and the digits below `M` are carried. -/
theorem r_wm1 (P P' : List It) (V : Nat) (h : ins P = some P') (W : List (Nat × Nat)) (u v : Nat)
    (os : List (Nat × Nat)) (a b : Nat) :
    Reach (Kc (P ++ [.d true 1 (V + 1)] ++ (W.map pd).reverse ++ [.d true (u + 2) (v + 1), .M] ++ (os.map pd).reverse) (a + 1) (b + 1))
      (Kc (P' ++ (bsh V ((u, v + 1) :: W)).1 ++ [.d false (v + 1) 0] ++ (os.map cd).reverse) (a + 2) (b + 3)) := by
  refine (walk P _ _ rfl W u v os a b).trans ?_
  refine (wall_turn P P' V h _).trans ?_
  refine (bchain _ _ _).trans ?_
  rw [bfold_eq]
  refine (Reach.of (bsw _ _)).trans ?_
  have e : cons false (cons false (cons false (cons false (rep (bsh V ((u, v + 1) :: W)).2 [false, true]
      (enc (bsh V ((u, v + 1) :: W)).1 (enc P' blank))))))
      = cons false (cons false (enc (P' ++ (bsh V ((u, v + 1) :: W)).1 ++ [.d false (v + 1) 0]) blank)) := by
    rw [enc_snoc, enc_append]; rfl
  rw [e]
  exact c_tail _ os a b

end H83065
