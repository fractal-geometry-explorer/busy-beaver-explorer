import Chain

/-!
# The last stretch: from the failing list state to the halt

Tenth piece of the certificate (`CERT_PLAN.md`).  The list machine stops at a crossing state whose even bounce is
blocked: the right sweep over the far part comes back to the lone 1 in state A.  From there the machine makes a few
more passes over the whole tape, each one a left sweep from C, the left end, and a right sweep (`passG`), followed by
a handful of steps among the cells to the right of the turning point (`loc`, a plain simulator on a finite list of
cells).  `tailRun` computes these passes on the packed tape, with the bulk taken through each pass by `bulkN`, until
`loc` meets the halting transition.  `tail_halts`: if `firstRun ps` evaluates to `true`, the machine halts from the
tape of `absP ps`.
-/

open TM

namespace H58953

/-- A whole pass: left sweep over `w` from `pst q`, the left end, the right sweep back over its output. -/
theorem passG (w : List Bool) (p q : Bool) (R : Tape) : ∃ n,
    steps n (onL (zl2 w (pre p)) R (pst q)) =
      some (rswC (pre (bne p (par q w))) R (rswL false [false] (sx q w).reverse)) := by
  have h1 := sweep2 w (pre p) q R
  have h2 := lend p (par q w) (zl2 (sx q w).reverse R)
  obtain ⟨m, h3⟩ := rs_from (sx q w).reverse [false] (pre (bne p (par q w))) R
  exact ⟨_, steps_seq trans (steps_seq trans h1 h2) h3⟩

/-- The pass on a word with a bulk behind it. -/
theorem pass_bulk (q : Bool) (wn U : List Bool) :
    rswL false [false] (sx q (wn ++ (il U).reverse)).reverse =
      apB (il (qs (par (par q wn) U) U)).reverse
        (rswL false [false] (qs (par (par (par q wn) U) U) wn.reverse)) := by
  have hC : par q (wn ++ (il U).reverse) = par (par q wn) U := by rw [par_append, par_reverse, par_il]
  rw [sx_reverse, hC, List.reverse_append, List.reverse_reverse]
  have h := split_sweep U wn.reverse [] (par (par q wn) U)
  rw [List.append_nil, List.append_nil] at h
  rw [h]
  exact rswL_acc _ false [false] _

/-- The pass on the packed tape, with the parity `c` of the whole word given: the new window, the state the right
sweep ends in, and the new bulk. -/
def passN (q : Bool) (wn : List Bool) (m u : Nat) (c : Bool) : Option (List Bool × Bool × Nat) :=
  match bulkN 0 m u [c] with
  | some (u', [pc]) =>
    if pc = par q wn then
      match rswL false [false] (qs pc wn.reverse) with
      | (Wn, e, none) => some (Wn, e, u')
      | _ => none
    else none
  | _ => none

theorem passN_sound (q : Bool) (wn : List Bool) (m u : Nat) (c : Bool) (Wn : List Bool) (e : Bool) (u' : Nat)
    (h : passN q wn m u c = some (Wn, e, u')) :
    rswL false [false] (sx q (wn ++ (il (bitsL m u)).reverse)).reverse =
        (Wn ++ (il (bitsL m u')).reverse, e, none) ∧
      par q (wn ++ (il (bitsL m u)).reverse) = c := by
  unfold passN at h
  rcases hb : bulkN 0 m u [c] with _ | ⟨u1, pl⟩
  · rw [hb] at h; simp at h
  · rw [hb] at h
    obtain ⟨hr, hp⟩ := bulkN_sound 0 m u [c] u1 pl hb
    simp only [rnL] at hr
    simp only [parsL] at hp
    subst hp
    simp only [] at h
    split at h
    · rename_i hpc
      -- hpc : par c U = par q wn
      have hx := par_x (bitsL m u) c
      have hy := par_x (bitsL m u) (par q wn)
      have hc : par (par q wn) (bitsL m u) = c := by
        rw [hy]; rw [hx] at hpc
        revert hpc
        cases par false (bitsL m u) <;> cases c <;> cases par q wn <;> simp
      rcases hw : rswL false [false] (qs (par c (bitsL m u)) wn.reverse) with ⟨W1, e1, ro⟩
      rw [hw] at h
      cases ro with
      | some r => simp at h
      | none =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hW, he, hu⟩ := h
        subst hW; subst he; subst hu
        constructor
        · rw [pass_bulk, hc, hw, hr]; rfl
        · rw [par_append, par_reverse, par_il]; exact hc
    · simp at h

/-- Both guesses for the parity. -/
def pass2 (q : Bool) (wn : List Bool) (m u : Nat) : Option (List Bool × Bool × Nat) :=
  match passN q wn m u false with
  | some x => some x
  | none => passN q wn m u true

theorem pass2_sound (q : Bool) (wn : List Bool) (m u : Nat) (Wn : List Bool) (e : Bool) (u' : Nat)
    (h : pass2 q wn m u = some (Wn, e, u')) :
    rswL false [false] (sx q (wn ++ (il (bitsL m u)).reverse)).reverse =
      (Wn ++ (il (bitsL m u')).reverse, e, none) := by
  unfold pass2 at h
  split at h
  · rename_i x hx
    cases h
    exact (passN_sound q wn m u false Wn e u' hx).1
  · exact (passN_sound q wn m u true Wn e u' h).1

/-! ## The cells to the right of the turning point -/

inductive LR where
  | halt
  | turn (stk rs : List Bool)
  | fail

/-- The machine on a finite list of cells `rs` (blank beyond), with the cells `stk` it has put behind it.  It stops
at the halting transition, or in state A on a 1 (the next turning point), and fails if it would have to go left
beyond `stk` otherwise. -/
def loc : Nat → List Bool → List Bool → St → LR
  | 0, _, _, _ => .fail
  | f + 1, stk, rs, q =>
    match trans q (rs.headD false) with
    | none => .halt
    | some (w, .R, q') => loc f (w :: stk) rs.tail q'
    | some (w, .L, q') =>
      if q = .A then .turn stk rs.tail
      else match stk with
        | [] => .fail
        | x :: stk' => loc f stk' (x :: w :: rs.tail) q'

theorem app_head (rs : List Bool) : app rs blank 0 = rs.headD false := by
  cases rs <;> rfl

theorem tail_app (rs : List Bool) : tail (app rs blank) = app rs.tail blank := by
  cases rs <;> rfl

/-- What a result of `loc` says about the configuration it started from. -/
def LRok (L : Tape) (c : Config) : LR → Prop
  | .halt => Halts trans c
  | .turn s r => ∃ n, steps n c = some ⟨app s L, cons true (app r blank), .A⟩
  | .fail => True

theorem LRok_step (L : Tape) (c c' : Config) (hs : step c = some c') : ∀ r, LRok L c' r → LRok L c r := by
  intro r h
  cases r with
  | halt =>
    obtain ⟨n, d, h1, h2⟩ := h
    exact ⟨n + 1, d, (steps_succ_of_step trans n hs).trans h1, h2⟩
  | turn s r =>
    obtain ⟨n, h1⟩ := h
    exact ⟨n + 1, (steps_succ_of_step trans n hs).trans h1⟩
  | fail => trivial

theorem loc_sound (L : Tape) : ∀ (f : Nat) (stk rs : List Bool) (q : St),
    LRok L ⟨app stk L, app rs blank, q⟩ (loc f stk rs q) := by
  intro f
  induction f with
  | zero => intro stk rs q; trivial
  | succ f ih =>
    intro stk rs q
    unfold loc
    rcases ht : trans q (rs.headD false) with _ | ⟨w, d, q'⟩
    · -- halt
      exact ⟨0, _, rfl, by show TM.step trans _ = none; simp only [TM.step, app_head, ht]⟩
    · cases d with
      | R =>
        have hs : step ⟨app stk L, app rs blank, q⟩ = some ⟨app (w :: stk) L, app rs.tail blank, q'⟩ := by
          show TM.step trans _ = _
          simp only [TM.step, app_head, ht, tail_app]; rfl
        exact LRok_step L _ _ hs _ (ih (w :: stk) rs.tail q')
      | L =>
        show LRok L _ (if q = .A then .turn stk rs.tail else _)
        split
        · rename_i hq
          subst hq
          -- A moves left only on a 1
          cases rs with
          | nil => simp [trans] at ht
          | cons x rs =>
            cases x with
            | false => simp [trans] at ht
            | true => exact ⟨0, rfl⟩
        · cases stk with
          | nil => trivial
          | cons x stk' =>
            have hs : step ⟨app (x :: stk') L, app rs blank, q⟩ =
                some ⟨app stk' L, app (x :: w :: rs.tail) blank, q'⟩ := by
              show TM.step trans _ = _
              simp only [TM.step, app_head, ht, tail_app]; rfl
            exact LRok_step L _ _ hs _ (ih stk' (x :: w :: rs.tail) q')

/-- The cells of a word of letters. -/
def cz : List Bool → List Bool
  | [] => []
  | x :: xs => lt2 x ++ cz xs

theorem zl2_cz (xs : List Bool) (S : Tape) : zl2 xs S = app (cz xs) S := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [zl2, cz, ih, app_app]

/-- A guess at the letters of a list of cells (checked where it is used). -/
def unlG : List Bool → List Bool
  | a :: _ :: r => (!a) :: unlG r
  | _ => []

/-! ## The passes -/

/-- State A on a 1 with the word `W` behind it. -/
def CA (W : List Bool) (p : Bool) (R : Tape) : Config := ⟨zl2 W (pre p), cons true R, .A⟩

/-- The passes on the packed tape until the halt. -/
def tailRun : Nat → List Bool → Nat → Nat → List Bool → Bool
  | 0, _, _, _, _ => false
  | f + 1, wn, m, u, rs =>
    match pass2 true wn m u with
    | none => false
    | some (Wn, e, u') =>
      match loc 4096 [] (false :: rs) (fst e) with
      | .halt => true
      | .turn stk rs' => cz (unlG stk) = stk && tailRun f (unlG stk ++ Wn) m u' rs'
      | .fail => false

theorem tailRun_sound : ∀ (f : Nat) (wn : List Bool) (m u : Nat) (rs : List Bool),
    tailRun f wn m u rs = true → ∀ p, Halts trans (CA (wn ++ (il (bitsL m u)).reverse) p (app rs blank)) := by
  intro f
  induction f with
  | zero => intro wn m u rs h; simp [tailRun] at h
  | succ f ih =>
    intro wn m u rs h p
    unfold tailRun at h
    rcases hp : pass2 true wn m u with _ | ⟨Wn, e, u'⟩
    · rw [hp] at h; simp at h
    · rw [hp] at h
      simp only [] at h
      have hw := pass2_sound true wn m u Wn e u' hp
      -- the step off the 1, the pass, and the cells on the right
      have h0 : steps 1 (CA (wn ++ (il (bitsL m u)).reverse) p (app rs blank)) =
          some (onL (zl2 (wn ++ (il (bitsL m u)).reverse) (pre p)) (cons false (app rs blank)) (pst true)) := rfl
      obtain ⟨n1, h1⟩ := passG (wn ++ (il (bitsL m u)).reverse) p true (cons false (app rs blank))
      rw [hw] at h1
      have h01 := steps_seq trans h0 h1
      have hl := loc_sound (zl2 (Wn ++ (il (bitsL m u')).reverse)
        (pre (bne p (par true (wn ++ (il (bitsL m u)).reverse))))) 4096 [] (false :: rs) (fst e)
      rcases hr : loc 4096 [] (false :: rs) (fst e) with _ | ⟨stk, rs'⟩ | _
      · rw [hr] at hl
        obtain ⟨n, d, g1, g2⟩ := hl
        exact ⟨_, d, steps_seq trans h01 g1, g2⟩
      · rw [hr] at hl h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hz, ht⟩ := h
        obtain ⟨n, g1⟩ := hl
        have hH := ih (unlG stk ++ Wn) m u' rs' ht (bne p (par true (wn ++ (il (bitsL m u)).reverse)))
        have e1 : (⟨app stk (zl2 (Wn ++ (il (bitsL m u')).reverse)
              (pre (bne p (par true (wn ++ (il (bitsL m u)).reverse))))), cons true (app rs' blank), .A⟩ : Config) =
            CA (unlG stk ++ Wn ++ (il (bitsL m u')).reverse) (bne p (par true (wn ++ (il (bitsL m u)).reverse)))
              (app rs' blank) := by
          show _ = (⟨zl2 _ _, _, _⟩ : Config)
          rw [List.append_assoc, zl2_append (unlG stk), zl2_cz (unlG stk), hz]
        rw [e1] at g1
        obtain ⟨n2, d, g2, g3⟩ := hH
        exact ⟨_, d, steps_seq trans (steps_seq trans h01 g1) g2, g3⟩
      · rw [hr] at h; simp at h

/-- The blocked even bounce of the packed crossing state, then the passes. -/
def firstRun (ps : PS) : Bool :=
  match ps.st with
  | .T2 N (true :: On) _ s r =>
    !(par true N) &&
    match pass2 false (true :: On) ps.m ps.u with
    | some (Wn, true, u') =>
      tailRun 64 Wn ps.m u'
        (cz (sx true N).reverse ++ lt2 true ++ cz (s ++ bitsL ps.k ps.sN) ++ (if r then [true] else []))
    | _ => false
  | _ => false

theorem rt_app (r : Bool) : rt r = app (if r then [true] else []) blank := by
  cases r <;> rfl

theorem tail_halts (ps : PS) (h : firstRun ps = true) : Halts trans (cfg (absP ps)) := by
  unfold firstRun at h
  rcases hst : ps.st with ⟨w, p, s, r⟩ | ⟨N, O, p, s, r⟩ | ⟨W, Z, p⟩
  · rw [hst] at h; simp at h
  · rw [hst] at h
    cases O with
    | nil => simp at h
    | cons o On =>
      cases o with
      | false => simp at h
      | true =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨hN, h⟩ := h
        rcases hp : pass2 false (true :: On) ps.m ps.u with _ | ⟨Wn, e, u'⟩
        · rw [hp] at h; simp at h
        · rw [hp] at h
          cases e with
          | false => simp at h
          | true =>
            simp only [] at h
            have hw := pass2_sound false (true :: On) ps.m ps.u Wn true u' hp
            have ha : absP ps = .T2 N (true :: On ++ (il (bitsL ps.m ps.u)).reverse) p (s ++ bitsL ps.k ps.sN) r := by
              unfold absP; rw [hst]; rfl
            rw [ha]
            show Halts trans (Turn2 N _ p _ (rt r))
            have g1 := cross_near N (true :: On ++ (il (bitsL ps.m ps.u)).reverse) p (s ++ bitsL ps.k ps.sN) (rt r)
            rw [hN] at g1
            have g2 := o_even (zl2 (true :: On ++ (il (bitsL ps.m ps.u)).reverse) (pre p))
              (zl2 (sx true N).reverse (app (lt2 true) (zl2 (s ++ bitsL ps.k ps.sN) (rt r))))
            obtain ⟨n3, g3⟩ := passG (true :: On ++ (il (bitsL ps.m ps.u)).reverse) p false
              (cons true (zl2 (sx true N).reverse (app (lt2 true) (zl2 (s ++ bitsL ps.k ps.sN) (rt r)))))
            have hw' : rswL false [false] (sx false (true :: On ++ (il (bitsL ps.m ps.u)).reverse)).reverse =
                (Wn ++ (il (bitsL ps.m u')).reverse, true, none) := hw
            rw [hw'] at g3
            have hH := tailRun_sound 64 Wn ps.m u' _ h
              (bne p (par false (true :: On ++ (il (bitsL ps.m ps.u)).reverse)))
            have eR : zl2 (sx true N).reverse (app (lt2 true) (zl2 (s ++ bitsL ps.k ps.sN) (rt r))) =
                app (cz (sx true N).reverse ++ lt2 true ++ cz (s ++ bitsL ps.k ps.sN) ++ (if r then [true] else []))
                  blank := by
              rw [zl2_cz, zl2_cz, rt_app, app_app, app_app, app_app]
            rw [eR] at g1 g2 g3
            obtain ⟨n4, d, g4, g5⟩ := hH
            exact ⟨_, d, steps_seq trans (steps_seq trans (steps_seq trans g1 g2) g3) g4, g5⟩
  · rw [hst] at h; simp at h

end H58953
