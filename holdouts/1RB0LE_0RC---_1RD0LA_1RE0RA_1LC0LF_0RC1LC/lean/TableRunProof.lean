import TableRet

/-! # The program of `TableRun.lean` does what the machine does

`bounces_spec`: a run of `bounces` is a run of the machine, with at least as many steps as it counted.  `group`: the commonest eight bounces
at once.  Whole passes are in `Pass.lean`, the moves and the check in `MovesProof.lean`. -/

namespace H36703

open TM

/-! ## The bounces, with step counts -/

/-- `Ret` with a lower bound for the number of steps. -/
def RetN (T : Tape) (c : Nat) (o : Tape → Config) (n : Nat) : Prop := ∀ R, ReachGe trans (inF T c R) (o R) n

theorem Reach.ge {a b : Config} (h : Reach a b) : ReachGe H36703.trans a b 0 := by
  obtain ⟨n, h⟩ := h; exact ⟨n + 1, Nat.zero_le _, h⟩
theorem Ret.toN {T : Tape} {c : Nat} {o : Tape → Config} (h : Ret T c o) : RetN T c o 0 := fun R => (h R).ge

theorem geCast {n m : Nat} {a b a' b' : Config} (h : steps n a = some b) (hn : m ≤ n) (ha : a' = a) (hb : b' = b) :
    ReachGe trans a' b' m := by subst ha hb; exact ⟨n, hn, h⟩

macro "pieceN " t:term : tactic => `(tactic| exact geCast $t (by omega) (by tape_eq) (by tape_eq))

theorem in_valueN {T : Tape} (hT : T 0 = true) (z c : Nat) (R : Tape) :
    ReachGe trans (inF (block 1 (block (4 * (z + 1) + 1) T)) c R) (inF T z (more c R)) 26 := by
  rw [eta hT]; unfold more; pieceN pass_value c z (tail T) R

theorem outD_moreN (Y : Tape) (c : Nat) (R : Tape) :
    ReachGe trans (outD Y (more c R)) (outD (block (4 * (c + 1) + 1) (block 1 Y)) R) (42 * c + 20) := by
  unfold more; pieceN outD_value c Y R

theorem outM_moreN (Y : Tape) (c : Nat) (R : Tape) :
    ReachGe trans (outM Y (more c R)) (outD (block (4 * (c + 1) + 2) Y) R) (42 * c + 20) := by
  unfold more
  cases c with
  | zero => pieceN outM_value1 Y R
  | succ c => pieceN outM_value c Y R

/-- The wall T, then the value c+1, then the values of V, each with a separator before it. -/
def wall : Tape → Nat → List Nat → Tape
  | T, c, [] => block (4 * (c + 1) + 1) T
  | T, c, v :: V => wall (block 1 (block (4 * (c + 1) + 1) T)) v V

/-- The wall Y and the values of V, each with a separator before it. -/
def wall' (Y : Tape) : List Nat → Tape
  | [] => Y
  | v :: V => wall (block 1 Y) v V

/-- Steps for passing the values of V, once in each direction. -/
def wt : List Nat → Nat
  | [] => 0
  | v :: V => 42 * v + 46 + wt V

theorem wt_append (V W : List Nat) : wt (V ++ W) = wt V + wt W := by
  induction V with
  | nil => simp [wt]
  | cons v V ih => simp only [List.cons_append, wt, ih]; omega

/-- **An ordinary bounce** of a whole wall. -/
theorem bounceN {T Y : Tape} (hT : T 0 = true) {c n : Nat} (h : RetN T c (outD Y) n) (V : List Nat) :
    ReachGe trans (atEnd (wall T c V)) (atEnd (wall' Y (V ++ [0]))) (n + wt V) := by
  induction V generalizing T Y c n with
  | nil => exact ReachGe.mono trans (((at_last hT c).ge.trans trans (h _)).trans trans (outD_blank Y).ge) (by simp only [wt]; omega)
  | cons v V ih =>
    have h' : RetN (block 1 (block (4 * (c + 1) + 1) T)) v (outD (block (4 * (v + 1) + 1) (block 1 Y))) (26 + n + (42 * v + 20)) :=
      fun R => ((in_valueN hT c v R).trans trans (h _)).trans trans (outD_moreN Y v R)
    have := ih rfl h'
    have e : wall' (block (4 * (v + 1) + 1) (block 1 Y)) (V ++ [0]) = wall (block 1 Y) v (V ++ [0]) := by cases V <;> rfl
    rw [e] at this
    exact ReachGe.mono trans this (by simp only [wt]; omega)

/-- A bounce that comes back just behind a marker: the next value goes into the marker. -/
theorem bounceM {T Y : Tape} (hT : T 0 = true) {c n : Nat} (h : RetN T c (outM Y) n) (v : Nat) (V : List Nat) :
    ReachGe trans (atEnd (wall T c (v :: V))) (atEnd (wall' (block (4 * v + 6) Y) (V ++ [0]))) (n + wt (v :: V)) := by
  have h' : RetN (block 1 (block (4 * (c + 1) + 1) T)) v (outD (block (4 * (v + 1) + 2) Y)) (26 + n + (42 * v + 20)) :=
    fun R => ((in_valueN hT c v R).trans trans (h _)).trans trans (outM_moreN Y v R)
  exact ReachGe.mono trans (bounceN rfl h' V) (by simp only [wt]; omega)

theorem flipB {T Y : Tape} (hT : T 0 = true) {c : Nat} (h : Ret T c (outB Y)) (V : List Nat) :
    Reach (atEnd (wall T c V)) (atEnd (block 2 (flipV V Y))) := by
  induction V generalizing T Y c with
  | nil => exact flip_bounce hT h
  | cons v V ih => exact ih rfl (ret_flip_value hT h v)

/-! ## The program's state -/

abbrev Far := Option (Queue × List (Nat × Nat))

def farVals : Far → List Nat
  | none => []
  | some (q, R₂) => runVals 0 q.runs ++ vals R₂

/-- The values right of the place where the wall is open. -/
def right (R : List (Nat × Nat)) (p : Nat) (far : Far) : List Nat := vals R ++ farVals far ++ List.replicate p 0

def conf (s : State) : Config := atEnd (wall (den s.T) s.c (right s.R s.p s.far))

def Good (s : State) : Prop := den s.T 0 = true ∧ s.w ≤ wt (right s.R s.p s.far)

theorem putVal_spec (v k : Nat) (R : List (Nat × Nat)) : vals (putVal v k R) = List.replicate k v ++ vals R := by
  unfold putVal
  split
  · rename_i h; subst h; rfl
  · exact pushVal_spec v k R

/-- The turn and the end step after a flip. -/
theorem turn_spec {f : Nat} {Z : Wall} {s : State} (h : turn f Z = some s) : Reach (atEnd (block 2 (den Z))) (conf s) ∧ Good s := by
  unfold turn at h
  rw [pop_spec Z]
  generalize pop Z = q at h ⊢
  obtain ⟨t, Z₁⟩ := q
  dsimp only at h ⊢
  rw [pop_spec Z₁]
  generalize pop Z₁ = q at h ⊢
  obtain ⟨u, X⟩ := q
  dsimp only at h ⊢
  split at h
  · rename_i hh
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hh
    obtain ⟨⟨⟨rfl, hu⟩, hu1⟩, hX⟩ := hh
    split at h
    · rename_i Y e
      cases h
      have h1 := ret_spec e
      rw [show u / 4 = u / 4 - 1 + 1 by omega] at h1
      have h2 := bounce_turn (solid_spec hX) h1
      rw [← four_odd hu hu1] at h2
      refine ⟨h2.trans ?_, ?_⟩
      · have h3 := end_step_row (block 5 (block 1 (den Y)))
        have e' : conf ⟨push 5 (pushAlt false 0 Y), 0, [], 0, 0, none⟩ = atEnd (block 5 (block 5 (block 1 (den Y)))) := by
          simp only [conf, push_spec, pushAlt_spec]; rfl
        rw [e']; exact h3
      · exact ⟨by simp only [push_spec]; rfl, Nat.zero_le _⟩
    · cases h
  · cases h

/-- What a run of `n` moves shows. -/
def Sound (f n : Nat) : Prop := ∀ s a s' a', Good s → bounces f n s a = (s', a') →
  ∃ d, a' = a + d ∧ Good s' ∧ ReachGe trans (conf s) (conf s') d

theorem Sound.step {f n : Nat} (ih : Sound f n) {s s₁ : State} {a k : Nat} {q : State × Nat} (hs : Good s₁)
    (h₁ : ReachGe trans (conf s) (conf s₁) k) (h : bounces f n s₁ (a + k) = q) :
    ∃ d, q.2 = a + d ∧ Good q.1 ∧ ReachGe trans (conf s) (conf q.1) d := by
  obtain ⟨d, e, g, r⟩ := ih s₁ (a + k) q.1 q.2 hs h
  exact ⟨k + d, by omega, g, h₁.trans trans r⟩

theorem stay {s : State} (hs : Good s) (a : Nat) : ∃ d, a = a + d ∧ Good s ∧ ReachGe trans (conf s) (conf s) d :=
  ⟨0, rfl, hs, ReachGe.refl trans _⟩

theorem right_snoc (R : List (Nat × Nat)) (p : Nat) (far : Far) : right R p far ++ [0] = right R (p + 1) far := by
  unfold right; rw [List.append_assoc, List.replicate_succ']

/-- An ordinary bounce of the state. -/
theorem stepD {T Y : Wall} {c p w v : Nat} {R R' : List (Nat × Nat)} {p' w' : Nat} {far far' : Far} (hs : Good ⟨T, c, R, p, w, far⟩)
    (h : Ret (den T) c (outD (den Y))) (hr : right R (p + 1) far = v :: right R' p' far') (hw : w' ≤ w - 42 * v) :
    Good ⟨pushAlt false 0 Y, v, R', p', w', far'⟩ ∧ ReachGe trans (conf ⟨T, c, R, p, w, far⟩) (conf ⟨pushAlt false 0 Y, v, R', p', w', far'⟩) w := by
  have h1 := bounceN hs.1 h.toN (right R p far)
  have hw0 := hs.2
  dsimp only at hw0
  have e := congrArg wt hr
  rw [← right_snoc, wt_append] at e
  simp only [wt] at e
  refine ⟨⟨by rw [pushAlt_spec]; rfl, by dsimp only; omega⟩, ?_⟩
  rw [right_snoc, hr] at h1
  have e' : conf ⟨pushAlt false 0 Y, v, R', p', w', far'⟩ = atEnd (wall' (den Y) (v :: right R' p' far')) := by
    simp only [conf, pushAlt_spec]; rfl
  rw [e']
  exact ReachGe.mono trans h1 (by omega)

/-- A bounce of the state that comes back just behind a marker. -/
theorem stepM {T Y : Wall} {c p w u v : Nat} {R R' : List (Nat × Nat)} {V : List Nat} {p' w' : Nat} {far far' : Far} (hs : Good ⟨T, c, R, p, w, far⟩)
    (h : Ret (den T) c (outM (den Y))) (hr : right R p far = u :: V) (hr' : V ++ [0] = v :: right R' p' far')
    (hw : w' ≤ w - 42 * u - 42 * v - 46) :
    Good ⟨pushAlt false 0 (push (4 * u + 6) Y), v, R', p', w', far'⟩ ∧
      ReachGe trans (conf ⟨T, c, R, p, w, far⟩) (conf ⟨pushAlt false 0 (push (4 * u + 6) Y), v, R', p', w', far'⟩) w := by
  have h1 := bounceM hs.1 h.toN u V
  have hw0 := hs.2
  dsimp only at hw0
  have e := congrArg wt hr'
  rw [wt_append] at e
  simp only [wt] at e
  rw [hr] at hw0
  simp only [wt] at hw0
  refine ⟨⟨by rw [pushAlt_spec]; rfl, by dsimp only; omega⟩, ?_⟩
  rw [hr'] at h1
  have e' : conf ⟨pushAlt false 0 (push (4 * u + 6) Y), v, R', p', w', far'⟩ = atEnd (wall' (block (4 * u + 6) (den Y)) (v :: right R' p' far')) := by
    simp only [conf, pushAlt_spec, push_spec]; rfl
  rw [e', show conf ⟨T, c, R, p, w, far⟩ = atEnd (wall (den T) c (u :: V)) by rw [← hr]; rfl]
  exact ReachGe.mono trans h1 (by simp only [wt]; omega)

/-- One run of the regular stretch, or what stands right of it, is moved to R: nothing changes. -/
theorem nearer_spec (c : Nat) (T : Wall) (R : List (Nat × Nat)) (p w : Nat) (far : Far) :
    conf (nearer c T R p w far) = conf ⟨T, c, R, p, w, far⟩ ∧ (Good ⟨T, c, R, p, w, far⟩ → Good (nearer c T R p w far)) := by
  have key : (nearer c T R p w far).T = T ∧ (nearer c T R p w far).c = c ∧ (nearer c T R p w far).w = w ∧
      right (nearer c T R p w far).R (nearer c T R p w far).p (nearer c T R p w far).far = right R p far := by
    unfold nearer
    split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · rename_i q R₂
      split
      · rename_i h
        have h : q.runs = [] := Queue.popL_none h
        refine ⟨rfl, rfl, rfl, ?_⟩
        simp [right, farVals, h, runVals, vals_append]
      · rename_i k q' h
        have h := Queue.popL_runs h
        refine ⟨rfl, rfl, rfl, ?_⟩
        have e : vals (putVal 0 k [(if q'.size % 2 = 0 then 2 else 1, 1)]) = List.replicate k 0 ++ [after q'.runs.length] := by
          rw [putVal_spec, Queue.size_runs]; rfl
        dsimp only
        split
        · simp [right, farVals, h, runVals, pushVal_spec, e, vals]
        · simp [right, farVals, h, runVals, vals_append, e]
  obtain ⟨h1, h2, h3, h4⟩ := key
  exact ⟨by simp only [conf, h1, h2, h4], fun g => ⟨by rw [h1]; exact g.1, by rw [h3, h4]; exact g.2⟩⟩

theorem gather_spec {R R' : List (Nat × Nat)} {q q' : Queue} (h : gather R q = (R', q')) :
    vals R'.reverse ++ runVals 0 q'.runs = vals R.reverse ++ runVals 0 q.runs := by
  fun_induction gather R q with
  | case1 v k R q hc ih =>
    rw [ih h, Queue.pushL_runs]
    simp [vals_append, vals, runVals, hc.2, after, Queue.size_runs]
  | case2 => cases h; rfl
  | case3 => cases h; rfl

theorem cut_spec {R₂ R A B : List (Nat × Nat)} (h : cut R₂ R = (A, B)) : vals B.reverse ++ vals A = vals R.reverse ++ vals R₂ := by
  fun_induction cut R₂ R with
  | case1 => cases h; rfl
  | case2 => cases h; rfl
  | case3 R₂ x R _ ih => rw [ih h]; simp [vals_append, vals]

/-- The flip of everything right of the wall Y. -/
theorem flipRight_spec (R : List (Nat × Nat)) (p : Nat) (far : Far) (Y : Wall) :
    den (flipRight R p far Y) = flipV (right R p far) (den Y) := by
  have main : ∀ (q : Queue) (R₂ R' : List (Nat × Nat)), vals R'.reverse ++ runVals 0 q.runs ++ vals R₂ = vals R ++ farVals far →
      den (flipVals [(0, p)] (flipVals R₂ (if (gather R' q).2.isEmpty then flipVals (gather R' q).1.reverse Y
        else .clean (gather R' q).2 :: flipVals (gather R' q).1.reverse Y))) = flipV (right R p far) (den Y) := by
    intro q R₂ R' h
    have hg := gather_spec (R := R') (q := q) rfl
    have e : den (if (gather R' q).2.isEmpty then flipVals (gather R' q).1.reverse Y
        else .clean (gather R' q).2 :: flipVals (gather R' q).1.reverse Y) =
        flipV (runVals 0 (gather R' q).2.runs) (flipV (vals (gather R' q).1.reverse) (den Y)) := by
      split
      · rename_i he; rw [Queue.isEmpty_runs.1 he, flipVals_spec]; rfl
      · rw [den, flipVals_spec]
    rw [flipVals_spec, flipVals_spec, e, ← flipV_append (vals (gather R' q).1.reverse), hg, ← flipV_append, ← flipV_append, ← List.append_assoc, right, ← h]
    simp [vals]
  unfold flipRight
  match far with
  | some (q, R₂) => exact main q R₂ R.reverse (by simp [farVals])
  | none =>
    refine main Queue.empty (cut [] R.reverse).1 (cut [] R.reverse).2 ?_
    have := cut_spec (R₂ := []) (R := R.reverse) rfl
    have e : runVals 0 Queue.empty.runs = [] := rfl
    rw [e, List.append_nil, this]; simp [vals, farVals]

theorem turnRound_spec {f n : Nat} (ih : Sound f n) {T : Wall} {c : Nat} {R : List (Nat × Nat)} {p w a : Nat} {far : Far} {q : State × Nat}
    (hs : Good ⟨T, c, R, p, w, far⟩) (h : bounces.turnRound f n T c R p w far a = q) :
    ∃ d, q.2 = a + d ∧ Good q.1 ∧ ReachGe trans (conf ⟨T, c, R, p, w, far⟩) (conf q.1) d := by
  unfold bounces.turnRound at h
  split at h
  · rename_i Y e
    have hY := ret_spec e
    split at h
    · rename_i v k R
      obtain ⟨g, r⟩ := stepD (v := v) (R' := (v, k + 1) :: R) (p' := p + 1) (far' := far) hs hY (by simp [right, vals, List.replicate_succ]) (Nat.le_refl _)
      exact ih.step g r h
    · rename_i v R
      obtain ⟨g, r⟩ := stepD (v := v) (R' := R) (p' := p + 1) (far' := far) hs hY (by simp [right, vals]) (Nat.le_refl _)
      exact ih.step g r h
    · subst h; exact stay hs a
    · split at h
      · obtain ⟨g, r⟩ := stepD (R' := []) (p' := p) (v := 0) (w' := w) (far' := none) hs hY
          (by simp [right, vals, farVals, List.replicate_succ]) (by omega)
        exact ih.step g r h
      · exact ih.step (a := a) (k := 0) ((nearer_spec c T [] p w _).2 hs) ((nearer_spec c T [] p w _).1 ▸ ReachGe.refl trans _) h
  · rename_i Y e
    have hY := ret_spec e
    split at h
    · rename_i v k R
      obtain ⟨g, r⟩ := stepM (R' := putVal v k R) (p' := p + 1) (u := v) (v := v) (w' := w - 84 * v - 46) (far' := far)
        (V := List.replicate (k + 1) v ++ right R p far) hs hY (by simp [right, vals, List.replicate_succ])
        (by simp [right, putVal_spec, List.replicate_succ, ← List.replicate_succ' (a := 0)]) (by omega)
      exact ih.step g r h
    · rename_i v R
      split at h
      · rename_i v' k R
        obtain ⟨g, r⟩ := stepM (R' := putVal v' k R) (p' := p + 1) (u := v) (v := v') (w' := w - 42 * v - 42 * v' - 46) (far' := far)
          (V := List.replicate (k + 1) v' ++ right R p far) hs hY (by simp [right, vals, List.replicate_succ])
          (by simp [right, putVal_spec, List.replicate_succ, ← List.replicate_succ' (a := 0)]) (by omega)
        exact ih.step g r h
      · subst h; exact stay hs a
      · split at h
        · obtain ⟨g, r⟩ := stepM (R' := []) (p' := p) (u := v) (v := 0) (w' := w - 42 * v - 46) (far' := none)
            (V := List.replicate p 0) hs hY (by simp [right, vals, farVals])
            (by simp [right, vals, farVals, ← List.replicate_succ', List.replicate_succ]) (by omega)
          exact ih.step g r h
        · exact ih.step (a := a) (k := 0) ((nearer_spec c T [(v, 1)] p w _).2 hs) ((nearer_spec c T [(v, 1)] p w _).1 ▸ ReachGe.refl trans _) h
    · subst h; exact stay hs a
    · split at h
      · exact ih.step (a := a) (k := 0) ((nearer_spec c T [] p w _).2 hs) ((nearer_spec c T [] p w _).1 ▸ ReachGe.refl trans _) h
      · split at h
        · subst h; exact stay hs a
        · rename_i p
          obtain ⟨g, r⟩ := stepM (R' := []) (p' := p) (u := 0) (v := 0) (w' := w - 46) (far' := none)
            (V := List.replicate p 0) hs hY (by simp [right, vals, farVals, List.replicate_succ])
            (by simp [right, vals, farVals, ← List.replicate_succ', List.replicate_succ]) (by omega)
          exact ih.step g r h
  · rename_i Y e
    have hY := ret_spec e
    split at h
    · rename_i s ht
      obtain ⟨r, g⟩ := turn_spec ht
      have hf := flipB hs.1 hY (right R p far)
      rw [flipRight_spec] at r
      exact ih.step (a := a) (k := 0) g (hf.trans r).ge h
    · subst h; exact stay hs a
  · subst h; exact stay hs a

theorem wall_pairs (T : Tape) (V : List Nat) (j c : Nat) :
    wall (pairs (j + 1) T) c V = wall T 0 (List.replicate j 0 ++ c :: V) := by
  induction j generalizing T with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ]; exact (ih (block 1 (block 5 T))) ▸ by rw [pairs_flip, pairs_flip]; rfl

theorem wt_zeros (j : Nat) : wt (List.replicate j 0) = 46 * j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [List.replicate_succ, wt, ih]; omega

theorem bounces_spec (f n : Nat) : Sound f n := by
  induction n with
  | zero => intro s a s' a' hs h; unfold bounces at h; cases h; exact stay hs a
  | succ n ih =>
    intro s a s' a' hs h
    obtain ⟨T, c, R, p, w, far⟩ := s
    unfold bounces at h
    split at h
    · rename_i k r
      dsimp only at h
      generalize hr : (if k % 2 = 0 then r else Item.alt false 0 :: r) = r' at h
      split at h
      · rename_i hsol
        have e' : den (.alt false (k + 1) :: r) = pairs (k / 2 + 1) (den r') := by
          rw [← hr]
          split
          · rename_i hk; rw [← altT_pairs, show 2 * (k / 2) + 1 = k + 1 by omega]; rfl
          · rename_i hk
            show altT false (k + 1) (den r) = pairs _ (block 1 (den r))
            rw [← altT_pairs', show 2 * (k / 2) + 2 = k + 1 by omega]
        have er : right (putVal 0 (k / 2) (pushVal c 1 R)) p far = List.replicate (k / 2) 0 ++ c :: right R p far := by
          simp [right, putVal_spec, pushVal_spec]
        refine ih.step (a := a) (k := 0) (s₁ := ⟨r', 0, putVal 0 (k / 2) (pushVal c 1 R), p, w + (42 * c + 46) + k / 2 * 46, far⟩)
          ⟨solid_spec hsol, ?_⟩ ?_ h
        · have := hs.2
          dsimp only at this ⊢
          rw [er, wt_append, wt_zeros]; simp only [wt]; omega
        · have : conf ⟨.alt false (k + 1) :: r, c, R, p, w, far⟩ =
              conf ⟨r', 0, putVal 0 (k / 2) (pushVal c 1 R), p, w + (42 * c + 46) + k / 2 * 46, far⟩ := by
            unfold conf; dsimp only; rw [e', er, wall_pairs]
          rw [this]; exact ReachGe.refl trans _
      · cases h; exact stay hs a
    · rename_i u r
      split at h
      · rename_i hh
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hh
        have er : right (pushVal c 1 R) p far = c :: right R p far := by simp [right, pushVal_spec]
        refine ih.step (a := a) (k := 0) (s₁ := ⟨r, u / 4 - 1, pushVal c 1 R, p, w + (42 * c + 46), far⟩) ⟨solid_spec hh.2, ?_⟩ ?_ h
        · have := hs.2
          dsimp only at this ⊢
          rw [er]; simp only [wt]; omega
        · have : conf ⟨.alt false 0 :: .one u :: r, c, R, p, w, far⟩ = conf ⟨r, u / 4 - 1, pushVal c 1 R, p, w + (42 * c + 46), far⟩ := by
            unfold conf; dsimp only; rw [er]
            show atEnd (wall (block 1 (block u (den r))) c _) = _
            rw [four_odd hh.1.1 hh.1.2, show (4 * (u / 4 - 1 + 1) + 1) / 4 - 1 = u / 4 - 1 by omega]; rfl
          rw [this]; exact ReachGe.refl trans _
      · exact turnRound_spec ih hs h
    · exact turnRound_spec ih hs h

/-! ## The commonest group of bounces -/

set_option linter.unusedSimpArgs false in
/-- Eight bounces (16 moves) in one: two stretches of values 1, 2i+13 and 2j+7 blocks long, are passed. -/
theorem group (r : Wall) (i j k p w : Nat) (R : List (Nat × Nat)) (far : Far) :
    bounces 9 16 ⟨.alt false 0 :: .alt false 0 :: .alt false (2 * i + 12) :: .alt false 0 :: .alt false 0 :: .alt false 0 ::
      .alt false (2 * j + 6) :: .alt false 0 :: r, 0, (0, k + 4) :: R, p, w, far⟩ 0 =
    (⟨.alt false 0 :: .alt false 0 :: r, 0, (0, j + 1) :: (1, 1) :: (0, i + 2) :: (2, 1) :: (0, k + 2) :: R, p + 8,
      w + 46 * i + 46 * j + 632, far⟩, 8 * w + 92 * i + 1272) := by
  have e1 : ∀ m, 1 + m = m + 1 := by omega
  simp [bounces, bounces.turnRound, ret, pop, push, pushAlt, grow, zeros, back, sep, backOnes, solid, putVal, pushVal, flipOne, Nat.add_mod, Nat.add_div, Nat.mul_add, e1]
  omega

set_option linter.unusedSimpArgs false in
/-- The same group after its first bounce, which is how the head comes to the regular stretch. -/
theorem group_first (r : Wall) (i j k p w : Nat) (R : List (Nat × Nat)) (far : Far) :
    bounces 9 14 ⟨.alt true (2 * i + 11) :: .alt false 0 :: .alt false 0 :: .alt false 0 ::
      .alt false (2 * j + 6) :: .alt false 0 :: r, 0, (0, k + 4) :: R, p, w, far⟩ 0 =
    (⟨.alt false 0 :: .alt false 0 :: r, 0, (0, j + 1) :: (1, 1) :: (0, i + 2) :: (2, 1) :: (0, k + 2) :: R, p + 7,
      w + 46 * i + 46 * j + 586, far⟩, 7 * w + 92 * i + 950) := by
  have e1 : ∀ m, 1 + m = m + 1 := by omega
  simp [bounces, bounces.turnRound, ret, pop, push, pushAlt, grow, zeros, back, sep, backOnes, solid, putVal, pushVal, flipOne, Nat.add_mod, Nat.add_div, Nat.mul_add, e1]
  omega

end H36703
