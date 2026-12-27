import Table
import TableRun

/-! # The calculus of the rule table, as a program

`den` is the tape a wall of `TableRun.lean` stands for.  `ret_spec`: what `ret` returns is a true statement `Ret` of `Table.lean`. -/

namespace H36703

open TM

/-! ## The wall as a tape -/

def tok (b : Bool) : Nat := if b then 5 else 1

/-- k+1 blocks by turns, the nearest being `b`. -/
def altT : Bool → Nat → Tape → Tape
  | b, 0, T => block (tok b) T
  | b, k + 1, T => block (tok b) (altT (!b) k T)

/-- The values V, each with a separator on its near side, right of the wall T. -/
def regT : List Nat → Tape → Tape
  | [], T => T
  | v :: V, T => regT V (block 1 (block (4 * (v + 1) + 1) T))

/-- The flip of the values of V. -/
def flipV : List Nat → Tape → Tape
  | [], Y => Y
  | v :: V, Y => flipV V (flip1 v Y)

/-- A list of pairs (v, k), k times the value v+1. -/
def vals : List (Nat × Nat) → List Nat
  | [] => []
  | (v, k) :: R => List.replicate k v ++ vals R

/-- The value behind a run, if m runs follow on its right: a 3 or a 2. -/
def after (m : Nat) : Nat := if m % 2 = 0 then 2 else 1

/-- The values of the runs `ks` (with `e` runs following on the right): each run of the value 1 has its value 2 or 3 behind it. -/
def runVals (e : Nat) : List Nat → List Nat
  | [] => []
  | k :: ks => List.replicate k 0 ++ after (ks.length + e) :: runVals e ks

def den : Wall → Tape
  | [] => blank
  | .one n :: r => block n (den r)
  | .alt b k :: r => altT b k (den r)
  | .vals D N :: r => regT (vals D ++ (vals N).reverse) (den r)
  | .clean q :: r => flipV (runVals 0 q.runs) (den r)

theorem block_zero_blank : block 0 blank = blank := cons_false_blank

theorem altT_add (b : Bool) (k k' : Nat) (T : Tape) :
    altT b (k + 1 + k') T = altT b k (altT (if k % 2 = 1 then b else !b) k' T) := by
  induction k generalizing b with
  | zero => rw [show 0 + 1 + k' = k' + 1 by omega]; simp [altT]
  | succ k ih =>
    rw [show k + 1 + 1 + k' = (k + 1 + k') + 1 by omega]
    simp only [altT, ih]
    by_cases h : k % 2 = 1
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right h, ite_eq_left (by omega)]; simp

theorem pushAlt_spec (b : Bool) (k : Nat) (r : Wall) : den (pushAlt b k r) = altT b k (den r) := by
  unfold pushAlt
  split
  · rename_i b' k' r
    split
    · rename_i h
      simp only [den, altT_add]
      congr 2
      by_cases hk : k % 2 = 1
      · rw [ite_eq_left hk]; simp [hk] at h; exact h.symm
      · rw [ite_eq_right hk]; cases b <;> cases b' <;> simp_all
    · rfl
  · rfl

theorem push_spec (n : Nat) (r : Wall) : den (push n r) = block n (den r) := by
  unfold push
  split
  · rename_i h; subst h; exact pushAlt_spec _ _ _
  · split
    · rename_i h; subst h; exact pushAlt_spec _ _ _
    · rfl

theorem block_blank (n : Nat) : block n blank = ones n blank := by unfold block; rw [cons_false_blank]
theorem ones_block (m n : Nat) (T : Tape) : ones m (block n T) = block (m + n) T := (rep_add m n [true] _).symm

theorem zeros_spec (k : Nat) (r : Wall) : den (zeros k r) = lones k (den r) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [zeros, pushAlt_spec, ih]; rfl

theorem flipOne_spec (c : Nat) (r : Wall) : den (flipOne c r) = flip1 c (den r) := by
  unfold flipOne flip1; rw [zeros_spec, push_spec]

theorem regT_append (V W : List Nat) (T : Tape) : regT (V ++ W) T = regT W (regT V T) := by
  induction V generalizing T with
  | nil => rfl
  | cons v V ih => exact ih _

theorem regT_reverse (v : Nat) (V : List Nat) (T : Tape) :
    regT (v :: V).reverse T = block 1 (block (4 * (v + 1) + 1) (regT V.reverse T)) := by
  rw [List.reverse_cons, regT_append]; rfl

theorem flipV_append (V W : List Nat) (Y : Tape) : flipV (V ++ W) Y = flipV W (flipV V Y) := by
  induction V generalizing Y with
  | nil => rfl
  | cons v V ih => exact ih _

theorem vals_append (R S : List (Nat × Nat)) : vals (R ++ S) = vals R ++ vals S := by
  induction R with
  | nil => rfl
  | cons x R ih => simp [vals, ih]

theorem vals_reverse (R : List (Nat × Nat)) : vals R.reverse = (vals R).reverse := by
  induction R with
  | nil => rfl
  | cons x R ih => simp [vals, ih, vals_append]

theorem firstVal_spec {R R' : List (Nat × Nat)} {v : Nat} (h : firstVal R = some (v, R')) : vals R = v :: vals R' := by
  induction R with
  | nil => cases h
  | cons x R ih =>
    obtain ⟨u, k⟩ := x
    match k with
    | 0 => simpa [vals] using ih h
    | 1 => cases h; rfl
    | k + 2 => cases h; simp [vals, List.replicate_succ]

theorem firstVal_none {R : List (Nat × Nat)} (h : firstVal R = none) : vals R = [] := by
  induction R with
  | nil => rfl
  | cons x R ih =>
    obtain ⟨u, k⟩ := x
    match k with
    | 0 => simpa [vals] using ih h
    | 1 => cases h
    | k + 2 => cases h

theorem balance_spec (A B : List (Nat × Nat)) :
    vals (balance A B).1 ++ (vals (balance A B).2).reverse = vals A ++ (vals B).reverse := by
  unfold balance
  split
  · rename_i h
    rw [List.isEmpty_iff.1 h]
    simp only [vals, List.nil_append, ← vals_reverse, ← vals_append, ← List.reverse_append, List.take_append_drop]
  · rfl

/-- k pairs of a single 1 and a five, the nearest block being the single 1. -/
def pairs : Nat → Tape → Tape
  | 0, T => T
  | k + 1, T => block 1 (block 5 (pairs k T))

theorem altT_pairs (k : Nat) (T : Tape) : altT false (2 * k + 1) T = pairs (k + 1) T := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun U => block 1 (block 5 U)) ih
theorem altT_pairs' (k : Nat) (T : Tape) : altT false (2 * k + 2) T = pairs (k + 1) (block 1 T) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun U => block 1 (block 5 U)) ih

theorem pairs_flip (k : Nat) (T : Tape) : pairs k T = flipV (List.replicate k 0) T := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ', flipV_append, ← ih]; rfl

/-- A run of the value 1, flipped. -/
theorem run_spec (k : Nat) (r : Wall) :
    den (flipOnes k r) = flipV (List.replicate k 0) (den r) := by
  unfold flipOnes
  cases k with
  | zero => rfl
  | succ k => simp only [pushAlt_spec, altT_pairs, pairs_flip]

theorem runVals_append (e : Nat) (A B : List Nat) : runVals e (A ++ B) = runVals (e + B.length) A ++ runVals e B := by
  induction A with
  | nil => rfl
  | cons k A ih =>
    simp only [List.cons_append, runVals, ih, List.append_assoc, List.length_append]
    rw [show A.length + B.length + e = A.length + (e + B.length) by omega]

theorem flipRuns_spec (e : Nat) (ks : List Nat) (r : Wall) : den (flipRuns e ks r) = flipV (runVals e ks) (den r) := by
  induction ks generalizing r with
  | nil => rfl
  | cons k ks ih =>
    show den (flipRuns e ks _) = _
    rw [ih, flipOne_spec, run_spec, runVals, flipV_append]; rfl

theorem repeat_flip (v k : Nat) (Y : Wall) : den (k.repeat (flipOne v) Y) = flipV (List.replicate k v) (den Y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', flipV_append, ← ih]
    exact flipOne_spec _ _

theorem flipVals_spec (R : List (Nat × Nat)) (Y : Wall) : den (flipVals R Y) = flipV (vals R) (den Y) := by
  induction R generalizing Y with
  | nil => rfl
  | cons x R ih =>
    obtain ⟨v, k⟩ := x
    simp only [flipVals, vals, ih, flipV_append]
    congr 1
    split
    · rename_i hv; subst hv; exact run_spec k Y
    · exact repeat_flip v k Y

theorem pop_spec (r : Wall) : den r = block (pop r).1 (den (pop r).2) := by
  induction r with
  | nil => exact block_zero_blank.symm
  | cons x r ih =>
    match x with
    | .one n => rfl
    | .alt b 0 => rfl
    | .alt b (k + 1) => rfl
    | .vals D N =>
      have hb := congrArg List.reverse (balance_spec N D)
      simp only [List.reverse_append, List.reverse_reverse] at hb
      rw [den]
      unfold pop
      dsimp only
      rw [← hb]
      split
      · rename_i v N' h
        rw [firstVal_spec h, List.reverse_cons, ← List.append_assoc, regT_append]
        show block 1 (block (4 * (v + 1) + 1) _) = _
        dsimp only [den]
        rw [show 4 * (v + 1) + 1 = 4 * v + 5 by omega]
        split
        · rename_i hh
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hh
          rw [hh.1, hh.2]; rfl
        · rfl
      · rename_i h
        have h := firstVal_none h
        rw [h]
        simp only [List.reverse_nil, List.append_nil]
        split
        · rename_i v N' h'
          have h' := firstVal_spec h'
          rw [vals_reverse] at h'
          rw [← List.reverse_reverse (vals _), h', List.reverse_cons, regT_append]
          show block 1 (block (4 * (v + 1) + 1) _) = _
          dsimp only [den]
          rw [show 4 * (v + 1) + 1 = 4 * v + 5 by omega]
          split
          · rename_i hh
            rw [List.isEmpty_iff.1 hh]; rfl
          · rfl
        · rename_i h'
          have h' := firstVal_none h'
          rw [vals_reverse, List.reverse_eq_nil_iff] at h'
          rw [h']; show den r = _; rw [ih]
    | .clean q =>
      rw [den]
      unfold pop
      split
      · rename_i h
        rw [List.reverse_eq_nil_iff] at h
        rw [h]; show den r = _; rw [ih]
      · rename_i k ks h
        have h := congrArg List.reverse h
        rw [List.reverse_reverse, List.reverse_cons] at h
        rw [h, runVals_append, flipV_append]
        simp only [zeros_spec, push_spec, run_spec, flipRuns_spec]
        simp only [runVals, flipV_append]
        rfl

theorem grow_spec (m : Nat) (r : Wall) : den (grow m r) = ones m (den r) := by
  unfold grow; simp only [push_spec]; rw [← ones_block, ← pop_spec r]

theorem solid_block {n : Nat} (h : n ≠ 0) (T : Tape) : block n T 0 = true := by
  cases n with
  | zero => exact absurd rfl h
  | succ n => rfl

theorem flipV_solid {V : List Nat} (h : V ≠ []) (T : Tape) : flipV V T 0 = true := by
  rw [← List.dropLast_concat_getLast h, flipV_append]; rfl

theorem regT_solid {V : List Nat} (h : V ≠ []) (T : Tape) : regT V T 0 = true := by
  rw [← List.dropLast_concat_getLast h, regT_append]; rfl

theorem solid_pop {r : Wall} (h : (pop r).1 ≠ 0) : den r 0 = true := by
  rw [pop_spec r]; exact solid_block h _

theorem solid_spec {r : Wall} (h : solid r = true) : den r 0 = true := by
  induction r with
  | nil => simp [solid, pop] at h
  | cons x r ih =>
    unfold solid at h
    split at h
    · rename_i q r' e
      cases e
      by_cases hq : q.runs = []
      · rw [den, hq]
        refine ih ?_
        have : q.isEmpty = true := Queue.isEmpty_runs.2 hq
        simpa [this] using h
      · refine flipV_solid ?_ _
        intro hr
        match hq' : q.runs with
        | [] => exact hq hq'
        | k :: ks => rw [hq'] at hr; simp [runVals] at hr
    · rename_i e
      cases e
      exact regT_solid (by simp [vals, List.replicate_succ]) _
    · exact solid_pop (by simpa using h)

theorem empty_spec {r : Wall} (h : r.isEmpty = true) : den r = blank := by
  cases r with
  | nil => rfl
  | cons => cases h

/-! ## `ret` -/

def denO : Out → Tape → Config
  | .D Y => outD (den Y)
  | .B Y => outB (den Y)
  | .M Y => outM (den Y)

theorem mark_spec {s c : Nat} {o o' : Out} (h : mark s c o = some o') (R : Tape) :
    Reach (denO o (moreMark s c R)) (denO o' R) := by
  match o, s, c with
  | .D Y, 0, 0 => cases h; simp only [denO, zeros_spec, grow_spec]; exact markD_zero' _ R
  | .D Y, 0, c + 1 => cases h; simp only [denO, push_spec, zeros_spec, grow_spec]; exact markD_zero c _ R
  | .D Y, 1, c => cases h; simp only [denO, push_spec, zeros_spec, grow_spec]; exact markD_one c _ R
  | .D Y, s + 2, c => cases h; simp only [denO, flipOne_spec, push_spec, zeros_spec, grow_spec]; exact markD_two s c _ R
  | .B Y, 0, c => cases h; simp only [denO, push_spec, zeros_spec]; exact markB_zero c _ R
  | .B Y, s + 1, c => cases h; simp only [denO, flipOne_spec, push_spec, zeros_spec]; exact markB_succ s c _ R
  | .M Y, s, c => cases h

theorem putVals_spec (D N : List (Nat × Nat)) (r : Wall) : den (putVals D N r) = regT (vals D ++ (vals N).reverse) (den r) := by
  unfold putVals
  split
  · split
    · simp only [den, vals_append, vals_reverse, List.reverse_append, List.reverse_reverse, ← regT_append, List.append_assoc]
    · simp only [den, vals_append, vals_reverse, ← regT_append, List.append_assoc]
  · split
    · rename_i h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      rw [h.1, h.2]; rfl
    · rfl

theorem pushVal_spec (v k : Nat) (R : List (Nat × Nat)) : vals (pushVal v k R) = List.replicate k v ++ vals R := by
  unfold pushVal
  split
  · split
    · rename_i h; subst h; simp only [vals, ← List.append_assoc, List.replicate_append_replicate]
    · rfl
  · rfl

theorem consVal_spec (v k : Nat) (r : Wall) : den (consVal v k r) = regT (List.replicate k v) (den r) := by
  unfold consVal
  split
  · simp only [den, pushVal_spec, List.reverse_append, List.reverse_replicate, ← List.append_assoc, regT_append]
  · simp [den, vals]

theorem pairs_reg (k : Nat) (T : Tape) : pairs k T = regT (List.replicate k 0) T := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ', regT_append, ← ih]; rfl

theorem four_odd {n : Nat} (h : n % 4 = 1) (h1 : n ≠ 1) : n = 4 * (n / 4 - 1 + 1) + 1 := by omega

theorem sep_spec (l : Bool) (Y : Wall) : den (sep l Y) = block 1 (den Y) := by
  unfold sep
  split
  · split
    · rename_i n r
      split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
        rw [consVal_spec]
        show block 1 (block (4 * (n / 4 - 1 + 1) + 1) (den r)) = block 1 (block n (den r))
        rw [← four_odd h.1 h.2]
      · rw [pushAlt_spec]; rfl
    · rename_i k r
      split
      · rename_i h
        rw [consVal_spec, ← pairs_reg]
        have e := altT_pairs' (k / 2) (den r)
        rw [show (k + 1) / 2 = k / 2 + 1 by omega]
        refine e.symm.trans ?_
        rw [show 2 * (k / 2) + 2 = k + 1 by omega]; rfl
      · rename_i h
        rw [consVal_spec, ← pairs_reg, ← altT_pairs, show 2 * (k / 2) + 1 = k + 1 by omega]; rfl
    · rw [pushAlt_spec]; rfl
  · rw [pushAlt_spec]; rfl

theorem back_reach (l : Bool) (o : Out) (c : Nat) (R : Tape) : Reach (denO o (more c R)) (denO (back l c o) R) := by
  match o with
  | .D Y => simp only [back, denO, push_spec, sep_spec]; exact outD_more _ c R
  | .B Y => simp only [back, denO, flipOne_spec]; exact outB_more _ c R
  | .M Y => simp only [back, denO, push_spec]; exact outM_more _ c R

theorem back_spec (l : Bool) {T : Tape} (hT : T 0 = true) {z : Nat} {o : Out} (h : Ret T z (denO o)) (c : Nat) :
    Ret (block 1 (block (4 * (z + 1) + 1) T)) c (denO (back l c o)) := fun R =>
  (in_value hT z c R).trans ((h _).trans (back_reach l o c R))

/-- A stretch of values, in an ordinary bounce, a flip, and a bounce that comes back just behind a marker. -/
theorem reg_D {T Y : Tape} (hT : T 0 = true) {v : Nat} (h : Ret T v (outD Y)) (V : List Nat) (c : Nat) :
    Ret (regT (v :: V) T) c (outD (block (4 * (c + 1) + 1) (regT V (block 1 Y)))) := by
  induction V generalizing T Y v with
  | nil => exact ret_value hT h c
  | cons u V ih => exact ih rfl (ret_value hT h u)
theorem reg_B {T Y : Tape} (hT : T 0 = true) {v : Nat} (h : Ret T v (outB Y)) (V : List Nat) (c : Nat) :
    Ret (regT (v :: V) T) c (outB (flip1 c (flipV V Y))) := by
  induction V generalizing T Y v with
  | nil => exact ret_flip_value hT h c
  | cons u V ih => exact ih rfl (ret_flip_value hT h u)
theorem reg_M {T Y : Tape} (hT : T 0 = true) {v : Nat} (h : Ret T v (outM Y)) (u : Nat) (V : List Nat) (c : Nat) :
    Ret (regT (v :: u :: V) T) c (outD (block (4 * (c + 1) + 1) (regT V (block 1 (block (4 * (u + 1) + 2) Y))))) :=
  reg_D rfl (ret_marker_value hT h u) V c

theorem pairs_solid {T : Tape} (hT : T 0 = true) (k : Nat) : pairs k T 0 = true := by cases k with | zero => exact hT | succ k => rfl

/-- One more value 1 on the way back. -/
theorem backOnes_succ (k : Nat) (o : Out) : denO (back false 0 (backOnes k o)) = denO (backOnes (k + 1) o) := by
  match k, o with
  | 0, .D Y => simp only [back, backOnes, denO, push_spec, pushAlt_spec, sep_spec]; rfl
  | 0, .B Y => simp only [back, backOnes, denO, flipOne_spec, pushAlt_spec]; rfl
  | 0, .M Y => rfl
  | k + 1, .D Y => simp only [back, backOnes, denO, push_spec, pushAlt_spec, sep_spec]; rfl
  | k + 1, .B Y => simp only [back, backOnes, denO, flipOne_spec, pushAlt_spec]; rfl
  | 1, .M Y => simp only [back, backOnes, denO, push_spec, pushAlt_spec, sep_spec]; rfl
  | k + 2, .M Y => simp only [back, backOnes, denO, push_spec, pushAlt_spec, sep_spec]; rfl

theorem backOnes_spec {T : Tape} (hT : T 0 = true) {o : Out} (h : Ret T 0 (denO o)) (k : Nat) :
    Ret (pairs k T) 0 (denO (backOnes k o)) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [← backOnes_succ]; exact back_spec false (pairs_solid hT k) ih 0

/-- A flipped wall whose last value is 1 is read a second time, before a marker with a value right before it: the head passes that
value 1 and reads the next one as 2. -/
theorem read_again (X Q : Tape) : Reach (outB (block 1 (block 5 (cons true X))) (app [false, false, false] Q)) (inF (cons true X) 1 (cons true Q)) :=
  Reach.of (n := 53) rfl (by omega)

/-- The way back after the second reading, before a marker `<1>`. -/
theorem again_marker1 (Z R : Tape) : Reach (outB Z (app [true, true, false, false, true] R)) (outM Z R) := Reach.of (n := 17) rfl (by omega)

/-- The same before a marker `<s+2>`. -/
theorem again_marker (s : Nat) (Z R : Tape) :
    Reach (outB (block 1 Z) (cons true (rep (s + 1) [true, false, false, false] (app [true, false, false, true] R))))
      (outD (block (4 * s + 1) (block 2 Z)) R) := by
  have h0 : steps 27 (outB (block 1 Z) (cons true (rep (s + 1) [true, false, false, false] (app [true, false, false, true] R)))) =
      some ⟨app [false, true, true, false, true, false] (cons true (cons false (block 2 Z))), rep s [true, false, false, false] (app [true, false, false, true] R), .C⟩ := rfl
  have h1 := cross_r trans (s := 42) (q := .C) (u := [false, true, true, false, true, false]) (w := [true, false, false, false])
    (v := [true, true, true, true]) (fun _ _ => rfl) s (cons true (cons false (block 2 Z))) (app [true, false, false, true] R)
  have h2 : steps 14 ⟨app [false, true, true, false, true, false] (rep s [true, true, true, true] (cons true (cons false (block 2 Z)))), app [true, false, false, true] R, .C⟩ =
      some (outD (rep s [true, true, true, true] (cons true (cons false (block 2 Z)))) R) := rfl
  have e : block (4 * s + 1) (block 2 Z) = rep s [true, true, true, true] (cons true (cons false (block 2 Z))) := by
    rw [block_odd, ones, ones4, in1]
  rw [e]
  exact Reach.of (steps_seq trans h0 (steps_seq trans h1 h2)) (by omega)

/-- The second reading of a flipped wall, before a marker `<s>` with a value right before it. -/
theorem second_reading {X : Tape} (hX : X 0 = true) {l : Bool} {s c : Nat} {Z : Wall} {o : Out} (h : Ret X 1 (denO (.B Z)))
    (hm : markAgain l s c Z = some o) (R : Tape) :
    Reach (outB (block 1 (block 5 X)) (moreBare s c R)) (denO o R) := by
  match s with
  | 0 => cases hm
  | 1 =>
    cases hm
    refine Reach.trans ?_ (back_reach l (.M Z) c R)
    rw [eta hX]
    refine (read_again _ (app [true, false, false, true] (more c R))).trans ?_
    rw [← eta hX]
    exact (h _).trans (again_marker1 _ _)
  | s + 2 =>
    unfold markAgain at hm
    dsimp only at hm
    split at hm
    · rename_i hz
      cases hm
      refine Reach.trans ?_ (back_reach l _ c R)
      rw [eta hX]
      refine (read_again _ (rep (s + 1) [true, false, false, false] (app [true, false, false, true] (more c R)))).trans ?_
      rw [← eta hX]
      refine (h _).trans ?_
      simp only [denO, push_spec]
      rw [pop_spec Z, hz]
      exact again_marker s _ _
    · cases hm

theorem ret_spec {l : Bool} {f : Nat} {T : Wall} {c : Nat} {o : Out} (h : ret l f T c = some o) : Ret (den T) c (denO o) := by
  induction f generalizing l T c o with
  | zero => cases h
  | succ f ih =>
    unfold ret at h
    split at h
    · -- a stretch of values
      rename_i D N r
      split at h
      · cases h
      · rename_i hs
        have hs := solid_spec (by simpa using hs)
        dsimp only at h
        have hb := balance_spec D N
        generalize balance D N = q at h hb
        obtain ⟨D', N'⟩ := q
        dsimp only at h hb
        rw [den, ← hb]
        split at h
        · rename_i hv
          split at h
          · rename_i hn
            rw [firstVal_none hv, firstVal_none (by simpa using hn)]
            exact ih h
          · cases h
        · rename_i v D hv
          rw [firstVal_spec hv, List.cons_append]
          split at h
          · rename_i Y e
            cases h; simp only [denO, push_spec, putVals_spec, sep_spec]
            exact reg_D hs (ih e) _ c
          · rename_i Y e
            cases h; simp only [denO, flipOne_spec, flipVals_spec, vals_append, vals_reverse]
            exact reg_B hs (ih e) _ c
          · rename_i Y e
            split at h
            · rename_i hn
              have hn := firstVal_none hn
              rw [vals_append, vals_reverse] at hn
              cases h; rw [hn]; simp only [denO, push_spec]
              exact ret_marker_value hs (ih e) c
            · rename_i u D₁ hn
              have hn := firstVal_spec hn
              rw [vals_append, vals_reverse] at hn
              cases h; rw [hn]; simp only [denO, push_spec, putVals_spec, pushAlt_spec, vals, List.reverse_nil, List.append_nil]
              exact reg_M hs (ih e) u _ c
          · cases h
    · -- a stretch of pairs
      rename_i k r
      dsimp only at h
      generalize hr : (if k % 2 = 1 then r else Item.alt false 0 :: r) = r' at h
      split at h
      case isTrue hs =>
        obtain ⟨o', e, rfl⟩ := Option.map_eq_some_iff.1 h
        have hs := solid_spec hs
        have h' := backOnes_spec hs (ih e) ((k + 1) / 2)
        have e' : den (.alt false (k + 2) :: r) = pairs ((k + 1) / 2 + 1) (den r') := by
          rw [← hr]
          split
          · rename_i hk; rw [← altT_pairs, show 2 * ((k + 1) / 2) + 1 = k + 2 by omega]; rfl
          · rename_i hk
            show altT false (k + 2) (den r) = pairs _ (block 1 (den r))
            rw [← altT_pairs', show 2 * ((k + 1) / 2) + 2 = k + 2 by omega]
        rw [e']; exact back_spec l (pairs_solid hs _) h' c
      case isFalse => cases h
    · dsimp only at h
      rw [pop_spec T]
      generalize pop T = p at h ⊢
      obtain ⟨t, T₁⟩ := p
      dsimp only at h ⊢
      split at h
      · rename_i ht; subst ht
        split at h
        · rename_i he; cases h; rw [empty_spec he]; simp only [denO, flipOne_spec]; exact ret_flip c
        · rw [pop_spec T₁]
          generalize pop T₁ = p at h ⊢
          obtain ⟨u, T₂⟩ := p
          dsimp only at h ⊢
          split at h
          · rename_i hu; subst hu
            split at h
            · rename_i he; cases h; rw [empty_spec he]
              have := ret_merge_blank c
              rw [← block_blank] at this
              exact this
            · split at h
              · rename_i hs; cases h; rw [eta (solid_spec hs)]; simp only [denO, grow_spec]
                rw [eta (solid_spec hs)]; exact ret_merge _ c
              · cases h
          · rename_i hu1
            split at h
            · rename_i hu
              split at h
              · rename_i hs
                obtain ⟨o', e, rfl⟩ := Option.map_eq_some_iff.1 h
                rw [four_odd hu hu1]
                exact back_spec l (solid_spec hs) (ih e) c
              · cases h
            · split at h
              · rename_i hu
                have eu : u = 4 * (u / 4) + 2 := by omega
                generalize u / 4 = s at h eu
                rw [pop_spec T₂]
                generalize pop T₂ = p at h ⊢
                obtain ⟨v, T₃⟩ := p
                dsimp only at h ⊢
                split at h
                · rename_i hv; subst hv
                  rw [pop_spec T₃]
                  generalize pop T₃ = p at h ⊢
                  obtain ⟨x, T₄⟩ := p
                  dsimp only at h ⊢
                  split at h
                  · rename_i hx
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
                    obtain ⟨o', e, h⟩ := Option.bind_eq_some_iff.1 h
                    rw [eu, show x = 4 * (x / 4) + 1 by omega]
                    exact ret_at_marker (solid_spec hx.2) (ih e) (mark_spec h)
                  · cases h
                · rename_i hv1
                  split at h
                  · rename_i hv
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
                    rw [eu, four_odd hv.1 hv1]
                    split at h
                    · rename_i Y e
                      split at h
                      · rename_i hY
                        obtain ⟨o', e', h⟩ := Option.bind_eq_some_iff.1 h
                        refine ret_bare (solid_spec hv.2) (solid_spec hY) (ih e) ?_ (mark_spec h)
                        have := ih e'
                        rwa [pushAlt_spec] at this
                      · cases h
                    · rename_i Y e
                      split at h
                      · rename_i h2
                        cases h
                        have : s = 0 := by omega
                        subst this
                        simp only [denO, push_spec]
                        exact ret_flip_bare (solid_spec hv.2) (ih e) c
                      · have hb := ih e
                        simp only [denO] at hb
                        rw [pop_spec Y] at hb
                        generalize pop Y = p at h hb
                        obtain ⟨y, Y₁⟩ := p
                        dsimp only at h hb
                        rw [pop_spec Y₁] at hb
                        generalize pop Y₁ = p at h hb
                        obtain ⟨y', X⟩ := p
                        dsimp only at h hb
                        split at h
                        · rename_i hy
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
                          obtain ⟨⟨rfl, rfl⟩, hX⟩ := hy
                          split at h
                          · rename_i Z e'
                            exact fun R => (in_bare (solid_spec hv.2) _ s c R).trans ((hb _).trans
                              (second_reading (solid_spec hX) (ih e') h R))
                          · cases h
                        · cases h
                    · cases h
                  · cases h
              · split at h
                · rename_i hu
                  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hu
                  have eu : u = 4 * (u / 4 - 1 + 1) := by omega
                  generalize u / 4 - 1 = k at h eu
                  subst eu
                  split at h
                  · rename_i he; cases h; rw [empty_spec he]; simp only [denO, flipOne_spec, zeros_spec]
                    rw [block_blank]; exact ret_flip_block k c
                  · rw [pop_spec T₂]
                    generalize pop T₂ = p at h ⊢
                    obtain ⟨v, T₃⟩ := p
                    dsimp only at h ⊢
                    split at h
                    · rename_i hv
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
                      obtain ⟨rfl, hs⟩ := hv
                      cases h
                      simp only [denO, flipOne_spec, zeros_spec, push_spec]
                      rw [eta (solid_spec hs)]; exact ret_flip_inner _ k c
                    · cases h
                · cases h
      · rename_i ht1
        split at h
        · rename_i ht
          rw [four_odd ht ht1]
          generalize t / 4 - 1 = b at h
          rw [pop_spec T₁]
          generalize pop T₁ = p at h ⊢
          obtain ⟨u, T₂⟩ := p
          dsimp only at h ⊢
          split at h
          · rename_i hu; subst hu
            split at h
            · rename_i he; cases h; rw [empty_spec he]; simp only [denO, push_spec, zeros_spec]
              show Ret _ _ (outD (block (4 * c + 1) (lones (2 * b + 1) (block 4 blank))))
              have := ret_shift_blank b c
              rw [← block_blank] at this
              exact this
            · split at h
              · rename_i hs; cases h; simp only [denO, push_spec, zeros_spec, grow_spec]
                rw [eta (solid_spec hs)]; exact ret_shift _ b c
              · cases h
          · rename_i hu1
            split at h
            · rename_i hu
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
              split at h
              · rename_i Y e
                cases h
                rw [four_odd hu.1 hu1]
                simp only [denO, push_spec, zeros_spec, pushAlt_spec]
                exact ret_push (solid_spec hu.2) (ih e) b c
              · cases h
            · cases h
        · split at h
          · rename_i ht
            split at h
            · rename_i hs; cases h; simp only [denO, push_spec, zeros_spec, grow_spec]
              rw [show t = 4 * (t / 4) + 2 by omega, show (4 * (t / 4) + 2) / 4 = t / 4 by omega, eta (solid_spec hs)]
              exact ret_marker _ _ c
            · cases h
          · split at h
            · rename_i ht
              simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
              obtain ⟨rfl, he⟩ := ht
              cases h; rw [empty_spec he]; simp only [denO, push_spec, zeros_spec]
              rw [block_blank]; exact ret_flip_block4 c
            · cases h

end H36703
