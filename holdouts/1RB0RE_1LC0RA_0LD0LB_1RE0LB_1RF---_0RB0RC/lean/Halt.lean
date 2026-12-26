import Walk
import Blank
import TM.Hybrid
import TM.SameTable

/-!
# From blank tape, the state that halts, and the two other holdouts with this table
-/

namespace H98520

open TM

/-! ## The state that halts -/

/-- A run that may read the cells `l` left of the head and the cells `r` right of it, the rest of the right side being
blank; `none` if it needs a cell left of `l`. -/
def lrun : Nat → List Bool → List Bool → St → Option (List Bool × List Bool × St)
  | 0, l, r, q => some (l, r, q)
  | n + 1, l, r, q =>
    match trans q (r.headD false) with
    | none => none
    | some (w, .R, s) => lrun n (w :: l) r.tail s
    | some (w, .L, s) =>
      match l with
      | [] => none
      | x :: l => lrun n l (x :: w :: r.tail) s

theorem lrun_ok (L : Tape) : ∀ n l r q l' r' q', lrun n l r q = some (l', r', q') →
    steps n ⟨app l L, app r blank, q⟩ = some ⟨app l' L, app r' blank, q'⟩
  | 0, l, r, q, l', r', q', h => by cases h; rfl
  | n + 1, l, r, q, l', r', q', h => by
    unfold lrun at h
    have hr : app r blank 0 = r.headD false := by cases r <;> rfl
    have ht : tail (app r blank) = app r.tail blank := by cases r <;> rfl
    cases e : trans q (r.headD false) with
    | none => rw [e] at h; cases h
    | some p =>
      obtain ⟨w, d, s⟩ := p
      rw [e] at h
      cases d with
      | R =>
        have hs : TM.step trans ⟨app l L, app r blank, q⟩ = some ⟨app (w :: l) L, app r.tail blank, s⟩ := by
          unfold TM.step; simp only [hr, e, ht]; rfl
        exact (steps_succ_of_step trans n hs).trans (lrun_ok L n (w :: l) r.tail s _ _ _ h)
      | L =>
        cases l with
        | nil => cases h
        | cons x l =>
          have hs : TM.step trans ⟨app (x :: l) L, app r blank, q⟩ = some ⟨app l L, app (x :: w :: r.tail) blank, s⟩ := by
            unfold TM.step; simp only [hr, e, ht]; rfl
          exact (steps_succ_of_step trans n hs).trans (lrun_ok L n l (x :: w :: r.tail) s _ _ _ h)

/-- `lrun` ends at state E reading a 1. -/
def endsE (n : Nat) (l : List Bool) : Bool :=
  match lrun n l [] .A with
  | some (_, r, q) => decide (q = .E) && r.headD false
  | none => false

theorem halts_of_endsE {n : Nat} {l : List Bool} (h : endsE n l = true) (L : Tape) : TM.Halts trans (R (app l L)) := by
  unfold endsE at h
  cases e : lrun n l [] .A with
  | none => rw [e] at h; cases h
  | some p =>
    obtain ⟨l', r, q⟩ := p
    rw [e] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hr⟩ := h
    refine ⟨n, _, lrun_ok L _ _ _ _ _ _ _ e, ?_⟩
    rw [step_none_iff]
    refine ⟨rfl, ?_⟩
    cases r with
    | nil => cases hr
    | cons a r => exact hr

/-- The cells of the halting state that are read, from the head to the left. -/
def fatal : List Bool :=
  (List.replicate 5 [false, true]).flatten ++ [false, false, true, false] ++ (List.replicate 15 [false, true]).flatten ++
  [true, true, false] ++ (List.replicate 4 [false, true]).flatten ++ [false] ++ (List.replicate 9 [false, true]).flatten ++
  List.replicate 7 true

theorem fatal_ends : endsE 4869 fatal = true := by decide +kernel

/-- **A push that leaves a new segment with tail `Q true 5` halts**, 4,869 steps later, for every segment of at least 8
ones and whatever is left of it. -/
theorem halts_fatal (X : Nat) (T : Tape) : TM.Halts trans (R ((⟨X + 7, 8, 0, 3, .Q true 5⟩ : S).tape T)) := by
  have e : (⟨X + 7, 8, 0, 3, .Q true 5⟩ : S).tape T = app fatal (on X T) := by
    unfold S.tape fatal; nf; rfl
  rw [e]; exact halts_of_endsE fatal_ends _

theorem halts_back {n : Nat} {c c' : Config} (h : steps n c = some c') (hc : TM.Halts trans c') : TM.Halts trans c :=
  (TM.halts_iff_of_steps' trans h).mpr hc

theorem not_halts_back {n : Nat} {c c' : Config} (h : steps n c = some c') (hc : ¬ TM.Halts trans c') :
    ¬ TM.Halts trans c := fun hh => hc ((TM.halts_iff_of_steps' trans h).mp hh)

/-- If the walk meets the fatal tail right after a push, the machine halts. -/
theorem halts_of_orbit {s : S} (g : Good s) (T : Tape) {n X : Nat} (h : orbit s n = some ⟨X + 7, 8, 0, 3, .Q true 5⟩) :
    TM.Halts trans (R (s.tape T)) := by
  obtain ⟨-, T', t, -, e⟩ := orbit_reach g T n _ h
  exact halts_back e (halts_fatal X T')

/-! ## From blank tape -/

/-- A list of blocks `1^(x+1) 0 (10)^p`, the one nearest the head first, with a 0 after each. -/
def blocks : List (Nat × Nat) → Tape
  | [] => blank
  | (x, p) :: l => cons false (tk x p (blocks l))

/-- The same as a list of cells. -/
def blocksL : List (Nat × Nat) → List Bool
  | [] => []
  | (x, p) :: l => false :: ((List.replicate (p + 1) [false, true]).flatten ++ (List.replicate x true ++ blocksL l))

theorem rep_list2 (n : Nat) (l : List Bool) (T : Tape) :
    app ((List.replicate n [false, true]).flatten ++ l) T = rep n [false, true] (app l T) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.append_assoc]; exact congrArg (app [false, true]) ih

theorem rep_list1 (n : Nat) (l : List Bool) (T : Tape) :
    app (List.replicate n true ++ l) T = rep n [true] (app l T) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append]; exact congrArg (cons true) ih

theorem blocks_eq : ∀ l, app (blocksL l) blank = blocks l
  | [] => rfl
  | (x, p) :: l => by
    show cons false (app _ blank) = cons false (tk x p (blocks l))
    rw [rep_list2, rep_list1, blocks_eq l]; rfl

/-- The blocks of a state, with a 0 at the head. -/
def S.blocks (s : S) : List (Nat × Nat) :=
  match s.t with
  | .P c => [(0, c), (s.a, s.b), (s.X, s.y)]
  | .Q h k => [(0, k - 1), (0, 0), (if h then 2 else 0, 2 * k + 4), (s.a, s.b), (s.X, s.y)]

theorem S.blocks_tape (s : S) (F : List (Nat × Nat)) (hk : ∀ h k, s.t = .Q h k → 1 ≤ k) :
    H98520.blocks (s.blocks ++ F) = cons false (s.tape (H98520.blocks F)) := by
  obtain ⟨X, y, a, b, t⟩ := s
  match t with
  | .P c => rfl
  | .Q h k =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := hk h k rfl; omega⟩
    show cons false (tk 0 k (cons false (tk 0 0 _))) = cons false (W _ _ _ (k + 1))
    unfold tk W; rfl

/-- After `n` steps from blank tape in state `q` the machine is at state `s` with the frozen blocks `F` on its left. -/
def startB (q : St) (n : Nat) (s : S) (F : List (Nat × Nat)) : Bool :=
  match fsteps n (FCfg.blank q) with
  | some c => TM.Hybrid.same c ⟨(blocksL (s.blocks ++ F)).tail, [], .A⟩
  | none => false

theorem start_of {q : St} {n : Nat} {s : S} {F : List (Nat × Nat)} (h : startB q n s F = true)
    (hk : ∀ h k, s.t = .Q h k → 1 ≤ k) : steps n (blankCfg q) = some (R (s.tape (H98520.blocks F))) := by
  unfold startB at h
  split at h
  · rename_i c hc
    refine (blank_reaches trans hc).trans ?_
    rw [TM.Hybrid.same_toCfg h]
    have e : app (blocksL (s.blocks ++ F)).tail blank = s.tape (H98520.blocks F) := by
      rw [← app_tail, blocks_eq, S.blocks_tape s F hk]; rfl
    show some (⟨app _ blank, app [] blank, St.A⟩ : Config) = _
    rw [e]; rfl
  · cases h

/-- 1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC, step 204,008: segment 397.8, companion 0.3, tail `Q false 48`. -/
def sA : S := ⟨397, 8, 0, 3, .Q false 48⟩
/-- The table started in state E, step 17,201. -/
def sE : S := ⟨6, 3, 12, 2, .P 69⟩
/-- The table started in state D, step 260,579. -/
def sD : S := ⟨434, 8, 0, 3, .Q false 53⟩

/-- The frozen blocks at the start of the walk, for the start in E and in D. -/
def frE : List (Nat × Nat) := [(4, 4), (0, 3), (2, 3), (2, 2), (6, 4), (2, 6), (7, 5)]
def frD : List (Nat × Nat) :=
  [(6, 3), (32, 3), (14, 2), (0, 6), (4, 2), (4, 4), (0, 5), (6, 0), (2, 9), (6, 3), (24, 2), (7, 6)]

theorem startE : steps 17201 (blankCfg .E) = some (R (sE.tape (blocks frE))) :=
  start_of (by decide +kernel) (by intro h k e; cases e)
theorem startA : steps 204008 (blankCfg .A) = some (R (sA.tape (blocks []))) :=
  start_of (by native_decide) (by intro h k e; cases e; omega)
theorem startD : steps 260579 (blankCfg .D) = some (R (sD.tape (blocks frD))) :=
  start_of (by native_decide) (by intro h k e; cases e; omega)

theorem goodA : Good sA := good_new _ _
theorem goodD : Good sD := good_new _ _
theorem goodE : Good sE := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [sE]

/-- **1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC never halts if its walk never leaves the map.** -/
theorem not_halts_blank (h : ∀ n, orbit sA n ≠ none) : ¬ HaltsFromBlank :=
  not_halts_back startA (not_halts_of_orbit goodA _ h)

/-- **It halts if the walk meets the fatal tail after a push.** -/
theorem halts_blank {n X : Nat} (h : orbit sA n = some ⟨X + 7, 8, 0, 3, .Q true 5⟩) : HaltsFromBlank :=
  halts_back startA (halts_of_orbit goodA _ h)

/-! ## The two other holdouts with this table -/

/-- The table of 1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA. -/
def sib1 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => none
  | .B, false => some (false, .R, .C)
  | .B, true => some (false, .R, .D)
  | .C, false => some (true, .L, .D)
  | .C, true => some (false, .R, .F)
  | .D, false => some (false, .L, .E)
  | .D, true => some (false, .L, .C)
  | .E, false => some (true, .R, .A)
  | .E, true => some (false, .L, .C)
  | .F, false => some (true, .R, .C)
  | .F, true => some (false, .R, .A)

/-- The table of 1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB. -/
def sib2 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .D)
  | .B, false => some (true, .R, .C)
  | .B, true => none
  | .C, false => some (false, .R, .D)
  | .C, true => some (false, .R, .E)
  | .D, false => some (true, .L, .E)
  | .D, true => some (false, .R, .F)
  | .E, false => some (false, .L, .A)
  | .E, true => some (false, .L, .D)
  | .F, false => some (true, .R, .D)
  | .F, true => some (false, .R, .B)

def ren1 : St → St | .A => .F | .B => .C | .C => .D | .D => .E | .E => .A | .F => .B
def ren2 : St → St | .A => .F | .B => .D | .C => .E | .D => .A | .E => .B | .F => .C

theorem sib1_iff : TM.Halts sib1 (blankCfg .A) ↔ TM.Halts trans (blankCfg .E) :=
  halts_rename trans sib1 ren1 (by intro q b; cases q <;> cases b <;> rfl) .E

theorem sib2_iff : TM.Halts sib2 (blankCfg .A) ↔ TM.Halts trans (blankCfg .D) :=
  halts_rename trans sib2 ren2 (by intro q b; cases q <;> cases b <;> rfl) .D

/-- **The same for 1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA**, with the start `sE`. -/
theorem not_halts_sib1 (h : ∀ n, orbit sE n ≠ none) : ¬ TM.Halts sib1 (blankCfg .A) :=
  fun hh => not_halts_back startE (not_halts_of_orbit goodE _ h) (sib1_iff.mp hh)
theorem halts_sib1 {n X : Nat} (h : orbit sE n = some ⟨X + 7, 8, 0, 3, .Q true 5⟩) : TM.Halts sib1 (blankCfg .A) :=
  sib1_iff.mpr (halts_back startE (halts_of_orbit goodE _ h))

/-- **The same for 1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB**, with the start `sD`. -/
theorem not_halts_sib2 (h : ∀ n, orbit sD n ≠ none) : ¬ TM.Halts sib2 (blankCfg .A) :=
  fun hh => not_halts_back startD (not_halts_of_orbit goodD _ h) (sib2_iff.mp hh)
theorem halts_sib2 {n X : Nat} (h : orbit sD n = some ⟨X + 7, 8, 0, 3, .Q true 5⟩) : TM.Halts sib2 (blankCfg .A) :=
  sib2_iff.mpr (halts_back startD (halts_of_orbit goodD _ h))

#print axioms next_ok
#print axioms halts_fatal
#print axioms not_halts_blank
#print axioms not_halts_sib1
#print axioms not_halts_sib2

end H98520
