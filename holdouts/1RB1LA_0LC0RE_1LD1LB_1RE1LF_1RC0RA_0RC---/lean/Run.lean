import Machine
import TM.RLE
import TM.MacroRun

/-!
# 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---: a proved fast run

The tape at a sample point (state C on a 0 at the right end, `101` behind the head) is kept as a list: the last run and,
from right to left, each digit (a wall and the run of `100` on its left), all as exact integers.  One round makes two
moves:

* `adv`: as many sweeps at once as change only digits S0..S3 whose run is not empty.  The digits go through a base-4
  addition and the runs lose one copy at each step from S1 to S2 (`many_ge`).  `n` sweeps take at least `2 * n * n` steps;
* `one`: one sweep of any kind.  An S3 (`1010`) is read as two words `10`.  Going left the head passes every `10`, with or
  without a run (`down`).  What it does at the first other wall is run cell by cell in a small window (`lrun`), whatever
  stands left and right of the window, and the window is read back as digits (`readC`).  Going right it is in state E or
  in state A; every `10` it passes switches the two, and a switch from A to E leaves an S0 (`upE`, `upA`, `pass`).  At the
  right end state E makes the last run longer, and state A leaves a new digit S1 (`fin`).

`count_sound`: the steps counted by `count` are made without a halt, from blank tape in any state.
-/

namespace H159355

open TM

abbrev W : List Bool := [false, false, true]

/-- The walls, nearest cell first: S0, S1, S2, S3, the 1 at the left end, and four that appear when a digit dies. -/
def wall : Nat → List Bool
  | 0 => [false, false, false, true]
  | 1 => [false, true, true]
  | 2 => [false, false, false, false, true]
  | 3 => [false, true, false, true]
  | 4 => [false, true]
  | 5 => [false, false, false, true, true]
  | 6 => [false, true, true, true]
  | 7 => [false, false, false, false, false, true]
  | _ => [false, false, false, false, false, false, true]

/-- A digit: its wall and the run on its left. -/
structure Dg where
  d : Nat
  s : Nat

/-- The tape left of the last run. -/
def tp : List Dg → Tape
  | [] => blank
  | g :: r => app (wall g.d) (rep g.s W (tp r))

/-- A sample point. -/
def SP (x : Nat) (T : Tape) : Config := ⟨cons true (cons false (cons true (rep x W T))), blank, .C⟩

/-- The right side behind the last run, and behind a passed digit. -/
def E0 (z : Nat) : Tape := rep z [true, false, true] (cons true (cons false (cons true (cons false (cons true (cons true blank))))))
def EP (c : Nat) (R : Tape) : Tape :=
  rep c [true, false, true] (cons true (cons false (cons true (cons false (cons true R)))))
/-- The word `10` (nearest cell first); an S3 is two of them. -/
abbrev P : List Bool := [false, true]

/-! ## The pieces of a sweep -/

theorem reach {n : Nat} {c c' : Config} (h : steps n c = some c') : ReachGe trans c c' 0 := ⟨n, Nat.zero_le _, h⟩

theorem d_run : ∀ L R : Tape, steps 5 ⟨app W L, app [true] R, .D⟩ = some ⟨L, app [true] (app [true, false, true] R), .D⟩ :=
  fun _ _ => rfl

theorem start (z : Nat) (T : Tape) : steps (8 + z * 5) (SP (z + 1) T) = some ⟨T, cons true (E0 z), .D⟩ :=
  steps_seq trans (show steps 8 (SP (z + 1) T) = some ⟨rep z W T, cons true (E0 0), .D⟩ from rfl)
    (cross_l trans d_run z T _)

theorem d_pair : ∀ L R : Tape, steps 2 ⟨app [true, false] L, app [false] R, .B⟩ = some ⟨L, app [false] (app [true, false] R), .B⟩ :=
  fun _ _ => rfl

/-- Going left over any number of `10` without runs, and one with a run. -/
theorem down (j c : Nat) (L R : Tape) :
    steps (3 + (j * 2 + (4 + c * 5))) ⟨rep j P (app P (rep (c + 1) W L)), cons true R, .D⟩ =
      some ⟨L, cons true (EP c (rep j P R)), .D⟩ := by
  have e : rep j P (app P (rep (c + 1) W L)) = cons false (rep j [true, false] (cons true (rep (c + 1) W L))) :=
    (rep_rotate j [false] [true, false] P rfl _).symm
  have e2 : cons true (rep j P R) = rep j [true, false] (cons true R) := rep_rotate j [true] P [true, false] rfl R
  have h1 : steps 3 ⟨cons false (rep j [true, false] (cons true (rep (c + 1) W L))), cons true R, .D⟩ =
      some ⟨rep j [true, false] (cons true (rep (c + 1) W L)), cons false (cons true R), .B⟩ := rfl
  have h2 := cross_l trans d_pair j (cons true (rep (c + 1) W L)) (cons true R)
  have h3 : steps 4 ⟨cons true (rep (c + 1) W L), cons false (rep j [true, false] (cons true R)), .B⟩ =
      some ⟨rep c W L, cons true (EP 0 (rep j P R)), .D⟩ := by
    show _ = some (⟨_, cons true (cons true (cons false (cons true (cons false (cons true (rep j P R)))))), .D⟩ : Config)
    rw [e2]; rfl
  rw [e]
  exact steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (cross_l trans d_run c L _)))

/-- The head on its way right again, in state E or in state A; `M` is what the passed part of the tape is read as. -/
def up (b : Bool) (M R : Tape) : Config := if b then ⟨cons false M, R, .A⟩ else ⟨tail M, R, .E⟩

theorem cons_tail {M : Tape} (h : M 0 = false) : cons false (tail M) = M := by
  funext n; cases n with
  | zero => exact h.symm
  | succ n => rfl

theorem u_runE : ∀ L R : Tape, steps 3 ⟨app [] L, app [true, false, true] R, .E⟩ = some ⟨app [] (app [false, true, false] L), R, .E⟩ :=
  fun _ _ => rfl
theorem u_runA : ∀ L R : Tape, steps 7 ⟨app [false] L, app [true, false, true] R, .A⟩ = some ⟨app [false] (app W L), R, .A⟩ :=
  fun _ _ => rfl

theorem turn_run (n : Nat) (w : Tape) : cons false (rep n [false, true, false] w) = rep n W (cons false w) :=
  rep_rotate n [false] [false, true, false] W rfl w

/-- Going right over a `10` with a run, from state E: the state changes. -/
theorem upE (c : Nat) (M R : Tape) (h : M 0 = false) :
    ReachGe trans (up false M (EP c R)) (up true (rep (c + 1) W M) R) 0 := by
  rw [← cons_tail h, rep_succ, ← turn_run]
  exact reach (n := c * 3 + 7) (steps_seq trans (cross_r trans u_runE c _ _) rfl)

/-- The same from state A: it leaves an S0. -/
theorem upA (c : Nat) (M R : Tape) :
    ReachGe trans (up true M (EP c R)) (up false (app W (app (wall 0) (rep c W M))) R) 0 :=
  reach (n := c * 7 + 9) (steps_seq trans (cross_r trans u_runA c _ _) rfl)

/-- At the right end again: the last run is longer, or a digit S1 is born. -/
def fin (b : Bool) (z : Nat) (M : Tape) : Config :=
  if b then SP 1 (app (wall 1) (rep z W M)) else SP (z + 1) M

theorem fin_spec (b : Bool) (z : Nat) (M : Tape) (h : b = false → M 0 = false) :
    ReachGe trans (up b M (E0 z)) (fin b z M) 0 := by
  cases b with
  | false =>
    show ReachGe trans _ (SP (z + 1) M) 0
    unfold SP
    rw [← cons_tail (h rfl), rep_succ, ← turn_run]
    exact reach (n := z * 3 + 11) (steps_seq trans (cross_r trans u_runE z _ _) rfl)
  | true => exact reach (n := z * 7 + 28) (steps_seq trans (cross_r trans u_runA z _ _) rfl)

/-! ## The window at the first digit that is not passed -/

/-- `n` copies of `100` and then digits. -/
def tr (n : Nat) (l : List Dg) : Tape := rep n W (tp l)

/-- The cells of the first `k` digits, up to the first run of more than 6 copies; then the rest. -/
def gather : Nat → List Dg → List Bool × Nat × List Dg
  | 0, l => ([], 0, l)
  | _ + 1, [] => (List.replicate 12 false, 0, [])
  | k + 1, g :: r =>
    if g.s ≤ 6 then
      let q := gather k r
      (wall g.d ++ ((List.replicate g.s W).flatten ++ q.1), q.2)
    else (wall g.d ++ (List.replicate 6 W).flatten, g.s - 6, r)

theorem app_flat (n : Nat) (w : List Bool) (T : Tape) : app (List.replicate n w).flatten T = rep n w T := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, ← app_app, ih]; rfl

theorem gather_spec : ∀ (k : Nat) (l : List Dg), tp l = app (gather k l).1 (tr (gather k l).2.1 (gather k l).2.2)
  | 0, _ => rfl
  | _ + 1, [] => by
    show blank = app (List.replicate 12 false) blank
    simp only [List.replicate, app_cons, app_nil, cons_false_blank]
  | k + 1, g :: r => by
    unfold gather
    split
    · simp only [← app_app, app_flat, ← gather_spec k r]; rfl
    · simp only [← app_app, app_flat]
      rw [tr, ← rep_add, show 6 + (g.s - 6) = g.s by omega]; rfl

/-- One more digit in front. -/
def digit (d : Nat) (q : Option (Nat × List Dg)) : Option (Nat × List Dg) :=
  match q with
  | some (n, l) => some (0, ⟨d, n⟩ :: l)
  | none => none

/-- Cells in front of `n` copies and digits, read as copies and digits. -/
def readC (n : Nat) (l : List Dg) : List Bool → Option (Nat × List Dg)
  | false :: false :: true :: cs => match readC n l cs with
    | some (m, r) => some (m + 1, r)
    | none => none
  | false :: false :: false :: true :: true :: cs => digit 5 (readC n l cs)
  | false :: false :: false :: true :: cs => digit 0 (readC n l cs)
  | false :: false :: false :: false :: true :: cs => digit 2 (readC n l cs)
  | false :: false :: false :: false :: false :: true :: cs => digit 7 (readC n l cs)
  | false :: false :: false :: false :: false :: false :: true :: cs => digit 8 (readC n l cs)
  | false :: true :: true :: true :: cs => digit 6 (readC n l cs)
  | false :: true :: true :: cs => digit 1 (readC n l cs)
  | false :: true :: false :: true :: cs => digit 3 (readC n l cs)
  | false :: true :: cs => digit 4 (readC n l cs)
  | cs => if cs = [] then some (n, l) else
    match n, l with
    | 0, [] => if cs.all (fun b => !b) then some (0, []) else none
    | _, _ => none

theorem app_zeros : ∀ cs : List Bool, cs.all (fun b => !b) = true → app cs blank = blank
  | [], _ => rfl
  | b :: cs, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [app_cons, app_zeros cs h.2, h.1, cons_false_blank]

theorem digit_spec {d : Nat} {q : Option (Nat × List Dg)} {m : Nat} {r : List Dg} {T : Tape}
    (h : digit d q = some (m, r)) (ih : ∀ m r, q = some (m, r) → T = tr m r) : app (wall d) T = tr m r := by
  unfold digit at h
  split at h
  · cases h; rw [ih _ _ rfl]; rfl
  · cases h

theorem readC_spec (n : Nat) (l : List Dg) (cs : List Bool) : ∀ (m : Nat) (r : List Dg), readC n l cs = some (m, r) →
    app cs (tr n l) = tr m r := by
  fun_induction readC n l cs with
  | case1 cs m r e ih => intro m' r' h; cases h; show app W (app cs _) = _; rw [ih _ _ e]; rfl
  | case2 => intro _ _ h; cases h
  | case3 cs ih => intro m r h; exact digit_spec h ih
  | case4 cs _ ih => intro m r h; exact digit_spec h ih
  | case5 cs ih => intro m r h; exact digit_spec h ih
  | case6 cs ih => intro m r h; exact digit_spec h ih
  | case7 cs ih => intro m r h; exact digit_spec h ih
  | case8 cs ih => intro m r h; exact digit_spec h ih
  | case9 cs _ ih => intro m r h; exact digit_spec h ih
  | case10 cs ih => intro m r h; exact digit_spec h ih
  | case11 cs _ _ _ ih => intro m r h; exact digit_spec h ih
  | case12 => intro m r h; cases h; rfl
  | case13 => intro m r h; cases h; subst_vars; exact app_zeros _ (by assumption)
  | case14 => intro _ _ h; cases h
  | case15 => intro _ _ h; cases h

/-- What the head does at the first digit that is not passed, `k` digits in the window: the way it goes right, and `M`. -/
def win (k : Nat) (l : List Dg) : Option (Bool × Nat × List Dg) :=
  let g := gather k l
  match MR.lrun trans 400 0 g.1 [true] .D with
  | some (.exR _ w .E) => match readC g.2.1 g.2.2 (false :: w) with
    | some (m, r) => some (false, m, r)
    | none => none
  | some (.exR _ (false :: w) .A) => match readC g.2.1 g.2.2 w with
    | some (m, r) => some (true, m, r)
    | none => none
  | _ => none

/-- What a part of a sweep on the digits `l` does. -/
def Turn (l : List Dg) (b : Bool) (M : Tape) : Prop :=
  (b = false → M 0 = false) ∧ ∀ R, ReachGe trans ⟨tp l, cons true R, .D⟩ (up b M R) 0

theorem win_spec {k : Nat} {l : List Dg} {b : Bool} {m : Nat} {r : List Dg} (h : win k l = some (b, m, r)) :
    Turn l b (tr m r) := by
  unfold win at h
  simp only at h
  split at h
  · rename_i n w e
    have h1 := MR.lrun_sound trans _ _ _ _ _ _ e
    split at h
    · rename_i m r e2
      cases h
      have h2 := readC_spec _ _ _ _ _ e2
      rw [app_cons] at h2
      refine ⟨fun _ => by rw [← h2]; rfl, fun R => ?_⟩
      rw [gather_spec k l, ← h2]
      exact reach (h1 _ R)
    · cases h
  · rename_i n w e
    have h1 := MR.lrun_sound trans _ _ _ _ _ _ e
    split at h
    · rename_i m r e2
      cases h
      refine ⟨fun h => (by cases h), fun R => ?_⟩
      rw [gather_spec k l, ← readC_spec _ _ _ _ _ e2]
      exact reach (h1 _ R)
    · cases h
  · cases h

/-! ## One sweep -/

/-- The word `10`s without runs in front of the first with a run: their number, that run less one, and the rest. -/
def scan (j : Nat) : List Dg → Option (Nat × Nat × List Dg)
  | ⟨3, 0⟩ :: r => scan (j + 2) r
  | ⟨4, 0⟩ :: r => scan (j + 1) r
  | ⟨3, c + 1⟩ :: r => some (j + 1, c, r)
  | ⟨4, c + 1⟩ :: r => some (j, c, r)
  | _ => none

theorem scan_spec (j : Nat) (l : List Dg) : ∀ k c r, scan j l = some (k, c, r) →
    rep j P (tp l) = rep k P (app P (rep (c + 1) W (tp r))) ∧ r.length < l.length := by
  fun_induction scan j l with
  | case1 j r ih => intro k c r' h; have := ih _ _ _ h; exact ⟨by rw [← this.1, rep_add]; rfl, Nat.lt_succ_of_lt this.2⟩
  | case2 j r ih => intro k c r' h; have := ih _ _ _ h; exact ⟨by rw [← this.1, rep_add]; rfl, Nat.lt_succ_of_lt this.2⟩
  | case3 j c r => intro k c' r' h; cases h; exact ⟨by rw [rep_add]; rfl, Nat.lt_succ_self _⟩
  | case4 j c r => intro k c' r' h; cases h; exact ⟨rfl, Nat.lt_succ_self _⟩
  | case5 => intro _ _ _ h; cases h

/-- Going right over `k` words `10`, with `n + 1` copies of `100` next to the head: every second one leaves an S0. -/
def pass : Nat → Bool → Nat → List Dg → Bool × Nat × List Dg
  | 0, b, n, l => (b, n + 1, l)
  | k + 1, false, n, l => pass k true n l
  | k + 1, true, n, l => pass k false 0 (⟨0, n⟩ :: l)

theorem pass_spec : ∀ (k : Nat) (b : Bool) (n : Nat) (l : List Dg) (R : Tape),
    ReachGe trans (up b (tr (n + 1) l) (rep k P R)) (up (pass k b n l).1 (tr (pass k b n l).2.1 (pass k b n l).2.2) R) 0
  | 0, _, _, _, _ => ReachGe.refl trans _
  | k + 1, false, n, l, R => (reach (n := 4) rfl).trans trans (pass_spec k true n l R)
  | k + 1, true, n, l, R => (reach (n := 2) rfl).trans trans (pass_spec k false 0 (⟨0, n⟩ :: l) R)

theorem pass_pos : ∀ (k : Nat) (b : Bool) (n : Nat) (l : List Dg), tr (pass k b n l).2.1 (pass k b n l).2.2 0 = false
  | 0, _, _, _ => rfl
  | k + 1, false, n, l => pass_pos k true n l
  | k + 1, true, n, l => pass_pos k false 0 (⟨0, n⟩ :: l)

theorem Turn.down {l r : List Dg} {k c : Nat} {b : Bool} {m : Nat} {q : List Dg} (e : scan 0 l = some (k, c, r))
    (h : Turn r b (tr m q)) : Turn l (pass (k + 1) b (c + m) q).1
      (tr (pass (k + 1) b (c + m) q).2.1 (pass (k + 1) b (c + m) q).2.2) := by
  refine ⟨fun _ => pass_pos _ _ _ _, fun R => ?_⟩
  rw [show tp l = _ from (scan_spec 0 l _ _ _ e).1]
  have h1 := (reach (H159355.down k c (tp r) R)).trans trans (h.2 _)
  cases b with
  | false =>
    have h2 := h1.trans trans (upE c (tr m q) (rep k P R) (h.1 rfl))
    rw [tr, ← rep_add, show c + 1 + m = c + m + 1 by omega] at h2
    exact h2.trans trans (pass_spec k true (c + m) q R)
  | true =>
    have h2 := h1.trans trans (upA c (tr m q) (rep k P R))
    rw [tr, ← rep_add] at h2
    exact h2.trans trans (pass_spec k false 0 (⟨0, c + m⟩ :: q) R)

/-- The digits under a sweep: the way the head goes right again, and what the tape is read as then. -/
def turn (l : List Dg) : Option (Bool × Nat × List Dg) :=
  match _h : scan 0 l with
  | some (k, c, r) => match turn r with
    | some (b, m, q) => some (pass (k + 1) b (c + m) q)
    | none => none
  | none => orL (win 3 l) fun _ => orL (win 6 l) fun _ => win 12 l
termination_by l.length
decreasing_by exact (scan_spec 0 l _ _ _ _h).2

theorem turn_spec (l : List Dg) : ∀ (b : Bool) (m : Nat) (r : List Dg), turn l = some (b, m, r) → Turn l b (tr m r) := by
  fun_induction turn l with
  | case1 l k c r hs b m q e ih =>
    intro _ _ _ h
    have := (ih _ _ _ e).down hs
    rw [Option.some.inj h] at this
    exact this
  | case2 => intro _ _ _ h; cases h
  | case3 l _ =>
    intro b m r h
    rcases orL_cases h with h | h
    · exact win_spec h
    · rcases orL_cases h with h | h <;> exact win_spec h

/-- A sample point: the last run less one copy, and the digits from right to left. -/
structure V where
  x : Nat
  l : List Dg

def V.cfg (c : V) : Config := SP (c.x + 1) (tp c.l)

def one (c : V) : Option V :=
  match turn c.l with
  | some (false, m, l) => some ⟨c.x + m, l⟩
  | some (true, m, l) => some ⟨0, ⟨1, c.x + m⟩ :: l⟩
  | none => none

/-- One sweep takes at least as many steps as the last run asks for. -/
theorem sweep_ge {l l' : List Dg} {b : Bool} {m : Nat} (x : Nat) (h : Turn l b (tr m l')) :
    ReachGe trans (SP (x + 1) (tp l)) (if b then SP 1 (tp (⟨1, x + m⟩ :: l')) else SP (x + 1 + m) (tp l')) (5 * x + 8) := by
  have h1 := (ReachGe.of_steps trans (start x (tp l))).trans trans ((h.2 (E0 x)).trans trans (fin_spec b x _ h.1))
  have h2 := h1.mono trans (show 5 * x + 8 ≤ _ by omega)
  cases b with
  | false => simp only [fin, SP, tr, ← rep_add, Bool.false_eq_true, ite_false] at h2 ⊢; exact h2
  | true => simp only [fin, tr, ← rep_add, ite_true] at h2 ⊢; exact h2

theorem one_spec {c d : V} (h : one c = some d) : ReachGe trans c.cfg d.cfg 0 := by
  unfold one at h
  split at h
  · rename_i m l e
    cases h
    have := (sweep_ge c.x (turn_spec _ _ _ _ e)).mono trans (Nat.zero_le _)
    simp only [Bool.false_eq_true, ite_false] at this
    rw [show c.x + 1 + m = c.x + m + 1 by omega] at this
    exact this
  · rename_i m l e
    cases h
    exact (sweep_ge c.x (turn_spec _ _ _ _ e)).mono trans (Nat.zero_le _)
  · cases h

/-! ## Many sweeps at once -/

/-- One sweep that changes digits S0..S3 with a run only: a base-4 counter. -/
def inc : List Dg → Option (List Dg)
  | ⟨0, s + 1⟩ :: r => some (⟨1, s + 1⟩ :: r)
  | ⟨1, s + 1⟩ :: r => some (⟨2, s⟩ :: r)
  | ⟨2, s + 1⟩ :: r => some (⟨3, s + 1⟩ :: r)
  | ⟨3, s + 1⟩ :: r => match inc r with
    | some l => some (⟨0, s + 1⟩ :: l)
    | none => none
  | _ => none

theorem inc_spec (l : List Dg) : ∀ l', inc l = some l' → Turn l false (tr 1 l') := by
  fun_induction inc l with
  | case1 s r => intro _ h; cases h; exact ⟨fun _ => rfl, fun R => reach (n := 9) rfl⟩
  | case2 s r => intro _ h; cases h; exact ⟨fun _ => rfl, fun R => reach (n := 9) rfl⟩
  | case3 s r => intro _ h; cases h; exact ⟨fun _ => rfl, fun R => reach (n := 9) rfl⟩
  | case4 s r l e ih => intro _ h; cases h; exact Turn.down (l := ⟨3, s + 1⟩ :: r) rfl (ih _ e)
  | case5 => intro _ h; cases h
  | case6 => intro _ h; cases h

/-- The steps from S1 to S2 among the first `v` sweeps. -/
def los (v : Nat) : Nat := (v + 2) >>> 2

theorem sh2 (v : Nat) : v >>> 2 = v / 4 := Nat.shiftRight_eq_div_pow v 2

/-- The number the digits show, and the largest number they can be counted up to. -/
def prep : List Dg → Nat × Nat
  | [] => (0, 0)
  | g :: r =>
    if g.d < 4 then
      let p := prep r
      let v := 4 * p.1 + g.d
      (v, if g.s = 0 then v else min (4 * p.2 + 3) (4 * (g.s - 1 + los v) + 2))
    else (0, 0)

/-- The digits when the number has gone from `v` to `u`. -/
def adv (v u : Nat) : List Dg → List Dg
  | [] => []
  | g :: r => if v = u then g :: r else ⟨u % 4, g.s + los v - los u⟩ :: adv (v >>> 2) (u >>> 2) r

theorem adv_self (v : Nat) (l : List Dg) : adv v v l = l := by
  cases l with
  | nil => rfl
  | cons g r => simp [adv]

theorem adv_inc : ∀ (l : List Dg) (u : Nat), (prep l).1 ≤ u → u < (prep l).2 →
    inc (adv (prep l).1 u l) = some (adv (prep l).1 (u + 1) l)
  | [], u, _, h => absurd h (Nat.not_lt_zero _)
  | ⟨d, s⟩ :: r, u, h0, h1 => by
    by_cases hd : d < 4
    · simp only [prep, hd, ite_true] at h0 h1 ⊢
      split at h1
      · omega
      rename_i hs
      have h2 := Nat.lt_min.mp h1
      have ih := adv_inc r (u / 4)
      generalize prep r = p at *
      obtain ⟨w, m⟩ := p
      simp only at *
      have e : adv (4 * w + d) u (⟨d, s⟩ :: r) =
          ⟨u % 4, s + (4 * w + d + 2) / 4 - (u + 2) / 4⟩ :: adv w (u / 4) r := by
        rw [adv]
        split
        · rename_i e
          subst e
          rw [show (4 * w + d) / 4 = w by omega, adv_self, show (4 * w + d) % 4 = d by omega]
          congr 2; omega
        · simp only [los, sh2, show (4 * w + d) / 4 = w by omega]
      have e' : adv (4 * w + d) (u + 1) (⟨d, s⟩ :: r) =
          ⟨(u + 1) % 4, s + (4 * w + d + 2) / 4 - (u + 1 + 2) / 4⟩ :: adv w ((u + 1) / 4) r := by
        rw [adv, ite_eq_right (by omega)]
        simp only [los, sh2, show (4 * w + d) / 4 = w by omega]
      rw [e, e']
      simp only [los, sh2] at h2
      obtain ⟨t, ht⟩ : ∃ t, s + (4 * w + d + 2) / 4 - (u + 2) / 4 = t + 1 := ⟨_, (Nat.succ_pred (by omega)).symm⟩
      rw [ht]
      rcases (by omega : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3) with c | c | c | c
      · rw [c, show (u + 1) % 4 = 1 by omega, show (u + 1) / 4 = u / 4 by omega,
          show s + (4 * w + d + 2) / 4 - (u + 1 + 2) / 4 = t + 1 by omega]; rfl
      · rw [c, show (u + 1) % 4 = 2 by omega, show (u + 1) / 4 = u / 4 by omega,
          show s + (4 * w + d + 2) / 4 - (u + 1 + 2) / 4 = t by omega]; rfl
      · rw [c, show (u + 1) % 4 = 3 by omega, show (u + 1) / 4 = u / 4 by omega,
          show s + (4 * w + d + 2) / 4 - (u + 1 + 2) / 4 = t + 1 by omega]; rfl
      · rw [c, show (u + 1) % 4 = 0 by omega, show (u + 1) / 4 = u / 4 + 1 by omega,
          show s + (4 * w + d + 2) / 4 - (u + 1 + 2) / 4 = t + 1 by omega]
        simp only [inc, ih (by omega) (by omega)]
    · simp only [prep, hd, ite_false] at h1; omega

/-- `n` sweeps, with a number of steps they surely take: the last run gains a copy in each. -/
theorem many_ge (l : List Dg) (x : Nat) : ∀ n, (prep l).1 + n ≤ (prep l).2 →
    ReachGe trans (V.cfg ⟨x, l⟩) (V.cfg ⟨x + n, adv (prep l).1 ((prep l).1 + n) l⟩) (2 * (n * n))
  | 0, _ => by rw [Nat.add_zero, Nat.add_zero, adv_self]; exact ReachGe.refl trans _
  | n + 1, h => by
    have h1 := many_ge l x n (by omega)
    have h2 := sweep_ge (x + n) (inc_spec _ _ (adv_inc l ((prep l).1 + n) (by omega) (by omega)))
    simp only [Bool.false_eq_true, ite_false] at h2
    refine (h1.trans trans h2).mono trans ?_
    have : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
    omega

/-! ## The run -/

/-- `n` rounds of many sweeps at once and one more; the steps counted. -/
def go : Nat → V → Nat → V × Nat
  | 0, c, a => (c, a)
  | n + 1, c, a =>
    let p := prep c.l
    let j := p.2 - p.1
    let c' : V := if p.1 < p.2 then ⟨c.x + j, adv p.1 p.2 c.l⟩ else c
    let a' := a + 2 * (j * j)
    match one c' with
    | none => (c', a')
    | some d => go n d a'

theorem go_spec {c₀ : Config} : ∀ (n : Nat) (c : V) (a : Nat), ReachGe trans c₀ c.cfg a →
    ReachGe trans c₀ (go n c a).1.cfg (go n c a).2
  | 0, _, _, h => h
  | n + 1, c, a, h => by
    have h1 : ReachGe trans c.cfg (V.cfg (if (prep c.l).1 < (prep c.l).2 then
        ⟨c.x + ((prep c.l).2 - (prep c.l).1), adv (prep c.l).1 (prep c.l).2 c.l⟩ else c))
        (2 * (((prep c.l).2 - (prep c.l).1) * ((prep c.l).2 - (prep c.l).1))) := by
      split
      · rename_i hc
        have := many_ge c.l c.x ((prep c.l).2 - (prep c.l).1) (by omega)
        rw [show (prep c.l).1 + ((prep c.l).2 - (prep c.l).1) = (prep c.l).2 by omega] at this
        exact this
      · rw [show (prep c.l).2 - (prep c.l).1 = 0 by omega]; exact ReachGe.refl trans _
    have h2 := h.trans trans h1
    unfold go
    simp only
    split
    · exact h2
    · rename_i d e
      exact go_spec n d _ (h2.trans trans (one_spec e))

/-- A written-out configuration as a sample point. -/
def readV (c : FCfg St) : Option V :=
  match c.st, c.l with
  | .C, true :: false :: true :: cs =>
    if c.r.all (fun b => !b) then
      match readC 0 [] cs with
      | some (x + 1, l) => some ⟨x, l⟩
      | _ => none
    else none
  | _, _ => none

theorem readV_spec {c : FCfg St} {v : V} (h : readV c = some v) : c.toCfg = v.cfg := by
  obtain ⟨l, r, q⟩ := c
  unfold readV at h
  split at h
  · rename_i cs hq hl
    simp only at hq hl
    subst hq hl
    split at h
    · rename_i hr
      split at h
      · rename_i x l e
        cases h
        have := readC_spec _ _ _ _ _ e
        simp only [FCfg.toCfg, app_zeros r hr, V.cfg, SP]
        show (⟨cons true (cons false (cons true (app cs blank))), blank, .C⟩ : Config) = _
        rw [show app cs blank = _ from this]; rfl
      · cases h
    · cases h
  · cases h

/-- The steps that `n` rounds surely take, from the sample point `s` steps after blank tape in state `q`. -/
def count (q : St) (s n : Nat) : Nat :=
  match fsteps s (FCfg.blank q) with
  | none => 0
  | some c => match readV c with
    | none => 0
    | some v => (go n v 0).2

theorem count_sound (q : St) (s n : Nat) {N : Nat} (H : N ≤ count q s n) : ∃ c, steps N (blankCfg q) = some c := by
  unfold count at H
  split at H
  · obtain rfl : N = 0 := Nat.le_zero.mp H; exact ⟨_, rfl⟩
  · rename_i c e
    split at H
    · obtain rfl : N = 0 := Nat.le_zero.mp H; exact ⟨_, rfl⟩
    · rename_i v ev
      have h0 := blank_reaches trans e
      rw [readV_spec ev] at h0
      exact ((go_spec n v 0 (reach h0)).mono trans H).runs trans

end H159355
