import Local
import Chain

/-!
# Running a machine with the core from defect to defect

The rules of `Defects.lean` and `Touching.lean` say what a head does at a defect, for every row around it.  Here they become a
program: `hop` takes the head over the ground to the next defect in one move, `hit` applies the rule that fits there.  Where none does
(three defects at one place, the ends of the tape), `detour` goes on cell by cell until the head stands on ground again.

`play` counts the moves of the core.  A machine with the core makes at least as many steps, so **if `play N` answers `true`, the machine does not
halt within `N` steps** (`runs_of_play`).
-/

namespace Core

open TM Ground

/-! ## Over the ground -/

/-- Phase and value after `n` cells of ground to the right. -/
def turnR (p v : Bool) (n : Nat) : Bool × Bool :=
  match n % 4 with
  | 0 => (p, v)
  | 1 => (if v then !p else p, !v)
  | 2 => (!p, v)
  | _ => (if v then p else !p, !v)

def hop (x : Gas) : Nat × Gas :=
  match x with
  | ⟨true, p, v, m, ls, n, rs⟩ => (n, ⟨true, (turnR p v n).1, (turnR p v n).2, m + n, ls, 0, rs⟩)
  | ⟨false, p, v, m, ls, n, rs⟩ => (m, ⟨false, p, if m % 2 = 0 then v else !v, 0, ls, n + m, rs⟩)

theorem hop_sound (x : Gas) : run (hop x).1 x.cfg = some (hop x).2.cfg := by
  obtain ⟨r, p, v, m, ls, n, rs⟩ := x
  cases r
  · -- to the left
    obtain ⟨k, i, hi, rfl⟩ : ∃ k i, i < 4 ∧ m = i + 4 * k := ⟨m / 4, m % 4, Nat.mod_lt _ (by decide), by omega⟩
    have h1 := cross_left p v ls rs i k n
    have h2 : run i (Gas.mk false p v i ls (n + 4 * k) rs).cfg
        = some (Gas.mk false p (if i % 2 = 0 then v else !v) 0 ls (n + 4 * k + i) rs).cfg := by
      match i, hi with
      | 0, _ => rfl
      | 1, _ => cases v <;> rfl
      | 2, _ => cases v <;> rfl
      | 3, _ => cases v <;> rfl
    have h := run_seq h1 h2
    simp only [hop]
    rw [show i + 4 * k = 4 * k + i by omega, show (4 * k + i) % 2 = i % 2 by omega, show n + (4 * k + i) = n + 4 * k + i by omega]
    rw [show i + 4 * k = 4 * k + i by omega] at h
    exact h
  · obtain ⟨k, i, hi, rfl⟩ : ∃ k i, i < 4 ∧ n = i + 4 * k := ⟨n / 4, n % 4, Nat.mod_lt _ (by decide), by omega⟩
    have h1 := cross_right p v ls rs i k m
    have h2 : run i (Gas.mk true p v (m + 4 * k) ls i rs).cfg
        = some (Gas.mk true (turnR p v i).1 (turnR p v i).2 (m + 4 * k + i) ls 0 rs).cfg := by
      match i, hi with
      | 0, _ => rfl
      | 1, _ => cases p <;> cases v <;> rfl
      | 2, _ => cases p <;> cases v <;> rfl
      | 3, _ => cases p <;> cases v <;> rfl
    have h := run_seq h1 h2
    have e : turnR p v (4 * k + i) = turnR p v i := by simp only [turnR]; rw [show (4 * k + i) % 4 = i % 4 by omega]
    simp only [hop]
    rw [show i + 4 * k = 4 * k + i by omega, e, show m + (4 * k + i) = m + 4 * k + i by omega]
    rw [show i + 4 * k = 4 * k + i by omega] at h
    exact h

/-! ## At a defect -/

def hit (x : Gas) : Option (Nat × Gas) :=
  match x with
  | ⟨true, true, true, m, ls, 0, (k, g) :: rs⟩ => some (k + 2, ⟨true, false, false, 0, (k, m) :: ls, g, rs⟩)
  | ⟨true, true, false, m, ls, 0, (0, g) :: rs⟩ => some (2, ⟨true, false, true, 0, (0, m) :: ls, g, rs⟩)
  | ⟨true, false, true, m, ls, 0, (0, g + 1) :: rs⟩ => some (3, ⟨false, false, true, m, ls, 1, (0, g) :: rs⟩)
  | ⟨true, false, true, m, ls, 0, (0, 0) :: (k, g) :: rs⟩ => some (3, ⟨false, false, true, m, ls, 1, (k + 1, g) :: rs⟩)
  | ⟨true, false, true, m, ls, 0, (1, g) :: rs⟩ => some (3, ⟨false, false, true, m, ls, g + 3, rs⟩)
  | ⟨true, false, true, m, ls, 0, (k + 2, g) :: rs⟩ => some (3, ⟨false, false, true, m, ls, 2, (k, g) :: rs⟩)
  | ⟨true, false, false, m + 1, ls, 0, (0, g + 1) :: rs⟩ => some (4, ⟨false, false, true, m, ls, 0, (2, g) :: rs⟩)
  | ⟨true, false, false, m + 1, ls, 0, (0, 0) :: (k, g) :: rs⟩ => some (4, ⟨false, false, true, m, ls, 0, (k + 3, g) :: rs⟩)
  | ⟨false, false, false, 0, (0, g + 1) :: ls, n, rs⟩ => some (3, ⟨true, false, false, 1, (0, g) :: ls, n, rs⟩)
  | ⟨false, false, false, 0, (0, 0) :: (k, g) :: ls, n, rs⟩ => some (3, ⟨true, false, false, 1, (k + 1, g) :: ls, n, rs⟩)
  | ⟨false, false, false, 0, (1, g) :: ls, n, rs⟩ => some (3, ⟨true, false, false, g + 3, ls, n, rs⟩)
  | ⟨false, false, false, 0, (k + 2, g) :: ls, n, rs⟩ => some (3, ⟨true, false, false, 2, (k, g) :: ls, n, rs⟩)
  | ⟨false, false, true, 0, (0, g + 1) :: ls, n, rs⟩ => some (3, ⟨false, false, true, g, ls, 0, (0, n + 1) :: rs⟩)
  | ⟨false, false, true, 0, (1, g + 1) :: ls, n, rs⟩ => some (4, ⟨false, false, true, g, ls, 0, (1, n + 1) :: rs⟩)
  | ⟨false, false, true, 0, (0, 0) :: (0, g + 1) :: ls, n, rs⟩ => some (6, ⟨true, false, false, 0, (0, 0) :: (0, g) :: ls, n + 1, rs⟩)
  | ⟨false, false, true, 0, (0, 0) :: (2, g) :: ls, n, rs⟩ => some (6, ⟨true, false, false, 0, (0, 1) :: (0, g) :: ls, n + 1, rs⟩)
  | _ => none

theorem hit_sound {x y : Gas} {k : Nat} (h : hit x = some (k, y)) : run k x.cfg = some y.cfg := by
  unfold hit at h
  split at h <;> first | cases h | skip
  · exact pass_run _ _ _ _ _
  · exact pass_00 _ _ _ _
  · exact turn_11 _ _ _ _
  · rfl
  · exact turn_111 _ _ _ _
  · exact turn_run _ _ _ _ _
  · exact turn_00 _ _ _ _
  · exact turn_00_ones _ _ _ _ _
  · exact back_00 _ _ _ _
  · exact back_1100 _ _ _ _ _
  · exact back_000 _ _ _ _
  · exact back_run _ _ _ _ _
  · exact back_11 _ _ _ _
  · exact back_111 _ _ _ _
  · exact back_0011 _ _ _ _
  · exact back_000011 _ _ _ _

/-! ## Cell by cell -/

def cell (x : Conf Role) : Option (Conf Role) :=
  let y := (pop x.r).2
  match x.s, (pop x.r).1 with
  | .b, false => some ⟨push true x.l, y, .c⟩
  | .b, true => some ⟨push false x.l, y, .b⟩
  | .c, true => some ⟨push false x.l, y, .a⟩
  | .a, false => some ⟨push true x.l, y, .b⟩
  | .a, true => some ⟨(pop x.l).2, push (pop x.l).1 (push false y), .f⟩
  | .f, false => some ⟨(pop x.l).2, push (pop x.l).1 (push true y), .a⟩
  | .f, true => some ⟨(pop x.l).2, push (pop x.l).1 (push true y), .f⟩
  | .c, false => if (pop y).1 then some ⟨(pop x.l).2, push (pop x.l).1 (push true y), .f⟩ else none

theorem cell_sound {x y : Conf Role} (h : cell x = some y) : next x.cfg = some y.cfg := by
  obtain ⟨l, r, s⟩ := x
  have hr := pop_cells r
  have hl := pop_cells l
  have hy := pop_cells (pop r).2
  simp only [cell] at h
  cases hv : (pop r).1 <;> cases s <;> simp only [hv] at h
  all_goals try split at h
  all_goals try cases h
  all_goals simp only [Conf.cfg, next, hr, hv, cons_zero, push_cells, tail_cons]
  all_goals try (rw [hl]; simp only [cons_zero, tail_cons])
  all_goals simp_all [cons]

/-- The end of the tape, as rows. -/
structure Edge (E : End) where
  e : Row → Conf Role
  h : ∀ l, (e l).cfg = E l.cells

/-- Only 0s. -/
def isBlank (r : Row) : Bool :=
  match r with
  | ⟨false, 0, []⟩ | ⟨false, 1, []⟩ => true
  | _ => false

theorem isBlank_cells {r : Row} (h : isBlank r = true) : r.cells = blank := by
  unfold isBlank at h
  split at h
  · rfl
  · simp [Row.cells, alt, runs, cons_false_blank]
  · cases h

def ofConf (x : Conf Role) : Option Gas :=
  let v := (pop x.r).1
  let y := (pop x.r).2
  match x.s, v with
  | .f, false | .a, true =>
    if y.v = v then let l := push v x.l; some ⟨false, false, v, l.g, l.ps, y.g, y.ps⟩ else none
  | .b, _ => if x.l.v = v ∧ x.r.v = v then some ⟨true, v, v, x.l.g, x.l.ps, x.r.g, x.r.ps⟩ else none
  | .a, false => if x.l.v = false ∧ x.r.v = false then some ⟨true, true, false, x.l.g, x.l.ps, x.r.g, x.r.ps⟩ else none
  | .c, true => if x.l.v = true ∧ x.r.v = true then some ⟨true, false, true, x.l.g, x.l.ps, x.r.g, x.r.ps⟩ else none
  | _, _ => none

theorem push_v (b : Bool) (r : Row) : (push b r).v = b := by
  obtain ⟨v, g, ps⟩ := r
  unfold push
  split
  · split <;> try rfl
    split <;> rfl
  · rfl

theorem ofConf_sound {x : Conf Role} {y : Gas} (h : ofConf x = some y) : y.cfg = x.cfg := by
  obtain ⟨l, r, s⟩ := x
  have hr := pop_cells r
  have left : ∀ v, (pop r).1 = v → (pop r).2.v = v → stL v = s →
      (Gas.mk false false v (push v l).g (push v l).ps (pop r).2.g (pop r).2.ps).cfg = Conf.cfg ⟨l, r, s⟩ := by
    intro v h1 h2 h3
    have e1 : Row.mk v (push v l).g (push v l).ps = push v l := by
      have := push_v v l; revert this; generalize push v l = z; intro hz; cases z; simp_all
    have e2 : Row.mk v (pop r).2.g (pop r).2.ps = (pop r).2 := by
      revert h2; generalize (pop r).2 = z; intro hz; cases z; simp_all
    simp only [Gas.cfg, Conf.cfg, e1, e2, push_cells, cons_zero, tail_cons, h3]
    rw [hr, h1]; simp
  have right : ∀ v p, l.v = v → r.v = v → stR p v = s →
      (Gas.mk true p v l.g l.ps r.g r.ps).cfg = Conf.cfg ⟨l, r, s⟩ := by
    intro v p h1 h2 h3
    obtain ⟨lv, lg, lp⟩ := l; obtain ⟨rv, rg, rp⟩ := r
    simp only at h1 h2; subst h1; subst h2; simp [Gas.cfg, Conf.cfg, h3]
  cases hv : (pop r).1 <;> cases s <;> simp only [ofConf, hv] at h
  all_goals first
    | (cases h; done)
    | (split at h
       · next hc => cases h; first | exact left _ hv hc rfl | exact right _ _ hc.1 hc.2 rfl
       · cases h)

def toConf (x : Gas) : Conf Role :=
  if x.right then ⟨⟨x.v, x.m, x.ls⟩, ⟨x.v, x.n, x.rs⟩, stR x.p x.v⟩
  else ⟨(pop ⟨x.v, x.m, x.ls⟩).2, push (pop ⟨x.v, x.m, x.ls⟩).1 ⟨x.v, x.n, x.rs⟩, stL x.v⟩

theorem toConf_sound (x : Gas) : (toConf x).cfg = x.cfg := by
  obtain ⟨r, p, v, m, ls, n, rs⟩ := x
  cases r
  · have h := pop_cells ⟨v, m, ls⟩
    simp only [toConf, Gas.cfg, Conf.cfg]
    rw [h]; simp [push_cells]
  · rfl

variable {E : End}

/-- Cell by cell, at least one move, until the head stands on ground.  Counts the moves. -/
def detour (ed : Edge E) : Nat → Nat → Conf Role → Option (Nat × Gas)
  | 0, _, _ => none
  | fuel + 1, n, x =>
    let go := fun y => match ofConf y with
      | some z => some (n + 1, z)
      | none => detour ed fuel (n + 1) y
    match cell x with
    | some y => go y
    | none => if x.s = .c ∧ isBlank x.r = true then go (ed.e x.l) else none

/-- The run: `n` moves are made. -/
def play (ed : Edge E) (N : Nat) : Nat → Nat → Gas → Bool
  | 0, _, _ => false
  | fuel + 1, n, x =>
    if N ≤ n then true else
    let y := hop x
    match hit y.2 with
    | some (k, z) => play ed N fuel (n + y.1 + k) z
    | none => match detour ed 10000 (n + y.1) (toConf y.2) with
      | some (k, z) => play ed N fuel k z
      | none => false

/-! ## The machine -/

section
variable {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {e : Role → Q} {f2 : Q}

/-- From `d0` the machine comes, after at least `n` steps, to a configuration that stands for `x`. -/
def Far (δ : Q → Bool → Option (Bool × Dir × Q)) (e : Role → Q) (f2 : Q) (d0 : Cfg Q) (n : Nat) (x : Cfg Role) : Prop :=
  ∃ m d, n ≤ m ∧ steps δ m d0 = some d ∧ Rel e f2 x d

theorem Far.run (H : IsCore δ e f2) {d0 : Cfg Q} {n k : Nat} {x y : Cfg Role} (h : Far δ e f2 d0 n x) (hk : run k x = some y) :
    Far δ e f2 d0 (n + k) y := by
  obtain ⟨m, d, hm, h1, h2⟩ := h
  obtain ⟨j, d', hj, h3, h4⟩ := follow δ H k h2 hk
  exact ⟨m + j, d', by omega, steps_seq δ h1 h3, h4⟩

theorem Far.edge (HE : HasEnd δ e f2 E) {d0 : Cfg Q} {n : Nat} {x : Cfg Role} (h : Far δ e f2 d0 n x) (hc : x.st = .c) (hb : x.r = blank) :
    Far δ e f2 d0 (n + 1) (E x.l) := by
  obtain ⟨m, d, hm, h1, h2⟩ := h
  obtain ⟨j, d', hj, h3, h4⟩ := HE x.l
  obtain ⟨dl, dr, ds⟩ := d
  obtain ⟨g1, g2, g3⟩ := h2
  simp only at g1 g2 g3
  have hs : ds = e .c := by
    rcases g3 with g3 | ⟨g3, _⟩
    · rw [g3, hc]
    · rw [hc] at g3; cases g3
  rw [hb] at g2; subst g1; subst g2; subst hs
  exact ⟨m + j, d', by omega, steps_seq δ h1 h3, h4⟩

theorem detour_sound (H : IsCore δ e f2) (HE : HasEnd δ e f2 E) (ed : Edge E) {d0 : Cfg Q} : ∀ (fuel n : Nat) {x : Conf Role} {k : Nat} {z : Gas},
    Far δ e f2 d0 n x.cfg → detour ed fuel n x = some (k, z) → Far δ e f2 d0 k z.cfg := by
  intro fuel
  induction fuel with
  | zero => intro n x k z _ h; cases h
  | succ fuel ih =>
    intro n x k z hf h
    simp only [detour] at h
    have go : ∀ y : Conf Role, Far δ e f2 d0 (n + 1) y.cfg → (match ofConf y with
      | some z => some (n + 1, z)
      | none => detour ed fuel (n + 1) y) = some (k, z) → Far δ e f2 d0 k z.cfg := by
      intro y hy h
      split at h
      · next w hw => cases h; rw [ofConf_sound hw]; exact hy
      · exact ih _ hy h
    split at h
    · next y hy =>
      refine go y (hf.run H (k := 1) ?_) h
      simp only [run, cell_sound hy]
    · split at h
      · next hc =>
        refine go _ ?_ h
        rw [ed.h]
        exact hf.edge HE hc.1 (isBlank_cells hc.2)
      · cases h

theorem play_sound (H : IsCore δ e f2) (HE : HasEnd δ e f2 E) (ed : Edge E) {d0 : Cfg Q} {N : Nat} : ∀ (fuel n : Nat) {x : Gas},
    Far δ e f2 d0 n x.cfg → play ed N fuel n x = true → ∃ c, steps δ N d0 = some c := by
  intro fuel
  induction fuel with
  | zero => intro n x _ h; cases h
  | succ fuel ih =>
    intro n x hf h
    simp only [play] at h
    split at h
    · next hn =>
      obtain ⟨m, d, hm, h1, _⟩ := hf
      rw [show m = N + (m - N) by omega] at h1
      exact steps_le δ h1
    · have h1 := hf.run H (hop_sound x)
      split at h
      · next k z hz => exact ih _ (h1.run H (hit_sound hz)) h
      · split at h
        · next k z hz => exact ih _ (detour_sound H HE ed _ _ (by rw [toConf_sound]; exact h1) hz) h
        · cases h

/-- **No halt within `N` steps.**  `x` is a configuration of the core that the machine comes to. -/
theorem runs_of_play (H : IsCore δ e f2) (HE : HasEnd δ e f2 E) (ed : Edge E) {d0 d : Cfg Q} {n0 N : Nat} {x : Conf Role} {c : Cfg Role}
    (h0 : steps δ n0 d0 = some d) (hr : Rel e f2 c d) (hx : x.cfg = c)
    (h : (match detour ed 10000 0 x with | some (k, z) => play ed N N k z | none => false) = true) : ∃ c, steps δ N d0 = some c := by
  split at h
  · next k z hz => exact play_sound H HE ed _ _ (detour_sound H HE ed _ _ ⟨n0, d, Nat.zero_le _, h0, hx ▸ hr⟩ hz) h
  · cases h
end

end Core
