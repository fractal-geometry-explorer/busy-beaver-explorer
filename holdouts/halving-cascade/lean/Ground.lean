import TM

/-!
# Runs over alternating ground, exact and fast, for any machine

One side of the tape is kept as a `Row`: `g` cells that alternate, starting with `v`, then runs of equal cells, each followed
by a stretch of alternating cells of any length, and blank tape at the end.  Every tape with finitely many 1s is such a
row.  `pop` and `push` take a cell off a row and put one on (`pop_cells`, `push_cells`), so a machine can be run on rows
exactly; and where it crosses alternating ground in a fixed rhythm (`flipR`, `flipL`) a whole stretch is crossed at once
(`jumpR`, `jumpL`).  `go_sound`: what the program `go` returns is the machine's own run, with its exact number of steps.
-/

namespace Ground

open TM

/-- `n` alternating cells, the first is `v`, in front of `T`. -/
def alt : Bool → Nat → Tape → Tape
  | _, 0, T => T
  | v, n + 1, T => cons v (alt (!v) n T)

/-- The value that comes after `n` alternating cells starting with `v`. -/
def after : Bool → Nat → Bool
  | v, 0 => v
  | v, n + 1 => after (!v) n

/-- `n` cells `v` in front of `T`. -/
def same (v : Bool) : Nat → Tape → Tape
  | 0, T => T
  | n + 1, T => cons v (same v n T)

/-- Runs of `k + 2` equal cells, each followed by `g` alternating ones; then blank tape. -/
def runs : Bool → List (Nat × Nat) → Tape
  | _, [] => blank
  | v, (k, g) :: ps => same v (k + 2) (alt (!v) g (runs (after (!v) g) ps))

structure Row where
  v : Bool
  g : Nat
  ps : List (Nat × Nat)
  deriving DecidableEq, Repr

def Row.cells (r : Row) : Tape := alt r.v r.g (runs (after r.v r.g) r.ps)

def pop (r : Row) : Bool × Row :=
  match r with
  | ⟨v, g + 1, ps⟩ => (v, ⟨!v, g, ps⟩)
  | ⟨v, 0, []⟩ => (false, ⟨v, 0, []⟩)
  | ⟨v, 0, (0, g) :: ps⟩ => (v, ⟨v, g + 1, ps⟩)
  | ⟨v, 0, (k + 1, g) :: ps⟩ => (v, ⟨v, 0, (k, g) :: ps⟩)

def push (b : Bool) (r : Row) : Row :=
  if b = r.v then
    match r with
    | ⟨_, g + 1, ps⟩ => ⟨b, 0, (0, g) :: ps⟩
    | ⟨_, 0, []⟩ => if b then ⟨b, 1, []⟩ else ⟨b, 0, []⟩
    | ⟨_, 0, (k, g) :: ps⟩ => ⟨b, 0, (k + 1, g) :: ps⟩
  else ⟨b, r.g + 1, r.ps⟩

theorem push_cells (b : Bool) (r : Row) : (push b r).cells = cons b r.cells := by
  obtain ⟨v, g, ps⟩ := r
  by_cases h : b = v
  · subst h
    cases g with
    | succ g => simp [push, Row.cells, alt, runs, after, same]
    | zero => cases ps with
      | nil => cases b
               · simp [push, Row.cells, alt, runs, cons_false_blank]
               · simp [push, Row.cells, alt, runs]
      | cons p ps => simp [push, Row.cells, alt, runs, after, same]
  · have e : (!b) = v := by cases b <;> cases v <;> simp_all
    subst e
    simp [push, Row.cells, alt, after]

/-- One cell off, as a statement about the two parts. -/
theorem pop_cells (r : Row) : r.cells = cons (pop r).1 (pop r).2.cells := by
  obtain ⟨v, g, ps⟩ := r
  cases g with
  | succ g => simp [pop, Row.cells, alt, after]
  | zero => cases ps with
    | nil => simp [pop, Row.cells, alt, runs, cons_false_blank]
    | cons p ps =>
      obtain ⟨k, g⟩ := p
      cases k <;> simp [pop, Row.cells, alt, runs, after, same]

section
variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

structure Conf (Q : Type) where
  l : Row
  r : Row
  s : Q
  deriving Repr

def Conf.cfg (x : Conf Q) : Cfg Q := ⟨x.l.cells, x.r.cells, x.s⟩

/-- One step. -/
def one (x : Conf Q) : Option (Conf Q) :=
  match δ x.s (pop x.r).1 with
  | none => none
  | some (w, .R, q) => some ⟨push w x.l, (pop x.r).2, q⟩
  | some (w, .L, q) => some ⟨(pop x.l).2, push (pop x.l).1 (push w (pop x.r).2), q⟩

theorem one_sound (x : Conf Q) : (one δ x).map Conf.cfg = step δ x.cfg := by
  obtain ⟨l, r, s⟩ := x
  have hr := pop_cells r
  have hl := pop_cells l
  cases h : δ s (pop r).1 with
  | none => simp [one, step, Conf.cfg, h, hr]
  | some t =>
    obtain ⟨w, d, q⟩ := t
    cases d
    · simp only [one, step, Conf.cfg, h, hr, cons_zero, Option.map, push_cells, tail_cons]
      rw [hl]; simp
    · simp only [one, step, Conf.cfg, h, hr, cons_zero, Option.map, push_cells, tail_cons]

/-- `n` cells of alternating ground crossed to the right, every cell changed: the state at the end. -/
def flipR : Nat → Q → Bool → Option Q
  | 0, s, _ => some s
  | n + 1, s, v => match δ s v with
    | some (w, .R, q) => if w = !v then flipR n q (!v) else none
    | _ => none

def flipL : Nat → Q → Bool → Option Q
  | 0, s, _ => some s
  | n + 1, s, v => match δ s v with
    | some (w, .L, q) => if w = !v then flipL n q (!v) else none
    | _ => none

theorem crossR : ∀ (n : Nat) (v : Bool) (s q : Q) (m : Nat) (X Y : Tape), flipR δ n s v = some q →
    steps δ n ⟨alt v m X, alt v n Y, s⟩ = some ⟨alt (after v n) (m + n) X, Y, q⟩ := by
  intro n
  induction n with
  | zero => intro v s q m X Y h; cases h; rfl
  | succ n ih =>
    intro v s q m X Y h
    simp only [flipR] at h
    split at h
    · next w t hd =>
      split at h
      · next hw =>
        subst hw
        have := ih (!v) t q (m + 1) X Y h
        simp only [steps, step, alt, cons_zero, hd, tail_cons]
        simp only [alt, Bool.not_not] at this
        rw [this, after, show m + 1 + n = m + (n + 1) by omega]; rfl
      · cases h
    · cases h

/-- To the left; the head stands on `v`, `n` more alternating cells lie to its left. -/
theorem crossL : ∀ (n : Nat) (v : Bool) (s q : Q) (m : Nat) (X Y : Tape), flipL δ n s v = some q →
    steps δ n ⟨alt (!v) n X, cons v (alt v m Y), s⟩ = some ⟨X, cons (after v n) (alt (after v n) (m + n) Y), q⟩ := by
  intro n
  induction n with
  | zero => intro v s q m X Y h; cases h; rfl
  | succ n ih =>
    intro v s q m X Y h
    simp only [flipL] at h
    split at h
    · next w t hd =>
      split at h
      · next hw =>
        subst hw
        have := ih (!v) t q (m + 1) X Y h
        simp only [steps, step, alt, cons_zero, hd, tail_cons]
        simp only [alt, Bool.not_not] at this ⊢
        rw [this, after, show m + 1 + n = m + (n + 1) by omega]; rfl
      · cases h
    · cases h

theorem alt_add : ∀ (a : Nat) (v : Bool) (b : Nat) (T : Tape), alt v (a + b) T = alt v a (alt (after v a) b T) := by
  intro a
  induction a with
  | zero => intro v b T; rw [Nat.zero_add]; rfl
  | succ a ih => intro v b T; rw [show a + 1 + b = (a + b) + 1 by omega]; simp only [alt, after, ih]

theorem after_add : ∀ (a b : Nat) (v : Bool), after v (a + b) = after (after v a) b := by
  intro a
  induction a with
  | zero => intro b v; rw [Nat.zero_add]; rfl
  | succ a ih => intro b v; rw [show a + 1 + b = (a + b) + 1 by omega]; simp only [after, ih]

theorem after_two_mul : ∀ (a : Nat) (v : Bool), after v (2 * a) = v := by
  intro a
  induction a with
  | zero => intro v; rfl
  | succ a ih => intro v; rw [show 2 * (a + 1) = 2 * a + 1 + 1 by omega]; simp [after, ih]

theorem flipR_add : ∀ (a b : Nat) (s : Q) (v : Bool), flipR δ (a + b) s v = (flipR δ a s v).bind fun q => flipR δ b q (after v a) := by
  intro a
  induction a with
  | zero => intro b s v; rw [Nat.zero_add]; rfl
  | succ a ih =>
    intro b s v
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [flipR]
    split
    · split
      · rw [ih]; rfl
      · rfl
    · rfl

theorem flipL_add : ∀ (a b : Nat) (s : Q) (v : Bool), flipL δ (a + b) s v = (flipL δ a s v).bind fun q => flipL δ b q (after v a) := by
  intro a
  induction a with
  | zero => intro b s v; rw [Nat.zero_add]; rfl
  | succ a ih =>
    intro b s v
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [flipL]
    split
    · split
      · rw [ih]; rfl
      · rfl
    · rfl

theorem flipR_mul {p : Nat} {s : Q} {v : Bool} (h : flipR δ (2 * p) s v = some s) : ∀ k, flipR δ (2 * p * k) s v = some s := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, flipR_add, ih, Nat.mul_assoc, after_two_mul]; exact h

theorem flipL_mul {p : Nat} {s : Q} {v : Bool} (h : flipL δ (2 * p) s v = some s) : ∀ k, flipL δ (2 * p * k) s v = some s := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, flipL_add, ih, Nat.mul_assoc, after_two_mul]; exact h

end

/-- The head crosses `k` periods (of `2 p` cells) of ground to the right at once. -/
theorem jumpR {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) {p : Nat} {s : Q} {v : Bool}
    (h : flipR δ (2 * p) s v = some s) (k m g : Nat) (ls rs : List (Nat × Nat)) :
    steps δ (2 * p * k) (Conf.cfg ⟨⟨v, m, ls⟩, ⟨v, 2 * p * k + g, rs⟩, s⟩)
      = some (Conf.cfg ⟨⟨v, m + 2 * p * k, ls⟩, ⟨v, g, rs⟩, s⟩) := by
  have hk := flipR_mul δ h k
  have e : ∀ x : Nat, after v (2 * p * k + x) = after v x := fun x => by
    rw [after_add, Nat.mul_assoc, after_two_mul]
  have := crossR δ (2 * p * k) v s s m (runs (after v m) ls) (alt v g (runs (after v g) rs)) hk
  simp only [Conf.cfg, Row.cells]
  rw [alt_add, e, Nat.add_comm m, e, Nat.mul_assoc, after_two_mul, ← Nat.mul_assoc, this, Nat.mul_assoc, after_two_mul,
    Nat.add_comm m]

/-- The same to the left; the head stands on `v`. -/
theorem jumpL {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) {p : Nat} {s : Q} {v : Bool}
    (h : flipL δ (2 * p) s v = some s) (k m g : Nat) (ls rs : List (Nat × Nat)) :
    steps δ (2 * p * k) ⟨(Row.mk (!v) (2 * p * k + m) ls).cells, cons v (Row.mk v g rs).cells, s⟩
      = some ⟨(Row.mk (!v) m ls).cells, cons v (Row.mk v (g + 2 * p * k) rs).cells, s⟩ := by
  have hk := flipL_mul δ h k
  have e : ∀ (w : Bool) (x : Nat), after w (2 * p * k + x) = after w x := fun w x => by
    rw [after_add, Nat.mul_assoc, after_two_mul]
  have := crossL δ (2 * p * k) v s s g (alt (!v) m (runs (after (!v) m) ls)) (runs (after v g) rs) hk
  simp only [Row.cells]
  rw [alt_add, e, Nat.add_comm g, e, Nat.mul_assoc, after_two_mul, ← Nat.mul_assoc, this, Nat.mul_assoc, after_two_mul,
    Nat.add_comm g]

section
variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

/-- The jumps a machine can make: `R s v = p` when `2 p` cells of ground starting with `v` bring state `s` back to `s`. -/
structure Rhythm where
  R : Q → Bool → Nat
  L : Q → Bool → Nat
  hR : ∀ s v, flipR δ (2 * R s v) s v = some s
  hL : ∀ s v, flipL δ (2 * L s v) s v = some s

variable {δ}

/-- The jumps of period 4 to the right and period 2 to the left, read off the table. -/
def auto (δ : Q → Bool → Option (Bool × Dir × Q)) [DecidableEq Q] : Rhythm δ where
  R := fun s v => if flipR δ 4 s v = some s then 2 else 0
  L := fun s v => if flipL δ 2 s v = some s then 1 else 0
  hR := fun s v => by split <;> simp_all [flipR]
  hL := fun s v => by split <;> simp_all [flipL]

/-- One move: a jump if there is ground for one, else one step.  Returns the number of steps with it. -/
def move (ρ : Rhythm δ) (x : Conf Q) : Option (Nat × Conf Q) :=
  let p := 2 * ρ.R x.s x.r.v
  if 0 < p ∧ p ≤ x.r.g ∧ x.l.v = x.r.v then
    let n := p * (x.r.g / p)
    some (n, ⟨⟨x.l.v, x.l.g + n, x.l.ps⟩, ⟨x.r.v, x.r.g % p, x.r.ps⟩, x.s⟩)
  else
    let v := (pop x.r).1
    let y := (pop x.r).2
    let q := 2 * ρ.L x.s v
    if 0 < q ∧ q ≤ x.l.g ∧ x.l.v = !v ∧ y.v = v then
      let n := q * (x.l.g / q)
      some (n, ⟨⟨x.l.v, x.l.g % q, x.l.ps⟩, push v ⟨y.v, y.g + n, y.ps⟩, x.s⟩)
    else (one δ x).map fun z => (1, z)

theorem move_sound (ρ : Rhythm δ) {x y : Conf Q} {n : Nat} (h : move ρ x = some (n, y)) :
    steps δ n x.cfg = some y.cfg := by
  simp only [move] at h
  split at h
  · next hc =>
    obtain ⟨_, _, hv⟩ := hc
    cases h
    obtain ⟨⟨lv, lg, ls⟩, ⟨rv, rg, rs⟩, s⟩ := x
    simp only at hv; subst hv
    have := jumpR δ (ρ.hR s lv) (rg / (2 * ρ.R s lv)) lg (rg % (2 * ρ.R s lv)) ls rs
    rwa [Nat.div_add_mod] at this
  · split at h
    · next hc =>
      obtain ⟨_, _, hv, hy⟩ := hc
      cases h
      obtain ⟨⟨lv, lg, ls⟩, r, s⟩ := x
      have hr := pop_cells r
      generalize pop r = z at *
      obtain ⟨v, ⟨yv, yg, ys⟩⟩ := z
      simp only at hv hy hr; subst hv; subst hy
      have := jumpL δ (ρ.hL s yv) (lg / (2 * ρ.L s yv)) (lg % (2 * ρ.L s yv)) yg ls ys
      rw [Nat.div_add_mod] at this
      simp only [Conf.cfg, push_cells, hr]
      exact this
    · cases hz : one δ x with
      | none => rw [hz] at h; cases h
      | some z =>
        rw [hz] at h; cases h
        have := one_sound δ x
        rw [hz] at this
        simp [steps, ← this]

/-- `fuel` moves from `x`, counting steps. Stops early only at a halt. -/
def go (ρ : Rhythm δ) : Nat → Nat → Conf Q → Option (Nat × Conf Q)
  | 0, n, x => some (n, x)
  | fuel + 1, n, x => match move ρ x with
    | none => none
    | some (k, y) => go ρ fuel (n + k) y

/-- **The program follows the machine**, with the exact number of steps. -/
theorem go_sound (ρ : Rhythm δ) : ∀ (fuel n : Nat) {x y : Conf Q} {m : Nat}, go ρ fuel n x = some (m, y) →
    ∃ k, m = n + k ∧ steps δ k x.cfg = some y.cfg := by
  intro fuel
  induction fuel with
  | zero => intro n x y m h; cases h; exact ⟨0, rfl, rfl⟩
  | succ f ih =>
    intro n x y m h
    simp only [go] at h
    split at h
    · cases h
    · next k z hz =>
      obtain ⟨j, e, hj⟩ := ih (n + k) h
      exact ⟨k + j, by omega, steps_seq δ (move_sound ρ hz) hj⟩

/-- The blank tape. -/
def start (q : Q) : Conf Q := ⟨⟨false, 0, []⟩, ⟨false, 0, []⟩, q⟩

/-- Runs from `x` until `N` steps are made, at most `fuel` moves; `false` if the machine halts or the fuel runs out. -/
def makes (ρ : Rhythm δ) (N : Nat) : Nat → Nat → Conf Q → Bool
  | 0, _, _ => false
  | fuel + 1, n, x => if N ≤ n then true else match move ρ x with
    | none => false
    | some (k, y) => makes ρ N fuel (n + k) y

theorem makes_sound (ρ : Rhythm δ) {N : Nat} : ∀ (fuel n : Nat) {x : Conf Q}, makes ρ N fuel n x = true →
    ∃ c, steps δ (N - n) x.cfg = some c := by
  intro fuel
  induction fuel with
  | zero => intro n x h; cases h
  | succ f ih =>
    intro n x h
    simp only [makes] at h
    split at h
    · next hn => rw [show N - n = 0 by omega]; exact ⟨_, rfl⟩
    · split at h
      · cases h
      · next k z hz =>
        obtain ⟨c, hc⟩ := ih (n + k) h
        have h1 := steps_seq δ (move_sound ρ hz) hc
        rw [show k + (N - (n + k)) = (N - n) + (k - (N - n)) by omega] at h1
        exact steps_le δ h1

/-- No halt in the first `N` steps from blank tape. -/
theorem runs_of_makes (ρ : Rhythm δ) {q : Q} {fuel N : Nat} (h : makes ρ N fuel 0 (start q) = true) :
    ∃ c, steps δ N (blankCfg q) = some c := makes_sound ρ fuel 0 h

end

end Ground
