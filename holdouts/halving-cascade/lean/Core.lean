import TM

/-!
# One core in nine machines

Four states `b c a f` with the seven transitions

    b: 0 -> 1 R c    c: 0 -> (see below)   a: 0 -> 1 R b    f: 0 -> 1 L a
       1 -> 0 R b       1 -> 0 R a            1 -> 0 L f       1 -> 1 L f

sit inside nine holdouts (up to the names of the states and left/right).  When `c` reads a 0 all nine again do the same
if the next cell is a 1 (`c> 0 1` becomes `<f 1 1`), and all nine halt on `c> 0 0 1`.  They differ only on `c> 0 0 0`.
`IsCore` states this for a table `δ`; `follow` says that the machine then follows the core, and `halts_iff` that it halts
exactly when the core stops at `c> 0 0 1`, as long as it never meets `c> 0 0 0`.
-/

namespace Core

open TM

/-- The four states of the core. -/
inductive Role where
  | b | c | a | f
  deriving DecidableEq, Repr

/-- One move of the core; `none` when `c` reads `0 0`. -/
def next (x : Cfg Role) : Option (Cfg Role) :=
  match x.st, x.r 0 with
  | .b, false => some ⟨cons true x.l, tail x.r, .c⟩
  | .b, true => some ⟨cons false x.l, tail x.r, .b⟩
  | .c, true => some ⟨cons false x.l, tail x.r, .a⟩
  | .a, false => some ⟨cons true x.l, tail x.r, .b⟩
  | .a, true => some ⟨tail x.l, cons (x.l 0) (cons false (tail x.r)), .f⟩
  | .f, false => some ⟨tail x.l, cons (x.l 0) (cons true (tail x.r)), .a⟩
  | .f, true => some ⟨tail x.l, cons (x.l 0) (cons true (tail x.r)), .f⟩
  | .c, false =>
    match x.r 1 with
    | true => some ⟨tail x.l, cons (x.l 0) (cons true (tail x.r)), .f⟩
    | false => none

/-- `n` moves of the core. -/
def run : Nat → Cfg Role → Option (Cfg Role)
  | 0, x => some x
  | n + 1, x => match next x with
    | none => none
    | some y => run n y

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

/-- The table `δ` contains the core.  `e` names the core's states.  `f2` is the state the machine is in right after
`a` turned back (in eight of the nine machines it is `f` itself): it may take a detour when it reads a 0. -/
structure IsCore (e : Role → Q) (f2 : Q) : Prop where
  b0 : δ (e .b) false = some (true, .R, e .c)
  b1 : δ (e .b) true = some (false, .R, e .b)
  c1 : δ (e .c) true = some (false, .R, e .a)
  a0 : δ (e .a) false = some (true, .R, e .b)
  a1 : δ (e .a) true = some (false, .L, f2)
  f0 : δ (e .f) false = some (true, .L, e .a)
  f1 : δ (e .f) true = some (true, .L, e .f)
  g1 : δ f2 true = some (true, .L, e .f)
  g0 : ∃ n, 0 < n ∧ ∀ L R : Tape, steps δ n ⟨L, cons false (cons false R), f2⟩
        = some ⟨tail L, cons (L 0) (cons true (cons false R)), e .a⟩
  c01 : ∃ n, 0 < n ∧ ∀ L R : Tape, steps δ n ⟨L, cons false (cons true R), e .c⟩
        = some ⟨tail L, cons (L 0) (cons true (cons true R)), e .f⟩
  halt : ∃ n, ∀ L R : Tape, ∃ d, steps δ n ⟨L, cons false (cons false (cons true R)), e .c⟩ = some d ∧ step δ d = none

/-- The machine's configuration `d` stands for the core's configuration `x`. -/
def Rel (e : Role → Q) (f2 : Q) (x : Cfg Role) (d : Cfg Q) : Prop :=
  d.l = x.l ∧ d.r = x.r ∧ (d.st = e x.st ∨ (x.st = .f ∧ d.st = f2 ∧ x.r 1 = false))

theorem cons_tail {t : Tape} {v : Bool} (h : t 0 = v) : t = cons v (tail t) := by
  funext n; cases n with
  | zero => exact h
  | succ n => rfl

theorem step_R {q s : Q} {v w : Bool} {l r : Tape} (h : δ q v = some (w, .R, s)) (hv : r 0 = v) :
    steps δ 1 ⟨l, r, q⟩ = some ⟨cons w l, tail r, s⟩ := by
  simp [steps, step, hv, h]

theorem step_L {q s : Q} {v w : Bool} {l r : Tape} (h : δ q v = some (w, .L, s)) (hv : r 0 = v) :
    steps δ 1 ⟨l, r, q⟩ = some ⟨tail l, cons (l 0) (cons w (tail r)), s⟩ := by
  simp [steps, step, hv, h]

/-- The machine follows one move of the core. -/
theorem follow1 {e : Role → Q} {f2 : Q} (H : IsCore δ e f2) {x y : Cfg Role} {d : Cfg Q} (hr : Rel e f2 x d)
    (h : next x = some y) : ∃ n d', 0 < n ∧ steps δ n d = some d' ∧ Rel e f2 y d' := by
  obtain ⟨xl, xr, xs⟩ := x
  obtain ⟨dl, dr, ds⟩ := d
  obtain ⟨h1, h2, h3⟩ := hr
  simp only at h1 h2 h3
  subst h1; subst h2
  cases hv : dr 0 <;> cases xs <;> simp only [next, hv] at h
  · -- b 0
    have hs : ds = e .b := by rcases h3 with h3 | ⟨h3, _⟩; exact h3; cases h3
    subst hs; cases h
    exact ⟨1, _, Nat.one_pos, step_R δ H.b0 hv, rfl, rfl, Or.inl rfl⟩
  · -- c 0
    have hs : ds = e .c := by rcases h3 with h3 | ⟨h3, _⟩; exact h3; cases h3
    subst hs
    cases hw : dr 1 <;> simp only [hw] at h
    · cases h
    · cases h
      obtain ⟨n, hn, hg⟩ := H.c01
      have e1 : dr = cons false (cons true (tail (tail dr))) := by
        rw [← cons_tail (t := tail dr) hw]; exact cons_tail hv
      refine ⟨n, ⟨tail dl, cons (dl 0) (cons true (tail dr)), e .f⟩, hn, ?_, rfl, rfl, Or.inl rfl⟩
      have hh := hg dl (tail (tail dr))
      rw [← e1] at hh
      rw [hh, ← cons_tail (t := tail dr) hw]
  · -- a 0
    have hs : ds = e .a := by rcases h3 with h3 | ⟨h3, _⟩; exact h3; cases h3
    subst hs; cases h
    exact ⟨1, _, Nat.one_pos, step_R δ H.a0 hv, rfl, rfl, Or.inl rfl⟩
  · -- f 0
    cases h
    rcases h3 with hs | ⟨_, hs, hw⟩
    · subst hs
      exact ⟨1, _, Nat.one_pos, step_L δ H.f0 hv, rfl, rfl, Or.inl rfl⟩
    · subst hs
      obtain ⟨n, hn, hg⟩ := H.g0
      have e1 : dr = cons false (cons false (tail (tail dr))) := by
        rw [← cons_tail (t := tail dr) hw]; exact cons_tail hv
      refine ⟨n, ⟨tail dl, cons (dl 0) (cons true (tail dr)), e .a⟩, hn, ?_, rfl, rfl, Or.inl rfl⟩
      have hh := hg dl (tail (tail dr))
      rw [← e1] at hh
      rw [hh, ← cons_tail (t := tail dr) hw]
  · -- b 1
    have hs : ds = e .b := by rcases h3 with h3 | ⟨h3, _⟩; exact h3; cases h3
    subst hs; cases h
    exact ⟨1, _, Nat.one_pos, step_R δ H.b1 hv, rfl, rfl, Or.inl rfl⟩
  · -- c 1
    have hs : ds = e .c := by rcases h3 with h3 | ⟨h3, _⟩; exact h3; cases h3
    subst hs; cases h
    exact ⟨1, _, Nat.one_pos, step_R δ H.c1 hv, rfl, rfl, Or.inl rfl⟩
  · -- a 1
    have hs : ds = e .a := by rcases h3 with h3 | ⟨h3, _⟩; exact h3; cases h3
    subst hs; cases h
    exact ⟨1, _, Nat.one_pos, step_L δ H.a1 hv, rfl, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩
  · -- f 1
    cases h
    rcases h3 with hs | ⟨_, hs, _⟩
    · subst hs
      exact ⟨1, _, Nat.one_pos, step_L δ H.f1 hv, rfl, rfl, Or.inl rfl⟩
    · subst hs
      exact ⟨1, _, Nat.one_pos, step_L δ H.g1 hv, rfl, rfl, Or.inl rfl⟩

/-- **The machine follows the core**, any number of moves. -/
theorem follow {e : Role → Q} {f2 : Q} (H : IsCore δ e f2) : ∀ (k : Nat) {x y : Cfg Role} {d : Cfg Q},
    Rel e f2 x d → run k x = some y → ∃ n d', k ≤ n ∧ steps δ n d = some d' ∧ Rel e f2 y d' := by
  intro k
  induction k with
  | zero => intro x y d hr h; cases h; exact ⟨0, d, Nat.le_refl _, rfl, hr⟩
  | succ k ih =>
    intro x y d hr h
    simp only [run] at h
    cases hx : next x with
    | none => rw [hx] at h; cases h
    | some z =>
      rw [hx] at h
      obtain ⟨n, d1, hn, h1, r1⟩ := follow1 δ H hr hx
      obtain ⟨m, d2, hm, h2, r2⟩ := ih r1 h
      exact ⟨n + m, d2, by omega, steps_seq δ h1 h2, r2⟩

/-- The core stops only when `c` reads `0 0`. -/
theorem next_none {x : Cfg Role} (h : next x = none) : x.st = .c ∧ x.r 0 = false ∧ x.r 1 = false := by
  obtain ⟨l, r, s⟩ := x
  cases hv : r 0 <;> cases s <;> simp only [next, hv] at h <;> try cases h
  cases hw : r 1 <;> simp only [hw] at h
  · exact ⟨rfl, hv, hw⟩
  · cases h

/-- The core run from `x` never comes to `c> 0 0 0`. -/
def Clear (x : Cfg Role) : Prop := ∀ k y, run k x = some y → next y = none → y.r 2 = true

/-- The core run from `x` comes to `c> 0 0 1`. -/
def Hits (x : Cfg Role) : Prop := ∃ k y, run k x = some y ∧ next y = none ∧ y.r 2 = true

/-- If the core comes to `c> 0 0 1`, the machine halts. -/
theorem halts_of_hits {e : Role → Q} {f2 : Q} (H : IsCore δ e f2) {x : Cfg Role} {d : Cfg Q} (hr : Rel e f2 x d)
    (h : Hits x) : Halts δ d := by
  obtain ⟨k, y, h1, h2, h3⟩ := h
  obtain ⟨n, d', _, h4, h5⟩ := follow δ H k hr h1
  obtain ⟨e1, e2, e3⟩ := next_none h2
  obtain ⟨m, hm⟩ := H.halt
  obtain ⟨dl, dr, ds⟩ := d'
  obtain ⟨g1, g2, g3⟩ := h5
  simp only at g1 g2 g3
  subst g1
  have hs : ds = e .c := by
    rcases g3 with g3 | ⟨g3, _⟩
    · rw [g3, e1]
    · rw [e1] at g3; cases g3
  subst hs
  have er : dr = cons false (cons false (cons true (tail (tail (tail dr))))) := by
    rw [g2, ← cons_tail (t := tail (tail y.r)) h3, ← cons_tail (t := tail y.r) e3]; exact cons_tail e2
  obtain ⟨z, hz, hz2⟩ := hm y.l (tail (tail (tail dr)))
  rw [← er] at hz
  exact ⟨n + m, z, steps_seq δ h4 hz, hz2⟩

theorem run_add : ∀ (a b : Nat) {x y : Cfg Role}, run a x = some y → run (a + b) x = run b y := by
  intro a
  induction a with
  | zero => intro b x y h; cases h; rw [Nat.zero_add]
  | succ a ih =>
    intro b x y h
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e]
    simp only [run] at h ⊢
    cases hx : next x with
    | none => rw [hx] at h; cases h
    | some z => rw [hx] at h; exact ih b h

/-- **The machine halts exactly when the core comes to `c> 0 0 1`**, if the core never comes to `c> 0 0 0`. -/
theorem halts_iff {e : Role → Q} {f2 : Q} (H : IsCore δ e f2) {x : Cfg Role} {d : Cfg Q} (hr : Rel e f2 x d)
    (hc : Clear x) : Halts δ d ↔ Hits x := by
  constructor
  · intro hh
    apply Classical.byContradiction
    intro hn
    have all : ∀ k, ∃ y, run k x = some y := by
      intro k
      induction k with
      | zero => exact ⟨x, rfl⟩
      | succ k ih =>
        obtain ⟨y, hy⟩ := ih
        cases hx : next y with
        | none => exact absurd ⟨k, y, hy, hx, hc k y hy hx⟩ hn
        | some z => exact ⟨z, by rw [run_add k 1 hy]; simp only [run, hx]⟩
    refine not_halts_of_forall δ (fun n => ?_) hh
    obtain ⟨y, hy⟩ := all n
    obtain ⟨m, d', hm, h1, _⟩ := follow δ H n hr hy
    have : m = n + (m - n) := by omega
    rw [this] at h1
    exact steps_le δ h1
  · exact halts_of_hits δ H hr

/-- **Two machines with the core halt together** from the same tape, if the core never comes to `c> 0 0 0`. -/
theorem halt_together {Q' : Type} (δ' : Q' → Bool → Option (Bool × Dir × Q')) {e : Role → Q} {f2 : Q} {e' : Role → Q'}
    {f2' : Q'} (H : IsCore δ e f2) (H' : IsCore δ' e' f2') {x : Cfg Role} {d : Cfg Q} {d' : Cfg Q'}
    (hr : Rel e f2 x d) (hr' : Rel e' f2' x d') (hc : Clear x) : Halts δ d ↔ Halts δ' d' :=
  (halts_iff δ H hr hc).trans (halts_iff δ' H' hr' hc).symm

/-! ## Left and right exchanged -/

/-- The table with left and right exchanged. -/
def mir (δ : Q → Bool → Option (Bool × Dir × Q)) (q : Q) (v : Bool) : Option (Bool × Dir × Q) :=
  match δ q v with
  | none => none
  | some (w, .L, s) => some (w, .R, s)
  | some (w, .R, s) => some (w, .L, s)

/-- The configuration with left and right exchanged (the head stays on its cell). -/
def mirC (d : Cfg Q) : Cfg Q := ⟨tail d.r, cons (d.r 0) d.l, d.st⟩

theorem step_mir (d : Cfg Q) : step (mir δ) (mirC d) = (step δ d).map mirC := by
  obtain ⟨l, r, q⟩ := d
  show step (mir δ) ⟨tail r, cons (r 0) l, q⟩ = _
  cases h : δ q (r 0) with
  | none => simp [step, mir, h]
  | some t =>
    obtain ⟨w, dd, s⟩ := t
    cases dd
    · simp only [step, mir, h, cons_zero, Option.map, mirC, tail_cons]
      rw [cons_head_tail]
    · simp only [step, mir, h, cons_zero, Option.map, mirC, tail_cons]

theorem steps_mir : ∀ (n : Nat) (d : Cfg Q), steps (mir δ) n (mirC d) = (steps δ n d).map mirC := by
  intro n
  induction n with
  | zero => intro d; rfl
  | succ n ih =>
    intro d
    simp only [steps, step_mir]
    cases h : step δ d with
    | none => rfl
    | some z => exact ih z

theorem halts_mir {d : Cfg Q} (h : Halts δ d) : Halts (mir δ) (mirC d) := by
  obtain ⟨n, z, h1, h2⟩ := h
  exact ⟨n, mirC z, by rw [steps_mir, h1]; rfl, by rw [step_mir, h2]; rfl⟩

theorem mirC_blank (q : Q) : mirC (blankCfg q) = blankCfg q := by
  show (⟨tail blank, cons false blank, q⟩ : Cfg Q) = ⟨blank, blank, q⟩
  rw [cons_false_blank, tail_blank]

theorem mir_mir : mir (mir δ) = δ := by
  funext q v
  cases h : δ q v with
  | none => simp [mir, h]
  | some t => obtain ⟨w, dd, s⟩ := t; cases dd <;> simp [mir, h]

/-- From blank tape a machine halts exactly when its mirror image does. -/
theorem halts_blank_mir (q : Q) : Halts δ (blankCfg q) ↔ Halts (mir δ) (blankCfg q) := by
  constructor
  · intro h; have := halts_mir δ h; rwa [mirC_blank] at this
  · intro h; have := halts_mir (mir δ) h; rwa [mirC_blank, mir_mir] at this

end Core
