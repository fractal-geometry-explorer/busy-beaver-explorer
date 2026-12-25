import Machine
import Macro

/-!
# 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---: one cycle as a map, the mod 4 rule

A cycle starts at `start K P = P 0^K 1 E>0` with blank tape to the right.  The fill sweeps of `Macro.lean` leave `r`
zeros of the gap, and then the head works in the left part with the pairs `(10)^a 1` to its right.

`Sym` is that situation with the left part and the few cells next to the head written out and the pairs only counted.
`sstep` is one step of it.  When the head comes to the pairs, only three things can happen, whatever their number:
* in state D it runs over them, turning them into `0^(2a)`, and the next cycle starts (`conv`): `done`;
* in state C it runs over them and comes back, with one pair more (`turn`);
* in the other states it is only given one pair, written out (`stuck` if there is none).

So the symbolic run is the machine's run (`sstep_run`, `sstep_halt`, `srun_done_steps`), and it is the same run for
every larger number of pairs (`srun_add`).  That gives `lift`, and with it the rule for every left word, `mod_four`.
`map5` is the rule for one word, for every `K ≥ 4`.  `cycles` applies the rule again and again;
`reach15` follows the run from blank tape to cycle 15 with it.  Kernel only.
-/

namespace H70977

open TM

/-- `P 0^K 1 E>0`, blank to the right (`P` listed nearest cell first). -/
def start (K : Nat) (P : List Bool) : Config := ⟨cons true (rep K [false] (app P blank)), blank, .E⟩

/-- `l q> f (10)^a 1`, blank to the right. -/
structure Sym where
  l : List Bool
  f : List Bool
  a : Nat
  q : St
  deriving DecidableEq

def Sym.cfg (s : Sym) : Config :=
  ⟨app s.l blank, app s.f (rep s.a [true, false] (cons true blank)), s.q⟩

/-- What a symbolic step gives. -/
inductive Out where
  | run (s : Sym)
  | done (l : List Bool) (a : Nat)
  | halt
  | stuck
  deriving DecidableEq

/-- One step of the machine reading `x`, with `f` to the right of it. -/
def tick (l : List Bool) (x : Bool) (f : List Bool) (a : Nat) (q : St) : Out :=
  match trans q x with
  | none => .halt
  | some (w, .R, q') => .run ⟨w :: l, f, a, q'⟩
  | some (w, .L, q') => .run ⟨l.tail, l.headD false :: w :: f, a, q'⟩

/-- One symbolic step. -/
def sstep (s : Sym) : Out :=
  match s.f with
  | x :: f => tick s.l x f s.a s.q
  | [] =>
    match s.q with
    | .D => .done s.l s.a
    | .C => .run ⟨false :: s.l, [true], s.a + 1, .A⟩
    | q =>
      match s.a with
      | 0 => .stuck
      | a + 1 => tick s.l true [false] a q

/-- `n` symbolic steps. -/
def srun : Nat → Out → Out
  | 0, o => o
  | n + 1, .run s => srun n (sstep s)
  | _ + 1, o => o

/-! ### The symbolic step is exact -/

theorem app_headD (l : List Bool) : app l blank = cons (l.headD false) (app l.tail blank) := by
  cases l with
  | nil => exact cons_false_blank.symm
  | cons => rfl

theorem tick_sound (l : List Bool) (x : Bool) (f : List Bool) (a : Nat) (q : St) :
    match tick l x f a q with
    | .run s => steps 1 (Sym.cfg ⟨l, x :: f, a, q⟩) = some s.cfg
    | .halt => step (Sym.cfg ⟨l, x :: f, a, q⟩) = none
    | _ => False := by
  have e := app_headD l
  cases q <;> cases x <;>
    first
      | rfl
      | (show steps 1 ⟨app l blank, _, _⟩ = _
         rw [e]; rfl)

/-- State D turns all pairs into zeros and starts the next cycle. -/
theorem conv (l : List Bool) (a : Nat) :
    steps (a * 2 + 3) (Sym.cfg ⟨l, [], a, .D⟩) = some (start (2 * a + 2) l) := by
  have c : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .D⟩ = some ⟨app [] (app [false, false] L), R, .D⟩ :=
    fun _ _ => rfl
  have h1 := cross_r trans c a (app l blank) (cons true blank)
  have h2 : steps 3 ⟨app [] (rep a [false, false] (app l blank)), cons true blank, .D⟩ =
      some ⟨cons true (rep 2 [false] (rep a [false, false] (app l blank))), blank, .E⟩ := rfl
  have e : ∀ a : Nat, rep a [false, false] (app l blank) = rep (2 * a) [false] (app l blank) := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih => rw [rep_succ, ih, show 2 * (a + 1) = (2 * a + 1) + 1 by omega]; rfl
  have h := steps_seq trans h1 h2
  rw [e, ← rep_add, show 2 + 2 * a = 2 * a + 2 by omega] at h
  exact h

/-- The left pass over the pairs from the right end. -/
theorem back (l : Tape) (a : Nat) :
    steps (1 + a * 2) ⟨cons true (rep a [false, true] l), blank, .E⟩ =
      some ⟨l, cons true (rep a [true, false] (cons true blank)), .A⟩ := by
  have h0 : steps 1 ⟨cons true (rep a [false, true] l), blank, .E⟩ =
      some ⟨rep a [false, true] l, app [true] (cons true blank), .A⟩ := rfl
  have c : ∀ L R : Tape, steps 2 ⟨app [false, true] L, app [true] R, .A⟩ =
      some ⟨L, app [true] (app [true, false] R), .A⟩ := fun _ _ => rfl
  exact steps_seq trans h0 (cross_l trans c a l (cons true blank))

/-- State C runs to the right end and comes back, with one pair more. -/
theorem turn (l : List Bool) (a : Nat) :
    steps (a * 2 + 4 + (1 + (a + 1) * 2)) (Sym.cfg ⟨l, [], a, .C⟩) =
      some (Sym.cfg ⟨false :: l, [true], a + 1, .A⟩) := by
  have c : ∀ L R : Tape, steps 2 ⟨app [] L, app [true, false] R, .C⟩ = some ⟨app [] (app [true, false] L), R, .C⟩ :=
    fun _ _ => rfl
  have h1 := cross_r trans c a (app l blank) (cons true blank)
  have h2 : steps 4 ⟨app [] (rep a [true, false] (app l blank)), cons true blank, .C⟩ =
      some ⟨cons true (cons false (app [true, false] (rep a [true, false] (app l blank)))), blank, .E⟩ := rfl
  have e : cons false (app [true, false] (rep a [true, false] (app l blank))) =
      rep (a + 1) [false, true] (cons false (app l blank)) := by
    have := rep_rotate (a + 1) [false] [true, false] [false, true] rfl (app l blank)
    exact this
  rw [e] at h2
  exact steps_seq trans (steps_seq trans h1 h2) (back (cons false (app l blank)) (a + 1))

theorem sstep_run {s s' : Sym} (h : sstep s = .run s') : ∃ n, 1 ≤ n ∧ steps n s.cfg = some s'.cfg := by
  obtain ⟨l, f, a, q⟩ := s
  cases f with
  | cons x f =>
    have t := tick_sound l x f a q
    rw [show tick l x f a q = .run s' from h] at t
    exact ⟨1, Nat.le_refl _, t⟩
  | nil =>
    have key : ∀ (a : Nat) (q : St), tick l true [false] a q = .run s' →
        steps 1 (Sym.cfg ⟨l, [], a + 1, q⟩) = some s'.cfg := by
      intro a q h
      have t := tick_sound l true [false] a q
      rw [h] at t
      exact t
    cases q with
    | D => cases h
    | C => cases h; exact ⟨_, by omega, turn l a⟩
    | _ => cases a with
      | zero => cases h
      | succ a => exact ⟨1, Nat.le_refl _, by
          first | exact key a .A h | exact key a .B h | exact key a .E h | exact key a .F h⟩

theorem sstep_halt {s : Sym} (h : sstep s = .halt) : step s.cfg = none := by
  obtain ⟨l, f, a, q⟩ := s
  cases f with
  | cons x f =>
    have t := tick_sound l x f a q
    rw [show tick l x f a q = .halt from h] at t
    exact t
  | nil =>
    cases q with
    | D => cases h
    | C => cases h
    | _ => cases a with
      | zero => cases h
      | succ a =>
        first
          | (cases h; done)
          | rfl

theorem sstep_done {s : Sym} {l : List Bool} {a : Nat} (h : sstep s = .done l a) :
    s = ⟨l, [], a, .D⟩ := by
  obtain ⟨l0, f, a0, q⟩ := s
  cases f with
  | cons x f => cases q <;> cases x <;> cases h
  | nil =>
    cases q with
    | D => cases h; rfl
    | C => cases h
    | _ => cases a0 <;> cases h

/-! ### More pairs change nothing else -/

def Sym.add (s : Sym) (j : Nat) : Sym := ⟨s.l, s.f, s.a + j, s.q⟩

def Out.add : Out → Nat → Out
  | .run s, j => .run (s.add j)
  | .done l a, j => .done l (a + j)
  | .halt, _ => .halt
  | .stuck, _ => .stuck

theorem tick_add (l : List Bool) (x : Bool) (f : List Bool) (a j : Nat) (q : St) :
    tick l x f (a + j) q = (tick l x f a q).add j := by
  cases q <;> cases x <;> rfl

theorem sstep_add (s : Sym) (j : Nat) (h : sstep s ≠ .stuck) : sstep (s.add j) = (sstep s).add j := by
  obtain ⟨l, f, a, q⟩ := s
  cases f with
  | cons x f => exact tick_add l x f a j q
  | nil =>
    have key : ∀ (a : Nat) (q : St), tick l true [false] (a + j) q = (tick l true [false] a q).add j :=
      fun a q => tick_add l true [false] a j q
    cases q with
    | D => rfl
    | C =>
      show Out.run ⟨_, _, a + j + 1, _⟩ = Out.run ⟨_, _, a + 1 + j, _⟩
      rw [show a + j + 1 = a + 1 + j by omega]; rfl
    | _ => cases a with
      | zero => exact absurd rfl h
      | succ a =>
        rw [show Sym.add ⟨l, [], a + 1, _⟩ j = ⟨l, [], a + j + 1, _⟩ by
          show Sym.mk _ _ (a + 1 + j) _ = _
          rw [show a + 1 + j = a + j + 1 by omega]]
        first | exact key a .A | exact key a .B | exact key a .E | exact key a .F

theorem srun_stuck (n : Nat) : srun n .stuck = .stuck := by cases n <;> rfl
theorem srun_halt (n : Nat) : srun n .halt = .halt := by cases n <;> rfl
theorem srun_done (n : Nat) (l : List Bool) (a : Nat) : srun n (.done l a) = .done l a := by cases n <;> rfl

/-- The symbolic run with `j` more pairs is the same run with `j` more pairs. -/
theorem srun_add (n : Nat) (o : Out) (j : Nat) (h : srun n o ≠ .stuck) : srun n (o.add j) = (srun n o).add j := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    cases o with
    | run s =>
      show srun n (sstep (s.add j)) = _
      have hs : sstep s ≠ .stuck := by
        intro e
        apply h
        show srun n (sstep s) = _
        rw [e, srun_stuck]
      rw [sstep_add s j hs]
      exact ih _ h
    | _ => rfl

theorem sstep_a {s s' : Sym} (h : sstep s = .run s') : s.a ≤ s'.a + 1 := by
  obtain ⟨l, f, a, q⟩ := s
  have key : ∀ (x : Bool) (f : List Bool) (a : Nat) (q : St), tick l x f a q = .run s' → s'.a = a := by
    intro x f a q h
    cases q <;> cases x <;> cases h <;> rfl
  cases f with
  | cons x f => have := key x f a q h; show a ≤ _; omega
  | nil =>
    cases q with
    | D => cases h
    | C => cases h; show a ≤ a + 1 + 1; omega
    | _ => cases a with
      | zero => cases h
      | succ a =>
        have : s'.a = a := by
          first
          | exact key true [false] a .A h
          | exact key true [false] a .B h
          | exact key true [false] a .E h
          | exact key true [false] a .F h
        show a + 1 ≤ _; omega

theorem sstep_stuck {s : Sym} (h : sstep s = .stuck) : s.a = 0 := by
  obtain ⟨l, f, a, q⟩ := s
  cases f with
  | cons x f => cases q <;> cases x <;> cases h
  | nil =>
    cases q with
    | D => cases h
    | C => cases h
    | _ => cases a with
      | zero => rfl
      | succ a => cases h

/-- `n` steps use at most `n` pairs. -/
theorem srun_enough (n : Nat) (s : Sym) (h : n ≤ s.a) : srun n (.run s) ≠ .stuck := by
  induction n generalizing s with
  | zero => intro e; cases e
  | succ n ih =>
    show srun n (sstep s) ≠ _
    cases e : sstep s with
    | run s' => exact ih s' (by have := sstep_a e; omega)
    | done l a => rw [srun_done]; intro e; cases e
    | halt => rw [srun_halt]; intro e; cases e
    | stuck => have := sstep_stuck e; omega

/-! ### What the symbolic run says about the machine -/

theorem srun_run {n : Nat} {s s' : Sym} (h : srun n (.run s) = .run s') :
    ∃ m, n ≤ m ∧ steps m s.cfg = some s'.cfg := by
  induction n generalizing s with
  | zero => cases h; exact ⟨0, Nat.le_refl _, rfl⟩
  | succ n ih =>
    change srun n (sstep s) = _ at h
    cases e : sstep s with
    | run t =>
      rw [e] at h
      obtain ⟨m, hm, h1⟩ := ih h
      obtain ⟨k, hk, h0⟩ := sstep_run e
      exact ⟨k + m, by omega, steps_seq trans h0 h1⟩
    | done l a => rw [e, srun_done] at h; cases h
    | halt => rw [e, srun_halt] at h; cases h
    | stuck => rw [e, srun_stuck] at h; cases h

theorem srun_done_steps {n : Nat} {s : Sym} {l : List Bool} {a : Nat} (h : srun n (.run s) = .done l a) :
    ∃ m, steps m s.cfg = some (start (2 * a + 2) l) := by
  induction n generalizing s with
  | zero => cases h
  | succ n ih =>
    change srun n (sstep s) = _ at h
    cases e : sstep s with
    | run t =>
      rw [e] at h
      obtain ⟨m, h1⟩ := ih h
      obtain ⟨k, _, h0⟩ := sstep_run e
      exact ⟨k + m, steps_seq trans h0 h1⟩
    | done l' a' =>
      rw [e, srun_done] at h
      cases h
      rw [sstep_done e]
      exact ⟨a * 2 + 3, conv l a⟩
    | halt => rw [e, srun_halt] at h; cases h
    | stuck => rw [e, srun_stuck] at h; cases h

theorem srun_halt_halts {n : Nat} {s : Sym} (h : srun n (.run s) = .halt) : Halts trans s.cfg := by
  induction n generalizing s with
  | zero => cases h
  | succ n ih =>
    change srun n (sstep s) = _ at h
    cases e : sstep s with
    | run t =>
      rw [e] at h
      obtain ⟨m, c, h1, h2⟩ := ih h
      obtain ⟨k, _, h0⟩ := sstep_run e
      exact ⟨k + m, c, steps_seq trans h0 h1, h2⟩
    | done l' a' => rw [e, srun_done] at h; cases h
    | halt => exact ⟨0, _, rfl, sstep_halt e⟩
    | stuck => rw [e, srun_stuck] at h; cases h

/-! ### From the cycle start to the symbolic run -/

/-- The left word after the fills: `P 0^r 1 0 1 1 1 0`, nearest cell first. -/
def left (r : Nat) (P : List Bool) : List Bool :=
  false :: true :: true :: true :: false :: true :: (List.replicate r false ++ P)

/-- The symbolic run of a cycle whose gap leaves `r` zeros, with `a` pairs. -/
def enter (r : Nat) (P : List Bool) (a : Nat) : Sym := ⟨left r P, [true], a, .A⟩

theorem app_replicate (r : Nat) (P : List Bool) (T : Tape) :
    app (List.replicate r false ++ P) T = rep r [false] (app P T) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    show app (false :: (List.replicate r false ++ P)) T = cons false (rep r [false] (app P T))
    rw [← ih]; rfl

theorem open_gap (K : Nat) (L : Tape) :
    steps 30 ⟨cons true (rep (K + 4) [false] L), blank, .E⟩ = some (fcfg K 2 L) := rfl

/-- `j` fill sweeps take at least `8 j^2` steps. -/
theorem fcost_ge (j m : Nat) : 8 * (j * j) + 4 * (m * j) ≤ fcost j m := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    have h := ih (m + 4)
    rw [Nat.add_mul] at h
    show 8 * ((j + 1) * (j + 1)) + 4 * (m * (j + 1)) ≤ 4 * m + 40 + fcost j (m + 4)
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

/-- The gap `0^(4 j + r + 4)` is filled down to `0^r`. -/
theorem start_enter (r j : Nat) (P : List Bool) :
    ∃ m, 8 * (j * j) ≤ m ∧ steps m (start (r + 4 + 4 * j) P) = some (enter r P (2 + 4 * j)).cfg := by
  have h1 := open_gap (r + 4 * j) (app P blank)
  rw [show r + 4 * j + 4 = r + 4 + 4 * j by omega] at h1
  have h2 := fills j r 2 (app P blank)
  have h3 := back (app (left r P) blank) (2 + 4 * j)
  have e : fcfg r (2 + 4 * j) (app P blank) =
      ⟨cons true (rep (2 + 4 * j) [false, true] (app (left r P) blank)), blank, .E⟩ := by
    show _ = Cfg.mk (cons true (rep (2 + 4 * j) [false, true] (cons false (cons true (cons true (cons true
      (cons false (cons true (app (List.replicate r false ++ P) blank)))))))) ) _ _
    rw [app_replicate]; rfl
  rw [e] at h2
  have h4 := fcost_ge j 2
  exact ⟨30 + (fcost j 2 + (1 + (2 + 4 * j) * 2)), by omega, steps_seq trans h1 (steps_seq trans h2 h3)⟩

/-! ### The mod 4 rule -/

/-- **Lifting.**  If the symbolic run of a cycle with gap `K0 = r + 4 + 4 j0` ends, then every gap `K0 + 4 j`
gives the same new left word, and the new gap grows by `8 j`: `K' = 2 K + c`. -/
theorem lift {r j0 n : Nat} {P P' : List Bool} {a : Nat}
    (h : srun n (.run (enter r P (2 + 4 * j0))) = .done P' a) (j : Nat) :
    ∃ m, 8 * ((j0 + j) * (j0 + j)) ≤ m ∧
      steps m (start (r + 4 + 4 * j0 + 4 * j) P) = some (start (2 * a + 2 + 8 * j) P') := by
  have h1 := srun_add n (.run (enter r P (2 + 4 * j0))) (4 * j) (by rw [h]; intro e; cases e)
  rw [h] at h1
  have h2 : srun n (.run (enter r P (2 + 4 * (j0 + j)))) = .done P' (a + 4 * j) := by
    rw [show 2 + 4 * (j0 + j) = 2 + 4 * j0 + 4 * j by omega]; exact h1
  obtain ⟨m1, hm, e1⟩ := start_enter r (j0 + j) P
  obtain ⟨m2, e2⟩ := srun_done_steps h2
  rw [show r + 4 + 4 * (j0 + j) = r + 4 + 4 * j0 + 4 * j by omega] at e1
  rw [show 2 * (a + 4 * j) + 2 = 2 * a + 2 + 8 * j by omega] at e2
  exact ⟨m1 + m2, by omega, steps_seq trans e1 e2⟩

/-- **The mod 4 rule**, for every finite left word `P` and every remainder.  One of three things holds:
* there are `K0 ≡ r`, `K1` and `P'` such that for every `j` the start `P 0^(K0 + 4 j) 1 E>0` reaches the start
  `P' 0^(K1 + 8 j) 1 E>0`: the new word depends only on `P` and `K mod 4`, and `K' = 2 K + (K1 - 2 K0)`;
* the machine halts from `P 0^(K0 + 4 j) 1 E>0` for every `j`;
* the cycle never ends in the limit of long gaps: for every `N`, no gap of this remainder with at least `N` fours
  has finished the cycle, or halted, within `N` symbolic steps, and so not within `N` machine steps. -/
theorem mod_four (P : List Bool) (r : Nat) :
    (∃ i0 K1 P', ∀ j, ∃ m, 8 * (j * j) ≤ m ∧
      steps m (start (r + 4 + 4 * i0 + 4 * j) P) = some (start (K1 + 8 * j) P')) ∨
    (∃ i0, ∀ j, Halts trans (start (r + 4 + 4 * i0 + 4 * j) P)) ∨
    (∀ N i, N ≤ i → ∃ s m, srun N (.run (enter r P (2 + 4 * i))) = .run s ∧ N ≤ m ∧
      steps m (start (r + 4 + 4 * i) P) = some s.cfg) := by
  by_cases hd : ∃ n P' a, srun n (.run (enter r P (2 + 4 * n))) = .done P' a
  · obtain ⟨n, P', a, h⟩ := hd
    refine .inl ⟨n, 2 * a + 2, P', fun j => ?_⟩
    obtain ⟨m, hm, e⟩ := lift h j
    exact ⟨m, Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.mul_le_mul (by omega) (by omega))) hm, e⟩
  by_cases hh : ∃ n, srun n (.run (enter r P (2 + 4 * n))) = .halt
  · obtain ⟨n, h⟩ := hh
    refine .inr (.inl ⟨n, fun j => ?_⟩)
    have h1 := srun_add n (.run (enter r P (2 + 4 * n))) (4 * j) (by rw [h]; intro e; cases e)
    rw [h] at h1
    have h2 : srun n (.run (enter r P (2 + 4 * (n + j)))) = .halt := by
      rw [show 2 + 4 * (n + j) = 2 + 4 * n + 4 * j by omega]; exact h1
    obtain ⟨m1, _, e1⟩ := start_enter r (n + j) P
    obtain ⟨m2, c, e2, e3⟩ := srun_halt_halts h2
    rw [show r + 4 + 4 * (n + j) = r + 4 + 4 * n + 4 * j by omega] at e1
    exact ⟨m1 + m2, c, steps_seq trans e1 e2, e3⟩
  · refine .inr (.inr fun N i hi => ?_)
    have ne := srun_enough N (enter r P (2 + 4 * N)) (by show N ≤ 2 + 4 * N; omega)
    have ha := srun_add N (.run (enter r P (2 + 4 * N))) (4 * (i - N)) ne
    have e : Out.add (.run (enter r P (2 + 4 * N))) (4 * (i - N)) = .run (enter r P (2 + 4 * i)) := by
      show Out.run ⟨_, _, 2 + 4 * N + 4 * (i - N), _⟩ = _
      rw [show 2 + 4 * N + 4 * (i - N) = 2 + 4 * i by omega]; rfl
    rw [e] at ha
    cases hs : srun N (.run (enter r P (2 + 4 * N))) with
    | run s =>
      rw [hs] at ha
      obtain ⟨m1, _, e1⟩ := start_enter r i P
      obtain ⟨m2, hm, e2⟩ := srun_run ha
      exact ⟨_, m1 + m2, ha, by omega, steps_seq trans e1 e2⟩
    | done P' a => exact absurd ⟨N, P', a, hs⟩ hd
    | halt => exact absurd ⟨N, hs⟩ hh
    | stuck => exact absurd hs ne

/-! ### Following many cycles -/

theorem start_zero (K : Nat) (P : List Bool) : start K (false :: P) = start (K + 1) P := by
  show Cfg.mk (cons true (rep K [false] (app [false] (app P blank)))) _ _ = _
  rw [rep_app_comm]; rfl

/-- Move the zeros at the near end of the word into the gap. -/
def norm : Nat → List Bool → Nat × List Bool
  | K, false :: P => norm (K + 1) P
  | K, P => (K, P)

theorem norm_add (K j : Nat) (P : List Bool) : norm (K + j) P = ((norm K P).1 + j, (norm K P).2) := by
  induction P generalizing K with
  | nil => rfl
  | cons b P ih =>
    cases b with
    | false =>
      show norm (K + j + 1) P = _
      rw [show K + j + 1 = K + 1 + j by omega]; exact ih (K + 1)
    | true => rfl

theorem norm_start (K : Nat) (P : List Bool) : start (norm K P).1 (norm K P).2 = start K P := by
  induction P generalizing K with
  | nil => rfl
  | cons b P ih =>
    cases b with
    | false => rw [start_zero]; exact ih (K + 1)
    | true => rfl

/-- A word written from left to right, as the list with the nearest cell first. -/
def word (w : String) : List Bool := (w.toList.map (· == '1')).reverse

/-- `n` cycles from `P 0^K 1 E>0`, each with at most `fuel` symbolic steps; `N` counts machine steps (from below). -/
def cycles (fuel : Nat) : Nat → Nat → List Bool → Nat → Option (Nat × List Bool × Nat)
  | 0, K, P, N => some (K, P, N)
  | n + 1, K, P, N =>
    match K with
    | k + 4 =>
      match srun fuel (.run (enter (k % 4) P (2 + 4 * (k / 4)))) with
      | .done P' a => cycles fuel n (norm (2 * a + 2) P').1 (norm (2 * a + 2) P').2 (N + 8 * (k / 4 * (k / 4)))
      | _ => none
    | _ => none

theorem cycles_steps {fuel n K K' N N' M : Nat} {P P' : List Bool} {c : Config}
    (h : cycles fuel n K P N = some (K', P', N')) (hN : N ≤ M) (hc : steps M c = some (start K P)) :
    ∃ m, N' ≤ m ∧ steps m c = some (start K' P') := by
  induction n generalizing K P N M with
  | zero => cases h; exact ⟨M, hN, hc⟩
  | succ n ih =>
    unfold cycles at h
    split at h
    · rename_i k
      split at h
      · rename_i Q a e
        obtain ⟨m, hm, h1⟩ := lift e 0
        rw [show k % 4 + 4 + 4 * (k / 4) + 4 * 0 = k + 4 by omega, Nat.mul_zero, Nat.add_zero, Nat.add_zero,
          ← norm_start (2 * a + 2) Q] at h1
        exact ih h (by rw [Nat.add_zero] at hm; omega) (steps_seq trans hc h1)
      · cases h
    · cases h

/-- The left word of cycle 5, nearest cell first. -/
def P5list : List Bool :=
  [true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, false,
   false, false, true, true, true, false, false, false, true, true, true, false, false, false, true, true]

/-- The start of cycle 5, step 3,194: `P 0^99 1 E>0`. -/
theorem reach5 : steps 3194 init = some (start 99 P5list) := by
  have h : fsteps 3194 (FCfg.blank .A) = some ⟨true :: (List.replicate 99 false ++ P5list), [], .E⟩ := by
    decide +kernel
  exact blank_reaches trans h

/-- The word of cycle 5 under the rule, for every gap of at least four zeros: `K' = 2K + 9`, `2K - 1`, `2K + 1` or
`2K - 1` for `K` = 0, 1, 2, 3 mod 4, each with its own new word (written here from left to right). -/
theorem map5 (j : Nat) :
    (∃ m, steps m (start (4 + 4 * j) P5list) = some (start (17 + 8 * j) (word "1100011100011100000111011100011100110111"))) ∧
    (∃ m, steps m (start (5 + 4 * j) P5list) = some (start (9 + 8 * j) (word "1100011100000111011100011101110111000111"))) ∧
    (∃ m, steps m (start (6 + 4 * j) P5list) = some (start (13 + 8 * j) (word "11000111000111000001110111000111000101"))) ∧
    (∃ m, steps m (start (7 + 4 * j) P5list) = some (start (13 + 8 * j) (word "11000111000001110111000111011101110111"))) := by
  have key : ∀ (r K' : Nat) (Q : List Bool),
      (match srun 1000 (.run (enter r P5list (2 + 4 * 0))) with
        | .done l a => norm (2 * a + 2) l == (K', Q)
        | _ => false) = true →
      ∃ m, steps m (start (r + 4 + 4 * j) P5list) = some (start (K' + 8 * j) Q) := by
    intro r K' Q h
    split at h
    · rename_i l a e
      obtain ⟨m, _, h1⟩ := lift e j
      rw [show r + 4 + 4 * 0 + 4 * j = r + 4 + 4 * j by omega] at h1
      refine ⟨m, h1.trans ?_⟩
      have h2 : norm (2 * a + 2) l = (K', Q) := by simpa using h
      have h3 := norm_start (2 * a + 2 + 8 * j) l
      rw [norm_add, h2] at h3
      rw [← h3]
    · cases h
  exact ⟨by simpa using key 0 17 _ (by decide +kernel), by simpa using key 1 9 _ (by decide +kernel),
    by simpa using key 2 13 _ (by decide +kernel), by simpa using key 3 13 _ (by decide +kernel)⟩

/-- The run from blank tape reaches the start of cycle 15, gap 97,687, by the rule alone (ten cycles, evaluated by
the kernel), after more than 1.59 * 10^9 steps. -/
theorem reach15 : ∃ m P, 1593133266 ≤ m ∧ P.length = 270 ∧ steps m init = some (start 97687 P) := by
  have h : ((cycles 1000000 10 99 P5list 3194).any
      fun x => x.1 == 97687 && x.2.1.length == 270 && x.2.2 == 1593133266) = true := by decide +kernel
  cases e : cycles 1000000 10 99 P5list 3194 with
  | none => rw [e] at h; cases h
  | some x =>
    obtain ⟨K, P, N⟩ := x
    rw [e] at h
    simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨m, hm, h4⟩ := cycles_steps e (Nat.le_refl _) reach5
    exact ⟨m, P, by omega, h2, by rw [← h1]; exact h4⟩

end H70977
