import TM.RSim
import TM.Insert

/-!
# A proved simulator for machines whose tape is an alternating background with irregular spots

This is `tools/c/meetrun.cpp` rebuilt so that every move is proved.  The tape is a list of *spots* (any short words) and
*gaps*, stretches `0101...` of a given length.  The head crosses a gap in a fixed rhythm, writing every cell changed or every
cell unchanged (`go`).  What happens at a spot depends only on the spot, the side, the state and a few cells of the gaps
around it, so each *meeting* (`Mt`) is run once on single cells, checked (`Mt.chk`) and remembered.

The lengths of the gaps are linear forms in two variables (`RS.Lin`), so a cycle of meetings can be run once for all lengths, and
then many cycles are done at once (`jump_ok`), with the rest of the tape as an unknown frame.

A configuration is written in the direction of travel: `beh` is what lies behind the head, `ahead` what lies ahead, both
from the head outwards.  Travel to the left is travel to the right of the mirrored machine (`flipT`).

Which meeting to prepare, how many cells of the gaps it needs and which cycles to try is unproved code (`TM.MeetFind`): a bad
choice can only make a check fail.
-/

namespace TM
namespace Meet

open RS (Lin)

/-! ## Alternating cells -/

/-- `n` alternating cells, the first one `b`, then the tape `T`. -/
def alt : Bool → Nat → Tape → Tape
  | _, 0, T => T
  | b, n + 1, T => cons b (alt (!b) n T)

/-- The same cells as a list. -/
def alts : Bool → Nat → List Bool
  | _, 0 => []
  | b, n + 1 => b :: alts (!b) n

/-- The cell after `n` alternating ones that begin with `b`. -/
def par (b : Bool) (n : Nat) : Bool := b ^^ (n % 2 == 1)

theorem app_alts : ∀ (b : Bool) (n : Nat) (T : Tape), app (alts b n) T = alt b n T
  | _, 0, _ => rfl
  | b, n + 1, T => by simp only [alts, app, alt, app_alts]

theorem par_zero (b : Bool) : par b 0 = b := by simp [par]

theorem par_succ (b : Bool) (n : Nat) : par b (n + 1) = !par b n := by
  unfold par
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [show (n + 1) % 2 = 1 by omega, h]; cases b <;> rfl
  · rw [show (n + 1) % 2 = 0 by omega, h]; cases b <;> rfl

theorem par_not (b : Bool) (n : Nat) : par (!b) n = !par b n := by
  unfold par; cases b <;> cases (n % 2 == 1) <;> rfl

theorem alt_add (b : Bool) (m n : Nat) (T : Tape) : alt b (m + n) T = alt b m (alt (par b m) n T) := by
  induction m generalizing b with
  | zero => simp [alt, par_zero]
  | succ m ih => rw [show m + 1 + n = (m + n) + 1 by omega, alt, alt, ih, par_succ, par_not]

theorem alt_snoc (c : Bool) (n : Nat) (T : Tape) : alt c n (cons (par c n) T) = alt c (n + 1) T := by
  rw [alt_add c n 1]; rfl

/-! ## Crossing a gap -/

variable {Q : Type}

section
variable (δ : Q → Bool → Option (Bool × Dir × Q))

/-- `n` steps to the right over alternating cells that begin with `b`, each written back changed (`f`) or unchanged. -/
def go (f : Bool) : Nat → Q → Bool → Option Q
  | 0, s, _ => some s
  | n + 1, s, b =>
    match δ s b with
    | some (w, .R, s') => if w = (b ^^ f) then go f n s' (!b) else none
    | _ => none

/-- The cell nearest to the head after `n` cells beginning with `b` were crossed. -/
def nearBit (b f : Bool) (n : Nat) : Bool := b ^^ f ^^ (n % 2 == 0)

theorem nearBit_succ (b f : Bool) (n : Nat) : nearBit (!b) f n = nearBit b f (n + 1) := by
  unfold nearBit
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [show (n + 1) % 2 = 1 by omega, h]; cases b <;> cases f <;> rfl
  · rw [show (n + 1) % 2 = 0 by omega, h]; cases b <;> cases f <;> rfl

theorem par_nearBit (b f : Bool) (n : Nat) : par (nearBit b f n) n = !(b ^^ f) := by
  unfold nearBit par
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> cases b <;> cases f <;> rfl

theorem go_steps (f : Bool) : ∀ (n : Nat) {s s' : Q} {b : Bool}, go δ f n s b = some s' → ∀ L Y : Tape,
    steps δ n ⟨L, alt b n Y, s⟩ = some ⟨alt (nearBit b f n) n L, Y, s'⟩
  | 0, s, s', b, h, L, Y => by simp only [go, Option.some.injEq] at h; subst h; rfl
  | n + 1, s, s', b, h, L, Y => by
    unfold go at h
    split at h
    · rename_i w s1 e
      split at h
      · rename_i hw
        have hs : step δ ⟨L, alt b (n + 1) Y, s⟩ = some ⟨cons w L, alt (!b) n Y, s1⟩ := by
          have : (alt b (n + 1) Y) 0 = b := rfl
          simp only [step, this, e]; rfl
        rw [steps_succ_of_step δ n hs, go_steps f n h, hw]
        have h1 : par (nearBit (!b) f n) n = (b ^^ f) := by rw [par_nearBit]; cases b <;> cases f <;> rfl
        rw [← h1, alt_snoc, nearBit_succ]
      · cases h
    · cases h

theorem go_add (f : Bool) : ∀ (m n : Nat) (s : Q) (b : Bool),
    go δ f (m + n) s b = (go δ f m s b).bind fun s' => go δ f n s' (par b m)
  | 0, n, s, b => by simp [go, par_zero]
  | m + 1, n, s, b => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [go]
    rcases δ s b with _ | ⟨w, d, s'⟩
    · rfl
    · cases d with
      | L => rfl
      | R =>
        by_cases h : w = (b ^^ f)
        · simp only [h, ite_true]; rw [go_add f m n]; simp only [par_succ, par_not]
        · simp only [h, ite_false]; rfl

theorem go_period {f : Bool} {P : Nat} {s : Q} {b : Bool} (h : go δ f P s b = some s) (hP : P % 2 = 0) (k r : Nat) :
    go δ f (k * P + r) s b = go δ f r s b := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.zero_add]
  | succ k ih =>
    rw [show (k + 1) * P + r = P + (k * P + r) by rw [Nat.succ_mul]; omega, go_add, h]
    simp only [Option.bind_some]
    rw [show par b P = b by unfold par; rw [hP]; cases b <;> rfl, ih]

end

/-! ## Both directions -/

section
variable (δ : Q → Bool → Option (Bool × Dir × Q))

/-- The mirrored table. -/
def flipT (q : Q) (b : Bool) : Option (Bool × Dir × Q) := (δ q b).map fun t => (t.1, t.2.1.flip, t.2.2)

theorem steps_flip [DecidableEq Q] (k : Nat) (c : Cfg Q) :
    steps (flipT δ) k (mirrorCfg id c) = (steps δ k c).map (mirrorCfg id) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    have h := step_mirrorCfg δ (flipT δ) id (fun _ _ => rfl) c
    cases hs : step δ c with
    | none => rw [hs] at h; simp only [steps, hs, h]; rfl
    | some c' => rw [hs] at h; simp only [steps, hs, h, Option.map_some]; exact ih c'

/-- The machine as seen in the direction of travel. -/
def mach (d : Bool) : Q → Bool → Option (Bool × Dir × Q) := if d then δ else flipT δ

/-- The configuration on the tape as it is. -/
def abs (d : Bool) (c : Cfg Q) : Cfg Q := if d then c else mirrorCfg id c

theorem flipT_flipT : flipT (flipT δ) = δ := by
  funext s b
  unfold flipT
  cases h : δ s b with
  | none => rfl
  | some t => obtain ⟨w, d, s'⟩ := t; cases d <;> rfl

theorem steps_abs [DecidableEq Q] (d : Bool) {n : Nat} {c e : Cfg Q} (h : steps (mach δ d) n c = some e) :
    steps δ n (abs d c) = some (abs d e) := by
  cases d with
  | true => exact h
  | false =>
    have := steps_flip (flipT δ) n c
    rw [flipT_flipT] at this
    simp only [abs, mach, Bool.false_eq_true, ite_false] at h ⊢
    rw [this, h]; rfl

/-- The head turns: what was behind it is ahead. -/
theorem abs_turn (d : Bool) (X R : Tape) (x : Bool) (s : Q) :
    abs d (⟨X, cons x R, s⟩ : Cfg Q) = abs (!d) ⟨R, cons x X, s⟩ := by
  cases d <;> rfl

end

/-! ## The tape as gaps and spots -/

/-- A gap and the spot after it: the first cell of the gap, its length, the spot. -/
structure Gap where
  b : Bool
  n : Lin
  w : List Bool
  h : UInt64  -- a hash of `w`, for the finder
  deriving DecidableEq, Inhabited

abbrev Side := List Gap

/-- The tape of a side, with the tape `X` after the last spot. -/
def den (v : Nat × Nat) (X : Tape) : Side → Tape
  | [] => X
  | g :: t => alt g.b (g.n.ev v) (app g.w (den v X t))

theorem den_append (v : Nat × Nat) (X : Tape) : ∀ (a b : Side), den v X (a ++ b) = den v (den v X b) a
  | [], _ => rfl
  | g :: a, b => by simp only [List.cons_append, den, den_append v X a b]

/-- The first `k` cells of the first gap taken off. -/
def red (k : Nat) : Side → Side
  | [] => []
  | g :: t => { g with b := par g.b k, n := ⟨g.n.a - k, g.n.b, g.n.c⟩ } :: t

/-- Cells of a gap, or blank cells beyond the last spot. -/
def ctx (b : Bool) (k : Nat) (edge : Bool) : List Bool := if edge then List.replicate k false else alts b k

/-- The first gap begins with `b` and has at least `k` cells; or there is none, at a blank end (`edge`). -/
def room (b : Bool) (k : Nat) (edge free : Bool) : Side → Bool
  | [] => edge && free
  | g :: _ => !edge && g.b == b && decide (k ≤ g.n.a)

theorem den_red {b : Bool} {k : Nat} {edge free : Bool} {S : Side} (h : room b k edge free S = true) (v : Nat × Nat)
    {X : Tape} (hX : free = true → X = blank) : den v X S = app (ctx b k edge) (den v X (red k S)) := by
  cases S with
  | nil =>
    simp only [room, Bool.and_eq_true] at h
    simp only [ctx, h.1, ite_true, den, red, hX h.2]
    exact RS.blank_eq_app_false k
  | cons g t =>
    simp only [room, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [ctx, h1, Bool.false_eq_true, ite_false, den, red, app_alts, h2]
    rw [← alt_add]
    congr 1
    simp only [Lin.ev]; omega

/-- What a meeting leaves on the tape: a gap `b0, k0`, then spots, each with a gap after it. -/
abbrev Items := List (List Bool × UInt64 × Bool × Nat)

def icells : Items → List Bool
  | [] => []
  | (w, _, b, k) :: t => w ++ (alts b k ++ icells t)

/-- The cell after the last gap. -/
def endBit (b : Bool) (k : Nat) : Items → Bool
  | [] => par b k
  | (_, _, b', k') :: t => endBit b' k' t

/-- The length of the last gap (`1` if there is no spot). -/
def endGap : Items → Nat
  | [] => 1
  | [(_, _, _, k)] => k
  | _ :: t => endGap t

/-- These cells in front of the side `S`, whose first gap goes on. -/
def build (b : Bool) (k : Nat) : Items → Side → Side
  | [], [] => []
  | [], g :: t => { g with b := b, n := ⟨g.n.a + k, g.n.b, g.n.c⟩ } :: t
  | (w, h, b', k') :: its, S => ⟨b, Lin.k k, w, h⟩ :: build b' k' its S

/-- The side `S` fits after these cells. -/
def fits (b : Bool) (k : Nat) (its : Items) : Side → Bool
  | [] => endGap its == 0
  | g :: _ => endBit b k its == g.b

theorem den_build (v : Nat × Nat) (X : Tape) : ∀ (its : Items) (b : Bool) (k : Nat) (S : Side), fits b k its S = true →
    den v X (build b k its S) = alt b k (app (icells its) (den v X S))
  | [], b, k, [], h => by simp [fits, endGap] at h
  | [], b, k, g :: t, h => by
    simp only [fits, endBit, beq_iff_eq] at h
    simp only [build, den, icells, app, ← h]
    rw [← alt_add]
    congr 1
    simp only [Lin.ev]; omega
  | [(w, _, b', k')], b, k, [], h => by
    simp only [fits, endGap, beq_iff_eq] at h
    subst h
    simp only [build, den, icells, alts, List.append_nil, RS.Lin.ev_k]
  | (w, _, b', k') :: i :: its, b, k, [], h => by
    have ih := den_build v X (i :: its) b' k' [] (by simpa only [fits, endGap] using h)
    show alt b ((Lin.k k).ev v) (app w (den v X (build b' k' (i :: its) []))) = _
    rw [ih]
    simp only [icells, ← app_app, app_alts, RS.Lin.ev_k]
  | (w, _, b', k') :: its, b, k, g :: t, h => by
    have ih := den_build v X its b' k' (g :: t) (by simpa only [fits, endBit] using h)
    show alt b ((Lin.k k).ev v) (app w (den v X (build b' k' its (g :: t)))) = _
    rw [ih]
    simp only [icells, ← app_app, app_alts, RS.Lin.ev_k]

/-- `n` more cells, beginning with `b`, in front of the first gap. -/
def ext (b : Bool) (n : Lin) : Side → Side
  | [] => []
  | g :: t => { g with b := b, n := n.add g.n } :: t

theorem build_head (b : Bool) (k : Nat) (its : Items) (S : Side) (h : fits b k its S = true) :
    ∃ g t, build b k its S = g :: t ∧ g.b = b := by
  cases its with
  | nil =>
    cases S with
    | nil => simp [fits, endGap] at h
    | cons g t => exact ⟨_, _, rfl, rfl⟩
  | cons i its => obtain ⟨w, h, b', k'⟩ := i; exact ⟨_, _, rfl, rfl⟩

theorem den_ext (v : Nat × Nat) (X : Tape) (b : Bool) (n : Lin) {g : Gap} (t : Side) (h : par b (n.ev v) = g.b) :
    den v X (ext b n (g :: t)) = alt b (n.ev v) (den v X (g :: t)) := by
  simp only [ext, den, RS.Lin.ev_add]
  rw [alt_add, h]

/-! ## Configurations -/

/-- The head at a spot (`pre` cells of it behind the head, `w` ahead), travelling to the right (`d`) or to the left. -/
structure C (Q : Type) where
  d : Bool
  s : Q
  pre : List Bool
  w : List Bool
  h : UInt64  -- a hash of `pre` and `w`, for the finder
  beh : Side
  ahead : Side
  deriving DecidableEq

/-- The configuration, with `L` and `R` beyond the outermost spots. -/
def C.den (v : Nat × Nat) (L R : Tape) (c : C Q) : Cfg Q :=
  abs c.d ⟨app c.pre (Meet.den v (if c.d then L else R) c.beh), app c.w (Meet.den v (if c.d then R else L) c.ahead), c.s⟩

/-- `c'` is reached from `c` in `s` steps, for all values of the variables and all tapes beyond the outermost spots; only
blank ones where `eL`, `eR` say so. -/
def OK (δ : Q → Bool → Option (Bool × Dir × Q)) (eL eR : Bool) (c c' : C Q) (s : Lin) : Prop :=
  ∀ v L R, (eL = true → L = blank) → (eR = true → R = blank) → steps δ (s.ev v) (c.den v L R) = some (c'.den v L R)

theorem OK.trans {δ : Q → Bool → Option (Bool × Dir × Q)} {eL eR : Bool} {c₁ c₂ c₃ : C Q} {s t : Lin}
    (h₁ : OK δ eL eR c₁ c₂ s) (h₂ : OK δ eL eR c₂ c₃ t) : OK δ eL eR c₁ c₃ (s.add t) := fun v L R hL hR => by
  rw [RS.Lin.ev_add]; exact steps_seq δ (h₁ v L R hL hR) (h₂ v L R hL hR)

theorem OK.of_eq {δ : Q → Bool → Option (Bool × Dir × Q)} {eL eR : Bool} {c c' : C Q}
    (h : ∀ v L R, c.den v L R = c'.den v L R) : OK δ eL eR c c' (Lin.k 0) := fun v L R _ _ => by
  rw [RS.Lin.ev_k, steps_zero, h]

/-- The spot joined with the next one ahead. -/
def joinA (c : C Q) : Option (C Q) :=
  match c.ahead with
  | [] => none
  | g :: t =>
    if g.n.isK then
      let w := c.w ++ (alts g.b g.n.a ++ g.w)
      some { c with w := w, h := hash (c.pre, w), ahead := t }
    else none

/-- The spot joined with the next one behind. -/
def joinB (c : C Q) : Option (C Q) :=
  match c.beh with
  | [] => none
  | g :: t =>
    if g.n.isK then
      let p := c.pre ++ (alts g.b g.n.a ++ g.w)
      some { c with pre := p, h := hash (p, c.w), beh := t }
    else none

theorem joinA_den {c c' : C Q} (h : joinA c = some c') (v : Nat × Nat) (L R : Tape) : c.den v L R = c'.den v L R := by
  unfold joinA at h
  split at h
  · cases h
  · rename_i g t e
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h
      subst h
      simp only [C.den, e, Meet.den, ← app_app, app_alts, RS.Lin.ev_of_isK v hk]
    · cases h

theorem joinB_den {c c' : C Q} (h : joinB c = some c') (v : Nat × Nat) (L R : Tape) : c.den v L R = c'.den v L R := by
  unfold joinB at h
  split at h
  · cases h
  · rename_i g t e
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h
      subst h
      simp only [C.den, e, Meet.den, ← app_app, app_alts, RS.Lin.ev_of_isK v hk]
    · cases h

/-! ## Meetings -/

/-- What happens at a spot.  The first part is the question: direction, state, the spot, the first cells of the gaps
behind and ahead or that there are none (`eb`, `ea`).  The rest is the answer: after `st` steps, using `nb` cells
behind and `na` ahead, the head goes on (`pass`) or turns, and crosses the next gap in the rhythm of `s'`, changing its cells
(`f`) or not; the states of the rhythm repeat after `P` cells. -/
structure Mt (Q : Type) where
  d : Bool
  s : Q
  pre : List Bool
  w : List Bool
  bb : Bool
  ba : Bool
  eb : Bool
  ea : Bool
  nb : Nat
  na : Nat
  st : Nat
  pass : Bool
  s' : Q
  f : Bool
  P : Nat
  k0 : Nat
  its : Items

variable [DecidableEq Q]

/-- The first cell the head travels over after the meeting. -/
def Mt.b' (m : Mt Q) : Bool := if m.pass then par m.ba m.na else !par m.bb m.nb

/-- The first cell of the gap `k0`. -/
def Mt.b0 (m : Mt Q) : Bool := !(m.b' ^^ m.f)

/-- The cells left behind are the given items; at a blank end up to blank cells. -/
def Mt.same (m : Mt Q) (x : List Bool) (edge : Bool) (b : Bool) : Bool :=
  let y := alts m.b0 m.k0 ++ icells m.its
  if edge then x ++ List.replicate (y.length - x.length) false == y ++ List.replicate (x.length - y.length) false && endGap m.its == 0
  else x == y && endBit m.b0 m.k0 m.its == b

def Mt.chk (δ : Q → Bool → Option (Bool × Dir × Q)) (m : Mt Q) : Bool :=
  (match bsteps (mach δ m.d) m.st (m.pre ++ ctx m.bb m.nb m.eb, m.w ++ ctx m.ba m.na m.ea, m.s) with
  | some (l, r, s') =>
    s' == m.s' &&
    if m.pass then !m.ea && r == [] && m.same l m.eb (par m.bb m.nb)
    else !m.eb && l == [] && (match r with
      | [] => false
      | x :: r => x == m.b' && m.same r m.ea (par m.ba m.na))
  | none => false)
  && m.P % 2 == 0 && 0 < m.P && go (mach δ (if m.pass then m.d else !m.d)) m.f m.P m.s' m.b' == some m.s'

omit [DecidableEq Q] in
theorem same_app {m : Mt Q} {x : List Bool} {edge b : Bool} (h : m.same x edge b = true) {X : Tape}
    (hX : edge = true → X = blank) : app x X = app (alts m.b0 m.k0 ++ icells m.its) X := by
  unfold Mt.same at h
  cases edge with
  | false => simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1]
  | true =>
    simp only [ite_true, Bool.and_eq_true, beq_iff_eq] at h
    rw [hX rfl, ← RS.app_append_false_blank x, h.1, RS.app_append_false_blank]

omit [DecidableEq Q] in
theorem same_fits {m : Mt Q} {x : List Bool} {edge free c : Bool} {k : Nat} (h : m.same x edge (par c k) = true) {S : Side}
    (hS : room c k edge free S = true) : fits m.b0 m.k0 m.its (red k S) = true := by
  unfold Mt.same at h
  cases S with
  | nil =>
    simp only [room, Bool.and_eq_true] at hS
    simp only [hS.1, ite_true, Bool.and_eq_true] at h
    exact h.2
  | cons g t =>
    simp only [room, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hS
    simp only [hS.1.1, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
    simp only [red, fits, hS.1.2]; exact h.2

/-- The travel after a meeting: over the first gap of `dst` (`j` cells longer), leaving `keep` behind. -/
def travel (δ : Q → Bool → Option (Bool × Dir × Q)) (m : Mt Q) (d : Bool) (j : Nat) (dst keep : Side) : Option (C Q × Lin) :=
  match dst with
  | [] => none
  | g :: t =>
    let n : Lin := ⟨g.n.a + j, g.n.b, g.n.c⟩
    if n.b % m.P = 0 ∧ n.c % m.P = 0 then
      match go (mach δ d) m.f (n.a % m.P) m.s' m.b' with
      | none => none
      | some s => some (⟨d, s, [], g.w, g.h, ext (nearBit m.b' m.f n.a) n (build m.b0 m.k0 m.its keep), t⟩, (Lin.k m.st).add n)
    else none

/-- One meeting and the way to the next spot. -/
def move (δ : Q → Bool → Option (Bool × Dir × Q)) (eL eR : Bool) (m : Mt Q) (c : C Q) : Option (C Q × Lin) :=
  if c.d = m.d ∧ c.s = m.s ∧ c.w = m.w ∧ c.pre = m.pre ∧ room m.bb m.nb m.eb (if c.d then eL else eR) c.beh = true ∧
      room m.ba m.na m.ea (if c.d then eR else eL) c.ahead = true then
    if m.pass then travel δ m c.d 0 (red m.na c.ahead) (red m.nb c.beh)
    else travel δ m (!c.d) 1 (red m.nb c.beh) (red m.na c.ahead)
  else none

omit [DecidableEq Q] in
theorem ev_mod {n : Lin} {P : Nat} (hb : n.b % P = 0) (hc : n.c % P = 0) (v : Nat × Nat) :
    ∃ k, n.ev v = k * P + n.a % P := by
  obtain ⟨x, hx⟩ := Nat.dvd_of_mod_eq_zero hb
  obtain ⟨y, hy⟩ := Nat.dvd_of_mod_eq_zero hc
  refine ⟨n.a / P + x * v.1 + y * v.2, ?_⟩
  have := Nat.div_add_mod n.a P
  unfold Lin.ev
  rw [hx, hy, Nat.add_mul, Nat.add_mul, Nat.mul_right_comm x, Nat.mul_right_comm y, Nat.mul_comm x P, Nat.mul_comm y P,
    Nat.mul_comm (n.a / P) P]
  omega

theorem travel_ok {δ : Q → Bool → Option (Bool × Dir × Q)} {m : Mt Q} {d : Bool} {j : Nat} {dst keep : Side} {c' : C Q} {s : Lin}
    (h : travel δ m d j dst keep = some (c', s)) (hP2 : m.P % 2 = 0)
    (hgo : go (mach δ d) m.f m.P m.s' m.b' = some m.s') (hf : fits m.b0 m.k0 m.its keep = true)
    (v : Nat × Nat) (L R : Tape) : ∃ g t, dst = g :: t ∧ ∃ n, s.ev v = m.st + n ∧ n = g.n.ev v + j ∧
      steps δ n (abs d ⟨app (alts m.b0 m.k0 ++ icells m.its) (den v (if d then L else R) keep),
        alt m.b' n (app g.w (den v (if d then R else L) t)), m.s'⟩) = some (c'.den v L R) := by
  unfold travel at h
  split at h
  · cases h
  · rename_i g t
    simp only at h
    split at h
    · rename_i hd
      split at h
      · cases h
      · rename_i s1 e
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨g, t, rfl, _, by rw [RS.Lin.ev_add, RS.Lin.ev_k], by simp only [Lin.ev]; omega, ?_⟩
        obtain ⟨k, hk⟩ := ev_mod (n := ⟨g.n.a + j, g.n.b, g.n.c⟩) hd.1 hd.2 v
        generalize hN : (Lin.mk (g.n.a + j) g.n.b g.n.c).ev v = N at hk ⊢
        have hg : go (mach δ d) m.f N m.s' m.b' = some s1 := by rw [hk, go_period _ hgo hP2]; exact e
        have h1 := go_steps (mach δ d) m.f N hg (app (alts m.b0 m.k0 ++ icells m.its) (den v (if d then L else R) keep))
          (app g.w (den v (if d then R else L) t))
        rw [steps_abs δ d h1]
        unfold C.den
        congr 3
        simp only [app]
        obtain ⟨g', t', hb, hb'⟩ := build_head _ _ _ _ hf
        have hpar : N % 2 = (g.n.a + j) % 2 := by
          rw [hk]
          have h3 : (k * m.P) % 2 = 0 := by rw [Nat.mul_mod, hP2]; simp
          have h4 := Nat.mod_mod_of_dvd (g.n.a + j) (Nat.dvd_of_mod_eq_zero hP2)
          simp only at h4 ⊢
          omega
        have hnb : nearBit m.b' m.f (g.n.a + j) = nearBit m.b' m.f N := by unfold nearBit; rw [hpar]
        rw [hb, den_ext, ← hb, den_build _ _ _ _ _ _ hf, hN, hnb, ← app_app, app_alts]
        rw [hN, hnb, par_nearBit, hb']; rfl
    · cases h

theorem move_ok {δ : Q → Bool → Option (Bool × Dir × Q)} {eL eR : Bool} {m : Mt Q} (hm : m.chk δ = true) {c c' : C Q} {s : Lin}
    (h : move δ eL eR m c = some (c', s)) : OK δ eL eR c c' s := by
  intro v L R hL hR
  unfold move at h
  by_cases hc : c.d = m.d ∧ c.s = m.s ∧ c.w = m.w ∧ c.pre = m.pre ∧
      room m.bb m.nb m.eb (if c.d then eL else eR) c.beh = true ∧ room m.ba m.na m.ea (if c.d then eR else eL) c.ahead = true
  · rw [ite_eq_left hc] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
    have hX : (if c.d then eL else eR) = true → (if c.d then L else R) = blank := by
      cases hd : c.d <;> simp <;> assumption
    have hY : (if c.d then eR else eL) = true → (if c.d then R else L) = blank := by
      cases hd : c.d <;> simp <;> assumption
    unfold Mt.chk at hm
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
    obtain ⟨⟨⟨hb, hP2⟩, -⟩, hgo⟩ := hm
    split at hb
    · rename_i l r s1 e
      have e1 := bsteps_spec _ _ e (den v (if c.d then L else R) (red m.nb c.beh)) (den v (if c.d then R else L) (red m.na c.ahead))
      have e2 := steps_abs δ m.d e1
      have hden : c.den v L R = abs m.d ⟨app (m.pre ++ ctx m.bb m.nb m.eb) (den v (if c.d then L else R) (red m.nb c.beh)),
          app (m.w ++ ctx m.ba m.na m.ea) (den v (if c.d then R else L) (red m.na c.ahead)), m.s⟩ := by
        unfold C.den
        rw [den_red h5 v hX, den_red h6 v hY, app_app, app_app, h1, h2, h3, h4]
      rw [← hden] at e2
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      obtain ⟨hs, hb⟩ := hb
      subst hs
      cases hp : m.pass with
      | true =>
        simp only [hp, ite_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb h hgo
        obtain ⟨⟨ha, rfl⟩, hsame⟩ := hb
        rw [← h1] at hgo
        obtain ⟨g, t, hdst, n, hn, hn', hst⟩ := travel_ok h hP2 hgo (same_fits hsame h5) v L R
        rw [hn]
        refine steps_seq δ e2 ?_
        rw [← hst, same_app hsame (X := den v (if c.d then L else R) (red m.nb c.beh)) ?_, hdst, ← h1]
        · simp only [app, den, hn', Nat.add_zero]
          have : g.b = m.b' := by
            unfold Mt.b'; rw [hp]
            cases ha' : c.ahead with
            | nil => rw [ha'] at hdst; cases hdst
            | cons g1 t1 =>
              rw [ha'] at hdst h6
              simp only [room, Bool.and_eq_true, beq_iff_eq] at h6
              simp only [red, List.cons.injEq] at hdst
              rw [← hdst.1]; simp only [h6.1.2, ite_true]
          rw [this]
        · intro he
          cases hbb : c.beh with
          | nil => rw [hbb] at h5; simp only [room, Bool.and_eq_true] at h5; simp only [red, den]; exact hX h5.2
          | cons g1 t1 => rw [hbb, he] at h5; simp [room] at h5
      | false =>
        simp only [hp, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb h hgo
        obtain ⟨⟨ha, rfl⟩, hb⟩ := hb
        cases r with
        | nil => cases hb
        | cons x r =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hb
          obtain ⟨hx, hsame⟩ := hb
          rw [← h1] at hgo
          obtain ⟨g, t, hdst, n, hn, hn', hst⟩ := travel_ok h hP2 hgo (same_fits hsame h6) v L R
          rw [hn]
          refine steps_seq δ e2 ?_
          have hf1 : (if (!c.d) = true then L else R) = if c.d then R else L := by cases c.d <;> rfl
          have hf2 : (if (!c.d) = true then R else L) = if c.d then L else R := by cases c.d <;> rfl
          rw [← hst, hf1, hf2, ← same_app hsame (X := den v (if c.d then R else L) (red m.na c.ahead)) ?_, hdst, ← h1]
          · simp only [app]
            rw [abs_turn]
            simp only [den, hn', alt, hx]
            have : g.b = !m.b' := by
              unfold Mt.b'; rw [hp]
              cases ha' : c.beh with
              | nil => rw [ha'] at hdst; cases hdst
              | cons g1 t1 =>
                rw [ha'] at hdst h5
                simp only [room, Bool.and_eq_true, beq_iff_eq] at h5
                simp only [red, List.cons.injEq] at hdst
                rw [← hdst.1]; simp [h5.1.2]
            rw [this]
          · intro he
            cases hbb : c.ahead with
            | nil => rw [hbb] at h6; simp only [room, Bool.and_eq_true] at h6; simp only [red, den]; exact hY h6.2
            | cons g1 t1 => rw [hbb, he] at h6; simp [room] at h6
    · cases hb
  · rw [ite_eq_right hc] at h; cases h

/-! ## Many cycles at once -/

def shiftS (s : Side) : Side := s.map fun g => { g with n := g.n.shift }
def shiftOKS (s : Side) : Bool := s.all fun g => decide (g.n.c ≤ g.n.a + g.n.b)
def instS (v : Nat × Nat) (s : Side) : Side := s.map fun g => { g with n := g.n.inst v }

theorem den_shiftS (x y : Nat) (X : Tape) : ∀ (s : Side), shiftOKS s = true → den (x, y + 1) X (shiftS s) = den (x + 1, y) X s
  | [], _ => rfl
  | g :: s, h => by
    simp only [shiftOKS, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := den_shiftS x y X s h.2
    simp only [shiftS, List.map_cons, den] at ih ⊢
    rw [ih, RS.Lin.ev_shift x y g.n h.1]

theorem den_instS (v w : Nat × Nat) (X : Tape) : ∀ (s : Side), den w X (instS v s) = den v X s
  | [] => rfl
  | g :: s => by
    have ih := den_instS v w X s
    simp only [instS, List.map_cons, den] at ih ⊢
    rw [ih]; simp only [Lin.inst, RS.Lin.ev_k]

def C.shift (c : C Q) : C Q := { c with beh := shiftS c.beh, ahead := shiftS c.ahead }
def C.shiftOK (c : C Q) : Bool := shiftOKS c.beh && shiftOKS c.ahead
def C.inst (v : Nat × Nat) (c : C Q) : C Q := { c with beh := instS v c.beh, ahead := instS v c.ahead }
/-- More tape beyond both ends of what the configuration shows. -/
def C.more (c : C Q) (B A : Side) : C Q := { c with beh := c.beh ++ B, ahead := c.ahead ++ A }

omit [DecidableEq Q] in
theorem den_shift (x y : Nat) (L R : Tape) (c : C Q) (h : c.shiftOK = true) :
    c.shift.den (x, y + 1) L R = c.den (x + 1, y) L R := by
  simp only [C.shiftOK, Bool.and_eq_true] at h
  unfold C.den C.shift
  rw [den_shiftS x y _ _ h.1, den_shiftS x y _ _ h.2]

omit [DecidableEq Q] in
theorem den_inst (v w : Nat × Nat) (L R : Tape) (c : C Q) : (c.inst v).den w L R = c.den v L R := by
  unfold C.den C.inst
  rw [den_instS, den_instS]

omit [DecidableEq Q] in
/-- **Many cycles at once.** One cycle from `T` to `shift T`, proved for all values, gives `y` cycles. -/
theorem jump_ok {δ : Q → Bool → Option (Bool × Dir × Q)} {eL eR : Bool} {T : C Q} {s : Lin} (hT : OK δ eL eR T T.shift s)
    (hok : T.shiftOK = true) {L R : Tape} (hL : eL = true → L = blank) (hR : eR = true → R = blank) :
    ∀ (y x : Nat), steps δ (RS.sumS s x y) (T.den (x, y) L R) = some (T.den (x + y, 0) L R)
  | 0, x => by simp [RS.sumS]
  | y + 1, x => by
    have h1 := hT (x, y + 1) L R hL hR
    rw [den_shift x y L R T hok] at h1
    have h2 := jump_ok hT hok hL hR y (x + 1)
    rw [show x + 1 + y = x + (y + 1) by omega] at h2
    exact steps_seq δ h1 h2

omit [DecidableEq Q] in
/-- The same inside a longer tape, for lengths that are numbers. `B` and `A` are the rest of the tape behind and ahead of the head;
they may be left out of the cycle, and only an end without a rest counts as blank. -/
theorem jump_more {δ : Q → Bool → Option (Bool × Dir × Q)} {c T : C Q} {B A : Side} {eL eR : Bool} {s : Lin} {y : Nat}
    (hc : c = (T.inst (0, y)).more B A) (hL : eL = (if c.d then B else A).isEmpty) (hR : eR = (if c.d then A else B).isEmpty)
    (hT : OK δ eL eR T T.shift s) (hok : T.shiftOK = true) :
    steps δ (RS.sumS0 s y) (c.den (0, 0) blank blank) = some (((T.inst (y, 0)).more B A).den (0, 0) blank blank) := by
  have key : ∀ v, ((T.inst v).more B A).den (0, 0) blank blank =
      T.den v (den (0, 0) blank (if T.d then B else A)) (den (0, 0) blank (if T.d then A else B)) := by
    intro v
    obtain ⟨d, s, pre, w, h, b, a⟩ := T
    unfold C.den C.more C.inst
    cases d <;> simp only [den_append, den_instS] <;> rfl
  have hd : c.d = T.d := by rw [hc]; rfl
  rw [hc, key, key, RS.sumS0_eq]
  have := jump_ok hT hok (L := den (0, 0) blank (if T.d then B else A)) (R := den (0, 0) blank (if T.d then A else B)) ?_ ?_ y 0
  · rw [Nat.zero_add] at this; exact this
  · intro h; rw [hL, hd, List.isEmpty_iff] at h; rw [h]; rfl
  · intro h; rw [hR, hd, List.isEmpty_iff] at h; rw [h]; rfl

end Meet
end TM
