import Rounds
import TM.RLE

/-!
# 1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE: the exact epoch map, for every gap and every tail

"Phase" here is what the README of this folder calls an epoch.  The file follows `PhaseMap.lean` of the twin machine
1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD (see `Twin.lean`) with the states renamed.

A phase starts at `S X T = 0^inf A> 0 1 0^X T 0^inf` (X the gap, T a finite word).  After the rounds of `Rounds.lean`
the left part of the tape is one block of `2N` ones that is only ever crossed as a whole or erased as a whole, so
the rest of the phase is a run of the machine on two finite words, `run`, which never needs to know N:

* C entering the block runs over it, turns, and comes back as `D>` with two more ones in the block (`bounce`);
* A entering the block erases it down to a single 1 at the left end: the next phase starts (`erase`).

`phase` is the resulting map `(X, T) -> (X', T')`; it is a program with no measured table in it.  Proved here:

* `phase_spec`: the map says what the machine does, for every X ≥ 24 and every T;
* `halts_iff`: the machine halts from blank tape if and only if the orbit of the map from (24, `1^21`) halts;
* `phase_shift`, `fast_eq`: the map sees only X mod 4, so 2^t phases can be done on the low bits of X (`fast`);
* `no_halt_of_fast`: if 2^t phases are passed and X is the gap then, there is no halt in 9 ((X-7)/4)^2 steps.
-/

namespace H38519

open TM

/-! ## The map -/

/-- What the run at the end of a phase comes to: a halt, no result in the given number of steps, or the block of
ones is erased: `j` bounces were made and `R` is the word on the right. -/
inductive Res where
  | halt | out
  | done (j : Nat) (R : List Bool)
  deriving DecidableEq, Repr

/-- The machine on two finite words, over a block of ones on the left that it cannot see into.
`j` bounces so far, `L` the cells between the block and the head (nearest first), `R` the cells from the head on. -/
def run : Nat → Nat → List Bool → List Bool → St → Res
  | 0, _, _, _, _ => .out
  | f + 1, j, L, R, q =>
    let b := R.headD false
    let R' := R.tail
    match q, b with
    | .D, false => run f j (true :: L) R' .A
    | .D, true => run f j (false :: L) R' .E
    | .A, false => run f j (true :: L) R' .B
    | .A, true => run f j (true :: L) R' .F
    | .B, true => run f j (true :: L) R' .D
    | .E, false => run f j (true :: L) R' .D
    | .F, false => .halt
    | .B, false => match L with
      | c :: L' => run f j L' (c :: true :: R') .C
      | [] => run f (j + 1) [] (true :: R') .D
    | .C, true => match L with
      | c :: L' => run f j L' (c :: true :: R') .C
      | [] => run f (j + 1) [] (true :: R') .D
    | .F, true => match L with
      | c :: L' => run f j L' (c :: false :: R') .E
      | [] => .out -- never happens: A has just written the cell left of F
    | .C, false => match L with
      | c :: L' => run f j L' (c :: true :: R') .A
      | [] => .done j R'
    | .E, true => match L with
      | c :: L' => run f j L' (c :: true :: R') .A
      | [] => .done j R'

/-- Split off the leading zeros. -/
def strip : Nat → List Bool → Nat × List Bool
  | z, false :: R => strip (z + 1) R
  | z, R => (z, R)

/-- `r` zeros in front of a word. -/
def zeros : Nat → List Bool → List Bool
  | 0, T => T
  | r + 1, T => false :: zeros r T

/-- The outcome of one phase or of several. -/
inductive Out where
  | halt | out
  | ok (X : Nat) (T : List Bool)
  deriving DecidableEq, Repr

/-- The word right of the block of ones when the marker has eaten the gap (one cell of the block included). -/
def front (r : Nat) (T : List Bool) : List Bool :=
  true :: false :: false :: false :: true :: true :: true :: true :: zeros r T

/-- The next phase start, from the gap before (`X`) and the result of `run`. -/
def finish (X : Nat) : Res → Out
  | .halt => .halt
  | .out => .out
  | .done j R => .ok (6 * ((X - 7) / 4) + 6 + 2 * j + (strip 0 R).1) (strip 0 R).2

/-- **The phase map**, with at most `f` steps for the part of the phase in the tail. -/
def phase1 (f X : Nat) (T : List Bool) : Out := finish X (run f 0 [] (front ((X - 7) % 4) T) .D)

/-- Go on from an outcome. -/
def Out.andThen : Out → (Nat → List Bool → Out) → Out
  | .ok X T, g => g X T
  | .halt, _ => .halt
  | .out, _ => .out

/-- `n` phases, one after the other. -/
def phases (f : Nat) : Nat → Nat → List Bool → Out
  | 0, X, T => .ok X T
  | n + 1, X, T => (phase1 f X T).andThen (phases f n)

/-- Do `g` (which makes `s` phases) on the low `s + 4` bits of the gap, and put the high bits back on. -/
def low (g : Nat → List Bool → Out) (s X : Nat) (T : List Bool) : Out :=
  if X < 2 ^ (s + 4) then g X T else
    let h := X / 2 ^ (s + 3) - 1
    match g (X - 2 ^ (s + 3) * h) T with
    | .ok X' T' => .ok (X' + 8 * 3 ^ s * h) T'
    | o => o

/-- `2^t` phases, by halving. -/
def fast (f : Nat) : Nat → Nat → List Bool → Out
  | 0, X, T => phase1 f X T
  | t + 1, X, T => (low (fast f t) (2 ^ t) X T).andThen (low (fast f t) (2 ^ t))

/-! ## The map is what the machine does -/

/-- The start of a phase: `0^inf A> 0 1 0^X T 0^inf`. -/
def S (X : Nat) (T : List Bool) : Config :=
  ⟨blank, cons false (cons true (rep X [false] (app T blank))), .A⟩

/-- The configurations `run` works on: a block of `2N` ones, `L`, the head, `R`. -/
def I (N : Nat) (L R : List Bool) (q : St) : Config := ⟨app L (rep N [true, true] blank), app R blank, q⟩

theorem crossA (k : Nat) (L R : Tape) :
    steps (k * 4) ⟨L, rep k [true, true] R, .D⟩ = some ⟨rep k [true, true] L, R, .D⟩ :=
  cross_r trans (u := []) (w := [true, true]) (v := [true, true]) (fun _ _ => rfl) k L R

theorem crossD (k : Nat) (L R : Tape) :
    steps (k * 2) ⟨rep k [true, true] L, cons true R, .C⟩ = some ⟨L, cons true (rep k [true, true] R), .C⟩ :=
  cross_l trans (u := [true]) (w := [true, true]) (v := [true, true]) (fun _ _ => rfl) k L R

theorem crossB (k : Nat) (L R : Tape) :
    steps (k * 6) ⟨rep k [true, true] L, cons true (cons true R), .A⟩ =
      some ⟨L, cons true (cons true (rep k [false, false] R)), .A⟩ :=
  cross_l trans (u := [true, true]) (w := [true, true]) (v := [false, false]) (fun _ _ => rfl) k L R

/-- C runs into the block from the right: it comes back as `D>`, the block two cells longer. -/
theorem bounce (m : Nat) (R : Tape) :
    ReachGe trans ⟨cons true (rep m [true, true] blank), cons true R, .C⟩
      ⟨rep (m + 2) [true, true] blank, R, .D⟩ 1 := by
  have h1 := crossD m (cons true blank) R
  have h2 : steps 5 ⟨cons true blank, cons true (rep m [true, true] R), .C⟩ =
      some ⟨app [true, true] blank, rep (m + 1) [true, true] R, .D⟩ := rfl
  have h3 := crossA (m + 1) (app [true, true] blank) R
  rw [rep_app_comm] at h3
  rw [one_rot]
  exact ⟨_, by omega, steps_seq trans h1 (steps_seq trans h2 h3)⟩

theorem zeros_two (n : Nat) (s : Tape) : rep n [false, false] s = rep (2 * n) [false] s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, rep_succ, ih]; rfl

/-- A runs into the block from the right: the block is erased, and a phase starts. -/
theorem erase (m : Nat) (R : Tape) :
    ReachGe trans ⟨cons true (rep m [true, true] blank), cons true (cons true R), .A⟩
      ⟨blank, cons false (cons true (rep (2 * (m + 1)) [false] R)), .A⟩ 1 := by
  have h1 := crossB m (cons true blank) R
  have h2 : steps 6 ⟨cons true blank, cons true (cons true (rep m [false, false] R)), .A⟩ =
      some ⟨blank, cons false (cons true (rep (m + 1) [false, false] R)), .A⟩ := rfl
  rw [one_rot, ← zeros_two]
  exact ⟨_, by omega, steps_seq trans h1 h2⟩

theorem app_eta (R : List Bool) : app R blank = cons (R.headD false) (app R.tail blank) := by
  cases R with
  | nil => exact cons_false_blank.symm
  | cons a R => rfl

/-- What a result of `run` started with `f` steps left says about the machine at `c`; `n + j` is half the length of
the block. -/
def Says (f n : Nat) (c : Config) : Res → Prop
  | .halt => TM.Halts trans c
  | .out => ∃ d, steps f c = some d
  | .done j R => ReachGe trans c ⟨blank, cons false (cons true (rep (2 * (n + j)) [false] (app R blank))), .A⟩ 1

theorem Halts.of_reach {c c' : Config} {k : Nat} (h : ReachGe trans c c' k) (h' : TM.Halts trans c') :
    TM.Halts trans c := by
  obtain ⟨m, _, hm⟩ := h
  obtain ⟨n, d, hn, hd⟩ := h'
  exact ⟨m + n, d, steps_seq trans hm hn, hd⟩

theorem Says.pre {f n : Nat} {c c' : Config} {o : Res} (h : ReachGe trans c c' 1) (hs : Says f n c' o) :
    Says (f + 1) n c o := by
  cases o with
  | halt => exact Halts.of_reach h hs
  | out =>
    obtain ⟨d, hd⟩ := hs
    have := ReachGe.runs trans (h.trans trans (ReachGe.of_steps trans hd))
    rwa [Nat.add_comm] at this
  | done j R => exact (h.trans trans hs).mono trans (by omega)

theorem run_spec (n : Nat) : ∀ f j L R q, 1 ≤ n + j → (q = .F → L ≠ []) → Says f n (I (n + j) L R q) (run f j L R q) := by
  intro f
  induction f with
  | zero => intro j L R q _ _; exact ⟨_, rfl⟩
  | succ f ih =>
    intro j L R q hj hF
    obtain ⟨m, hm⟩ : ∃ m, n + j = m + 1 := ⟨n + j - 1, by omega⟩
    have eI : I (n + j) L R q = ⟨app L (rep (n + j) [true, true] blank), cons (R.headD false) (app R.tail blank), q⟩ := by
      rw [I, app_eta]
    have one : ∀ {c c' : Config}, steps 1 c = some c' → ReachGe trans c c' 1 := fun h => ReachGe.of_steps trans h
    -- the head turns or runs back into the block: a bounce
    have bn : ∀ (w : Bool) (Q : List Bool) (c : Config),
        steps 1 c = some ⟨cons true (rep m [true, true] blank), cons true (cons w (app Q blank)), .C⟩ →
        Says (f + 1) n c (run f (j + 1) [] (w :: Q) .D) := by
      intro w Q c hc
      refine Says.pre ?_ (ih (j + 1) [] (w :: Q) .D (by omega) (by simp))
      have h2 := bounce m (cons w (app Q blank))
      have e : (⟨rep (m + 2) [true, true] blank, cons w (app Q blank), .D⟩ : Config) = I (n + (j + 1)) [] (w :: Q) .D := by
        rw [I, show n + (j + 1) = m + 2 by omega]; rfl
      rw [e] at h2
      exact ((one hc).trans trans h2).mono trans (by omega)
    have er : ∀ (Q : List Bool) (c : Config),
        steps 1 c = some ⟨cons true (rep m [true, true] blank), cons true (cons true (app Q blank)), .A⟩ →
        Says (f + 1) n c (.done j Q) := by
      intro Q c hc
      have h2 := erase m (app Q blank)
      rw [← hm] at h2
      exact ((one hc).trans trans h2).mono trans (by omega)
    rw [eI]
    unfold run
    generalize R.headD false = b
    generalize R.tail = R'
    cases q <;> cases b <;> simp only [] <;>
      first
        | exact Says.pre (one rfl) (ih j _ _ _ hj (by simp))
        | exact ⟨0, _, rfl, rfl⟩
        | (cases L with
            | cons c L' => exact Says.pre (one rfl) (ih j L' _ _ hj (by simp))
            | nil => first
              | exact absurd rfl (hF rfl)
              | (rw [hm]; first | exact bn _ _ _ rfl | exact er _ _ rfl))

theorem strip_spec : ∀ (R : List Bool) (z : Nat),
    rep z [false] (app R blank) = rep (strip z R).1 [false] (app (strip z R).2 blank)
  | [], _ => rfl
  | true :: _, _ => rfl
  | false :: R, z => by
    have := strip_spec R (z + 1)
    rw [strip, ← this]
    exact rep_app_comm z [false] _

theorem zeros_app (r : Nat) (T : List Bool) : app (zeros r T) blank = rep r [false] (app T blank) := by
  induction r with
  | zero => rfl
  | succ r ih => show cons false _ = _; rw [ih]; rfl

/-- The rounds of a phase take at least `9 k^2` steps. -/
theorem rounds_ge (k : Nat) : ∀ n R, ReachGe trans (W (n + 1) (rep (4 * k) [false] R)) (W (n + 1 + 3 * k) R)
    (9 * (k * k) + 6 * (n * k)) := by
  induction k with
  | zero => intro n R; exact ⟨0, by omega, rfl⟩
  | succ k ih =>
    intro n R
    have e : rep (4 * (k + 1)) [false] R = rep 4 [false] (rep (4 * k) [false] R) := by
      rw [show 4 * (k + 1) = 4 + 4 * k by omega, rep_add]
    rw [e]
    have h2 := ih (n + 3) R
    rw [show n + 3 + 1 + 3 * k = n + 1 + 3 * (k + 1) by omega] at h2
    refine ((ReachGe.of_steps trans (round_steps n _)).trans trans h2).mono trans ?_
    have a : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add]; omega
    have b : n * (k + 1) = n * k + n := by rw [Nat.mul_add]; omega
    have c : (n + 3) * k = n * k + 3 * k := by rw [Nat.add_mul]
    rw [a, b, c]; omega

/-- From the start of a phase to the end of the gap, with a step count. -/
theorem to_front (X : Nat) (T : List Bool) (hX : 24 ≤ X) :
    ReachGe trans (S X T) (I (3 * ((X - 7) / 4) + 3 + 0) [] (front ((X - 7) % 4) T) .D) (9 * ((X - 7) / 4) ^ 2 + 1) := by
  generalize hk : (X - 7) / 4 = k
  generalize hr : (X - 7) % 4 = r
  have hXk : X = (4 * k + r - 17) + 24 := by omega
  have hn' : (4 * k + r - 17) + 17 = 4 * k + r := by omega
  have h1 : ReachGe trans (S X T) (W 3 (rep (4 * k) [false] (rep r [false] (app T blank)))) 1 := by
    rw [← rep_add, ← hn', S, hXk]
    exact (ReachGe.of_steps trans (start _ (app T blank))).mono trans (by omega)
  have h2 := rounds_ge k 2 (rep r [false] (app T blank))
  rw [show 2 + 1 + 3 * k = 3 * k + 2 + 1 by omega] at h2
  have h3 : ReachGe trans (W (3 * k + 2 + 1) (rep r [false] (app T blank))) (I (3 * k + 3 + 0) [] (front r T) .D) 0 := by
    have s1 : steps 1 (W (3 * k + 2 + 1) (rep r [false] (app T blank))) = some ⟨app [true, true] blank,
        cons true (rep (3 * k + 2) [true, true] (app [false, false, false, true, true, true, true] (rep r [false] (app T blank)))),
        .D⟩ := rfl
    rw [one_rot] at s1
    have s2 := crossA (3 * k + 2) (app [true, true] blank)
      (cons true (app [false, false, false, true, true, true, true] (rep r [false] (app T blank))))
    rw [rep_app_comm] at s2
    refine ⟨_, Nat.zero_le _, steps_seq trans s1 (s2.trans ?_)⟩
    rw [I, front, ← zeros_app]; rfl
  refine ((h1.trans trans h2).trans trans h3).mono trans ?_
  rw [Nat.pow_two]; omega

/-- What the outcome of phases says about the machine at `c`. -/
def SaysP (f : Nat) (c : Config) : Out → Prop
  | .halt => TM.Halts trans c
  | .out => ∃ d, steps f c = some d
  | .ok X T => 24 ≤ X ∧ ReachGe trans c (S X T) 1

/-- **One phase.**  For every gap `X ≥ 24` and every tail `T` the map says what the machine does: it halts, or it
reaches the start of the next phase, with the gap and the tail the map gives. -/
theorem phase_spec (f X : Nat) (T : List Bool) (hX : 24 ≤ X) : SaysP f (S X T) (phase1 f X T) := by
  have h1 := to_front X T hX
  have h2 := run_spec (3 * ((X - 7) / 4) + 3) f 0 [] (front ((X - 7) % 4) T) .D (by omega) (by simp)
  rw [phase1]
  revert h2
  cases run f 0 [] (front ((X - 7) % 4) T) .D with
  | halt => exact fun h2 => Halts.of_reach h1 h2
  | out => exact fun ⟨d, hd⟩ => ReachGe.runs trans ((h1.trans trans (ReachGe.of_steps trans hd)).mono trans (by omega))
  | done j R =>
    intro h2
    refine ⟨by omega, ?_⟩
    have h3 := (h1.trans trans h2).mono trans (b := 1) (by omega)
    have e := strip_spec R 0
    rw [show app R blank = rep 0 [false] (app R blank) from rfl, e, ← rep_add] at h3
    rw [S, show 6 * ((X - 7) / 4) + 6 + 2 * j + (strip 0 R).1 = 2 * (3 * ((X - 7) / 4) + 3 + j) + (strip 0 R).1 by omega]
    exact h3

theorem phases_spec (f : Nat) : ∀ n X T, 24 ≤ X → match phases f n X T with
    | .halt => TM.Halts trans (S X T)
    | .out => True
    | .ok X' T' => 24 ≤ X' ∧ ReachGe trans (S X T) (S X' T') n := by
  intro n
  induction n with
  | zero => intro X T hX; exact ⟨hX, ReachGe.refl trans _⟩
  | succ n ih =>
    intro X T hX
    have h := phase_spec f X T hX
    rw [phases]
    revert h
    cases phase1 f X T with
    | halt => exact id
    | out => exact fun _ => trivial
    | ok X₁ T₁ =>
      rintro ⟨hX₁, h₁⟩
      have h₂ := ih X₁ T₁ hX₁
      show match phases f n X₁ T₁ with
        | .halt => TM.Halts trans (S X T)
        | .out => True
        | .ok X' T' => 24 ≤ X' ∧ ReachGe trans (S X T) (S X' T') (n + 1)
      revert h₂
      cases phases f n X₁ T₁ with
      | halt => exact fun h₂ => Halts.of_reach h₁ h₂
      | out => exact id
      | ok X' T' => exact fun ⟨a, b⟩ => ⟨a, (h₁.trans trans b).mono trans (by omega)⟩

/-! ## The exact halting condition -/

/-- The first phase of the run from blank tape with a gap of at least 24. -/
def T₀ : List Bool := List.replicate 21 true

theorem blank_start : steps 907 init = some (S 24 T₀) :=
  blank_reaches trans (n := 907)
    (c := ⟨[], false :: true :: (List.replicate 24 false ++ T₀), .A⟩) (by decide +kernel)

/-- A configuration that halts after `N` steps halts in the map as well, in at most `N + 1` phases. -/
theorem halts_phases : ∀ N X T, 24 ≤ X → (∀ d, steps N (S X T) ≠ some d) →
    ∃ n, phases N n X T = .halt := by
  intro N
  suffices h : ∀ M, M ≤ N → ∀ X T, 24 ≤ X → (∀ d, steps M (S X T) ≠ some d) → ∃ n, phases N n X T = .halt from
    h N (Nat.le_refl _)
  intro M
  induction M with
  | zero => intro _ X T _ h; exact absurd rfl (h _)
  | succ M ih =>
    intro hM X T hX h
    have hs := phase_spec N X T hX
    cases hp : phase1 N X T with
    | halt => exact ⟨1, by rw [phases, hp]; rfl⟩
    | out =>
      rw [hp] at hs
      obtain ⟨d, hd⟩ := hs
      obtain ⟨d', hd'⟩ := steps_le trans (show steps (M + 1 + (N - (M + 1))) (S X T) = some d by
        rw [show M + 1 + (N - (M + 1)) = N by omega]; exact hd)
      exact absurd hd' (h d')
    | ok X₁ T₁ =>
      rw [hp] at hs
      obtain ⟨hX₁, h₁⟩ := hs
      obtain ⟨n, hn⟩ := ih (by omega) X₁ T₁ hX₁ (by
        intro d hd
        obtain ⟨d', hd'⟩ := ReachGe.runs trans (h₁.trans trans (ReachGe.of_steps trans hd))
        exact h d' (by rw [Nat.add_comm]; exact hd'))
      exact ⟨n + 1, by rw [phases, hp]; exact hn⟩

/-- **Exact halting condition.**  The machine halts from blank tape if and only if some number of phases of the map,
from gap 24 and tail `1^21`, ends in a halt. -/
theorem halts_iff : HaltsFromBlank ↔ ∃ f n, phases f n 24 T₀ = .halt := by
  constructor
  · rintro ⟨N, c, hN, hc⟩
    refine ⟨N + 1, halts_phases (N + 1) 24 T₀ (by omega) ?_⟩
    intro d hd
    have h1 : steps (N + (907 + 1)) init = none := steps_halt trans hN hc 907
    rw [show N + (907 + 1) = 907 + (N + 1) by omega] at h1
    cases h1.symm.trans (steps_seq trans blank_start hd)
  · rintro ⟨f, n, h⟩
    have hs := phases_spec f n 24 T₀ (by omega)
    rw [h] at hs
    exact Halts.of_reach (ReachGe.of_steps trans blank_start) hs

/-! ## Many phases at once -/

theorem phase_shift (f X H : Nat) (T : List Bool) (hX : 11 ≤ X) :
    phase1 f (X + 4 * H) T = match phase1 f X T with
      | .ok X' T' => .ok (X' + 6 * H) T'
      | o => o := by
  rw [phase1, phase1, show (X + 4 * H - 7) % 4 = (X - 7) % 4 by omega]
  cases run f 0 [] (front ((X - 7) % 4) T) .D with
  | halt => rfl
  | out => rfl
  | done j R =>
    show Out.ok _ _ = Out.ok _ _
    rw [show (X + 4 * H - 7) / 4 = (X - 7) / 4 + H by omega]
    congr 1; omega

theorem phase_ge (f X : Nat) (T : List Bool) (hX : 11 ≤ X) {X' T'} (h : phase1 f X T = .ok X' T') : 11 ≤ X' := by
  rw [phase1] at h
  revert h
  cases run f 0 [] (front ((X - 7) % 4) T) .D with
  | halt => intro h; cases h
  | out => intro h; cases h
  | done j R => intro h; injection h with h1 _; omega

theorem phases_shift (f : Nat) : ∀ s X H T, 11 ≤ X →
    phases f s (X + 8 * 2 ^ s * H) T = match phases f s X T with
      | .ok X' T' => .ok (X' + 8 * 3 ^ s * H) T'
      | o => o := by
  intro s
  induction s with
  | zero => intro X H T _; rfl
  | succ s ih =>
    intro X H T hX
    rw [phases, phases, show 8 * 2 ^ (s + 1) * H = 4 * (4 * 2 ^ s * H) by
      rw [Nat.pow_succ]; simp only [← Nat.mul_assoc, Nat.mul_comm (2 ^ s) 2],
      phase_shift _ _ _ _ hX]
    cases hp : phase1 f X T with
    | halt => rfl
    | out => rfl
    | ok X₁ T₁ =>
      show phases f s (X₁ + 6 * (4 * 2 ^ s * H)) T₁ = _
      have e : 6 * (4 * 2 ^ s * H) = 8 * 2 ^ s * (3 * H) := by
        generalize 2 ^ s = p
        rw [Nat.mul_assoc 4, Nat.mul_assoc 8, Nat.mul_left_comm p 3 H]; omega
      rw [e, ih X₁ (3 * H) T₁ (phase_ge f X T hX hp)]
      show _ = match phases f s X₁ T₁ with
        | .ok X' T' => Out.ok (X' + 8 * 3 ^ (s + 1) * H) T'
        | o => o
      have e2 : 8 * 3 ^ s * (3 * H) = 8 * 3 ^ (s + 1) * H := by
        rw [Nat.pow_succ]; simp only [Nat.mul_assoc]
      rw [e2]

theorem phases_add (f a b : Nat) : ∀ X T, phases f (a + b) X T = (phases f a X T).andThen (phases f b) := by
  induction a with
  | zero => intro X T; rw [Nat.zero_add]; rfl
  | succ a ih =>
    intro X T
    rw [show a + 1 + b = (a + b) + 1 by omega, phases, phases]
    cases phase1 f X T with
    | halt => rfl
    | out => rfl
    | ok X₁ T₁ => exact ih X₁ T₁

theorem low_eq (f s : Nat) (g : Nat → List Bool → Out) (hg : ∀ X T, g X T = phases f s X T) (X : Nat) (T : List Bool) :
    low g s X T = phases f s X T := by
  rw [low]
  split
  · exact hg X T
  · rename_i hX
    have p3 : 2 ^ (s + 3) = 8 * 2 ^ s := by rw [Nat.pow_add]; omega
    have p4 : 2 ^ (s + 4) = 2 * (8 * 2 ^ s) := by rw [Nat.pow_add]; omega
    have pos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    rw [p4] at hX
    simp only [hg]
    rw [p3]
    generalize hM : 8 * 2 ^ s = M at hX
    have hd : 2 ≤ X / M := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    obtain ⟨h, hh⟩ : ∃ h, X / M = h + 1 := ⟨X / M - 1, by omega⟩
    have hle : M * (X / M) ≤ X := Nat.mul_div_le X M
    rw [hh, Nat.mul_add] at hle
    rw [hh, Nat.add_sub_cancel]
    have hlo : 11 ≤ X - M * h ∨ s = 0 := by
      by_cases hs : s = 0
      · exact Or.inr hs
      · left
        have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    have key := phases_shift f s (X - M * h) h T
    rcases hlo with hlo | rfl
    · have k := key hlo
      rw [hM, show X - M * h + M * h = X by omega] at k
      exact k.symm
    · show Out.ok (X - M * h + 8 * 3 ^ 0 * h) T = .ok X T
      congr 1
      rw [show 8 * 3 ^ 0 = M by rw [← hM]]; omega

/-- **The fast form makes `2^t` phases.** -/
theorem fast_eq (f t : Nat) : ∀ X T, fast f t X T = phases f (2 ^ t) X T := by
  induction t with
  | zero =>
    intro X T
    show phase1 f X T = (phase1 f X T).andThen (phases f 0)
    cases phase1 f X T <;> rfl
  | succ t ih =>
    intro X T
    rw [fast, low_eq f (2 ^ t) _ ih, show 2 ^ (t + 1) = 2 ^ t + 2 ^ t by rw [Nat.pow_succ]; omega, phases_add]
    cases phases f (2 ^ t) X T with
    | halt => rfl
    | out => rfl
    | ok X₁ T₁ => exact low_eq f (2 ^ t) _ ih X₁ T₁

/-- Passing `2^t` phases gives a floor on the running time: the rounds of the next phase alone take
`9 ((X-7)/4)^2` steps. -/
def passes (f t N : Nat) : Bool :=
  match fast f t 24 T₀ with
  | .ok X _ => decide (N ≤ 9 * ((X - 7) / 4) ^ 2)
  | _ => false

theorem no_halt_of_fast {f t N : Nat} (h : passes f t N = true) : ∃ c, steps N init = some c := by
  rw [passes, fast_eq] at h
  have hs := phases_spec f (2 ^ t) 24 T₀ (by omega)
  revert h hs
  cases phases f (2 ^ t) 24 T₀ with
  | halt => intro h; cases h
  | out => intro h; cases h
  | ok X T =>
    rintro h ⟨hX, h₁⟩
    have hN : N ≤ 9 * ((X - 7) / 4) ^ 2 := of_decide_eq_true h
    refine ReachGe.runs trans (((ReachGe.of_steps trans blank_start).trans trans h₁).trans trans
      ((to_front X T hX).mono trans (show N ≤ _ by omega)) |>.mono trans (Nat.le_add_left _ _))

/-- A first use, evaluated by compiled code (`native_decide`): 1,024 phases, no halt in 10^360 steps. -/
theorem no_halt_1024_phases : ∃ c, steps (10 ^ 360) init = some c :=
  no_halt_of_fast (f := 10000) (t := 10) (by native_decide)

end H38519
