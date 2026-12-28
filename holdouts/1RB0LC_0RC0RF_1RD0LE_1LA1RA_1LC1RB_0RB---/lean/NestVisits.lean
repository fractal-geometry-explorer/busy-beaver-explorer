import Cycle
import CounterMarker

/-!
# 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---: visits with a lower bound for their steps

`Nest.lean`, `FrontierGate.lean`, `CounterMarker.lean` and `Cycle.lean` prove what a visit of the head does to the
right part of the tape.  Here the same visits are stated once more as one relation `Vis m W W'`: a visit changes the
right part `W` into `W'` and takes at least `m` steps.  `Vis.frame`: a word `0010` in front of the part changes
nothing.  The rules are those of the four files, for a gate (`gT`), for the end of the tape (`eT`), for the marker over
each of the two, and for one whole cycle (`cycle_ge`).  `NestRun.lean` runs them.
-/

namespace H104920

open TM

/-- A right part that starts with `0 0`. -/
def ZZ (W : Tape) : Prop := ∃ X, W = cons false (cons false X)

/-- A visit takes the right part `W` to `W'`, in at least `m` steps. -/
def Vis (m : Nat) (W W' : Tape) : Prop :=
  ZZ W ∧ ZZ W' ∧ ∀ L, ∃ n, m ≤ n ∧ steps n ⟨cons true L, W, .B⟩ = some ⟨L, cons true (cons true (tail W')), .C⟩

/-- `t` visits, one after the other. -/
def Viss : Nat → Tape → Tape → Nat → Prop
  | 0, W, W', m => W' = W ∧ m = 0
  | t + 1, W, W', m => ∃ V m₁ m₂, Vis m₁ W V ∧ Viss t V W' m₂ ∧ m = m₁ + m₂

theorem Viss.append : ∀ {a b : Nat} {U V W : Tape} {m₁ m₂ : Nat}, Viss a U V m₁ → Viss b V W m₂ →
    Viss (a + b) U W (m₁ + m₂)
  | 0, b, _, _, _, _, _, ⟨h1, h2⟩, h => by subst h1; subst h2; simpa using h
  | a + 1, b, _, _, _, _, m₂, ⟨X, n₁, n₂, hv, h, e⟩, h' => by
    rw [show a + 1 + b = a + b + 1 by omega]
    exact ⟨X, n₁, n₂ + m₂, hv, h.append h', by omega⟩

theorem Viss.split : ∀ {a b : Nat} {U W : Tape} {m : Nat}, Viss (a + b) U W m →
    ∃ V m₁ m₂, Viss a U V m₁ ∧ Viss b V W m₂ ∧ m = m₁ + m₂
  | 0, b, U, _, m, h => ⟨U, 0, m, ⟨rfl, rfl⟩, by simpa using h, by omega⟩
  | a + 1, b, _, _, _, h => by
    rw [show a + 1 + b = a + b + 1 by omega] at h
    obtain ⟨X, n₁, n₂, hv, h, rfl⟩ := h
    obtain ⟨V, m₁, m₂, h1, h2, rfl⟩ := h.split
    exact ⟨V, n₁ + m₁, m₂, ⟨X, n₁, m₁, hv, h1, rfl⟩, h2, by omega⟩

theorem Viss.one {W W' : Tape} {m : Nat} (h : Vis m W W') : Viss 1 W W' m := ⟨W', m, 0, h, ⟨rfl, rfl⟩, rfl⟩

theorem Viss.zz : ∀ {t : Nat} {W W' : Tape} {m : Nat}, Viss t W W' m → ZZ W → ZZ W'
  | 0, _, _, _, ⟨h, _⟩, hz => h ▸ hz
  | _ + 1, _, _, _, ⟨_, _, _, hv, h, _⟩, _ => h.zz hv.2.1

theorem zz_words (n : Nat) {Z : Tape} (h : ZZ Z) : ZZ (rep n w Z) := by
  cases n with
  | zero => exact h
  | succ n => exact ⟨_, rfl⟩

/-- A word in front of the part changes nothing. -/
theorem Vis.frame {m : Nat} {W W' : Tape} (h : Vis m W W') : Vis m (app w W) (app w W') := by
  obtain ⟨hz, ⟨X, rfl⟩, h⟩ := h
  refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun L => ?_⟩
  obtain ⟨n, hn, hs⟩ := h (cons true (cons true (cons false (cons true L))))
  have h1 : steps 4 ⟨cons true L, app w W, .B⟩
      = some ⟨cons true (cons true (cons true (cons false (cons true L)))), W, .B⟩ := rfl
  have h2 : steps 12 ⟨cons true (cons true (cons false (cons true L))), cons true (cons true (cons false X)), .C⟩
      = some ⟨L, cons true (cons true (tail (app w (cons false (cons false X))))), .C⟩ := rfl
  exact ⟨4 + (n + 12), by omega, steps_seq trans h1 (steps_seq trans hs h2)⟩

theorem Vis.frames {m : Nat} {W W' : Tape} (h : Vis m W W') : ∀ k, Vis m (rep k w W) (rep k w W')
  | 0 => h
  | k + 1 => (h.frames k).frame

theorem Viss.frames (k : Nat) : ∀ {t : Nat} {W W' : Tape} {m : Nat}, Viss t W W' m → Viss t (rep k w W) (rep k w W') m
  | 0, _, _, _, ⟨h1, h2⟩ => ⟨by rw [h1], h2⟩
  | _ + 1, _, _, _, ⟨_, m₁, m₂, hv, h, e⟩ => ⟨_, m₁, m₂, hv.frames k, h.frames k, e⟩

/-! ## A gate -/

/-- What stands between a gate and the part behind it: nothing, the marker, or one of the three waiting phases. -/
inductive Joint
  | none | mark | wait0 | wait1 | wait2
  deriving DecidableEq, Repr

/-- The cells of the joint in front of the part. -/
def Joint.put : Joint → Tape → Tape
  | .none, Y => Y
  | .mark, Y => app [false, false, true, false, true, false] Y
  | .wait0, Y => app [false, false] Y
  | .wait1, Y => app [false, true, true, false, true, false] Y
  | .wait2, Y => app [false, false, true, true, true, false] Y

/-- A gate of `n` words with the flag `f`, a joint, and the part `Y`. -/
def gT (n : Nat) (f : Bool) (j : Joint) (Y : Tape) : Tape := rep n w (cons false (cons f (tail (j.put Y))))

theorem gT_zz {n : Nat} (hn : 1 ≤ n) (f : Bool) (j : Joint) (Y : Tape) : ZZ (gT n f j Y) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact ⟨_, rfl⟩

/-- `n` words off the front of a longer gate. -/
theorem gT_words (k n : Nat) (f : Bool) (j : Joint) (Y : Tape) : rep k w (gT n f j Y) = gT (k + n) f j Y := by
  rw [gT, gT, rep_add]

/-- A visit that finds the flag at 1 clears it. -/
theorem gate_clear {n : Nat} (hn : 1 ≤ n) (j : Joint) {Y : Tape} (hY : ZZ Y) : Vis 0 (gT n true j Y) (gT n false j Y) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨X, rfl⟩ := hY
  refine ⟨gT_zz hn _ _ _, gT_zz hn _ _ _, fun L => ?_⟩
  have h := gate_flag1 k L (tail (j.put (cons false (cons false X))))
  have e := zz_rot (k + 1) (tail (j.put (cons false (cons false X))))
  refine ⟨_, Nat.zero_le _, h.trans ?_⟩
  show _ = some (⟨L, cons true (cons true (tail (rep (k + 1) w _))), St.C⟩ : Config)
  rw [← e]; rfl

/-- A visit that finds the flag at 0 is handed on, and sets the flag. -/
theorem gate_hand {n : Nat} (hn : 1 ≤ n) {m : Nat} {X X' : Tape} (h : Vis m X X') :
    Vis m (rep n w (cons false X)) (rep n w (cons false (cons true (tail X')))) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨⟨R, rfl⟩, ⟨R', rfl⟩, h⟩ := h
  refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun L => ?_⟩
  obtain ⟨n, hn, hs⟩ := h (cons false (cons true (cons true (cons false (rep k [true, true, true, false] (cons true L))))))
  have h1 := gate_in k L R
  have h3 := gate_out k L (cons false R')
  rw [← left_rot k L] at h3
  refine ⟨_, ?_, steps_seq trans h1 (steps_seq trans hs h3)⟩
  omega

theorem gate_pass {n : Nat} (hn : 1 ≤ n) {m : Nat} {Y Y' : Tape} (h : Vis m Y Y') :
    Vis m (gT n false .none Y) (gT n true .none Y') := by
  obtain ⟨X, rfl⟩ := h.1
  exact gate_hand hn h

theorem gate_mark {n : Nat} (hn : 1 ≤ n) {m : Nat} {Y Y' : Tape} (h : Vis m (Joint.mark.put Y) Y') :
    Vis m (gT n false .mark Y) (gT n true .none Y') := gate_hand hn h

theorem gate_wait0 {n : Nat} (hn : 1 ≤ n) (Z : Tape) :
    Vis 0 (gT n false .wait0 (app w Z)) (gT n false .wait1 Z) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun L => ⟨_, Nat.zero_le _, wait_0 k L Z⟩⟩

theorem gate_wait1 {n : Nat} (hn : 1 ≤ n) (Z : Tape) : Vis 0 (gT n false .wait1 Z) (gT n false .wait2 Z) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun L => ⟨_, Nat.zero_le _, (wait_1 k L Z).trans ?_⟩⟩
  have e := zz_rot (k + 1) (app [false, true, true, true, false] Z)
  exact congrArg (fun T => some (⟨L, cons true (cons true (tail T)), St.C⟩ : Config)) e

theorem gate_wait2 {n : Nat} (hn : 1 ≤ n) {m : Nat} {Y Y' : Tape} (h : Vis m Y Y') :
    Vis m (gT n false .wait2 Y) (gT n true .mark Y') := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨X, rfl⟩ := h.1
  obtain ⟨-, -, h⟩ := h.frame
  refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun L => ?_⟩
  obtain ⟨n, hn, hs⟩ := h (cons false (cons true (cons false (rep (k + 1) [true, true, false, true] L))))
  have h1 := wait_2_in k L X
  have h3 := wait_2_out k L (tail (app w Y'))
  rw [← left_rot k L] at hs h3
  refine ⟨_, ?_, steps_seq trans h1 (steps_seq trans hs h3)⟩
  omega

/-! ## The marker over a gate -/

theorem bar_visits : ∀ (j a b : Nat) (L W W' : Tape) (m : Nat), Viss j W W' m → ZZ W →
    ∃ n, m ≤ n ∧ steps n (barCfg a (b + 2 * j) L (tail W)) = some (barCfg (a + 2 * j) b L (tail W'))
  | 0, a, b, L, W, W', m, ⟨h1, h2⟩, _ => by subst h1; exact ⟨0, by omega, rfl⟩
  | j + 1, a, b, L, W, W', m, ⟨V, m₁, m₂, hv, h, e⟩, hz => by
    obtain ⟨X, rfl⟩ := hz
    have h1 := bar_pass (b + 2 * j) (rep a [false, true, true, true] L) (cons false X)
    obtain ⟨n, hn, hs⟩ := hv.2.2 (app [true, true, false, true, false, true, true, false]
      (rep (b + 2 * j) [true, true, true, false]
        (app [false, false, true, true, true, false, true, true, true] (rep a [false, true, true, true] L))))
    obtain ⟨n2, hn2, h3⟩ := bar_visits j (a + 2) b L V W' m₂ h hv.2.1
    have ea : a + 2 * (j + 1) = (a + 2) + 2 * j := by omega
    rw [ea]
    have e2 : rep (a + 2) [false, true, true, true] L
        = app [false, true, true, true, false, true, true, true] (rep a [false, true, true, true] L) := rfl
    have h2 := steps_seq trans h1 hs
    unfold barCfg at h3 ⊢
    rw [e2] at h3
    refine ⟨_, ?_, steps_seq trans h2 h3⟩
    omega

theorem enter_visits (j a b : Nat) (L W W' : Tape) (m : Nat) (h : Viss (j + 1) W W' m) :
    ∃ n, m ≤ n ∧ steps n (enterCfg a (b + 2 * j) L W) = some (barCfg (a + 2 * j) b L (tail W')) := by
  obtain ⟨V, m₁, m₂, hv, h, e⟩ := h
  obtain ⟨n1, hn1, h1⟩ := hv.2.2 (app [true, true, false, true, false, true, true, false]
    (rep (b + 2 * j) [true, true, true, false] (cons false (rep a [false, true, true, true] L))))
  obtain ⟨n2, hn2, h2⟩ := bar_visits j a b L V W' m₂ h hv.2.1
  exact ⟨_, by omega, steps_seq trans h1 h2⟩

/-- The bar used up with no word left. -/
theorem finish_even_ge (a : Nat) {Y : Tape} (hY : ZZ Y) (L : Tape) :
    ∃ n, steps n (barCfg (a + 1) 0 (cons false (cons true L)) (tail Y))
      = some ⟨L, cons true (cons true (tail (gT (a + 3) false .wait0 Y))), .C⟩ := by
  obtain ⟨X, rfl⟩ := hY
  exact ⟨_, (mark_out_even a L (cons false X)).trans
    (congrArg (fun T => some (⟨L, cons true (cons true (tail T)), St.C⟩ : Config))
      (z_rot' a (cons false (cons false (cons false (cons false X))))))⟩

/-- One word left of the bar: one more visit. -/
theorem finish_odd_ge (a : Nat) {V Y : Tape} {m : Nat} (h : Vis m V Y) (L : Tape) :
    ∃ n, m ≤ n ∧ steps n (barCfg (a + 1) 1 (cons false (cons true L)) (tail V))
      = some ⟨L, cons true (cons true (tail (gT (a + 3) true .mark Y))), .C⟩ := by
  obtain ⟨⟨X, rfl⟩, ⟨X', rfl⟩, h⟩ := h
  obtain ⟨n, hn, hs⟩ := h (app [true, true, false, true, false, true, false, true, true, false, true, true, true]
    (rep (a + 1) [false, true, true, true] (cons false (cons true L))))
  have h2 := (mark_out_odd a L (cons false X')).trans
    (congrArg (fun T => some (⟨L, cons true (cons true (tail T)), St.C⟩ : Config))
      (z_rot' a (cons true (cons false (cons true (cons false (cons true (cons false (cons false (cons false X'))))))))))
  refine ⟨_, ?_, steps_seq trans (mark_turn_odd a L (cons false X)) (steps_seq trans hs h2)⟩
  omega

/-- Visits that the part behind a gate of `n` words with the flag `f` gets while the marker crosses the gate. -/
def crossVisits (n : Nat) (f : Bool) : Nat := if f then (n + 1) / 2 else n / 2 + 1

set_option maxRecDepth 4000 in
/-- The marker over a gate of one word. -/
private theorem gate_cross_one (f : Bool) {Z Y : Tape} {m : Nat} (h : Vis m Z Y) :
    Vis m (Joint.mark.put (gT 1 f .none (app w Z))) (if f = true then gT 2 true .mark Y else gT 3 false .wait0 Y) := by
  obtain ⟨⟨X, rfl⟩, ⟨X', rfl⟩, h⟩ := h
  cases f with
  | false =>
    refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun L => ?_⟩
    obtain ⟨n, hn, hs⟩ := h (app [true, true, false, true, false, true, true, false, false, false, true, true, true, false, true] L)
    exact ⟨_, by omega, steps_seq trans (a := 29) rfl (steps_seq trans hs (b := 71) rfl)⟩
  | true =>
    refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun L => ?_⟩
    obtain ⟨n, hn, hs⟩ := h (app [true, true, false, true, false, true, false, true, true, false, true, true, true, false, true] L)
    exact ⟨_, by omega, steps_seq trans (a := 61) rfl (steps_seq trans hs (b := 35) rfl)⟩

/-- **The marker over a gate.**  The part behind loses its first word and gets `crossVisits n f` visits.  If length and
flag together are odd, the gate gains two words and the frontier waits behind it; otherwise it gains one word and the
marker stands behind it. -/
theorem gate_cross {n : Nat} (hn : 1 ≤ n) (f : Bool) {Z Y : Tape} {m : Nat} (hZ : ZZ Z)
    (h : Viss (crossVisits n f) Z Y m) :
    Vis m (Joint.mark.put (gT n f .none (app w Z)))
      (if (n % 2 = 1) = (f = true) then gT (n + 1) true .mark Y else gT (n + 2) false .wait0 Y) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn
  · obtain ⟨_, m₁, _, h', ⟨rfl, rfl⟩, rfl⟩ : Viss 1 Z Y m := by cases f <;> exact h
    cases f <;> exact gate_cross_one _ h'
  obtain ⟨X, rfl⟩ := hZ
  have hY : ZZ Y := h.zz ⟨X, rfl⟩
  have hc : (n % 2 = 1 ∧ f = false) ∨ (n % 2 = 0 ∧ f = true) ∨ (n % 2 = 0 ∧ f = false) ∨ (n % 2 = 1 ∧ f = true) := by
    cases f <;> simp <;> omega
  rcases hc with ⟨ho, rfl⟩ | ⟨ho, rfl⟩ | ⟨ho, rfl⟩ | ⟨ho, rfl⟩
  · -- flag 0, odd length: the frontier waits
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 3 := ⟨(n - 3) / 2, by omega⟩
    rw [ite_eq_right (by simp [ho])]
    refine ⟨⟨_, rfl⟩, gT_zz (by omega) _ _ _, fun L => ?_⟩
    have h1 := mark_in_0 (2 * j + 1) L X
    rw [show crossVisits (2 * j + 3) false = j + 1 + 1 by simp [crossVisits]; omega] at h
    obtain ⟨n2, hn2, h2⟩ := enter_visits (j + 1) 1 0 (cons false (cons true L)) _ _ m h
    rw [show 0 + 2 * (j + 1) = 2 * j + 1 + 1 by omega, show 1 + 2 * (j + 1) = (2 * j + 2) + 1 by omega] at h2
    obtain ⟨n3, h3⟩ := finish_even_ge (2 * j + 2) hY L
    exact ⟨_, by omega, steps_seq trans h1 (steps_seq trans h2 h3)⟩
  · -- flag 1, even length: the frontier waits
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 2 := ⟨(n - 2) / 2, by omega⟩
    rw [ite_eq_right (by simp [ho])]
    refine ⟨⟨_, rfl⟩, gT_zz (by omega) _ _ _, fun L => ?_⟩
    have h1 := mark_in_1 (2 * j) L X
    rw [show crossVisits (2 * j + 2) true = j + 1 by simp [crossVisits]; omega] at h
    obtain ⟨n2, hn2, h2⟩ := enter_visits j 2 0 (cons false (cons true L)) _ _ m h
    rw [show 0 + 2 * j = 2 * j by omega, show 2 + 2 * j = (2 * j + 1) + 1 by omega] at h2
    obtain ⟨n3, h3⟩ := finish_even_ge (2 * j + 1) hY L
    exact ⟨_, by omega, steps_seq trans h1 (steps_seq trans h2 h3)⟩
  · -- flag 0, even length: the marker goes on
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 2 := ⟨(n - 2) / 2, by omega⟩
    rw [ite_eq_left (by simp [ho])]
    refine ⟨⟨_, rfl⟩, gT_zz (by omega) _ _ _, fun L => ?_⟩
    have h1 := mark_in_0 (2 * j) L X
    rw [show crossVisits (2 * j + 2) false = j + 1 + 1 by simp [crossVisits]] at h
    obtain ⟨V, m₁, m₂, h4, ⟨_, m₃, _, h5, ⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h.split
    obtain ⟨n2, hn2, h2⟩ := enter_visits j 1 1 (cons false (cons true L)) _ _ _ h4
    rw [show 1 + 2 * j = 2 * j + 1 by omega] at h2
    obtain ⟨n3, hn3, h3⟩ := finish_odd_ge (2 * j) h5 L
    exact ⟨_, by omega, steps_seq trans h1 (steps_seq trans h2 h3)⟩
  · -- flag 1, odd length: the marker goes on
    obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 3 := ⟨(n - 3) / 2, by omega⟩
    rw [ite_eq_left (by simp [ho])]
    refine ⟨⟨_, rfl⟩, gT_zz (by omega) _ _ _, fun L => ?_⟩
    have h1 := mark_in_1 (2 * j + 1) L X
    rw [show crossVisits (2 * j + 3) true = j + 1 + 1 by simp [crossVisits]; omega] at h
    obtain ⟨V, m₁, m₂, h4, ⟨_, m₃, _, h5, ⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h.split
    obtain ⟨n2, hn2, h2⟩ := enter_visits j 2 1 (cons false (cons true L)) _ _ _ h4
    rw [show 1 + 2 * j = 2 * j + 1 by omega, show 2 + 2 * j = (2 * j + 1) + 1 by omega] at h2
    obtain ⟨n3, hn3, h3⟩ := finish_odd_ge (2 * j + 1) h5 L
    exact ⟨_, by omega, steps_seq trans h1 (steps_seq trans h2 h3)⟩

/-! ## The end of the tape -/

/-- What stands behind the last block.  0 to 6 are the seven tails of the counter; 7, 8 and 9 are the forms that the
marker leaves behind a block when four words are left in its loop, and 10 the short one that follows them. -/
def tailCells : Nat → List Bool
  | 0 => [false, true, true]
  | 1 => [false, false, true]
  | 2 => [false, false, true, true]
  | 3 => [false, false, false, true, true]
  | 4 => [false, true, false, false, true, true]
  | 5 => [false, false, false, false, true, true]
  | 6 => [false, false, true, true, true, true]
  | 7 => [false, true, false, false, true, true, true, true]
  | 8 => [false, false, false, false, true, true, true, true]
  | 9 => [false, false, true, true, true, true, true, true]
  | _ => [true, false, false, true, true]

/-- A block of `n` words at the end of the tape. -/
def eT (n i : Nat) : Tape := rep n w (app (tailCells i) blank)

theorem eT_zz {n : Nat} (hn : 1 ≤ n) (i : Nat) : ZZ (eT n i) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact ⟨_, rfl⟩

/-- One visit to the end: the new tail, and the words gained (0 or 1). -/
def endStep : Nat → Nat × Nat
  | 0 => (1, 0)
  | 1 => (2, 1)
  | 2 => (3, 0)
  | 3 => (4, 0)
  | 4 => (5, 0)
  | 5 => (6, 0)
  | 6 => (0, 1)
  | 7 => (8, 0)
  | 8 => (9, 0)
  | 9 => (10, 1)
  | _ => (4, 1)

set_option maxRecDepth 8000 in
theorem end_visit {n : Nat} (hn : 1 ≤ n) (i : Nat) : Vis 0 (eT n i) (eT (n + (endStep i).2) (endStep i).1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have key : Vis 0 (eT 1 i) (eT (1 + (endStep i).2) (endStep i).1) := by
    refine ⟨eT_zz (by omega) _, eT_zz (by omega) _, fun L => ?_⟩
    match i with
    | 0 => exact ⟨19, by omega, rfl⟩
    | 1 => exact ⟨51, by omega, rfl⟩
    | 2 => exact ⟨31, by omega, rfl⟩
    | 3 => exact ⟨43, by omega, rfl⟩
    | 4 => exact ⟨19, by omega, rfl⟩
    | 5 => exact ⟨35, by omega, rfl⟩
    | 6 => exact ⟨39, by omega, rfl⟩
    | 7 => exact ⟨19, by omega, rfl⟩
    | 8 => exact ⟨35, by omega, rfl⟩
    | 9 => exact ⟨47, by omega, rfl⟩
    | _ + 10 => exact ⟨71, by omega, rfl⟩
  have h := key.frames k
  have e : ∀ a i, rep k w (eT a i) = eT (k + a) i := fun a i => by rw [eT, eT, rep_add]
  rw [e, e] at h
  rw [show k + 1 + (endStep i).2 = k + (1 + (endStep i).2) by omega]
  exact h

/-! ## The marker at the end of the tape -/

/-- `q` laps of the marker's loop take at least `200 q^2` steps. -/
theorem loop_run_ge : ∀ (q a r : Nat) (L : Tape),
    ∃ n, 200 * (q * q) ≤ n ∧ steps n (loopCfg (a + 1) (5 * q + r) L) = some (loopCfg (a + 7 * q + 1) r L)
  | 0, a, r, L => ⟨0, by omega, by rw [show 5 * 0 + r = r by omega]; rfl⟩
  | q + 1, a, r, L => by
    obtain ⟨n1, hn1, h1⟩ : ∃ n, 400 * q + 200 ≤ n ∧
        steps n (loopCfg (a + 1) (5 * q + r + 5) L) = some (loopCfg (a + 8) (5 * q + r) L) := by
      generalize hk : 5 * q + r = k
      cases k with
      | zero => exact ⟨_, by omega, loop_last a L⟩
      | succ k => exact ⟨_, by omega, loop_lap a k L⟩
    obtain ⟨n2, hn2, h2⟩ := loop_run_ge q (a + 7) r L
    rw [show 5 * (q + 1) + r = 5 * q + r + 5 by omega, show a + 7 * (q + 1) + 1 = a + 7 + 7 * q + 1 by omega]
    have e : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
    exact ⟨n1 + n2, by rw [e]; omega, steps_seq trans h1 h2⟩

theorem marker_from_ge (W : Tape) (hW : ZZ W) (a k : Nat)
    (h : ∀ L, ∃ n, steps n ⟨cons true L, W, .B⟩ = some (loopCfg (a + 1) k L)) :
    Vis (200 * (k / 5 * (k / 5))) W (endForm (a + 7 * (k / 5)) (k % 5)) := by
  obtain ⟨Q, h2, hQ⟩ := loop_finish (a + 7 * (k / 5)) (k % 5) (Nat.mod_lt _ (by omega))
  refine ⟨hW, ?_, fun L => ?_⟩
  · unfold endForm; split <;> exact ⟨_, rfl⟩
  obtain ⟨n1, h1⟩ := h L
  obtain ⟨n3, hn3, h3⟩ := loop_run_ge (k / 5) a (k % 5) L
  rw [show 5 * (k / 5) + k % 5 = k from Nat.div_add_mod k 5] at h3
  obtain ⟨n4, h4⟩ := h2 L
  rw [← hQ]
  exact ⟨_, by omega, steps_seq trans h1 (steps_seq trans h3 h4)⟩

/-- The words that the block needs for the marker's loop, less one, for each of the seven tails. -/
def endNeed (i : Nat) : Nat := match i with
  | 0 => 5
  | 1 => 4
  | 2 => 4
  | 3 => 3
  | 4 => 2
  | 5 => 1
  | _ => 0

/-- **The marker at the end of the tape.** -/
theorem end_cross {n i k : Nat} (hi : i < 7) (hk : n = k + endNeed i) (h1 : 1 ≤ k) :
    Vis (200 * (k / 5 * (k / 5))) (Joint.mark.put (eT n i)) (endForm (7 - i + 7 * (k / 5)) (k % 5)) := by
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  subst hk
  have z : ∀ T, ZZ (Joint.mark.put T) := fun T => ⟨_, rfl⟩
  match i, hi with
  | 0, _ => exact marker_from_ge _ (z _) 7 (k + 1) fun L => ⟨_, loop_in_0 k L⟩
  | 1, _ => exact marker_from_ge _ (z _) 6 (k + 1) fun L => ⟨_, loop_in_1 k L⟩
  | 2, _ => exact marker_from_ge _ (z _) 5 (k + 1) fun L => ⟨_, loop_in_2 k L⟩
  | 3, _ => exact marker_from_ge _ (z _) 4 (k + 1) fun L => ⟨_, loop_in_3 k L⟩
  | 4, _ => exact marker_from_ge _ (z _) 3 (k + 1) fun L => ⟨_, loop_in_4 k L⟩
  | 5, _ => exact marker_from_ge _ (z _) 2 (k + 1) fun L => ⟨_, loop_in_5 k L⟩
  | 6, _ => exact marker_from_ge _ (z _) 1 (k + 1) fun L => ⟨_, loop_in_6 k L⟩

/-! ## One cycle -/

/-- The start form of the cycle with the part `Y` behind the first gate. -/
def startOf (Y : Tape) : Config :=
  ⟨cons true (cons false (cons true (cons true (rep 189 [false, true, true, true] blank)))),
    app [false, false, true, true, true, false] (rep 633 w (cons false Y)), .B⟩

theorem gate_visits {n : Nat} (hn : 1 ≤ n) : ∀ (t : Nat) (Y Y' : Tape) (m : Nat), Viss t Y Y' m → ZZ Y →
    Viss (2 * t) (gT n true .none Y) (gT n true .none Y') m
  | 0, _, _, _, ⟨h1, h2⟩, _ => ⟨by rw [h1], h2⟩
  | t + 1, _, _, _, ⟨_, m₁, m₂, hv, h, e⟩, hz =>
    ⟨_, 0, m₁ + m₂, gate_clear hn _ hz, ⟨_, m₁, m₂, gate_pass hn hv, gate_visits hn t _ _ _ h hv.2.1, rfl⟩, by omega⟩

set_option maxRecDepth 20000 in
/-- **One cycle** (`cycle` of `Cycle.lean`, with a lower bound for its steps). -/
theorem cycle_ge {Y Z Z' Y' : Tape} {m₁ m₂ m₃ : Nat} (hZ : ZZ Z) (hY : ZZ Y) (h1 : Vis m₁ Y (app w Z))
    (h2 : Viss 317 Z Z' m₂) (h3 : Viss 46 (Joint.mark.put Z') Y' m₃) :
    ∃ n, m₁ + m₂ + m₃ ≤ n ∧ steps n (startOf Y) = some (startOf Y') := by
  obtain ⟨R, rfl⟩ := hY
  obtain ⟨X, rfl⟩ := hZ
  -- first visit: the waiting frontier at the front passes one visit on
  have a1 := top_in (cons true (cons false (rep 632 w (cons false (cons false (cons false R))))))
  obtain ⟨n2, hn2, a2⟩ := (gate_pass (n := 634) (by omega) h1).2.2
    (cons false (cons true (cons false (cons true (cons true (rep 189 [false, true, true, true] blank))))))
  have a3 := top_turn (cons false (cons true (cons false (rep 633 w (cons false (cons true
    (app [false, true, false, false, false] X)))))))
  -- second visit: the marker over the first gate
  have c := gate_cross (n := 633) (by omega) true ⟨X, rfl⟩ h2
  rw [ite_eq_left (by simp)] at c
  obtain ⟨n4, hn4, a4⟩ := c.2.2 (cons false (cons true (cons true (cons false (rep 187 [true, true, true, false]
    (cons false (rep 2 [false, true, true, true] blank)))))))
  have a5 := top_lend (cons true (cons false (rep 632 w (cons false (cons true
      (app [false, true, false, true, false] Z'))))))
  -- 92 more visits
  have hZ' := h2.zz ⟨X, rfl⟩
  obtain ⟨V, k₁, k₂, h4, h5, rfl⟩ := h3
  have h6 : Viss 92 (gT 633 true .mark Z') (gT 633 true .none Y') (k₁ + k₂) :=
    ⟨_, 0, k₁ + k₂, gate_clear (by omega) _ hZ', ⟨_, k₁, k₂, gate_mark (by omega) h4,
      gate_visits (by omega) 45 _ _ _ h5 h4.2.1, rfl⟩, by omega⟩
  obtain ⟨n6, hn6, a6⟩ := enter_visits 91 4 3 blank _ _ _ h6
  obtain ⟨R', rfl⟩ := h5.zz h4.2.1
  have a7 := top_reset (cons false R')
  have a8 := steps_seq trans a1 (steps_seq trans a2 (steps_seq trans a3 (steps_seq trans a4
    (steps_seq trans a5 (steps_seq trans a6 a7)))))
  refine ⟨_, ?_, a8.trans ?_⟩
  · omega
  · exact congrArg some (congrArg (fun T => (⟨_, T, St.B⟩ : Config))
      (congrArg (app [false, false, true, true, true, false]) (z_rot' 630 (cons false (cons false R')))))

end H104920
