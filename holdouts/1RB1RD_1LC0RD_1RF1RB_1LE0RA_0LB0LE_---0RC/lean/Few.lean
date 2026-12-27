import DMMap
import TM.History

/-!
# Few solid starts lead to a halt

DeepMind's map `DM.next` on the states `C k a b`, with its long rows done at once (`turn`), from the tape `C 0 a 0` with one block of `a` ones.
The inner recursion `drainB` is taken apart: `D k b w` stands for a drain that is still going on and will end in a state `C k _ _`.

Take two starts `a < a'` whose runs make the same kinds of turns (`kind`, six kinds).  Then `k` is always equal in both, `a` (or `w`) is smaller in
the first run and `b` is not larger (`Ord`).  A halt fixes the number that differs, so the two runs cannot both halt (`ord_step`).

`few`: of all `a`, fewer than `7^(R + 1)` halt within `R + 1` turns.  `never`: a start that never halts in turns runs for ever on the machine.
-/

set_option autoImplicit false

namespace H135376.Few

open TM TM.History

/-! ## Turns -/

/-- A state of the map, or a drain on its way to a state `C k _ _`. -/
inductive T
  | C (k a b : Nat)
  | D (k b w : Nat)

/-- The turn from `C k 2 b`. -/
def two (k b : Nat) : T :=
  if b % 2 = 1 then .C (k + 1) (b + 1) 0 else if b = 2 then .C 0 (5 * k + 6) 1 else .C (k + 1) (b - 3) 1

/-- What is left when an odd `a` has been divided by 6. -/
def rest (k r b : Nat) : Option T :=
  if r = 1 then (if b < 2 then none else some (.D 0 (b - 2) (5 * k + 7)))
  else if r = 3 then some (.C 0 (5 * k + b + 6) 0)
  else some (.C 0 (5 * k + 6) (b + 1))

/-- A drain with odd `b ≥ 7`, `q = (b - 7) / 2`. -/
def drain (k q w : Nat) : T :=
  if q % 3 = 0 then .C k (6 * (q / 3) + w + 7) 0
  else if q % 3 = 1 then .C k (5 * (q / 3) + w + 6) (q / 3 + 2)
  else .D k (q / 3) (5 * (q / 3) + w + 12)

def turn : T → Option T
  | .C k a b =>
    if a = 0 then none
    else if a % 2 = 0 then
      (if b = 0 then some (.C 0 (5 * (k + (a / 2 - 1)) + 6) 0)
      else if a = 2 then some (two k b) else some (.D (k + 1) b (a - 3)))
    else rest (k + a / 6) (a % 6) (b + a / 6)
  | .D k b w =>
    if b = 0 then some (.C k (w + 1) 0)
    else if b % 2 = 0 then some (.C k (5 * (b / 2 - 1) + w + 6) 0)
    else if b = 1 then some (.C k (w + 1) 0)
    else if b = 3 then some (.C k (w + 1) 1)
    else if b = 5 then none
    else some (drain k (b / 2 - 3) w)

/-! ## The machine follows the turns -/

/-- A run of the machine from one state to another, of at least one step. -/
abbrev Go (x y : State) : Prop := Plus (enc x) (enc y)

theorem Go.seq {x y z : State} (h : Go x y) (h' : Go y z) : Go x z := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'
  exact ⟨n + (m + 1), by rw [show n + (m + 1) + 1 = (n + 1) + (m + 1) by omega]; exact steps_seq _ h h'⟩

theorem go {k a b : Nat} {y : State} (e : next (.C k a b) = some y) : Go (.C k a b) y := by
  have s := step_state k a b; rw [e] at s; exact s

/-- `i` sweeps over an odd block, each of which takes 6 from `a`. -/
theorem six (r : Nat) (hr : r % 2 = 1) (i : Nat) : ∀ k b y, Go (.C (k + i) r (b + i)) y → Go (.C k (r + 6 * i) b) y := by
  induction i with
  | zero => intro k b y h; exact h
  | succ i ih =>
    intro k b y h
    have e : next (.C k (r + 6 * (i + 1)) b) = some (.C (k + 1) (r + 6 * i) (b + 1)) := by
      simp only [next]
      simp (disch := omega) only [ite_eq_right]
      rw [show r + 6 * (i + 1) - 6 = r + 6 * i by omega]
    refine (go e).seq (ih _ _ _ ?_)
    rw [show k + 1 + i = k + (i + 1) by omega, show b + 1 + i = b + (i + 1) by omega]; exact h

/-- Sweeps over an even block with nothing behind it. -/
theorem even (i : Nat) : ∀ k, Go (.C k (2 * i + 2) 0) (.C 0 (5 * (k + i) + 6) 0) := by
  induction i with
  | zero => intro k; exact go rfl
  | succ i ih =>
    intro k
    have d : drainB 0 (2 * i + 1) = some (2 * i + 2, 0) := by rw [drainB]; rfl
    have e : next (.C k (2 * (i + 1) + 2) 0) = some (.C (k + 1) (2 * i + 2) 0) := by
      simp only [next]
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show 2 * (i + 1) + 2 - 3 = 2 * i + 1 by omega, d]
    have h := (go e).seq (ih (k + 1))
    rwa [show k + 1 + i = k + (i + 1) by omega] at h

/-- A result of `drainB` as a state. -/
abbrev res (k : Nat) (o : Option (Nat × Nat)) : Option State := o.map fun p => .C k p.1 p.2

theorem next_two (k b : Nat) : ∃ k' a' b', two k b = .C k' a' b' ∧ next (.C k 2 b) = (if b = 0 then next (.C k 2 b) else some (.C k' a' b')) := by
  by_cases h : b = 0
  · subst h; exact ⟨_, _, _, rfl, rfl⟩
  · simp only [ite_eq_right h, two, next]
    by_cases p : b % 2 = 1
    · exact ⟨_, _, _, ite_eq_left p, by simp [p]⟩
    · by_cases q : b = 2
      · subst q; exact ⟨_, _, _, rfl, rfl⟩
      · exact ⟨k + 1, b - 3, 1, by rw [ite_eq_right p, ite_eq_right q], by simp [q, show b % 2 = 0 by omega]⟩

theorem next_even {a : Nat} (k b : Nat) (h : a % 2 = 0) (h' : 4 ≤ a) : next (.C k a b) = res (k + 1) (drainB b (a - 3)) := by
  simp only [next]
  rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
  cases drainB b (a - 3) <;> rfl

theorem next_one {b : Nat} (k : Nat) (h : 2 ≤ b) : next (.C k 1 b) = res 0 (drainB (b - 2) (5 * k + 7)) := by
  have e : next (.C k 1 b) = if b = 0 then none else if b = 1 then none else
      match drainB (b - 2) (5 * k + 7) with | some (a', b') => some (.C 0 a' b') | none => none := rfl
  rw [e, ite_eq_right (by omega), ite_eq_right (by omega)]
  cases drainB (b - 2) (5 * k + 7) <;> rfl

/-- `x` is on the tape: a state itself, or a drain that a state has started. -/
def At (c : Config) : T → Prop
  | .C k a b => c = enc (.C k a b)
  | .D k b w => ∀ y, res k (drainB b w) = some y → Plus c (enc y)

/-- A turn from a state: the machine runs at least one step, or a drain starts. -/
theorem link_C {k a b : Nat} {y : T} (e : turn (.C k a b) = some y) :
    (∃ k' a' b', y = .C k' a' b' ∧ Go (.C k a b) (.C k' a' b')) ∨ ∃ k' b' w', y = .D k' b' w' ∧ At (enc (.C k a b)) y := by
  simp only [turn] at e
  by_cases a0 : a = 0
  · rw [ite_eq_left a0] at e; cases e
  rw [ite_eq_right a0] at e
  by_cases p : a % 2 = 0
  · rw [ite_eq_left p] at e
    by_cases b0 : b = 0
    · rw [ite_eq_left b0] at e; cases e; subst b0
      have g := even (a / 2 - 1) k
      rw [show 2 * (a / 2 - 1) + 2 = a by omega] at g
      exact .inl ⟨_, _, _, rfl, g⟩
    rw [ite_eq_right b0] at e
    by_cases a2 : a = 2
    · rw [ite_eq_left a2] at e; cases e; subst a2
      obtain ⟨k', a', b', h, h'⟩ := next_two k b
      rw [ite_eq_right b0] at h'
      exact .inl ⟨_, _, _, h, go h'⟩
    · rw [ite_eq_right a2] at e; cases e
      exact .inr ⟨_, _, _, rfl, fun y h => go ((next_even k b p (by omega)).trans h)⟩
  · rw [ite_eq_right p] at e
    have g := fun y => six (a % 6) (by omega) (a / 6) k b y
    rw [show a % 6 + 6 * (a / 6) = a by omega] at g
    simp only [rest] at e
    by_cases r1 : a % 6 = 1
    · rw [ite_eq_left r1] at e
      by_cases b2 : b + a / 6 < 2
      · rw [ite_eq_left b2] at e; cases e
      · rw [ite_eq_right b2] at e; cases e
        exact .inr ⟨_, _, _, rfl, fun y h => g y (by rw [r1]; exact go ((next_one _ (by omega)).trans h))⟩
    rw [ite_eq_right r1] at e
    by_cases r3 : a % 6 = 3
    · rw [ite_eq_left r3] at e; cases e
      exact .inl ⟨_, _, _, rfl, g _ (by rw [r3]; exact go rfl)⟩
    · rw [ite_eq_right r3] at e; cases e
      exact .inl ⟨_, _, _, rfl, g _ (by rw [show a % 6 = 5 by omega]; exact go rfl)⟩

/-- A turn of a drain: it ends in a state, or goes on with a smaller `b`. -/
theorem link_D {k b w : Nat} {y : T} (e : turn (.D k b w) = some y) :
    (∃ a' b', y = .C k a' b' ∧ drainB b w = some (a', b')) ∨ ∃ b' w', y = .D k b' w' ∧ b' < b ∧ drainB b w = drainB b' w' := by
  simp only [turn] at e
  rw [drainB]
  by_cases p : b % 2 = 0
  · rw [ite_eq_left p]
    by_cases b0 : b = 0
    · rw [ite_eq_left b0] at e; cases e; exact .inl ⟨_, _, rfl, ite_eq_left b0⟩
    · rw [ite_eq_right b0, ite_eq_left p] at e; cases e; exact .inl ⟨_, _, rfl, ite_eq_right b0⟩
  rw [ite_eq_right (by omega), ite_eq_right p] at e
  rw [ite_eq_right p]
  by_cases b1 : b = 1
  · rw [ite_eq_left b1] at e; cases e; exact .inl ⟨_, _, rfl, ite_eq_left b1⟩
  rw [ite_eq_right b1] at e ⊢
  by_cases b3 : b = 3
  · rw [ite_eq_left b3] at e; cases e; exact .inl ⟨_, _, rfl, ite_eq_left b3⟩
  rw [ite_eq_right b3] at e ⊢
  by_cases b5 : b = 5
  · rw [ite_eq_left b5] at e; cases e
  rw [ite_eq_right b5] at e ⊢
  cases e
  simp only [drain]
  by_cases q0 : (b / 2 - 3) % 3 = 0
  · rw [ite_eq_left q0, ite_eq_left q0]; exact .inl ⟨_, _, rfl, rfl⟩
  rw [ite_eq_right q0, ite_eq_right q0]
  by_cases q1 : (b / 2 - 3) % 3 = 1
  · rw [ite_eq_left q1, ite_eq_left q1]; exact .inl ⟨_, _, rfl, rfl⟩
  · rw [ite_eq_right q1, ite_eq_right q1]; exact .inr ⟨_, _, rfl, by omega, rfl⟩

/-- The state halts in some number of turns. -/
def Ever (x : T) : Prop := ∃ R, Ends turn R x

theorem live {x : T} (h : ¬ Ever x) : ∃ y, turn x = some y ∧ ¬ Ever y := by
  cases e : turn x with
  | none => exact absurd ⟨0, e⟩ h
  | some y => exact ⟨y, rfl, fun ⟨R, g⟩ => h ⟨R + 1, .inr ⟨y, e, g⟩⟩⟩

theorem exit_drain (n : Nat) : ∀ (c : Config) (k b w : Nat), b ≤ n → At c (.D k b w) → ¬ Ever (.D k b w) →
    ∃ a' b', Plus c (enc (.C k a' b')) ∧ ¬ Ever (.C k a' b') := by
  induction n with
  | zero =>
    intro c k b w h g v
    obtain ⟨y, e, v'⟩ := live v
    rcases link_D e with ⟨a', b', rfl, h'⟩ | ⟨b', w', _, h', _⟩
    · exact ⟨a', b', g _ (by rw [h']; rfl), v'⟩
    · omega
  | succ n ih =>
    intro c k b w h g v
    obtain ⟨y, e, v'⟩ := live v
    rcases link_D e with ⟨a', b', rfl, h'⟩ | ⟨b', w', rfl, h', e'⟩
    · exact ⟨a', b', g _ (by rw [h']; rfl), v'⟩
    · refine ih c k b' w' (by omega) (fun y hy => g y ?_) v'
      rw [e']; exact hy

theorem onward {k a b : Nat} (v : ¬ Ever (.C k a b)) : ∃ k' a' b', Go (.C k a b) (.C k' a' b') ∧ ¬ Ever (.C k' a' b') := by
  obtain ⟨y, e, v'⟩ := live v
  rcases link_C e with ⟨k', a', b', rfl, g⟩ | ⟨k', b', w', rfl, g⟩
  · exact ⟨k', a', b', g, v'⟩
  · obtain ⟨a', b', g, v⟩ := exit_drain _ _ _ _ _ (Nat.le_refl _) g v'
    exact ⟨k', a', b', g, v⟩

/-- **A start that never halts in turns runs for ever**, so every start that halts is counted in `few` for some `R`. -/
theorem never (n : Nat) : ∀ k a b, ¬ Ever (.C k a b) → ∃ m c, n ≤ m ∧ steps m (enc (.C k a b)) = some c := by
  induction n with
  | zero => intro k a b _; exact ⟨0, _, Nat.le_refl _, rfl⟩
  | succ n ih =>
    intro k a b v
    obtain ⟨k', a', b', ⟨i, g⟩, v'⟩ := onward v
    obtain ⟨m, c, h, h'⟩ := ih k' a' b' v'
    exact ⟨i + 1 + m, c, by omega, steps_seq _ g h'⟩

/-! ## Two states in order -/

/-- The second number `b` is smaller in the first run, or 0 or 1 in both. -/
abbrev Low (b b' : Nat) : Prop := b < b' ∨ (b = b' ∧ b ≤ 1)

/-- The first state below the second. -/
inductive Ord : T → T → Prop
  | C {k a a' b b'} : a < a' → Low b b' → Ord (.C k a b) (.C k a' b')
  | D {k b b' w w'} : Low b b' → w < w' → Ord (.D k b w) (.D k b' w')

/-- The kind of a turn. -/
def kind : T → Nat
  | .C _ a b => if a = 0 then 5 else if a % 2 = 0 then (if b = 0 then 0 else if a ≤ 2 then 1 else 2) else if a = 1 ∧ b < 2 then 1 else 3 + a % 6 / 2
  | .D _ b _ => if b % 2 = 0 then 0 else if b = 5 then 4 else 1 + b / 2 % 3

theorem kind_lt (x : T) : kind x < 6 := by
  cases x <;> simp only [kind] <;> repeat' split
  all_goals omega

/-- One turn keeps the order, and not both runs halt. -/
def Keeps (x y : T) : Prop :=
  (turn x = none → turn y = none → False) ∧ ∀ x' y', turn x = some x' → turn y = some y' → Ord x' y'

theorem keep {x y x' y' : T} (hx : turn x = some x') (hy : turn y = some y') (o : Ord x' y') : Keeps x y := by
  refine ⟨fun h => ?_, fun a b h h' => ?_⟩
  · rw [hx] at h; cases h
  · rw [hx] at h; rw [hy] at h'; cases h; cases h'; exact o

theorem one_halts {x y y' : T} (hx : turn x = none) (hy : turn y = some y') : Keeps x y := by
  refine ⟨fun _ h => ?_, fun a b h _ => ?_⟩
  · rw [hy] at h; cases h
  · rw [hx] at h; cases h

theorem t_even (k i : Nat) : turn (.C k (2 * i + 2) 0) = some (.C 0 (5 * (k + i) + 6) 0) := by
  simp only [turn]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left trivial, show (2 * i + 2) / 2 - 1 = i by omega]
theorem t_two (k b : Nat) (h : b ≠ 0) : turn (.C k 2 b) = some (two k b) := by
  have e : turn (.C k 2 b) = if b = 0 then some (.C 0 (5 * (k + 0) + 6) 0) else some (two k b) := rfl
  rw [e, ite_eq_right h]
theorem t_drain {a : Nat} (k b : Nat) (p : a % 2 = 0) (h : 2 < a) (h' : b ≠ 0) : turn (.C k a b) = some (.D (k + 1) b (a - 3)) := by
  simp only [turn]
  rw [ite_eq_right (by omega), ite_eq_left p, ite_eq_right h', ite_eq_right (by omega)]
theorem t_odd (k r i b : Nat) (h : r % 2 = 1) (h' : r < 6) : turn (.C k (r + 6 * i) b) = rest (k + i) r (b + i) := by
  simp only [turn]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), show (r + 6 * i) / 6 = i by omega, show (r + 6 * i) % 6 = r by omega]
theorem r_one {k b : Nat} (h : 2 ≤ b) : rest k 1 b = some (.D 0 (b - 2) (5 * k + 7)) := by
  have e : rest k 1 b = if b < 2 then none else some (.D 0 (b - 2) (5 * k + 7)) := rfl
  rw [e, ite_eq_right (by omega)]

theorem step_odd {k a a' b b' r : Nat} (h : a < a') (hb : Low b b') (r1 : r % 2 = 1) (r6 : r < 6) (ha : a % 6 = r) (ha' : a' % 6 = r)
    (z : ¬ (a = 1 ∧ b < 2)) : Keeps (.C k a b) (.C k a' b') := by
  obtain ⟨i, rfl⟩ : ∃ i, a = r + 6 * i := ⟨a / 6, by omega⟩
  obtain ⟨i', rfl⟩ : ∃ i, a' = r + 6 * i := ⟨a' / 6, by omega⟩
  have e := t_odd k r i b r1 r6
  have e' := t_odd k r i' b' r1 r6
  rcases (by omega : r = 1 ∨ r = 3 ∨ r = 5) with rfl | rfl | rfl
  · rw [r_one (by omega)] at e'
    by_cases q : b + i < 2
    · exact one_halts (e.trans (ite_eq_left q)) e'
    · rw [r_one (by omega)] at e
      exact keep e e' (.D (by omega) (by omega))
  · exact keep e e' (.C (by omega) (by omega))
  · exact keep e e' (.C (by omega) (by omega))

theorem d_even (k i w : Nat) : turn (.D k (2 * i + 2) w) = some (.C k (5 * i + w + 6) 0) := by
  simp only [turn]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show (2 * i + 2) / 2 - 1 = i by omega]
theorem d_odd (k q w : Nat) : turn (.D k (2 * q + 7) w) = some (drain k q w) := by
  simp only [turn]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    show (2 * q + 7) / 2 - 3 = q by omega]
theorem q_zero (k i w : Nat) : drain k (3 * i) w = .C k (6 * i + w + 7) 0 := by
  simp only [drain]; rw [ite_eq_left (by omega), show 3 * i / 3 = i by omega]
theorem q_one (k i w : Nat) : drain k (3 * i + 1) w = .C k (5 * i + w + 6) (i + 2) := by
  simp only [drain]; rw [ite_eq_right (by omega), ite_eq_left (by omega), show (3 * i + 1) / 3 = i by omega]
theorem q_two (k i w : Nat) : drain k (3 * i + 2) w = .D k i (5 * i + w + 12) := by
  simp only [drain]; rw [ite_eq_right (by omega), ite_eq_right (by omega), show (3 * i + 2) / 3 = i by omega]

theorem d_one (k i w : Nat) : turn (.D k (6 * i + 1) w) = some (.C k (6 * i + w + 1) 0) := by
  cases i with
  | zero => show some (T.C k (w + 1) 0) = _; rw [show 6 * 0 + w + 1 = w + 1 by omega]
  | succ i =>
    have h := d_odd k (3 * i) w
    rw [q_zero, show 2 * (3 * i) + 7 = 6 * (i + 1) + 1 by omega] at h
    rw [h, show 6 * i + w + 7 = 6 * (i + 1) + w + 1 by omega]
theorem d_three (k i w : Nat) : turn (.D k (6 * i + 3) w) = some (.C k (5 * i + w + 1) (i + 1)) := by
  cases i with
  | zero => show some (T.C k (w + 1) 1) = _; rw [show 5 * 0 + w + 1 = w + 1 by omega]
  | succ i =>
    have h := d_odd k (3 * i + 1) w
    rw [q_one, show 2 * (3 * i + 1) + 7 = 6 * (i + 1) + 3 by omega] at h
    rw [h, show 5 * i + w + 6 = 5 * (i + 1) + w + 1 by omega]
theorem d_five (k i w : Nat) : turn (.D k (6 * i + 11) w) = some (.D k i (5 * i + w + 12)) := by
  have h := d_odd k (3 * i + 2) w
  rwa [q_two, show 2 * (3 * i + 2) + 7 = 6 * i + 11 by omega] at h

/-- One turn of a drain keeps the order. -/
theorem step_drain {k b b' w w' : Nat} (hb : Low b b') (hw : w < w') (hk : kind (.D k b w) = kind (.D k b' w')) : Keeps (.D k b w) (.D k b' w') := by
  simp only [kind] at hk
  by_cases p : b % 2 = 0
  · have p' : b' % 2 = 0 := by
      rw [ite_eq_left p] at hk
      repeat' split at hk
      all_goals omega
    by_cases z : b = 0
    · subst z
      by_cases z' : b' = 0
      · subst z'; exact keep rfl rfl (.C (by omega) (.inr ⟨rfl, by omega⟩))
      · obtain ⟨i, rfl⟩ : ∃ i, b' = 2 * i + 2 := ⟨b' / 2 - 1, by omega⟩
        exact keep rfl (d_even _ _ _) (.C (by omega) (.inr ⟨rfl, by omega⟩))
    · obtain ⟨i, rfl⟩ : ∃ i, b = 2 * i + 2 := ⟨b / 2 - 1, by omega⟩
      obtain ⟨i', rfl⟩ : ∃ i, b' = 2 * i + 2 := ⟨b' / 2 - 1, by omega⟩
      exact keep (d_even _ _ _) (d_even _ _ _) (.C (by omega) (.inr ⟨rfl, by omega⟩))
  · rw [ite_eq_right p] at hk
    by_cases f : b = 5
    · have : b' = 5 := by
        rw [ite_eq_left f] at hk
        repeat' split at hk
        all_goals omega
      omega
    · have g : b' % 2 = 1 ∧ b' ≠ 5 ∧ b / 2 % 3 = b' / 2 % 3 := by
        rw [ite_eq_right f] at hk
        repeat' split at hk
        all_goals omega
      rcases (by omega : b % 6 = 1 ∨ b % 6 = 3 ∨ b % 6 = 5) with e | e | e
      · obtain ⟨i, rfl⟩ : ∃ i, b = 6 * i + 1 := ⟨b / 6, by omega⟩
        obtain ⟨i', rfl⟩ : ∃ i, b' = 6 * i + 1 := ⟨b' / 6, by omega⟩
        exact keep (d_one _ _ _) (d_one _ _ _) (.C (by omega) (.inr ⟨rfl, by omega⟩))
      · obtain ⟨i, rfl⟩ : ∃ i, b = 6 * i + 3 := ⟨b / 6, by omega⟩
        obtain ⟨i', rfl⟩ : ∃ i, b' = 6 * i + 3 := ⟨b' / 6, by omega⟩
        exact keep (d_three _ _ _) (d_three _ _ _) (.C (by omega) (by omega))
      · obtain ⟨i, rfl⟩ : ∃ i, b = 6 * i + 11 := ⟨b / 6 - 1, by omega⟩
        obtain ⟨i', rfl⟩ : ∃ i, b' = 6 * i + 11 := ⟨b' / 6 - 1, by omega⟩
        exact keep (d_five _ _ _) (d_five _ _ _) (.D (by omega) (by omega))

theorem ord_step {x y : T} (o : Ord x y) (hk : kind x = kind y) : Keeps x y := by
  cases o with
  | @D k b b' w w' hb hw => exact step_drain hb hw hk
  | @C k a a' b b' ha hb =>
    simp only [kind] at hk
    by_cases a0 : a = 0
    · subst a0
      rw [ite_eq_left rfl] at hk
      have g : a' % 6 = 5 := by
        repeat' split at hk
        all_goals omega
      obtain ⟨i, rfl⟩ : ∃ i, a' = 5 + 6 * i := ⟨a' / 6, by omega⟩
      exact one_halts rfl (t_odd k 5 i b' rfl (by omega))
    rw [ite_eq_right a0, ite_eq_right (show ¬ a' = 0 by omega)] at hk
    by_cases p : a % 2 = 0
    · rw [ite_eq_left p] at hk
      by_cases b0 : b = 0
      · have g : a' % 2 = 0 ∧ b' = 0 := by
          rw [ite_eq_left b0] at hk
          repeat' split at hk
          all_goals omega
        obtain ⟨g, rfl⟩ := g
        subst b0
        obtain ⟨i, rfl⟩ : ∃ i, a = 2 * i + 2 := ⟨a / 2 - 1, by omega⟩
        obtain ⟨i', rfl⟩ : ∃ i, a' = 2 * i + 2 := ⟨a' / 2 - 1, by omega⟩
        exact keep (t_even _ _) (t_even _ _) (.C (by omega) (.inr ⟨rfl, by omega⟩))
      · have g : a' % 2 = 0 ∧ 2 < a := by
          rw [ite_eq_right b0] at hk
          repeat' split at hk
          all_goals omega
        exact keep (t_drain k b p g.2 b0) (t_drain k b' g.1 (by omega) (by omega)) (.D hb (by omega))
    · rw [ite_eq_right p] at hk
      by_cases z : a = 1 ∧ b < 2
      · obtain ⟨rfl, z⟩ := z
        have g : a' = 2 ∧ b' ≠ 0 := by
          rw [ite_eq_left ⟨rfl, z⟩] at hk
          repeat' split at hk
          all_goals omega
        obtain ⟨rfl, g⟩ := g
        have e : turn (.C k 1 b) = none := (t_odd k 1 0 b rfl (by omega)).trans (ite_eq_left z)
        exact one_halts e (t_two k b' g)
      · have g : a' % 2 = 1 ∧ a % 6 / 2 = a' % 6 / 2 := by
          rw [ite_eq_right z] at hk
          repeat' split at hk
          all_goals omega
        exact step_odd (r := a % 6) ha hb (by omega) (by omega) rfl (by omega) z

theorem ord_irr {x : T} : ¬ Ord x x := by
  intro h; cases h <;> omega

/-! ## Few starts -/

/-- **Few starts halt.**  Of all `a`, fewer than `7^(R + 1)` halt from `C 0 a 0` within `R + 1` turns. -/
theorem few (R : Nat) : ∃ L : List Nat, L.length < 7 ^ (R + 1) ∧ ∀ a, Ends turn R (.C 0 a 0) → a ∈ L := by
  obtain ⟨l, hl, L, a, b⟩ := count_all (turn := turn) Ord ord_irr kind_lt ord_step R (fun x => ∃ a, x = .C 0 a 0) (by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact .inr (.inl (.C h (.inr ⟨rfl, by omega⟩)))
    · exact .inl (by rw [h])
    · exact .inr (.inr (.C h (.inr ⟨rfl, by omega⟩))))
  refine ⟨L.map fun | .C _ a _ => a | _ => 0, by simp only [List.length_map]; exact Nat.lt_of_le_of_lt a hl, fun a h => ?_⟩
  exact List.mem_map.2 ⟨_, b _ ⟨⟨a, rfl⟩, h⟩, rfl⟩

/-- **Starts that never halt.**  `C 0 11 b` becomes `C 0 11 (b + 2)`, for every `b`. -/
theorem eleven : ∀ R b, ¬ Ends turn R (.C 0 11 b)
  | 0, b, h => by cases h
  | R + 1, b, h => by
    rcases h with h | ⟨z, e, h⟩
    · cases h
    · cases e; exact eleven R (b + 2) h

#print axioms few
#print axioms eleven
#print axioms never

end H135376.Few
