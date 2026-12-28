import TM.Basic

/-!
# Few starts halt, when two starts with the same history stay in order

A walk goes from state to state in turns and halts at some of them.  Two different starts can be in order (`Rel`), and two states in order
that make the same kind of turn go to states in order again.  Two states in order never both halt at the same kind of turn.  So two starts with the same history of
turns cannot both halt, and there are at most as many halting starts as histories (`count`).

Some turns are doublings (`Dbl`).  A round is a row of doublings and the turn after it.  A row is one entry of the history: below the
size `2^m` it is shorter than `m`.  So with `K` kinds of other turns, and a round that makes the size less than `2^g` times larger, fewer than
`(K (m + g R) + 1)^(R + 1)` starts below the size `2^m` halt within `R + 1` rounds.

Used by `lean/Few.lean` of 1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB, 1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD,
1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA, 1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA, 1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB,
1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB, 1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA,
1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC, 1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC,
1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC and 1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD,
1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA, 1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---, 1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE,
1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE and 1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD; by
`holdouts/F10-doubling/lean/Few.lean`, 1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF and
1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC, where the states are lists that grow; and by `PairWalk.lean` and `HalvingWalk.lean`.
-/

namespace TM.History

variable {α : Type}

/-- `r` doublings from `x` lead to `y`, which does not double. -/
inductive Run (turn : α → Option α) (Dbl : α → Prop) : Nat → α → α → Prop
  | stop {x} : ¬ Dbl x → Run turn Dbl 0 x x
  | go {r x y z} : Dbl x → turn x = some y → Run turn Dbl r y z → Run turn Dbl (r + 1) x z

/-- `x` halts within `R + 1` rounds.  A round is a row of doublings and the turn after it. -/
def Stops (turn : α → Option α) (Dbl : α → Prop) : Nat → α → Prop
  | 0, x => ∃ r y, Run turn Dbl r x y ∧ turn y = none
  | R + 1, x => ∃ r y, Run turn Dbl r x y ∧ (turn y = none ∨ ∃ z, turn y = some z ∧ Stops turn Dbl R z)

/-- What the count needs.  `Good` holds for all states of the walk. -/
structure Walk (turn : α → Option α) (Dbl Good : α → Prop) (Rel : α → α → Prop) (size kind : α → Nat) (K g : Nat) : Prop where
  good : ∀ {x y}, Good x → turn x = some y → Good y
  irr : ∀ {x}, ¬ Rel x x
  kind_lt : ∀ {x}, kind x < K
  halt : ∀ {x y}, Good x → Good y → Rel x y → kind x = kind y → turn x = none → turn y = none → False
  dbl : ∀ {x y x' y'}, Good x → Good y → Rel x y → Dbl x → Dbl y → turn x = some x' → turn y = some y' → Rel x' y'
  keep : ∀ {x y x' y'}, Good x → Good y → Rel x y → ¬ Dbl x → ¬ Dbl y → kind x = kind y → turn x = some x' → turn y = some y' → Rel x' y'
  row : ∀ {r m x y}, Good x → size x < 2 ^ m → Run turn Dbl r x y → r < m
  grow : ∀ {r m x y z}, Good x → size x < 2 ^ m → Run turn Dbl r x y → turn y = some z → size z < 2 ^ (m + g)

/-! ## Lists of states -/

/-- At most `l` states satisfy `X`. -/
def Cov (X : α → Prop) (l : Nat) : Prop := ∃ L : List α, L.length ≤ l ∧ ∀ x, X x → x ∈ L

theorem Cov.mono {X Y : α → Prop} {l l' : Nat} (h : Cov Y l) (s : ∀ x, X x → Y x) (hl : l ≤ l') : Cov X l' := by
  obtain ⟨L, a, b⟩ := h; exact ⟨L, by omega, fun x hx => b x (s x hx)⟩

theorem cov_or {X Y : α → Prop} {l l' : Nat} (h : Cov X l) (h' : Cov Y l') : Cov (fun x => X x ∨ Y x) (l + l') := by
  obtain ⟨L, a, b⟩ := h; obtain ⟨L', a', b'⟩ := h'
  refine ⟨L ++ L', by simp; omega, fun x hx => List.mem_append.2 ?_⟩
  rcases hx with hx | hx
  · exact .inl (b x hx)
  · exact .inr (b' x hx)

/-- Sorted into `n` classes. -/
theorem cov_classes {X : α → Prop} (F : Nat → α → Prop) {l : Nat} : ∀ n, (∀ i, i < n → Cov (F i) l) → (∀ x, X x → ∃ i, i < n ∧ F i x) →
    Cov X (n * l)
  | 0, _, h => ⟨[], by simp, fun x hx => by obtain ⟨i, hi, _⟩ := h x hx; omega⟩
  | n + 1, c, h => by
    have a := cov_classes (X := fun x => ∃ i, i < n ∧ F i x) F n (fun i hi => c i (by omega)) (fun x hx => hx)
    refine (cov_or a (c n (by omega))).mono (fun x hx => ?_) (by rw [Nat.succ_mul]; omega)
    obtain ⟨i, hi, f⟩ := h x hx
    by_cases e : i = n
    · subst e; exact .inr f
    · exact .inl ⟨i, by omega, f⟩

/-- Each state is found again from its image. -/
theorem cov_inj {X Y : α → Prop} (F : α → α → Prop) {l : Nat} (h : Cov Y l) (ex : ∀ x, X x → ∃ y, F x y ∧ Y y)
    (inj : ∀ x x' y, X x → X x' → F x y → F x' y → x = x') : Cov X l := by
  obtain ⟨L, a, b⟩ := h
  classical
  refine ⟨L.map fun y => if h : ∃ x, X x ∧ F x y then h.choose else y, by simpa using a, fun x hx => ?_⟩
  obtain ⟨y, f, hy⟩ := ex x hx
  refine List.mem_map.2 ⟨y, b y hy, ?_⟩
  have h : ∃ x, X x ∧ F x y := ⟨x, hx, f⟩
  rw [dite_eq_left h]
  exact inj _ _ _ h.choose_spec.1 hx h.choose_spec.2 f

theorem cov_one {X : α → Prop} (h : ∀ x x', X x → X x' → x = x') : Cov X 1 := by
  by_cases e : ∃ x, X x
  · obtain ⟨x, hx⟩ := e; exact ⟨[x], by simp, fun y hy => by rw [h y x hy hx]; simp⟩
  · exact ⟨[], by simp, fun x hx => absurd ⟨x, hx⟩ e⟩

/-! ## The count -/

section
variable {turn : α → Option α} {Dbl Good : α → Prop} {Rel : α → α → Prop} {size kind : α → Nat} {K g : Nat}

theorem run_good (W : Walk turn Dbl Good Rel size kind K g) {r : Nat} {x y : α} (h : Run turn Dbl r x y) (hx : Good x) : Good y ∧ ¬ Dbl y := by
  induction h with
  | stop d => exact ⟨hx, d⟩
  | go _ e _ ih => exact ih (W.good hx e)

theorem run_rel (W : Walk turn Dbl Good Rel size kind K g) {r : Nat} : ∀ {x y x' y' : α}, Run turn Dbl r x x' → Run turn Dbl r y y' →
    Good x → Good y → Rel x y → Rel x' y' := by
  induction r with
  | zero => intro x y x' y' h h' _ _ l; cases h; cases h'; exact l
  | succ r ih =>
    intro x y x' y' h h' ox oy l
    cases h with | go d e h =>
    cases h' with | go d' e' h' => exact ih h h' (W.good ox e) (W.good oy e') (W.dbl ox oy l d d' e e')

theorem run_unique {r : Nat} : ∀ {x y y' : α}, Run turn Dbl r x y → Run turn Dbl r x y' → y = y' := by
  induction r with
  | zero => intro x y y' h h'; cases h; cases h'; rfl
  | succ r ih =>
    intro x y y' h h'
    cases h with | go _ e h =>
    cases h' with | go _ e' h' => rw [e] at e'; cases e'; exact ih h h'

/-- A family of states of size below `2^m`, any two of which are in order. -/
structure Chain (Good : α → Prop) (Rel : α → α → Prop) (size : α → Nat) (X : α → Prop) (m : Nat) : Prop where
  good : ∀ x, X x → Good x
  size : ∀ x, X x → size x < 2 ^ m
  rel : ∀ x x', X x → X x' → x = x' ∨ Rel x x'

/-- What `r` doublings and a turn of kind `c` make of a family. -/
def Next (turn : α → Option α) (Dbl : α → Prop) (kind : α → Nat) (X : α → Prop) (r c : Nat) (z : α) : Prop :=
  ∃ x y, X x ∧ Run turn Dbl r x y ∧ kind y = c ∧ turn y = some z

theorem next_rel (W : Walk turn Dbl Good Rel size kind K g) {X : α → Prop} {m r c : Nat} (H : Chain Good Rel size X m) {x x' y y' z z' : α}
    (hx : X x) (hx' : X x') (h : Run turn Dbl r x y) (h' : Run turn Dbl r x' y') (k : kind y = c) (k' : kind y' = c) (e : turn y = some z)
    (e' : turn y' = some z') : x = x' ∨ Rel z z' := by
  obtain ⟨o₁, d₁⟩ := run_good W h (H.good _ hx)
  obtain ⟨o₂, d₂⟩ := run_good W h' (H.good _ hx')
  rcases H.rel x x' hx hx' with l | l
  · exact .inl l
  · exact .inr (W.keep o₁ o₂ (run_rel W h h' (H.good _ hx) (H.good _ hx') l) d₁ d₂ (by omega) e e')

theorem next_chain (W : Walk turn Dbl Good Rel size kind K g) {X : α → Prop} {m : Nat} (H : Chain Good Rel size X m) (r c : Nat) :
    Chain Good Rel size (Next turn Dbl kind X r c) (m + g) where
  good z := by
    rintro ⟨x, y, hx, h, _, e⟩
    exact W.good (run_good W h (H.good _ hx)).1 e
  size z := by
    rintro ⟨x, y, hx, h, _, e⟩
    exact W.grow (H.good _ hx) (H.size _ hx) h e
  rel z z' := by
    rintro ⟨x, y, hx, h, k, e⟩ ⟨x', y', hx', h', k', e'⟩
    rcases next_rel W H hx hx' h h' k k' e e' with rfl | l
    · left; rw [run_unique h h', e'] at e; cases e; rfl
    · exact .inr l

/-- One round in front multiplies the count by at most `K m`, after one more for the states that halt at once. -/
theorem layer (W : Walk turn Dbl Good Rel size kind K g) {X : α → Prop} {m : Nat} (H : Chain Good Rel size X m) (S : α → Prop) (l : Nat)
    (h : ∀ r c, Cov (fun z => Next turn Dbl kind X r c z ∧ S z) l) :
    Cov (fun x => X x ∧ ∃ r y, Run turn Dbl r x y ∧ (turn y = none ∨ ∃ z, turn y = some z ∧ S z)) (m * (K * (l + 1))) := by
  refine cov_classes (fun r x => X x ∧ ∃ y, Run turn Dbl r x y ∧ (turn y = none ∨ ∃ z, turn y = some z ∧ S z)) m (fun r _ => ?_) ?_
  · refine cov_classes (fun i x => X x ∧ ∃ y, Run turn Dbl r x y ∧ kind y = i ∧ (turn y = none ∨ ∃ z, turn y = some z ∧ S z)) K (fun i _ => ?_) ?_
    · have a : Cov (fun x => X x ∧ ∃ y, Run turn Dbl r x y ∧ kind y = i ∧ turn y = none) 1 := cov_one fun x x' ⟨hx, y, h, k, e⟩ ⟨hx', y', h', k', e'⟩ => by
        have o₁ := H.good _ hx
        have o₂ := H.good _ hx'
        rcases H.rel x x' hx hx' with l | l
        · exact l
        · exact (W.halt (run_good W h o₁).1 (run_good W h' o₂).1 (run_rel W h h' o₁ o₂ l) (by omega) e e').elim
      have b : Cov (fun x => X x ∧ ∃ y, Run turn Dbl r x y ∧ kind y = i ∧ ∃ z, turn y = some z ∧ S z) l := by
        refine cov_inj (fun x z => ∃ y, Run turn Dbl r x y ∧ kind y = i ∧ turn y = some z) (h r i) ?_ ?_
        · rintro x ⟨hx, y, h₁, k, z, e, s⟩
          exact ⟨z, ⟨y, h₁, k, e⟩, ⟨x, y, hx, h₁, k, e⟩, s⟩
        · rintro x x' z ⟨hx, _⟩ ⟨hx', _⟩ ⟨y, h₁, k, e⟩ ⟨y', h₁', k', e'⟩
          rcases next_rel W H hx hx' h₁ h₁' k k' e e' with l | l
          · exact l
          · exact (W.irr l).elim
      refine (cov_or a b).mono ?_ (by omega)
      rintro x ⟨hx, y, h₁, k, e | e⟩
      · exact .inl ⟨hx, y, h₁, k, e⟩
      · exact .inr ⟨hx, y, h₁, k, e⟩
    · rintro x ⟨hx, y, h₁, e⟩
      exact ⟨kind y, W.kind_lt, hx, y, h₁, rfl, e⟩
  · rintro x ⟨hx, r, y, h₁, e⟩
    exact ⟨r, W.row (H.good _ hx) (H.size _ hx) h₁, hx, y, h₁, e⟩

/-- **Few starts halt.**  Of a family in order, of size below `2^m`, fewer than `(K (m + g R) + 1)^(R + 1)` halt within `R + 1` rounds. -/
theorem count (W : Walk turn Dbl Good Rel size kind K g) : ∀ (R m : Nat) (X : α → Prop), Chain Good Rel size X m →
    ∃ l, l < (K * (m + g * R) + 1) ^ (R + 1) ∧ Cov (fun x => X x ∧ Stops turn Dbl R x) l
  | 0, m, X, H => by
    have h := layer W H (fun _ => False) 0 (fun _ _ => ⟨[], by simp, fun x hx => hx.2.elim⟩)
    refine ⟨m * K, ?_, h.mono ?_ (by simp)⟩
    · rw [Nat.mul_comm]; simp
    · rintro x ⟨hx, r, y, h₁, e⟩; exact ⟨hx, r, y, h₁, .inl e⟩
  | R + 1, m, X, H => by
    refine ⟨m * (K * ((K * (m + g * (R + 1)) + 1) ^ (R + 1) - 1 + 1)), ?_, layer W H (Stops turn Dbl R) _ fun r c => ?_⟩
    · have p : 0 < (K * (m + g * (R + 1)) + 1) ^ (R + 1) := Nat.pow_pos (by omega)
      have q : K * m ≤ K * (m + g * (R + 1)) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.pow_succ _ (R + 1), Nat.mul_comm _ (K * (m + g * (R + 1)) + 1)]
      generalize (K * (m + g * (R + 1)) + 1) ^ (R + 1) = B at *
      obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      have c := Nat.mul_le_mul_right (b + 1) (show K * m + 1 ≤ K * (m + g * (R + 1)) + 1 by omega)
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm] at c
      omega
    · obtain ⟨l, hl, h⟩ := count W R (m + g) _ (next_chain W H r c)
      rw [show m + g + g * R = m + g * (R + 1) by rw [Nat.mul_succ]; omega] at hl
      exact h.mono (fun _ h => h) (by omega)

/-! ## Counting without rows

When single turns are counted instead of rounds, the starts need no bound on their size: of all starts, fewer than `(K + 1)^(R + 1)` halt
within `R + 1` turns. -/

/-- `x` halts within `R + 1` turns. -/
def Ends (turn : α → Option α) : Nat → α → Prop
  | 0, x => turn x = none
  | R + 1, x => turn x = none ∨ ∃ z, turn x = some z ∧ Ends turn R z

/-- Fewer than `(K + 1)^(R + 1)` states of a family in order halt within `R + 1` turns. -/
theorem count_all {K : Nat} (Ord : α → α → Prop) (irr : ∀ {x}, ¬ Ord x x) (lt : ∀ x, kind x < K)
    (step : ∀ {x y}, Ord x y → kind x = kind y →
      (turn x = none → turn y = none → False) ∧ ∀ x' y', turn x = some x' → turn y = some y' → Ord x' y') :
    ∀ (R : Nat) (X : α → Prop), (∀ x y, X x → X y → x = y ∨ Ord x y ∨ Ord y x) →
      ∃ l, l < (K + 1) ^ (R + 1) ∧ Cov (fun x => X x ∧ Ends turn R x) l := by
  have key : ∀ {X : α → Prop} {x y : α}, (∀ x y, X x → X y → x = y ∨ Ord x y ∨ Ord y x) → X x → X y → kind x = kind y →
      (turn x = none → turn y = none → x = y) ∧ ∀ x' y', turn x = some x' → turn y = some y' → x = y ∨ Ord x' y' ∨ Ord y' x' := by
    intro X x y H hx hy k
    rcases H x y hx hy with h | h | h
    · exact ⟨fun _ _ => h, fun _ _ _ _ => .inl h⟩
    · exact ⟨fun a b => ((step h k).1 a b).elim, fun _ _ a b => .inr (.inl ((step h k).2 _ _ a b))⟩
    · exact ⟨fun a b => ((step h k.symm).1 b a).elim, fun _ _ a b => .inr (.inr ((step h k.symm).2 _ _ b a))⟩
  have one : ∀ {X : α → Prop}, (∀ x y, X x → X y → x = y ∨ Ord x y ∨ Ord y x) → ∀ i,
      Cov (fun x => X x ∧ kind x = i ∧ turn x = none) 1 := fun H i =>
    cov_one fun x x' ⟨hx, k, e⟩ ⟨hx', k', e'⟩ => (key H hx hx' (by omega)).1 e e'
  intro R
  induction R with
  | zero =>
    intro X H
    refine ⟨K, by simp, ?_⟩
    have h := cov_classes (X := fun x => X x ∧ turn x = none) (fun i x => X x ∧ kind x = i ∧ turn x = none) K (fun i _ => one H i)
      (fun x hx => ⟨kind x, lt x, hx.1, rfl, hx.2⟩)
    rw [Nat.mul_one] at h; exact h
  | succ R ih =>
    intro X H
    refine ⟨K * ((K + 1) ^ (R + 1)), ?_, ?_⟩
    · rw [Nat.pow_succ _ (R + 1), Nat.mul_comm]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
    refine cov_classes (fun i x => X x ∧ kind x = i ∧ Ends turn (R + 1) x) K (fun i _ => ?_) (fun x hx => ⟨kind x, lt x, hx.1, rfl, hx.2⟩)
    obtain ⟨l, hl, c⟩ := ih (fun z => ∃ x, X x ∧ kind x = i ∧ turn x = some z) (by
      rintro z z' ⟨x, hx, k, e⟩ ⟨x', hx', k', e'⟩
      rcases (key H hx hx' (by omega)).2 _ _ e e' with rfl | h
      · rw [e] at e'; cases e'; exact .inl rfl
      · exact .inr h)
    refine (cov_or (one H i) (cov_inj (X := fun x => X x ∧ kind x = i ∧ ∃ z, turn x = some z ∧ Ends turn R z)
      (fun x z => turn x = some z) c ?_ ?_)).mono ?_ (by omega)
    · rintro x ⟨hx, k, z, e, s⟩; exact ⟨z, e, ⟨x, hx, k, e⟩, s⟩
    · rintro x x' z ⟨hx, k, _⟩ ⟨hx', k', _⟩ e e'
      rcases (key H hx hx' (by omega)).2 _ _ e e' with h | h | h
      · exact h
      · exact (irr h).elim
      · exact (irr h).elim
    · rintro x ⟨hx, k, e | e⟩
      · exact .inl ⟨hx, k, e⟩
      · exact .inr ⟨hx, k, e⟩

/-! ## The machine -/

variable {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)}

/-- Suppose that a machine shows the states as configurations `enc x` and makes a turn in at least one step.  If the walk does not halt
within `R + 1` rounds, the machine makes at least `R` steps. -/
theorem runs {enc : α → Cfg Q} (good : ∀ {x y}, Good x → turn x = some y → Good y ∧ ∃ n, 0 < n ∧ steps δ n (enc x) = some (enc y))
    (ends : ∀ x, Good x → ∃ r y, Run turn Dbl r x y) :
    ∀ (R : Nat) (x : α), Good x → ¬ Stops turn Dbl R x → ∃ n c, R ≤ n ∧ steps δ n (enc x) = some c
  | 0, x, _, _ => ⟨0, _, Nat.le_refl _, rfl⟩
  | R + 1, x, hx, h => by
    obtain ⟨r, y, h₁⟩ := ends x hx
    have o : Good y ∧ ∃ n, steps δ n (enc x) = some (enc y) := by
      clear h
      induction h₁ with
      | stop _ => exact ⟨hx, 0, rfl⟩
      | go _ e _ ih =>
        obtain ⟨a, n, _, b⟩ := good hx e
        obtain ⟨c, n', d⟩ := ih a
        exact ⟨c, n + n', steps_seq δ b d⟩
    obtain ⟨o, n₁, s₁⟩ := o
    cases e : turn y with
    | none => exact (h ⟨r, y, h₁, .inl e⟩).elim
    | some z =>
      obtain ⟨o', n₂, p, s₂⟩ := good o e
      obtain ⟨n₃, c, l, s₃⟩ := runs good ends R z o' fun s => h ⟨r, y, h₁, .inr ⟨z, e, s⟩⟩
      exact ⟨n₁ + (n₂ + n₃), c, by omega, steps_seq δ s₁ (steps_seq δ s₂ s₃)⟩

/-- The same for single turns: a walk that does not halt within `R + 1` turns gives at least `R` steps. -/
theorem runs_all {enc : α → Cfg Q} (go : ∀ {x y}, turn x = some y → ∃ n, 0 < n ∧ steps δ n (enc x) = some (enc y)) :
    ∀ (R : Nat) (x : α), ¬ Ends turn R x → ∃ n c, R ≤ n ∧ steps δ n (enc x) = some c
  | 0, x, _ => ⟨0, _, Nat.le_refl _, rfl⟩
  | R + 1, x, h => by
    cases e : turn x with
    | none => exact (h (.inl e)).elim
    | some z =>
      obtain ⟨n₁, p, s₁⟩ := go e
      obtain ⟨n₂, c, l, s₂⟩ := runs_all go R z fun s => h (.inr ⟨z, e, s⟩)
      exact ⟨n₁ + n₂, c, by omega, steps_seq δ s₁ s₂⟩

end

#print axioms count
#print axioms count_all
#print axioms runs

end TM.History
