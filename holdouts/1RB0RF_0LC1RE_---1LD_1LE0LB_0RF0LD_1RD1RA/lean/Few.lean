import Sweep
import TM.History

/-!
# Few starting tapes `A(a)` lead to a halt

The stack map (`Stack.lean`, `Sweep.lean`) in single turns.  `A(a)` is the single block, `S(a; c1, ..., ck)` the stack, and `F(V; c1, ..., ck)`
stands inside a sweep: the head has gone over the words `V` and is about to read the next block.  A turn is one line of the map, one push, the
entry into a sweep, or a sweep over two blocks.  Pushes come in rows (`Dbl`).

The walk stops at the halts `A(0)` and `S(1; ...)`, and also in front of a block that is too small for the proved rules (`turn = none`).  Such a
stop fixes one counter, and its value is part of the kind of the turn (`kind`, seven kinds).

Take two states of the same shape, where every block of one is shorter than the same block of the other (`Lt`).  If both make the same kind of
turn, this stays so (`lt_turn`), and they cannot both stop (`lt_stop`).  So this is a walk of `TM/History.lean` (`walk`): two starts `A(a)`,
`A(a')` with the same history cannot both stop.

`few`: of the starts `A(a)` with `2a + 5 < 2^m`, fewer than `(7 (m + R) + 1)^(R + 1)` stop within `R + 1` rounds, where a round is a row of
pushes and the turn after it.  `runs`: from all others the machine makes at least `R` steps.
-/

set_option autoImplicit false

namespace H55875.Few

open TM TM.History

inductive Sh where
  | A (a : Nat)
  | S (a : Nat) (cs : List Nat)
  | F (V : List Bool) (cs : List Nat)

def enc : Sh → Config
  | .A a => AT a
  | .S a cs => ST a (stk cs)
  | .F V cs => ⟨tk (false :: V) blank, Fright cs, .F⟩

def Good : Sh → Prop
  | .A _ => True
  | .S _ cs => cs ≠ []
  | .F V cs => V.getLast? = some true ∧ cs ≠ []

/-! ## Turns -/

/-- The words that the sweep has behind it at its first block. -/
def words (x : Nat) : List Bool := List.replicate 3 false ++ List.replicate (x + 1) true

/-- The next two blocks of the sweep, `2n + 4` and `z`, become words. -/
def more (n z : Nat) (V : List Bool) : List Bool := List.replicate (z + 2) false ++ List.replicate (n + 1) true ++ false :: V

/-- The sweep at the next block. -/
def sweep (V : List Bool) : List Nat → Option Sh
  | [] => none
  | [c] =>
    if c % 2 = 1 then some (.A (3 * ((c - 7) / 2 + 4 + V.count true) + V.count false + 2))
    else some (.S ((c - 4) / 2 + V.count false + V.count true + 2) [(c - 4) / 2 + V.count true + 2])
  | [c, z] =>
    if c % 2 = 1 then some (.S ((c - 7) / 2 + V.count false + V.count true + 3) [z + (c - 7) / 2 + V.count true + 4])
    else some (.A (z + 3 * ((c - 4) / 2 + 1 + V.count true) + V.count false + 6))
  | c :: z :: c' :: rest =>
    if c % 2 = 1 then some (.S ((c - 7) / 2 + V.count false + V.count true + 3) ((z + (c - 7) / 2 + V.count true + 4) :: c' :: rest))
    else some (.F (more ((c - 4) / 2) z V) (c' :: rest))

/-- A block that the sweep cannot read. -/
def Small (c : Nat) : Prop := c < 4 ∨ c = 5

instance (c : Nat) : Decidable (Small c) := inferInstanceAs (Decidable (_ ∨ _))

/-- One turn; `none` is a halt or a block that is too small. -/
def turn : Sh → Option Sh
  | .A a => if a = 0 ∨ a = 2 then none else if a % 2 = 1 then some (.A ((3 * a + 5) / 2)) else some (.S (a / 2 - 1) [a / 2])
  | .S _ [] => none
  | .S a (c :: rest) =>
    if a < 4 then none
    else if a % 2 = 1 then some (.S ((a - 3) / 2) ((a - 1) / 2 :: (c + 2) :: rest))
    else some (.F (words ((a - 4) / 2)) (c :: rest))
  | .F _ [] => none
  | .F V (c :: rest) => if Small c then none else sweep V (c :: rest)

/-- The kind of a turn. -/
def kind : Sh → Nat
  | .A a => if a = 0 ∨ a = 2 then a else if a % 2 = 1 then 1 else 3
  | .S a _ => min a 4
  | .F _ [] => 0
  | .F _ (c :: _) => if c < 4 then c else if c = 5 then 4 else 5 + c % 2

/-- A push. -/
def Dbl : Sh → Prop
  | .S a (_ :: _) => 5 ≤ a ∧ a % 2 = 1
  | _ => False

theorem dbl_dec (x : Sh) : Dbl x ∨ ¬ Dbl x := Classical.em _

theorem dbl_turn {x : Sh} (h : Dbl x) :
    ∃ b c rest, x = .S (2 * b + 5) (c :: rest) ∧ turn x = some (.S (b + 1) ((b + 2) :: (c + 2) :: rest)) := by
  match x, h with
  | .S a (c :: rest), h =>
    obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b + 5 := ⟨(a - 5) / 2, by have := h.1; have := h.2; omega⟩
    refine ⟨b, c, rest, rfl, ?_⟩
    simp only [turn]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show (2 * b + 5 - 3) / 2 = b + 1 by omega, show (2 * b + 5 - 1) / 2 = b + 2 by omega]

theorem kind_lt (x : Sh) : kind x < 7 := by
  cases x with
  | A a => simp only [kind]; repeat' split
           all_goals omega
  | S a cs => simp only [kind]; omega
  | F V cs => cases cs with
    | nil => simp [kind]
    | cons c cs => simp only [kind]; repeat' split
                   all_goals omega

/-! ## The machine makes the turns -/

theorem plus_go {c c' : Config} (h : Plus c c') : ∃ n, 0 < n ∧ steps n c = some c' := by
  obtain ⟨n, h⟩ := h; exact ⟨n + 1, by omega, h⟩

theorem words_last (x : Nat) : (words x).getLast? = some true := by
  simp only [words]; rw [List.replicate_succ' (n := x), ← List.append_assoc, List.getLast?_concat]

theorem more_last (n z : Nat) {V : List Bool} (hV : V.getLast? = some true) : (more n z V).getLast? = some true := by
  simp only [more, List.append_assoc]
  cases V with
  | nil => simp at hV
  | cons b V => simp [List.getLast?_append, List.getLast?_cons_cons] at hV ⊢; exact hV

theorem more_false (n z : Nat) (V : List Bool) : (more n z V).count false = V.count false + z + 3 := by
  simp [more, List.count_append, List.count_replicate]; omega
theorem more_true (n z : Nat) (V : List Bool) : (more n z V).count true = V.count true + n + 1 := by
  simp [more, List.count_append, List.count_replicate]; omega
theorem words_false (x : Nat) : (words x).count false = 3 := by simp [words, List.count_replicate]
theorem words_true (x : Nat) : (words x).count true = x + 1 := by simp [words]

/-- The entry into the sweep. -/
theorem enter (x : Nat) (cs : List Nat) (h : cs ≠ []) : Plus (ST (2 * x + 4) (stk cs)) ⟨tk (false :: words x) blank, Fright cs, .F⟩ := by
  obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil h
  have e : tk (false :: words x) blank = cons false (cons true (cons false (cons true (cons false (cons true
      (cons false (cons true (cons false (rep (x + 1) [true, true, true, false] blank))))))))) := by
    show tk (false :: false :: false :: false :: List.replicate (x + 1) true) blank = _
    have := tk_true_rep (x + 1) [] blank
    simp only [List.append_nil] at this
    simp only [tk, this]
    rw [rep_rot4 (x + 1) false true true true blank, cons_false_blank]
  rw [e]
  exact plus_of (a_fwd x (Fright (c :: rest))) (by simp only [ST, stk, Fright]; tcfg) rfl

theorem sweep_go {V : List Bool} {c : Nat} {rest : List Nat} {y : Sh} (hV : V.getLast? = some true) (hc : ¬ Small c)
    (h : sweep V (c :: rest) = some y) : Good y ∧ Plus (enc (.F V (c :: rest))) (enc y) := by
  unfold Small at hc
  have o : (∃ w, c = 2 * w + 7) ∨ ∃ n, c = 2 * n + 4 := by
    by_cases o : c % 2 = 1
    · exact .inl ⟨(c - 7) / 2, by omega⟩
    · exact .inr ⟨(c - 4) / 2, by omega⟩
  rcases o with ⟨w, rfl⟩ | ⟨n, rfl⟩
  · match rest with
    | [] =>
      simp only [sweep] at h; rw [ite_eq_left (by omega), show (2 * w + 7 - 7) / 2 = w by omega] at h
      cases h; exact ⟨trivial, sw_odd_last w V⟩
    | [z] =>
      simp only [sweep] at h; rw [ite_eq_left (by omega), show (2 * w + 7 - 7) / 2 = w by omega] at h
      cases h; exact ⟨by simp [Good], sw_odd_end w z V hV⟩
    | z :: c' :: rest =>
      simp only [sweep] at h; rw [ite_eq_left (by omega), show (2 * w + 7 - 7) / 2 = w by omega] at h
      cases h; exact ⟨by simp [Good], sw_odd w z c' rest V hV⟩
  · match rest with
    | [] =>
      simp only [sweep] at h; rw [ite_eq_right (by omega), show (2 * n + 4 - 4) / 2 = n by omega] at h
      cases h; exact ⟨by simp [Good], sw_even_last n V hV⟩
    | [z] =>
      simp only [sweep] at h; rw [ite_eq_right (by omega), show (2 * n + 4 - 4) / 2 = n by omega] at h
      cases h; exact ⟨trivial, sw_pair_last n z V⟩
    | z :: c' :: rest =>
      simp only [sweep] at h; rw [ite_eq_right (by omega), show (2 * n + 4 - 4) / 2 = n by omega] at h
      cases h; exact ⟨⟨more_last n z hV, by simp⟩, sw_pair n z c' rest V⟩

theorem turn_go {x y : Sh} (hx : Good x) (h : turn x = some y) : Good y ∧ Plus (enc x) (enc y) := by
  match x with
  | .A a =>
    simp only [turn] at h
    split at h
    · cases h
    split at h
    · cases h
      obtain ⟨x, rfl⟩ : ∃ x, a = 2 * x + 1 := ⟨a / 2, by omega⟩
      rw [show (3 * (2 * x + 1) + 5) / 2 = 3 * x + 4 by omega]
      exact ⟨trivial, a_odd x⟩
    · cases h
      obtain ⟨x, rfl⟩ : ∃ x, a = 2 * x + 4 := ⟨(a - 4) / 2, by omega⟩
      rw [show (2 * x + 4) / 2 - 1 = x + 1 by omega, show (2 * x + 4) / 2 = x + 2 by omega]
      exact ⟨by simp [Good], a_even x⟩
  | .S a [] => cases h
  | .S a (c :: rest) =>
    by_cases d : Dbl (.S a (c :: rest))
    · obtain ⟨b, c', rest', e, t⟩ := dbl_turn d
      cases e; rw [t] at h; cases h
      refine ⟨by simp [Good], ?_⟩
      exact (push b _).congr rfl (by simp only [enc, stk]; tcfg)
    · simp only [turn] at h
      simp only [Dbl] at d
      split at h
      · cases h
      rw [ite_eq_right (by omega)] at h; cases h
      obtain ⟨x, rfl⟩ : ∃ x, a = 2 * x + 4 := ⟨(a - 4) / 2, by omega⟩
      rw [show (2 * x + 4 - 4) / 2 = x by omega]
      exact ⟨⟨words_last x, by simp⟩, enter x _ (by simp)⟩
  | .F V [] => cases h
  | .F V (c :: rest) =>
    simp only [turn] at h
    split at h
    · cases h
    · next hc => exact sweep_go hx.1 hc h

/-! ## The order that turns keep -/

/-- The same number of blocks, each shorter than the one in its place. -/
def Low : List Nat → List Nat → Prop
  | [], [] => True
  | c :: cs, d :: ds => c < d ∧ Low cs ds
  | _, _ => False

/-- The same shape, and every block shorter. -/
def Lt : Sh → Sh → Prop
  | .A a, .A b => a < b
  | .S a cs, .S b ds => a < b ∧ Low cs ds
  | .F V cs, .F W ds => V.count false ≤ W.count false ∧ V.count true ≤ W.count true ∧ Low cs ds
  | _, _ => False

theorem low_ne : ∀ {cs ds : List Nat}, Low cs ds → cs ≠ [] → ∃ c r d s, cs = c :: r ∧ ds = d :: s ∧ c < d ∧ Low r s
  | [], _, _, h => (h rfl).elim
  | _ :: _, [], h, _ => h.elim
  | _ :: _, _ :: _, h, _ => ⟨_, _, _, _, rfl, rfl, h.1, h.2⟩

theorem low_irr : ∀ {cs : List Nat}, cs ≠ [] → ¬ Low cs cs
  | [], h, _ => h rfl
  | _ :: _, _, h => Nat.lt_irrefl _ h.1

theorem lt_stop {x y : Sh} (hx : Good x) (h : Lt x y) (k : kind x = kind y) (e : turn x = none) (e' : turn y = none) : False := by
  match x, y, h with
  | .A a, .A b, h =>
    simp only [Lt] at h
    simp only [turn] at e e'
    simp only [kind] at k
    split at e
    · split at e'
      · rw [ite_eq_left ‹_›, ite_eq_left ‹_›] at k; omega
      · split at e' <;> cases e'
    · split at e <;> cases e
  | .S a cs, .S b ds, h =>
    obtain ⟨c, r, d, s, rfl, rfl, _, _⟩ := low_ne h.2 hx
    have h := h.1
    simp only [turn] at e e'
    simp only [kind] at k
    split at e
    · omega
    · split at e <;> cases e
  | .F V cs, .F W ds, h =>
    obtain ⟨c, r, d, s, rfl, rfl, h', _⟩ := low_ne h.2.2 hx.2
    have none_small : ∀ V c r, turn (.F V (c :: r)) = none → Small c := by
      intro V c r e
      simp only [turn] at e
      split at e
      · assumption
      · match r with
        | [] => simp only [sweep] at e; split at e <;> cases e
        | [_] => simp only [sweep] at e; split at e <;> cases e
        | _ :: _ :: _ => simp only [sweep] at e; split at e <;> cases e
    have h₁ := none_small _ _ _ e
    have h₂ := none_small _ _ _ e'
    unfold Small at h₁ h₂
    simp only [kind] at k
    repeat' split at k
    all_goals omega

theorem lt_sweep {V W : List Bool} {c d : Nat} {r s : List Nat} {x y : Sh} (h₁ : V.count false ≤ W.count false)
    (h₂ : V.count true ≤ W.count true) (h : c < d) (l : Low r s) (hc : ¬ Small c) (hd : ¬ Small d) (k : c % 2 = d % 2)
    (e : sweep V (c :: r) = some x) (e' : sweep W (d :: s) = some y) : Lt x y := by
  unfold Small at hc hd
  match r, s, l with
  | [], [], _ =>
    simp only [sweep] at e e'
    by_cases o : c % 2 = 1
    · rw [ite_eq_left (by omega)] at e e'; cases e; cases e'; simp only [Lt]; omega
    · rw [ite_eq_right (by omega)] at e e'; cases e; cases e'; exact ⟨by omega, by omega, trivial⟩
  | [z], [z'], l =>
    have l := l.1
    simp only [sweep] at e e'
    by_cases o : c % 2 = 1
    · rw [ite_eq_left (by omega)] at e e'; cases e; cases e'; exact ⟨by omega, by omega, trivial⟩
    · rw [ite_eq_right (by omega)] at e e'; cases e; cases e'; simp only [Lt]; omega
  | z :: c₁ :: r, z' :: c₂ :: s, l =>
    obtain ⟨l₁, l₂, l₃⟩ := l
    simp only [sweep] at e e'
    by_cases o : c % 2 = 1
    · rw [ite_eq_left (by omega)] at e e'; cases e; cases e'
      exact ⟨by omega, by omega, l₂, l₃⟩
    · rw [ite_eq_right (by omega)] at e e'; cases e; cases e'
      refine ⟨?_, ?_, l₂, l₃⟩
      · rw [more_false, more_false]; omega
      · rw [more_true, more_true]; omega
  | [_], _ :: _ :: _, l => exact l.2.elim
  | _ :: _ :: _, [_], l => exact l.2.elim

theorem lt_turn {x y x' y' : Sh} (hx : Good x) (h : Lt x y) (k : kind x = kind y) (d : Dbl x ↔ Dbl y) (e : turn x = some x')
    (e' : turn y = some y') : Lt x' y' := by
  match x, y, h with
  | .A a, .A b, h =>
    simp only [Lt] at h
    simp only [turn] at e e'
    simp only [kind] at k
    split at e
    · cases e
    split at e'
    · cases e'
    have o : a % 2 = b % 2 := by
      repeat' split at k
      all_goals omega
    split at e
    · rw [ite_eq_left (show b % 2 = 1 by omega)] at e'; cases e; cases e'; simp only [Lt]; omega
    · rw [ite_eq_right (show ¬ b % 2 = 1 by omega)] at e'; cases e; cases e'; exact ⟨by omega, by omega, trivial⟩
  | .S a cs, .S b ds, h =>
    obtain ⟨c, r, c', s, rfl, rfl, l₁, l₂⟩ := low_ne h.2 hx
    have h := h.1
    simp only [turn] at e e'
    simp only [Dbl] at d
    split at e
    · cases e
    split at e'
    · cases e'
    by_cases o : a % 2 = 1
    · rw [ite_eq_left (by omega)] at e e'; cases e; cases e'
      exact ⟨by omega, by omega, by omega, l₂⟩
    · rw [ite_eq_right (by omega)] at e e'; cases e; cases e'
      refine ⟨?_, ?_, l₁, l₂⟩
      · rw [words_false, words_false]; omega
      · rw [words_true, words_true]; omega
  | .F V cs, .F W ds, h =>
    obtain ⟨c, r, c', s, rfl, rfl, l₁, l₂⟩ := low_ne h.2.2 hx.2
    simp only [turn] at e e'
    simp only [kind] at k
    split at e
    · cases e
    split at e'
    · cases e'
    next h₁ h₂ =>
    refine lt_sweep h.1 h.2.1 l₁ l₂ h₁ h₂ ?_ e e'
    unfold Small at h₁ h₂
    repeat' split at k
    all_goals omega

/-! ## Sizes -/

def sum : List Nat → Nat
  | [] => 0
  | c :: cs => c + sum cs

/-- The size of a state. -/
def size : Sh → Nat
  | .A a => 2 * a + 5
  | .S a cs => 2 * a + 2 * sum cs + 5
  | .F V cs => 2 * V.count false + 6 * V.count true + 3 * sum cs + 5

theorem turn_size {x y : Sh} (h : turn x = some y) : size y ≤ 2 * size x := by
  match x with
  | .A a =>
    simp only [turn] at h
    repeat' split at h
    all_goals first | contradiction | (cases h; simp only [size, sum]; omega)
  | .S a [] => cases h
  | .S a (c :: rest) =>
    simp only [turn] at h
    split at h
    · cases h
    split at h
    · cases h; simp only [size, sum]; omega
    · cases h; simp only [size, sum]; rw [words_false, words_true]; omega
  | .F V [] => cases h
  | .F V (c :: rest) =>
    simp only [turn] at h
    split at h
    · cases h
    next hc =>
    unfold Small at hc
    match rest with
    | [] => simp only [sweep] at h; split at h <;> (cases h; simp only [size, sum]; omega)
    | [z] => simp only [sweep] at h; split at h <;> (cases h; simp only [size, sum]; omega)
    | z :: c' :: rest =>
      simp only [sweep] at h
      split at h
      · cases h; simp only [size, sum]; omega
      · cases h; simp only [size, sum]; rw [more_false, more_true]; omega

/-- The first block. -/
def top : Sh → Nat
  | .S a _ => a
  | _ => 0

/-- `r` pushes keep the size, and `2^r` times the first block after them is at most the size. -/
theorem run_size {r : Nat} {x y : Sh} (h : Run turn Dbl r x y) : size y = size x ∧ 2 ^ r * (top y + 3) ≤ size x := by
  induction h with
  | @stop x _ => refine ⟨rfl, ?_⟩; cases x <;> simp only [top, size] <;> omega
  | @go r x y z d e h ih =>
    obtain ⟨b, c, rest, rfl, t⟩ := dbl_turn d
    rw [t] at e; cases e
    obtain ⟨h₁, h₂⟩ := ih
    have s : size (.S (b + 1) ((b + 2) :: (c + 2) :: rest)) = size (.S (2 * b + 5) (c :: rest)) := by simp only [size, sum]; omega
    refine ⟨by omega, ?_⟩
    have g : ∀ {r x y}, Run turn Dbl r x y → ∀ a cs, x = .S a cs → 2 ^ r * (top y + 3) = a + 3 := by
      intro r x y h
      induction h with
      | stop _ => rintro a cs rfl; simp [top]
      | go d e _ ih =>
        rintro a cs rfl
        obtain ⟨b, c, rest, e', t⟩ := dbl_turn d
        cases e'; rw [t] at e; cases e
        have := ih _ _ rfl
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, this]; omega
    rw [g (.go d t h) _ _ rfl]; simp only [size]; omega

theorem run_lt {r m : Nat} {x y : Sh} (h : Run turn Dbl r x y) (hm : size x < 2 ^ m) : r < m := by
  have h₂ := (run_size h).2
  apply Classical.byContradiction; intro hr
  have p : 2 ^ m ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
  have q := Nat.mul_le_mul_left (2 ^ r) (show 1 ≤ top y + 3 by omega)
  omega

theorem ends (w : Nat) : ∀ x : Sh, top x ≤ w → ∃ r y, Run turn Dbl r x y := by
  induction w with
  | zero =>
    intro x h
    refine ⟨0, x, .stop fun d => ?_⟩
    obtain ⟨b, c, rest, rfl, _⟩ := dbl_turn d
    simp only [top] at h; omega
  | succ w ih =>
    intro x h
    rcases dbl_dec x with d | d
    · obtain ⟨b, c, rest, rfl, t⟩ := dbl_turn d
      obtain ⟨r, y, h'⟩ := ih (.S (b + 1) ((b + 2) :: (c + 2) :: rest)) (by simp only [top] at h ⊢; omega)
      exact ⟨r + 1, y, .go d t h'⟩
    · exact ⟨0, x, .stop d⟩

theorem lt_irr {x : Sh} (hx : Good x) : ¬ Lt x x := by
  cases x with
  | A a => exact Nat.lt_irrefl _
  | S a cs => exact fun h => Nat.lt_irrefl _ h.1
  | F V cs => exact fun h => low_irr hx.2 h.2.2

/-- Two good states of the same shape, one below the other. -/
def Ord (x y : Sh) : Prop := (Good x ∧ Lt x y) ∨ (Good y ∧ Lt y x)

theorem walk : Walk turn Dbl Good Ord size kind 7 1 where
  good hx h := (turn_go hx h).1
  irr h := by rcases h with h | h <;> exact lt_irr h.1 h.2
  kind_lt := kind_lt _
  halt hx hy h k e e' := by
    rcases h with h | h
    · exact lt_stop hx h.2 k e e'
    · exact lt_stop hy h.2 k.symm e' e
  dbl hx hy h d d' e e' := by
    have k : ∀ {z}, Dbl z → kind z = 4 := by
      intro z d
      obtain ⟨b, c, rest, rfl, _⟩ := dbl_turn d
      simp only [kind]; omega
    rcases h with h | h
    · exact .inl ⟨(turn_go hx e).1, lt_turn hx h.2 (by rw [k d, k d']) (iff_of_true d d') e e'⟩
    · exact .inr ⟨(turn_go hy e').1, lt_turn hy h.2 (by rw [k d, k d']) (iff_of_true d' d) e' e⟩
  keep hx hy h d d' k e e' := by
    rcases h with h | h
    · exact .inl ⟨(turn_go hx e).1, lt_turn hx h.2 k (iff_of_false d d') e e'⟩
    · exact .inr ⟨(turn_go hy e').1, lt_turn hy h.2 k.symm (iff_of_false d' d) e' e⟩
  row _ hm h := run_lt h hm
  grow _ hm h e := by
    have a := (run_size h).1
    have b := turn_size e
    rw [Nat.pow_succ]; omega

/-! ## Few starts -/

/-- **Few starts halt.**  Of the starts `A(a)` with `2a + 5 < 2^m`, fewer than `(7 (m + R) + 1)^(R + 1)` halt, or meet a block too small for
the proved rules, within `R + 1` rounds. -/
theorem few (R m : Nat) : ∃ L : List Nat, L.length < (7 * (m + R) + 1) ^ (R + 1) ∧
    ∀ a, 2 * a + 5 < 2 ^ m → Stops turn Dbl R (.A a) → a ∈ L := by
  have H : Chain Good Ord size (fun x => ∃ a, 2 * a + 5 < 2 ^ m ∧ x = .A a) m := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x ⟨a, _, rfl⟩; exact trivial
    · rintro x ⟨a, h, rfl⟩; exact h
    · rintro x x' ⟨a, _, rfl⟩ ⟨b, _, rfl⟩
      rcases Nat.lt_trichotomy a b with l | l | l
      · exact .inr (.inl ⟨trivial, l⟩)
      · exact .inl (by rw [l])
      · exact .inr (.inr ⟨trivial, l⟩)
  obtain ⟨l, hl, L, a, b⟩ := count walk R m _ H
  rw [Nat.one_mul] at hl
  refine ⟨L.map fun | .A a => a | _ => 0, by simp; omega, fun a h₁ h₂ => ?_⟩
  exact List.mem_map.2 ⟨_, b _ ⟨⟨a, h₁, rfl⟩, h₂⟩, rfl⟩

/-- **All others run on.** -/
theorem runs (R a : Nat) (hs : ¬ Stops turn Dbl R (.A a)) : ∃ n c, R ≤ n ∧ steps n (AT a) = some c :=
  TM.History.runs (δ := trans) (enc := enc) (Good := Good) (fun h e => ⟨(turn_go h e).1, plus_go (turn_go h e).2⟩)
    (fun x _ => ends _ x (Nat.le_refl _)) R (.A a) trivial hs

#print axioms few
#print axioms runs

end H55875.Few
