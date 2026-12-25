import TM.Push

/-!
# The two-word sweepers: a round that starts from whole digits and separators never halts

A round of `TM.Push` is one visit to `10 y`.  Call `y` *clean* if it is made of the digits `010`, `110`, `100` (0, 1, 2)
and the separator `1010`, with blank tape behind.  For a visit relation `V` (the head goes in over the 0 next to the word
and comes back out over it) the rules of `Base` say:

* a visit adds 1 to a digit, passes one visit on when 2 becomes 0, and two through a separator; so a visit to a clean
  word ends and leaves a clean word (`word_inc`);
* a word that is one cell out of step (`0 u`, `1 u`) is put right by a few more visits.

The front `10` moves through `0` and `1010` unchanged (`10 010 = 100 10`, `10 1010 = 1010 10`) and is used up at a digit
1 or 2.  What it does at 1 depends on the table (`A1`).  With that rule, any number of visits to `10 y`, `y` clean, end
(`front`): the machine cannot halt in such a round.  So **it can only halt after some round has left a word that is not
clean** (`not_halts_of_clean`). -/

namespace TM.Front

open TM.Push

inductive Tok | d0 | d1 | d2 | sep
  deriving DecidableEq

def Tok.cells : Tok → List Bool
  | .d0 => [false, true, false]
  | .d1 => [true, true, false]
  | .d2 => [true, false, false]
  | .sep => [true, false, true, false]

abbrev tk (t : Tok) (u : Tape) : Tape := app t.cells u
abbrev z (u : Tape) : Tape := cons false u
abbrev o (u : Tape) : Tape := cons true u
abbrev a (u : Tape) : Tape := cons true (cons false u)

/-- A clean word: digits and separators, then blank tape. -/
def word : List Tok → Tape
  | [] => blank
  | t :: l => tk t (word l)

def digit : Nat → Tok
  | 0 => .d0
  | 1 => .d1
  | _ => .d2

/-- Blank tape after `n` visits: a base-3 number. -/
def num (n : Nat) : List Tok :=
  if _h : n = 0 then [] else digit ((n + 1) % 3) :: num ((n + 1) / 3)
termination_by n
decreasing_by omega

/-- A clean word after `n` visits. -/
def add : Nat → List Tok → List Tok
  | n, [] => num n
  | n, .d0 :: l => digit (n % 3) :: add (n / 3) l
  | n, .d1 :: l => digit ((n + 1) % 3) :: add ((n + 1) / 3) l
  | n, .d2 :: l => digit ((n + 2) % 3) :: add ((n + 2) / 3) l
  | n, .sep :: l => .sep :: add (2 * n) l

theorem num_zero : num 0 = [] := by rw [num]; rfl

theorem num_succ {n : Nat} (h : n ≠ 0) : num n = digit ((n + 1) % 3) :: num ((n + 1) / 3) := by
  rw [num, dite_eq_right h]

theorem add_digit (n r : Nat) (hr : r < 3) (l : List Tok) :
    add n (digit r :: l) = digit ((n + r) % 3) :: add ((n + r) / 3) l := by
  match r, hr with
  | 0, _ | 1, _ | 2, _ => rfl

theorem add_num (m n : Nat) : add m (num n) = num (m + n) := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    by_cases h : n = 0
    · subst h; rw [num_zero]; rfl
    · rw [num_succ h, num_succ (n := m + n) (by omega), add_digit _ _ (by omega), ih _ (by omega)]
      congr 2 <;> omega

theorem add_add (l : List Tok) (m n : Nat) : add m (add n l) = add (m + n) l := by
  induction l generalizing m n with
  | nil => exact add_num m n
  | cons t l ih =>
    cases t
    case sep => simp only [add, ih]; congr 2; omega
    all_goals
      simp only [add]
      rw [add_digit _ _ (by omega), ih]
      congr 2 <;> omega

theorem add_zero (l : List Tok) : add 0 l = l := by
  induction l with
  | nil => exact num_zero
  | cons t l ih => cases t <;> simp [add, ih, digit]

/-- The rules that all the tables share. -/
structure Base (V : Tape → Tape → Prop) : Prop where
  t0 : ∀ u, V (tk .d0 u) (tk .d1 u)
  t1 : ∀ u, V (tk .d1 u) (tk .d2 u)
  t2 : ∀ {u v}, V u v → V (tk .d2 u) (tk .d0 v)
  ts : ∀ {u v w}, V u v → V v w → V (tk .sep u) (tk .sep w)
  z : ∀ u, V (z u) (o u)
  o0 : ∀ {u v w}, V u v → V v w → V (o (tk .d0 u)) (tk .sep w)
  o1 : ∀ u, V (o (tk .d1 u)) (tk .sep u)
  o2 : ∀ u, V (o (tk .d2 u)) (tk .d2 (cons false u))
  os : ∀ u, V (o (tk .sep u)) (tk .d2 (a u))

variable {V : Tape → Tape → Prop}

variable (V) in
/-- Any number of visits to `s` end. -/
def All (s : Tape) : Prop := ∃ S : Tape → Prop, S s ∧ ∀ x, S x → ∃ y, S y ∧ V x y

theorem All.next {s : Tape} (h : All V s) : ∃ s', V s s' ∧ All V s' := by
  obtain ⟨S, hs, hS⟩ := h
  obtain ⟨y, hy, v⟩ := hS s hs
  exact ⟨y, v, S, hy, hS⟩

theorem All.step {s s' : Tape} (v : V s s') (h : All V s') : All V s := by
  obtain ⟨S, hs, hS⟩ := h
  refine ⟨fun x => x = s ∨ S x, .inl rfl, ?_⟩
  rintro x (rfl | hx)
  · exact ⟨s', .inr hs, v⟩
  · obtain ⟨y, hy, w⟩ := hS x hx
    exact ⟨y, .inr hy, w⟩

theorem All.cast {s s' : Tape} (h : All V s) (e : s = s') : All V s' := e ▸ h

theorem All.tk (B : Base V) (t : Tok) {u : Tape} (h : All V u) : All V (tk t u) := by
  obtain ⟨S, hs, hS⟩ := h
  refine ⟨fun x => ∃ t y, S y ∧ x = Front.tk t y, ⟨t, u, hs, rfl⟩, ?_⟩
  rintro x ⟨t, y, hy, rfl⟩
  obtain ⟨y', hy', v⟩ := hS y hy
  obtain ⟨y'', hy'', v'⟩ := hS y' hy'
  cases t with
  | d0 => exact ⟨_, ⟨.d1, y, hy, rfl⟩, B.t0 y⟩
  | d1 => exact ⟨_, ⟨.d2, y, hy, rfl⟩, B.t1 y⟩
  | d2 => exact ⟨_, ⟨.d0, y', hy', rfl⟩, B.t2 v⟩
  | sep => exact ⟨_, ⟨.sep, y'', hy'', rfl⟩, B.ts v v'⟩

theorem o_blank : o blank = tk .d2 blank := by
  show o blank = o (cons false (cons false blank)); rw [← blank_eq, ← blank_eq]

theorem a_blank : a blank = tk .d2 blank := by
  show o (cons false blank) = o (cons false (cons false blank)); rw [← blank_eq, ← blank_eq]

theorem digit_visit (B : Base V) {f : Nat → Tape} (h : ∀ n, V (f n) (f (n + 1))) (n : Nat) :
    V (tk (digit (n % 3)) (f (n / 3))) (tk (digit ((n + 1) % 3)) (f ((n + 1) / 3))) := by
  have e : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases e with e | e | e
  · rw [e, show (n + 1) % 3 = 1 by omega, show (n + 1) / 3 = n / 3 by omega]; exact B.t0 _
  · rw [e, show (n + 1) % 3 = 2 by omega, show (n + 1) / 3 = n / 3 by omega]; exact B.t1 _
  · rw [e, show (n + 1) % 3 = 0 by omega, show (n + 1) / 3 = n / 3 + 1 by omega]; exact B.t2 (h _)

theorem num_visit (B : Base V) (n : Nat) : V (word (num n)) (word (num (n + 1))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have b : V (word (num 0)) (word (num 1)) := by
      have := B.z blank
      rw [o_blank, z, ← blank_eq] at this
      have e : num 1 = [.d2] := by rw [num_succ (by omega)]; exact congrArg _ num_zero
      rw [num_zero, e]; exact this
    by_cases h : n = 0
    · subst h; exact b
    · rw [num_succ h, num_succ (n := n + 1) (by omega)]
      have e : (n + 1) % 3 = 0 ∨ (n + 1) % 3 = 1 ∨ (n + 1) % 3 = 2 := by omega
      rcases e with e | e | e
      · rw [e, show (n + 1 + 1) % 3 = 1 by omega, show (n + 1 + 1) / 3 = (n + 1) / 3 by omega]; exact B.t0 _
      · rw [e, show (n + 1 + 1) % 3 = 2 by omega, show (n + 1 + 1) / 3 = (n + 1) / 3 by omega]; exact B.t1 _
      · rw [e, show (n + 1 + 1) % 3 = 0 by omega, show (n + 1 + 1) / 3 = (n + 1) / 3 + 1 by omega]
        exact B.t2 (ih _ (by omega))

/-- **A visit to a clean word ends and leaves a clean word.** -/
theorem visit (B : Base V) (l : List Tok) (n : Nat) : V (word (add n l)) (word (add (n + 1) l)) := by
  induction l generalizing n with
  | nil => exact num_visit B n
  | cons t l ih =>
    cases t with
    | d0 => exact digit_visit B ih n
    | d1 => exact digit_visit B ih (n + 1)
    | d2 => exact digit_visit B ih (n + 2)
    | sep =>
      refine B.ts (ih (2 * n)) ?_
      exact ih (2 * n + 1)

theorem visit₁ (B : Base V) (l : List Tok) : V (word l) (word (add 1 l)) := by
  have := visit B l 0; rwa [add_zero] at this

theorem all_word (B : Base V) (l : List Tok) : All V (word l) :=
  ⟨fun x => ∃ l, x = word l, ⟨l, rfl⟩, by rintro x ⟨l, rfl⟩; exact ⟨_, ⟨_, rfl⟩, visit₁ B l⟩⟩

variable (V) in
/-- Any number of visits to `1 l` and to `10 l` end. -/
def P (l : List Tok) : Prop := All V (o (word l)) ∧ All V (a (word l))

theorem P.z (B : Base V) {l : List Tok} (h : P V l) : All V (z (word l)) := h.1.step (B.z _)

variable (V) in
/-- `P` for a word and for what lies behind each of its tokens, also after one more visit, and behind a separator after
any number of visits. -/
def G : List Tok → Prop
  | [] => P V [] ∧ P V (add 1 [])
  | t :: l => (P V (t :: l) ∧ P V (add 1 (t :: l))) ∧ G l ∧ (t = .sep → ∀ n, P V (add n l))

theorem G.p {l : List Tok} (h : G V l) : P V l ∧ P V (add 1 l) := by
  cases l with
  | nil => exact h
  | cons t l => exact h.1

variable (V) in
/-- What a table does with the front at a digit 1. -/
def A1 : Prop := ∀ l, G V l → All V (a (tk .d1 (word l)))

theorem P.cons (B : Base V) {l : List Tok} {t : Tok} (h : P V l) (h1 : t = .d1 → All V (a (tk .d1 (word l)))) :
    P V (t :: l) := by
  obtain ⟨u, hu, au⟩ := (all_word B l).next
  obtain ⟨w, hw, aw⟩ := au.next
  cases t with
  | d0 => exact ⟨(aw.tk B .sep).step (B.o0 hu hw), h.2.tk B .d2⟩
  | d1 => exact ⟨((all_word B l).tk B .sep).step (B.o1 _), h1 rfl⟩
  | d2 => exact ⟨((h.z B).tk B .d2).step (B.o2 _), (h.z B).tk B .sep⟩
  | sep => exact ⟨(h.2.tk B .d2).step (B.os _), h.2.tk B .sep⟩

theorem P.nil (B : Base V) : P V [] := by
  have h : All V (tk .d2 blank) := (all_word B []).tk B .d2
  refine ⟨?_, ?_⟩
  · show All V (o blank); rwa [o_blank]
  · show All V (a blank); rwa [a_blank]

theorem G.num (B : Base V) (H : A1 V) (n : Nat) : G V (num n) := by
  -- `P (num (n + 1))` when `G` holds up to `n`
  have key : ∀ n, (∀ m, m < n → G V (Front.num m)) → P V (Front.num n) → P V (Front.num (n + 1)) := by
    intro n ih hn
    rw [num_succ (by omega)]
    by_cases h : n ≤ 1
    · have e : n = 0 ∨ n = 1 := by omega
      rcases e with rfl | rfl
      · exact P.cons B hn fun h => absurd h (by decide)
      · exact P.cons B hn fun h => absurd h (by decide)
    · exact P.cons B (ih _ (by omega)).p.1 fun _ => H _ (ih _ (by omega))
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hn : P V (Front.num n) := by
      cases n with
      | zero => rw [num_zero]; exact P.nil B
      | succ n => exact key n (fun m h => ih m (by omega)) (ih n (by omega)).p.1
    have hs := key n ih hn
    have e : add 1 (Front.num n) = Front.num (n + 1) := by rw [add_num]; congr 1; omega
    by_cases h : n = 0
    · subst h
      rw [num_zero] at hn ⊢
      exact ⟨hn, hs⟩
    · rw [num_succ h] at hn e ⊢
      refine ⟨⟨hn, e ▸ hs⟩, ih _ (by omega), fun h => ?_⟩
      have : (n + 1) % 3 = 0 ∨ (n + 1) % 3 = 1 ∨ (n + 1) % 3 = 2 := by omega
      rcases this with e | e | e <;> rw [e] at h <;> cases h

theorem G.add (B : Base V) (H : A1 V) (l : List Tok) (n : Nat) : G V (add n l) := by
  induction l generalizing n with
  | nil => exact G.num B H n
  | cons t l ih =>
    have hp : ∀ t m, P V (t :: Front.add m l) := fun t m => P.cons B (ih m).p.1 fun _ => H _ (ih m)
    have hq : ∀ n, P V (Front.add n (t :: l)) := fun n => by cases t <;> exact hp _ _
    have hs : ∀ n, P V (Front.add 1 (Front.add n (t :: l))) := fun n => by rw [add_add]; exact hq _
    have hh := hs n
    have hk := hq n
    cases t with
    | sep => exact ⟨⟨hk, hh⟩, ih _, fun _ k => by rw [add_add]; exact (ih _).p.1⟩
    | d0 | d1 | d2 =>
      refine ⟨⟨hk, hh⟩, ih _, fun h => ?_⟩
      revert h
      unfold digit
      split <;> intro h <;> cases h

/-- **Any number of visits to `10 y` end when `y` is clean.** -/
theorem front (B : Base V) (H : A1 V) (l : List Tok) : All V (a (word l)) := by
  have := (G.add B H l 0).p.1.2; rwa [add_zero] at this

/-! ## Visits of a machine -/

section Machine

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

/-- `c` leads to `c'` in at least `k` steps. -/
def Rch (k : Nat) (c c' : Cfg Q) : Prop := ∃ t, k ≤ t ∧ steps δ t c = some c'

variable {δ} in
theorem Rch.trans {j k : Nat} {c c' c'' : Cfg Q} : Rch δ j c c' → Rch δ k c' c'' → Rch δ (j + k) c c'' :=
  fun ⟨_, l, h⟩ ⟨_, l', h'⟩ => ⟨_, Nat.add_le_add l l', steps_seq δ h h'⟩

variable {δ} in
theorem Rch.le {j k : Nat} {c c' : Cfg Q} (h : Rch δ k c c') (e : j ≤ k) : Rch δ j c c' :=
  let ⟨t, l, h⟩ := h; ⟨t, Nat.le_trans e l, h⟩

/-- One visit from state D that ends in state E or X, in at least `k` steps. -/
def Visit (D E X : Q) (k : Nat) (y y' : Tape) : Prop :=
  ∃ q, (q = E ∨ q = X) ∧ ∀ R, Rch δ k ⟨y, cons false R, D⟩ ⟨cons false y', R, q⟩

variable {δ} in
theorem Visit.le {D E X : Q} {j k : Nat} {y y' : Tape} (v : Visit δ D E X k y y') (e : j ≤ k) : Visit δ D E X j y y' :=
  let ⟨q, h, r⟩ := v; ⟨q, h, fun R => (r R).le e⟩

variable {δ} in
theorem Visit.e {D E : Q} {k : Nat} {y y' : Tape} (v : Visit δ D E E k y y') (R : Tape) :
    Rch δ k ⟨y, cons false R, D⟩ ⟨cons false y', R, E⟩ := by
  obtain ⟨q, rfl | rfl, h⟩ := v <;> exact h R

/-- A run into `u` from state `F` that comes back in state `q` over a cell `b`, in at least `k` steps. -/
def Pass (F q : Q) (b : Bool) (k : Nat) (u r : Tape) : Prop := ∀ R, Rch δ k ⟨u, cons false R, F⟩ ⟨cons b r, R, q⟩

variable {δ} in
theorem Pass.le {F q : Q} {b : Bool} {j k : Nat} {u r : Tape} (v : Pass δ F q b k u r) (e : j ≤ k) : Pass δ F q b j u r :=
  fun R => (v R).le e

/-- `k` rounds lead from `y₀` to `y`. -/
inductive Rounds (V : Tape → Tape → Prop) (y₀ : Tape) : Nat → Tape → Prop
  | zero : Rounds V y₀ 0 y₀
  | succ {k : Nat} {y y' : Tape} : Rounds V y₀ k y → V (a y) y' → Rounds V y₀ (k + 1) y'

variable {A B C D E X : Q}

theorem round (h : Rows δ A B C D E) (hX : X = A ∨ δ X false = some (false, .L, C)) {y y' : Tape}
    {k : Nat} (v : Visit δ D E X k (a y) y') :
    ∃ t, k ≤ t ∧ steps δ (t + 1) (cfg A y) = some (cfg A y') := by
  obtain ⟨q, hq, v⟩ := v
  obtain ⟨t, hk, ht⟩ := v (cons false (cons true blank))
  have hq : q = A ∨ δ q false = some (false, .L, C) := by
    rcases hq with rfl | rfl
    · exact .inr h.e0
    · exact hX
  rcases hq with rfl | hq
  · exact ⟨6 + t, by omega, steps_congr δ (by omega) (steps_seq δ (to_visit h y) ht)⟩
  · have e : steps δ 2 ⟨cons false y', cons false (cons true blank), q⟩ = some (cfg A y') := by
      simp [steps, step, hq, h.c0, cfg]
    exact ⟨6 + (t + 2), by omega, steps_congr δ (by omega) (steps_seq δ (to_visit h y) (steps_seq δ ht e))⟩

/-- **The machine never halts if every round leaves a clean word.** -/
theorem not_halts_of_clean (h : Rows δ A B C D E) (hX : X = A ∨ δ X false = some (false, .L, C))
    (B' : Base (Visit δ D E X 0))
    (H : A1 (Visit δ D E X 0)) {l₀ : List Tok} {n : Nat} {c : Cfg Q} (hs : steps δ n c = some (cfg A (word l₀)))
    (hc : ∀ k y, Rounds (Visit δ D E X 0) (word l₀) k y → ∃ l, y = word l) : ¬ Halts δ c := by
  have R : ∀ k, ∃ y, Rounds (Visit δ D E X 0) (word l₀) k y ∧ ∃ t, k ≤ t ∧ steps δ t c = some (cfg A y) := by
    intro k
    induction k with
    | zero => exact ⟨_, .zero, n, Nat.zero_le _, hs⟩
    | succ k ih =>
      obtain ⟨y, r, t, hk, ht⟩ := ih
      obtain ⟨l, rfl⟩ := hc k y r
      obtain ⟨y', v, _⟩ := (front B' H l).next
      obtain ⟨s, _, e⟩ := round δ h hX v
      exact ⟨y', .succ r v, t + (s + 1), by omega, steps_seq δ ht e⟩
  refine not_halts_of_forall δ fun m => ?_
  obtain ⟨y, _, t, hk, ht⟩ := R m
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact steps_le δ ht

end Machine

end TM.Front
