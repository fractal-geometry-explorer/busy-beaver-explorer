import Machine
import TM.MapOrbit

/-!
# The map on block lengths, and when the machine halts

A tape half is a list of numbers, nearest block first: `a` stands for the block `1^(a+1)` followed by one 0 (`enc`).
A state `(L, R)` is the configuration `L D> 0 R`: state D on a 0 between the two halves.  `next` makes one move.
With `a :: L` on the left and `q = a / 2`, it first adds `q` to the next block on each side (`halve`); then

* `a` odd: one more 1 on the left, and an empty block (value 0) appears on the right;
* `a` even: the first block `q` of the right half loses 2, moves to the left, and all blocks of the right half follow it
  (`pour`), so the head is back at the right end; small cases apart.

`halts_iff_map` : the machine halts from blank tape iff the orbit of `next` from `([2], [])` stops.
`halts_iff_mersenne` : it halts iff the orbit reaches a state whose left half is the single number `2^(k+1) - 1`, that is
a single block of length `2^(k+1)`, with something on the right.
The rules were first proved by DeepMind (google-deepmind/cryptids, `StackReduction`), as smaller moves in two modes.
-/

set_option autoImplicit false

namespace H118184

open TM

/-- A tape half: the block `1^(a+1) 0` for each number `a`. -/
def enc : List Nat → Tape
  | [] => blank
  | a :: s => rep (a + 1) [true] (cons false (enc s))

/-- `k` more 1s in front of a tape half. -/
def add (k : Nat) : List Nat → List Nat
  | [] => if k = 0 then [] else [k - 1]
  | a :: s => (a + k) :: s

/-- The blocks of `R` move one by one in front of `L`. -/
def pour : List Nat → List Nat → List Nat
  | [], L => L
  | e :: R, L => pour R (e :: L)

abbrev S := List Nat × List Nat

def next : S → Option S
  | ([], _) => none
  | (a :: L, R) =>
    if a % 2 = 1 then some (add (a / 2 + 1) L, 0 :: add (a / 2) R)
    else match add (a / 2) R with
      | [] => some (add (a / 2 + 3) L, [])
      | [0] => some (add (a / 2 + 6) L, [])
      | 0 :: _ :: _ => none
      | 1 :: R' => some (add (a / 2 + 4) L, add 1 R')
      | (d + 2) :: R' => some (pour R' (d :: add (a / 2 + 4) L), [0])

/-- The configuration of a state. -/
def conf (s : S) : Config := ⟨enc s.1, cons false (enc s.2), .D⟩

abbrev Plus := TM.Plus trans
abbrev Star := TM.Star trans

theorem enc_add (k : Nat) (L : List Nat) : enc (add k L) = rep k [true] (enc L) := by
  cases L with
  | nil =>
    cases k with
    | zero => rfl
    | succ k => simp [add, enc, cons_false_blank]
  | cons a s => simp only [add, enc, ones_ones]; exact ones_eq (by omega) _

theorem walkA (n : Nat) (l r : Tape) :
    steps (n * 1) ⟨rep n [true] l, cons true r, .A⟩ = some ⟨l, cons true (rep n [true] r), .A⟩ :=
  cross_l trans (u := [true]) (w := [true]) (v := [true]) (s := 1) (q := .A) (fun _ _ => rfl) n l r

theorem walkF (n : Nat) (l r : Tape) :
    steps (n * 1) ⟨l, rep n [true] r, .F⟩ = some ⟨rep n [true] l, r, .F⟩ :=
  cross_r trans (u := []) (w := [true]) (v := [true]) (s := 1) (q := .F) (fun _ _ => rfl) n l r

/-- Two 1s of the left block become one 1 on each side. -/
theorem two (a : Nat) (X Y : Tape) :
    Star ⟨rep (a + 3) [true] (cons false X), cons false Y, .D⟩
      ⟨rep (a + 1) [true] (cons false (cons true X)), cons false (cons true Y), .D⟩ := by
  have h₁ : steps 2 ⟨rep (a + 3) [true] (cons false X), cons false Y, .D⟩
      = some ⟨rep (a + 1) [true] (cons false X), cons true (cons false (cons false Y)), .A⟩ := rfl
  have h₂ := walkA (a + 1) (cons false X) (cons false (cons false Y))
  have h₃ : steps 3 ⟨cons false X, cons true (rep (a + 1) [true] (cons false (cons false Y))), .A⟩
      = some ⟨cons false (cons true X), rep (a + 1) [true] (cons false (cons false Y)), .F⟩ := rfl
  have h₄ := walkF (a + 1) (cons false (cons true X)) (cons false (cons false Y))
  have h₅ : steps 4 ⟨rep (a + 1) [true] (cons false (cons true X)), cons false (cons false Y), .F⟩
      = some ⟨rep (a + 1) [true] (cons false (cons true X)), cons false (cons true Y), .D⟩ := rfl
  exact ⟨_, steps_seq trans h₁ (steps_seq trans h₂ (steps_seq trans h₃ (steps_seq trans h₄ h₅)))⟩

/-- The whole left block halved: `q` ones to each side, 1 or 2 cells of the block left. -/
theorem halve (e q : Nat) : ∀ X Y : Tape,
    Star ⟨rep (2 * q + e + 1) [true] (cons false X), cons false Y, .D⟩
      ⟨rep (e + 1) [true] (cons false (rep q [true] X)), cons false (rep q [true] Y), .D⟩ := by
  induction q with
  | zero => intro X Y; rw [show 2 * 0 + e + 1 = e + 1 by omega]; exact Star.refl _
  | succ q ih =>
    intro X Y
    have h := two (2 * q + e) X Y
    rw [show 2 * q + e + 3 = 2 * (q + 1) + e + 1 by omega] at h
    have h' := h.trans (ih (cons true X) (cons true Y))
    rw [ones_snoc, ones_snoc] at h'
    exact h'

/-- Head moving right over the right half: every block passes to the left, and the head turns at the end. -/
theorem pour_run (R : List Nat) : ∀ (k : Nat) (L : List Nat),
    Plus ⟨cons false (enc (k :: L)), enc R, .F⟩ ⟨enc (pour R (k :: L)), cons false (enc [0]), .D⟩ := by
  induction R with
  | nil =>
    intro k L
    exact plus_of (k := 1) (d := ⟨enc (k :: L), cons false (cons true (tail blank)), .D⟩) rfl rfl
      (by simp only [enc, pour, tail_blank, cons_false_blank]; rfl)
  | cons e R ih =>
    intro k L
    have h₁ := walkF (e + 1) (cons false (enc (k :: L))) (cons false (enc R))
    have h₂ : steps 3 ⟨rep (e + 1) [true] (cons false (enc (k :: L))), cons false (enc R), .F⟩
        = some ⟨cons false (enc (e :: k :: L)), enc R, .F⟩ := rfl
    exact (Star.trans ⟨_, h₁⟩ ⟨_, h₂⟩).trans_plus (ih e (k :: L))

/-- One 1 left of the head: three more 1s appear on the left and the head stands on the right half. -/
theorem last_one (X Y : Tape) :
    steps 5 ⟨cons true (cons false X), cons false Y, .D⟩ = some ⟨rep 3 [true] X, Y, .D⟩ := rfl

abbrev Rel (s : S) (c : Config) : Prop := c = conf s
abbrev Lands := TM.Lands trans Rel

theorem step_rel : ∀ s c, Rel s c → Lands c (next s) := by
  rintro ⟨L, R⟩ c rfl
  rcases L with _ | ⟨a, L⟩
  · exact halts_at (n := 1) (d := ⟨blank, cons false (cons false (enc R)), .E⟩) rfl rfl rfl
  · have ha : a = 2 * (a / 2) + a % 2 := by omega
    have h := halve (a % 2) (a / 2) (enc L) (enc R)
    rw [← ha, ← enc_add, ← enc_add] at h
    rcases Nat.mod_two_eq_zero_or_one a with e | e
    · -- even
      rw [e] at h
      have h₀ : Plus (conf (a :: L, R)) ⟨rep 3 [true] (enc (add (a / 2) L)), enc (add (a / 2) R), .D⟩ :=
        h.trans_plus ⟨4, last_one _ _⟩
      have ea : ∀ j, enc (add (a / 2 + j) L) = rep j [true] (enc (add (a / 2) L)) := by
        intro j; rw [enc_add, enc_add, ones_ones]; exact ones_eq (by omega) _
      simp only [next, e, show ¬ (0 = 1) by omega, ite_false]
      generalize add (a / 2) R = R₁ at h₀ ⊢
      match R₁, h₀ with
      | [], h₀ => exact ⟨_, h₀, by simp only [Rel, conf, ea, enc, cons_false_blank]⟩
      | [0], h₀ =>
        refine ⟨_, h₀.trans_star (star_of (n := 3) rfl rfl rfl), ?_⟩
        simp only [Rel, conf, ea, enc, cons_false_blank]; rfl
      | 0 :: e' :: R', h₀ =>
        exact Halts.pre h₀.star (halts_at (n := 2) rfl rfl rfl)
      | 1 :: R', h₀ =>
        refine ⟨_, h₀.trans_star (star_of (n := 3) rfl rfl rfl), ?_⟩
        simp only [Rel, conf, ea, enc_add]; rfl
      | (d + 2) :: R', h₀ =>
        have h₁ : steps 2 ⟨rep 3 [true] (enc (add (a / 2) L)), enc ((d + 2) :: R'), .D⟩
            = some ⟨cons false (rep 4 [true] (enc (add (a / 2) L))), rep (d + 1) [true] (cons false (enc R')), .F⟩ := rfl
        have h₂ := walkF (d + 1) (cons false (rep 4 [true] (enc (add (a / 2) L)))) (cons false (enc R'))
        have h₃ : steps 3 ⟨rep (d + 1) [true] (cons false (rep 4 [true] (enc (add (a / 2) L)))), cons false (enc R'), .F⟩
            = some ⟨cons false (enc (d :: add (a / 2 + 4) L)), enc R', .F⟩ := by
          simp only [enc, ea]; rfl
        exact ⟨_, h₀.trans ((Star.trans ⟨_, h₁⟩ (Star.trans ⟨_, h₂⟩ ⟨_, h₃⟩)).trans_plus (pour_run R' _ _)), rfl⟩
    · -- odd
      rw [e] at h
      simp only [next, e, ite_true]
      refine ⟨_, h.trans_plus (plus_of (k := 6) rfl rfl rfl), ?_⟩
      have ea : enc (add (a / 2 + 1) L) = cons true (enc (add (a / 2) L)) := by
        rw [enc_add, enc_add, ones_cons]
      simp only [Rel, conf, ea, enc]; rfl

theorem start_run : ∃ t c, steps t init = some c ∧ Rel ([2], []) c := by
  refine ⟨3, _, rfl, ?_⟩
  simp only [Rel, conf, enc, cons_false_blank]; rfl

/-- **The machine halts from blank tape iff the orbit of the map stops.** -/
theorem halts_iff_map : HaltsFromBlank ↔ ∃ n, orbit next ([2], []) n = none :=
  halts_iff_orbit start_run step_rel

/-! ## Where the orbit can stop -/

theorem add_pos (k : Nat) (L : List Nat) : add (k + 1) L ≠ [] := by cases L <;> simp [add]

theorem pour_ne (R : List Nat) : ∀ k L, pour R (k :: L) ≠ [] := by
  induction R with
  | nil => intro k L; simp [pour]
  | cons e R ih => intro k L; exact ih e _

/-- Kept by every move: something is on the left, and `0 | 0 e ..` comes only from a left half `[1]`. -/
def Inv (s : S) : Prop := s.1 ≠ [] ∧ ∀ L e R, s = (0 :: L, 0 :: e :: R) → L = []

theorem inv_next (s s' : S) (h : next s = some s') : Inv s' := by
  obtain ⟨_ | ⟨a, L⟩, R⟩ := s
  · simp [next] at h
  · simp only [next] at h
    split at h
    · cases h
      refine ⟨add_pos _ _, ?_⟩
      intro L' e R' h'
      cases L with
      | nil => simp [add] at h'; exact h'.1.2
      | cons b L => simp [add] at h'
    · split at h
      · cases h; exact ⟨add_pos _ _, by intro L' e R' h'; simp at h'⟩
      · cases h; exact ⟨add_pos _ _, by intro L' e R' h'; simp at h'⟩
      · cases h
      · cases h
        refine ⟨add_pos _ _, ?_⟩
        intro L' e R' h'
        cases L <;> simp [add] at h'
      · cases h; exact ⟨pour_ne _ _ _, by intro L' e R' h'; simp at h'⟩

theorem inv_orbit : ∀ n s, orbit next ([2], []) n = some s → Inv s := by
  intro n
  cases n with
  | zero => intro s h; cases h; exact ⟨by simp, by intro L e R h; simp at h⟩
  | succ n =>
    intro s h
    simp only [orbit] at h
    cases e : orbit next ([2], []) n with
    | none => rw [e] at h; cases h
    | some s₁ => rw [e] at h; exact inv_next s₁ s h

/-- A move stops only at `0 | 0 e ..`. -/
theorem stop_form {s : S} (hi : Inv s) (h : next s = none) : ∃ e R, s = ([0], 0 :: e :: R) := by
  obtain ⟨_ | ⟨a, L⟩, R⟩ := s
  · exact absurd rfl hi.1
  · simp only [next] at h
    split at h
    · cases h
    · split at h <;> first | cases h | skip
      rename_i hodd _ e R' hR
      cases R with
      | nil => simp only [add] at hR; split at hR <;> simp at hR
      | cons b R =>
        simp only [add, List.cons.injEq] at hR
        obtain ⟨h0, rfl⟩ := hR
        have : a = 0 := by omega
        have : b = 0 := by omega
        subst a b
        exact ⟨e, R', by rw [hi.2 L e R' rfl]⟩

/-- The only state before a stop. -/
theorem before (s : S) (b : Nat) (R : List Nat) (h : next s = some ([0], 0 :: b :: R)) : s = ([1], b :: R) := by
  obtain ⟨_ | ⟨a, L⟩, R₀⟩ := s
  · simp [next] at h
  · simp only [next] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, true_and] at h
      obtain ⟨h₁, h₂⟩ := h
      cases L with
      | nil =>
        simp [add] at h₁
        have : a = 1 := by omega
        subst a
        cases R₀ with
        | nil => simp [add] at h₂
        | cons c R₀ => simp [add] at h₂; simp [h₂]
      | cons c L => simp [add] at h₁
    · split at h <;> simp at h
      obtain ⟨h₁, -⟩ := h
      cases L <;> simp [add] at h₁

/-- A single block of length `2^(k+1)` on the left, with something on the right, is halved down to a halt. -/
theorem mersenne_stops (k : Nat) : ∀ R, R ≠ [] → ∀ n, orbit next ([2], []) n = some ([2 ^ (k + 1) - 1], R) →
    ∃ m, orbit next ([2], []) m = none := by
  induction k with
  | zero =>
    intro R hR n h
    obtain ⟨e, R, rfl⟩ := List.exists_cons_of_ne_nil hR
    exact ⟨n + 2, by simp [orbit, h, next, add]⟩
  | succ k ih =>
    intro R hR n h
    have hp : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
    have e2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    refine ih (0 :: add ((2 ^ (k + 1 + 1) - 1) / 2) R) (by simp) (n + 1) ?_
    simp only [orbit, h, Option.bind, next]
    rw [ite_eq_left (by omega)]
    simp only [add, Nat.add_one_ne_zero, ite_false, Option.some.injEq, Prod.mk.injEq, and_true, List.cons.injEq]
    omega

/-- **When the machine halts.**  Exactly when some state of the orbit has, on the left, a single block whose length is a
power of two (at least 2), and something on the right. -/
theorem halts_iff_mersenne :
    HaltsFromBlank ↔ ∃ n k R, R ≠ [] ∧ orbit next ([2], []) n = some ([2 ^ (k + 1) - 1], R) := by
  rw [halts_iff_map]
  constructor
  · rintro ⟨n, h⟩
    induction n with
    | zero => cases h
    | succ n ih =>
      cases e : orbit next ([2], []) n with
      | none => exact ih e
      | some s =>
        simp only [orbit, e, Option.bind] at h
        obtain ⟨b, R, rfl⟩ := stop_form (inv_orbit n s e) h
        -- the state before is `[1] | b ..`
        cases n with
        | zero => simp [orbit] at e
        | succ n =>
          simp only [orbit] at e
          cases e' : orbit next ([2], []) n with
          | none => rw [e'] at e; cases e
          | some s' =>
            rw [e'] at e
            refine ⟨n, 0, b :: R, by simp, ?_⟩
            rw [e']
            exact congrArg some (before s' b R e)
  · rintro ⟨n, k, R, hR, h⟩
    exact mersenne_stops k R hR n h

end H118184

#print axioms H118184.halts_iff_map
#print axioms H118184.halts_iff_mersenne
