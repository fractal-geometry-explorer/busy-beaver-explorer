import Rules

/-!
# No stretch of tape is a wall for 1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD

The head has not come back to the left end since step 4.4·10^7.  Could a finite word `w` of the tape be the reason,
a word that the head, coming from the right, can never cross?  No.  A *visit* of `w` starts with the head on the
last cell of `w` in state D, E or F (the head has just moved left onto it) and ends when the head leaves `w` on
the right.  Then, for every `w`:

* `rewrite_any`: a finite list of visits turns `w` into any other word of the same length;
* `no_wall`: a finite list of visits, followed by one more entry, carries the head across `w` to the left.

So "the left part is sealed" cannot be proved from what is written on the left part alone: it has to use what the
active zone does (which visits it makes).  The theorems do not say that a tape to the right of `w` exists that makes
these visits, and they do not say whether the machine halts.

Words are listed from the right: the head of the list is the cell nearest to the active zone.
-/

namespace H180739

open TM

/-- The head has just moved left, in state `s`, from the first cell of `R` onto the last cell of `L`. -/
def enter (s : St) (L R : Tape) : Config := ⟨tail L, cons (L 0) R, s⟩

/-- The head has just moved right, in state `s`, onto the first cell of `R`. -/
def leave (s : St) (L R : Tape) : Config := ⟨L, R, s⟩

/-- `c` reaches `c'`. -/
def Runs (c c' : Config) : Prop := ∃ n, steps n c = some c'

theorem Runs.refl (c : Config) : Runs c c := ⟨0, rfl⟩

theorem Runs.trans {a b c : Config} (h₁ : Runs a b) (h₂ : Runs b c) : Runs a c := by
  obtain ⟨n, h₁⟩ := h₁
  obtain ⟨m, h₂⟩ := h₂
  exact ⟨n + m, steps_seq _ h₁ h₂⟩

/-- One visit: entered in state D, E or F, the word `w` becomes `w'` and the head leaves on the right.  Nothing to the
left of `w` or to the right of it matters or changes. -/
def Visit (w w' : List Bool) : Prop :=
  ∃ s q, (s = .D ∨ s = .E ∨ s = .F) ∧ ∀ L R, Runs (enter s (app w L) R) (leave q (app w' L) R)

/-- A finite list of visits. -/
inductive Visits : List Bool → List Bool → Prop
  | refl (w) : Visits w w
  | cons {u v w} : Visit u v → Visits v w → Visits u w

theorem Visits.trans {u v w : List Bool} (h₁ : Visits u v) (h₂ : Visits v w) : Visits u w := by
  induction h₁ with
  | refl => exact h₂
  | cons h _ ih => exact .cons h (ih h₂)

/-- Visits of a word are visits of any longer word with the same right part. -/
theorem Visits.extend {u v : List Bool} (h : Visits u v) (x : List Bool) : Visits (u ++ x) (v ++ x) := by
  induction h with
  | refl => exact .refl _
  | cons h _ ih =>
    obtain ⟨s, q, hs, h⟩ := h
    refine .cons ⟨s, q, hs, fun L R => ?_⟩ ih
    simpa [app_app] using h (app x L) R

/-- `(10)^k` as a list. -/
def alt : Nat → List Bool
  | 0 => []
  | k + 1 => true :: false :: alt k

theorem app_alt (k : Nat) (L : Tape) : app (alt k) L = rep k [true, false] L := by
  induction k with
  | zero => rfl
  | succ k ih => simp [alt, ih]

theorem length_alt (k : Nat) : (alt k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [alt, ih]; omega

/-- Leftward pass: E crosses the alternating word. -/
theorem passE (k : Nat) : ∀ L R : Tape,
    Runs (enter .E (app (alt k) L) R) (enter .E L (rep k [true, false] R)) := by
  induction k with
  | zero => exact fun L R => .refl _
  | succ k ih =>
    intro L R
    have h : Runs (enter .E (app (alt (k + 1)) L) R) (enter .E (app (alt k) L) (cons true (cons false R))) := ⟨2, rfl⟩
    have e : rep k [true, false] (cons true (cons false R)) = rep (k + 1) [true, false] R :=
      rep_app_comm k [true, false] R
    exact h.trans (e ▸ ih L _)

/-- Rightward return of D over `(10)^k`; it leaves some word of the same length. -/
theorem backD (k : Nat) (L R : Tape) : Runs (leave .D L (rep k [true, false] R)) (leave .D (rep k [true, false] L) R) :=
  ⟨_, shiftD k L R⟩

/-- Rightward return of A over `(10)^k`. -/
theorem backA (k : Nat) (L R : Tape) : Runs (leave .A L (rep k [true, false] R)) (leave .A (rep k [true, false] L) R) :=
  ⟨_, shiftA k L R⟩

/-- For every length there is a word through which one visit turns the next cell from 0 to 1. -/
theorem flip01 (n : Nat) : ∃ p p' : List Bool, p.length = n ∧ p'.length = n ∧ Visit (p ++ [false]) (p' ++ [true]) := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · refine ⟨alt k, alt k, length_alt k, length_alt k, .E, .D, by simp, fun L R => ?_⟩
    simp only [← app_app]
    refine (passE k _ R).trans ?_
    refine Runs.trans (b := leave .D (cons true L) (rep k [true, false] R)) ⟨1, rfl⟩ ?_
    rw [app_alt]
    exact backD k _ R
  · refine ⟨false :: alt k, false :: alt k, by simp [length_alt], by simp [length_alt], .F, .E, by simp, fun L R => ?_⟩
    simp only [List.cons_append, app_cons, ← app_app]
    refine Runs.trans (b := enter .E (app (alt k) (app [false] L)) (cons true R)) ⟨1, rfl⟩ ?_
    refine (passE k _ _).trans ?_
    refine Runs.trans (b := leave .D (cons true L) (rep k [true, false] (cons true R))) ⟨1, rfl⟩ ?_
    refine (backD k _ _).trans ?_
    rw [app_alt]
    exact ⟨1, rfl⟩

/-- For every length there is a word through which one visit turns the next cell from 1 to 0. -/
theorem flip10 (n : Nat) : ∃ p p' : List Bool, p.length = n ∧ p'.length = n ∧ Visit (p ++ [true]) (p' ++ [false]) := by
  obtain rfl | rfl | ⟨k, rfl | rfl⟩ : n = 0 ∨ n = 1 ∨ ∃ k, n = 2 * k + 2 ∨ n = 2 * k + 3 := by
    by_cases h0 : n = 0
    · exact .inl h0
    by_cases h1 : n = 1
    · exact .inr (.inl h1)
    exact .inr (.inr ⟨(n - 2) / 2, by omega⟩)
  · exact ⟨[], [], rfl, rfl, .D, .E, by simp, fun L R => ⟨1, rfl⟩⟩
  · exact ⟨[true], [true], rfl, rfl, .F, .D, by simp, fun L R => ⟨3, rfl⟩⟩
  · refine ⟨alt k ++ [true, true], alt k ++ [true, true], by simp [length_alt], by simp [length_alt],
      .E, .A, by simp, fun L R => ?_⟩
    simp only [← app_app]
    refine (passE k _ R).trans ?_
    refine Runs.trans (b := leave .A (app [true, true] (cons false L)) (rep k [true, false] R)) ⟨5, rfl⟩ ?_
    rw [app_alt]
    exact backA k _ R
  · refine ⟨false :: (alt k ++ [true, true]), false :: (alt k ++ [true, true]), by simp [length_alt],
      by simp [length_alt], .F, .D, by simp, fun L R => ?_⟩
    simp only [List.cons_append, app_cons, ← app_app]
    refine Runs.trans (b := enter .E (app (alt k) (app [true, true] (app [true] L))) (cons true R)) ⟨1, rfl⟩ ?_
    refine (passE k _ _).trans ?_
    refine Runs.trans (b := leave .A (app [true, true] (cons false L)) (rep k [true, false] (cons true R))) ⟨5, rfl⟩ ?_
    refine (backA k _ _).trans ?_
    rw [app_alt]
    exact ⟨1, rfl⟩

/-- **Visits can rewrite any word into any other word of the same length.** -/
theorem rewrite_any : ∀ (n : Nat) (w w' : List Bool), w.length = n → w'.length = n → Visits w w' := by
  intro n
  induction n with
  | zero =>
    intro w w' h h'
    rw [List.length_eq_zero_iff.mp h, List.length_eq_zero_iff.mp h']
    exact .refl _
  | succ n ih =>
    intro w w' h h'
    have split : ∀ v : List Bool, v.length = n + 1 → ∃ u c, v = u ++ [c] ∧ u.length = n := by
      intro v hv
      have hne : v ≠ [] := by intro e; simp [e] at hv
      exact ⟨v.dropLast, v.getLast hne, (List.dropLast_concat_getLast hne).symm, by simp [hv]⟩
    obtain ⟨u, c, rfl, hu⟩ := split w h
    obtain ⟨u', c', rfl, hu'⟩ := split w' h'
    have go : ∀ {a b : Bool}, (∃ p p' : List Bool, p.length = n ∧ p'.length = n ∧ Visit (p ++ [a]) (p' ++ [b])) →
        Visits (u ++ [a]) (u' ++ [b]) := by
      rintro a b ⟨p, p', hp, hp', hv⟩
      exact ((ih u p hu hp).extend [a]).trans (.cons hv ((ih p' u' hp' hu').extend [b]))
    cases c <;> cases c'
    · exact (ih u u' hu hu').extend _
    · exact go (flip01 n)
    · exact go (flip10 n)
    · exact (ih u u' hu hu').extend _

/-- For every length there is a word that one entry crosses from right to left. -/
theorem crossable (n : Nat) : ∃ p : List Bool, p.length = n ∧ ∃ s, (s = .E ∨ s = .F) ∧
    ∀ L R, ∃ R', Runs (enter s (app p L) R) (enter .E L R') := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · exact ⟨alt k, length_alt k, .E, by simp, fun L R => ⟨_, passE k L R⟩⟩
  · refine ⟨false :: alt k, by simp [length_alt], .F, by simp, fun L R =>
      ⟨rep k [true, false] (cons true R), ?_⟩⟩
    exact Runs.trans (b := enter .E (app (alt k) L) (cons true R)) ⟨1, rfl⟩ (passE k L (cons true R))

/-- **No finite word is a wall**: after a finite list of visits, one more entry crosses `w` to the left. -/
theorem no_wall (w : List Bool) : ∃ w', w'.length = w.length ∧ Visits w w' ∧ ∃ s, (s = .E ∨ s = .F) ∧
    ∀ L R, ∃ R', Runs (enter s (app w' L) R) (enter .E L R') := by
  obtain ⟨p, hp, h⟩ := crossable w.length
  exact ⟨p, hp, rewrite_any _ w p rfl hp, h⟩

end H180739

#print axioms H180739.rewrite_any
#print axioms H180739.no_wall
