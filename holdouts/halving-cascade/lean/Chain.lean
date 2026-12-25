import Core

/-!
# The four-stage chain is the only way to halt

A machine with the core halts when `c` runs into `0 0` with a 1 somewhere behind (`c> 0 0 1`; on `0 0 0 .. 1` it may).
Whatever stands to the right of the head was left there by a move to the left, and a look at the moves that can leave
`000`, `01100` and `11100` with a 1 behind them gives, for every machine with the core that treats the blank far end as in
`HasEnd` and `GoodEnd`:

    S1:  c> 0 1 0 0 R      leaves 1 1 1 0 0 R
    S2:  a> 1 1 1 0 0 R    leaves 0 1 1 0 0 R
    S3:  a> 1 0 0 R        leaves 0 0 0 R

**a halt at `c> 0 0 R` is preceded by S3, that by S2, that by S1, each with the same tape `R` behind** (`chain`, `halts_chain`;
`Nine.lean` applies it to the nine machines from blank tape).
-/

namespace Core

open TM

/-- The tape from cell `k` on. -/
def drop (k : Nat) (r : Tape) : Tape := fun j => r (j + k)

/-- What stands behind a pattern: a property `T` of the tape from cell `k` on. -/
def Later (T : Tape → Prop) (r : Tape) (k : Nat) : Prop := T (drop k r)

/-- There is a 1 on the tape. -/
def One (r : Tape) : Prop := ∃ j, r j = true

section Moves

variable {T : Tape → Prop}

theorem later_tail {r : Tape} {k : Nat} : Later T (tail r) k ↔ Later T r (k + 1) := Iff.rfl

theorem later_cons {r : Tape} {v : Bool} {k : Nat} : Later T (cons v r) (k + 1) ↔ Later T r k := Iff.rfl

/-- `000`, `01100` and `11100` at the start of a tape, with a 1 behind. -/
def P3 (T : Tape → Prop) (r : Tape) : Prop := r 0 = false ∧ r 1 = false ∧ r 2 = false ∧ Later T r 3
def P2 (T : Tape → Prop) (r : Tape) : Prop := r 0 = false ∧ r 1 = true ∧ r 2 = true ∧ r 3 = false ∧ r 4 = false ∧ Later T r 5
def P1 (T : Tape → Prop) (r : Tape) : Prop := r 0 = true ∧ r 1 = true ∧ r 2 = true ∧ r 3 = false ∧ r 4 = false ∧ Later T r 5

/-- The pattern starts at no cell to the right of the head. -/
inductive Occ (P : Tape → Prop) : Tape → Prop
  | here {r} : P r → Occ P r
  | there {r} : Occ P (tail r) → Occ P r

theorem occ_cons {P : Tape → Prop} {v : Bool} {r : Tape} (h : Occ P (cons v r)) : P (cons v r) ∨ Occ P r := by
  cases h with
  | here h => exact Or.inl h
  | there h => rw [tail_cons] at h; exact Or.inr h

def S1 (T : Tape → Prop) (x : Cfg Role) : Prop := x.st = .c ∧ x.r 0 = false ∧ x.r 1 = true ∧ x.r 2 = false ∧ x.r 3 = false ∧ Later T x.r 4
def S2 (T : Tape → Prop) (x : Cfg Role) : Prop :=
  x.st = .a ∧ x.r 0 = true ∧ x.r 1 = true ∧ x.r 2 = true ∧ x.r 3 = false ∧ x.r 4 = false ∧ Later T x.r 5
def S3 (T : Tape → Prop) (x : Cfg Role) : Prop := x.st = .a ∧ x.r 0 = true ∧ x.r 1 = false ∧ x.r 2 = false ∧ Later T x.r 3
/-- `c` runs into `0 0` with a 1 behind: here the core stops. -/
def Stop (T : Tape → Prop) (x : Cfg Role) : Prop := x.st = .c ∧ x.r 0 = false ∧ x.r 1 = false ∧ Later T x.r 2

theorem occ_blank {P : Tape → Prop} (o : Occ P blank) (h : ¬ P blank) : False := by
  have : ∀ r, Occ P r → r = blank → False := by
    intro r o
    induction o with
    | here p => intro e; subst e; exact h p
    | there _ ih => intro e; subst e; exact ih rfl
  exact this _ o rfl

/-- What holds as long as there was no S3, no S2, no S1. -/
def I3 (T : Tape → Prop) (x : Cfg Role) : Prop :=
  ¬ Occ (P3 T) (tail x.r) ∧ (x.st = .b → ¬ P3 T x.r) ∧ ¬ Stop T x
def I2 (T : Tape → Prop) (x : Cfg Role) : Prop :=
  ¬ Occ (P2 T) (tail x.r) ∧ (x.st = .b ∨ x.st = .c → ¬ P2 T x.r) ∧
  (x.st = .c → ¬ (x.r 0 = true ∧ x.r 1 = true ∧ x.r 2 = false ∧ x.r 3 = false ∧ Later T x.r 4)) ∧ ¬ S3 T x
def I1 (T : Tape → Prop) (x : Cfg Role) : Prop :=
  ¬ Occ (P1 T) (tail x.r) ∧ ¬ S2 T x ∧
  (x.st = .a → ¬ (x.l 0 = true ∧ x.r 0 = true ∧ x.r 1 = false ∧ Later T x.r 2)) ∧
  (x.st = .f → ¬ (x.r 1 = true ∧ x.r 2 = false ∧ x.r 3 = false ∧ Later T x.r 4) ∧
    ¬ (x.r 0 = true ∧ x.r 1 = false ∧ x.r 2 = false ∧ Later T x.r 3) ∧
    ¬ (x.r 1 = true ∧ x.r 2 = true ∧ x.r 3 = false ∧ x.r 4 = false ∧ Later T x.r 5))

/-- A configuration with no `0 0 .. 1` from the head on. -/
structure Good (x : Cfg Role) : Prop where
  r : ¬ Occ (fun r => r 0 = false ∧ r 1 = false ∧ Later One r 2) x.r
  a : x.st = .a → ¬ (x.l 0 = true ∧ x.r 0 = true ∧ x.r 1 = false ∧ Later One x.r 2)
  c : x.st = .c → x.l 0 = true

theorem occ_mono {P P' : Tape → Prop} (h : ∀ r, P r → Occ P' r) {r : Tape} (o : Occ P r) : Occ P' r := by
  induction o with
  | here p => exact h _ p
  | there _ ih => exact .there ih

theorem Good.all {x : Cfg Role} (g : Good x) (hT : ∀ r, T r → One r) : I3 T x ∧ I2 T x ∧ I1 T x := by
  obtain ⟨l, r, s⟩ := x
  obtain ⟨g', ga', _⟩ := g
  simp only at g' ga'
  have g : ¬ Occ (fun r => r 0 = false ∧ r 1 = false ∧ Later T r 2) r :=
    fun h => g' (occ_mono (fun r h => .here ⟨h.1, h.2.1, hT _ h.2.2⟩) h)
  have ga : s = .a → ¬ (l 0 = true ∧ r 0 = true ∧ r 1 = false ∧ Later T r 2) :=
    fun h k => ga' h ⟨k.1, k.2.1, k.2.2.1, hT _ k.2.2.2⟩
  have k0 : ¬ (r 0 = false ∧ r 1 = false ∧ Later T r 2) := fun h => g (.here h)
  have k1 : ¬ (r 1 = false ∧ r 2 = false ∧ Later T r 3) := fun h => g (.there (.here ⟨h.1, h.2.1, later_tail.2 h.2.2⟩))
  have k2 : ¬ (r 2 = false ∧ r 3 = false ∧ Later T r 4) := fun h =>
    g (.there (.there (.here ⟨h.1, h.2.1, later_tail.2 (later_tail.2 h.2.2)⟩)))
  have k3 : ¬ (r 3 = false ∧ r 4 = false ∧ Later T r 5) := fun h =>
    g (.there (.there (.there (.here ⟨h.1, h.2.1, later_tail.2 (later_tail.2 (later_tail.2 h.2.2))⟩))))
  have o3 : ¬ Occ (P3 T) r := fun h => g (occ_mono (fun r h => .there (.here ⟨h.2.1, h.2.2.1, later_tail.2 h.2.2.2⟩)) h)
  have m : ∀ r : Tape, (r 3 = false ∧ r 4 = false ∧ Later T r 5) →
      Occ (fun r => r 0 = false ∧ r 1 = false ∧ Later T r 2) r := fun r h =>
    .there (.there (.there (.here ⟨h.1, h.2.1, later_tail.2 (later_tail.2 (later_tail.2 h.2.2))⟩)))
  have o2 : ¬ Occ (P2 T) r := fun h => g (occ_mono (fun r h => m r h.2.2.2) h)
  have o1 : ¬ Occ (P1 T) r := fun h => g (occ_mono (fun r h => m r h.2.2.2) h)
  refine ⟨⟨fun h => o3 (.there h), fun _ h => o3 (.here h), fun h => k0 h.2⟩,
    ⟨fun h => o2 (.there h), fun _ h => o2 (.here h), fun _ h => k2 h.2.2, fun h => k1 h.2.2⟩,
    ⟨fun h => o1 (.there h), fun h => k3 h.2.2.2.2, ga, fun _ => ⟨fun h => k2 h.2, fun h => k1 h.2, fun h => k3 h.2.2⟩⟩⟩

theorem cons_one {v : Bool} {t : Tape} : cons v t 1 = t 0 := rfl
theorem cons_two {v : Bool} {t : Tape} : cons v t 2 = t 1 := rfl
theorem cons_three {v : Bool} {t : Tape} : cons v t 3 = t 2 := rfl
theorem cons_four {v : Bool} {t : Tape} : cons v t 4 = t 3 := rfl
theorem tail_at {t : Tape} {n : Nat} : tail t n = t (n + 1) := rfl

/-- Patterns that start right of the head stay so when the head moves right. -/
theorem occ_tail {P : Tape → Prop} {r : Tape} (h : ¬ Occ P r) : ¬ Occ P (tail r) := fun o => h (.there o)
theorem occ_at {P : Tape → Prop} {r : Tape} (h : ¬ Occ P r) : ¬ P r := fun o => h (.here o)
theorem occ_new {P : Tape → Prop} {u v : Bool} {r : Tape} (h : ¬ Occ P r) (n : ¬ P (cons v r)) :
    ¬ Occ P (tail (cons u (cons v r))) := by
  rw [tail_cons]; exact fun o => (occ_cons o).elim n h

macro "open_move" h:ident : tactic => `(tactic| (
  simp only [next] at $h:ident
  split at $h:ident <;> try (split at $h:ident) ) )

/-- The tactic for one move: every clause is a statement about at most five cells. -/
macro "cells" : tactic => `(tactic| (
  simp_all [S1, S2, S3, Stop, P1, P2, P3, later_tail, later_cons, cons_zero, cons_one, cons_two, cons_three, cons_four, tail_at]))

theorem step3 {x y : Cfg Role} (h : next x = some y) (i : I3 T x) (n : ¬ S3 T x) : I3 T y := by
  obtain ⟨l, r, s⟩ := x
  obtain ⟨o, ib, ic⟩ := i
  have o' := occ_at o
  have o2 := occ_tail o
  cases h0 : r 0 <;> cases s <;> simp only [next, h0] at h <;> try (cases h1 : r 1 <;> simp only [h1] at h)
  all_goals (try cases h)
  all_goals refine ⟨?_, ?_, ?_⟩
  all_goals first
    | exact o2
    | exact occ_new o (by cells)
    | cells

theorem step2 {x y : Cfg Role} (h : next x = some y) (i : I2 T x) (n : ¬ S2 T x) : I2 T y := by
  obtain ⟨l, r, s⟩ := x
  obtain ⟨o, ib, ic, ia⟩ := i
  have o' := occ_at o
  have o2 := occ_tail o
  cases h0 : r 0 <;> cases s <;> simp only [next, h0] at h <;> try (cases h1 : r 1 <;> simp only [h1] at h)
  all_goals (try cases h)
  all_goals refine ⟨?_, ?_, ?_, ?_⟩
  all_goals first
    | exact o2
    | exact occ_new o (by cells)
    | cells

theorem step1 {x y : Cfg Role} (h : next x = some y) (j : I2 T x) (i : I1 T x) (n : ¬ S1 T x) : I1 T y := by
  obtain ⟨l, r, s⟩ := x
  obtain ⟨_, jb, _, _⟩ := j
  obtain ⟨o, ib, ic, ia⟩ := i
  have o' := occ_at o
  have o2 := occ_tail o
  cases h0 : r 0 <;> cases s <;> simp only [next, h0] at h <;> try (cases h1 : r 1 <;> simp only [h1] at h)
  all_goals (try cases h)
  all_goals refine ⟨?_, ?_, ?_, ?_⟩
  all_goals first
    | exact o2
    | exact occ_new o (by cells)
    | cells

end Moves

/-! ## The whole run, with the far end -/

/-- What the machine does when `c` runs into the blank end of the tape: `L` is the tape to the left. -/
abbrev End := Tape → Cfg Role

/-- One move of the core, or the turn at the blank end. -/
def Move (E : End) (x y : Cfg Role) : Prop := next x = some y ∨ (x.st = .c ∧ x.r = blank ∧ y = E x.l)

/-- `s 0, s 1, …, s n` is a run. -/
def Path (E : End) (s : Nat → Cfg Role) (n : Nat) : Prop := ∀ i, i < n → Move E (s i) (s (i + 1))

/-- At the end the machine leaves no `0 0 .. 1`. -/
def GoodEnd (E : End) : Prop := ∀ L, L 0 = true → Good (E L)

theorem left_one {x y : Cfg Role} (h : next x = some y) : y.st = .c → y.l 0 = true := by
  obtain ⟨l, r, s⟩ := x
  cases h0 : r 0 <;> cases s <;> simp only [next, h0] at h <;> try (cases h1 : r 1 <;> simp only [h1] at h)
  all_goals (try cases h)
  all_goals simp [cons_zero]

variable {E : End} {s : Nat → Cfg Role} {n : Nat}

theorem path_left (hE : GoodEnd E) (h0 : Good (s 0)) (p : Path E s n) : ∀ i, i ≤ n → (s i).st = .c → (s i).l 0 = true := by
  intro i
  induction i with
  | zero => intro _; exact h0.c
  | succ i ih =>
    intro hi
    rcases p i (by omega) with h | ⟨h1, _, h3⟩
    · exact left_one h
    · rw [h3]; exact (hE _ (ih (by omega) h1)).c

/-- A property that every configuration `Good` leaves has, and that every move keeps as long as `S` does not occur. -/
theorem path_inv (hE : GoodEnd E) (h0 : Good (s 0)) (p : Path E s n) (I S : Cfg Role → Prop) (hg : ∀ x, Good x → I x)
    (hs : ∀ x y, next x = some y → I x → ¬ S x → I y) : ∀ i, i ≤ n → (∀ j, j < i → ¬ S (s j)) → I (s i) := by
  intro i
  induction i with
  | zero => intro _ _; exact hg _ h0
  | succ i ih =>
    intro hi hn
    rcases p i (by omega) with h | ⟨h1, _, h3⟩
    · exact hs _ _ h (ih (by omega) (fun j hj => hn j (by omega))) (hn i (by omega))
    · rw [h3]; exact hg _ (hE _ (path_left hE h0 p i (by omega) h1))

/-- **The four-stage chain.**  If the core stops with `R` behind the two 0s (`c> 0 0 R`), it came before to
`a> 1 0 0 R`, before that to `a> 1 1 1 0 0 R`, and before that to `c> 0 1 0 0 R`, with the same tape `R` behind. -/
theorem chain (hE : GoodEnd E) (h0 : Good (s 0)) (p : Path E s n) {T : Tape → Prop} (hT : ∀ r, T r → One r)
    (h : Stop T (s n)) : ∃ i j k, i < j ∧ j < k ∧ k < n ∧ S1 T (s i) ∧ S2 T (s j) ∧ S3 T (s k) := by
  have a3 : ∃ k, k < n ∧ S3 T (s k) := by
    apply Classical.byContradiction; intro hn
    exact (path_inv hE h0 p (I3 T) (S3 T) (fun x g => (g.all hT).1) (fun _ _ => step3) n (Nat.le_refl _)
      (fun j hj hs => hn ⟨j, hj, hs⟩)).2.2 h
  obtain ⟨k, hk, hk3⟩ := a3
  have a2 : ∃ j, j < k ∧ S2 T (s j) := by
    apply Classical.byContradiction; intro hn
    exact (path_inv hE h0 p (I2 T) (S2 T) (fun x g => (g.all hT).2.1) (fun _ _ => step2) k (by omega)
      (fun j hj hs => hn ⟨j, hj, hs⟩)).2.2.2 hk3
  obtain ⟨j, hj, hj2⟩ := a2
  have a1 : ∃ i, i < j ∧ S1 T (s i) := by
    apply Classical.byContradiction; intro hn
    have nn : ∀ i, i < j → ¬ S1 T (s i) := fun i hi hs => hn ⟨i, hi, hs⟩
    have := path_inv hE h0 p (fun x => I2 T x ∧ I1 T x) (S1 T) (fun x g => (g.all hT).2)
      (fun x y h i n => ⟨step2 h i.1 i.2.2.1, step1 h i.1 i.2 n⟩) j (by omega) nn
    exact this.2.2.1 hj2
  obtain ⟨i, hi, hi1⟩ := a1
  exact ⟨i, j, k, hi, hj, hk, hi1, hj2, hk3⟩

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

/-- The table `δ` turns at the blank end as `E` says. -/
def HasEnd (e : Role → Q) (f2 : Q) (E : End) : Prop :=
  ∀ L : Tape, ∃ n d, 0 < n ∧ steps δ n ⟨L, blank, e .c⟩ = some d ∧ Rel e f2 (E L) d

theorem eq_blank {r : Tape} (h0 : r 0 = false) (h1 : r 1 = false) (h : ¬ Later One r 2) : r = blank := by
  funext i
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | i + 2 =>
    cases hv : r (i + 2) with
    | false => rfl
    | true => exact absurd ⟨i, hv⟩ h

/-- From `d0` the machine follows a run of the core that starts at `x`, has the turn `E` at the blank end, and stops at
`c> 0 0 R` with a 1 in `R`; S1, S2 and S3 with the same tape `R` behind came before, in this order. -/
def GoesThrough (e : Role → Q) (f2 : Q) (E : End) (d0 : Cfg Q) (x : Cfg Role) : Prop :=
  ∃ s n R, s 0 = x ∧ Path E s n ∧ (∀ i, i ≤ n → ∃ m d', steps δ m d0 = some d' ∧ Rel e f2 (s i) d') ∧
    One R ∧ Stop (· = R) (s n) ∧
    ∃ i j k, i < j ∧ j < k ∧ k < n ∧ S1 (· = R) (s i) ∧ S2 (· = R) (s j) ∧ S3 (· = R) (s k)

/-- **A machine with the core that halts goes through the chain.** -/
theorem halts_chain {e : Role → Q} {f2 : Q} (H : IsCore δ e f2) (HE : HasEnd δ e f2 E) (hE : GoodEnd E) {x : Cfg Role}
    {d0 d : Cfg Q} {n0 : Nat} (hd : steps δ n0 d0 = some d) (hr : Rel e f2 x d) (h0 : Good x) (hh : Halts δ d0) :
    GoesThrough δ e f2 E d0 x := by
  apply Classical.byContradiction
  intro hn
  -- otherwise the run never ends
  have all : ∀ n, ∃ s, s 0 = x ∧ Path E s n ∧ ∀ i, i ≤ n → ∃ m d', i ≤ m ∧ steps δ m d0 = some d' ∧ Rel e f2 (s i) d' := by
    intro n
    induction n with
    | zero =>
      exact ⟨fun _ => x, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => ⟨n0, d, by omega, hd, hr⟩⟩
    | succ n ih =>
      obtain ⟨s, s0, p, hm⟩ := ih
      obtain ⟨m, d1, hm1, h1, r1⟩ := hm n (Nat.le_refl _)
      have go : ∃ y m' d2, Move E (s n) y ∧ 0 < m' ∧ steps δ m' d1 = some d2 ∧ Rel e f2 y d2 := by
        cases hx : next (s n) with
        | some y => obtain ⟨m', d2, a, b, c⟩ := follow1 δ H r1 hx; exact ⟨y, m', d2, Or.inl hx, a, b, c⟩
        | none =>
          obtain ⟨e1, e2, e3⟩ := next_none hx
          by_cases hl : Later One (s n).r 2
          · refine absurd ⟨s, n, drop 2 (s n).r, s0, p, ?_, hl, ⟨e1, e2, e3, rfl⟩, ?_⟩ hn
            · intro i hi; obtain ⟨m, d', _, b, c⟩ := hm i hi; exact ⟨m, d', b, c⟩
            · exact chain hE (s0 ▸ h0) p (fun r hr => hr ▸ hl) ⟨e1, e2, e3, rfl⟩
          · have eb := eq_blank e2 e3 hl
            obtain ⟨m', d2, a, b, c⟩ := HE (s n).l
            obtain ⟨dl, dr, ds⟩ := d1
            obtain ⟨g1, g2, g3⟩ := r1
            simp only at g1 g2 g3
            have hs : ds = e .c := by
              rcases g3 with g3 | ⟨g3, _⟩
              · rw [g3, e1]
              · rw [e1] at g3; cases g3
            rw [eb] at g2; subst g1; subst g2; subst hs
            exact ⟨_, m', d2, Or.inr ⟨e1, eb, rfl⟩, a, b, c⟩
      obtain ⟨y, m', d2, mv, hm', h2, r2⟩ := go
      refine ⟨fun i => if i ≤ n then s i else y, by simp [s0], ?_, ?_⟩
      · intro i hi
        by_cases hin : i < n
        · simp only [show i ≤ n by omega, show i + 1 ≤ n by omega, ite_true]; exact p i hin
        · have : i = n := by omega
          subst this
          simp only [Nat.le_refl, ite_true, show ¬ i + 1 ≤ i by omega, ite_false]; exact mv
      · intro i hi
        by_cases hin : i ≤ n
        · simp only [hin, ite_true]; exact hm i hin
        · simp only [hin, ite_false]
          exact ⟨m + m', d2, by omega, steps_seq δ h1 h2, r2⟩
  refine not_halts_of_forall δ (fun n => ?_) hh
  obtain ⟨s, _, _, hm⟩ := all n
  obtain ⟨m, d', hm, h1, _⟩ := hm n (Nat.le_refl _)
  have : m = n + (m - n) := by omega
  rw [this] at h1
  exact steps_le δ h1

end Core
