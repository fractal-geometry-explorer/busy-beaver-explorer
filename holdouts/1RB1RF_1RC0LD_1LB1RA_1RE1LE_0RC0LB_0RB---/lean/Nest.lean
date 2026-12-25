import Stage
import NestPieces

/-! # The whole table 1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB--- as a stack of 4/3 counters

`Stage.lean` leaves the visits to the prefix as finite objects that have to be computed.  This file gives them for all prefixes
at once.  A prefix is a list of blocks: `w([])` is blank and `w(a :: L) = 1^a 0 w(L)`, read leftwards.  When the head goes into the
first block of a prefix, it treats this block as it treats the main block, with the triples `010` that it has just left of
the main block on its other side.  So right of the head stands a stack of levels (`rtl`): a junction of one of three forms (`J`), `c`
triples, then the junction of the next level, and at last the right end of the tape (`Tl`).

`rule` is the list of rules, and `rule_ok` proves every one of them for all lengths.  In a level with junction `j`, `c` triples, and
`1^n 0 w(L)` left of the head, every trip changes the junction, a, b, c, a, ..., and going from c to a uses a triple.  With `L = a :: L'`:

    n = 1 mod 3        n + 1
    n = 2 mod 3        the first block a is entered: a new level with (n + 1)/3 triples
    n = 0 mod 3, n > 0    n - 3, and a + 4: the 4/3 of this table
    n = 0, junction a     the level ends with `1 1 0 w(a + 1 :: L')`, and its triples become 1s of the level behind
    n = 0, junction c     the level ends with `0 w(2 :: a + 1 :: L')`, one more triple used
    n = 0, junction b     n = a + 4, L', one more triple used

The main block follows `idle_run`, `to_door` and `last_run` of `Stage.lean`.  The rules have no answer (`none`) only when a level has
no triple left where one is needed, or when the main block is short (below 4 or 12).

`not_halts_of_rules`: if the rules always have an answer, the machine never halts.  All proofs are by the kernel. -/

namespace H65352

open TM

/-! ## The tape -/

/-- The prefix with the blocks `L`, nearest first. -/
def w : List Nat → Tape
  | [] => blank
  | a :: L => ones a (cons false (w L))

/-- The first block; 0 for the empty prefix. -/
def hd : List Nat → Nat
  | [] => 0
  | a :: _ => a

/-- The other blocks. -/
def tl : List Nat → List Nat
  | [] => []
  | _ :: L => L

theorem w_hd (L : List Nat) : w L = ones (hd L) (cons false (w (tl L))) := by
  cases L with
  | nil => exact cons_false_blank.symm
  | cons a L => rfl

/-- The form of a junction. -/
inductive J where
  | a | b | c
  deriving DecidableEq, Repr

def jt : J → Tape → Tape
  | .a, T => cons true (cons true (cons false T))
  | .b, T => cons true (cons false T)
  | .c, T => cons false T

/-- `c` triples `010` in front of `T`. -/
abbrev tri (c : Nat) (T : Tape) : Tape := rep c [false, true, false] T

/-- The levels right of the head, innermost first, and the right end. -/
def rtl (σ : Tl) : List (J × Nat) → Tape
  | [] => rt (nxt σ)
  | (j, c) :: ls => jt j (tri c (rtl σ ls))

/-- `mn τ n L`: the main block `n`, right end `τ`.  `lv j c ls σ n L`: the head in a level with junction `j` and `c` triples, the levels
`ls` behind it, and `1^n 0 w(L)` left of the head; the right end was `σ` when the head left the main block. -/
inductive Sk where
  | mn (τ : Tl) (n : Nat) (L : List Nat)
  | lv (j : J) (c : Nat) (ls : List (J × Nat)) (σ : Tl) (n : Nat) (L : List Nat)

def Sk.cfg : Sk → Config
  | .mn τ n L => hub (w L) n τ
  | .lv j c ls σ n L => ⟨ones n (cons false (w L)), jt j (tri c (rtl σ ls)), .B⟩

/-! ## The rules -/

/-- What a trip does to junction and triples. -/
def trip : J → Nat → Option (J × Nat)
  | .a, c => some (.b, c)
  | .b, c => some (.c, c)
  | .c, c + 1 => some (.a, c)
  | .c, 0 => none

/-- The main block after a trip. -/
def nx (n : Nat) (τ : Tl) : Nat := (S n τ + 4 - 3 * phi (nxt τ)) / 4

/-- The head leaves a level with `c` triples and `r` 1s: they become 1s of the level behind. -/
def leave (c r : Nat) (ls : List (J × Nat)) (σ : Tl) (L : List Nat) : Sk :=
  match ls with
  | [] => .mn (nxt σ) (3 * c + r) L
  | (j, c') :: ls => .lv j c' ls σ (3 * c + r) L

/-- **The rules.** -/
def rule : Sk → Option Sk
  | .mn τ n L =>
    if n % 3 = 1 then if 4 ≤ n then some (.mn (nxt τ) (nx n τ) L) else none
    else if n % 3 = 2 then some (.lv .c (nx n τ / 3) [] τ (hd L) (tl L))
    else if 12 ≤ n then
      some (.mn (if lastK n τ % 2 = 1 then .s3 else .s0) (S n τ / 3 + 1 + hd L) (tl L)) else none
  | .lv j c ls σ n L =>
    if n = 0 then
      match j, c with
      | .a, c => some (leave c 2 ls σ ((hd L + 1) :: tl L))
      | .b, c + 1 => some (.lv .b c ls σ (hd L + 4) (tl L))
      | .c, c + 1 => some (leave c 0 ls σ (2 :: (hd L + 1) :: tl L))
      | _, 0 => none
    else (trip j c).map fun p =>
      if n % 3 = 1 then .lv p.1 p.2 ls σ (n + 1) L
      else if n % 3 = 2 then .lv .c (n / 3 + 1) (p :: ls) σ (hd L) (tl L)
      else .lv p.1 p.2 ls σ (n - 3) ((hd L + 4) :: tl L)

/-! ## The proofs -/

theorem ones_two (k : Nat) (X : Tape) : ones (3 * k + 2) X = cons true (cons true (rep k [true, true, true] X)) := by
  rw [ones_succ, ones_succ, ones_three]

theorem ones_one (k : Nat) (X : Tape) : ones (3 * k + 1) X = cons true (rep k [true, true, true] X) := by
  rw [ones_succ, ones_three]

/-- n = 2 mod 3: the head goes into the first block. -/
theorem trip_two {j : J} {c : Nat} {p : J × Nat} (h : trip j c = some p) (k : Nat) (X T : Tape) :
    Adv ⟨ones (3 * k + 2) (cons false X), jt j (tri c T), .B⟩ ⟨X, cons false (tri (k + 1) (jt p.1 (tri p.2 T))), .B⟩ := by
  rw [ones_two]
  cases j with
  | a => cases h; exact ⟨_, by omega, iw_a k X _⟩
  | b => cases h; exact ⟨_, by omega, iw_b k X _⟩
  | c =>
    cases c with
    | zero => cases h
    | succ c => cases h; exact ⟨_, by omega, iw_c k X _⟩

/-- n = 1 mod 3. -/
theorem trip_one {j : J} {c : Nat} {p : J × Nat} (h : trip j c = some p) (k : Nat) (X T : Tape) :
    Adv ⟨ones (3 * k + 1) (cons false X), jt j (tri c T), .B⟩
      ⟨ones (3 * k + 2) (cons false X), jt p.1 (tri p.2 T), .B⟩ := by
  rw [ones_two, ones_one]
  cases j with
  | a => cases h; exact ⟨_, by omega, ir_a k X _⟩
  | b => cases h; exact ⟨_, by omega, ir_b k X _⟩
  | c =>
    cases c with
    | zero => cases h
    | succ c => cases h; exact ⟨_, by omega, ir_c k X _⟩

/-- n = 0 mod 3: three 1s less, and four more on the first block. -/
theorem trip_zero {j : J} {c : Nat} {p : J × Nat} (h : trip j c = some p) (k : Nat) (X T : Tape) :
    Adv ⟨ones (3 * (k + 1)) (cons false X), jt j (tri c T), .B⟩
      ⟨ones (3 * k) (cons false (ones 4 X)), jt p.1 (tri p.2 T), .B⟩ := by
  rw [ones_three, ones_three]
  cases j with
  | a => cases h; exact ⟨_, by omega, iz_a k X _⟩
  | b => cases h; exact ⟨_, by omega, iz_b k X _⟩
  | c =>
    cases c with
    | zero => cases h
    | succ c => cases h; exact ⟨_, by omega, iz_c k X _⟩

/-- The way out of a level, over its triples. -/
theorem leave_ok (c r : Nat) (ls : List (J × Nat)) (σ : Tl) (L : List Nat) :
    Rch ⟨ones r (cons false (w L)), tri c (rtl σ ls), .B⟩ (leave c r ls σ L).cfg := by
  have h : Rch ⟨ones r (cons false (w L)), tri c (rtl σ ls), .B⟩
      ⟨ones (3 * c + r) (cons false (w L)), rtl σ ls, .B⟩ := by
    refine ⟨3 * c, (b_right c _ _).trans ?_⟩
    rw [← ones_three, ones_add]
  cases ls with
  | nil => simp only [leave, Sk.cfg]; rw [hub_nxt]; exact h
  | cons a ls => exact h

theorem w_four (L : List Nat) (n : Nat) : ones n (w L) = w ((hd L + n) :: tl L) := by
  rw [w_hd L, ← ones_add, Nat.add_comm n]; rfl

theorem nx_eq {n n' : Nat} {τ : Tl} (h : S n' (nxt τ) = S n τ + 4) : nx n τ = n' := by
  simp only [nx, ← h]; simp only [S]; omega

/-- **Every rule holds**, for all lengths. -/
theorem rule_ok {s s' : Sk} (h : rule s = some s') : Adv s.cfg s'.cfg := by
  cases s with
  | mn τ n L =>
    simp only [rule] at h
    split at h
    · rename_i h1
      split at h
      · rename_i h4
        cases h
        obtain ⟨n', hr, h2, hS⟩ := idle_run (w L) (τ := τ) h1 h4
        simp only [Sk.cfg, nx_eq hS]
        exact hr
      · cases h
    · split at h
      · rename_i h2
        cases h
        obtain ⟨k, hr, hS⟩ := to_door (w L) (τ := τ) h2
        simp only [Sk.cfg, nx_eq hS]
        rw [Nat.mul_div_cancel_left k (by omega : 0 < 3), ← w_hd]
        exact hr
      · split at h
        · rename_i h12
          cases h
          obtain ⟨m, e, t, he, ht, hm, hr⟩ := last_run (w L) (τ := τ) (by omega) h12
          refine ⟨t, ht, hr.trans ?_⟩
          have e1 : S n τ / 3 + 1 = m := by omega
          rw [e1, w_hd L, ← ones_add, he]
          by_cases hk : lastK n τ % 2 = 1 <;> simp [hk, Sk.cfg, hub]
        · cases h
  | lv j c ls σ n L =>
    simp only [rule] at h
    split at h
    · rename_i h0
      subst h0
      split at h
      · cases h
        have h1 : Adv ⟨cons false (w L), jt .a (tri c (rtl σ ls)), .B⟩
            ⟨ones 2 (cons false (ones 1 (w L))), tri c (rtl σ ls), .B⟩ := ⟨5, by omega, ie_a _ _⟩
        rw [w_four] at h1
        exact h1.rch (leave_ok _ _ _ _ _)
      · rename_i c
        cases h
        have h1 : Adv ⟨cons false (w L), jt .b (tri (c + 1) (rtl σ ls)), .B⟩
            ⟨ones 4 (w L), jt .b (tri c (rtl σ ls)), .B⟩ := ⟨7, by omega, ie_b _ _⟩
        rw [w_four] at h1
        exact h1
      · rename_i c
        cases h
        have h1 : Adv ⟨cons false (w L), jt .c (tri (c + 1) (rtl σ ls)), .B⟩
            ⟨ones 0 (cons false (ones 2 (cons false (ones 1 (w L))))), tri c (rtl σ ls), .B⟩ := ⟨8, by omega, ie_c _ _⟩
        rw [w_four] at h1
        exact h1.rch (leave_ok _ _ _ _ (2 :: (hd L + 1) :: tl L))
      · cases h
    · rename_i h0
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨p, hp, rfl⟩ := h
      split
      · rename_i h1
        obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
        exact trip_one hp k _ _
      · split
        · rename_i h2
          obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
          have h1 := trip_two hp k (w L) (rtl σ ls)
          rw [w_hd L] at h1
          simp only [Sk.cfg]
          rw [show (3 * k + 2) / 3 = k by omega]
          rw [w_hd L]
          exact h1
        · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * (k + 1) := ⟨n / 3 - 1, by omega⟩
          have h1 := trip_zero hp k (w L) (rtl σ ls)
          rw [w_four] at h1
          exact h1

/-! ## Many rules -/

/-- `n` rules. -/
def rules : Nat → Sk → Option Sk
  | 0, s => some s
  | n + 1, s => (rule s).bind (rules n)

theorem rules_ok {n : Nat} {s s' : Sk} (h : rules n s = some s') : ∃ u, n ≤ u ∧ steps u s.cfg = some s'.cfg := by
  induction n generalizing s with
  | zero => cases h; exact ⟨0, Nat.le_refl _, rfl⟩
  | succ n ih =>
    simp only [rules, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, h⟩ := h
    obtain ⟨u, hu, h1⟩ := rule_ok hd
    obtain ⟨v, hv, h2⟩ := ih h
    exact ⟨u + v, by omega, steps_seq trans h1 h2⟩

/-- **If the rules always have an answer, the machine never halts.** -/
theorem not_halts_of_rules (s : Sk) (h : ∀ n, rules n s ≠ none) : ¬ TM.Halts trans s.cfg := by
  refine not_halts_of_forall trans (forall_of_unbounded trans (fun k => ∃ c', steps k s.cfg = some c') ?_ (fun _ h => h))
  intro n
  cases hs : rules n s with
  | none => exact absurd hs (h n)
  | some s' =>
    obtain ⟨u, hu, hr⟩ := rules_ok hs
    exact ⟨u, hu, _, hr⟩

end H65352
