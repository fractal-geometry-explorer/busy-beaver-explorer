import Nest
import Ladder

/-! # The three holdouts with this table never halt if the rules never run out

`Nest.lean` turns the table of 1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB--- into rules on lists of numbers.  Here:

* `not_halts_blank_rules`, `not_halts_sister1_rules`, `not_halts_sister2_rules`: each of the three holdouts with this table never
  halts if the rules always have an answer from its first stage on.  No ladder of prefixes has to be assumed (compare `Ladder` in
  `Ladder.lean`): inside the rules no visit to a prefix halts.
* `loop`: in a prefix, nine 1s of the block that the head is in become twelve 1s of the block behind it, for one triple.
  `block_nine`, `block_three`, `block_six`: what a first block divisible by 3 becomes, by its remainder mod 9, for all lengths.  This is
  the map `M -> 4M/3 + const` of the main block, one level down.

`native_decide` only in the two starts taken from `Ladder.lean`. -/

namespace H65352

open TM

theorem rules_add {n k : Nat} {a b c : Sk} (h : rules n a = some b) (h' : rules k b = some c) :
    rules (n + k) a = some c := by
  induction n generalizing a with
  | zero => cases h; rwa [Nat.zero_add]
  | succ n ih =>
    rw [show n + 1 + k = n + k + 1 by omega]
    simp only [rules, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨d, hd, h⟩ := h
    exact ⟨d, hd, ih h⟩

/-! ## Inside a block -/

/-- A trip with the 1s divisible by 3. -/
theorem rule_zero {j : J} {c : Nat} {p : J × Nat} (h : trip j c = some p) (ls : List (J × Nat)) (σ : Tl) (n a : Nat)
    (h3 : n % 3 = 0) (L : List Nat) :
    rule (.lv j c ls σ (n + 3) (a :: L)) = some (.lv p.1 p.2 ls σ n ((a + 4) :: L)) := by
  simp only [rule]
  rw [ite_eq_right (by omega), h, Option.map_some, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

/-- **The inner loop**: nine 1s become twelve 1s of the next block, for one triple. -/
theorem loop (u : Nat) : ∀ (c : Nat) (ls : List (J × Nat)) (σ : Tl) (r a : Nat) (_ : r % 3 = 0) (L : List Nat),
    rules (3 * u) (.lv .c (c + u) ls σ (9 * u + r) (a :: L)) = some (.lv .c c ls σ r ((a + 12 * u) :: L)) := by
  induction u with
  | zero => intro c ls σ r a _ L; rw [show 9 * 0 + r = r by omega]; rfl
  | succ u ih =>
    intro c ls σ r a hr L
    have h : rules 3 (.lv .c (c + (u + 1)) ls σ (9 * (u + 1) + r) (a :: L)) =
        some (.lv .c (c + u) ls σ (9 * u + r) ((a + 12) :: L)) := by
      rw [show 9 * (u + 1) + r = 9 * u + r + 3 + 3 + 3 by omega]
      simp only [rules]
      rw [rule_zero (p := (.a, c + u)) rfl _ _ _ _ (by omega), Option.bind_some,
        rule_zero (p := (.b, c + u)) rfl _ _ _ _ (by omega), Option.bind_some,
        rule_zero (p := (.c, c + u)) rfl _ _ _ _ (by omega)]
      rfl
    have h2 := rules_add h (ih c ls σ r (a + 12) hr L)
    rw [show 3 * (u + 1) = 3 + 3 * u by omega, h2, show a + 12 + 12 * u = a + 12 * (u + 1) by omega]

/-- A first block 9u becomes the blocks 2, 12u + a + 1, and the head leaves. -/
theorem block_nine (u c : Nat) (ls : List (J × Nat)) (σ : Tl) (a : Nat) (L : List Nat) :
    rules (3 * u + 1) (.lv .c (c + 1 + u) ls σ (9 * u) (a :: L)) =
      some (leave c 0 ls σ (2 :: (a + 12 * u + 1) :: L)) :=
  rules_add (loop u (c + 1) ls σ 0 a rfl L) rfl

/-- A first block 9u + 3 becomes the block 12u + a + 5, and the head leaves with two 1s. -/
theorem block_three (u c : Nat) (ls : List (J × Nat)) (σ : Tl) (a : Nat) (L : List Nat) :
    rules (3 * u + 2) (.lv .c (c + 1 + u) ls σ (9 * u + 3) (a :: L)) =
      some (leave c 2 ls σ ((a + 12 * u + 5) :: L)) :=
  rules_add (loop u (c + 1) ls σ 3 a rfl L) rfl

/-- A first block 9u + 6 becomes 12u + a + 12, and the head stays in it, whatever its remainder. -/
theorem block_six (u c : Nat) (ls : List (J × Nat)) (σ : Tl) (a : Nat) (L : List Nat) :
    rules (3 * u + 3) (.lv .c (c + 2 + u) ls σ (9 * u + 6) (a :: L)) =
      some (.lv .b c ls σ (a + 12 * u + 12) L) :=
  rules_add (loop u (c + 2) ls σ 6 a rfl L) rfl

/-! ## The three holdouts -/

theorem not_halts_rules {q : St} {n M : Nat} {L : List Nat}
    (hs : steps n (blankCfg q) = some (stage (w L) M true)) (h : ∀ n, rules n (.mn .s3 M L) ≠ none) :
    ¬ TM.Halts trans (blankCfg q) := not_halts_back hs (not_halts_of_rules _ h)

theorem pre_w : ∀ L : List Nat, pre L = w L := by
  intro L
  induction L with
  | nil => rfl
  | cons a L ih => simp only [pre, w, ih]

/-- **If the rules never run out from the prefix 1 and the main block 27 on, the machine never halts from blank tape.** -/
theorem not_halts_blank_rules (h : ∀ n, rules n (.mn .s3 27 [1]) ≠ none) : ¬ HaltsFromBlank :=
  not_halts_rules (q := .A) (by have := blank_start; rwa [pre_w] at this) h

/-- The same for 1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---: prefix 1, main block 167. -/
theorem not_halts_sister2_rules (h : ∀ n, rules n (.mn .s3 167 [1]) ≠ none) : ¬ TM.Halts sis2 (blankCfg .A) :=
  not_halts_map ren ren_step (not_halts_rules (q := .D) (by have := sister2_start; rwa [pre_w] at this) h)

/-- The same for 1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---: no prefix, main block 1034. -/
theorem not_halts_sister1_rules (h : ∀ n, rules n (.mn .s3 1034 []) ≠ none) : ¬ TM.Halts sis1 (blankCfg .A) := by
  refine not_halts_map mir mir_step ?_
  have e : mir (blankCfg .A) = blankCfg .C := by
    show (⟨tail blank, cons false blank, .C⟩ : Config) = _
    rw [cons_false_blank]; rfl
  rw [e]
  exact not_halts_rules (by have := sister1_start; rwa [pre_w] at this) h

end H65352
