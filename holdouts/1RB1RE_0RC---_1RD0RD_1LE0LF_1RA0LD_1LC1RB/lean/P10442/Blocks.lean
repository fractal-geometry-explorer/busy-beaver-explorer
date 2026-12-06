-- Copied by holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/py/port_siblings.py from
-- holdouts/1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/lean/Blocks.lean, imports renamed; do not edit by hand.
import P10442.EPhase

namespace H10442

open TM

/-! ## Tape normal form -/

theorem rep_tf_t (n : Nat) (s : Tape) : rep n [true, false] (cons true s) = cons true (rep n [false, true] s) :=
  (rep_rotate n [true] [false, true] [true, false] rfl s).symm
theorem rep_ft_f (n : Nat) (s : Tape) : rep n [false, true] (cons false s) = cons false (rep n [true, false] s) :=
  (rep_rotate n [false] [true, false] [false, true] rfl s).symm
theorem rep_t_t (n : Nat) (s : Tape) : rep n [true] (cons true s) = cons true (rep n [true] s) :=
  (rep_rotate n [true] [true] [true] rfl s).symm
theorem rep_f_f (n : Nat) (s : Tape) : rep n [false] (cons false s) = cons false (rep n [false] s) :=
  (rep_rotate n [false] [false] [false] rfl s).symm
theorem rep_rep (a b : Nat) (w : List Bool) (s : Tape) : rep a w (rep b w s) = rep (a + b) w s :=
  (rep_add a b w s).symm
theorem rep_double (n : Nat) (u : List Bool) (s : Tape) : rep n (u ++ u) s = rep (2 * n) u s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, rep_succ, rep_succ, rep_succ, ih, ← app_app]
theorem rep_ftft (n : Nat) (s : Tape) : rep n [false, true, false, true] s = rep (2 * n) [false, true] s :=
  rep_double n [false, true] s
theorem rep_tt (n : Nat) (s : Tape) : rep n [true, true] s = rep (2 * n) [true] s := rep_double n [true] s
theorem rep_ff (n : Nat) (s : Tape) : rep n [false, false] s = rep (2 * n) [false] s := rep_double n [false] s
theorem rep_f_blank (n : Nat) : rep n [false] blank = blank := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih]; exact cons_false_blank

/-! ## Blocks -/

/-- A block of the word left of the head: `O` is a single `1`, `P n` is `(01)^n`, `Z n` is `0^n`. -/
inductive Blk where
  | O
  | P (n : Nat)
  | Z (n : Nat)

/-- The tape of a word, nearest block first (so the list is the word read from right to left). -/
def dec : List Blk → Tape
  | [] => blank
  | .O :: w => cons true (dec w)
  | .P n :: w => rep n [true, false] (dec w)
  | .Z n :: w => rep n [false] (dec w)

/-- A round start  `0^inf W 1 B> 1 (01)^q 1^r 0^inf`, with `L` the tape of `W`. -/
def rs (L : Tape) (q r : Nat) : Config := ⟨cons true L, cons true (rep q [false, true] (rep r [true] blank)), .B⟩

/-- `c` reaches `c'` in a positive number of steps. -/
def Reaches (c c' : Config) : Prop := ∃ n, 0 < n ∧ steps n c = some c'


/-- A round start of the block system: the word `w` (nearest block first) and the counts `q`, `r`. -/
structure BC where
  w : List Blk
  q : Nat
  r : Nat

/-- The machine configuration of a block configuration:  `0^inf W 1 B> 1 (01)^q 1^r 0^inf`. -/
def enc (c : BC) : Config := rs (dec c.w) c.q c.r

/-- The block rules (README, "The whole run as block rules"; `py/handsim.py`).  Words are nearest block first, so
`.P 1 :: .Z (a + 8) :: w` is the word `W 0^(a+8) 01` of the README.  Each rule is one of the theorems of
`Rules.lean` / `EPhase.lean`, named alike; `q = 2x` / `2x+1` selects the even and odd variants. -/
inductive Move : BC → BC → Prop
  | x_round (a q r : Nat) (w : List Blk) : Move ⟨.P (a + 2) :: w, q, r + 2⟩ ⟨.P a :: w, q + 3, r⟩
  | x_restart (a q : Nat) (w : List Blk) : Move ⟨.P (a + 1) :: w, q, 0⟩ ⟨.P a :: w, 1, 2 * q + 2⟩
  | z_round (a q r : Nat) (w : List Blk) : Move ⟨.Z (a + 3) :: w, q, r + 2⟩ ⟨.Z (a + 1) :: w, q + 2, r⟩
  | z_round2 (q r : Nat) (w : List Blk) (L : Tape) (h : dec w = cons true L) : Move ⟨.Z 2 :: w, q, r + 2⟩ ⟨w, q + 2, r⟩
  | b_round (q r : Nat) : Move ⟨[], q, r + 2⟩ ⟨[], q + 2, r⟩
  | z_restart (a q : Nat) (w : List Blk) : Move ⟨.Z (a + 5) :: w, q, 0⟩ ⟨.Z a :: w, 1, 2 * q + 5⟩
  | b_restart (q : Nat) : Move ⟨[], q, 0⟩ ⟨[], 1, 2 * q + 5⟩
  | end_restart (q : Nat) : Move ⟨[.O], q, 0⟩ ⟨[], 1, 2 * q + 2⟩
  | plant (q : Nat) (w : List Blk) : Move ⟨w, q, 1⟩ ⟨.P q :: .O :: w, 1, 0⟩
  | spawn_zp_even (a x r : Nat) (w : List Blk) :
      Move ⟨.P 1 :: .Z (a + 8) :: w, 2 * x, r + 3⟩ ⟨.Z 1 :: .P (2 * x + 4) :: .Z a :: w, 1, r + 2⟩
  | spawn_zp_odd (a x r : Nat) (w : List Blk) :
      Move ⟨.P 1 :: .Z (a + 8) :: w, 2 * x + 1, r + 3⟩ ⟨.Z (r + 2) :: .P (2 * x + 6) :: .Z a :: w, 1, 0⟩
  | spawn_p_odd (a x r : Nat) (w : List Blk) :
      Move ⟨.O :: .P (a + 1) :: w, 2 * x + 1, r + 3⟩ ⟨.Z 1 :: .P (2 * x + 1) :: .O :: .P a :: w, 1, r + 2⟩
  | spawn_p_even (a x r : Nat) (w : List Blk) :
      Move ⟨.O :: .P (a + 1) :: w, 2 * x, r + 3⟩ ⟨.Z (r + 2) :: .P (2 * x + 1) :: .O :: .P a :: w, 1, 0⟩
  | spawn_end_odd (x r : Nat) : Move ⟨[.O], 2 * x + 1, r + 3⟩ ⟨[.Z (r + 2), .P (2 * x + 5), .O], 1, 0⟩
  | spawn_end_even (x r : Nat) : Move ⟨[.O], 2 * x, r + 2⟩ ⟨[.Z 1, .P (2 * x + 3), .O], 1, r + 1⟩
  | merge_zpz (b c q r : Nat) (w : List Blk) : Move ⟨.Z 1 :: .P b :: .Z (c + 1) :: w, q, r + 2⟩ ⟨.Z c :: w, b + q + 2, r⟩
  | merge_ppz (b c q r : Nat) (w : List Blk) :
      Move ⟨.Z 1 :: .P b :: .O :: .P (c + 2) :: w, q, r + 2⟩ ⟨.P c :: w, b + q + 4, r⟩
  | merge_end_pz (b q r : Nat) : Move ⟨[.Z 1, .P b, .O], q, r + 2⟩ ⟨[], b + q + 3, r⟩
  | merge_zp1 (b c q r : Nat) (w : List Blk) :
      Move ⟨.P 1 :: .O :: .P b :: .Z (c + 1) :: w, q, r + 2⟩ ⟨.Z c :: w, b + q + 3, r⟩
  | merge_pp1 (b c q r : Nat) (w : List Blk) :
      Move ⟨.P 1 :: .O :: .P b :: .O :: .P (c + 2) :: w, q, r + 2⟩ ⟨.P c :: w, b + q + 5, r⟩
  | merge_end_pp1 (b q r : Nat) : Move ⟨[.P 1, .O, .P b, .O], q, r + 2⟩ ⟨[], b + q + 4, r⟩
  | merge_end_p1 (q r : Nat) : Move ⟨[.P 1, .O], q, r + 2⟩ ⟨[], q + 3, r⟩

/-- Every block rule is a run of the machine of positive length. -/
theorem Move.reaches {c d : BC} (h : Move c d) : Reaches (enc c) (enc d) := by
  cases h with
  | x_round a q r w => exact ⟨6 * q + 18, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.x_round a q (dec w) (rep r [true] blank)⟩
  | x_restart a q w => exact ⟨4 * q + 12, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.x_restart a q (dec w)⟩
  | z_round a q r w => exact ⟨6 * q + 10, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.z_round q (rep a [false] (dec w)) (rep r [true] blank)⟩
  | z_round2 q r w L h =>
    subst_vars
    exact ⟨6 * q + 10, by omega, by simpa only [h, enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.z_round2 q L (rep r [true] blank)⟩
  | b_round q r => exact ⟨6 * q + 10, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.b_round q (rep r [true] blank)⟩
  | z_restart a q w => exact ⟨4 * q + 11, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.z_restart q (rep a [false] (dec w))⟩
  | b_restart q => exact ⟨4 * q + 11, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.b_restart q⟩
  | end_restart q => exact ⟨4 * q + 12, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.end_restart q⟩
  | plant q w => exact ⟨2 * q + 9, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.plant q (dec w)⟩
  | merge_zpz b c q r w => exact ⟨4 * b + 6 * q + 10, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.merge_zpz b q (rep c [false] (dec w)) (rep r [true] blank)⟩
  | merge_ppz b c q r w => exact ⟨4 * b + 6 * q + 22, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.merge_ppz b q (rep c [true, false] (dec w)) (rep r [true] blank)⟩
  | merge_end_pz b q r => exact ⟨4 * b + 6 * q + 14, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.merge_end_pz b q (rep r [true] blank)⟩
  | merge_zp1 b c q r w => exact ⟨4 * b + 6 * q + 18, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.merge_zp1 b q (rep c [false] (dec w)) (rep r [true] blank)⟩
  | merge_pp1 b c q r w => exact ⟨4 * b + 6 * q + 30, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.merge_pp1 b q (rep c [true, false] (dec w)) (rep r [true] blank)⟩
  | merge_end_pp1 b q r => exact ⟨4 * b + 6 * q + 22, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.merge_end_pp1 b q (rep r [true] blank)⟩
  | merge_end_p1 q r => exact ⟨6 * q + 18, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.merge_end_p1 q (rep r [true] blank)⟩
  | spawn_zp_even a x r w =>
    obtain ⟨y, rfl | rfl⟩ : ∃ y, r = 2 * y + 1 ∨ r = 2 * y := ⟨r / 2, by omega⟩
    · exact ⟨26 * x + 51, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.spawn_zp_even x y (rep a [false] (dec w))⟩
    · exact ⟨26 * x + 51, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.spawn_zp_even_ro x y (rep a [false] (dec w))⟩
  | spawn_zp_odd a x r w =>
    obtain ⟨y, rfl | rfl⟩ : ∃ y, r = 2 * y + 1 ∨ r = 2 * y := ⟨r / 2, by omega⟩
    · exact ⟨26 * x + 6 * y + 77, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.spawn_zp_odd x y (rep a [false] (dec w))⟩
    · exact ⟨26 * x + 6 * y + 74, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.spawn_zp_odd_ro x y (rep a [false] (dec w))⟩
  | spawn_p_odd a x r w =>
    obtain ⟨y, rfl | rfl⟩ : ∃ y, r = 2 * y + 1 ∨ r = 2 * y := ⟨r / 2, by omega⟩
    · exact ⟨26 * x + 37, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.spawn_p_odd x y (rep a [true, false] (dec w))⟩
    · exact ⟨26 * x + 37, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.spawn_p_odd_ro x y (rep a [true, false] (dec w))⟩
  | spawn_p_even a x r w =>
    obtain ⟨y, rfl | rfl⟩ : ∃ y, r = 2 * y + 1 ∨ r = 2 * y := ⟨r / 2, by omega⟩
    · exact ⟨26 * x + 6 * y + 37, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.spawn_p_even x y (rep a [true, false] (dec w))⟩
    · exact ⟨26 * x + 6 * y + 34, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.spawn_p_even_ro x y (rep a [true, false] (dec w))⟩
  | spawn_end_odd x r =>
    obtain ⟨y, rfl | rfl⟩ : ∃ y, r = 2 * y + 1 ∨ r = 2 * y := ⟨r / 2, by omega⟩
    · exact ⟨26 * x + 6 * y + 77, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.spawn_end_odd x y⟩
    · exact ⟨26 * x + 6 * y + 74, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.spawn_end_odd_ro x y⟩
  | spawn_end_even x r =>
    obtain ⟨y, rfl | rfl | rfl⟩ : ∃ y, r = 2 * y + 2 ∨ r = 2 * y + 1 ∨ r = 0 := ⟨(r - 1) / 2, by omega⟩
    · exact ⟨26 * x + 51, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.spawn_end_even x y⟩
    · exact ⟨26 * x + 51, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.spawn_end_even_ro x y⟩
    · exact ⟨26 * x + 51, by omega, by simpa only [enc, rs, dec, rep_succ, rep_zero, app_cons, app_nil, rep_tf_t, rep_ft_f, rep_t_t, rep_f_f, rep_rep, rep_ftft, rep_tt, rep_ff, rep_f_blank] using H10442.spawn_end_even2 x⟩

/-! ## Runs of block rules -/

/-- A block step: one rule, then any rewriting of the word that leaves its tape unchanged (as `norm` of
`py/handsim.py` does: neighbouring blocks of one kind merged, empty blocks dropped, `0^k 1` read as `0^(k-1) 01`). -/
def BStep (c d : BC) : Prop := ∃ d', Move c d' ∧ enc d = enc d'

theorem BStep.reaches {c d : BC} (h : BStep c d) : Reaches (enc c) (enc d) := by
  obtain ⟨d', hm, he⟩ := h
  rw [he]
  exact hm.reaches

/-- The fatal round starts: no ones left, and exactly two zeros before a 1 (the word ends in `1 0 0` or `01 0 0`). -/
def Fatal (c : BC) : Prop := ∃ w L, c.w = .Z 2 :: w ∧ dec w = cons true L ∧ c.r = 0

/-- A fatal round start halts (`fatal`: 4q+8 steps to D reading 1). -/
theorem Fatal.halts {c : BC} (h : Fatal c) : Halts trans (enc c) := by
  obtain ⟨w, L, hw, hL, hr⟩ := h
  obtain ⟨cw, q, cr⟩ := c
  simp only at hw hr
  subst hw hr
  refine ⟨4 * q + 8, ⟨L, cons true (cons true (cons true (cons true (cons true (cons true
    (rep q [true, true] (cons true blank))))))), .D⟩, ?_, rfl⟩
  simpa only [enc, rs, dec, hL, rep_succ, rep_zero, app_cons, app_nil] using fatal q L

/-- Block steps from a round start `b 0` reached from `c₀`: after `k` of them the machine has run at least `k` more
steps. -/
theorem chain_steps {c₀ : Config} {m₀ : Nat} (f : Nat → BC) (h0 : steps m₀ c₀ = some (enc (f 0))) :
    ∀ k, (∀ n, n < k → BStep (f n) (f (n + 1))) → ∃ m, m₀ + k ≤ m ∧ steps m c₀ = some (enc (f k)) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨m₀, by omega, h0⟩
  | succ k ih =>
    intro h
    obtain ⟨m, hm, hs⟩ := ih (fun n hn => h n (by omega))
    obtain ⟨n, hn, hr⟩ := (h k (by omega)).reaches
    exact ⟨m + n, by omega, steps_seq trans hs hr⟩

/-- **No halt along an infinite run of block rules.** -/
theorem not_halts_of_chain {c₀ : Config} {m₀ : Nat} (f : Nat → BC) (h0 : steps m₀ c₀ = some (enc (f 0)))
    (h : ∀ n, BStep (f n) (f (n + 1))) : ¬ Halts trans c₀ := by
  apply not_halts_of_forall trans
  apply forall_of_unbounded trans (fun m => ∃ c', steps m c₀ = some c')
  · intro n
    obtain ⟨m, hm, hs⟩ := chain_steps f h0 n (fun i _ => h i)
    exact ⟨m, by omega, _, hs⟩
  · exact fun _ hm => hm

/-- **A halt at the end of a finite run of block rules that reaches a fatal word.** -/
theorem halts_of_chain {c₀ : Config} {m₀ : Nat} (f : Nat → BC) (h0 : steps m₀ c₀ = some (enc (f 0))) (k : Nat)
    (h : ∀ n, n < k → BStep (f n) (f (n + 1))) (hk : Fatal (f k)) : Halts trans c₀ := by
  obtain ⟨m, _, hs⟩ := chain_steps f h0 k h
  obtain ⟨n, c', hn, hh⟩ := hk.halts
  exact ⟨m + n, c', steps_seq trans hs hn, hh⟩

/-! ## An exact statement: a halt happens only at a word no rule covers -/

/-- No rule applies to the round start `c`. -/
def Uncovered (c : BC) : Prop := ¬ ∃ d, Move c d

/-- The fatal words are among them. -/
theorem Fatal.uncovered {c : BC} (h : Fatal c) : Uncovered c := by
  obtain ⟨w, L, hw, _, hr⟩ := h
  obtain ⟨cw, q, cr⟩ := c
  simp only at hw hr
  subst hw hr
  rintro ⟨d, hm⟩
  cases hm

/-- A run that halts after `n` steps and passes through `e` after `j` steps: `j ≤ n`, and the rest halts from `e`. -/
theorem halts_rest {n j : Nat} {c e h : Config} (hn : steps n c = some h) (hh : step h = none)
    (hj : steps j c = some e) : j ≤ n ∧ steps (n - j) e = some h := by
  have hjn : j ≤ n := by
    apply Nat.le_of_not_lt
    intro hlt
    have e2 : n + ((j - n - 1) + 1) = j := by omega
    have hx := steps_halt trans hn hh (j - n - 1)
    rw [e2] at hx
    rw [show steps j c = none from hx] at hj
    cases hj
  refine ⟨hjn, ?_⟩
  have e3 : n = j + (n - j) := by omega
  rw [e3] at hn
  exact steps_add_split trans j (n - j) hj hn

/-- From a round start that halts, the block rules lead to a word no rule covers, from which it halts. -/
theorem chain_to_uncovered : ∀ (n : Nat) (c : BC) (h : Config), steps n (enc c) = some h → step h = none →
    ∃ (k : Nat) (f : Nat → BC), f 0 = c ∧ (∀ i, i < k → BStep (f i) (f (i + 1))) ∧ Uncovered (f k) ∧ Halts trans (enc (f k)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c h hn hh
    by_cases hc : ∃ d, Move c d
    · obtain ⟨d, hm⟩ := hc
      obtain ⟨j, hj0, hj⟩ := hm.reaches
      obtain ⟨hjn, hrest⟩ := halts_rest hn hh hj
      obtain ⟨k, f, hf0, hf, hu, hhalt⟩ := ih (n - j) (by omega) d h hrest hh
      refine ⟨k + 1, fun i => if i = 0 then c else f (i - 1), by simp, ?_, by simpa using hu, by simpa using hhalt⟩
      intro i hi
      cases i with
      | zero =>
        show BStep (if 0 = 0 then c else f (0 - 1)) (if 0 + 1 = 0 then c else f (0 + 1 - 1))
        simp only [↓reduceIte, Nat.add_sub_cancel, Nat.succ_ne_zero, hf0]
        exact ⟨d, hm, rfl⟩
      | succ i => simpa using hf i (by omega)
    · exact ⟨0, fun _ => c, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), hc, n, h, hn, hh⟩

/-- **The halting question, exactly.**  A run from `c₀` that reaches the round start `b` halts if and only if the
block rules from `b` reach a word that no rule covers and from which the machine halts.  (The fatal words
`W 0 0 | (q, 0)` are such words; whether others are reached is what `py/handsim.py` watches.) -/
theorem halts_iff_uncovered {c₀ : Config} {m₀ : Nat} {b : BC} (h0 : steps m₀ c₀ = some (enc b)) :
    Halts trans c₀ ↔ ∃ (k : Nat) (f : Nat → BC), f 0 = b ∧ (∀ i, i < k → BStep (f i) (f (i + 1))) ∧ Uncovered (f k) ∧
      Halts trans (enc (f k)) := by
  rw [halts_iff_of_steps' trans h0]
  constructor
  · rintro ⟨n, h, hn, hh⟩
    exact chain_to_uncovered n b h hn hh
  · rintro ⟨k, f, hf0, hf, _, hhalt⟩
    obtain ⟨m, _, hm⟩ := chain_steps (m₀ := 0) f (by rw [hf0]; rfl) k hf
    exact (halts_iff_of_steps' trans hm).mpr hhalt

/-! ## The run from blank tape -/

/-- The first round start from blank tape: `$ 1 (01)^3 1 B> 1 01`, word `1 P3`, (q, r) = (1, 0), at step 39. -/
def start : BC := ⟨[.P 3, .O], 1, 0⟩

theorem start_steps : steps 39 init = some (enc start) := rfl

/-- **This machine never halts if the block rules run forever from `start`** (one rule always applies, up to
rewriting the word). -/
theorem not_halts_of_blocks (f : Nat → BC) (h0 : f 0 = start) (h : ∀ n, BStep (f n) (f (n + 1))) :
    ¬ HaltsFromBlank :=
  not_halts_of_chain f (h0 ▸ start_steps) h

/-- **This machine halts if the block rules from `start` reach a fatal word** (`W 0 0 | (q, 0)`, W ending in 1). -/
theorem halts_of_blocks (f : Nat → BC) (h0 : f 0 = start) (k : Nat) (h : ∀ n, n < k → BStep (f n) (f (n + 1)))
    (hk : Fatal (f k)) : HaltsFromBlank :=
  halts_of_chain f (h0 ▸ start_steps) k h hk

/-- The same table from blank tape in state C (the holdout 1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB in a mirror):
round start `$ 1 (01)^7 1 B> 1 01` at step 126. -/
def startC : BC := ⟨[.P 7, .O], 1, 0⟩

set_option maxRecDepth 20000 in
theorem startC_steps : steps 126 (blankCfg .C) = some (enc startC) := rfl

/-- The same table from blank tape in state E (the holdout 1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE in a mirror):
round start `$ 1 (01)^5 1 B> 1 01` at step 76. -/
def startE : BC := ⟨[.P 5, .O], 1, 0⟩

set_option maxRecDepth 20000 in
theorem startE_steps : steps 76 (blankCfg .E) = some (enc startE) := rfl

/-- **This machine halts if and only if the block rules from `start` reach a word that no rule covers and from which
it halts.** -/
theorem halts_iff_blocks : HaltsFromBlank ↔ ∃ (k : Nat) (f : Nat → BC), f 0 = start ∧ (∀ i, i < k → BStep (f i) (f (i + 1))) ∧
    Uncovered (f k) ∧ Halts trans (enc (f k)) :=
  halts_iff_uncovered start_steps

end H10442
