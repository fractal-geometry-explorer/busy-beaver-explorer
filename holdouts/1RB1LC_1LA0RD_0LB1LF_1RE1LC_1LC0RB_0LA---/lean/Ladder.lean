import Stage
import TM.Hybrid

/-! # The ladder of 1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---, and a condition under which it never halts

`Stage.lean` describes one stage for any word `X` right of the head.  A `Graph` is a list of words `X 0, X 1, ...` in which
every stage from one of them ends at another one: `nx i 1` for even `m`, `nx i 2` for odd `m`.  On (word, main block) a stage is
then the map `Graph.next`:

    m even:  i -> nx i 1,  m -> (3m + 2) / 2 + g i 1 - l i 1
    m odd:   i -> nx i 2,  m -> (3m + 1) / 2 + g i 2 - l i 2

`not_halts_of_safe`: if at every stage of the orbit the main block is long enough for the visits of the present word
(`Graph.Safe`), the machine never halts.  `not_halts_blank` is the same from blank tape; `not_halts_sister1` and
`not_halts_sister2` are the two other holdouts with this table.  `drop0` to `drop5` and `up0` to `up5` are the stages of the first
six words: the words 1, 1011, and 10 (111)^k 11011 for k = 2, 8, 119, 410, an odd `m` going to the next one and an even `m` back to
one of the first three.

What is not proved, and is an open question of the Mahler (3/2) type: that such a graph exists (no visit of any word halts)
and that the orbit is `Safe` (a run of odd `m` may be too long).  Both hold as far as `py/ladder32.py` has computed.  (`Rungs.lean` does without
the first one.)

Kernel only, except where `native_decide` is written. -/

namespace H65944

open TM TM.Sync TM.Hybrid

/-! ## A checker for the visits of a word -/

/-- `m` blocks as a list. -/
def blkL : Nat → List Bool
  | 0 => []
  | m + 1 => false :: false :: true :: blkL m

theorem app_blkL (m : Nat) (T : Tape) : app (blkL m) T = blk m T := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [blkL, app_cons, ih, blk, rep_succ, app_nil]

theorem app_zeros (n : Nat) : app (List.replicate n false) blank = blank := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, app_cons, ih, cons_false_blank]

/-- The word after `n` steps from `Y`, with `p` blank cells behind it and `c + 1` blocks before it: is it a conversion, the
blocks left, the new word. -/
def visitR (n p c : Nat) (Y : List Bool) : Option (Bool × Nat × List Bool) :=
  match wrun trans n ⟨blkL (c + 1), Y ++ List.replicate p false, .D⟩ with
  | .ok ⟨l, a :: r, .C⟩ =>
    let d := (l.length + 1) / 3
    if a :: l = blkL d then some (false, d, trim r)
    else if a :: l = true :: blkL d then some (true, d, trim r) else none
  | _ => none

theorem visitR_ok {n p c d : Nat} {Y Z : List Bool} {b : Bool} (h : visitR n p c Y = some (b, d, Z)) (T : Tape) :
    Rch (atY (blk (c + 1) T) (app Y blank)) (goL (if b then cons true (blk d T) else blk d T) (app Z blank)) := by
  simp only [visitR] at h
  split at h
  · rename_i l a r hr
    have h1 := wrun_ok trans n hr T blank
    simp only [emb, app_append, app_blkL, app_zeros, app_cons] at h1
    have key : ∀ L : Tape, app (a :: l) T = L →
        Rch (atY (blk (c + 1) T) (app Y blank)) (goL L (app (trim r) blank)) := by
      intro L hL
      refine ⟨n, h1.trans ?_⟩
      rw [app_trim, ← hL]; rfl
    split at h
    · rename_i h2
      cases h
      exact key _ (by rw [h2, app_blkL]; rfl)
    · split at h
      · rename_i h2
        cases h
        exact key _ (by rw [h2, app_cons, app_blkL]; rfl)
      · cases h
  · cases h

/-- All visits up to the next conversion: the word there, with `K`, `g`, `l`.  A row is (steps, blank cells, blocks). -/
def chain : List Bool → List (Nat × Nat × Nat) → Option (List Bool × Nat × Nat × Nat)
  | _, [] => none
  | Y, (n, p, c) :: rows =>
    match visitR n p c Y with
    | some (true, d, Z) => some (Z, max (c + 1) (3 + (c + 1) - d), d, c + 1)
    | some (false, d, Z) =>
      match chain (false :: Z) rows with
      | some (X, K, g, l) => some (X, max (c + 1) (K + (c + 1) - d), g + d, l + (c + 1))
      | none => none
    | none => none

theorem chain_climb : ∀ (rows : List (Nat × Nat × Nat)) (Y X : List Bool) (K g l : Nat),
    chain Y rows = some (X, K, g, l) → Climb (app Y blank) (app X blank) K g l := by
  intro rows
  induction rows with
  | nil => intro Y X K g l h; cases h
  | cons row rows ih =>
    obtain ⟨n, p, c⟩ := row
    intro Y X K g l h
    simp only [chain] at h
    split at h
    · rename_i d Z hv
      cases h
      exact .conv (fun T => visitR_ok hv T)
    · rename_i d Z hv
      split at h
      · rename_i X' K' g' l' hc
        cases h
        exact .visit (fun T => visitR_ok hv T) (ih _ _ _ _ _ hc)
      · cases h
    · cases h

/-- The word from which the visits of a stage start: a 0, the `j` 1s that are left, `X`. -/
def after (j : Nat) (X : List Bool) : Tape := cons false (ones j (app X blank))

theorem chain_ok {rows : List (Nat × Nat × Nat)} {j : Nat} {X Z : List Bool} {K g l : Nat}
    (h : chain (false :: (List.replicate j true ++ X)) rows = some (Z, K, g, l)) :
    Climb (after j X) (app Z blank) K g l := by
  have e : ∀ j, app (List.replicate j true ++ X) blank = ones j (app X blank) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ, List.cons_append, app_cons, ih]; rfl
  have := chain_climb _ _ _ _ _ _ h
  rwa [app_cons, e] at this

/-! ## The map on (word, main block) -/

/-- Words with the visits between them; the second argument is `j` = 1 (even `m`) or 2 (odd `m`). -/
structure Graph where
  X : Nat → List Bool
  nx : Nat → Nat → Nat
  K : Nat → Nat → Nat
  g : Nat → Nat → Nat
  l : Nat → Nat → Nat
  ok : ∀ i j, j = 1 ∨ j = 2 → Climb (after j (X i)) (app (X (nx i j)) blank) (K i j) (g i j) (l i j)

/-- How many 1s are left of the main block. -/
def lft (m : Nat) : Nat := if m % 2 = 0 then 1 else 2

/-- One stage, on (word, main block). -/
def Graph.next (Γ : Graph) (s : Nat × Nat) : Nat × Nat :=
  (Γ.nx s.1 (lft s.2), (3 * s.2 + 3 - lft s.2) / 2 + Γ.g s.1 (lft s.2) - Γ.l s.1 (lft s.2))

/-- The main block is long enough for the visits. -/
def Graph.Safe (Γ : Graph) (s : Nat × Nat) : Prop := 3 ≤ s.2 ∧ Γ.K s.1 (lft s.2) ≤ (3 * s.2 + 3 - lft s.2) / 2

/-- `n` stages. -/
def Graph.orbit (Γ : Graph) (s : Nat × Nat) : Nat → Nat × Nat
  | 0 => s
  | n + 1 => Γ.next (Γ.orbit s n)

/-- The configuration of a pair. -/
def Graph.cfg (Γ : Graph) (s : Nat × Nat) (t : Bool) : Config := Knee s.2 t (app (Γ.X s.1) blank)

/-- **A stage follows the map** whenever the main block is long enough. -/
theorem Graph.next_run (Γ : Graph) (s : Nat × Nat) (t : Bool) (h : Γ.Safe s) :
    ∃ (t' : Bool) (u : Nat), 0 < u ∧ steps u (Γ.cfg s t) = some (Γ.cfg (Γ.next s) t') := by
  obtain ⟨i, m⟩ := s
  obtain ⟨h3, hK⟩ := h
  have hj : lft m = 1 ∨ lft m = 2 := by simp only [lft]; split <;> simp
  have hn : 2 * ((3 * m + 3 - lft m) / 2) + lft m = 3 * m + 3 := by simp only [lft]; split <;> omega
  obtain ⟨m', t', u, hu, _, hm, hr⟩ := stage_run hj (Γ.ok i _ hj) t h3 hn hK
  refine ⟨t', u, hu, hr.trans ?_⟩
  simp only [cfg, next]
  rw [show m' = (3 * m + 3 - lft m) / 2 + Γ.g i (lft m) - Γ.l i (lft m) by omega]

/-- **If the main block is long enough at every stage of the orbit, the machine never halts.** -/
theorem not_halts_of_safe (Γ : Graph) (s : Nat × Nat) (t : Bool) (h : ∀ n, Γ.Safe (Γ.orbit s n)) :
    ¬ TM.Halts trans (Γ.cfg s t) := by
  have H : ∀ n, ∃ u t', n ≤ u ∧ steps u (Γ.cfg s t) = some (Γ.cfg (Γ.orbit s n) t') := by
    intro n
    induction n with
    | zero => exact ⟨0, t, Nat.le_refl _, rfl⟩
    | succ n ih =>
      obtain ⟨u, t1, hu, hr⟩ := ih
      obtain ⟨t2, v, hv, hr2⟩ := Γ.next_run (Γ.orbit s n) t1 (h n)
      exact ⟨u + v, t2, by omega, steps_seq trans hr hr2⟩
  refine not_halts_of_forall trans (forall_of_unbounded trans (fun k => ∃ c', steps k (Γ.cfg s t) = some c') ?_
    (fun _ h => h))
  intro n
  obtain ⟨u, t', hu, hr⟩ := H n
  exact ⟨u, hu, _, hr⟩

/-! ## The first words -/

/-- The words from the third on have the form `10 (111)^k 11011`. -/
def rungW (k : Nat) : List Bool := true :: false :: (List.replicate (3 * k) true ++ [true, true, false, true, true])

theorem drop0 : Climb (after 1 ([true])) (app ([true]) blank) 2 2 1 :=
  chain_ok (rows := [(5, 2, 0)])
    (by decide +kernel)

theorem up0 : Climb (after 2 ([true])) (app ([true, false, true, true]) blank) 2 3 2 :=
  chain_ok (rows := [(7, 0, 0), (13, 3, 0)])
    (by decide +kernel)

theorem drop1 : Climb (after 1 ([true, false, true, true])) (app ([true]) blank) 1 3 1 :=
  chain_ok (rows := [(8, 2, 0)])
    (by decide +kernel)

theorem up1 : Climb (after 2 ([true, false, true, true])) (app (rungW 2) blank) 3 3 3 :=
  chain_ok (rows := [(7, 0, 0), (27, 2, 0), (66, 3, 0)])
    (by decide +kernel)

theorem drop2 : Climb (after 1 (rungW 2)) (app ([true]) blank) 1 10 4 :=
  chain_ok (rows := [(13, 0, 0), (19, 0, 0), (25, 0, 0), (20, 2, 0)])
    (by decide +kernel)

theorem up2 : Climb (after 2 (rungW 2)) (app (rungW 8) blank) 6 3 6 :=
  chain_ok (rows := [(7, 0, 0), (103, 2, 0), (331, 3, 3)])
    (by decide +kernel)

theorem drop3 : Climb (after 1 (rungW 8)) (app ([true]) blank) 1 28 13 :=
  chain_ok (rows := [(13, 0, 0), (19, 0, 0), (25, 0, 0), (31, 0, 0), (37, 0, 0), (43, 0, 0), (49, 0, 0), (55, 0, 0), (61, 0, 0), (67, 0, 0), (73, 0, 0), (79, 0, 0), (47, 2, 0)])
    (by decide +kernel)

theorem up3 : Climb (after 2 (rungW 8)) (app (rungW 119) blank) 107 7 111 :=
  chain_ok (rows := [(7, 0, 0), (640, 2, 3), (1652, 2, 7), (3772, 2, 11), (8572, 2, 17), (19417, 2, 26), (44250, 3, 40)])
    (by native_decide)

theorem drop4 : Climb (after 1 (rungW 119)) (app (rungW 2) blank) 1 360 181 :=
  chain_ok (rows := [(13, 0, 0), (19, 0, 0), (25, 0, 0), (31, 0, 0), (37, 0, 0), (43, 0, 0), (49, 0, 0), (55, 0, 0), (61, 0, 0), (67, 0, 0), (73, 0, 0), (79, 0, 0), (85, 0, 0), (91, 0, 0), (97, 0, 0), (103, 0, 0), (109, 0, 0), (115, 0, 0), (121, 0, 0), (127, 0, 0), (133, 0, 0), (139, 0, 0), (145, 0, 0), (151, 0, 0), (157, 0, 0), (163, 0, 0), (169, 0, 0), (175, 0, 0), (181, 0, 0), (187, 0, 0), (193, 0, 0), (199, 0, 0), (205, 0, 0), (211, 0, 0), (217, 0, 0), (223, 0, 0), (229, 0, 0), (235, 0, 0), (241, 0, 0), (247, 0, 0), (253, 0, 0), (259, 0, 0), (265, 0, 0), (271, 0, 0), (277, 0, 0), (283, 0, 0), (289, 0, 0), (295, 0, 0), (301, 0, 0), (307, 0, 0), (313, 0, 0), (319, 0, 0), (325, 0, 0), (331, 0, 0), (337, 0, 0), (343, 0, 0), (349, 0, 0), (355, 0, 0), (361, 0, 0), (367, 0, 0), (373, 0, 0), (379, 0, 0), (385, 0, 0), (391, 0, 0), (397, 0, 0), (403, 0, 0), (409, 0, 0), (415, 0, 0), (421, 0, 0), (427, 0, 0), (433, 0, 0), (439, 0, 0), (445, 0, 0), (451, 0, 0), (457, 0, 0), (463, 0, 0), (469, 0, 0), (475, 0, 0), (481, 0, 0), (487, 0, 0), (493, 0, 0), (499, 0, 0), (505, 0, 0), (511, 0, 0), (517, 0, 0), (523, 0, 0), (529, 0, 0), (535, 0, 0), (541, 0, 0), (547, 0, 0), (553, 0, 0), (559, 0, 0), (565, 0, 0), (571, 0, 0), (577, 0, 0), (583, 0, 0), (589, 0, 0), (595, 0, 0), (601, 0, 0), (607, 0, 0), (613, 0, 0), (619, 0, 0), (625, 0, 0), (631, 0, 0), (637, 0, 0), (643, 0, 0), (649, 0, 0), (655, 0, 0), (661, 0, 0), (667, 0, 0), (673, 0, 0), (679, 0, 0), (685, 0, 0), (691, 0, 0), (697, 0, 0), (703, 0, 0), (709, 0, 0), (715, 0, 0), (721, 0, 0), (727, 0, 0), (733, 0, 0), (739, 0, 0), (745, 0, 0), (751, 0, 0), (757, 0, 0), (763, 0, 0), (769, 0, 0), (775, 0, 0), (781, 0, 0), (787, 0, 0), (793, 0, 0), (799, 0, 0), (805, 0, 0), (811, 0, 0), (817, 0, 0), (823, 0, 0), (829, 0, 0), (835, 0, 0), (841, 0, 0), (847, 0, 0), (853, 0, 0), (859, 0, 0), (865, 0, 0), (871, 0, 0), (877, 0, 0), (883, 0, 0), (889, 0, 0), (895, 0, 0), (901, 0, 0), (907, 0, 0), (913, 0, 0), (919, 0, 0), (925, 0, 0), (931, 0, 0), (937, 0, 0), (943, 0, 0), (949, 0, 0), (955, 0, 0), (961, 0, 0), (967, 0, 0), (973, 0, 0), (979, 0, 0), (985, 0, 0), (991, 0, 0), (997, 0, 0), (1003, 0, 0), (1009, 0, 0), (1015, 0, 0), (1021, 0, 0), (1027, 0, 0), (1033, 0, 0), (1039, 0, 0), (1045, 0, 0), (1051, 0, 0), (1057, 0, 0), (1063, 0, 0), (1069, 0, 0), (1075, 0, 0), (1081, 0, 0), (1101, 2, 0), (603, 3, 0)])
    (by native_decide)

theorem up4 : Climb (after 2 (rungW 119)) (app (rungW 410) blank) 289 4 290 :=
  chain_ok (rows := [(7, 0, 0), (99918, 5, 59), (222715, 2, 90), (510335, 3, 137)])
    (by native_decide)

theorem drop5 : Climb (after 1 (rungW 410)) (app ([true]) blank) 1 1234 616 :=
  chain_ok (rows := [(13, 0, 0), (19, 0, 0), (25, 0, 0), (31, 0, 0), (37, 0, 0), (43, 0, 0), (49, 0, 0), (55, 0, 0), (61, 0, 0), (67, 0, 0), (73, 0, 0), (79, 0, 0), (85, 0, 0), (91, 0, 0), (97, 0, 0), (103, 0, 0), (109, 0, 0), (115, 0, 0), (121, 0, 0), (127, 0, 0), (133, 0, 0), (139, 0, 0), (145, 0, 0), (151, 0, 0), (157, 0, 0), (163, 0, 0), (169, 0, 0), (175, 0, 0), (181, 0, 0), (187, 0, 0), (193, 0, 0), (199, 0, 0), (205, 0, 0), (211, 0, 0), (217, 0, 0), (223, 0, 0), (229, 0, 0), (235, 0, 0), (241, 0, 0), (247, 0, 0), (253, 0, 0), (259, 0, 0), (265, 0, 0), (271, 0, 0), (277, 0, 0), (283, 0, 0), (289, 0, 0), (295, 0, 0), (301, 0, 0), (307, 0, 0), (313, 0, 0), (319, 0, 0), (325, 0, 0), (331, 0, 0), (337, 0, 0), (343, 0, 0), (349, 0, 0), (355, 0, 0), (361, 0, 0), (367, 0, 0), (373, 0, 0), (379, 0, 0), (385, 0, 0), (391, 0, 0), (397, 0, 0), (403, 0, 0), (409, 0, 0), (415, 0, 0), (421, 0, 0), (427, 0, 0), (433, 0, 0), (439, 0, 0), (445, 0, 0), (451, 0, 0), (457, 0, 0), (463, 0, 0), (469, 0, 0), (475, 0, 0), (481, 0, 0), (487, 0, 0), (493, 0, 0), (499, 0, 0), (505, 0, 0), (511, 0, 0), (517, 0, 0), (523, 0, 0), (529, 0, 0), (535, 0, 0), (541, 0, 0), (547, 0, 0), (553, 0, 0), (559, 0, 0), (565, 0, 0), (571, 0, 0), (577, 0, 0), (583, 0, 0), (589, 0, 0), (595, 0, 0), (601, 0, 0), (607, 0, 0), (613, 0, 0), (619, 0, 0), (625, 0, 0), (631, 0, 0), (637, 0, 0), (643, 0, 0), (649, 0, 0), (655, 0, 0), (661, 0, 0), (667, 0, 0), (673, 0, 0), (679, 0, 0), (685, 0, 0), (691, 0, 0), (697, 0, 0), (703, 0, 0), (709, 0, 0), (715, 0, 0), (721, 0, 0), (727, 0, 0), (733, 0, 0), (739, 0, 0), (745, 0, 0), (751, 0, 0), (757, 0, 0), (763, 0, 0), (769, 0, 0), (775, 0, 0), (781, 0, 0), (787, 0, 0), (793, 0, 0), (799, 0, 0), (805, 0, 0), (811, 0, 0), (817, 0, 0), (823, 0, 0), (829, 0, 0), (835, 0, 0), (841, 0, 0), (847, 0, 0), (853, 0, 0), (859, 0, 0), (865, 0, 0), (871, 0, 0), (877, 0, 0), (883, 0, 0), (889, 0, 0), (895, 0, 0), (901, 0, 0), (907, 0, 0), (913, 0, 0), (919, 0, 0), (925, 0, 0), (931, 0, 0), (937, 0, 0), (943, 0, 0), (949, 0, 0), (955, 0, 0), (961, 0, 0), (967, 0, 0), (973, 0, 0), (979, 0, 0), (985, 0, 0), (991, 0, 0), (997, 0, 0), (1003, 0, 0), (1009, 0, 0), (1015, 0, 0), (1021, 0, 0), (1027, 0, 0), (1033, 0, 0), (1039, 0, 0), (1045, 0, 0), (1051, 0, 0), (1057, 0, 0), (1063, 0, 0), (1069, 0, 0), (1075, 0, 0), (1081, 0, 0), (1087, 0, 0), (1093, 0, 0), (1099, 0, 0), (1105, 0, 0), (1111, 0, 0), (1117, 0, 0), (1123, 0, 0), (1129, 0, 0), (1135, 0, 0), (1141, 0, 0), (1147, 0, 0), (1153, 0, 0), (1159, 0, 0), (1165, 0, 0), (1171, 0, 0), (1177, 0, 0), (1183, 0, 0), (1189, 0, 0), (1195, 0, 0), (1201, 0, 0), (1207, 0, 0), (1213, 0, 0), (1219, 0, 0), (1225, 0, 0), (1231, 0, 0), (1237, 0, 0), (1243, 0, 0), (1249, 0, 0), (1255, 0, 0), (1261, 0, 0), (1267, 0, 0), (1273, 0, 0), (1279, 0, 0), (1285, 0, 0), (1291, 0, 0), (1297, 0, 0), (1303, 0, 0), (1309, 0, 0), (1315, 0, 0), (1321, 0, 0), (1327, 0, 0), (1333, 0, 0), (1339, 0, 0), (1345, 0, 0), (1351, 0, 0), (1357, 0, 0), (1363, 0, 0), (1369, 0, 0), (1375, 0, 0), (1381, 0, 0), (1387, 0, 0), (1393, 0, 0), (1399, 0, 0), (1405, 0, 0), (1411, 0, 0), (1417, 0, 0), (1423, 0, 0), (1429, 0, 0), (1435, 0, 0), (1441, 0, 0), (1447, 0, 0), (1453, 0, 0), (1459, 0, 0), (1465, 0, 0), (1471, 0, 0), (1477, 0, 0), (1483, 0, 0), (1489, 0, 0), (1495, 0, 0), (1501, 0, 0), (1507, 0, 0), (1513, 0, 0), (1519, 0, 0), (1525, 0, 0), (1531, 0, 0), (1537, 0, 0), (1543, 0, 0), (1549, 0, 0), (1555, 0, 0), (1561, 0, 0), (1567, 0, 0), (1573, 0, 0), (1579, 0, 0), (1585, 0, 0), (1591, 0, 0), (1597, 0, 0), (1603, 0, 0), (1609, 0, 0), (1615, 0, 0), (1621, 0, 0), (1627, 0, 0), (1633, 0, 0), (1639, 0, 0), (1645, 0, 0), (1651, 0, 0), (1657, 0, 0), (1663, 0, 0), (1669, 0, 0), (1675, 0, 0), (1681, 0, 0), (1687, 0, 0), (1693, 0, 0), (1699, 0, 0), (1705, 0, 0), (1711, 0, 0), (1717, 0, 0), (1723, 0, 0), (1729, 0, 0), (1735, 0, 0), (1741, 0, 0), (1747, 0, 0), (1753, 0, 0), (1759, 0, 0), (1765, 0, 0), (1771, 0, 0), (1777, 0, 0), (1783, 0, 0), (1789, 0, 0), (1795, 0, 0), (1801, 0, 0), (1807, 0, 0), (1813, 0, 0), (1819, 0, 0), (1825, 0, 0), (1831, 0, 0), (1837, 0, 0), (1843, 0, 0), (1849, 0, 0), (1855, 0, 0), (1861, 0, 0), (1867, 0, 0), (1873, 0, 0), (1879, 0, 0), (1885, 0, 0), (1891, 0, 0), (1897, 0, 0), (1903, 0, 0), (1909, 0, 0), (1915, 0, 0), (1921, 0, 0), (1927, 0, 0), (1933, 0, 0), (1939, 0, 0), (1945, 0, 0), (1951, 0, 0), (1957, 0, 0), (1963, 0, 0), (1969, 0, 0), (1975, 0, 0), (1981, 0, 0), (1987, 0, 0), (1993, 0, 0), (1999, 0, 0), (2005, 0, 0), (2011, 0, 0), (2017, 0, 0), (2023, 0, 0), (2029, 0, 0), (2035, 0, 0), (2041, 0, 0), (2047, 0, 0), (2053, 0, 0), (2059, 0, 0), (2065, 0, 0), (2071, 0, 0), (2077, 0, 0), (2083, 0, 0), (2089, 0, 0), (2095, 0, 0), (2101, 0, 0), (2107, 0, 0), (2113, 0, 0), (2119, 0, 0), (2125, 0, 0), (2131, 0, 0), (2137, 0, 0), (2143, 0, 0), (2149, 0, 0), (2155, 0, 0), (2161, 0, 0), (2167, 0, 0), (2173, 0, 0), (2179, 0, 0), (2185, 0, 0), (2191, 0, 0), (2197, 0, 0), (2203, 0, 0), (2209, 0, 0), (2215, 0, 0), (2221, 0, 0), (2227, 0, 0), (2233, 0, 0), (2239, 0, 0), (2245, 0, 0), (2251, 0, 0), (2257, 0, 0), (2263, 0, 0), (2269, 0, 0), (2275, 0, 0), (2281, 0, 0), (2287, 0, 0), (2293, 0, 0), (2299, 0, 0), (2305, 0, 0), (2311, 0, 0), (2317, 0, 0), (2323, 0, 0), (2329, 0, 0), (2335, 0, 0), (2341, 0, 0), (2347, 0, 0), (2353, 0, 0), (2359, 0, 0), (2365, 0, 0), (2371, 0, 0), (2377, 0, 0), (2383, 0, 0), (2389, 0, 0), (2395, 0, 0), (2401, 0, 0), (2407, 0, 0), (2413, 0, 0), (2419, 0, 0), (2425, 0, 0), (2431, 0, 0), (2437, 0, 0), (2443, 0, 0), (2449, 0, 0), (2455, 0, 0), (2461, 0, 0), (2467, 0, 0), (2473, 0, 0), (2479, 0, 0), (2485, 0, 0), (2491, 0, 0), (2497, 0, 0), (2503, 0, 0), (2509, 0, 0), (2515, 0, 0), (2521, 0, 0), (2527, 0, 0), (2533, 0, 0), (2539, 0, 0), (2545, 0, 0), (2551, 0, 0), (2557, 0, 0), (2563, 0, 0), (2569, 0, 0), (2575, 0, 0), (2581, 0, 0), (2587, 0, 0), (2593, 0, 0), (2599, 0, 0), (2605, 0, 0), (2611, 0, 0), (2617, 0, 0), (2623, 0, 0), (2629, 0, 0), (2635, 0, 0), (2641, 0, 0), (2647, 0, 0), (2653, 0, 0), (2659, 0, 0), (2665, 0, 0), (2671, 0, 0), (2677, 0, 0), (2683, 0, 0), (2689, 0, 0), (2695, 0, 0), (2701, 0, 0), (2707, 0, 0), (2713, 0, 0), (2719, 0, 0), (2725, 0, 0), (2731, 0, 0), (2737, 0, 0), (2743, 0, 0), (2749, 0, 0), (2755, 0, 0), (2761, 0, 0), (2767, 0, 0), (2773, 0, 0), (2779, 0, 0), (2785, 0, 0), (2791, 0, 0), (2797, 0, 0), (2803, 0, 0), (2809, 0, 0), (2815, 0, 0), (2821, 0, 0), (2827, 0, 0), (2833, 0, 0), (2839, 0, 0), (2845, 0, 0), (2851, 0, 0), (2857, 0, 0), (2863, 0, 0), (2869, 0, 0), (2875, 0, 0), (2881, 0, 0), (2887, 0, 0), (2893, 0, 0), (2899, 0, 0), (2905, 0, 0), (2911, 0, 0), (2917, 0, 0), (2923, 0, 0), (2929, 0, 0), (2935, 0, 0), (2941, 0, 0), (2947, 0, 0), (2953, 0, 0), (2959, 0, 0), (2965, 0, 0), (2971, 0, 0), (2977, 0, 0), (2983, 0, 0), (2989, 0, 0), (2995, 0, 0), (3001, 0, 0), (3007, 0, 0), (3013, 0, 0), (3019, 0, 0), (3025, 0, 0), (3031, 0, 0), (3037, 0, 0), (3043, 0, 0), (3049, 0, 0), (3055, 0, 0), (3061, 0, 0), (3067, 0, 0), (3073, 0, 0), (3079, 0, 0), (3085, 0, 0), (3091, 0, 0), (3097, 0, 0), (3103, 0, 0), (3109, 0, 0), (3115, 0, 0), (3121, 0, 0), (3127, 0, 0), (3133, 0, 0), (3139, 0, 0), (3145, 0, 0), (3151, 0, 0), (3157, 0, 0), (3163, 0, 0), (3169, 0, 0), (3175, 0, 0), (3181, 0, 0), (3187, 0, 0), (3193, 0, 0), (3199, 0, 0), (3205, 0, 0), (3211, 0, 0), (3217, 0, 0), (3223, 0, 0), (3229, 0, 0), (3235, 0, 0), (3241, 0, 0), (3247, 0, 0), (3253, 0, 0), (3259, 0, 0), (3265, 0, 0), (3271, 0, 0), (3277, 0, 0), (3283, 0, 0), (3289, 0, 0), (3295, 0, 0), (3301, 0, 0), (3307, 0, 0), (3313, 0, 0), (3319, 0, 0), (3325, 0, 0), (3331, 0, 0), (3337, 0, 0), (3343, 0, 0), (3349, 0, 0), (3355, 0, 0), (3361, 0, 0), (3367, 0, 0), (3373, 0, 0), (3379, 0, 0), (3385, 0, 0), (3391, 0, 0), (3397, 0, 0), (3403, 0, 0), (3409, 0, 0), (3415, 0, 0), (3421, 0, 0), (3427, 0, 0), (3433, 0, 0), (3439, 0, 0), (3445, 0, 0), (3451, 0, 0), (3457, 0, 0), (3463, 0, 0), (3469, 0, 0), (3475, 0, 0), (3481, 0, 0), (3487, 0, 0), (3493, 0, 0), (3499, 0, 0), (3505, 0, 0), (3511, 0, 0), (3517, 0, 0), (3523, 0, 0), (3529, 0, 0), (3535, 0, 0), (3541, 0, 0), (3547, 0, 0), (3553, 0, 0), (3559, 0, 0), (3565, 0, 0), (3571, 0, 0), (3577, 0, 0), (3583, 0, 0), (3589, 0, 0), (3595, 0, 0), (3601, 0, 0), (3607, 0, 0), (3613, 0, 0), (3619, 0, 0), (3625, 0, 0), (3631, 0, 0), (3637, 0, 0), (3643, 0, 0), (3649, 0, 0), (3655, 0, 0), (3661, 0, 0), (3667, 0, 0), (3673, 0, 0), (3679, 0, 0), (3685, 0, 0), (3691, 0, 0), (3697, 0, 0), (1856, 2, 0)])
    (by native_decide)

theorem up5 : Climb (after 2 (rungW 410)) (app (rungW 926) blank) 516 3 516 :=
  chain_ok (rows := [(7, 0, 0), (1143727, 2, 204), (2586031, 3, 309)])
    (by native_decide)

/-! ## From blank tape -/

/-- The run of `n` steps from blank tape in state `q` ends at this knee. -/
def startB (q : St) (n m : Nat) (t : Bool) (X : List Bool) : Bool :=
  match fsteps n (FCfg.blank q) with
  | some ⟨l, r, .C⟩ => trim l == trim (blkL m ++ if t then [false, true] else []) && trim r == trim (true :: X)
  | _ => false

theorem start_of {q : St} {n m : Nat} {t : Bool} {X : List Bool} (h : startB q n m t X = true) :
    steps n (blankCfg q) = some (Knee m t (app X blank)) := by
  simp only [startB] at h
  split at h
  · rename_i l r hr
    rw [Bool.and_eq_true] at h
    refine (blank_reaches trans hr).trans ?_
    have hl : app l blank = blk m (tl t) := by
      rw [← app_trim, eq_of_beq h.1, app_trim, app_append, app_blkL]
      cases t <;> rfl
    have hr' : app r blank = cons true (app X blank) := by rw [← app_trim, eq_of_beq h.2, app_trim]; rfl
    show some (⟨app l blank, app r blank, .C⟩ : Config) = _
    rw [hl, hr']; rfl
  · cases h

theorem not_halts_back {n : Nat} {c c' : Config} (h : steps n c = some c') (hc : ¬ TM.Halts trans c') :
    ¬ TM.Halts trans c := fun hh => hc ((TM.halts_iff_of_steps' trans h).mp hh)

theorem not_halts_start {q : St} {n m : Nat} {t : Bool} (Γ : Graph) {i : Nat}
    (hs : steps n (blankCfg q) = some (Knee m t (app [true] blank))) (hi : Γ.X i = [true])
    (h : ∀ n, Γ.Safe (Γ.orbit (i, m) n)) : ¬ TM.Halts trans (blankCfg q) :=
  not_halts_back hs (by have := not_halts_of_safe Γ (i, m) t h; rwa [Graph.cfg, hi] at this)

/-- 3825 steps from blank tape: the word 1, 23 blocks. -/
theorem blank_start : steps 3825 (blankCfg .A) = some (Knee 23 true (app [true] blank)) := start_of (by decide +kernel)

theorem sister1_start : steps 140 (blankCfg .D) = some (Knee 5 true (app [true] blank)) := start_of (by decide +kernel)

theorem sister2_start : steps 186 (blankCfg .B) = some (Knee 6 false (app [true] blank)) := start_of (by decide +kernel)

/-- **From blank tape.**  If the main block is long enough at every stage from the word 1 with 23 blocks on, the machine
never halts. -/
theorem not_halts_blank (Γ : Graph) {i : Nat} (hi : Γ.X i = [true]) (h : ∀ n, Γ.Safe (Γ.orbit (i, 23) n)) :
    ¬ HaltsFromBlank := not_halts_start Γ blank_start hi h

/-! ## The two other holdouts with this table

`1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA` is this table with other names of the states, started in our state D;
`1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---` is its mirror image, started in our state B. -/

/-- The table of 1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA. -/
def sis1 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (true, .L, .C)
  | .B, false => some (true, .L, .C) | .B, true => some (false, .R, .F)
  | .C, false => some (false, .L, .F) | .C, true => some (true, .L, .D)
  | .D, false => some (false, .L, .E) | .D, true => none
  | .E, false => some (true, .R, .F) | .E, true => some (true, .L, .C)
  | .F, false => some (true, .L, .E) | .F, true => some (false, .R, .A)

/-- Our name of a state of `sis1`. -/
def nm1 : St → St
  | .A => .D | .B => .E | .C => .C | .D => .F | .E => .A | .F => .B

/-- The table of 1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---. -/
def sis2 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (false, .L, .C)
  | .B, false => some (true, .L, .A) | .B, true => some (true, .R, .E)
  | .C, false => some (true, .L, .D) | .C, true => some (true, .R, .E)
  | .D, false => some (true, .R, .E) | .D, true => some (false, .L, .A)
  | .E, false => some (false, .R, .A) | .E, true => some (true, .R, .F)
  | .F, false => some (false, .R, .B) | .F, true => none

/-- Our name of a state of `sis2`. -/
def nm2 : St → St
  | .A => .B | .B => .A | .C => .D | .D => .E | .E => .C | .F => .F

/-- Two machines whose steps correspond under a map of the configurations: if one does not halt, neither does the other. -/
theorem not_halts_map {δ : St → Bool → Option (Bool × Dir × St)} (f : Config → Config)
    (hf : ∀ c, step (f c) = (TM.step δ c).map f) {c : Config} (h : ¬ TM.Halts trans (f c)) : ¬ TM.Halts δ c := by
  rintro ⟨n, d, hn, hd⟩
  refine h ⟨n, f d, ?_, by show step (f d) = none; rw [hf, hd]; rfl⟩
  clear h hd
  induction n generalizing c with
  | zero => cases hn; rfl
  | succ n ih =>
    cases hs : TM.step δ c with
    | none => simp [TM.steps, hs] at hn
    | some c1 =>
      have h1 : TM.steps δ n c1 = some d := by simpa [TM.steps, hs] using hn
      exact (steps_succ_of_step trans n (show TM.step trans (f c) = some (f c1) by
        rw [show TM.step trans (f c) = _ from hf c, hs]; rfl)).trans (ih h1)

theorem cons_tail (s : Tape) : cons (s 0) (tail s) = s := funext fun n => by cases n <;> rfl

/-- The other names. -/
def ren (c : Config) : Config := ⟨c.l, c.r, nm1 c.st⟩

/-- The mirror image, with the other names: the cell under the head is the first cell of `r`. -/
def mir (c : Config) : Config := ⟨tail c.r, cons (c.r 0) c.l, nm2 c.st⟩

theorem ren_step (c : Config) : step (ren c) = (TM.step sis1 c).map ren := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases h : r 0 <;> simp [step, TM.step, ren, nm1, trans, sis1, h]

theorem mir_step (c : Config) : step (mir c) = (TM.step sis2 c).map mir := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases h : r 0 <;> simp [step, TM.step, mir, nm2, trans, sis2, h, cons_tail]

/-- The same for 1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA: the word 1, 5 blocks. -/
theorem not_halts_sister1 (Γ : Graph) {i : Nat} (hi : Γ.X i = [true]) (h : ∀ n, Γ.Safe (Γ.orbit (i, 5) n)) :
    ¬ TM.Halts sis1 (blankCfg .A) := not_halts_map ren ren_step (not_halts_start Γ sister1_start hi h)

/-- The same for 1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---: the word 1, 6 blocks. -/
theorem not_halts_sister2 (Γ : Graph) {i : Nat} (hi : Γ.X i = [true]) (h : ∀ n, Γ.Safe (Γ.orbit (i, 6) n)) :
    ¬ TM.Halts sis2 (blankCfg .A) := by
  refine not_halts_map mir mir_step ?_
  have e : mir (blankCfg .A) = blankCfg .B := by
    show (⟨tail blank, cons false blank, .B⟩ : Config) = _
    rw [cons_false_blank]; rfl
  rw [e]
  exact not_halts_start Γ sister2_start hi h

end H65944
