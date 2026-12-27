import ReadCert

/-!
# Reading any old tape: digits and `3.3` grow by one per cluster

The weight `cp` of a group counts its digits, and one more if the group holds a `3.3` (`2.4`, `3.3`, `3.6`, ...).  So
`2 ^ cap gs` is the size of the numbers that the groups `gs` can count.

* `cap_core`: no pass lowers `cap`.
* An old tape is any row `T` of the tokens W a d w f 2.6 P F (`2.2`, `2.5`, `4.3`, `2.3`, `3.5`, `2.6`, `3.3`, `3.6`), with runs of
  W's of any length.  A cluster is a stretch of other tokens between two W's.  `cost T` is `cap T`, and one more for every
  cluster that has ended, but one less if it ended in P or F; and one less for each a or d that does not come right after a W.
* `grow`, `grow_start`: while `T` is read in the epoch after an overflow, `cap` of the groups is at least `cost - 2`, where
  `cost` runs over the tokens used up.  Nothing is assumed about `T`.

What a pass reads depends on finitely many things (`tab`, one row each); `tab_ok` checks every row by the kernel.
-/

namespace U89727.Grow

open TM U89727 GroupPot ReadCert

/-! ## The weight, and passes -/

/-- `p + q - 4`, or `p + 1` for `p.1`. -/
def ex (g : Grp) : Nat := if g.2 = 1 then g.1 + 1 else g.1 + g.2 - 4
def cp (g : Grp) : Nat :=
  if g.1 ≤ 1 then 0 else ex g / 3 + if ex g % 3 = 2 ∧ g.2 ≠ 1 then 1 else 0
def cap : List Grp → Nat
  | [] => 0
  | g :: t => cp g + cap t

theorem cap_append : ∀ a b : List Grp, cap (a ++ b) = cap a + cap b
  | [], b => by simp [cap]
  | g :: a, b => by simp only [List.cons_append, cap, cap_append a b]; omega

theorem cap_rep21 : ∀ n, cap (List.replicate n (2, 1)) = n
  | 0 => rfl
  | n + 1 => by simp only [List.replicate_succ, cap, cap_rep21 n]; simp [cp, ex]; omega

theorem cap_two (n : Nat) (g : Grp) : cap (List.replicate n (2, 1) ++ [g]) = n + cp g := by
  simp only [cap_append, cap_rep21, cap, Nat.add_zero]

theorem cp_ne {p q : Nat} (hp : 2 ≤ p) (hq : q ≠ 1) :
    cp (p, q) = (p + q - 4) / 3 + if (p + q - 4) % 3 = 2 then 1 else 0 := by
  simp only [cp, ex, hq, ite_false, show ¬ p ≤ 1 by omega, ne_eq, not_false_eq_true, and_true]
theorem cp_one {p : Nat} (hp : 2 ≤ p) : cp (p, 1) = (p + 1) / 3 := by
  simp [cp, ex, show ¬ p ≤ 1 by omega]

theorem cap_Rs (g : Grp) (hg : isPass g = true) : cp g ≤ cap (Rs g) := by
  obtain ⟨p, q⟩ := g
  simp only [isPass, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨h1, h2⟩, h3⟩ := hg
  by_cases hp : p ≤ 1
  · simp [cp, hp]
  · rw [cp_ne (by omega) (by omega)]
    by_cases h0 : q % 3 = 0 <;> simp only [Rs, h0, ite_true, ite_false, cap_two] <;>
      rw [cp_ne (by omega) (by omega)] <;> split <;> split <;> omega

theorem cap_MRs (g : Grp) (hg : isPass g = true) (p' : Nat) (hp' : 2 ≤ p') :
    cp g + cp (p', 1) ≤ cap (MRs g (p' + 1)) := by
  obtain ⟨p, q⟩ := g
  simp only [isPass, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨h1, h2⟩, h3⟩ := hg
  rw [cp_one hp']
  by_cases hp : p ≤ 1
  · simp only [cp, hp, ite_true]
    by_cases h0 : q % 3 = 0 <;> simp only [MRs, h0, ite_true, ite_false, cap_two] <;>
      rw [cp_ne (by omega) (by omega)] <;> split <;> omega
  · rw [cp_ne (by omega) (by omega)]
    by_cases h0 : q % 3 = 0 <;> simp only [MRs, h0, ite_true, ite_false, cap_two] <;>
      rw [cp_ne (by omega) (by omega)] <;> split <;> split <;> omega

theorem cap_C (g : Grp) (h4 : 4 ≤ g.2) (h3 : g.2 % 3 = 1) : cp g ≤ cap (cturn g) := by
  obtain ⟨p, q⟩ := g
  simp only at h4 h3
  simp only [cturn, cap_two]
  by_cases hp : p ≤ 1
  · simp [cp, hp]
  · rw [cp_ne (by omega) (by omega), cp_ne (by omega) (by omega)]
    split <;> split <;> omega

/-- **No pass lowers `cap`.** -/
theorem cap_core : ∀ gs o : List Grp, gc gs = true → core gs = some o → cap gs ≤ cap o
  | [], o, _, h => by simp [core, turn, splitLast] at h
  | g :: t, o, hG, h => by
    by_cases hp : isPass g = true
    · rcases core_split _ _ _ hp h with ⟨o', ho, rfl⟩ | ⟨rfl, rfl⟩ | ⟨p, r, rfl, hp2, rfl⟩
      · have hGt : gc t = true := by
          rcases gc_cases hG with ⟨rfl, -⟩ | ⟨-, h⟩
          · simp [core, turn, splitLast] at ho
          · exact h
        have := cap_core t o' hGt ho; have := cap_Rs g hp
        simp only [cap_append, cap]; omega
      · rcases gc_cases hG with ⟨-, hf⟩ | ⟨-, h⟩
        · simp only [isFar, Bool.and_eq_true, decide_eq_true_eq] at hf
          simp [cap, cp, hf.1.1]
        · simp [gc] at h
      · have := cap_MRs g hp p hp2
        simp only [cap_append, cap]; omega
    · obtain ⟨rfl, h4, h3⟩ := core_nonpass (by simpa using hp) h
      have := cap_C g h4 h3
      simp only [cap_append, cap]; omega

/-! ## Tokens and good tapes -/

def toks : List Grp := [(2, 2), (2, 5), (4, 3), (2, 3), (3, 5), (2, 6), (3, 3), (3, 6)]
/-- After a W (0), a P or F (1), another token (2). -/
def cls (t : Grp) : Nat := if t = (2, 2) then 0 else if t = (3, 3) ∨ t = (3, 6) then 1 else 2
/-- What the token `t` adds to the cost after a token of class `l`. -/
def wt (l : Nat) (t : Grp) : Int :=
  cp t + (if t = (2, 2) then (if l = 0 then 0 else if l = 1 then -1 else 1) else 0) -
    if (t = (2, 5) ∨ t = (4, 3)) ∧ l ≠ 0 then 1 else 0

/-- Only the usual tokens, farthest first (the order of reading). -/
def Good (T : List Grp) : Prop := ∀ t ∈ T, t ∈ toks
def cost : Nat → List Grp → Int
  | _, [] => 0
  | l, t :: T => wt l t + cost (cls t) T
def cells (T : List Grp) : List Bool := (T.map cvw).flatten

/-! ## Reading with the tokens unpacked one at a time -/

/-- `scan` on the cells `b` and then the tokens `T`; `l`: class of the last token unpacked, `w`: the cost so far. -/
def rd : Nat → Nat → Nat → List Grp → List Bool → Nat → Int → List Grp →
    Option (List Grp × Nat × List Bool × Nat × Int × List Grp)
  | 0, _, _, _, _, _, _, _ => none
  | n + 1, p, q, acc, b, l, w, T =>
    if b.length < 4 then match T with
      | [] => none
      | t :: T => rd n p q acc (b ++ cvw t) (cls t) (w + wt l t) T
    else match b with
      | true :: false :: b => rd n p (q + 1) acc b l w T
      | false :: true :: false :: false :: b =>
        if q = 0 then rd n (p + 2) 0 acc b l w T else rd n 2 0 ((p, q) :: acc) b l w T
      | false :: false :: true :: false :: b =>
        if q = 0 then rd n (p + 2) 0 acc b l w T else if q = 1 then rd n (p + 3) 0 acc b l w T
        else rd n 3 0 ((p, q - 1) :: acc) b l w T
      | false :: true :: false :: true :: b =>
        some (if q = 0 then (acc, p, b, l, w, T) else ((p, q) :: acc, 0, b, l, w, T))
      | _ => none

/-- `k` holds for every reading, whatever tokens come, and at most `m` tokens are unpacked. -/
def chk (k : List Grp → Nat → List Bool → Nat → Int → Bool) :
    Nat → Nat → Nat → Nat → List Grp → List Bool → Nat → Int → Bool
  | 0, _, _, _, _, _, _, _ => false
  | n + 1, m, p, q, acc, b, l, w =>
    if b.length < 4 then decide (0 < m) &&
      toks.all fun t => chk k n (m - 1) p q acc (b ++ cvw t) (cls t) (w + wt l t)
    else match b with
      | true :: false :: b => chk k n m p (q + 1) acc b l w
      | false :: true :: false :: false :: b =>
        if q = 0 then chk k n m (p + 2) 0 acc b l w else chk k n m 2 0 ((p, q) :: acc) b l w
      | false :: false :: true :: false :: b =>
        if q = 0 then chk k n m (p + 2) 0 acc b l w else if q = 1 then chk k n m (p + 3) 0 acc b l w
        else chk k n m 3 0 ((p, q - 1) :: acc) b l w
      | false :: true :: false :: true :: b => if q = 0 then k acc p b l w else k ((p, q) :: acc) 0 b l w
      | _ => false

/-- What a finished reading satisfies. -/
def Done (k : List Grp → Nat → List Bool → Nat → Int → Bool) (l : Nat) (w : Int) (T : List Grp)
    (r : Option (List Grp × Nat × List Bool × Nat × Int × List Grp)) : Prop :=
  ∃ a p' b' l' w' T2, r = some (a, p', b', l', w', T2) ∧ Good T2 ∧ w' + cost l' T2 = w + cost l T ∧
    k a p' b' l' w' = true

/-- Either the reading ends as `chk` says, or fewer than `m` tokens were left. -/
theorem chk_rd (k : List Grp → Nat → List Bool → Nat → Int → Bool) :
    ∀ (n m p q : Nat) (acc : List Grp) (b : List Bool) (l : Nat) (w : Int) (T : List Grp), Good T →
    chk k n m p q acc b l w = true → Done k l w T (rd n p q acc b l w T) ∨ T.length < m
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [chk] at h
  | n + 1, m, p, q, acc, b, l, w, T, hG, h => by
    unfold chk at h
    unfold rd
    split at h
    · rename_i hb
      simp only [hb, ite_true]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      cases T with
      | nil => exact Or.inr h.1
      | cons t T =>
        have h3 : Good T := fun x hx => hG x (List.mem_cons_of_mem _ hx)
        have := h.2 t (hG t List.mem_cons_self)
        rcases chk_rd k n (m - 1) p q acc _ _ _ T h3 this with ⟨a, p', b', l', w', T2, e, g, hw, hk⟩ | hT
        · exact Or.inl ⟨a, p', b', l', w', T2, e, g, by rw [hw]; simp only [cost]; omega, hk⟩
        · exact Or.inr (by simp only [List.length_cons]; omega)
    · rename_i hb
      simp only [hb, ite_false]
      split at h
      · exact chk_rd k n m _ _ _ _ l w T hG h
      · split at h <;> rename_i hq <;> simp only [hq, ite_true, ite_false] <;> exact chk_rd k n m _ _ _ _ l w T hG h
      · split at h
        · rename_i hq; simp only [hq, ite_true]; exact chk_rd k n m _ _ _ _ l w T hG h
        · rename_i hq
          simp only [hq, ite_false]
          split at h <;> rename_i hq1 <;> simp only [hq1, ite_true, ite_false] <;> exact chk_rd k n m _ _ _ _ l w T hG h
      · split at h <;> rename_i hq <;> simp only [hq, ite_true, ite_false] <;>
          exact Or.inl ⟨_, _, _, _, _, _, rfl, hG, rfl, h⟩
      · cases h

/-- `rd` is `scan` on the unpacked tape, whatever comes after the tokens. -/
theorem rd_scan (z : List Bool) : ∀ (n p q : Nat) (acc : List Grp) (b : List Bool) (l : Nat) (w : Int) (T : List Grp)
    (a : List Grp) (p' : Nat) (b' : List Bool) (l' : Nat) (w' : Int) (T2 : List Grp),
    rd n p q acc b l w T = some (a, p', b', l', w', T2) →
    scan p q acc (b ++ cells T ++ z) = some (a, repw p' [false, true] ++ false :: (b' ++ cells T2 ++ z))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [rd] at h
  | n + 1, p, q, acc, b, l, w, T, a, p', b', l', w', T2, h => by
    unfold rd at h
    split at h
    · cases T with
      | nil => cases h
      | cons t T =>
        have := rd_scan z n p q acc _ _ _ T a p' b' l' w' T2 h
        rw [← this]; simp [cells, List.append_assoc]
    · split at h
      · rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, scan]
        exact rd_scan z n _ _ _ _ _ _ T a p' b' l' w' T2 h
      · simp only [List.cons_append, scan]
        split at h <;> rename_i hq <;> simp only [hq, ite_true, ite_false] <;>
          exact rd_scan z n _ _ _ _ _ _ T a p' b' l' w' T2 h
      · simp only [List.cons_append, scan]
        split at h
        · rename_i hq; simp only [hq, ite_true]; exact rd_scan z n _ _ _ _ _ _ T a p' b' l' w' T2 h
        · rename_i hq
          simp only [hq, ite_false]
          split at h <;> rename_i hq1 <;> simp only [hq1, ite_true, ite_false] <;>
            exact rd_scan z n _ _ _ _ _ _ T a p' b' l' w' T2 h
      · simp only [List.cons_append, scan]
        split at h <;> rename_i hq <;> simp only [hq, ite_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h ⊢ <;>
          obtain ⟨rfl, rfl, rfl, -, -, rfl⟩ := h <;> simp [repw]
      · cases h

/-! ## The table -/

/-- 01's in front, cells left of a half-read token, front group (0 not known, 1 not `p.1`, `p` for `p.1`), class of the
last token; and the least `cap - cost` there. -/
def tab : List ((Nat × List Bool × Nat × Nat) × Int) :=
  [((0, [false, false, true, false], 1, 1), 0),
   ((0, [false, false, true, false], 2, 0), 1),
   ((0, [false, false, true, false], 4, 0), 0),
   ((0, [false, false, true, false], 5, 0), 1),
   ((0, [false, false, true, false], 6, 0), 2),
   ((0, [false, false, true, false, false, true, false, false, true, false], 1, 1), -1),
   ((0, [false, false, true, false, false, true, false, false, true, false], 2, 2), 2),
   ((0, [false, false, true, false, false, true, false, false, true, false], 4, 2), 0),
   ((0, [false, false, true, false, false, true, false, false, true, false], 5, 2), 2),
   ((0, [false, false, true, false, false, true, false, false, true, false], 6, 2), 1),
   ((0, [false, true, false, false, true, false], 1, 0), 0),
   ((0, [false, true, false, false, true, false], 1, 2), 0),
   ((0, [false, true, false, false, true, false], 2, 2), 2),
   ((0, [false, true, false, false, true, false], 4, 2), 1),
   ((0, [false, true, false, false, true, false], 5, 2), 2),
   ((0, [false, true, false, false, true, false], 6, 2), 1),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 2, 2), 1),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 4, 2), 0),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), 1),
   ((0, [false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), 0),
   ((0, [false, true, false, true, false, false, true, false], 2, 1), 1),
   ((0, [false, true, false, true, false, false, true, false], 4, 1), 0),
   ((0, [false, true, false, true, false, false, true, false], 5, 1), 1),
   ((0, [false, true, false, true, false, false, true, false], 6, 1), 0),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 2, 1), 0),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 4, 1), -1),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 5, 1), 0),
   ((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 6, 1), -1),
   ((0, [false, true, false, true, false, true, false, false, true, false], 2, 2), 2),
   ((0, [false, true, false, true, false, true, false, false, true, false], 4, 2), 0),
   ((0, [false, true, false, true, false, true, false, false, true, false], 5, 2), 2),
   ((0, [false, true, false, true, false, true, false, false, true, false], 6, 2), 1),
   ((3, [false, false, true, false], 1, 0), 1),
   ((3, [false, false, true, false], 3, 0), 1),
   ((3, [false, false, true, false], 5, 0), 1),
   ((3, [false, false, true, false], 6, 0), 1),
   ((3, [false, false, true, false], 7, 0), 2),
   ((3, [false, false, true, false, false, true, false, false, true, false], 1, 2), 0),
   ((3, [false, false, true, false, false, true, false, false, true, false], 3, 2), 0),
   ((3, [false, false, true, false, false, true, false, false, true, false], 5, 2), 0),
   ((3, [false, false, true, false, false, true, false, false, true, false], 6, 2), 0),
   ((3, [false, false, true, false, false, true, false, false, true, false], 7, 2), 1),
   ((3, [false, true, false, false, true, false], 1, 2), 1),
   ((3, [false, true, false, false, true, false], 3, 2), 1),
   ((3, [false, true, false, false, true, false], 5, 2), 1),
   ((3, [false, true, false, false, true, false], 6, 2), 1),
   ((3, [false, true, false, false, true, false], 7, 2), 2),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 1, 2), 0),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 3, 2), 0),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 5, 2), 0),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 6, 2), 0),
   ((3, [false, true, false, false, true, false, false, true, false, false, true, false], 7, 2), 1),
   ((3, [false, true, false, true, false, false, true, false], 1, 1), 0),
   ((3, [false, true, false, true, false, false, true, false], 3, 1), 0),
   ((3, [false, true, false, true, false, false, true, false], 5, 1), 0),
   ((3, [false, true, false, true, false, false, true, false], 6, 1), 0),
   ((3, [false, true, false, true, false, false, true, false], 7, 1), 1),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 1, 1), -1),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 3, 1), -1),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 5, 1), -1),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 6, 1), -1),
   ((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 7, 1), 0),
   ((3, [false, true, false, true, false, true, false, false, true, false], 1, 2), 0),
   ((3, [false, true, false, true, false, true, false, false, true, false], 3, 2), 0),
   ((3, [false, true, false, true, false, true, false, false, true, false], 5, 2), 0),
   ((3, [false, true, false, true, false, true, false, false, true, false], 6, 2), 0),
   ((3, [false, true, false, true, false, true, false, false, true, false], 7, 2), 1),
   ((4, [false, false, true, false], 0, 0), 1),
   ((4, [false, false, true, false, false, true, false, false, true, false], 0, 2), 0),
   ((4, [false, true, false, false, true, false], 0, 2), 0),
   ((4, [false, true, false, false, true, false, false, true, false, false, true, false], 0, 2), -1),
   ((4, [false, true, false, true, false, false, true, false], 0, 1), -1),
   ((4, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 0, 1), -2),
   ((4, [false, true, false, true, false, true, false, false, true, false], 0, 2), 0)]

def look (s : Nat × List Bool × Nat × Nat) : Option Int := (tab.find? fun r => r.1 == s).map (·.2)

def frt : List Grp → Nat
  | [] => 0
  | (p, q) :: _ => if q = 1 then p else 1

/-- The reading ends in a row of the table with enough weight; `v` is the weight before. -/
def fin (v : Int) (ne : Bool) (a : List Grp) (p : Nat) (b : List Bool) (l : Nat) (w : Int) : Bool :=
  !(ne && a.isEmpty) && a.all cl && match look (p, b, frt a, l) with
    | some h => decide (h ≤ v + cap a - w)
    | none => false

def row (s : (Nat × List Bool × Nat × Nat) × Int) : Bool :=
  let y := repw s.1.1 [true, false] ++ s.1.2.1
  let fr := s.1.2.2.1
  (decide (2 ≤ fr) || chk (fin s.2 false) 60 1 2 0 [] y s.1.2.2.2 0) &&
  (fr == 1 || chk (fin (s.2 - cp ((if fr = 0 then 2 else fr), 1)) true) 60 1 (if fr = 0 then 3 else fr + 1) 2 [] y s.1.2.2.2 0) &&
  decide (-2 ≤ s.2)

theorem tab_ok : tab.all row = true := by decide +kernel

/-! ## A whole epoch -/

/-- A frame while the tokens are read: `T` are the unread ones (with any tape `z` behind them), `c` the
cost of all. -/
def In (c : Int) (f : XF) (T : List Grp) : Prop :=
  ∃ z p b fr l h, look (p, b, fr, l) = some h ∧ f.y = repw p [false, true] ++ false :: (b ++ cells T ++ z) ∧ Good T ∧
    gc f.gs = true ∧ c + h ≤ cap f.gs + cost l T ∧
    ((fr = 0 ∧ Fr2 f.gs) ∨ (fr = 1 ∧ ∀ p r, f.gs ≠ (p, 1) :: r) ∨ (2 ≤ fr ∧ ∃ t, f.gs = (fr, 1) :: t))

theorem look_row {s : Nat × List Bool × Nat × Nat} {h : Int} (hs : look s = some h) : row (s, h) = true := by
  simp only [look, Option.map_eq_some_iff] at hs
  obtain ⟨r, hr, rfl⟩ := hs
  have h1 := List.mem_of_find?_eq_some hr
  have h2 := List.find?_some hr
  simp only [beq_iff_eq] at h2
  rw [← h2]; exact List.all_eq_true.mp tab_ok r h1

theorem flip (z : List Bool) : ∀ p, repw p [false, true] ++ false :: z = false :: (repw p [true, false] ++ z)
  | 0 => rfl
  | p + 1 => by
    have := flip z p
    simp only [repw, List.replicate_succ, List.flatten_cons, List.append_assoc, List.cons_append, List.nil_append] at this ⊢
    rw [this]

theorem fin_next {z : List Bool} {c v : Int} {ne : Bool} {a o : List Grp} {p l : Nat} {b : List Bool} {w : Int} {T : List Grp}
    (h : fin v ne a p b l w = true) (hG : Good T) (ho : gc o = true) (hF : ne = false → Fr2 o)
    (hc : c + v ≤ cap o + (w + cost l T)) :
    In c ⟨a ++ o, repw p [false, true] ++ false :: (b ++ cells T ++ z)⟩ T := by
  simp only [fin, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  split at h3
  · rename_i h' hl
    simp only [decide_eq_true_eq] at h3
    refine ⟨z, p, b, frt a, l, h', hl, rfl, hG, gc_append h2 ho, by simp only [cap_append]; omega, ?_⟩
    cases a with
    | nil =>
      refine Or.inl ⟨rfl, hF ?_⟩
      simpa using h1
    | cons g a =>
      obtain ⟨p', q'⟩ := g
      by_cases hq : q' = 1
      · subst hq
        simp only [List.all_cons, Bool.and_eq_true] at h2
        exact Or.inr (Or.inr ⟨cl_two h2.1, a ++ o, by simp [frt]⟩)
      · refine Or.inr (Or.inl ⟨by simp [frt, hq], fun p r h => ?_⟩)
        simp only [List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
        exact hq h.1.2
  · cases h3

/-- **One pass.** Either the reading goes on, or no token is left. -/
theorem in_step {c : Int} {f f' : XF} {T : List Grp} (hI : In c f T) (hn : ¬ Ovf f)
    (hs : spass f = some f') : (∃ T', In c f' T') ∨ T = [] := by
  obtain ⟨z, p, b, fr, l, h, hl, hy, hG, hg, hc, hfr⟩ := hI
  have hr := look_row hl
  simp only [row, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
  obtain ⟨⟨hC, hE⟩, -⟩ := hr
  have hy' : pad f.y = false :: (repw p [true, false] ++ b ++ cells T ++ (z ++ [false, false, false, false])) := by
    rw [hy, flip, pad]; simp [List.append_assoc]
  rcases spass_split f f' hs hn with ⟨o, ho, hs⟩ | ⟨-, ⟨h0, -⟩ | ⟨p', r, hp', hgs, hs⟩⟩
  · -- the carry turns inside the groups
    have hf2 : fr < 2 := by
      rcases hfr with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, t, ht⟩
      · omega
      · omega
      · rw [ht] at ho
        have := core_nonpass (g := (fr, 1)) (by simp [isPass]) ho
        simp at this
    have hC := hC.resolve_left (by omega)
    have hcap := cap_core _ _ hg ho
    rcases chk_rd _ _ _ _ _ _ _ _ _ T hG hC with ⟨a, p1, b1, l1, w1, T2, hrd, hG2, hw, hk⟩ | hT
    · refine Or.inl ⟨T2, ?_⟩
      have hsc := rd_scan (z ++ [false, false, false, false]) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrd
      simp only [scanC, hy', hsc, Option.map_some, Option.some.injEq] at hs
      rw [← hs]
      exact fin_next hk hG2 (core_gc _ _ hg ho) (fun _ => core_fr2 ho) (by omega)
    · exact Or.inr (List.eq_nil_of_length_eq_zero (by omega))
  · rw [h0] at hg; simp [gc] at hg
  · -- the front group turns it
    have hfr' : fr ≠ 1 ∧ p' = if fr = 0 then 2 else fr := by
      rcases hfr with ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, t, ht⟩
      · exact ⟨by omega, by rw [ite_eq_left h]; exact h2 _ _ hgs⟩
      · exact absurd hgs (h2 _ _)
      · rw [ht] at hgs
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hgs
        exact ⟨by omega, by rw [ite_eq_right (by omega)]; exact hgs.1.symm⟩
    have hE := hE.resolve_left hfr'.1
    rw [← hfr'.2, show (if fr = 0 then 3 else fr + 1) = p' + 1 by rw [hfr'.2]; split <;> omega] at hE
    have hr : gc r = true := by
      rw [hgs] at hg
      rcases gc_cases hg with ⟨-, hf⟩ | ⟨-, h⟩
      · simp [isFar] at hf
      · exact h
    rw [hgs] at hc
    simp only [cap, Int.natCast_add] at hc
    rcases chk_rd _ _ _ _ _ _ _ _ _ T hG hE with ⟨a, p1, b1, l1, w1, T2, hrd, hG2, hw, hk⟩ | hT
    · refine Or.inl ⟨T2, ?_⟩
      have hsc := rd_scan (z ++ [false, false, false, false]) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrd
      simp only [scanE, hy', hsc, Option.map_some] at hs
      rw [ite_eq_left (by omega), Option.some.injEq] at hs
      rw [← hs]
      exact fin_next hk hG2 hr (fun h => by cases h) (by omega)
    · exact Or.inr (List.eq_nil_of_length_eq_zero (by omega))

theorem in_cap {c : Int} {f : XF} (h : In c f []) : c - 2 ≤ cap f.gs := by
  obtain ⟨z, p, b, fr, l, h, hl, -, -, -, hc, -⟩ := h
  have hr := look_row hl
  simp only [row, Bool.and_eq_true, decide_eq_true_eq] at hr
  simp only [cost] at hc
  omega

theorem in_part {c : Int} {f : XF} {T : List Grp} (h : In c f T) : ∃ l, c - cost l T - 2 ≤ cap f.gs := by
  obtain ⟨z, p, b, fr, l, h, hl, -, -, -, hc, -⟩ := h
  have hr := look_row hl
  simp only [row, Bool.and_eq_true, decide_eq_true_eq] at hr
  exact ⟨l, by omega⟩

/-- **Reading any tape.** At every pass before the next overflow the frame still reads the tokens (`In`, so `cap` is
at least the cost of the tokens used up minus 2, `in_part`), or at some pass before they were all used up, with
`cap ≥ cost T - 2`. -/
theorem grow (c : Int) : ∀ (j : Nat) (f f' : XF) (T : List Grp), In c f T → sIter j f = some f' →
    (∀ i g, i < j → sIter i f = some g → ¬ Ovf g) →
    (∃ T', In c f' T') ∨ ∃ i g, i < j ∧ sIter i f = some g ∧ c - 2 ≤ cap g.gs
  | 0, f, f', T, hI, h, _ => by
    simp only [sIter, Option.some.injEq] at h; subst h; exact Or.inl ⟨T, hI⟩
  | j + 1, f, f', T, hI, h, hn => by
    simp only [sIter] at h
    cases h1 : spass f with
    | none => simp [h1] at h
    | some f1 =>
      simp only [h1, Option.bind_some] at h
      rcases in_step hI (hn 0 f (by omega) rfl) h1 with ⟨T', hI'⟩ | rfl
      · rcases grow c j f1 f' T' hI' h (fun i g hi hg => hn (i + 1) g (by omega) (by
          simp only [sIter, h1, Option.bind_some]; exact hg)) with h | ⟨i, g, hi, hg, hc⟩
        · exact Or.inl h
        · exact Or.inr ⟨i + 1, g, by omega, by simp only [sIter, h1, Option.bind_some]; exact hg, hc⟩
      · exact Or.inr ⟨0, f, by omega, rfl, in_cap hI⟩

theorem spass_ovf (f : XF) (q : Nat) (hq : f.gs.dropWhile isPass = [(1, q)]) :
    spass f = overflowX (f.gs.takeWhile isPass) q f.y := by
  have ht : turn (f.gs.dropWhile isPass) = none := by rw [hq]; simp [turn]
  have hc : core f.gs = none := by simp only [core, ht]
  unfold spass; rw [hc]; simp only
  split
  · rename_i P r _ h2; rw [ht] at h2; cases h2
  · unfold xpass; rw [hc]; simp only; rw [ht, hq]; cases f.gs.takeWhile isPass <;> rfl

/-- **The start of an epoch.** The groups at an overflow, farthest first, are `1.4` and the tokens `T`.  Then the first
frame of the next epoch starts reading `T`. -/
theorem grow_start (T : List Grp) (hT : Good T) (y : List Bool) (g : XF)
    (hg : post ⟨T.reverse ++ [(1, 4)], y⟩ = some g) : In (cost 0 T) g T := by
  have hpass : ∀ x ∈ T.reverse, isPass x = true := fun x hx =>
    List.all_eq_true.mp (show toks.all isPass = true by decide) x (hT x (List.mem_reverse.mp hx))
  have hd : (T.reverse ++ [(1, 4)]).dropWhile isPass = [(1, 4)] := by
    rw [List.dropWhile_append_of_pos hpass]; rfl
  have ht : (T.reverse ++ [(1, 4)]).takeWhile isPass = T.reverse := by
    rw [List.takeWhile_append_of_pos hpass]; simp [isPass]
  have h1 := spass_ovf ⟨T.reverse ++ [(1, 4)], y⟩ 4 hd
  have h2 := spass_ovf ⟨[(1, 1)], zrun 1 ++ (cvList T.reverse ++ y)⟩ 1 rfl
  have hc : cvList T.reverse = cells T := by simp [cvList, cells]
  simp only [ht] at h1
  simp only [overflowX, show ¬ (4 : Nat) = 1 by decide, ite_false, show 4 ≤ 4 ∧ 4 % 3 = 1 by decide, and_self, ite_true] at h1
  simp only [show List.takeWhile isPass [(1, 1)] = [] by rfl, overflowX, ite_true] at h2
  have h3 : ∀ X : List Bool, spass ⟨[], [false, false, true, false, true] ++ (cvList [] ++ (zrun 1 ++ X))⟩ =
      some ⟨[(1, 2)], false :: ([false, true, false, false, true, false] ++ X ++ [false, false, false, false])⟩ := by
    intro X
    simp [spass, core, turn, splitLast, scanE, pad, scan, cvList, repw, Z6]
  simp only [post, h1, Option.bind_some, show ¬ ([(1, 1)] : List Grp) = [] by simp, ite_false, h2, h3, Option.some.injEq] at hg
  rw [← hg, hc]
  refine ⟨y ++ [false, false, false, false], 0, [false, true, false, false, true, false], 1, 0, 0, by decide +kernel,
    by simp [repw, List.append_assoc], hT, rfl, by simp [cap, cp], Or.inr (Or.inl ⟨rfl, fun p r h => by simp at h⟩)⟩

/-! ## The cost in plain numbers -/

/-- Clusters that end before a W: those not ending in P or F minus those that do; and the a's and d's inside clusters. -/
def ends : Nat → List Grp → Int
  | _, [] => 0
  | l, t :: T => (if t = (2, 2) then (if l = 0 then 0 else if l = 1 then -1 else 1) else 0) + ends (cls t) T
def inner : Nat → List Grp → Int
  | _, [] => 0
  | l, t :: T => (if (t = (2, 5) ∨ t = (4, 3)) ∧ l ≠ 0 then 1 else 0) + inner (cls t) T

theorem cost_eq : ∀ (l : Nat) (T : List Grp), cost l T = cap T + ends l T - inner l T
  | _, [] => rfl
  | l, t :: T => by
    simp only [cost, cost_eq (cls t) T, wt, cap, ends, inner, Int.natCast_add]; omega

/-- **From one overflow to the next.** At every pass of the epoch after an overflow with the groups `1.4`, `T` (farthest
first), as long as no new overflow has come: either tokens are still being read, or some earlier frame of the epoch had
used up all of them with `cap` at least `cap T + ends 0 T - inner 0 T - 2`. -/
theorem epoch_grow (T : List Grp) (hT : Good T) (y : List Bool) (g f' : XF) (j : Nat)
    (hg : post ⟨T.reverse ++ [(1, 4)], y⟩ = some g) (hj : sIter j g = some f')
    (hn : ∀ i h, i < j → sIter i g = some h → ¬ Ovf h) :
    (∃ T', In (cost 0 T) f' T') ∨
      ∃ i h, i < j ∧ sIter i g = some h ∧ cap T + ends 0 T - inner 0 T - 2 ≤ cap h.gs := by
  rw [← cost_eq]
  exact grow _ j g f' T (grow_start T hT y g hg) hj hn

end U89727.Grow
