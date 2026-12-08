import Groups

/-!
# The pass of 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA on group tapes, for every tape of groups

At a *B-right moment* the head, in state B, stands on the blank cell just right of the tape, and the tape is a list
of groups `p.q` (the word `(01)^p (11)^q`) followed by the end `e.0` (the word `(01)^e`).  One pass (to the next
B-right moment) is a carry that starts at the end and runs left over the *passing* groups (`p ≥ 1`, `q ≥ 2`,
`q mod 3 ≠ 1`), converting each, and stops at the first *turning* group (`p ≥ 2`, `q mod 3 = 1`) or at the blank
left of the tape; the head then runs back right, restoring every converted group `p.q` as the groups
`2.(p+1) 2.1^(q/3-1)` (`q ≡ 0`) or `2.p 2.1^(q/3)` (`q ≡ 2`), and rewrites the end.  `pass_sound` proves that the
machine does exactly what `pass` computes, for every list of groups.  `pass` returns `none` in the cases it does
not cover: the carry reaching a group `1.q` with `q ≡ 1 (mod 3)` (the overflow), and groups with `p = 0` or `q = 0`.
-/

namespace H89727

open TM

def isPass (g : Grp) : Bool := decide (1 ≤ g.1) && decide (2 ≤ g.2) && decide (g.2 % 3 ≠ 1)

def Cv (g : Grp) (R : Tape) : Tape := if g.2 % 3 = 0 then CvA g.1 (g.2 / 3) R else CvB g.1 (g.2 / 3) R

/-- What a converted passing group is restored to (nearest group first). -/
def Rs (g : Grp) : List Grp :=
  if g.2 % 3 = 0 then List.replicate (g.2 / 3 - 1) (2, 1) ++ [(2, g.1 + 1)]
  else List.replicate (g.2 / 3) (2, 1) ++ [(2, g.1)]

/-- The same, merged with the turning group on its left, which has `P` pairs `01`. -/
def MRs (g : Grp) (P : Nat) : List Grp :=
  if g.2 % 3 = 0 then List.replicate (g.2 / 3 - 1) (2, 1) ++ [(P, g.1 + 3)]
  else List.replicate (g.2 / 3) (2, 1) ++ [(P, g.1 + 2)]

def CvL : List Grp → Tape → Tape
  | [], R => R
  | g :: gs, R => CvL gs (Cv g R)

theorem isPass_iff (p q : Nat) : isPass (p, q) = true ↔ 1 ≤ p ∧ 2 ≤ q ∧ q % 3 ≠ 1 := by
  simp [isPass, and_assoc]

theorem carry_one (g : Grp) (hg : isPass g = true) (L R : Tape) :
    ∃ n, steps n ⟨G g L, app U1 R, .B⟩ = some ⟨L, app U1 (Cv g R), .B⟩ := by
  obtain ⟨p, q⟩ := g
  rw [isPass_iff] at hg
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  by_cases h0 : q % 3 = 0
  · obtain ⟨i, rfl⟩ : ∃ i, q = 3 * i + 3 := ⟨q / 3 - 1, by omega⟩
    have e : Cv (p + 1, 3 * i + 3) R = CvA (p + 1) (i + 1) R := by
      simp only [Cv]; rw [if_pos (by omega), show (3 * i + 3) / 3 = i + 1 by omega]
    rw [e]; exact carry_A p i L R
  · by_cases h2 : q = 2
    · subst h2
      have e : Cv (p + 1, 2) R = CvB (p + 1) 0 R := by simp only [Cv]; rw [if_neg (by omega)]
      rw [e]; exact carry_W p L R
    · obtain ⟨i, rfl⟩ : ∃ i, q = 3 * i + 5 := ⟨q / 3 - 1, by omega⟩
      have e : Cv (p + 1, 3 * i + 5) R = CvB (p + 1) (i + 1) R := by
        simp only [Cv]; rw [if_neg (by omega), show (3 * i + 5) / 3 = i + 1 by omega]
      rw [e]; exact carry_B p i L R

theorem ret_one (g : Grp) (hg : isPass g = true) (L R : Tape) :
    ∃ n, steps n ⟨app U0 L, Cv g R, .C⟩ = some ⟨app U0 (GL (Rs g) L), R, .C⟩ := by
  obtain ⟨p, q⟩ := g
  rw [isPass_iff] at hg
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  by_cases h0 : q % 3 = 0
  · obtain ⟨i, rfl⟩ : ∃ i, q = 3 * i + 3 := ⟨q / 3 - 1, by omega⟩
    have e : Cv (p + 1, 3 * i + 3) R = CvA (p + 1) (i + 1) R := by
      simp only [Cv]; rw [if_pos (by omega), show (3 * i + 3) / 3 = i + 1 by omega]
    have e2 : Rs (p + 1, 3 * i + 3) = List.replicate i (2, 1) ++ [(2, p + 2)] := by
      simp only [Rs]; rw [if_pos (by omega), show (3 * i + 3) / 3 - 1 = i by omega]
    rw [e, e2]; exact ret_A p i L R
  · obtain ⟨i, rfl⟩ : ∃ i, q = 3 * i + 2 := ⟨q / 3, by omega⟩
    have e : Cv (p + 1, 3 * i + 2) R = CvB (p + 1) i R := by
      simp only [Cv]; rw [if_neg (by omega), show (3 * i + 2) / 3 = i by omega]
    have e2 : Rs (p + 1, 3 * i + 2) = List.replicate i (2, 1) ++ [(2, p + 1)] := by
      simp only [Rs]; rw [if_neg (by omega), show (3 * i + 2) / 3 = i by omega]
    rw [e, e2]; exact ret_B p i L R

theorem merge_one (g : Grp) (hg : isPass g = true) (P : Nat) (L R : Tape) :
    ∃ n, steps n ⟨app [true, true, true] (rep P [true, false] L), Cv g R, .E⟩ = some ⟨app U0 (GL (MRs g P) L), R, .C⟩ := by
  obtain ⟨p, q⟩ := g
  rw [isPass_iff] at hg
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  by_cases h0 : q % 3 = 0
  · obtain ⟨i, rfl⟩ : ∃ i, q = 3 * i + 3 := ⟨q / 3 - 1, by omega⟩
    have e : Cv (p + 1, 3 * i + 3) R = CvA (p + 1) (i + 1) R := by
      simp only [Cv]; rw [if_pos (by omega), show (3 * i + 3) / 3 = i + 1 by omega]
    have e2 : MRs (p + 1, 3 * i + 3) P = List.replicate i (2, 1) ++ [(P, p + 4)] := by
      simp only [MRs]; rw [if_pos (by omega), show (3 * i + 3) / 3 - 1 = i by omega]
    rw [e, e2]; exact merge_A p i P L R
  · obtain ⟨i, rfl⟩ : ∃ i, q = 3 * i + 2 := ⟨q / 3, by omega⟩
    have e : Cv (p + 1, 3 * i + 2) R = CvB (p + 1) i R := by
      simp only [Cv]; rw [if_neg (by omega), show (3 * i + 2) / 3 = i by omega]
    have e2 : MRs (p + 1, 3 * i + 2) P = List.replicate i (2, 1) ++ [(P, p + 3)] := by
      simp only [MRs]; rw [if_neg (by omega), show (3 * i + 2) / 3 = i by omega]
    rw [e, e2]; exact merge_B p i P L R

theorem carry_list (ts : List Grp) (h : ∀ g ∈ ts, isPass g = true) (L R : Tape) :
    ∃ n, steps n ⟨GL ts L, app U1 R, .B⟩ = some ⟨L, app U1 (CvL ts R), .B⟩ := by
  induction ts generalizing R with
  | nil => exact ⟨0, rfl⟩
  | cons g ts ih =>
    obtain ⟨n1, h1⟩ := carry_one g (h g (by simp)) (GL ts L) R
    obtain ⟨n2, h2⟩ := ih (fun x hx => h x (by simp [hx])) (Cv g R)
    exact ⟨_, steps_seq trans h1 h2⟩

theorem ret_list (ts : List Grp) (h : ∀ g ∈ ts, isPass g = true) (X R : Tape) :
    ∃ n, steps n ⟨app U0 X, CvL ts R, .C⟩ = some ⟨app U0 (GL (ts.flatMap Rs) X), R, .C⟩ := by
  induction ts generalizing R with
  | nil => exact ⟨0, rfl⟩
  | cons g ts ih =>
    obtain ⟨n1, h1⟩ := ih (fun x hx => h x (by simp [hx])) (Cv g R)
    obtain ⟨n2, h2⟩ := ret_one g (h g (by simp)) (GL (ts.flatMap Rs) X) R
    rw [List.flatMap_cons, GL_append]; exact ⟨_, steps_seq trans h1 h2⟩

theorem CvL_snoc (ts : List Grp) (g : Grp) (R : Tape) : CvL (ts ++ [g]) R = Cv g (CvL ts R) := by
  induction ts generalizing R with
  | nil => rfl
  | cons x ts ih => exact ih (Cv x R)

/-! ## The ends -/

/-- The converted end: what the right side holds after the end `e.0` has been crossed. -/
def endR (e : Nat) : Tape := if e = 1 then blank else rep (e - 1) [false, true] blank

theorem start_e (e : Nat) (he : 1 ≤ e) (L : Tape) :
    ∃ n, 0 < n ∧ steps n ⟨rep e [true, false] L, blank, .B⟩ = some ⟨L, app U1 (endR e), .B⟩ := by
  by_cases h1 : e = 1
  · subst h1; simpa [endR] using start_1 L
  · obtain ⟨p, rfl⟩ : ∃ p, e = p + 2 := ⟨e - 2, by omega⟩
    have : endR (p + 2) = rep (p + 1) [false, true] blank := by simp [endR]
    rw [this]; exact start_P p L

/-- The end after a pass that does not merge with it: `1.0` becomes `3.0`, `e.0` becomes `2.(e-1) 1.0`. -/
def newEnd (e : Nat) (gs : List Grp) : Nat × List Grp := if e = 1 then (3, gs) else (1, (2, e - 1) :: gs)

theorem fin_e (e : Nat) (he : 1 ≤ e) (gs : List Grp) (L : Tape) :
    ∃ n, steps n ⟨app U0 (GL gs L), endR e, .C⟩ =
      some ⟨rep (newEnd e gs).1 [true, false] (GL (newEnd e gs).2 L), blank, .B⟩ := by
  by_cases h1 : e = 1
  · subst h1; simpa [endR, newEnd] using fin_1 (GL gs L)
  · obtain ⟨p, rfl⟩ : ∃ p, e = p + 2 := ⟨e - 2, by omega⟩
    have : endR (p + 2) = rep (p + 1) [false, true] blank := by simp [endR]
    have h2 : newEnd (p + 2) gs = (1, (2, p + 1) :: gs) := by simp [newEnd]
    rw [this, h2]; exact fin_P p (GL gs L)

/-- A turn at `b`-like group right next to the end merges with the end. -/
def mEnd (e : Nat) : Nat := if e = 1 then 2 else e + 1

theorem mergeEnd_e (e : Nat) (he : 1 ≤ e) (P : Nat) (L : Tape) :
    ∃ n, steps n ⟨app [true, true, true] (rep P [true, false] L), endR e, .E⟩ =
      some ⟨rep 1 [true, false] (G (P, mEnd e) L), blank, .B⟩ := by
  by_cases h1 : e = 1
  · subst h1; simpa [endR, mEnd] using mergeEnd_1 P L
  · obtain ⟨p, rfl⟩ : ∃ p, e = p + 2 := ⟨e - 2, by omega⟩
    have : endR (p + 2) = rep (p + 1) [false, true] blank := by simp [endR]
    have h2 : mEnd (p + 2) = p + 3 := by simp [mEnd]
    rw [this, h2]; exact mergeEnd_P p P L

/-! ## One pass -/

/-- A frame: the end `e.0` and the groups (nearest the end first), at a B-right moment. -/
structure Frame where
  e : Nat
  gs : List Grp
  deriving DecidableEq, Repr

def Frame.cfg (f : Frame) : Config := ⟨rep f.e [true, false] (GL f.gs blank), blank, .B⟩

/-- The list without its last element, and that element. -/
def splitLast : List Grp → Option (List Grp × Grp)
  | [] => none
  | [g] => some ([], g)
  | g :: h :: gs => (splitLast (h :: gs)).map (fun x => (g :: x.1, x.2))

theorem splitLast_eq : ∀ (l a : List Grp) (g : Grp), splitLast l = some (a, g) → l = a ++ [g]
  | [], _, _, h => by simp [splitLast] at h
  | [x], a, g, h => by simp [splitLast] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | x :: y :: gs, a, g, h => by
    simp only [splitLast, Option.map_eq_some_iff] at h
    obtain ⟨⟨a', g'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rw [splitLast_eq (y :: gs) a' g' h1]; rfl

theorem splitLast_none : ∀ (l : List Grp), splitLast l = none → l = []
  | [], _ => rfl
  | [x], h => by simp [splitLast] at h
  | x :: y :: gs, h => by
    simp only [splitLast, Option.map_eq_none_iff] at h
    exact absurd (splitLast_none _ h) (by simp)

/-- The turn: `some (inl out)` for a turn in state C with the groups `out` left behind, `some (inr (P, rest))` for
a turn in state E (a group `p.1`, or the blank left of the tape) that merges with the group on its right. -/
def turn : List Grp → Option (List Grp ⊕ (Nat × List Grp))
  | [] => some (.inr (1, []))
  | (p, q) :: rest =>
    if 2 ≤ p ∧ q = 1 then some (.inr (p + 1, rest))
    else if 2 ≤ p ∧ 4 ≤ q ∧ q % 3 = 1 then some (.inl (List.replicate ((q - 4) / 3) (2, 1) ++ [(p + 1, 3)] ++ rest))
    else none

def pass (f : Frame) : Option Frame :=
  if f.e = 0 then none else
  let pre := f.gs.takeWhile isPass
  let rest := f.gs.dropWhile isPass
  match turn rest with
  | none => none
  | some (.inl out) =>
    let n := newEnd f.e (pre.flatMap Rs ++ out)
    some ⟨n.1, n.2⟩
  | some (.inr (P, r)) =>
    match splitLast pre with
    | none => some ⟨1, (P, mEnd f.e) :: r⟩
    | some (a, g) =>
      let n := newEnd f.e (a.flatMap Rs ++ MRs g P ++ r)
      some ⟨n.1, n.2⟩

theorem turn_C_sound (rest out : List Grp) (h : turn rest = some (.inl out)) (R : Tape) :
    ∃ n, steps n ⟨GL rest blank, app U1 R, .B⟩ = some ⟨app U0 (GL out blank), R, .C⟩ := by
  match rest, h with
  | (p, q) :: r, h =>
    simp only [turn] at h
    split at h
    · simp at h
    · split at h
      · rename_i hc
        simp only [Option.some.injEq, Sum.inl.injEq] at h
        subst h
        obtain ⟨p, rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
        obtain ⟨i, rfl⟩ : ∃ i, q = 3 * i + 4 := ⟨(q - 4) / 3, by omega⟩
        rw [show (3 * i + 4 - 4) / 3 = i by omega, show p + 2 + 1 = p + 3 by omega, GL_append]
        exact turn_C p i (GL r blank) R
      · simp at h

theorem turn_E_sound (rest r : List Grp) (P : Nat) (h : turn rest = some (.inr (P, r))) (R : Tape) :
    ∃ n, steps n ⟨GL rest blank, app U1 R, .B⟩ =
      some ⟨app [true, true, true] (rep P [true, false] (GL r blank)), R, .E⟩ := by
  match rest, h with
  | [], h =>
    simp only [turn, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact bounce R
  | (p, q) :: r', h =>
    simp only [turn] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨p, rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
      rw [hc.2]
      exact turn_E p (GL r' blank) R
    · split at h <;> simp at h

theorem mem_takeWhile {p : Grp → Bool} : ∀ {l : List Grp} {g : Grp}, g ∈ l.takeWhile p → p g = true
  | [], _, h => by simp at h
  | x :: l, g, h => by
    simp only [List.takeWhile_cons] at h
    split at h
    · rename_i hx
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact hx
      · exact mem_takeWhile h
    · simp at h

theorem pass_sound (f f' : Frame) (h : pass f = some f') : ∃ n, 0 < n ∧ steps n f.cfg = some f'.cfg := by
  obtain ⟨e, gs⟩ := f
  simp only [pass] at h
  split at h
  · simp at h
  rename_i he0
  have he : 1 ≤ e := by omega
  have hsplit : gs = gs.takeWhile isPass ++ gs.dropWhile isPass := (List.takeWhile_append_dropWhile).symm
  have hpre : ∀ g ∈ gs.takeWhile isPass, isPass g = true := fun g hg => mem_takeWhile hg
  generalize gs.takeWhile isPass = pre at *
  generalize gs.dropWhile isPass = rest at *
  subst hsplit
  obtain ⟨n0, hn0, h0⟩ := start_e e he (GL (pre ++ rest) blank)
  obtain ⟨n1, h1⟩ := carry_list pre hpre (GL rest blank) (endR e)
  rw [GL_append] at h0
  have h01 := steps_seq trans h0 h1
  -- from here on, n0 + n1 + ... is positive
  suffices hs : ∃ m, steps m ⟨GL rest blank, app U1 (CvL pre (endR e)), .B⟩ = some f'.cfg by
    obtain ⟨m, hm⟩ := hs
    refine ⟨n0 + n1 + m, by omega, steps_seq trans ?_ hm⟩
    simp only [Frame.cfg, GL_append]; exact h01
  split at h
  · simp at h
  · rename_i out hturn
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨m1, hm1⟩ := turn_C_sound rest out hturn (CvL pre (endR e))
    obtain ⟨m2, hm2⟩ := ret_list pre hpre (GL out blank) (endR e)
    obtain ⟨m3, hm3⟩ := fin_e e he (pre.flatMap Rs ++ out) blank
    rw [GL_append] at hm3
    exact ⟨_, steps_seq trans hm1 (steps_seq trans hm2 hm3)⟩
  · rename_i P r hturn
    obtain ⟨m1, hm1⟩ := turn_E_sound rest r P hturn (CvL pre (endR e))
    split at h
    · rename_i hsl
      have := splitLast_none pre hsl
      subst this
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨m2, hm2⟩ := mergeEnd_e e he P (GL r blank)
      exact ⟨_, steps_seq trans hm1 hm2⟩
    · rename_i a g hsl
      have hpa := splitLast_eq pre a g hsl
      subst hpa
      simp only [Option.some.injEq] at h
      subst h
      have hg : isPass g = true := hpre g (by simp)
      have ha : ∀ x ∈ a, isPass x = true := fun x hx => hpre x (by simp [hx])
      rw [CvL_snoc] at hm1
      obtain ⟨m2, hm2⟩ := merge_one g hg P (GL r blank) (CvL a (endR e))
      obtain ⟨m3, hm3⟩ := ret_list a ha (GL (MRs g P) (GL r blank)) (endR e)
      obtain ⟨m4, hm4⟩ := fin_e e he (a.flatMap Rs ++ MRs g P ++ r) blank
      rw [GL_append, GL_append] at hm4
      rw [CvL_snoc]
      exact ⟨_, steps_seq trans hm1 (steps_seq trans hm2 (steps_seq trans hm3 hm4))⟩

end H89727
