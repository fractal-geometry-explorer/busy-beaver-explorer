import Laws

/-!
# The code of the tape: carries do not change it, and one round rewrites it letter by letter

Write every group `p.q` other than `p.1` as one letter, `p + q - 1` mod 3: 0 = W, 1 = w (`2.3`), 2 = P (`3.3`).  A group `p.1` is no
letter; it adds `p + 1` to the next letter towards the head, so `2.1` does nothing.  A digit alone (`2.5`, `4.3`, `3.4`) looks
like a W, a digit in a wall like the wall.  Then:

* `core_code`: a pass that turns inside the groups does not change the code at all.
* `code_epoch`: when an old tape `T` of the usual tokens is used up, the code of the groups begins with `tau T`, and it stays so up
  to the next overflow.  `tau` is a machine that reads `T` one token at a time and has six states (`sC`).  So the next tape is
  known exactly, up to the places of its digits, without following a single carry.
* `stretch`: on a stretch of clusters of w and P that end in w, with at least two W's between them, every cluster gains one w in
  front and every gap loses two W's.  `touch`: two such clusters with one W between them join, with a P in the middle.
-/

namespace U89727.Code

open TM U89727 GroupPot ReadCert Grow Runs

/-! ## The code -/

/-- Letters written by the groups `a` (farthest first) and what is then added to the next one, if `e` is added at first. -/
def em : List Grp → Nat → List Nat × Nat
  | [], e => ([], e)
  | g :: a, e =>
    if g.1 ≤ 1 then ([], 0)
    else if g.2 = 1 then ((em a e).1, ((em a e).2 + g.1 + 1) % 3)
    else ((em a e).1 ++ [(g.1 + g.2 - 1 + (em a e).2) % 3], 0)

/-- **The code** of a list of groups, farthest letter first. -/
def code (gs : List Grp) : List Nat := (em gs 0).1

theorem em_append : ∀ (a t : List Grp) (e : Nat), a.all cl = true →
    em (a ++ t) e = ((em t e).1 ++ (em a (em t e).2).1, (em a (em t e).2).2)
  | [], t, e, _ => by simp [em]
  | g :: a, t, e, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have h2 := cl_two h.1
    simp only [List.cons_append, em, show ¬ g.1 ≤ 1 by omega, ite_false, em_append a t e h.2]
    split <;> simp

theorem em_lt : ∀ (gs : List Grp) (e : Nat), e < 3 → (em gs e).2 < 3
  | [], _, h => h
  | g :: t, e, _ => by unfold em; split <;> (try split) <;> simp only <;> omega

def okE (g : Grp) : Bool :=
  !cl g || (List.range 3).all fun e =>
    if isPass g then em (Rs g) e == em [g] e && (List.range 6).all fun P => em (MRs g (P + 3)) e == em [g, (P + 2, 1)] e
    else !(decide (4 ≤ g.2) && g.2 % 3 == 1) || em (cturn g) e == em [g] e

theorem all_E : table.all okE = true := by decide +kernel

/-- **A carry does not change the code.** -/
theorem core_em : ∀ gs o : List Grp, gc gs = true → far4 gs = true → core gs = some o → em o 0 = em gs 0
  | [], _, h, _, _ => by simp [gc] at h
  | g :: t, o, hG, h4, h => by
    simp only [far4, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h4
    rcases gc_cases hG with ⟨rfl, hf⟩ | ⟨hT, hGt⟩
    · obtain ⟨p, q⟩ := g
      simp only [isFar, Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨rfl, hq⟩, -⟩ := hf
      by_cases hp : isPass (1, q) = true
      · rcases core_split _ _ _ hp h with ⟨o', ho, -⟩ | ⟨-, rfl⟩ | ⟨p, r, hh, -⟩
        · simp [core, turn, splitLast] at ho
        · have : q = 2 ∨ q = 3 ∨ q = 4 := by omega
          rcases this with rfl | rfl | rfl
          · rfl
          · rfl
          · cases hp
        · cases hh
      · have hp' : isPass (1, q) = false := by simpa using hp
        simp [core, hp', turn] at h
    · have hc := List.all_eq_true.mp all_E g (mem_table (cl_inT hT))
      have hcl := List.all_eq_true.mp all_cl g (mem_table (cl_inT hT))
      by_cases hp : isPass g = true
      · simp only [okCl, hT, hp, Bool.not_true, Bool.false_or, ite_true, Bool.and_eq_true] at hcl
        simp only [okE, hT, hp, Bool.not_true, Bool.false_or, ite_true] at hc
        rcases core_split _ _ _ hp h with ⟨o', ho, rfl⟩ | ⟨rfl, -⟩ | ⟨p, r, rfl, hp2, rfl⟩
        · have := List.all_eq_true.mp hc _ (List.mem_range.mpr (em_lt t 0 (by omega)))
          simp only [Bool.and_eq_true, beq_iff_eq] at this
          rw [em_append _ _ _ hcl.1, core_em t o' hGt h4.2 ho, this.1, ← List.singleton_append (l := t),
            em_append [g] t 0 (by simp [hT])]
        · simp [gc] at hGt
        · obtain ⟨h2, hp7, h3⟩ := cl_of_p1 hGt
          have hm := List.all_eq_true.mp hcl.2 (p - 2) (List.mem_range.mpr (by omega))
          rw [show p - 2 + 3 = p + 1 by omega] at hm
          have := List.all_eq_true.mp hc _ (List.mem_range.mpr (em_lt r 0 (by omega)))
          simp only [Bool.and_eq_true, beq_iff_eq] at this
          have := List.all_eq_true.mp this.2 (p - 2) (List.mem_range.mpr (by omega))
          rw [show p - 2 + 3 = p + 1 by omega, show p - 2 + 2 = p by omega] at this
          simp only [beq_iff_eq] at this
          rw [em_append _ _ _ hm, this, show g :: (p, 1) :: r = [g, (p, 1)] ++ r from rfl,
            em_append [g, (p, 1)] r 0 (by simp [hT, h2])]
      · have hp' : isPass g = false := by simpa using hp
        obtain ⟨rfl, hq4, hq3⟩ := core_nonpass hp' h
        simp only [okCl, hT, hp', hq4, hq3, decide_true, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
          Bool.false_eq_true, ite_false] at hcl
        simp only [okE, hT, hp', hq4, hq3, decide_true, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
          Bool.false_eq_true, ite_false] at hc
        have := List.all_eq_true.mp hc _ (List.mem_range.mpr (em_lt t 0 (by omega)))
        simp only [beq_iff_eq] at this
        rw [em_append _ _ _ hcl, this, ← List.singleton_append (l := t), em_append [g] t 0 (by simp [hT])]

theorem core_code {gs o : List Grp} (hG : gc gs = true) (h4 : far4 gs = true) (h : core gs = some o) : code o = code gs := by
  unfold code; rw [core_em _ _ hG h4 h]

/-! ## The machine that writes the next code -/

/-- Words, joined by `+`. -/
def Word := List Nat
instance : Add Word := ⟨List.append⟩
instance : Zero Word := ⟨([] : List Nat)⟩
theorem word_assoc (x y z : Word) : x + y + z = x + (y + z) := List.append_assoc x y z

/-- State `2 r + o`: `r` is the next letter, `o = 1` if a W only raises it.  A W or a (`2.5`) raises the letter (`o = 1`), or writes
the letter below it and leaves 1; any other token writes the letter and leaves its own, `o = 0` only after a `3.3`. -/
def sC : Aut Word := fun l t =>
  if t = Runs.W ∨ t = (2, 5) then
    let o := if t = (2, 5) then 1 else 0
    if l % 2 = 1 then (2 * ((l / 2 + 1) % 3) + o, ([] : List Nat)) else (2 + o, [(l / 2 + 2) % 3])
  else (2 * ((t.1 + t.2 - 1) % 3) + if t = (3, 3) then 0 else 1, [l / 2 % 3])

theorem sC_lt (l : Nat) (t : Grp) : (sC l t).1 < 10 := by unfold sC; simp only; (repeat' split) <;> simp only <;> omega

/-- The word that the machine writes on `T` from the class `l`. -/
def wr (l : Nat) (T : List Grp) : List Nat := tot (M := Word) sC l T

/-- **What one round makes of the old tape `T`** (farthest first). -/
def tau (T : List Grp) : List Nat := wr 1 T

abbrev TabC := List (((Nat × List Bool × Nat × Nat) × Nat) × List Nat)
/-- Rows: as in `Runs.tab`, then what is added to the next letter; and the letters that the machine is ahead of the groups. -/
def lk (tab : TabC) (s : (Nat × List Bool × Nat × Nat) × Nat) : Option (List Nat) := (tab.find? fun r => r.1 == s).map (·.2)

/-- `e` is added first, `s` are the letters that the machine is ahead, `l0` is the class before the reading.  Once the tokens are used
up (`l ≥ 10`), only the letters of the machine have to be there, and more may follow. -/
def fin (tab : TabC) (l0 e : Nat) (s : List Nat) (E : Bool) (a : List Grp) (p : Nat) (b : List Bool) (l : Nat) (w : List Nat) : Bool :=
  !(E && a.isEmpty) && a.all cl && match lk tab ((p, b, frt a, l), if l < 10 then (em a e).2 else 0) with
    | some h => if l < 10 then decide (l0 < 10) && (em a e).1 ++ h == s ++ w else decide (10 ≤ l0) || (s ++ w).isPrefixOf (em a e).1
    | none => false

def row (tab : TabC) (s : ((Nat × List Bool × Nat × Nat) × Nat) × List Nat) : Bool :=
  let y := repw s.1.1.1 [true, false] ++ s.1.1.2.1
  let fr := s.1.1.2.2.1
  let l := s.1.1.2.2.2
  (decide (2 ≤ fr) || ck sC (fin tab l s.1.2 s.2 false) 60 2 0 [] y l 0) &&
  (fr == 1 || ck sC (fin tab l ((s.1.2 + 2 * ((if fr = 0 then 2 else fr) + 1)) % 3) s.2 true) 60
    (if fr = 0 then 3 else fr + 1) 2 [] y l 0) && decide (s.2.length ≤ 1)

def tab : TabC :=
  [(((0, [], 1, 10), 0), []),
   (((0, [], 1, 11), 0), []),
   (((0, [], 2, 10), 0), []),
   (((0, [], 2, 11), 0), []),
   (((0, [], 4, 10), 0), []),
   (((0, [], 4, 11), 0), []),
   (((0, [], 5, 10), 0), []),
   (((0, [], 5, 11), 0), []),
   (((0, [], 6, 10), 0), []),
   (((0, [], 6, 11), 0), []),
   (((0, [false, false, true, false], 1, 4), 0), []),
   (((0, [false, false, true, false], 2, 4), 0), []),
   (((0, [false, false, true, false], 4, 2), 2), []),
   (((0, [false, false, true, false], 5, 0), 1), []),
   (((0, [false, false, true, false], 5, 2), 2), []),
   (((0, [false, false, true, false], 5, 4), 0), []),
   (((0, [false, false, true, false], 6, 0), 1), []),
   (((0, [false, false, true, false, false, true, false, false, true, false], 1, 5), 0), []),
   (((0, [false, false, true, false, false, true, false, false, true, false], 2, 5), 0), []),
   (((0, [false, false, true, false, false, true, false, false, true, false], 4, 3), 2), []),
   (((0, [false, false, true, false, false, true, false, false, true, false], 5, 1), 1), []),
   (((0, [false, false, true, false, false, true, false, false, true, false], 5, 3), 2), []),
   (((0, [false, false, true, false, false, true, false, false, true, false], 5, 5), 0), []),
   (((0, [false, false, true, false, false, true, false, false, true, false], 6, 1), 1), []),
   (((0, [false, true, false, false, true, false], 1, 1), 0), []),
   (((0, [false, true, false, false, true, false], 2, 3), 0), [1]),
   (((0, [false, true, false, false, true, false], 4, 3), 2), [0]),
   (((0, [false, true, false, false, true, false], 5, 3), 0), [1]),
   (((0, [false, true, false, false, true, false], 5, 3), 1), [2]),
   (((0, [false, true, false, false, true, false], 5, 3), 2), [0]),
   (((0, [false, true, false, false, true, false], 6, 3), 1), [2]),
   (((0, [false, true, false, false, true, false, false, true, false, false, true, false], 2, 3), 0), [1]),
   (((0, [false, true, false, false, true, false, false, true, false, false, true, false], 4, 3), 2), [0]),
   (((0, [false, true, false, false, true, false, false, true, false, false, true, false], 5, 3), 0), [1]),
   (((0, [false, true, false, false, true, false, false, true, false, false, true, false], 5, 3), 1), [2]),
   (((0, [false, true, false, false, true, false, false, true, false, false, true, false], 5, 3), 2), [0]),
   (((0, [false, true, false, false, true, false, false, true, false, false, true, false], 6, 3), 1), [2]),
   (((0, [false, true, false, true, false, false, true, false], 2, 4), 0), [1]),
   (((0, [false, true, false, true, false, false, true, false], 4, 4), 2), [0]),
   (((0, [false, true, false, true, false, false, true, false], 5, 4), 0), [1]),
   (((0, [false, true, false, true, false, false, true, false], 5, 4), 1), [2]),
   (((0, [false, true, false, true, false, false, true, false], 5, 4), 2), [0]),
   (((0, [false, true, false, true, false, false, true, false], 6, 4), 1), [2]),
   (((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 2, 5), 0), [1]),
   (((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 4, 5), 2), [0]),
   (((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 5, 5), 0), [1]),
   (((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 5, 5), 1), [2]),
   (((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 5, 5), 2), [0]),
   (((0, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 6, 5), 1), [2]),
   (((0, [false, true, false, true, false, true, false, false, true, false], 2, 1), 0), [1]),
   (((0, [false, true, false, true, false, true, false, false, true, false], 4, 1), 2), [0]),
   (((0, [false, true, false, true, false, true, false, false, true, false], 5, 1), 0), [1]),
   (((0, [false, true, false, true, false, true, false, false, true, false], 5, 1), 1), [2]),
   (((0, [false, true, false, true, false, true, false, false, true, false], 5, 1), 2), [0]),
   (((0, [false, true, false, true, false, true, false, false, true, false], 6, 1), 1), [2]),
   (((2, [], 0, 10), 0), []),
   (((2, [], 0, 11), 0), []),
   (((3, [], 1, 10), 0), []),
   (((3, [], 1, 11), 0), []),
   (((3, [], 3, 10), 0), []),
   (((3, [], 3, 11), 0), []),
   (((3, [], 5, 10), 0), []),
   (((3, [], 5, 11), 0), []),
   (((3, [], 6, 10), 0), []),
   (((3, [], 6, 11), 0), []),
   (((3, [], 7, 10), 0), []),
   (((3, [], 7, 11), 0), []),
   (((3, [false, false, true, false], 1, 2), 0), [0]),
   (((3, [false, false, true, false], 3, 2), 1), [1]),
   (((3, [false, false, true, false], 5, 2), 0), [0]),
   (((3, [false, false, true, false], 6, 2), 0), [0]),
   (((3, [false, false, true, false], 6, 2), 1), [1]),
   (((3, [false, false, true, false], 6, 2), 2), [2]),
   (((3, [false, false, true, false], 7, 2), 2), [2]),
   (((3, [false, false, true, false, false, true, false, false, true, false], 1, 3), 0), [0]),
   (((3, [false, false, true, false, false, true, false, false, true, false], 3, 3), 1), [1]),
   (((3, [false, false, true, false, false, true, false, false, true, false], 5, 3), 0), [0]),
   (((3, [false, false, true, false, false, true, false, false, true, false], 6, 3), 0), [0]),
   (((3, [false, false, true, false, false, true, false, false, true, false], 6, 3), 1), [1]),
   (((3, [false, false, true, false, false, true, false, false, true, false], 6, 3), 2), [2]),
   (((3, [false, false, true, false, false, true, false, false, true, false], 7, 3), 2), [2]),
   (((3, [false, true, false, false, true, false], 1, 3), 0), [1]),
   (((3, [false, true, false, false, true, false], 3, 3), 1), [2]),
   (((3, [false, true, false, false, true, false], 5, 3), 0), [1]),
   (((3, [false, true, false, false, true, false], 6, 3), 0), [1]),
   (((3, [false, true, false, false, true, false], 6, 3), 1), [2]),
   (((3, [false, true, false, false, true, false], 6, 3), 2), [0]),
   (((3, [false, true, false, false, true, false], 7, 3), 2), [0]),
   (((3, [false, true, false, false, true, false, false, true, false, false, true, false], 1, 3), 0), [1]),
   (((3, [false, true, false, false, true, false, false, true, false, false, true, false], 3, 3), 1), [2]),
   (((3, [false, true, false, false, true, false, false, true, false, false, true, false], 5, 3), 0), [1]),
   (((3, [false, true, false, false, true, false, false, true, false, false, true, false], 6, 3), 0), [1]),
   (((3, [false, true, false, false, true, false, false, true, false, false, true, false], 6, 3), 1), [2]),
   (((3, [false, true, false, false, true, false, false, true, false, false, true, false], 6, 3), 2), [0]),
   (((3, [false, true, false, false, true, false, false, true, false, false, true, false], 7, 3), 2), [0]),
   (((3, [false, true, false, true, false, false, true, false], 1, 4), 0), [1]),
   (((3, [false, true, false, true, false, false, true, false], 3, 4), 1), [2]),
   (((3, [false, true, false, true, false, false, true, false], 5, 4), 0), [1]),
   (((3, [false, true, false, true, false, false, true, false], 6, 4), 0), [1]),
   (((3, [false, true, false, true, false, false, true, false], 6, 4), 1), [2]),
   (((3, [false, true, false, true, false, false, true, false], 6, 4), 2), [0]),
   (((3, [false, true, false, true, false, false, true, false], 7, 4), 2), [0]),
   (((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 1, 5), 0), [1]),
   (((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 3, 5), 1), [2]),
   (((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 5, 5), 0), [1]),
   (((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 6, 5), 0), [1]),
   (((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 6, 5), 1), [2]),
   (((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 6, 5), 2), [0]),
   (((3, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 7, 5), 2), [0]),
   (((3, [false, true, false, true, false, true, false, false, true, false], 1, 1), 0), [1]),
   (((3, [false, true, false, true, false, true, false, false, true, false], 3, 1), 1), [2]),
   (((3, [false, true, false, true, false, true, false, false, true, false], 5, 1), 0), [1]),
   (((3, [false, true, false, true, false, true, false, false, true, false], 6, 1), 0), [1]),
   (((3, [false, true, false, true, false, true, false, false, true, false], 6, 1), 1), [2]),
   (((3, [false, true, false, true, false, true, false, false, true, false], 6, 1), 2), [0]),
   (((3, [false, true, false, true, false, true, false, false, true, false], 7, 1), 2), [0]),
   (((4, [], 0, 10), 0), []),
   (((4, [], 0, 11), 0), []),
   (((4, [false, false, true, false], 0, 2), 0), [1]),
   (((4, [false, false, true, false, false, true, false, false, true, false], 0, 3), 0), [1]),
   (((4, [false, true, false, false, true, false], 0, 3), 0), [2]),
   (((4, [false, true, false, false, true, false, false, true, false, false, true, false], 0, 3), 0), [2]),
   (((4, [false, true, false, true, false, false, true, false], 0, 4), 0), [2]),
   (((4, [false, true, false, true, false, false, true, false, false, true, false, false, true, false], 0, 5), 0), [2]),
   (((4, [false, true, false, true, false, true, false, false, true, false], 0, 1), 0), [2])]

theorem tab_ok : tab.all (row tab) = true := by decide +kernel

/-! ## A whole epoch -/

/-- A frame of the epoch; `c` is the word that the machine writes for the whole old tape. -/
def Fc (c : List Nat) (f : XF) (T : List Grp) : Prop :=
  ∃ m k p b fr l e h, lk tab ((p, b, fr, l), e) = some h ∧ pad f.y = repw p [false, true] ++ false :: (b ++ rst T m k) ∧
    Sd l T m k ∧ Grow.Good T ∧ gc f.gs = true ∧ far4 f.gs = true ∧
    (l < 10 → (em f.gs 0).2 = e ∧ c = code f.gs ++ h ++ wr l T) ∧ (10 ≤ l → c <+: code f.gs) ∧
    ((fr = 0 ∧ Fr2 f.gs) ∨ (fr = 1 ∧ ∀ p r, f.gs ≠ (p, 1) :: r) ∨ (2 ≤ fr ∧ ∃ t, f.gs = (fr, 1) :: t))

theorem lk_row {s : (Nat × List Bool × Nat × Nat) × Nat} {h : List Nat} (hs : lk tab s = some h) : row tab (s, h) = true := by
  simp only [lk, Option.map_eq_some_iff] at hs
  obtain ⟨r, hr, rfl⟩ := hs
  have h1 := List.mem_of_find?_eq_some hr
  have h2 := List.find?_some hr
  simp only [beq_iff_eq] at h2
  rw [← h2]; exact List.all_eq_true.mp tab_ok r h1

theorem fin_next {c s w : List Nat} {E : Bool} {a o : List Grp} {y b : List Bool} {p l l0 e m k : Nat} {T T0 : List Grp}
    (h : fin tab l0 e s E a p b l w = true) (hy : pad y = repw p [false, true] ++ false :: (b ++ rst T m k)) (hS : Sd l T m k)
    (hG : Grow.Good T) (ho : gc o = true) (h4 : far4 o = true) (hF : E = false → Fr2 o)
    (hw : w ++ wr l T = wr l0 T0)
    (hc : l0 < 10 → (em o 0).2 = e ∧ c = code o ++ s ++ wr l0 T0) (hc' : 10 ≤ l0 → c <+: code o) :
    Fc c ⟨a ++ o, y⟩ T := by
  simp only [fin, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  split at h3
  · rename_i h' hl
    refine ⟨m, k, p, b, frt a, l, _, h', hl, hy, hS, hG, gc_append h2 ho, far4_append h2 h4, fun hl => ?_, fun hl => ?_, ?_⟩
    · rw [ite_eq_left hl] at h3 ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
      obtain ⟨he, hc⟩ := hc h3.1
      simp only [code, em_append _ _ _ h2, he]
      refine ⟨trivial, ?_⟩
      rw [hc, ← hw, List.append_assoc (em o 0).1, h3.2]; simp only [code, List.append_assoc]
    · rw [ite_eq_right (by omega)] at h3
      have hT : T = [] := by
        rcases Nat.lt_or_ge l 11 with h | h
        · exact hS.2.1 (by omega)
        · exact (hS.2.2.1 (by have := hS.1; omega)).1
      rcases Nat.lt_or_ge l0 10 with h0 | h0
      · obtain ⟨he, hc⟩ := hc h0
        have h3 := List.isPrefixOf_iff_prefix.mp ((Bool.or_eq_true _ _ ▸ h3).resolve_left (by simp; omega))
        subst hT
        have hw : w = wr l0 T0 := by rw [← hw]; exact (List.append_nil w).symm
        simp only [code, em_append _ _ _ h2, he]
        rw [hc, ← hw, List.append_assoc]
        exact (List.prefix_append_right_inj _).mpr h3
      · simp only [code, em_append _ _ _ h2]
        exact (hc' h0).trans (List.prefix_append _ _)
    · cases a with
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

/-- **One pass.** -/
theorem fc_step {c : List Nat} {f f' : XF} {T : List Grp} (hI : Fc c f T) (hn : ¬ Ovf f) (hs : spass f = some f') :
    ∃ T', Fc c f' T' := by
  obtain ⟨m, k, p, b, fr, l, e, h, hl, hy, hS, hG, hg, h4, hc, hc', hfr⟩ := hI
  have hr := lk_row hl
  simp only [row, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
  obtain ⟨⟨hC, hE⟩, -⟩ := hr
  have hy' : pad f.y = false :: (repw p [true, false] ++ b ++ rst T m k) := by
    rw [hy, Grow.flip]; simp [List.append_assoc]
  rcases spass_split f f' hs hn with ⟨o, ho, hs⟩ | ⟨-, ⟨h0, -⟩ | ⟨p', r, hp', hgs, hs⟩⟩
  · have hf2 : fr < 2 := by
      rcases hfr with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, t, ht⟩
      · omega
      · omega
      · rw [ht] at ho
        have := core_nonpass (g := (fr, 1)) (by simp [isPass]) ho
        simp at this
    have hem := core_em _ _ hg h4 ho
    obtain ⟨-, -, h4o⟩ := up_core _ _ hg h4 ho
    obtain ⟨a, y, p1, b1, l1, w1, T1, m1, k1, e, e2, S, g, hw, hk⟩ :=
      ck_scan word_assoc sC sC_lt _ _ _ _ _ _ _ _ T m k hG hS (hC.resolve_left (by omega))
    simp only [scanC, hy', e, Option.map_some, Option.some.injEq] at hs
    rw [← hs]
    exact ⟨T1, fin_next hk e2 S g (core_gc _ _ hg ho) h4o (fun _ => core_fr2 ho) hw
      (by simpa only [code, hem] using hc) (by simpa only [code, hem] using hc')⟩
  · rw [h0] at hg; simp [gc] at hg
  · have hfr' : fr ≠ 1 ∧ p' = if fr = 0 then 2 else fr := by
      rcases hfr with ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, t, ht⟩
      · exact ⟨by omega, by rw [ite_eq_left h]; exact h2 _ _ hgs⟩
      · exact absurd hgs (h2 _ _)
      · rw [ht] at hgs
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hgs
        exact ⟨by omega, by rw [ite_eq_right (by omega)]; exact hgs.1.symm⟩
    have hE := hE.resolve_left hfr'.1
    rw [← hfr'.2, show (if fr = 0 then 3 else fr + 1) = p' + 1 by rw [hfr'.2]; split <;> omega] at hE
    rw [hgs] at hg h4
    have h4r : far4 r = true := by simp only [far4, List.all_cons, Bool.and_eq_true] at h4; exact h4.2
    have h3 := em_lt r 0 (by omega)
    have hem : em ((p', 1) :: r) 0 = ((em r 0).1, ((em r 0).2 + p' + 1) % 3) := by
      simp only [em, show ¬ p' ≤ 1 by omega, ite_false, ite_true]
    rw [hgs] at hc hc'
    simp only [code, hem] at hc hc'
    obtain ⟨a, y, p1, b1, l1, w1, T1, m1, k1, e, e2, S, g, hw, hk⟩ :=
      ck_scan word_assoc sC sC_lt _ _ _ _ _ _ _ _ T m k hG hS hE
    simp only [scanE, hy', e, Option.map_some] at hs
    rw [ite_eq_left (by omega), Option.some.injEq] at hs
    rw [← hs]
    exact ⟨T1, fin_next hk e2 S g (cl_of_p1 hg).2.2 h4r (fun h => by cases h) hw
      (fun h => ⟨by have := (hc h).1; omega, (hc h).2⟩) hc'⟩

theorem fc_all {c : List Nat} : ∀ (j : Nat) (g f : XF) (T : List Grp), Fc c g T → sIter j g = some f →
    (∀ i h, i < j → sIter i g = some h → ¬ Ovf h) → ∃ T', Fc c f T' := by
  intro j
  induction j with
  | zero => intro g f T h e _; cases e; exact ⟨T, h⟩
  | succ j ih =>
    intro g f T h e hn
    rw [sIter_snoc] at e
    cases e1 : sIter j g with
    | none => rw [e1] at e; cases e
    | some f1 =>
      rw [e1] at e
      obtain ⟨T1, h1⟩ := ih g f1 T h e1 fun i x hi => hn i x (by omega)
      exact fc_step h1 (hn j f1 (by omega) e1) e

/-- **One round, exactly.** From an overflow with the groups `1.4`, `T` (farthest first) over a used-up tape, up to the next one and
including it: a token is unread, or the code of the groups is `tau T`, except that its last letter may be missing or more
letters may follow. -/
theorem code_epoch (T : List Grp) (hG : Grow.Good T) (y : List Bool) (hu : usd y = true) (g f : XF) (j : Nat)
    (hg : post ⟨T.reverse ++ [(1, 4)], y⟩ = some g) (hj : sIter j g = some f)
    (hn : ∀ i h, i < j → sIter i g = some h → ¬ Ovf h) :
    Laws.Unread f ∨ (∃ x, x.length ≤ 1 ∧ tau T = code f.gs ++ x) ∨ tau T <+: code f.gs := by
  obtain ⟨m, k, h1, h2⟩ := fr_start T hG y hu g hg
  obtain ⟨T', m', k', p, b, fr, l, e, h, hl, hy, hS, hG', -, -, hc, hc', -⟩ := fc_all (c := tau T) j g f T
    ⟨m, k + 8, 0, [false, true, false, false, true, false], 1, 1, 0, [], by decide +kernel, h2,
      ⟨by omega, by simp, by simp, fun _ => by omega⟩, hG, by rw [h1]; rfl, by rw [h1]; rfl,
      fun _ => by rw [h1]; exact ⟨rfl, rfl⟩, fun h => by omega,
      Or.inr (Or.inl ⟨rfl, fun p r h => by rw [h1] at h; simp at h⟩)⟩ hj hn
  cases T' with
  | cons t T' => exact Or.inl ⟨p, b, t, T', m', k', hG' t List.mem_cons_self, hy⟩
  | nil =>
    refine Or.inr ?_
    have hr := lk_row hl
    simp only [row, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases Nat.lt_or_ge l 10 with h0 | h0
    · refine Or.inl ⟨h, hr.2, ?_⟩
      rw [(hc h0).2]; exact List.append_nil _
    · exact Or.inr (hc' h0)

/-! ## Stretches without digits -/

/-- The token of a letter. -/
def tk (x : Nat) : Grp := (if x = 2 then 3 else 2, if x = 0 then 2 else 3)
/-- A cluster of w and P that ends in w. -/
def Cl (C : List Nat) : Prop := ∃ C0, C = C0 ++ [1] ∧ ∀ x ∈ C0, x = 1 ∨ x = 2

/-- The class after reading `T`. -/
def go : Nat → List Grp → Nat
  | l, [] => l
  | l, t :: T => go (sC l t).1 T

def out (l : Nat) (t : Grp) : List Nat := (sC l t).2

theorem tot_app : ∀ (A B : List Grp) (l : Nat),
    wr l (A ++ B) = wr l A ++ wr (go l A) B
  | [], _, _ => rfl
  | t :: A, B, l => by
    show out l t ++ wr _ (A ++ B) = (out l t ++ wr _ A) ++ _
    rw [tot_app A B, List.append_assoc]; rfl

theorem go_app : ∀ (A B : List Grp) (l : Nat), go l (A ++ B) = go (go l A) B
  | [], _, _ => rfl
  | _ :: A, B, _ => go_app A B _

theorem go_W (r : Nat) : go 2 (List.replicate r Runs.W) = 2 := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih
theorem tot_W (r : Nat) : wr 2 (List.replicate r Runs.W) = List.replicate r 0 := by
  induction r with
  | zero => rfl
  | succ r ih => show (0 :: wr 2 (List.replicate r Runs.W)) = _; rw [ih]; rfl

theorem sC_w (l : Nat) : sC l (tk 1) = (3, [l / 2 % 3]) := by simp [sC, tk, Runs.W]; rfl
theorem sC_P (l : Nat) : sC l (tk 2) = (4, [l / 2 % 3]) := by simp [sC, tk, Runs.W]; rfl

theorem cl_read : ∀ (C : List Nat) (l : Nat), (∀ x ∈ C, x = 1 ∨ x = 2) →
    go l ((C ++ [1]).map tk) = 3 ∧ wr l ((C ++ [1]).map tk) = l / 2 % 3 :: C
  | [], l, _ => ⟨rfl, rfl⟩
  | x :: C, l, h => by
    have h1 := cl_read C (sC l (tk x)).1 fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨h1.1, ?_⟩
    show out l (tk x) ++ wr _ ((C ++ [1]).map tk) = _
    rw [h1.2]
    rcases h x List.mem_cons_self with rfl | rfl
    · simp only [out, sC_w]; rfl
    · simp only [out, sC_P]; rfl

/-- A cluster and `r + 2` W's, read after at least two W's: one w more in front, two W's less behind. -/
theorem block (C : List Nat) (hC : Cl C) (r : Nat) :
    go 2 (C.map tk ++ List.replicate (r + 2) Runs.W) = 2 ∧
    wr 2 (C.map tk ++ List.replicate (r + 2) Runs.W) = 1 :: C ++ List.replicate r 0 := by
  obtain ⟨C0, rfl, h⟩ := hC
  obtain ⟨h1, h2⟩ := cl_read C0 2 h
  refine ⟨by rw [go_app, h1]; exact go_W r, ?_⟩
  rw [tot_app, h1, h2]
  show 1 :: C0 ++ (1 :: wr 2 (List.replicate r Runs.W)) = _
  rw [tot_W]; simp

/-- A cluster and one W before the next cluster `C'`: they join, with a P (2) in the place of the W. -/
theorem touch (C C' : List Nat) (hC : Cl C) (hC' : Cl C') (r : Nat) :
    wr 2 (C.map tk ++ Runs.W :: (C'.map tk ++ List.replicate (r + 2) Runs.W)) =
      1 :: C.dropLast ++ 2 :: C' ++ List.replicate r 0 := by
  obtain ⟨C0, rfl, h⟩ := hC
  obtain ⟨C1, rfl, h'⟩ := hC'
  obtain ⟨h1, h2⟩ := cl_read C0 2 h
  obtain ⟨h3, h4⟩ := cl_read C1 4 h'
  rw [tot_app, h1, h2]
  show 1 :: C0 ++ wr 4 ((C1 ++ [1]).map tk ++ List.replicate (r + 2) Runs.W) = _
  rw [tot_app, h3, h4]
  show 1 :: C0 ++ (2 :: C1 ++ (1 :: wr 2 (List.replicate r Runs.W))) = _
  rw [tot_W]; simp

/-- Clusters `C` with the W's behind them (two more than `r`). -/
def flat (Z : List (List Nat × Nat)) : List Grp := Z.flatMap fun z => z.1.map tk ++ List.replicate (z.2 + 2) Runs.W
/-- **The rule for a stretch without digits.** -/
def phi (Z : List (List Nat × Nat)) : List Nat := Z.flatMap fun z => 1 :: z.1 ++ List.replicate z.2 0

theorem stretch : ∀ Z : List (List Nat × Nat), (∀ z ∈ Z, Cl z.1) →
    go 2 (flat Z) = 2 ∧ wr 2 (flat Z) = phi Z
  | [], _ => ⟨rfl, rfl⟩
  | z :: Z, h => by
    obtain ⟨h1, h2⟩ := block z.1 (h z List.mem_cons_self) z.2
    obtain ⟨h3, h4⟩ := stretch Z fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [flat, phi, List.flatMap_cons] at h3 h4 ⊢
    exact ⟨by rw [go_app, h1, h3], by rw [tot_app, h1, h2, h4]⟩

theorem go_lt : ∀ (T : List Grp) (l : Nat), l < 6 → go l T < 6
  | [], _, h => h
  | t :: T, l, _ => go_lt T _ (by unfold sC; simp only; (repeat' split) <;> simp only <;> omega)

/-- **A stretch without digits in any old tape** `H W W Z Y`: its place in the next code holds `phi Z`, whatever `H` and `Y` are. -/
theorem tau_stretch (H Y : List Grp) (Z : List (List Nat × Nat)) (hZ : ∀ z ∈ Z, Cl z.1) :
    tau (H ++ [Runs.W, Runs.W] ++ flat Z ++ Y) =
      tau (H ++ [Runs.W, Runs.W]) ++ phi Z ++ wr 2 Y := by
  have h2 : go 1 (H ++ [Runs.W, Runs.W]) = 2 := by
    rw [go_app]
    have := go_lt H 1 (by omega)
    generalize go 1 H = l at *
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨h3, h4⟩ := stretch Z hZ
  unfold tau
  rw [tot_app, tot_app, go_app (H ++ [Runs.W, Runs.W]) (flat Z), h2, h3, h4]

end U89727.Code
