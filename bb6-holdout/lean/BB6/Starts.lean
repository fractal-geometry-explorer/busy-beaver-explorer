import BB6.HaltClose
import BB6.Count3

/-!
# One table, three starts

Two other machines, `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE` (`m1`) and `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---`
(`m2`), run the table of `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE` (`trans`) in a mirror, from another state:

* `m1_halts_iff`: `m1` halts from blank tape after `n` steps iff `trans` does from blank tape in state C.  The two tables
  differ in one entry.  `F` on 0 goes to `D` here and to the state that plays `C` in `m1`.  `F` comes only from `E`, which
  has just written a 0 on the cell that is read next, and on a 0 the states `C` and `D` do the same.
* `m2_halts_iff`: `m2` halts from blank tape iff `trans` does from blank tape in state B.  `m2` leaves a 0 where `C` writes a 1
  on its way to `D`, and two extra steps put the 1 back (`Rel2`).

So every theorem about runs of `trans` from a round start holds for all three.  The three runs are different for ever:
the count of `BB6/Count3.lean` is 0, 2 and 1 mod 3 on blank tape in the states A, B and C (`starts_never_meet`).
-/

namespace BB6

/-! ## Machines given by a table -/

abbrev Table := St → Bool → Option (Bool × Dir × St)

/-- One step of the machine with table `t`; `none` when it halts. -/
def stepT (t : Table) (c : Cfg) : Option Cfg :=
  match t c.st (c.r 0) with
  | none => none
  | some (w, .R, s) => some ⟨cons w c.l, tail c.r, s⟩
  | some (w, .L, s) => some ⟨tail c.l, cons (c.l 0) (cons w (tail c.r)), s⟩

/-- `n` steps; `none` if the machine halts on the way. -/
def stepsT (t : Table) : Nat → Cfg → Option Cfg
  | 0, c => some c
  | n + 1, c =>
    match stepT t c with
    | none => none
    | some c' => stepsT t n c'

theorem stepT_trans (c : Cfg) : stepT trans c = step c := rfl

/-- `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE` -/
def m1 : Table
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .R, .D)
  | .B, false => some (true, .L, .C)
  | .B, true => some (false, .L, .E)
  | .C, false => some (true, .R, .A)
  | .C, true => some (false, .L, .B)
  | .D, false => some (true, .R, .B)
  | .D, true => none
  | .E, false => some (false, .L, .F)
  | .E, true => some (false, .R, .C)
  | .F, false => some (false, .R, .A)
  | .F, true => some (true, .L, .E)

/-- `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` -/
def m2 : Table
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .C)
  | .B, false => some (true, .R, .C)
  | .B, true => some (false, .R, .F)
  | .C, false => some (true, .L, .A)
  | .C, true => some (false, .L, .D)
  | .D, false => some (false, .L, .E)
  | .D, true => some (false, .R, .A)
  | .E, false => some (false, .R, .B)
  | .E, true => some (true, .L, .D)
  | .F, false => some (false, .L, .A)
  | .F, true => none

theorem cons_head_tail (s : Tape) : cons (s 0) (tail s) = s := by
  funext n; cases n <;> rfl

/-- The mirror image of a tape under the head, with the state replaced. -/
def flip (c : Cfg) (s : St) : Cfg := ⟨tail c.r, cons (c.r 0) c.l, s⟩

theorem flip_blank (s s' : St) : flip ⟨blank, blank, s⟩ s' = ⟨blank, blank, s'⟩ := by
  have h : cons (blank 0) blank = blank := cons_head_tail blank
  show (⟨tail blank, cons (blank 0) blank, s'⟩ : Cfg) = _
  rw [h]; rfl

/-- A step to the right is a step to the left in the mirror. -/
theorem flip_R (w : Bool) (l r : Tape) (s s' : St) :
    flip ⟨cons w l, tail r, s⟩ s' = ⟨tail (tail r), cons ((tail r) 0) (cons w (tail (cons (r 0) l))), s'⟩ := rfl

theorem flip_L (w : Bool) (l r : Tape) (s s' : St) :
    flip ⟨tail l, cons (l 0) (cons w (tail r)), s⟩ s' = ⟨cons w (tail r), l, s'⟩ := by
  show (⟨cons w (tail r), cons (l 0) (tail l), s'⟩ : Cfg) = _
  rw [cons_head_tail]

/-! ## The first machine: step for step -/

/-- The state of `trans` that a state of `m1` plays. -/
def ren1 : St → St
  | .A => .C | .B => .A | .C => .B | .D => .D | .E => .E | .F => .F

/-- `d` is the mirror of `c`, or it is in state `D` on a 0 where `c` is in the state that plays `C`; and in state `F` the cell
to the left is 0. -/
def Rel1 (c d : Cfg) : Prop :=
  (d = flip c (ren1 c.st) ∧ (c.st = .F → c.r 1 = false)) ∨ (c.st = .A ∧ c.r 0 = false ∧ d = flip c .D)

/-- Both halt, or both make a step and stay related. -/
theorem rel1_step {c d : Cfg} (h : Rel1 c d) :
    (stepT m1 c = none ∧ step d = none) ∨ ∃ c' d', stepT m1 c = some c' ∧ step d = some d' ∧ Rel1 c' d' := by
  obtain ⟨l, r, s⟩ := c
  rcases h with ⟨rfl, hF⟩ | ⟨h1, h2, rfl⟩
  · cases s <;> cases h0 : r 0 <;>
      simp [stepT, m1, step, trans, flip, ren1, h0, Rel1, cons_head_tail, tail] at hF ⊢ <;>
      first | rfl | exact hF | skip
  · simp only at h1 h2
    subst h1
    simp [stepT, m1, step, trans, flip, ren1, h2, Rel1, tail]
    try rfl

theorem rel1_steps : ∀ (n : Nat) {c d : Cfg}, Rel1 c d → (stepsT m1 n c = none ↔ steps n d = none)
  | 0, c, d, _ => by simp [stepsT, steps]
  | n + 1, c, d, h => by
    rcases rel1_step h with ⟨h1, h2⟩ | ⟨c', d', h1, h2, h'⟩
    · simp [stepsT, steps, h1, h2]
    · simp only [stepsT, steps, h1, h2]
      exact rel1_steps n h'

/-- **The first machine halts from blank tape after `n` steps iff the table `trans` does, started in state C.** -/
theorem m1_halts_iff (n : Nat) :
    stepsT m1 n ⟨blank, blank, .A⟩ = none ↔ steps n ⟨blank, blank, .C⟩ = none :=
  rel1_steps n (.inl ⟨(flip_blank _ _).symm, by simp⟩)

/-! ## The second machine: two extra steps now and then -/

/-- The state of `trans` that a state of `m2` plays. -/
def ren2 : St → St
  | .A => .B | .B => .C | .C => .A | .D => .E | .E => .F | .F => .D

/-- `d` is the mirror of `c`, where `F` has a 0 on its left, and `C` stands for `D` on a 0; or `d` is in state `D` and `c` still has
to turn the cell behind the head into a 1. -/
def Rel2 (c d : Cfg) : Prop :=
  (c.st ≠ .F ∧ d = flip c (ren2 c.st) ∧ (c.st = .E → c.r 1 = false)) ∨
  (c.st = .B ∧ c.r 0 = false ∧ d = flip c .D) ∨
  (c.st = .F ∧ ∃ l, c.l = cons false l ∧ d = flip ⟨cons true l, c.r, .F⟩ .D)

theorem stepsT_succ {t : Table} {c c' : Cfg} (n : Nat) (h : stepT t c = some c') : stepsT t (n + 1) c = stepsT t n c' := by
  simp [stepsT, h]

/-- Both halt, or `trans` makes one step while `m2` makes one or three, and they stay related. -/
theorem rel2_step {c d : Cfg} (h : Rel2 c d) :
    (stepT m2 c = none ∧ step d = none) ∨
      ∃ d', step d = some d' ∧ ((∃ c', stepT m2 c = some c' ∧ Rel2 c' d') ∨
        ∃ c₁ c₂ c', stepT m2 c = some c₁ ∧ stepT m2 c₁ = some c₂ ∧ stepT m2 c₂ = some c' ∧ Rel2 c' d') := by
  obtain ⟨l, r, s⟩ := c
  rcases h with ⟨hs, rfl, hE⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, l', h2, rfl⟩
  · cases s <;> cases h0 : r 0 <;>
      simp [stepT, m2, step, trans, flip, ren2, h0, Rel2, cons_head_tail, tail] at hs hE ⊢ <;>
      first | rfl | exact .inl ⟨_, rfl, rfl⟩ | exact .inl hE | skip
  · simp only at h1 h2
    subst h1
    simp [stepT, m2, step, trans, flip, ren2, h2, Rel2, tail]
    try rfl
  · simp only at h1 h2
    subst h1 h2
    cases h0 : r 0
    · refine .inr ⟨⟨tail (tail r), cons ((tail r) 0) (cons true (cons true l')), .A⟩, by simp [step, trans, flip, h0], .inr
        ⟨⟨l', cons false (cons false (tail r)), .A⟩, ⟨cons true l', cons false (tail r), .B⟩,
          ⟨cons true (cons true l'), tail r, .C⟩, by simp [stepT, m2, h0], by simp [stepT, m2], by simp [stepT, m2],
          .inl ⟨by simp, rfl, by simp⟩⟩⟩
    · exact .inl ⟨by simp [stepT, m2, h0], by simp [step, trans, flip, h0]⟩

/-- If `trans` halts, so does `m2`. -/
theorem m2_halts_of : ∀ (n : Nat) {c d : Cfg}, Rel2 c d → steps n d = none → ∃ m, stepsT m2 m c = none
  | 0, _, _, _, hn => by simp [steps] at hn
  | n + 1, c, d, h, hn => by
    rcases rel2_step h with ⟨h1, _⟩ | ⟨d', hd, h'⟩
    · exact ⟨1, by simp [stepsT, h1]⟩
    · rw [steps_succ_of_step n hd] at hn
      rcases h' with ⟨c', h1, hr⟩ | ⟨c₁, c₂, c', h1, h2, h3, hr⟩
      · obtain ⟨m, hm⟩ := m2_halts_of n hr hn
        exact ⟨m + 1, by rw [stepsT_succ m h1, hm]⟩
      · obtain ⟨m, hm⟩ := m2_halts_of n hr hn
        exact ⟨m + 3, by rw [stepsT_succ (m + 2) h1, stepsT_succ (m + 1) h2, stepsT_succ m h3, hm]⟩

theorem steps_none_mono : ∀ {a b : Nat} {c : Cfg}, steps a c = none → a ≤ b → steps b c = none
  | 0, _, _, h, _ => by simp [steps] at h
  | a + 1, 0, _, _, hab => by omega
  | a + 1, b + 1, c, h, hab => by
    cases hs : step c with
    | none => simp [steps, hs]
    | some d =>
      rw [steps_succ_of_step a hs] at h
      rw [steps_succ_of_step b hs]
      exact steps_none_mono h (by omega)

/-- If `m2` halts, so does `trans`, and not later. -/
theorem halts_of_m2 (m : Nat) : ∀ {c d : Cfg}, Rel2 c d → stepsT m2 m c = none → steps m d = none := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro c d h hm
    match m, ih, hm with
    | 0, _, hm => simp [stepsT] at hm
    | m + 1, ih, hm =>
      rcases rel2_step h with ⟨_, h2⟩ | ⟨d', hd, h'⟩
      · simp [steps, h2]
      · rw [steps_succ_of_step m hd]
        rcases h' with ⟨c', h1, hr⟩ | ⟨c₁, c₂, c', h1, h2, h3, hr⟩
        · rw [stepsT_succ m h1] at hm
          exact ih m (by omega) hr hm
        · rw [stepsT_succ m h1] at hm
          match m, ih, hm with
          | 0, _, hm => simp [stepsT] at hm
          | 1, _, hm => simp [stepsT, h2] at hm
          | m + 2, ih, hm =>
            rw [stepsT_succ (m + 1) h2, stepsT_succ m h3] at hm
            exact steps_none_mono (ih m (by omega) hr hm) (by omega)

/-- **The second machine halts from blank tape iff the table `trans` does, started in state B.** -/
theorem m2_halts_iff :
    (∃ m, stepsT m2 m ⟨blank, blank, .A⟩ = none) ↔ ∃ n, steps n ⟨blank, blank, .B⟩ = none := by
  have h : Rel2 ⟨blank, blank, .A⟩ ⟨blank, blank, .B⟩ := .inl ⟨by simp, (flip_blank _ _).symm, by simp⟩
  exact ⟨fun ⟨m, hm⟩ => ⟨m, halts_of_m2 m h hm⟩, fun ⟨n, hn⟩ => m2_halts_of n h hn⟩

/-! ## The first round starts, and why the three runs never meet -/

/-- Blank tape in state C: the clean tape of width 6 after 14 steps. -/
theorem first_round_start_C : steps 14 ⟨blank, blank, .C⟩ = some (roundStart [⟨.M, 4⟩] 6) := by
  rfl

/-- Blank tape in state B: the clean tape of width 8 after 25 steps. -/
theorem first_round_start_B : steps 25 ⟨blank, blank, .B⟩ = some (roundStart [⟨.M, 6⟩] 8) := by
  rfl

/-- The charge of a run is that of its start, mod 3, over every bound past its support. -/
theorem start_charge {s : St} {k : Nat} {c : Cfg} (h : steps k ⟨blank, blank, s⟩ = some c) {N : Nat}
    (hl : Supp c.l N) (hr : Supp c.r N) : charge c N % 3 = wt s % 3 := by
  obtain ⟨h1, h2, h3⟩ := steps_charge k h (N := 1) (Nat.le_refl 1) (supp_blank 1) (supp_blank 1)
  have e : charge ⟨blank, blank, s⟩ 1 = wt s := by simp [charge, ones_blank]
  have e1 : charge c N = charge c (max N (1 + k)) := by
    simp only [charge]
    rw [ones_stable hl _ (Nat.le_max_left _ _), ones_stable hr _ (Nat.le_max_left _ _)]
  have e2 : charge c (1 + k) = charge c (max N (1 + k)) := by
    simp only [charge]
    rw [ones_stable h1 _ (Nat.le_max_right _ _), ones_stable h2 _ (Nat.le_max_right _ _)]
  rw [e1, ← e2, h3, e]

/-- **The runs of the table from blank tape in the states A, B and C never meet**, not even up to a shift of the tape. -/
theorem starts_never_meet {s s' : St} (hs : wt s % 3 ≠ wt s' % 3) {i j : Nat} {c : Cfg}
    (h : steps i ⟨blank, blank, s⟩ = some c) : steps j ⟨blank, blank, s'⟩ ≠ some c := by
  intro h'
  obtain ⟨h1, h2, -⟩ := steps_charge i h (N := 1) (Nat.le_refl 1) (supp_blank 1) (supp_blank 1)
  exact hs ((start_charge h h1 h2).symm.trans (start_charge h' h1 h2))

example : wt .A % 3 = 0 ∧ wt .B % 3 = 2 ∧ wt .C % 3 = 1 := by decide

/-- A clean tape of even width reached from state C has width 0 mod 6, one reached from state B width 2 mod 6 (and from state
A width 4 mod 6, `blank_clean_mod6`). -/
theorem start_clean_mod6 {s : St} {k W : Nat} (h : steps k ⟨blank, blank, s⟩ = some (roundStart [⟨.M, W - 2⟩] W))
    (hW : 6 ≤ W) (pW : W % 2 = 0) : (s = .C → W % 6 = 0) ∧ (s = .B → W % 6 = 2) := by
  obtain ⟨hl, hr, hc⟩ := roundStart_clean_charge hW
  have := start_charge h hl hr
  rw [hc] at this
  constructor <;> rintro rfl <;> simp [wt] at this <;> omega

#print axioms m1_halts_iff
#print axioms m2_halts_iff
#print axioms starts_never_meet
#print axioms start_clean_mod6

end BB6
