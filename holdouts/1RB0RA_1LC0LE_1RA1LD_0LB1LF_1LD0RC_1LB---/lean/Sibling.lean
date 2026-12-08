import OneRun

/-!
# The same table started in state B: 1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA--- never halts

The holdout 1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA--- is this machine's table with the states renamed
(its A, B, C, D, E, F are our B, C, A, D, E, F) and left and right exchanged: its run from blank tape is the mirror
image of this table's run from blank tape in state B.

That run enters the closed family `Fam` of `OneRun.lean` at step 77,699,191, at the sweep configuration
`cfg 2 (lv 0 3912 (encs [(2, 6)] (tl 9)))` (`sib_start`), so `famStep` applies from there on exactly as for
blank tape in state A.  The idea comes from busycoq pull request 137, where Alex Havrilla proved a halt for one
start of a table by working in another start's machine (see holdouts/recent-proofs/upstream-prs-132-137-dec08.md).
-/

namespace H112769

open TM

/-- Tape end 9 as a list. -/
def t9l : List Bool := [true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, true, true, false, true, true, false, true, true, false, true, true, false, true, true, true, true, false, true, true, false, true, true, true, false, false, true, true, false, true, true, false, true, true, true, false, false, true, true]

theorem app_t9l : app t9l blank = tl 9 := rfl

/-- The tape right of the head at step 77,699,191 from blank tape in state B, as a list. -/
def rB : List Bool := lfront 2 (llv 0 3912 (lrep 2 W ([true, true] ++ lrep 6 V t9l)))

theorem sib_list : (fsteps 77699191 (FCfg.blank .B)).map (fun c => (trim c.l, trim c.r, c.st)) =
    some ([], rB, .C) := by native_decide

theorem sib_start : steps 77699191 (blankCfg .B) = some (cfg 2 (lv 0 3912 (encs [(2, 6)] (tl 9)))) := by
  have hS := sib_list
  cases e : fsteps 77699191 (FCfg.blank .B) with
  | none => rw [e] at hS; cases hS
  | some c =>
    rw [e] at hS
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hS
    obtain ⟨hl, hr, hs⟩ := hS
    have h := blank_reaches trans e
    refine h.trans ?_
    obtain ⟨l, r, s⟩ := c
    simp only [FCfg.toCfg] at hl hr hs ⊢
    rw [← app_trim l, ← app_trim r, hl, hr, hs]
    simp only [rB, app_lfront, app_llv, cfg, encs, enc, app_lrep, ← app_app, app_t9l]
    rfl

theorem sib_fam : Fam (cfg 2 (lv 0 3912 (encs [(2, 6)] (tl 9)))) :=
  Or.inl ⟨2, 3912, _, rfl, ⟨[(2, 6)], 9, rfl, BigL.lv (by unfold BigLv; omega) BigL.nil, by omega,
    fun h => absurd h (List.cons_ne_nil _ _)⟩, rfl, by omega⟩

/-- Once the run from blank tape in state B is at that configuration, `famStep` keeps it going forever. -/
theorem never_halts_B_of (hs : steps 77699191 (blankCfg .B) = some (cfg 2 (lv 0 3912 (encs [(2, 6)] (tl 9))))) :
    ¬ TM.Halts trans (blankCfg .B) := by
  have hP : ∀ N, ∃ m, N ≤ m ∧ ∃ c, steps m (blankCfg .B) = some c ∧ Fam c := by
    intro N
    induction N with
    | zero => exact ⟨77699191, by omega, _, hs, sib_fam⟩
    | succ N ih =>
      obtain ⟨m, hm, c, hc, hf⟩ := ih
      obtain ⟨k, c', hk, h, hf'⟩ := famStep c hf
      exact ⟨m + k, by omega, c', steps_seq trans hc h, hf'⟩
  exact not_halts_of_forall trans
    (forall_of_unbounded trans (fun m => ∃ c, steps m (blankCfg .B) = some c ∧ Fam c) hP (fun _ ⟨c, hc, _⟩ => ⟨c, hc⟩))

/-- This table never halts from blank tape in state B. -/
theorem never_halts_B : ¬ TM.Halts trans (blankCfg .B) := never_halts_B_of sib_start

end H112769

namespace H152969Sib

open TM

inductive St where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- The table of 1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---, as generated in its own folder. -/
def trans : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .R, .E)
  | .B, false => some (true, .L, .C)
  | .B, true => some (true, .R, .D)
  | .C, false => some (true, .L, .A)
  | .C, true => some (false, .L, .C)
  | .D, false => some (false, .R, .A)
  | .D, true => some (true, .R, .F)
  | .E, false => some (true, .R, .D)
  | .E, true => some (false, .L, .B)
  | .F, false => some (true, .R, .A)
  | .F, true => none

/-- Its states as states of H112769. -/
def σ : St → H112769.St
  | .A => .B | .B => .C | .C => .A | .D => .D | .E => .E | .F => .F

def σinv : H112769.St → St
  | .A => .C | .B => .A | .C => .B | .D => .D | .E => .E | .F => .F

def flipD : Dir → Dir
  | .L => .R | .R => .L

/-- The tables agree up to the renaming and the exchange of left and right. -/
theorem trans_conj (q : H112769.St) (b : Bool) :
    trans (σinv q) b = (H112769.trans q b).map (fun x => (x.1, flipD x.2.1, σinv x.2.2)) := by
  cases q <;> cases b <;> rfl

/-- Mirror image of a configuration of H112769 as a configuration of this machine. -/
def mir (c : Cfg H112769.St) : Cfg St := ⟨tail c.r, cons (c.r 0) c.l, σinv c.st⟩

theorem cons_head_tail (s : Tape) : cons (s 0) (tail s) = s := by
  funext n; cases n <;> rfl

theorem step_mir (c : Cfg H112769.St) : step trans (mir c) = (step H112769.trans c).map mir := by
  obtain ⟨l, r, q⟩ := c
  simp only [step, mir, cons_zero, trans_conj]
  rcases h : H112769.trans q (r 0) with _ | ⟨w, d, s⟩
  · rfl
  · cases d
    · simp only [Option.map_some, flipD, mir, tail_cons, cons_zero, cons_head_tail]
    · simp only [Option.map_some, flipD, mir, tail_cons]

theorem steps_mir (n : Nat) (c : Cfg H112769.St) :
    steps trans n (mir c) = (steps H112769.trans n c).map mir := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [steps, step_mir]
    rcases step H112769.trans c with _ | c'
    · rfl
    · exact ih c'

theorem mir_blank : mir (blankCfg .B) = blankCfg .A := by
  simp only [mir, blankCfg, σinv]
  congr 1
  · exact cons_false_blank

/-- The mirror image: if the other table never halts from blank tape in state B, this machine never halts. -/
theorem never_halts_of (hB : ¬ TM.Halts H112769.trans (blankCfg .B)) : ¬ TM.Halts trans (blankCfg .A) := by
  rintro ⟨n, c', h, hn⟩
  rw [← mir_blank, steps_mir] at h
  apply hB
  rcases e : steps H112769.trans n (blankCfg .B) with _ | c
  · rw [e] at h; cases h
  · rw [e] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨n, c, e, ?_⟩
    rw [step_mir] at hn
    rcases e2 : step H112769.trans c with _ | c2
    · rfl
    · rw [e2] at hn; cases hn

/-- **1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA--- never halts from blank tape.** -/
theorem never_halts : ¬ TM.Halts trans (blankCfg .A) := never_halts_of H112769.never_halts_B

end H152969Sib

#print axioms H152969Sib.never_halts
