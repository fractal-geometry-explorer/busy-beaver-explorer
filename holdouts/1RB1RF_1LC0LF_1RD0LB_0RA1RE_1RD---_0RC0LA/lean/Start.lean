import Link

/-!
# The four machines run by group passes from the blank tape

`XPass.xpass` compares the old tape `y` with words, so `(01)^j` followed by one more blank cell was a move it did not know.
`tpass` drops the blank cells at the end of `y` first (`trim`), which leaves the tape as it is.

From blank tape the table reaches an extended frame at once: `startA` at start A, `startE` at start E.  So if `tpass`
can be repeated for ever from that frame, neither machine of the pair halts (`never_halt_A`, `never_halt_E`).  That
`tpass` is always defined along the run is what remains open; the compiled run of `py/xpass_fast.cpp` met no undefined
move.
-/

namespace Start

open TM U89727 Link

/-! ## Blank cells at the end of a word -/

def trim : List Bool → List Bool
  | [] => []
  | a :: w => if a = false ∧ trim w = [] then [] else a :: trim w

theorem app_trim (w : List Bool) : app (trim w) blank = app w blank := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [trim]
    split
    · rename_i h
      obtain ⟨rfl, h⟩ := h
      rw [app_cons, ← ih, h]
      exact cons_false_blank.symm
    · rw [app_cons, app_cons, ih]

theorem app_eq_of_trim {v w : List Bool} (h : trim v = trim w) : app v blank = app w blank := by
  rw [← app_trim v, h, app_trim]

/-! ## The pass with trimming, repeated -/

def tpass (f : XF) : Option XF := xpass ⟨f.gs, trim f.y⟩

theorem tpass_sound (f f' : XF) (h : tpass f = some f') : ∃ n, 0 < n ∧ TM.steps trans n f.cfg = some f'.cfg := by
  have := xpass_sound _ _ h
  simpa only [XF.cfg, app_trim] using this

def tIter : Nat → XF → Option XF
  | 0, f => some f
  | j + 1, f => (tpass f).bind (tIter j)

theorem tIter_sound (j : Nat) (f f' : XF) (h : tIter j f = some f') :
    ∃ n, j ≤ n ∧ TM.steps trans n f.cfg = some f'.cfg := by
  induction j generalizing f with
  | zero => simp only [tIter, Option.some.injEq] at h; subst h; exact ⟨0, Nat.le_refl _, rfl⟩
  | succ j ih =>
    simp only [tIter] at h
    cases hp : tpass f with
    | none => simp [hp] at h
    | some f1 =>
      simp only [hp, Option.bind_some] at h
      obtain ⟨n1, hn1, h1⟩ := tpass_sound f f1 hp
      obtain ⟨n2, hn2, h2⟩ := ih f1 h
      exact ⟨n1 + n2, by omega, steps_seq trans h1 h2⟩

/-- If the pass can be repeated for ever, the table never stops. -/
theorem not_halts_of_tIter {f : XF} (h : ∀ j, (tIter j f).isSome) : ¬ Halts trans f.cfg := by
  rintro ⟨n, d, hd, hs⟩
  obtain ⟨f', hf⟩ := Option.isSome_iff_exists.1 (h (n + 1))
  obtain ⟨m, hm, hr⟩ := tIter_sound _ f f' hf
  obtain ⟨k, rfl⟩ : ∃ k, m = n + (k + 1) := ⟨m - n - 1, by omega⟩
  rw [steps_halt trans hd hs k] at hr
  cases hr

/-! ## From blank tape -/

/-- The cells of a list of groups, nearest first. -/
def cells : List Grp → List Bool
  | [] => []
  | g :: gs => repw g.2 [true, true] ++ (repw g.1 [true, false] ++ cells gs)

theorem app_cells (gs : List Grp) : app (cells gs) blank = GL gs blank := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [cells, ← app_app, app_repw, ih, GL, G]

/-- `n` steps from blank tape lead to the extended frame `f`: a check on finite lists. -/
def reaches (q : St) (n : Nat) (f : XF) : Bool :=
  match fsteps trans n (FCfg.blank q) with
  | some c => decide (c.st = .B ∧ trim c.l = trim (cells f.gs) ∧ trim c.r = trim (U1 ++ f.y))
  | none => false

theorem reaches_sound {q : St} {n : Nat} {f : XF} (h : reaches q n f = true) :
    TM.steps trans n (blankCfg q) = some f.cfg := by
  unfold reaches at h
  split at h
  · rename_i c hc
    obtain ⟨hs, hl, hr⟩ := of_decide_eq_true h
    rw [blank_reaches trans hc]
    obtain ⟨l, r, s⟩ := c
    simp only at hs hl hr
    subst hs
    simp only [FCfg.toCfg, XF.cfg, app_eq_of_trim hl, app_eq_of_trim hr, app_cells, ← app_app]
  · simp at h

def startA : XF := ⟨[(6, 1), (5, 1), (2, 3), (6, 8), (1, 3)], [false, true, false, true, false, true]⟩
def startE : XF := ⟨[(5, 1), (5, 1), (1, 3)], []⟩

theorem reach_startA : TM.steps trans 2158 (blankCfg .A) = some startA.cfg := reaches_sound (by decide +kernel)
theorem reach_startE : TM.steps trans 507 (blankCfg .E) = some startE.cfg := reaches_sound (by decide +kernel)

/-- **If the pass repeats for ever from `startA`, neither machine with start A halts.** -/
theorem never_halt_A (h : ∀ j, (tIter j startA).isSome) :
    ¬ H89727.HaltsFromBlank ∧ ¬ Halts H71717 (blankCfg .A) :=
  neither_halts_A.2 (by rw [halts_iff_of_steps' trans reach_startA]; exact not_halts_of_tIter h)

/-- **If the pass repeats for ever from `startE`, neither machine with start E halts.** -/
theorem never_halt_E (h : ∀ j, (tIter j startE).isSome) :
    ¬ Halts H87823 (blankCfg .A) ∧ ¬ Halts H149064 (blankCfg .A) :=
  neither_halts_E.2 (by rw [halts_iff_of_steps' trans reach_startE]; exact not_halts_of_tIter h)

/-- The first passes are defined, through the first two overflows (start A) and the first four (start E). -/
theorem first_passes_A : (tIter 120 startA).isSome = true := by decide +kernel
theorem first_passes_E : (tIter 120 startE).isSome = true := by decide +kernel

end Start
