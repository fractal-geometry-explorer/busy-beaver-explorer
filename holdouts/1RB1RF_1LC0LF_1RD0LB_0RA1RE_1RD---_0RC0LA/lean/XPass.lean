import ExcursionFam
import Counter

/-!
# One pass with any old tape on the right (overflow excursions included)

An *extended frame* `⟨gs, y⟩` is the carry start `⟨GL gs blank, U1 y 0^∞, B⟩`: the groups `gs` (nearest first) and,
right of them, a finite word `y`, then blank tape.  In normal running `y = (01)^(e-1)` for the end `e.0`
(`toX_reach`); during an overflow excursion `y` is the converted old tape.

`xpass` is one pass of the counter on such a frame:
* the pass core (`Front.core`) when the carry turns at a group, then an *end move* on `y`: the normal end move of
  `Pass.lean` when `y = (01)^j`, otherwise one of the excursion families of `ExcursionFam.lean` (`famsC`, plus `f12`);
* an E-turn right at the groups' end (no passing group in front of it): the E-families (`famsE`, plus the normal end);
* the overflow: when the carry reaches a leftmost group `1.q` with `q ≡ 1 (mod 3)`, the whole counter is converted and
  the head bounces at the blank (`overflowA`, `overflowB`); the converted counter goes in front of `y`.
`xpass_sound`: whenever `xpass` gives a frame, the machine reaches it in a positive number of steps.  `xpass` returns
`none` for a move it does not know; so the macro run of `py/group_macro.py` is now proved move by move, as long as
`xpass` is defined along it.
-/

set_option linter.unusedSimpArgs false

namespace H89727

open TM

structure XF where
  gs : List Grp
  y : List Bool
  deriving DecidableEq, Repr

def XF.cfg (f : XF) : Config := ⟨GL f.gs blank, app U1 (app f.y blank), .B⟩

theorem tape_cons_tail (s : Tape) (a : Bool) (h : s 0 = a) : s = cons a (tail s) := by
  funext n; cases n with
  | zero => exact h
  | succ n => rfl

/-! ## The remaining end moves: `f12` (needs `111` at the near end of the groups) and the normal ends -/

/-- `L 111010 C> 000100101 R` ==> `L 1 1 1 B> 0 0 1 0 1 0 1 0 1 0 1 0 R` (the groups are unchanged). -/
def f12 (out : List Grp) (y : List Bool) : Option (List Grp × List Bool) :=
  if GL out blank 0 = true ∧ GL out blank 1 = true ∧ GL out blank 2 = true then
    match mlit [false, false, false, true, false, false, true, false, true] y with
    | some rest => some (out, [false, true, false, true, false, true, false, true, false] ++ rest)
    | none => none
  else none

theorem f12_sound (out : List Grp) (y : List Bool) (gs' : List Grp) (y' : List Bool) (h : f12 out y = some (gs', y')) :
    ∃ n, steps n ⟨app U0 (GL out blank), app y blank, .C⟩ = some ⟨GL gs' blank, app U1 (app y' blank), .B⟩ := by
  unfold f12 at h
  split at h
  · rename_i hc
    obtain ⟨h0, h1, h2⟩ := hc
    split at h
    · rename_i rest hm
      have hy := mlit_spec hm
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst hy
      have e0 := tape_cons_tail _ _ h0
      have e1 := tape_cons_tail (tail (GL out blank)) _ h1
      have e2 := tape_cons_tail (tail (tail (GL out blank))) _ h2
      have e : GL out blank = app [true, true, true] (tail (tail (tail (GL out blank)))) := by
        conv => lhs; rw [e0, e1, e2]
        rfl
      refine ⟨_, steps_bridge trans (xm12_raw (tail (tail (tail (GL out blank)))) (app rest blank)) rfl ?_ ?_⟩
      · rw [e]; simp only [← app_app]; rfl
      · rw [e]; simp only [← app_app]; rfl
    · simp at h
  · simp at h

/-- The normal end after a return: `y = (01)^j`, the end `(j+1).0` (as in `Pass.newEnd`). -/
def nC (out : List Grp) (y : List Bool) : Option (List Grp × List Bool) :=
  match altCount y with
  | some j => some ((newEnd (j + 1) out).2, repw ((newEnd (j + 1) out).1 - 1) [false, true])
  | none => none

theorem newEnd_pos (e : Nat) (gs : List Grp) : 1 ≤ (newEnd e gs).1 := by
  unfold newEnd; split <;> simp

theorem nC_sound (out : List Grp) (y : List Bool) (gs' : List Grp) (y' : List Bool) (h : nC out y = some (gs', y')) :
    ∃ n, steps n ⟨app U0 (GL out blank), app y blank, .C⟩ = some ⟨GL gs' blank, app U1 (app y' blank), .B⟩ := by
  unfold nC at h
  split at h
  · rename_i j hj
    have hy := altCount_spec y j hj
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    subst hy
    obtain ⟨n1, h1⟩ := fin_e (j + 1) (by omega) out blank
    have hp := newEnd_pos (j + 1) out
    obtain ⟨n2, -, h2⟩ := start_e _ hp (GL (newEnd (j + 1) out).2 blank)
    refine ⟨n1 + n2, ?_⟩
    rw [← endR_eq] at *
    have e2 : endR (newEnd (j + 1) out).1 = app (repw ((newEnd (j + 1) out).1 - 1) [false, true]) blank := by
      rw [← endR_eq]; congr 1; omega
    rw [e2] at h2
    exact steps_seq trans h1 h2
  · simp at h

/-- The normal end after an E-turn at the groups' end. -/
def nE (P : Nat) (r : List Grp) (y : List Bool) : Option (List Grp × List Bool) :=
  match altCount y with
  | some j => some ((P, mEnd (j + 1)) :: r, [])
  | none => none

theorem nE_sound (P : Nat) (r : List Grp) (y : List Bool) (gs' : List Grp) (y' : List Bool) (h : nE P r y = some (gs', y')) :
    ∃ n, steps n ⟨app [true, true, true] (rep P [true, false] (GL r blank)), app y blank, .E⟩ =
      some ⟨GL gs' blank, app U1 (app y' blank), .B⟩ := by
  unfold nE at h
  split at h
  · rename_i j hj
    have hy := altCount_spec y j hj
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    subst hy
    obtain ⟨n1, h1⟩ := mergeEnd_e (j + 1) (by omega) P (GL r blank)
    obtain ⟨n2, -, h2⟩ := start_e 1 (by omega) (G (P, mEnd (j + 1)) (GL r blank))
    rw [← endR_eq] at *
    exact ⟨n1 + n2, steps_seq trans h1 h2⟩
  · simp at h

/-! ## Trying the families in order -/

def allC : List (List Grp → List Bool → Option (List Grp × List Bool)) := nC :: f12 :: famsC
def allE : List (Nat → List Grp → List Bool → Option (List Grp × List Bool)) := nE :: famsE

theorem allC_sound : ∀ f ∈ allC, SoundC f := by
  simp only [allC, List.forall_mem_cons]
  exact ⟨nC_sound, f12_sound, famsC_sound⟩

theorem allE_sound : ∀ f ∈ allE, SoundE f := by
  simp only [allE, List.forall_mem_cons]
  exact ⟨nE_sound, famsE_sound⟩

def xendC (out : List Grp) (y : List Bool) : Option (List Grp × List Bool) := allC.findSome? (fun f => f out y)
def xendE (P : Nat) (r : List Grp) (y : List Bool) : Option (List Grp × List Bool) := allE.findSome? (fun f => f P r y)

theorem xendC_sound (out : List Grp) (y : List Bool) (gs' : List Grp) (y' : List Bool) (h : xendC out y = some (gs', y')) :
    ∃ n, steps n ⟨app U0 (GL out blank), app y blank, .C⟩ = some ⟨GL gs' blank, app U1 (app y' blank), .B⟩ := by
  obtain ⟨f, hf, hfs⟩ := List.exists_of_findSome?_eq_some h
  exact allC_sound f hf out y gs' y' hfs

theorem xendE_sound (P : Nat) (r : List Grp) (y : List Bool) (gs' : List Grp) (y' : List Bool)
    (h : xendE P r y = some (gs', y')) :
    ∃ n, steps n ⟨app [true, true, true] (rep P [true, false] (GL r blank)), app y blank, .E⟩ =
      some ⟨GL gs' blank, app U1 (app y' blank), .B⟩ := by
  obtain ⟨f, hf, hfs⟩ := List.exists_of_findSome?_eq_some h
  exact allE_sound f hf P r y gs' y' hfs

/-! ## The extended pass -/

/-- The overflow: the carry ran through `pre` and reached a leftmost `1.q`, `q ≡ 1 (mod 3)`. -/
def overflowX (pre : List Grp) (q : Nat) (y : List Bool) : Option XF :=
  if q = 1 then some ⟨[], [false, false, true, false, true] ++ (cvList pre ++ y)⟩
  else if 4 ≤ q ∧ q % 3 = 1 then some ⟨[(1, 1)], zrun ((q - 4) / 3 + 1) ++ (cvList pre ++ y)⟩
  else none

def xpass (f : XF) : Option XF :=
  match core f.gs with
  | some out => (xendC out f.y).map fun r => ⟨r.1, r.2⟩
  | none =>
    match f.gs.takeWhile isPass, turn (f.gs.dropWhile isPass), f.gs.dropWhile isPass with
    | [], some (.inr (P, r)), _ => (xendE P r f.y).map fun r => ⟨r.1, r.2⟩
    | pre, none, [(1, q)] => overflowX pre q f.y
    | _, _, _ => none

theorem steps_pos_of_state {c d : Config} {n : Nat} (h : steps n c = some d) (hs : c.st ≠ d.st) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp [steps, TM.steps] at h; subst h; exact absurd rfl hs
  · exact h0

theorem xpass_sound (f f' : XF) (h : xpass f = some f') : ∃ n, 0 < n ∧ steps n f.cfg = some f'.cfg := by
  obtain ⟨gs, y⟩ := f
  unfold xpass at h
  simp only at h
  split at h
  · rename_i out hc
    cases hx : xendC out y with
    | none => simp [hx] at h
    | some r =>
      simp only [hx, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨n1, hn1, h1⟩ := core_sound gs out hc (app y blank)
      obtain ⟨n2, h2⟩ := xendC_sound out y r.1 r.2 hx
      exact ⟨n1 + n2, by omega, steps_seq trans h1 h2⟩
  · have hsplit : gs = gs.takeWhile isPass ++ gs.dropWhile isPass := (List.takeWhile_append_dropWhile).symm
    have hpre : ∀ g ∈ gs.takeWhile isPass, isPass g = true := fun g hg => mem_takeWhile hg
    split at h
    · rename_i P r hpre0 hturn
      cases hx : xendE P r y with
      | none => simp [hx] at h
      | some r' =>
        simp only [hx, Option.map_some, Option.some.injEq] at h
        subst h
        have hg : gs = gs.dropWhile isPass := by rw [hpre0] at hsplit; simpa using hsplit
        obtain ⟨n1, h1⟩ := turn_E_sound _ r P hturn (app y blank)
        rw [← hg] at h1
        obtain ⟨n2, h2⟩ := xendE_sound P r y r'.1 r'.2 hx
        have hp : 0 < n1 := steps_pos_of_state h1 (by simp)
        exact ⟨n1 + n2, by omega, steps_seq trans h1 h2⟩
    · rename_i q _ hrest
      rw [hrest] at hsplit
      obtain ⟨n1, h1⟩ := carry_list _ hpre (GL [(1, q)] blank) (app y blank)
      rw [← GL_append, ← hsplit, CvL_eq] at h1
      unfold overflowX at h
      split at h
      · rename_i hq
        subst hq
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨n1 + 7, by omega, steps_seq trans h1 ?_⟩
        exact steps_bridge trans (overflowB_raw _) rfl rfl (by simp only [XF.cfg, ← app_app]; rfl)
      · split at h
        · rename_i _ hq
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨i, rfl⟩ : ∃ i, q = 3 * i + 4 := ⟨(q - 4) / 3, by omega⟩
          have hi : (3 * i + 4 - 4) / 3 = i := by omega
          rw [hi]
          refine ⟨n1 + (30 * i + 30), by omega, steps_seq trans h1 ?_⟩
          refine steps_bridge trans (overflowA_raw i (app (cvList (gs.takeWhile isPass) ++ y) blank)) rfl ?_ ?_
          · simp only [GL, G]
            rw [show 3 * i + 4 = 4 + 3 * i by omega, rep_add 4 (3 * i), rep_tt3]; rfl
          · simp only [XF.cfg, ← app_app, zrun, app_repw]; rfl
        · simp at h
    · simp at h

/-! ## Many passes -/

def xIter : Nat → XF → Option XF
  | 0, f => some f
  | j + 1, f => (xpass f).bind (xIter j)

theorem xIter_sound (j : Nat) (f f' : XF) (h : xIter j f = some f') : ∃ n, j ≤ n ∧ steps n f.cfg = some f'.cfg := by
  induction j generalizing f with
  | zero => simp only [xIter, Option.some.injEq] at h; subst h; exact ⟨0, Nat.le_refl _, rfl⟩
  | succ j ih =>
    simp only [xIter] at h
    cases hp : xpass f with
    | none => simp [hp] at h
    | some f1 =>
      simp only [hp, Option.bind_some] at h
      obtain ⟨n1, hn1, h1⟩ := xpass_sound f f1 hp
      obtain ⟨n2, hn2, h2⟩ := ih f1 h
      exact ⟨n1 + n2, by omega, steps_seq trans h1 h2⟩

/-- A normal frame (B-right moment, end `e.0`) reaches the extended frame `⟨gs, (01)^(e-1)⟩`. -/
theorem toX_reach (e : Nat) (gs : List Grp) (he : 1 ≤ e) :
    ∃ n, steps n (Frame.cfg ⟨e, gs⟩) = some (XF.cfg ⟨gs, repw (e - 1) [false, true]⟩) := by
  obtain ⟨n, -, h⟩ := start_e e he (GL gs blank)
  refine ⟨n, ?_⟩
  have : endR e = app (repw (e - 1) [false, true]) blank := by
    rw [← endR_eq]; congr 1; omega
  rw [this] at h
  exact h

end H89727
