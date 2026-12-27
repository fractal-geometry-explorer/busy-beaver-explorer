import Chain
import Fast

/-!
# From blank tape through the chain of stocks: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  The fast simulator (`frun`, Fast.lean) runs from blank tape to a checkpoint of the second counter.  `ofF` writes its tape as
segments, all of it down to the blank cells, and `driveB` goes on from there with the rules of Chain.lean.  Where the tape list ends there
are only blank cells, so `driveB` may add some.  `chain_steps`: the machine makes at least 4^g steps, for the g it returns.
-/

namespace H60438

open TM

set_option maxRecDepth 20000

/-- A rotation of the word p^k that a block shows, if it is one: how many cells to skip. -/
def rot (b p : List Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, i => if b.drop i ++ b.take i = p then some i else rot b p f (i + 1)

theorem rot_sound {b p : List Bool} : ∀ (f i : Nat) {j : Nat}, rot b p f i = some j → b.drop j ++ b.take j = p
  | 0, _, _, h => by simp [rot] at h
  | f + 1, i, j, h => by
    unfold rot at h; split at h
    · rename_i e; simp only [Option.some.injEq] at h; subst h; exact e
    · exact rot_sound f _ h

theorem rep_shift (x y : List Bool) (n : Nat) (T : Tape) : rep (n + 1) (x ++ y) T = app x (rep n (y ++ x) (app y T)) := by
  induction n with
  | zero => show app (x ++ y) T = _; rw [← app_app]; rfl
  | succ n ih =>
    show app (x ++ y) (rep (n + 1) (x ++ y) T) = _
    rw [ih, ← app_app]
    show app x (app y (app x _)) = app x (app (y ++ x) _)
    rw [← app_app]

theorem rep_U (n k : Nat) (T : Tape) : rep n (U k) T = rep (n * k) uL T := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih => show app (U k) (rep n (U k) T) = _; rw [ih, app_U, ← rep_add]; congr 1; rw [Nat.succ_mul, Nat.add_comm]

theorem rep_Wn (n k : Nat) (T : Tape) : rep n (Wn k) T = rep (n * k) wL T := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih => show app (Wn k) (rep n (Wn k) T) = _; rw [ih, app_Wn, ← rep_add]; congr 1; rw [Nat.succ_mul, Nat.add_comm]

/-- n copies of a string as plain cells. -/
def copies (b : List Bool) : Nat → List Sg → List Sg
  | 0, T => T
  | n + 1, T => copies b n (cLit b T)

theorem copies_enc (b : List Bool) : ∀ (n : Nat) (T : List Sg) (L : Tape), encS (copies b n T) L = rep n b (encS T L)
  | 0, _, _ => rfl
  | n + 1, T, L => by unfold copies; rw [copies_enc b n, cLit_enc, rep_app_comm]

/-- A run of 24-cell blocks as segments. -/
def runSg (b : List Bool) : Nat → List Sg → List Sg
  | 0, T => T
  | n + 1, T =>
    match rot b (U 4) 24 0 with
    | some i => cLit (b.take i) (cU (n * 4) (cLit (b.drop i) T))
    | none => match rot b (Wn 3) 24 0 with
      | some i => cLit (b.take i) (cW (n * 3) (cLit (b.drop i) T))
      | none => copies b (n + 1) T

theorem runSg_enc (b : List Bool) (n : Nat) (T : List Sg) (L : Tape) : encS (runSg b n T) L = rep n b (encS T L) := by
  unfold runSg; split
  · rfl
  · rename_i n
    split
    · rename_i i h
      rw [cLit_enc, cU_enc, cLit_enc, ← rep_U, ← rot_sound _ _ h, ← rep_shift, List.take_append_drop]
    · split
      · rename_i i h
        rw [cLit_enc, cW_enc, cLit_enc, ← rep_Wn, ← rot_sound _ _ h, ← rep_shift, List.take_append_drop]
      · exact copies_enc _ _ _ _

/-- The fast simulator's tape, nearest run last. -/
def ofF (S : FSide) : List Sg := S.reverse.foldl (fun T p => runSg (bl p.1) p.2 T) []

theorem ofF_enc (S : FSide) : encS (ofF S) blank = dn S := by
  unfold ofF
  rw [List.foldl_reverse]
  induction S with
  | nil => rfl
  | cons p S ih => simp only [List.foldr_cons, runSg_enc, ih]; rfl

/-- Blank cells at the end of the list. -/
def padZ (T : List Sg) : List Sg := T ++ [.lit (List.replicate 64 false)]

theorem encS_append (A B : List Sg) (L : Tape) : encS (A ++ B) L = encS A (encS B L) := by
  induction A with
  | nil => rfl
  | cons s A ih => cases s <;> simp only [List.cons_append, encS, ih]

theorem padZ_enc (T : List Sg) : encS (padZ T) blank = encS T blank := by
  unfold padZ; rw [encS_append]
  show encS T (app (List.replicate 64 false) blank) = _
  rw [MR.app_replicate_false_blank]

/-- The driver on a tape that is blank behind the list; z counts how often blank cells are added. -/
def driveB (fu : Nat) : Nat → Nat → Run → Nat × Run
  | 0, z, x => (z, x)
  | n + 1, z, x => match next fu x with
    | some y => driveB fu n z y
    | none => match next fu { x with T := padZ x.T } with
      | some y => driveB fu n (z + 1) y
      | none => (z, x)

theorem driveB_sound {fu : Nat} {X0 : Tape} : ∀ (n z : Nat) {x : Run}, Gets blank X0 x → Gets blank X0 (driveB fu n z x).2
  | 0, _, _, h => h
  | n + 1, z, x, h => by
    unfold driveB; split
    · rename_i y e; exact driveB_sound n _ (next_sound e h)
    · split
      · rename_i y e
        refine driveB_sound n _ (next_sound e ?_)
        obtain ⟨t, f, r, k, g⟩ := h
        exact ⟨t, f, r, by rw [padZ_enc]; exact k, g⟩
      · exact h

/-- From blank tape: `fuel` moves of the fast simulator, then n steps of the driver. -/
def chainR (fuel n : Nat) : Option (Nat × Run) :=
  match frun fuel Memo.empty .A true [] [] with
  | some (.D, true, L, []) => (cutS tailD (ofF L)).map fun T => driveB 100000000 n 0 ⟨0, 0, T, []⟩
  | _ => none

/-- **The machine makes at least 4^g steps from blank tape**, for the g the computation returns. -/
theorem chain_steps {fuel n : Nat} {p : Nat × Run} (h : chainR fuel n = some p) (hg : p.2.g ≠ 0) :
    ∃ s f, 4 ^ p.2.g ≤ s ∧ RowS p.2.v f ∧ steps s init = some (ckpt (f (encS p.2.T blank))) := by
  unfold chainR at h; split at h
  · rename_i L e
    obtain ⟨T, h1, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    obtain ⟨s1, k1⟩ := frun_reach _ _ _ _ _ _ _ e
    have h2 : dn L = app tailD (encS T blank) := by rw [← ofF_enc, cutS_enc h1]
    obtain ⟨t, f, r, k2, hg2⟩ := driveB_sound (fu := 100000000) (X0 := encS T blank) n 0 (x := ⟨0, 0, T, []⟩) ⟨0, id, .nil, rfl, .inr rfl⟩
    obtain ⟨s2, hs, k3⟩ := Trips.steps k2
    refine ⟨s1 + s2, f, ?_, r, steps_seq trans k1 ?_⟩
    · rcases hg2 with h | h
      · omega
      · exact absurd h hg
    · show steps s2 ⟨dn L, blank, .D⟩ = _
      rw [h2]; exact k3
  · cases h

end H60438

#print axioms H60438.chain_steps
