import Fast
import Deep

/-!
# From the simulator's checkpoint to the lower bound: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  The checked simulator (`frun`, Fast.lean) runs from blank tape to a checkpoint of the second counter, about step
8*10^15.  There the tape is compared, cell by cell, with the tape of `deep` (Deep.lean): nine levels, the lowest level, bottom 17,
a stock of 6,291,404 words and the counter `beta` left of it.  `beta` takes the r = 571,945 packets needed (`itN`).  So the
machine goes on for at least 4^(9 + 2 r) steps (`long_run_of`).  The run itself is evaluated in LongRun.lean.
-/

namespace H60438

open TM

/-- The tape a list of (word, count) stands for, in front of X. -/
def mD : List (List Bool × Nat) → Tape → Tape
  | [], X => X
  | (w, n) :: M, X => rep n w (mD M X)

theorem mD_append (a b : List (List Bool × Nat)) (X : Tape) : mD (a ++ b) X = mD a (mD b X) := by
  induction a with
  | nil => rfl
  | cons p a ih => simp only [List.cons_append, mD, ih]

/-- Reads the model tape off the simulator's tape (first the cells cs, then the runs S); returns what is left of it.
The model is at the cells ms, then n words w, then M. -/
def eat : Nat → List Bool → FSide → List Bool → List Bool → Nat → List (List Bool × Nat) → Option (List Bool × FSide)
  | 0, _, _, _, _, _, _ => none
  | f + 1, c :: cs, S, m :: ms, w, n, M => if c = m then eat f cs S ms w n M else none
  | _ + 1, [], [], _ :: _, _, _, _ => none
  | f + 1, [], (_, 0) :: S, m :: ms, w, n, M => eat f [] S (m :: ms) w n M
  | f + 1, [], (v, k + 1) :: S, m :: ms, w, n, M => eat f (bl v) ((v, k) :: S) (m :: ms) w n M
  | f + 1, cs, S, [], w, n + 1, M => eat f cs S w w n M
  | f + 1, cs, S, [], _, 0, (w, n) :: M => eat f cs S [] w n M
  | _ + 1, cs, S, [], _, 0, [] => some (cs, S)

theorem eat_sound : ∀ (f : Nat) (cs : List Bool) (S : FSide) (ms w : List Bool) (n : Nat) (M : List (List Bool × Nat))
    (o : List Bool × FSide), eat f cs S ms w n M = some o →
    app cs (dn S) = app ms (rep n w (mD M (app o.1 (dn o.2)))) := by
  intro f
  induction f with
  | zero => intro cs S ms w n M o h; simp [eat] at h
  | succ f ih =>
    intro cs S ms w n M o h
    unfold eat at h
    split at h
    · contradiction
    · rename_i e; cases e
      split at h
      · rename_i hc; subst hc
        exact congrArg _ (ih _ _ _ _ _ _ _ h)
      · cases h
    · cases h
    · rename_i e; cases e; have h2 := ih _ _ _ _ _ _ _ h; exact h2
    · rename_i e; cases e; have h2 := ih _ _ _ _ _ _ _ h; exact h2
    · rename_i e; cases e; have h2 := ih _ _ _ _ _ _ _ h; exact h2
    · rename_i e; cases e; have h2 := ih _ _ _ _ _ _ _ h; exact h2
    · simp only [Option.some.injEq] at h; subst h; rfl

/-- The runs of a counter. -/
def mE : List It → List (List Bool × Nat)
  | [] => []
  | It.lev d n :: r => (uL, n) :: (SL d, 1) :: mE r
  | It.ink k :: r => (uL, 1) :: (IL k, 1) :: mE r
  | It.zone b m x :: r => (BL b, 1) :: (wL, m) :: (XL x, 1) :: mE r

theorem mD_mE : ∀ (l : List It) (X : Tape), mD (mE l) X = encN l X
  | [], _ => rfl
  | It.lev d n :: r, X => by simp only [mE, mD, encN, rep_one, mD_mE r]
  | It.ink k :: r, X => by simp only [mE, mD, encN, rep_one, mD_mE r]
  | It.zone b m x :: r, X => by simp only [mE, mD, encN, rep_one, mD_mE r]

/-- The runs of a row of levels. -/
def mR : List (Nat × Nat × Nat) → List (List Bool × Nat)
  | [] => []
  | (k, d, n) :: l => (uL, n + 1) :: (MK k d, 1) :: mR l

theorem mD_mR : ∀ (l : List (Nat × Nat × Nat)) (X : Tape), mD (mR l) X = rowD l X
  | [], _ => rfl
  | (k, d, n) :: l, X => by simp only [mR, mD, rowD, Lv, rep_one, mD_mR l]

/-- The nine upper levels at the checkpoint: (kind, digit, block length less one), nearest first. -/
def top : List (Nat × Nat × Nat) :=
  [(8, 0, 1826572), (7, 3, 456617), (6, 2, 114146), (0, 0, 28533), (5, 2, 7132), (4, 0, 1774), (3, 1, 439), (2, 1, 103), (0, 0, 18)]

/-- The counter left of the stock. -/
def beta : List It :=
  [.lev 3 3145727, .ink 4, .lev 3 786420, .ink 0, .lev 2 196596, .lev 3 49148, .ink 0, .lev 1 12279, .lev 1 3069, .ink 0,
   .lev 2 760, .lev 1 189, .ink 0, .lev 2 40, .lev 1 9]

/-- The model tape at a checkpoint: a row l of levels, the lowest level (n + 1 words), bottom 17, the stock of m words and a counter. -/
def model (l : List (Nat × Nat × Nat)) (n m : Nat) (beta : List It) : List (List Bool × Nat) :=
  (tailD, 1) :: (mR l ++ (uL, n + 1) :: (MK 0 3, 1) :: (BL 17, 1) :: (wL, m) :: (XL 0, 1) :: mE beta)

theorem mD_model (l : List (Nat × Nat × Nat)) (n m : Nat) (b : List It) (X : Tape) :
    mD (model l n m b) X = app tailD (rowD l (Lv 0 3 (n + 1) (app (BL 17) (stk m (encN b X))))) := by
  simp only [model, mD, mD_append, mD_mR, mD_mE, Lv, stk, rep_one]

/-- The run from blank tape ends at the checkpoint given by l, n and b, with a stock for r rounds, and the counter b takes r packets. -/
def reach (fuel : Nat) (l : List (Nat × Nat × Nat)) (n r : Nat) (b : List It) : Bool :=
  l.all (fun p => decide (p.1 < 9 ∧ p.2.1 < 4)) && (itN r b).isSome &&
  match frun fuel Memo.empty .A true [] [] with
  | some (.D, true, L, []) => (eat 1000000000 [] L [] [] 0 (model l n (11 * r + 9) b)).isSome
  | _ => false

theorem long_run_of (fuel : Nat) (l : List (Nat × Nat × Nat)) (n r : Nat) (b : List It) (h : reach fuel l n r b = true) :
    ∃ s c, 4 ^ (l.length + 2 * r) ≤ s ∧ steps s init = some c := by
  unfold reach at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hl, ho⟩, h⟩ := h
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ho
  split at h
  · rename_i L e
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨s1, h1⟩ := frun_reach _ _ _ _ _ _ _ e
    have h2 : dn L = mD (model l n (11 * r + 9) b) (app p.1 (dn p.2)) := eat_sound _ _ _ _ _ _ _ _ hp
    obtain ⟨s2, c, hs, h3⟩ := deep l (fun p hp => of_decide_eq_true (hl p hp)) n r b o ho (app p.1 (dn p.2))
    refine ⟨s1 + s2, c, Nat.le_trans hs (Nat.le_add_left _ _), steps_seq trans h1 ?_⟩
    show steps s2 ⟨dn L, blank, .D⟩ = some c
    rw [h2, mD_model]; exact h3
  · cases h

theorem all_steps {N : Nat} (h : ∃ s c, N ≤ s ∧ steps s init = some c) (n : Nat) (hn : n ≤ N) : ∃ c, steps n init = some c := by
  obtain ⟨s, c, hs, h1⟩ := h
  exact steps_le trans (b := s - n) (by rw [Nat.add_sub_cancel' (Nat.le_trans hn hs)]; exact h1)

end H60438
