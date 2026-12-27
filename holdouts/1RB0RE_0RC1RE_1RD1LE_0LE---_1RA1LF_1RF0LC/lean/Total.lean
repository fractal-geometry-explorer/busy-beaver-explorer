import Count
import TM.MapOrbit

/-!
# The visit map without gaps: halting is exactly "three walls `00` touch in front of the carry"

`wstep` of `Visit.lean` is undefined on some words from which the machine goes on.  Here the whole visit, for every word whose
walls `1` have a gap behind them (`Good`; the visits keep this).  `sweep ws` is what the head does from the gap in front of `ws`
until it is back there.  It comes back in one of three modes:

* `E`, normal: `d` more copies of `10` in that gap, then the walls `w`;
* `F`, D-mode: the same;
* `C`: a `000` pair was returned over in normal mode.  Three more cells to the left decide what follows: a gap there gives D-mode and
  loses one copy, a wall `0` with gap 1 is passed in the same mode, another `000` pair leads back to normal mode.

`none`: the head meets exactly four 0s and then a 1, which is the halt.  Five 0s or more turn the head like the blank end of the tape.

`halts_iff`: **from a good word the machine halts if and only if the map `vstep` stops**; `halts_iff_start`, `halts_iff_180268`, `halts_iff_C`: the
three machines with this table from blank tape.  Checked against the machine on 60,000 random words: `py/total_twin.py`.
-/

namespace H18046

open TM

/-! ## The map -/

inductive Md where
  | E | F | C
  deriving DecidableEq, Repr

/-- The return over a wall `0` with gap `m + 1`. -/
def over1 (m : Nat) : Md × Nat × Ws → Md × Nat × Ws
  | (.E, d, w) => (.E, 1, (true, m + d) :: w)
  | (.F, d, w) => (.F, 0, (true, m + 1 + d) :: w)
  | (.C, d, w) => if m = 0 then (.C, 0, (true, d + 1) :: w) else (.F, 0, (true, m) :: (true, 2) :: (false, d) :: w)

/-- The return over a `000` pair with gap `b + 1` behind it. -/
def over2 (b : Nat) : Md × Nat × Ws → Md × Nat × Ws
  | (.E, d, w) => (.C, b + d, w)
  | (.F, d, w) => (.E, b + 2 + d, w)
  | (.C, d, w) => (.E, b + 1, (true, 2) :: (false, d) :: w)

def sweep : Ws → Option (Md × Nat × Ws)
  | [] => some (.F, 0, [(true, 1)])
  | (true, c) :: r => some (.E, 1, (false, c - 1) :: r)
  | (false, m + 1) :: r => (sweep r).map (over1 m)
  | [(false, 0)] => some (.F, 0, [(true, 1)])
  | (false, 0) :: (true, c) :: r => some (.E, c + 1, r)
  | (false, 0) :: (false, b + 1) :: r => (sweep r).map (over2 b)
  | [(false, 0), (false, 0)] => some (.F, 0, [(true, 1)])
  | (false, 0) :: (false, 0) :: (true, c) :: r => some (.C, 0, (false, c - 1) :: r)
  | (false, 0) :: (false, 0) :: (false, _ + 1) :: _ => none
  | [(false, 0), (false, 0), (false, 0)] => some (.F, 0, [(true, 1)])
  | (false, 0) :: (false, 0) :: (false, 0) :: (true, _) :: _ => none
  | (false, 0) :: (false, 0) :: (false, 0) :: (false, g) :: r => some (.F, 0, (true, 1) :: (false, g) :: r)

/-- The left end of the tape: normal mode adds two copies to the first gap, the other modes make a new lowest wall. -/
def home (a : Nat) : Md × Nat × Ws → Nat × Ws
  | (.E, d, w) => (a + 1 + d, trimF w)
  | (.F, d, w) => (0, trimF ((false, a + 1 + d) :: w))
  | (.C, d, w) => (0, trimF ((false, a) :: (true, 2) :: (false, d) :: w))

/-- **One visit**; `none` if the machine halts in it. -/
def vstep (s : Nat × Ws) : Option (Nat × Ws) := (sweep s.2).map (home s.1)

/-! ## The proof -/

def Good (ws : Ws) : Prop := ∀ x ∈ ws, x.1 = true → 1 ≤ x.2

theorem good_nil : Good [] := by intro x h; cases h

theorem good_cons {s : Bool} {g : Nat} {ws : Ws} : Good ((s, g) :: ws) ↔ (s = true → 1 ≤ g) ∧ Good ws := by
  simp [Good]

theorem good_trimF {ws : Ws} (h : Good ws) : Good (trimF ws) := by
  induction ws with
  | nil => exact h
  | cons x ws ih =>
    obtain ⟨s, g⟩ := x
    have h' := good_cons.1 h
    have i := ih h'.2
    simp only [trimF]
    split
    · split
      · exact good_nil
      · exact good_cons.2 ⟨h'.1, good_nil⟩
    · rename_i w ws' e
      rw [e] at i
      exact good_cons.2 ⟨h'.1, i⟩

/-- What the head does from `E> (01)^p 0 X`, by the answer of `sweep`. -/
def Does (X : Tape) : Option (Md × Nat × Ws) → Prop
  | none => ∀ p L, Halts trans ⟨L, rep p [false, true] (cons false X), .E⟩
  | some (.E, d, w) => (∀ p L, Star trans ⟨L, rep p [false, true] (cons false X), .E⟩
      ⟨L, cons true (rep p [true, false] (rep d [true, false] (encW w))), .E⟩) ∧ 1 ≤ d ∧ Good w
  | some (.F, d, w) => (∀ p L, Star trans ⟨L, rep p [false, true] (cons false X), .E⟩
      ⟨L, cons true (rep p [true, false] (rep d [true, false] (encW w))), .F⟩) ∧ Good w
  | some (.C, d, w) => (∀ L, Star trans ⟨L, cons false X, .E⟩
      ⟨L, app [true, false, true, true, false] (rep d [true, false] (encW w)), .C⟩) ∧ Good w

theorem star {n : Nat} {c c' : Cfg St} (h : steps n c = some c') : Star trans c c' := ⟨n, h⟩

theorem rep_add10 (a b : Nat) (X : Tape) : rep a [true, false] (rep b [true, false] X) = rep (a + b) [true, false] X := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [show a + 1 + b = (a + b) + 1 by omega]; simp only [rep, ih]

/-- Out of mode `C` over a gap: D-mode. -/
theorem c_gap (q : Nat) (L V : Tape) :
    Star trans ⟨rep (q + 1) [false, true] L, app [true, false, true, true, false] V, .C⟩
      ⟨L, cons true (rep q [true, false] (app [true, true, false, true, false, false] V)), .F⟩ :=
  (star (n := 14) (c' := ⟨rep q [false, true] L, cons true (app [true, true, false, true, false, false] V), .F⟩) rfl).trans
    (star (fl_pair q L _))

/-- The right sweep over a wall `0` with gap `m + 1`. -/
theorem go1 (m : Nat) (X : Tape) (p : Nat) (L : Tape) :
    Star trans ⟨L, rep p [false, true] (cons false (cons false (rep (m + 1) [true, false] X))), .E⟩
      ⟨app [true, true, true] (rep p [false, true] L), rep m [false, true] (cons false X), .E⟩ := by
  refine (star (e_cross p L _)).trans (star (n := 3) ?_)
  rw [rep_one_ten, ← zero_rot]; exact pass _ _

/-- The right sweep over a `000` pair with gap `b + 1`. -/
theorem go2 (b : Nat) (X : Tape) (p : Nat) (L : Tape) :
    Star trans ⟨L, rep p [false, true] (cons false (cons false (cons false (rep (b + 1) [true, false] X)))), .E⟩
      ⟨app [false, true, true, true] (rep p [false, true] L), rep b [false, true] (cons false X), .E⟩ := by
  refine (star (e_cross p L _)).trans (star (n := 6) ?_)
  rw [rep_one_ten, ← zero_rot]; exact pass_pair _ _

theorem over1_does {X : Tape} {o : Md × Nat × Ws} (m : Nat) (h : Does X (some o)) :
    Does (cons false (rep (m + 1) [true, false] X)) (some (over1 m o)) := by
  have go := go1 m X
  obtain ⟨md, d, w⟩ := o
  cases md with
  | E =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨fun p L => ?_, Nat.le_refl 1, good_cons.2 ⟨fun _ => by omega, h3⟩⟩
    have e := (go p L).trans ((h1 m _).trans ((star (el_ones (rep p [false, true] L) _)).trans (star (el_pair p L _))))
    simp only [rep_add10] at e
    exact e
  | F =>
    obtain ⟨h1, h3⟩ := h
    refine ⟨fun p L => ?_, good_cons.2 ⟨fun _ => by omega, h3⟩⟩
    have e := (go p L).trans ((h1 m _).trans ((star (fl_ones (rep p [false, true] L) _)).trans (star (fl_pair p L _))))
    simp only [rep_add10] at e
    rw [show m + 1 + d = (m + d) + 1 by omega]
    exact e
  | C =>
    obtain ⟨h1, h3⟩ := h
    simp only [over1]
    split
    · rename_i hm; subst hm
      refine ⟨fun L => ?_, good_cons.2 ⟨fun _ => by omega, h3⟩⟩
      exact (go 0 L).trans ((h1 _).trans (star (n := 3) rfl))
    · rename_i hm
      obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
      refine ⟨fun p L => ?_, good_cons.2 ⟨fun _ => by omega, good_cons.2 ⟨fun _ => by omega, good_cons.2 ⟨by simp, h3⟩⟩⟩⟩
      have e := (go p L).trans ((star (e_cross (q + 1) _ _)).trans ((h1 _).trans ((c_gap q _ _).trans
        ((star (fl_ones (rep p [false, true] L) _)).trans (star (fl_pair p L _))))))
      exact e

theorem over2_does {X : Tape} {o : Md × Nat × Ws} (b : Nat) (h : Does X (some o)) :
    Does (cons false (cons false (rep (b + 1) [true, false] X))) (some (over2 b o)) := by
  have go := go2 b X
  obtain ⟨md, d, w⟩ := o
  cases md with
  | E =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨fun L => ?_, h3⟩
    have e := (go 0 L).trans ((h1 b _).trans (star (n := 6) (c' := ⟨L, app [true, false, true, true, false] _, .C⟩) rfl))
    simp only [rep_add10] at e
    exact e
  | F =>
    obtain ⟨h1, h3⟩ := h
    refine ⟨fun p L => ?_, by omega, h3⟩
    have e := (go p L).trans ((h1 b _).trans ((star (fl_pairleft (rep p [false, true] L) _)).trans (star (el_pair p L _))))
    simp only [rep_add10] at e
    rw [show b + 2 + d = (b + d) + 1 + 1 by omega]
    exact e
  | C =>
    obtain ⟨h1, h3⟩ := h
    refine ⟨fun p L => ?_, by omega, good_cons.2 ⟨fun _ => by omega, good_cons.2 ⟨by simp, h3⟩⟩⟩
    refine (go p L).trans ?_
    cases b with
    | zero =>
      exact (h1 _).trans ((star (n := 16) (c' := ⟨rep p [false, true] L, cons true (app [true, false]
        (app [true, true, false, true, false, false] _)), .E⟩) rfl).trans (star (el_pair p L _)))
    | succ q =>
      exact (star (e_cross (q + 1) _ _)).trans ((h1 _).trans ((c_gap q _ _).trans
        ((star (fl_pairleft (rep p [false, true] L) _)).trans (star (el_pair p L _)))))

/-- Five 0s or more: the head turns, in D-mode. -/
theorem five (Y : Tape) (p : Nat) (L : Tape) :
    Star trans ⟨L, rep p [false, true] (app [false, false, false, false, false] Y), .E⟩
      ⟨L, cons true (rep p [true, false] (app [true, true, false, false] Y)), .F⟩ :=
  (star (e_cross p L _)).trans ((star (n := 10) (c' := ⟨rep p [false, true] L, cons true (app [true, true, false, false] Y), .F⟩) rfl).trans
    (star (fl_pair p L _)))

/-- Exactly four 0s: the halt. -/
theorem four (Y : Tape) (p : Nat) (L : Tape) :
    Halts trans ⟨L, rep p [false, true] (app [false, false, false, false, true] Y), .E⟩ :=
  Halts.pre (star (e_cross p L _)) ⟨4, _, rfl, rfl⟩

theorem blank5 : app [false, false, false, false] blank = blank := by simp only [app, cons_false_blank]

theorem sweep_does (ws : Ws) (hg : Good ws) : Does (encW ws) (sweep ws) := by
  have ovf : Does blank (some (.F, 0, [(true, 1)])) := by
    refine ⟨fun p L => ?_, good_cons.2 ⟨fun _ => Nat.le_refl 1, good_nil⟩⟩
    have e := five blank p L
    simp only [app, cons_false_blank] at e
    simp only [encW, rep, app, cons_false_blank]
    exact e
  fun_induction sweep ws with
  | case1 => exact ovf
  | case2 c r =>
    have h := good_cons.1 hg
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by have := h.1 rfl; omega⟩
    exact ⟨fun p L => star (turn_one c (encW r) p L), Nat.le_refl 1, good_cons.2 ⟨by simp, h.2⟩⟩
  | case3 m r ih =>
    have h := ih (good_cons.1 hg).2
    cases hs : sweep r with
    | none =>
      rw [hs] at h
      intro p L
      exact Halts.pre (go1 m _ p L) (h m _)
    | some o => rw [hs] at h; exact over1_does m h
  | case4 => simp only [encW, rep, cons_false_blank]; exact ovf
  | case5 c r =>
    have h := good_cons.1 (good_cons.1 hg).2
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by have := h.1 rfl; omega⟩
    exact ⟨fun p L => star (turn_annihilate c (encW r) p L), by omega, h.2⟩
  | case6 b r ih =>
    have h := ih (good_cons.1 (good_cons.1 hg).2).2
    cases hs : sweep r with
    | none =>
      rw [hs] at h
      intro p L
      exact Halts.pre (go2 b _ p L) (h b _)
    | some o => rw [hs] at h; exact over2_does b h
  | case7 => simp only [encW, rep, cons_false_blank]; exact ovf
  | case8 c r =>
    have h := good_cons.1 (good_cons.1 (good_cons.1 hg).2).2
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by have := h.1 rfl; omega⟩
    refine ⟨fun L => ?_, good_cons.2 ⟨by simp, h.2⟩⟩
    exact star (n := 12) rfl
  | case9 g r => intro p L; exact four _ p L
  | case10 => simp only [encW, rep, cons_false_blank]; exact ovf
  | case11 c r => intro p L; exact four _ p L
  | case12 g r =>
    refine ⟨fun p L => ?_, good_cons.2 ⟨fun _ => Nat.le_refl 1, good_cons.2 ⟨by simp, ?_⟩⟩⟩
    · exact five (rep g [true, false] (encW r)) p L
    · exact (good_cons.1 (good_cons.1 (good_cons.1 (good_cons.1 hg).2).2).2).2

/-- The configurations of a word. -/
def At (s : Nat × Ws) (c : Cfg St) : Prop := Good s.2 ∧ c = ⟨blank, visitR s.1 s.2, .F⟩

theorem vstep_lands (s : Nat × Ws) (c : Cfg St) (h : At s c) : Lands trans At c (vstep s) := by
  obtain ⟨a, ws⟩ := s
  obtain ⟨hg, rfl⟩ := h
  have hd := sweep_does ws hg
  have go : Plus trans ⟨blank, visitR a ws, .F⟩ ⟨blank, rep (a + 1) [false, true] (cons false (encW ws)), .E⟩ := by
    refine ⟨2, ?_⟩
    rw [← zero_rot]
    conv => lhs; rw [← cons_false_blank]
    exact steps_congr trans rfl rfl
  unfold vstep
  cases hs : sweep ws with
  | none => rw [hs] at hd; exact Halts.pre go.star (hd _ _)
  | some o =>
    rw [hs] at hd
    obtain ⟨md, d, w⟩ := o
    have fin_F : ∀ (Z : Tape), Star trans ⟨blank, cons true Z, .F⟩ ⟨blank, cons false (cons true (cons false Z)), .F⟩ := by
      intro Z
      have e := star (end_D blank Z)
      simp only [cons_false_blank] at e; exact e
    cases md with
    | E =>
      obtain ⟨h1, _, h3⟩ := hd
      refine ⟨_, go.trans_star ((h1 (a + 1) blank).trans (c := ⟨blank, visitR (a + 1 + d) (trimF w), .F⟩) ⟨1, ?_⟩), good_trimF h3, rfl⟩
      rw [rep_add10, visitR, trimF_eq, encW_trimW]
      show some _ = some _
      congr 2
    | F =>
      obtain ⟨h1, h3⟩ := hd
      refine ⟨_, go.trans_star ((h1 (a + 1) blank).trans (fin_F _)), good_trimF (good_cons.2 ⟨by simp, h3⟩), ?_⟩
      simp only [home, visitR, trimF_eq, encW_trimW, encW, rep_add10]
      rfl
    | C =>
      obtain ⟨h1, h3⟩ := hd
      refine ⟨_, go.trans_star ((star (e_cross (a + 1) blank _)).trans ((h1 _).trans ((c_gap a blank _).trans (fin_F _)))),
        good_trimF (good_cons.2 ⟨by simp, good_cons.2 ⟨by simp, good_cons.2 ⟨by simp, h3⟩⟩⟩), ?_⟩
      simp only [home, visitR, trimF_eq, encW_trimW, encW]
      rfl

/-- **From the word of a visit, the machine halts if and only if the map `vstep` stops**: exactly when at some visit the carry meets
three walls `00` that touch (four 0s, then a 1). -/
theorem halts_iff {q : St} {n : Nat} {w : Nat × Ws} (hg : Good w.2)
    (hr : TM.steps trans n (blankCfg q) = some ⟨blank, visitR w.1 w.2, .F⟩) :
    Halts trans (blankCfg q) ↔ ∃ j, orbit vstep w j = none :=
  halts_iff_orbit ⟨n, _, hr, hg, rfl⟩ vstep_lands

theorem halts_iff_start : HaltsFromBlank ↔ ∃ j, orbit vstep w0 j = none :=
  halts_iff (q := .A) (by simp [Good, w0]) reach_w0

end H18046

namespace Kin18046

open TM

theorem halts_iff_180268 : Halts H180268 (blankCfg S6.A) ↔ ∃ j, orbit H18046.vstep H18046.wE j = none :=
  (halts_rename H18046.trans H180268 f1 rename1 H18046.St.E).trans (H18046.halts_iff (by simp [H18046.Good, H18046.wE]) H18046.reach_wE)

theorem halts_iff_C : Halts HC (blankCfg S6.A) ↔ ∃ j, orbit H18046.vstep H18046.wC j = none :=
  (halts_rename H18046.trans HC f2 rename2 H18046.St.C).trans (H18046.halts_iff (by simp [H18046.Good, H18046.wC]) H18046.reach_wC)

end Kin18046
