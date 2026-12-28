import TM.RLE
import PassForm

/-!
# A long run with the proved rounds as jumps

The run-length simulator of `TM/RLE.lean` with three jumps proved in this folder: all turns of the main loop
(`main_loops`), all eat rounds (`eats`) and all unwind rounds (`unwinds`) at once, inside any pass and at any depth of nesting.
Everything else (the conversions, the ends of the rounds, the tail, the episodes) is done by crossings and single steps.
`long_run`: what the evaluation of `run` proves; the long evaluation itself is in `LongRun.lean`.
-/

namespace H68492.Long

open TM H68492

/-! ## Reading a side of the tape as `w^n` and the rest -/

/-- The first j cells and a run behind them, if `w^n x = x u^n` for the cells x and the word u of the run. -/
def rotAt (w : List Bool) (j : Nat) (s : Side) : Option (Nat × Side) :=
  match peelLits j s with
  | some (x, (u, n) :: t) => if u.length = w.length ∧ w ++ x = x ++ u then some (n, pushCells x t) else none
  | _ => none

theorem rotAt_spec {w : List Bool} {j : Nat} {s s' : Side} {n : Nat} (h : rotAt w j s = some (n, s')) :
    den s = rep n w (den s') := by
  unfold rotAt at h
  split at h
  · rename_i x u m t e
    split at h
    · rename_i hw
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [peelLits_spec _ _ _ _ e, den_pushCells, den_cons]
      exact rep_rotate m x u w hw.2.symm (den t)
    · cases h
  · cases h

/-- `s = w^n s'` with n as large as the search finds. -/
def take (w : List Bool) : Nat → Side → Nat × Side
  | 0, s => (0, s)
  | fuel + 1, s =>
    match orL (rotAt w 0 s) fun _ => orL (rotAt w 1 s) fun _ => rotAt w 2 s with
    | some (n, s') => let r := take w fuel s'; (n + r.1, r.2)
    | none =>
      let p := peel w.length s
      if p.1 = w then let r := take w fuel p.2; (r.1 + 1, r.2) else (0, s)

theorem take_spec (w : List Bool) : ∀ (fuel : Nat) (s : Side), den s = rep (take w fuel s).1 w (den (take w fuel s).2)
  | 0, s => rfl
  | fuel + 1, s => by
    unfold take
    split
    · rename_i n s' e
      have h : den s = rep n w (den s') := by
        rcases orL_cases e with e | e
        · exact rotAt_spec e
        rcases orL_cases e with e | e <;> exact rotAt_spec e
      simp only
      rw [h, rep_add, ← take_spec w fuel s']
    · simp only
      split
      · rename_i e
        have h := peel_spec w.length s
        rw [e] at h
        simp only
        rw [h, rep_succ, ← take_spec w fuel _]
      · rfl

/-- The rest behind the cells u, if the side starts with them. -/
def lits (u : List Bool) (s : Side) : Option Side :=
  let p := peel u.length s
  if p.1 = u then some p.2 else none

theorem lits_spec {u : List Bool} {s s' : Side} (h : lits u s = some s') : den s = app u (den s') := by
  unfold lits at h
  simp only at h
  split at h
  · rename_i e
    have := peel_spec u.length s
    rw [e] at this
    cases h; exact this
  · cases h

def F : Nat := 8
abbrev w1 : List Bool := [true]
abbrev wa : List Bool := [true, false]
abbrev wb : List Bool := [true, true, false]
abbrev sep : List Bool := [false, true, false]

/-! ## The jumps -/

/-- All eat rounds but the last. -/
def jumpE (c : RCfg St) : Option (RCfg St × Nat) :=
  match c.st, lits [false] c.r with
  | .B, some s =>
    let a := take wa F s
    if a.1 < 5 then none else
    match lits sep a.2 with
    | some s2 =>
      let b := take wb F s2; let k := take w1 F c.l; let j := (a.1 - 1) / 2
      some (⟨rcons w1 (k.1 + j) k.2, ([false], 1) :: (wa, a.1 - 2 * j) :: (sep, 1) :: rcons wb (b.1 + j) b.2, .B⟩, 0)
    | none => none
  | _, _ => none

theorem jumpE_ok : JumpOK trans jumpE := by
  intro c c' n h
  unfold jumpE at h
  split at h
  · rename_i s hst e
    simp only at h
    split at h
    · cases h
    · rename_i ha
      split at h
      · rename_i s2 e2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨t, ht⟩ := eats (den (take w1 F c.l).2) (den (take wb F s2).2) (((take wa F s).1 - 1) / 2) (take w1 F c.l).1
          ((take wa F s).1 - 2 * (((take wa F s).1 - 1) / 2) - 1) (take wb F s2).1
        refine ⟨t, Nat.zero_le _, ?_⟩
        have e1 : c.toCfg = EAT (den (take w1 F c.l).2) (den (take wb F s2).2) (take w1 F c.l).1
            ((take wa F s).1 - 2 * (((take wa F s).1 - 1) / 2) - 1 + 2 * (((take wa F s).1 - 1) / 2) + 1) (take wb F s2).1 := by
          unfold RCfg.toCfg EAT
          rw [hst, ← take_spec w1 F c.l, lits_spec e, take_spec wa F s, lits_spec e2, take_spec wb F s2]
          rw [show (take wa F s).1 - 2 * (((take wa F s).1 - 1) / 2) - 1 + 2 * (((take wa F s).1 - 1) / 2) + 1 = (take wa F s).1 by omega]
          rfl
        rw [e1]
        refine ht.trans ?_
        unfold RCfg.toCfg EAT
        simp only [den_rcons, den_cons]
        rw [show (take wa F s).1 - 2 * (((take wa F s).1 - 1) / 2) - 1 + 1 = (take wa F s).1 - 2 * (((take wa F s).1 - 1) / 2) by omega]
        rfl
      · cases h
  · cases h

/-- All unwind rounds. -/
def jumpU (c : RCfg St) : Option (RCfg St × Nat) :=
  match c.st, lits [true] c.r with
  | .C, some s =>
    let k := take w1 F c.l
    if k.1 < 6 then none else
    let a := take wa F s
    if a.1 < 3 then none else
    match lits sep a.2 with
    | some s2 =>
      let b := take wb F s2
      some (⟨rcons w1 (k.1 % 3) k.2, ([true], 1) :: (wa, a.1) :: (sep, 1) :: rcons wb (b.1 + k.1 / 3) b.2, .C⟩, 0)
    | none => none
  | _, _ => none

theorem jumpU_ok : JumpOK trans jumpU := by
  intro c c' n h
  unfold jumpU at h
  split at h
  · rename_i s hst e
    simp only at h
    split at h
    · cases h
    split at h
    · cases h
    · rename_i hk ha
      split at h
      · rename_i s2 e2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨t, ht⟩ := unwinds (den (take w1 F c.l).2) (den (take wb F s2).2) ((take wa F s).1 - 3) ((take w1 F c.l).1 / 3)
          ((take w1 F c.l).1 % 3) (take wb F s2).1
        refine ⟨t, Nat.zero_le _, ?_⟩
        have e1 : c.toCfg = UNW (den (take w1 F c.l).2) (den (take wb F s2).2) ((take w1 F c.l).1 % 3 + 3 * ((take w1 F c.l).1 / 3))
            ((take wa F s).1 - 3 + 3) (take wb F s2).1 := by
          unfold RCfg.toCfg UNW
          rw [hst, Nat.mod_add_div, ← take_spec w1 F c.l, lits_spec e, take_spec wa F s, lits_spec e2, take_spec wb F s2]
          rw [show (take wa F s).1 - 3 + 3 = (take wa F s).1 by omega]
          rfl
        rw [e1]
        refine ht.trans ?_
        unfold RCfg.toCfg UNW
        simp only [den_rcons, den_cons]
        rw [show (take wa F s).1 - 3 + 3 = (take wa F s).1 by omega]
        rfl
      · cases h
  · cases h

theorem den_nil : den [] = blank := rfl

/-- All turns of the main loop. -/
def jumpM (c : RCfg St) : Option (RCfg St × Nat) :=
  match c.st, c.l, lits [false, false] c.r with
  | .B, [], some s =>
    let a := take wa F s
    match lits sep a.2 with
    | some s2 =>
      let b := take wb F s2
      if b.1 = 0 ∨ a.1 ≠ 6 * b.1 + 4 then none else
      let g := take wa F b.2
      if g.1 < 2 then none else
      match lits sep g.2 with
      | some s3 => let m := g.1 / 2
        some (⟨[], ([false], 1) :: ([false], 1) :: (wa, a.1 + 6 * m) :: (sep, 1) :: (wb, b.1 + m) :: rcons wa (g.1 % 2) ((sep, 1) :: s3), .B⟩, 0)
      | none => none
    | none => none
  | _, _, _ => none

theorem jumpM_ok : JumpOK trans jumpM := by
  intro c c' n h
  unfold jumpM at h
  split at h
  · rename_i s hst hl e
    simp only at h
    split at h
    · rename_i s2 e2
      split at h
      · cases h
      rename_i hb
      split at h
      · cases h
      split at h
      · rename_i s3 e3
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hb0 : (take wb F s2).1 ≠ 0 := fun h => hb (Or.inl h)
        have hb1 : (take wa F s).1 = 6 * (take wb F s2).1 + 4 := by
          rcases Nat.decEq (take wa F s).1 (6 * (take wb F s2).1 + 4) with h | h
          · exact absurd (Or.inr h) hb
          · exact h
        obtain ⟨t, ht⟩ := main_loops ((take wa F (take wb F s2).2).1 / 2) ((take wb F s2).1 - 1) ((take wa F (take wb F s2).2).1 % 2) (den s3)
        refine ⟨t, Nat.zero_le _, ?_⟩
        refine Eq.trans (congrArg _ ?_) (ht.trans ?_)
        · unfold RCfg.toCfg ev
          rw [hst, hl, lits_spec e, take_spec wa F s, lits_spec e2, take_spec wb F s2, take_spec wa F (take wb F s2).2, lits_spec e3]
          rw [show 6 * ((take wb F s2).1 - 1) + 10 = (take wa F s).1 by omega, show (take wb F s2).1 - 1 + 1 = (take wb F s2).1 by omega,
            Nat.mod_add_div]
          rfl
        · unfold RCfg.toCfg ev
          simp only [den_rcons, den_cons]
          congr 1
          rw [show 6 * ((take wb F s2).1 - 1 + (take wa F (take wb F s2).2).1 / 2) + 10 = (take wa F s).1 + 6 * ((take wa F (take wb F s2).2).1 / 2) by omega,
            show (take wb F s2).1 - 1 + (take wa F (take wb F s2).2).1 / 2 + 1 = (take wb F s2).1 + (take wa F (take wb F s2).2).1 / 2 by omega]
          rfl
      · cases h
    · cases h
  · cases h

/-! ## Rebuilding runs -/

/-- Put `w^n` in front of a side: joined to an equal run, or rotated behind a cell that repeats the first cell of w. -/
def pushW : Nat → List Bool → Nat → Side → Side
  | 0, w, n, s => rcons w n s
  | fuel + 1, w, n, s =>
    match s with
    | (u, m) :: t =>
      if u = w then (w, n + m) :: t else
      let p := peel w.length s
      if p.1 = w then pushW fuel w (n + 1) p.2 else
      match w, u with
      | c :: v, [d] => if d = c ∧ v ≠ [] ∧ 1 ≤ m then ([d], 1) :: pushW fuel (v ++ [c]) n (rcons [d] (m - 1) t) else rcons w n s
      | _, _ => rcons w n s
    | [] => rcons w n s

theorem den_pushW : ∀ (fuel : Nat) (w : List Bool) (n : Nat) (s : Side), den (pushW fuel w n s) = rep n w (den s)
  | 0, w, n, s => den_rcons w n s
  | fuel + 1, w, n, s => by
    unfold pushW
    split
    · rename_i u m t
      split
      · rename_i e; subst e; rw [den_cons, den_cons, rep_add]
      simp only
      split
      · rename_i e
        have h := peel_spec w.length ((u, m) :: t)
        rw [e] at h
        rw [den_pushW fuel, h, rep_app_comm]
      · split
        · rename_i c v d _ _
          split
          · rename_i hc
            obtain ⟨rfl, _, hm⟩ := hc
            rw [den_cons, den_pushW fuel, den_rcons, den_cons]
            show app [d] (rep n (v ++ [d]) (rep (m - 1) [d] (den t))) = _
            rw [rep_rotate n [d] (v ++ [d]) (d :: v) rfl]
            congr 1
            show rep (m - 1 + 1) [d] (den t) = _
            rw [Nat.sub_add_cancel hm]
          · rw [den_rcons]
        · rw [den_rcons]
    · rw [den_rcons]

/-- Do the first j cells lie in blocks of single cells or single copies of a word? -/
def single : Nat → Side → Bool
  | 0, _ => true
  | _, [] => false
  | j, (w, n) :: s => (w.length == 1 || n == 1) && (j ≤ w.length * n || single (j - w.length * n) s)

/-- Look for a copy of a word of L cells at the front that joins the next run, or for two copies. -/
def tidy (L : Nat) (s : Side) : Option Side :=
  let p := peel L s
  match p.2 with
  | (u, m) :: t =>
    if u = p.1 then some ((u, m + 1) :: t) else
    let q := peel L p.2
    if q.1 = p.1 ∧ single (2 * L) s = true then some (pushW 9 p.1 2 q.2) else none
  | [] => none

theorem den_tidy {L : Nat} {s s' : Side} (h : tidy L s = some s') : den s' = den s := by
  unfold tidy at h
  simp only at h
  have h1 := peel_spec L s
  split at h
  · rename_i u m t e
    split at h
    · rename_i eu
      simp only [Option.some.injEq] at h
      subst h
      rw [h1, e, den_cons, den_cons, ← eu, rep_succ]
    · split at h
      · rename_i eq
        have eq := eq.1
        simp only [Option.some.injEq] at h
        subst h
        have h2 := peel_spec L (peel L s).2
        rw [eq] at h2
        rw [den_pushW, h1, h2]; rfl
      · cases h
  · cases h

/-- Put one cell in front. -/
def pushC (b : Bool) (s : Side) : Side :=
  let s1 := rconsM [b] 1 s
  match s1 with
  | (_, n) :: _ => if 3 ≤ n then s1 else
    match orL (tidy 2 s1) fun _ => tidy 3 s1 with
    | some s2 => s2
    | none => s1
  | [] => s1

theorem den_pushC (b : Bool) (s : Side) : den (pushC b s) = cons b (den s) := by
  have h1 : den (rconsM [b] 1 s) = cons b (den s) := by rw [den_rconsM]; rfl
  unfold pushC
  simp only
  split
  · split
    · exact h1
    · split
      · rename_i e
        rcases orL_cases e with e | e <;> rw [den_tidy e, h1]
      · exact h1
  · exact h1

/-! ## The sweeps -/

/-- The first run as `w^n`, at a distance of at most two cells. -/
def front (w : List Bool) (s : Side) : Option (Nat × Side) :=
  match orL (rotAt w 0 s) fun _ => orL (rotAt w 1 s) fun _ => rotAt w 2 s with
  | some (n, t) => if n = 0 then none else some (n, t)
  | none => none

theorem front_spec {w : List Bool} {s s' : Side} {n : Nat} (h : front w s = some (n, s')) : den s = rep n w (den s') := by
  unfold front at h
  split at h
  · rename_i e
    split at h
    · cases h
    · cases h
      rcases orL_cases e with e | e
      · exact rotAt_spec e
      rcases orL_cases e with e | e <;> exact rotAt_spec e
  · cases h

/-- One step. -/
def one (c : RCfg St) : Option (RCfg St × Nat) :=
  let p := pop c.r
  match trans c.st p.1 with
  | none => none
  | some (w, .R, q) => some (⟨pushC w c.l, p.2, q⟩, 1)
  | some (w, .L, q) => let k := pop c.l; some (⟨k.2, pushC k.1 (pushC w p.2), q⟩, 1)

theorem one_ok : JumpOK trans one := by
  intro c c' n h
  unfold one at h
  simp only at h
  refine ReachGe.of_steps trans ?_
  have hr := den_pop c.r
  have hl := den_pop c.l
  split at h
  · cases h
  · rename_i w q e
    cases h
    show TM.steps trans 1 ⟨den c.l, den c.r, c.st⟩ = _
    rw [hr]
    simp [TM.steps, TM.step, e, RCfg.toCfg, den_pushC]
  · rename_i w q e
    cases h
    show TM.steps trans 1 ⟨den c.l, den c.r, c.st⟩ = _
    rw [hr, hl]
    simp [TM.steps, TM.step, e, RCfg.toCfg, den_pushC]

/-- State D on a 1 with a 1 on its left: right over `b^(2n)` (it becomes `a^(3n)`) or over `a^n`. -/
def swD1 (c : RCfg St) : Option (RCfg St × Nat) :=
  match lits [true] c.l with
  | none => none
  | some l =>
    match front wb c.r with
    | some (n, r) => if n < 2 then none else
      some (⟨pushC true (pushW 9 wa (3 * (n / 2)) l), rcons wb (n % 2) r, .D⟩, n / 2 * 14)
    | none =>
      match front wa c.r with
      | some (n, r) => some (⟨pushC true (pushW 9 wa n l), r, .D⟩, n * 4)
      | none => none

theorem rep_a3' (n : Nat) (s : Tape) : rep n [true, false, true, false, true, false] s = rep (3 * n) [true, false] s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 3 * (n + 1) = 3 + 3 * n by omega, rep_add 3 (3 * n), ← ih]; rfl

theorem swD1_ok {c c' : RCfg St} {n : Nat} (hq : c.st = .D) (h : swD1 c = some (c', n)) : ReachGe trans c.toCfg c'.toCfg n := by
  unfold swD1 at h
  split at h
  · cases h
  · rename_i l el
    split at h
    · rename_i m r er
      split at h
      · cases h
      cases h
      refine ReachGe.of_steps trans ?_
      have c2 : ∀ L R : Tape, TM.steps trans 14 ⟨app [true] L, app [true, true, false, true, true, false] R, .D⟩ =
        some ⟨app [true] (app [true, false, true, false, true, false] L), R, .D⟩ := fun _ _ => rfl
      have h1 := cross_r trans c2 (m / 2) (den l) (rep (m % 2) wb (den r))
      show TM.steps trans _ ⟨den c.l, den c.r, c.st⟩ = some ⟨den _, den _, _⟩
      rw [hq, lits_spec el, front_spec er, den_pushC, den_pushW, den_rcons, ← rep_a3']
      conv => lhs; rw [← Nat.div_add_mod m 2, rep_add, ← rep_two]
      rw [show (2 * (m / 2) + m % 2) = m from Nat.div_add_mod m 2]
      exact h1
    · split at h
      · rename_i m r er
        cases h
        refine ReachGe.of_steps trans ?_
        have c2 : ∀ L R : Tape, TM.steps trans 4 ⟨app [true] L, app [true, false] R, .D⟩ = some ⟨app [true] (app [true, false] L), R, .D⟩ := fun _ _ => rfl
        show TM.steps trans _ ⟨den c.l, den c.r, c.st⟩ = some ⟨den _, den _, _⟩
        rw [hq, lits_spec el, front_spec er, den_pushC, den_pushW]
        exact cross_r trans c2 m (den l) (den r)
      · cases h

/-- State D on a 0: left over `a^n`. -/
def swD0 (c : RCfg St) : Option (RCfg St × Nat) :=
  match lits [false] c.r, front wa c.l with
  | some r, some (n, l) => some (⟨l, pushC false (pushW 9 [false, true] n r), .D⟩, n * 2)
  | _, _ => none

theorem swD0_ok {c c' : RCfg St} {n : Nat} (hq : c.st = .D) (h : swD0 c = some (c', n)) : ReachGe trans c.toCfg c'.toCfg n := by
  unfold swD0 at h
  split at h
  · rename_i r m l er el
    cases h
    refine ReachGe.of_steps trans ?_
    have c2 : ∀ L R : Tape, TM.steps trans 2 ⟨app [true, false] L, app [false] R, .D⟩ = some ⟨L, app [false] (app [false, true] R), .D⟩ := fun _ _ => rfl
    show TM.steps trans _ ⟨den c.l, den c.r, c.st⟩ = some ⟨den _, den _, _⟩
    rw [hq, lits_spec er, front_spec el, den_pushC, den_pushW]
    exact cross_l trans c2 m (den l) (den r)
  · cases h

/-- State B on a 1: left over `(01)^n`. -/
def swB (c : RCfg St) : Option (RCfg St × Nat) :=
  match lits [true] c.r, front [false, true] c.l with
  | some r, some (n, l) => some (⟨l, pushC true (pushW 9 wa n r), .B⟩, n * 2)
  | _, _ => none

theorem swB_ok {c c' : RCfg St} {n : Nat} (hq : c.st = .B) (h : swB c = some (c', n)) : ReachGe trans c.toCfg c'.toCfg n := by
  unfold swB at h
  split at h
  · rename_i r m l er el
    cases h
    refine ReachGe.of_steps trans ?_
    have c2 : ∀ L R : Tape, TM.steps trans 2 ⟨app [false, true] L, app [true] R, .B⟩ = some ⟨L, app [true] (app [true, false] R), .B⟩ := fun _ _ => rfl
    show TM.steps trans _ ⟨den c.l, den c.r, c.st⟩ = some ⟨den _, den _, _⟩
    rw [hq, lits_spec er, front_spec el, den_pushC, den_pushW]
    exact cross_l trans c2 m (den l) (den r)
  · cases h

/-- State F: right over `(01)^n`. -/
def swF (c : RCfg St) : Option (RCfg St × Nat) :=
  match front [false, true] c.r with
  | some (n, r) => some (⟨pushW 9 wa n c.l, r, .F⟩, n * 4)
  | _ => none

theorem swF_ok {c c' : RCfg St} {n : Nat} (hq : c.st = .F) (h : swF c = some (c', n)) : ReachGe trans c.toCfg c'.toCfg n := by
  unfold swF at h
  split at h
  · rename_i m r er
    cases h
    refine ReachGe.of_steps trans ?_
    have c2 : ∀ L R : Tape, TM.steps trans 4 ⟨app [] L, app [false, true] R, .F⟩ = some ⟨app [] (app [true, false] L), R, .F⟩ := fun _ _ => rfl
    show TM.steps trans _ ⟨den c.l, den c.r, c.st⟩ = some ⟨den _, den _, _⟩
    rw [hq, front_spec er, den_pushW]
    exact cross_r trans c2 m (den c.l) (den r)
  · cases h

/-- All unwind rounds after a close (one a only). -/
def jumpU1 (c : RCfg St) : Option (RCfg St × Nat) :=
  match c.st, lits [true, true, false, false, true, false] c.r with
  | .C, some s =>
    let k := take w1 F c.l
    if k.1 < 6 then none else
    let b := take wb F s
    some (⟨rcons w1 (k.1 % 3) k.2, ([true], 2) :: ([false], 2) :: ([true], 1) :: ([false], 1) :: rcons wb (b.1 + k.1 / 3) b.2, .C⟩, 0)
  | _, _ => none

theorem jumpU1_ok : JumpOK trans jumpU1 := by
  intro c c' n h
  unfold jumpU1 at h
  split at h
  · rename_i s hst e
    simp only at h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨t, ht⟩ := unwsX1 (den (take w1 F c.l).2) (den (take wb F s).2) ((take w1 F c.l).1 / 3) ((take w1 F c.l).1 % 3) (take wb F s).1
      refine ⟨t, Nat.zero_le _, ?_⟩
      have e1 : c.toCfg = UNW (den (take w1 F c.l).2) (den (take wb F s).2) ((take w1 F c.l).1 % 3 + 3 * ((take w1 F c.l).1 / 3))
          1 (take wb F s).1 := by
        unfold RCfg.toCfg UNW
        rw [hst, Nat.mod_add_div, ← take_spec w1 F c.l, lits_spec e, take_spec wb F s]
        rfl
      rw [e1]
      refine ht.trans ?_
      unfold RCfg.toCfg UNW
      simp only [den_rcons, den_cons]
      rfl
  · cases h

/-- State D on the 1 before the unwind rounds: a step, then all rounds. -/
def stepU (c : RCfg St) : Option (RCfg St × Nat) :=
  match c.l with
  | (_, k) :: _ => if k < 7 then none else
    match one c with
    | some (d, n) => match jumpU d with
      | some (e, m) => some (e, n + m)
      | none => none
    | none => none
  | [] => none

theorem stepU_ok : JumpOK trans stepU := by
  intro c c' n h
  unfold stepU at h
  split at h
  · split at h
    · cases h
    split at h
    · rename_i d a e1
      split at h
      · rename_i e m e2
        cases h
        exact (one_ok _ _ _ e1).trans trans (jumpU_ok _ _ _ e2)
      · cases h
    · cases h
  · cases h

/-- One move: a jump, a sweep or a step; `none` only for a halt. -/
def jump (c : RCfg St) : Option (RCfg St × Nat) :=
  orL (match c.st with
    | .A | .E => none
    | .B => orL (swB c) fun _ => orL (jumpM c) fun _ => jumpE c
    | .C => orL (jumpU c) fun _ => jumpU1 c
    | .D => orL (stepU c) fun _ => orL (swD1 c) fun _ => swD0 c
    | .F => swF c) fun _ => one c

theorem jump_ok : JumpOK trans jump := by
  intro c c' n h
  rcases orL_cases h with h | h
  · split at h
    · cases h
    · cases h
    · rename_i hq
      rcases orL_cases h with h | h
      · exact swB_ok hq h
      rcases orL_cases h with h | h
      · exact jumpM_ok c c' n h
      · exact jumpE_ok c c' n h
    · rcases orL_cases h with h | h
      · exact jumpU_ok c c' n h
      · exact jumpU1_ok c c' n h
    · rename_i hq
      rcases orL_cases h with h | h
      · exact stepU_ok c c' n h
      rcases orL_cases h with h | h
      · exact swD1_ok hq h
      · exact swD0_ok hq h
    · rename_i hq; exact swF_ok hq h
  · exact one_ok c c' n h

/-- **What an evaluation proves**: `run` true means N steps from blank tape without a halt. -/
theorem long_run (N fuel : Nat) (h : run trans [] jump N fuel ⟨[], [], .A⟩ 0 = true) : ∃ d, steps N init = some d :=
  run_ok trans [] jump_ok h

end H68492.Long
