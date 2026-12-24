import Turn
import Start
import Sweep
import TM.RLE
import TM.RLEIff

/-! # An accelerated run of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC, and a halts-iff with no hypothesis

The run-length simulator of `TM.RLE` with one jump rule added: at the boundary shape of `Trip.lean` it reads the
whole right side as a list of entries and applies `conveyor_step` as many times in a row as the left side and the
counter allow, at the cost of one list operation per conveyor step (each of which is two round trips over the whole
list). `jump_ok` is its soundness, and `halts_iff` follows from `TM.halts_iff_runP`: the machine halts from blank
tape if and only if this run stops. -/

namespace H29687

open TM

/-- The word `001`. -/
abbrev a3 : List Bool := [false, false, true]
/-- The word `011` (the complemented `110`, nearest cell first on the left). -/
abbrev c3 : List Bool := [false, true, true]
/-- The word `001001`. -/
abbrev a6 : List Bool := [false, false, true, false, false, true]

/-- The fuel of the readers below; more than any side has runs. -/
def rfuel : Nat := 1000000

/-! ## Reading a side -/

/-- Copies of `w` at the front of a side, counted greedily: whole runs of `w` or `w w`, else cell by cell. -/
def stripRep (w : List Bool) : Nat → Side → Nat × Side
  | 0, s => (0, s)
  | _ + 1, [] => (0, [])
  | f + 1, (w', n) :: s' =>
    if w' = w then
      match stripRep w f s' with
      | (a, t) => (a + n, t)
    else if w' = w ++ w then
      match stripRep w f s' with
      | (a, t) => (a + 2 * n, t)
    else
      match peel w.length ((w', n) :: s') with
      | (u, s1) =>
        if u = w then
          match stripRep w f s1 with
          | (a, t) => (a + 1, t)
        else (0, (w', n) :: s')

theorem stripRep_spec (w : List Bool) : ∀ (f : Nat) (s : Side),
    den s = rep (stripRep w f s).1 w (den (stripRep w f s).2)
  | 0, s => rfl
  | _ + 1, [] => rfl
  | f + 1, (w', n) :: s' => by
    unfold stripRep
    split
    · next h =>
      subst h
      have ih := stripRep_spec w' f s'
      generalize stripRep w' f s' = p at ih ⊢
      obtain ⟨a, t⟩ := p
      simp only at ih ⊢
      rw [den_cons, Nat.add_comm, rep_add, ← ih]
    · split
      · next h =>
        subst h
        have ih := stripRep_spec w f s'
        generalize stripRep w f s' = p at ih ⊢
        obtain ⟨a, t⟩ := p
        simp only at ih ⊢
        rw [den_cons, Nat.add_comm, rep_add, rep_double_word, ← ih]
      · have e := peel_spec w.length ((w', n) :: s')
        generalize peel w.length ((w', n) :: s') = c at e ⊢
        obtain ⟨u, s1⟩ := c
        simp only at e ⊢
        split
        · next h =>
          subst h
          have ih := stripRep_spec u f s1
          generalize stripRep u f s1 = p at ih ⊢
          obtain ⟨a, t⟩ := p
          simp only at ih ⊢
          rw [rep_succ, ← ih]
          exact e
        · rfl

/-- The side after the cells `u`, when it starts with them. -/
def expect (u : List Bool) (s : Side) : Option Side :=
  if (peel u.length s).1 = u then some (peel u.length s).2 else none

theorem expect_spec {u : List Bool} {s s' : Side} (h : expect u s = some s') : den s = app u (den s') := by
  unfold expect at h
  split at h
  · next hu =>
    cases h
    have e := peel_spec u.length s
    rw [hu] at e
    exact e
  · cases h

/-- A side with only 0s. -/
def isBlank (s : Side) : Bool := s.all fun p => p.1.all fun b => b == false

theorem app_zeros_blank : ∀ (w : List Bool), (w.all fun b => b == false) = true → app w blank = blank
  | [], _ => rfl
  | b :: w, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [app_cons, app_zeros_blank w h.2, h.1, cons_false_blank]

theorem rep_zeros_blank (w : List Bool) (h : (w.all fun b => b == false) = true) : ∀ n, rep n w blank = blank
  | 0 => rfl
  | n + 1 => by rw [rep_succ, rep_zeros_blank w h n, app_zeros_blank w h]

theorem den_isBlank : ∀ (s : Side), isBlank s = true → den s = blank
  | [], _ => rfl
  | (w, n) :: s, h => by
    simp only [isBlank, List.all_cons, Bool.and_eq_true] at h
    rw [den_cons, den_isBlank s (by simpa [isBlank] using h.2), rep_zeros_blank w h.1]

/-! ## The right side as a list -/

/-- Entries `0 (001)^g`, in reading order, before `X`. -/
def groups : List Nat → Tape → Tape
  | [], X => X
  | g :: gs, X => cons false (rep g a3 (groups gs X))

/-- The right side of the boundary shape: `0 1 (001)^m0`, the entries, `0 1`, the counter `(001)^mc`, blank. -/
def rightDen (m0 : Nat) (gs : List Nat) (mc : Nat) : Tape :=
  cons false (cons true (rep m0 a3 (groups gs (cons false (cons true (rep mc a3 blank))))))

/-- Read entries while the side goes on with `0 0`. -/
def readGroups : Nat → Side → List Nat × Side
  | 0, s => ([], s)
  | f + 1, s =>
    match peel 1 s with
    | (u, s1) =>
      if u = [false] ∧ (pop s1).1 = false then
        match stripRep a3 rfuel s1 with
        | (g, s2) =>
          match readGroups f s2 with
          | (gs, s3) => (g :: gs, s3)
      else ([], s)

theorem readGroups_spec : ∀ (f : Nat) (s : Side), den s = groups (readGroups f s).1 (den (readGroups f s).2)
  | 0, s => rfl
  | f + 1, s => by
    unfold readGroups
    have e := peel_spec 1 s
    generalize peel 1 s = c at e ⊢
    obtain ⟨u, s1⟩ := c
    simp only at e ⊢
    split
    · next h =>
      have e2 := stripRep_spec a3 rfuel s1
      generalize stripRep a3 rfuel s1 = p at e2 ⊢
      obtain ⟨g, s2⟩ := p
      have ih := readGroups_spec f s2
      generalize readGroups f s2 = p2 at ih ⊢
      obtain ⟨gs, s3⟩ := p2
      simp only at e2 ih ⊢
      simp only [groups]
      rw [← ih, ← e2, e, h.1]
      rfl
    · rfl

/-- Read the right side of the boundary shape: the front entry, the entries, the counter. -/
def parseRight (r : Side) : Option (Nat × List Nat × Nat) :=
  match expect [false, true] r with
  | none => none
  | some s1 =>
    match stripRep a3 rfuel s1 with
    | (m0, s2) =>
      match readGroups rfuel s2 with
      | (gs, s3) =>
        match expect [false, true] s3 with
        | none => none
        | some s4 =>
          match stripRep a3 rfuel s4 with
          | (mc, s5) => if isBlank s5 then some (m0, gs, mc) else none

theorem parseRight_spec {r : Side} {m0 mc : Nat} {gs : List Nat} (h : parseRight r = some (m0, gs, mc)) :
    den r = rightDen m0 gs mc := by
  unfold parseRight at h
  split at h
  · cases h
  · next s1 h1 =>
    have e1 := stripRep_spec a3 rfuel s1
    generalize stripRep a3 rfuel s1 = p at e1 h
    obtain ⟨m0', s2⟩ := p
    simp only at h
    have e2 := readGroups_spec rfuel s2
    generalize readGroups rfuel s2 = p2 at e2 h
    obtain ⟨gs', s3⟩ := p2
    simp only at e1 e2 h
    split at h
    · cases h
    · next s4 h2 =>
      have e3 := stripRep_spec a3 rfuel s4
      generalize stripRep a3 rfuel s4 = p3 at e3 h
      obtain ⟨mc', s5⟩ := p3
      simp only at e3 h
      split at h
      · next hb =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        unfold rightDen
        rw [expect_spec h1, e1, e2, expect_spec h2, e3, den_isBlank _ hb]
        rfl
      · cases h

/-- The right side of `tripStart`. -/
def rightT (y q r : Nat) (ts : List Nat) (C : Tape) : Tape :=
  cons false (cons true (rep y a6 (cons false (cons false (cons true (cons false (cons false (cons false (cons true
    (fE q (sq fE ts (rep (r + 1) a6 (cons false (cons true C))))))))))))))

theorem tripStart_eq (y q r : Nat) (ts : List Nat) (L C : Tape) :
    tripStart y q r ts L C = ⟨cons true (cons true L), rightT y q r ts C, .B⟩ := rfl

theorem a_odd (y : Nat) (X : Tape) : rep (2 * y + 1) a3 X = rep y a6 (cons false (cons false (cons true X))) := by
  rw [rep_add, rep_double_word]; rfl

theorem grp (t : Nat) (X : Tape) :
    cons false (rep (2 * t + 3) a3 X) = app [false, false, false, true] (rep (t + 1) a6 X) := by
  rw [show 2 * t + 3 = 1 + 2 * (t + 1) by omega, rep_add, rep_double_word]; rfl

theorem groups_tail (r : Nat) (Z : Tape) : ∀ (ts : List Nat),
    groups (ts.map (fun t => 2 * t + 3) ++ [2 * r + 3]) Z = app [false, false, false, true] (sq fE ts (rep (r + 1) a6 Z))
  | [] => by simp only [List.map_nil, List.nil_append, groups, sq_nil]; exact grp r Z
  | t :: ts => by
    simp only [List.map_cons, List.cons_append, groups, sq_cons]
    rw [groups_tail r Z ts, grp]; rfl

theorem rightDen_trip (y q r n : Nat) (ts : List Nat) :
    rightDen (2 * y + 1) ((2 * q + 3) :: (ts.map (fun t => 2 * t + 3) ++ [2 * r + 3])) (2 * n + 1) =
      rightT y q r ts (rep n a6 (cons false (cons false (cons true blank)))) := by
  unfold rightDen rightT
  simp only [groups]
  rw [groups_tail, grp, a_odd, a_odd]; rfl

/-- The right side written as runs. -/
def grpS : List Nat → Side → Side
  | [], X => X
  | g :: gs, X => ([false], 1) :: (a3, g) :: grpS gs X

theorem den_grpS : ∀ (gs : List Nat) (X : Side), den (grpS gs X) = groups gs (den X)
  | [], _ => rfl
  | g :: gs, X => by simp only [grpS, den_cons, groups, den_grpS gs X]; rfl

def mkRight (m0 : Nat) (gs : List Nat) (mc : Nat) : Side :=
  ([false], 1) :: ([true], 1) :: (a3, m0) :: grpS gs [([false], 1), ([true], 1), (a3, mc)]

theorem den_mkRight (m0 : Nat) (gs : List Nat) (mc : Nat) : den (mkRight m0 gs mc) = rightDen m0 gs mc := by
  simp only [mkRight, den_cons, den_grpS, den_nil, rightDen]; rfl

/-! ## The left side -/

/-- Read `Lx x L1` off a side: an odd number of `011`, then `0111 011 011`. -/
def parseLx (L : Side) : Option (Nat × Side) :=
  match stripRep c3 rfuel L with
  | (g, s1) =>
    if g % 2 = 0 ∧ 2 ≤ g then
      match expect [true, false, true, true, false, true, true] s1 with
      | some L1 => some ((g - 2) / 2, L1)
      | none => none
    else none

theorem lx_eq (x : Nat) (Y : Tape) :
    rep (2 * x + 2) c3 (app [true, false, true, true, false, true, true] Y) = Lx x Y := by
  rw [show 2 * x + 2 = 2 * (x + 1) by omega, rep_double_word, ← rep_app_comm]; rfl

theorem parseLx_spec {L L1 : Side} {x : Nat} (h : parseLx L = some (x, L1)) : den L = Lx x (den L1) := by
  unfold parseLx at h
  have e := stripRep_spec c3 rfuel L
  generalize stripRep c3 rfuel L = p at e h
  obtain ⟨g, s1⟩ := p
  simp only at e h
  split at h
  · next hc =>
    split at h
    · next L1' he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [e, expect_spec he, ← lx_eq]
      congr 1
      omega
    · cases h
  · cases h

/-! ## Conveyor steps on a parsed configuration -/

/-- The boundary shape, parsed: the left side after `1 1`, and the parameters of `tripStart`. -/
structure CN where
  L : Side
  y : Nat
  q : Nat
  r : Nat
  n : Nat
  ts : List Nat

def CN.cfg (s : CN) : Config :=
  tripStart s.y s.q s.r s.ts (den s.L) (rep s.n a6 (cons false (cons false (cons true blank))))

/-- Read `Lz x L1` off a side: an odd number of `011`, then `0111 0111`. -/
def parseLz (L : Side) : Option (Nat × Side) :=
  match stripRep c3 rfuel L with
  | (g, s1) =>
    if g % 2 = 0 ∧ 2 ≤ g then
      match expect [true, false, true, true, true] s1 with
      | some L1 => some ((g - 2) / 2, L1)
      | none => none
    else none

theorem lz_eq (x : Nat) (Y : Tape) :
    rep (2 * x + 2) c3 (app [true, false, true, true, true] Y) = Lz x Y := by
  rw [show 2 * x + 2 = 2 * (x + 1) by omega, rep_double_word, ← rep_app_comm]; rfl

theorem parseLz_spec {L L1 : Side} {x : Nat} (h : parseLz L = some (x, L1)) : den L = Lz x (den L1) := by
  unfold parseLz at h
  have e := stripRep_spec c3 rfuel L
  generalize stripRep c3 rfuel L = p at e h
  obtain ⟨g, s1⟩ := p
  simp only at e h
  split at h
  · next hc =>
    split at h
    · next L1' he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [e, expect_spec he, ← lz_eq]
      congr 1
      omega
    · cases h
  · cases h

/-- One step of the conveyor: the ordinary one, the one next to two 0-entries, or the one at a block of
0-entries (`Ext.lean`). -/
def cstep (s : CN) : Option CN :=
  match s.n with
  | 0 => none
  | n + 1 =>
    match parseLx s.L with
    | some (x, L1) => some ⟨(c3, 1) :: L1, x + 1, s.y, s.r, n, s.q :: s.ts⟩
    | none =>
      match parseLz s.L with
      | some (x, L1) => some ⟨([true], 1) :: L1, x + 1, s.y, s.r, n, s.q :: s.ts⟩
      | none =>
        match expect [true, false, true, true, true] s.L with
        | some L1 => some ⟨([true], 1) :: L1, 0, s.y, s.r, n, s.q :: s.ts⟩
        | none => none

theorem cstep_spec {s s' : CN} (h : cstep s = some s') : ∃ k, 0 < k ∧ steps k s.cfg = some s'.cfg := by
  obtain ⟨L, y, q, r, n, ts⟩ := s
  unfold cstep at h
  cases n with
  | zero => cases h
  | succ n =>
    simp only at h
    split at h
    · next x L1 hp =>
      cases h
      have := conveyor_step_pos x y q r n ts (den L1)
      simp only [CN.cfg, parseLx_spec hp]
      exact this
    · split at h
      · next x L1 hp =>
        cases h
        have := conveyor_step_z_pos x y q r n ts (den L1)
        simp only [CN.cfg, parseLz_spec hp]
        exact this
      · split at h
        · next L1 hp =>
          cases h
          have := ext_step_pos y q r n ts (den L1)
          simp only [CN.cfg, expect_spec hp]
          exact this
        · cases h

/-- Conveyor steps while they apply; the number made. -/
def cloop : Nat → CN → CN × Nat
  | 0, s => (s, 0)
  | f + 1, s =>
    match cstep s with
    | some s' =>
      match cloop f s' with
      | (t, j) => (t, j + 1)
    | none => (s, 0)

theorem cloop_spec : ∀ (f : Nat) (s : CN), ∃ k, (cloop f s).2 ≤ k ∧ steps k s.cfg = some (cloop f s).1.cfg
  | 0, s => ⟨0, Nat.le_refl _, rfl⟩
  | f + 1, s => by
    unfold cloop
    split
    · next s' h =>
      obtain ⟨k1, p1, h1⟩ := cstep_spec h
      obtain ⟨k2, p2, h2⟩ := cloop_spec f s'
      generalize cloop f s' = p at p2 h2 ⊢
      obtain ⟨t, j⟩ := p
      exact ⟨k1 + k2, by simp only at p2 ⊢; omega, steps_seq trans h1 h2⟩
    · exact ⟨0, Nat.le_refl _, rfl⟩

/-- Read a run configuration as the boundary shape. -/
def toCN (c : RCfg St) : Option CN :=
  if c.st = .B then
    match expect [true, true] c.l with
    | none => none
    | some L =>
      match parseRight c.r with
      | none => none
      | some (m0, gs, mc) =>
        match gs.map (fun g => (g - 3) / 2) with
        | q :: rest =>
          match rest.reverse with
          | r :: rts =>
            if m0 = 2 * (m0 / 2) + 1 ∧ mc = 2 * (mc / 2) + 1 ∧
                gs = (2 * q + 3) :: (rts.reverse.map (fun t => 2 * t + 3) ++ [2 * r + 3]) then
              some ⟨L, m0 / 2, q, r, mc / 2, rts.reverse⟩
            else none
          | [] => none
        | [] => none
  else none

theorem toCN_spec {c : RCfg St} {s : CN} (h : toCN c = some s) : c.toCfg = s.cfg := by
  obtain ⟨l, r, st⟩ := c
  unfold toCN at h
  split at h
  · next hst =>
    simp only at hst
    subst hst
    split at h
    · cases h
    · next L hl =>
      split at h
      · cases h
      · next m0 gs mc hr =>
        split at h
        · next q rest hq =>
          split at h
          · next r' rts hrv =>
            split at h
            · next hc =>
              cases h
              obtain ⟨h0, hm, hg⟩ := hc
              simp only at hl hr
              show (⟨den l, den r, St.B⟩ : Config) = _
              rw [CN.cfg, tripStart_eq, ← rightDen_trip, ← h0, ← hm, ← hg, ← parseRight_spec hr, expect_spec hl]
              rfl
            · cases h
          · cases h
        · cases h
  · cases h

/-- Write the boundary shape as runs. -/
def ofCN (s : CN) : RCfg St :=
  ⟨([true], 1) :: ([true], 1) :: s.L,
    mkRight (2 * s.y + 1) ((2 * s.q + 3) :: (s.ts.map (fun t => 2 * t + 3) ++ [2 * s.r + 3])) (2 * s.n + 1), .B⟩

theorem ofCN_spec (s : CN) : (ofCN s).toCfg = s.cfg := by
  show (⟨den _, den (mkRight _ _ _), St.B⟩ : Config) = _
  rw [den_mkRight, rightDen_trip, CN.cfg, tripStart_eq]; rfl

/-- The right side of `tripEnd` as runs: nothing after the last entry. -/
def mkRightEnd (m0 : Nat) (gs : List Nat) : Side :=
  ([false], 1) :: ([true], 1) :: (a3, m0) :: grpS gs []

theorem den_mkRightEnd (y q r : Nat) (ts : List Nat) :
    den (mkRightEnd (2 * y + 1) ((2 * q + 3) :: (ts.map (fun t => 2 * t + 3) ++ [2 * r + 3]))) =
      cons false (cons true (rep y a6 (cons false (cons false (cons true (cons false (cons false (cons false (cons true
        (fE q (sq fE ts (rep (r + 1) a6 blank)))))))))))) := by
  simp only [mkRightEnd, den_cons, den_grpS, den_nil, groups]
  rw [groups_tail, grp, a_odd]; rfl

/-- The boundary shape with nothing after the last entry, as runs. -/
def ofEnd (L : Side) (y q r : Nat) (ts : List Nat) : RCfg St :=
  ⟨([true], 1) :: ([true], 1) :: L, mkRightEnd (2 * y + 1) ((2 * q + 3) :: (ts.map (fun t => 2 * t + 3) ++ [2 * r + 3])), .B⟩

theorem ofEnd_spec (L : Side) (y q r : Nat) (ts : List Nat) : (ofEnd L y q r ts).toCfg = tripEnd y q r ts (den L) := by
  show (⟨den _, den (mkRightEnd _ _), St.B⟩ : Config) = _
  rw [den_mkRightEnd]; rfl

/-- `front y L` as runs. -/
def frontS (y : Nat) (L : Side) : Side :=
  ([true], 1) :: ([false, true, true, false, true, true], y) :: pushCells [false, true, true, true] L

theorem den_frontS (y : Nat) (L : Side) : den (frontS y L) = front y (den L) := by
  simp only [frontS, den_cons, den_pushCells]; rfl

/-- `gE q S` as runs. -/
def gES (q : Nat) (S : Side) : Side :=
  ([true, false, true, true, false, true], q) :: pushCells [true, false, true, true, true, false, true, true, false, true] S

theorem den_gES (q : Nat) (S : Side) : den (gES q S) = gE q (den S) := by
  simp only [gES, den_cons, den_pushCells]; rfl

theorem den_foldl_gES : ∀ (ts : List Nat) (S : Side), den (ts.foldl (fun acc t => gES t acc) S) = sqr gE ts (den S)
  | [], _ => rfl
  | t :: ts, S => by
    simp only [List.foldl_cons]
    rw [den_foldl_gES ts (gES t S), den_gES]; rfl

/-- After the step that finishes the counter: the pass right and the turnaround (`Turn.lean`), written as runs.
`ts` is never empty here; if it were, the configuration is left at `tripEnd`. -/
def finish (L : Side) (y q r : Nat) (ts : List Nat) : RCfg St :=
  match ts.reverse with
  | p :: rinit =>
    ⟨pushCells [true, true, true, false, true, true, false, true] (rinit.reverse.foldl (fun acc t => gES t acc) (gES q (frontS y L))),
      [([false], 1), ([true], 1), (a3, 2 * r + 8 * p + 13)], .B⟩
  | [] => ofEnd L y q r ts

theorem finish_spec (L : Side) (y q r : Nat) (ts : List Nat) :
    ∃ n, steps n (tripEnd y q r ts (den L)) = some (finish L y q r ts).toCfg := by
  unfold finish
  split
  · next p rinit h =>
    have e : ts = rinit.reverse ++ [p] := by
      have := congrArg List.reverse h
      simpa using this
    subst e
    obtain ⟨n, _, hn⟩ := full_turn y q r p rinit.reverse (den L)
    refine ⟨n, hn.trans ?_⟩
    show _ = some (⟨den _, den _, St.B⟩ : Config)
    rw [den_pushCells, den_foldl_gES, den_gES, den_frontS]
    rfl
  · exact ⟨0, by rw [ofEnd_spec]; rfl⟩

/-- The step that finishes the counter (`End.lean`), when the counter is a single `001`, followed by the pass
right and the turnaround. -/
def cend (s : CN) : Option (RCfg St) :=
  match s.n with
  | 0 =>
    match parseLx s.L with
    | some (x, L1) => some (finish ((c3, 1) :: L1) (x + 1) s.y s.r (s.q :: s.ts))
    | none =>
      match parseLz s.L with
      | some (x, L1) => some (finish (([true], 1) :: L1) (x + 1) s.y s.r (s.q :: s.ts))
      | none =>
        match expect [true, false, true, true, true] s.L with
        | some L1 => some (finish (([true], 1) :: L1) 0 s.y s.r (s.q :: s.ts))
        | none => none
  | _ + 1 => none

theorem cend_spec {s : CN} {c : RCfg St} (h : cend s = some c) : ∃ k, 0 < k ∧ steps k s.cfg = some c.toCfg := by
  obtain ⟨L, y, q, r, n, ts⟩ := s
  unfold cend at h
  cases n with
  | succ n => cases h
  | zero =>
    simp only at h
    split at h
    · next x L1 hp =>
      cases h
      obtain ⟨k1, p1, h1⟩ := end_step_x x y q r ts (den L1)
      obtain ⟨k2, h2⟩ := finish_spec ((c3, 1) :: L1) (x + 1) y r (q :: ts)
      refine ⟨k1 + k2, by omega, ?_⟩
      simp only [CN.cfg, parseLx_spec hp]
      exact steps_seq trans h1 h2
    · split at h
      · next x L1 hp =>
        cases h
        obtain ⟨k1, p1, h1⟩ := end_step_z x y q r ts (den L1)
        obtain ⟨k2, h2⟩ := finish_spec (([true], 1) :: L1) (x + 1) y r (q :: ts)
        refine ⟨k1 + k2, by omega, ?_⟩
        simp only [CN.cfg, parseLz_spec hp]
        exact steps_seq trans h1 h2
      · split at h
        · next L1 hp =>
          cases h
          obtain ⟨k1, p1, h1⟩ := end_step_e y q r ts (den L1)
          obtain ⟨k2, h2⟩ := finish_spec (([true], 1) :: L1) 0 y r (q :: ts)
          refine ⟨k1 + k2, by omega, ?_⟩
          simp only [CN.cfg, expect_spec hp]
          exact steps_seq trans h1 h2
        · cases h

/-! ## The start-up of a cycle (`Start.lean`) -/

/-- A block of the list on the left, nearest cell first: `(011)^(2m+3) 1`, that is `(011011)^(m+1) 0111`. -/
def parseBlk (s : Side) : Option (Nat × Side) :=
  match stripRep c3 rfuel s with
  | (g, s1) =>
    if g % 2 = 1 ∧ 3 ≤ g then
      match expect [true] s1 with
      | some s2 => some ((g - 3) / 2, s2)
      | none => none
    else none

theorem blk_eq (m : Nat) (Y : Tape) :
    rep (2 * m + 3) c3 (cons true Y) = rep (m + 1) [false, true, true, false, true, true] (app [false, true, true, true] Y) := by
  rw [show 2 * m + 3 = 2 * (m + 1) + 1 by omega, rep_add, rep_double_word]; rfl

theorem parseBlk_spec {s s2 : Side} {m : Nat} (h : parseBlk s = some (m, s2)) :
    den s = rep (m + 1) [false, true, true, false, true, true] (app [false, true, true, true] (den s2)) := by
  unfold parseBlk at h
  have e := stripRep_spec c3 rfuel s
  generalize stripRep c3 rfuel s = p at e h
  obtain ⟨g, s1⟩ := p
  simp only at e h
  split at h
  · next hc =>
    split at h
    · next s2' he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [e, expect_spec he, ← blk_eq]
      congr 1
      omega
    · cases h
  · cases h

/-- The counter as the only entry on the right: `0 1 (001)^(2n+5)`, then blank. -/
def parseCounter (r : Side) : Option Nat :=
  match expect [false, true] r with
  | none => none
  | some r1 =>
    match stripRep a3 rfuel r1 with
    | (g, r2) => if g % 2 = 1 ∧ 5 ≤ g ∧ isBlank r2 = true then some ((g - 5) / 2) else none

theorem parseCounter_spec {r : Side} {n : Nat} (h : parseCounter r = some n) :
    den r = cons false (cons true (rep (n + 2) a6 (cons false (cons false (cons true blank))))) := by
  unfold parseCounter at h
  split at h
  · cases h
  · next r1 he =>
    have e := stripRep_spec a3 rfuel r1
    generalize stripRep a3 rfuel r1 = p at e h
    obtain ⟨g, r2⟩ := p
    simp only at e h
    split at h
    · next hc =>
      cases h
      rw [expect_spec he, e, den_isBlank r2 hc.2.2, ← a_odd]
      show cons false (cons true (rep g a3 blank)) = _
      congr 3
      omega
    · cases h

/-- The four nearest blocks of the list on the left of the boundary the turnaround leaves. -/
def parseLeft4 (l : Side) : Option (Nat × Nat × Nat × Nat × Side) :=
  match expect [true, true, true, false, true, true, false, true, true] l with
  | none => none
  | some s0 =>
    match parseBlk s0 with
    | none => none
    | some (x, s1) =>
      match parseBlk s1 with
      | none => none
      | some (k, s2) =>
        match parseBlk s2 with
        | none => none
        | some (i, s3) =>
          match parseBlk s3 with
          | none => none
          | some (j, s4) => some (x, k, i, j, s4)

theorem parseLeft4_spec {l s4 : Side} {x k i j : Nat} (h : parseLeft4 l = some (x, k, i, j, s4)) :
    den l = app [true, true, true, false, true, true, false, true, true]
      (rep (x + 1) [false, true, true, false, true, true] (app [false, true, true, true]
      (rep (k + 1) [false, true, true, false, true, true] (app [false, true, true, true]
      (rep (i + 1) [false, true, true, false, true, true] (app [false, true, true, true]
      (rep (j + 1) [false, true, true, false, true, true] (app [false, true, true, true] (den s4))))))))) := by
  unfold parseLeft4 at h
  split at h
  · cases h
  · next s0 h0 =>
    split at h
    · cases h
    · next x' s1 h1 =>
      split at h
      · cases h
      · next k' s2 h2 =>
        split at h
        · cases h
        · next i' s3 h3 =>
          split at h
          · cases h
          · next j' s4' h4 =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
            rw [expect_spec h0, parseBlk_spec h1, parseBlk_spec h2, parseBlk_spec h3, parseBlk_spec h4]

/-- Read the boundary the turnaround leaves and take the start-up: the boundary shape after it. -/
def startJ (c : RCfg St) : Option CN :=
  if c.st = .B then
    match parseLeft4 c.l with
    | none => none
    | some (x, k, i, j, s4) =>
      match parseCounter c.r with
      | none => none
      | some n => some ⟨(c3, 2 * j + 1) :: pushCells [false, true, true, true] s4, i + 1, k + 1, x + 2, n + 2, []⟩
  else none

theorem startJ_spec {c : RCfg St} {s : CN} (h : startJ c = some s) : ∃ k, 0 < k ∧ steps k c.toCfg = some s.cfg := by
  obtain ⟨l, r, st⟩ := c
  unfold startJ at h
  split at h
  · next hst =>
    simp only at hst
    subst hst
    split at h
    · cases h
    · next x k i j s4 hl =>
      split at h
      · cases h
      · next n hr =>
        cases h
        simp only at hl hr
        refine ⟨30 * i + 78 * k + 36 * n + 102 * x + 674, by omega, ?_⟩
        show steps _ (⟨den l, den r, St.B⟩ : Config) = _
        rw [parseLeft4_spec hl, parseCounter_spec hr, startup_trip]
        simp only [CN.cfg, den_cons, den_pushCells]
        have lj : rep (2 * j + 1) c3 (app [false, true, true, true] (den s4)) =
            app [false, true, true] (rep j [false, true, true, false, true, true] (app [false, true, true, true] (den s4))) := by
          rw [Nat.add_comm, rep_add, rep_double_word]; rfl
        rw [lj]
  · cases h

/-- From the boundary shape: the conveyor steps, then the step that finishes the counter if it has come to that. -/
def tailJ (s : CN) : RCfg St × Nat :=
  match cloop rfuel s with
  | (t, j) =>
    match cend t with
    | some c' => (c', j + 1)
    | none => (ofCN t, j)

theorem tailJ_spec (s : CN) : ∃ k, (tailJ s).2 ≤ k ∧ steps k s.cfg = some (tailJ s).1.toCfg := by
  unfold tailJ
  obtain ⟨k, hk, hsteps⟩ := cloop_spec rfuel s
  generalize cloop rfuel s = p at hk hsteps ⊢
  obtain ⟨t, j⟩ := p
  simp only at hk hsteps ⊢
  split
  · next ce he =>
    obtain ⟨k2, p2, h2⟩ := cend_spec he
    exact ⟨k + k2, (by show j + 1 ≤ k + k2; omega), steps_seq trans hsteps h2⟩
  · exact ⟨k, hk, by rw [ofCN_spec]; exact hsteps⟩

/-! ## The transfer back (`Start.lean`, `shift_step`) -/

/-- The shape of the transfer back, parsed: `L 1 1 D> 0 1 (001)^(2u) 1 (001)^(2v) R`; `u` and `v` may be 0. -/
structure SN where
  L : Side
  u : Nat
  v : Nat
  R : Side

def SN.cfg (s : SN) : Config :=
  ⟨cons true (cons true (den s.L)),
    cons false (cons true (rep s.u a6 (cons true (rep s.v a6 (den s.R))))), .D⟩

/-- The same shape with both runs non-empty, `(001)^(2u+2)` and `(001)^(2v+2)`: the form of `transfer_end` and
`term_turn_c`. -/
def SN.cfg1 (s : SN) : Config :=
  ⟨cons true (cons true (den s.L)),
    cons false (cons true (rep s.u a6 (cons true (rep (s.v + 1) a6 (den s.R))))), .D⟩

/-- One step of the transfer (`shift_gen`): the next entry on the right must be `0 (001)^g` with `g` odd. -/
def sstep (s : SN) : Option SN :=
  match expect [false] s.R with
  | none => none
  | some r1 =>
    match stripRep a3 rfuel r1 with
    | (g, r2) =>
      if g % 2 = 1 then
        some ⟨rcons c3 (2 * s.u) (pushCells [false, true, true, true] s.L), s.v, (g - 1) / 2, r2⟩
      else none

theorem sstep_spec {s s' : SN} (h : sstep s = some s') : ∃ k, 0 < k ∧ steps k s.cfg = some s'.cfg := by
  obtain ⟨L, u, v, R⟩ := s
  unfold sstep at h
  simp only at h
  split at h
  · cases h
  · next r1 he =>
    have e := stripRep_spec a3 rfuel r1
    generalize stripRep a3 rfuel r1 = p at e h
    obtain ⟨g, r2⟩ := p
    simp only at e h
    split at h
    · next hc =>
      cases h
      refine ⟨6 * u + 12 * v + 6, by omega, ?_⟩
      have eg : rep g a3 (den r2) = rep ((g - 1) / 2) a6 (cons false (cons false (cons true (den r2)))) := by
        rw [← a_odd]; congr 1; omega
      simp only [SN.cfg, den_rcons, den_pushCells]
      rw [expect_spec he, e, eg, rep_double_word]
      exact shift_gen u v ((g - 1) / 2) (den L) (den r2)
    · cases h

def sloop : Nat → SN → SN × Nat
  | 0, s => (s, 0)
  | f + 1, s =>
    match sstep s with
    | some s' =>
      match sloop f s' with
      | (t, j) => (t, j + 1)
    | none => (s, 0)

theorem sloop_spec : ∀ (f : Nat) (s : SN), ∃ k, (sloop f s).2 ≤ k ∧ steps k s.cfg = some (sloop f s).1.cfg
  | 0, s => ⟨0, Nat.le_refl _, rfl⟩
  | f + 1, s => by
    unfold sloop
    split
    · next s' h =>
      obtain ⟨k1, p1, h1⟩ := sstep_spec h
      obtain ⟨k2, p2, h2⟩ := sloop_spec f s'
      generalize sloop f s' = p at p2 h2 ⊢
      obtain ⟨t, j⟩ := p
      exact ⟨k1 + k2, by simp only at p2 ⊢; omega, steps_seq trans h1 h2⟩
    · exact ⟨0, Nat.le_refl _, rfl⟩

/-- An even run of `001`, possibly empty. -/
def evenRun (r : Side) : Option (Nat × Side) :=
  match stripRep a3 rfuel r with
  | (g, r1) => if g % 2 = 0 then some (g / 2, r1) else none

theorem evenRun_spec {r r1 : Side} {u : Nat} (h : evenRun r = some (u, r1)) : den r = rep u a6 (den r1) := by
  unfold evenRun at h
  have e := stripRep_spec a3 rfuel r
  generalize stripRep a3 rfuel r = p at e h
  obtain ⟨g, r1'⟩ := p
  simp only at e h
  split at h
  · next hc =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨m, hm⟩ : ∃ m, g = 2 * m := ⟨g / 2, by omega⟩
    subst hm
    rw [e, rep_double_word, show 2 * m / 2 = m by omega]
    rfl
  · cases h

/-- Read a run configuration as the shape of the transfer back. -/
def toSN (c : RCfg St) : Option SN :=
  if c.st = .D then
    match expect [true, true] c.l with
    | none => none
    | some L =>
      match expect [false, true] c.r with
      | none => none
      | some r0 =>
        match evenRun r0 with
        | none => none
        | some (u, r1) =>
          match expect [true] r1 with
          | none => none
          | some r2 =>
            match evenRun r2 with
            | none => none
            | some (v, R) => some ⟨L, u, v, R⟩
  else none

theorem toSN_spec {c : RCfg St} {s : SN} (h : toSN c = some s) : c.toCfg = s.cfg := by
  obtain ⟨l, r, st⟩ := c
  unfold toSN at h
  split at h
  · next hst =>
    simp only at hst
    subst hst
    split at h
    · cases h
    · next L hl =>
      split at h
      · cases h
      · next r0 h0 =>
        split at h
        · cases h
        · next u r1 h1 =>
          split at h
          · cases h
          · next r2 h2 =>
            split at h
            · cases h
            · next v R h3 =>
              cases h
              simp only at hl h0
              show (⟨den l, den r, St.D⟩ : Config) = _
              rw [SN.cfg, expect_spec hl, expect_spec h0, evenRun_spec h1, expect_spec h2, evenRun_spec h3]
              rfl
  · cases h

/-- Write the shape of the transfer back as runs. -/
def ofSN (s : SN) : RCfg St :=
  ⟨([true], 1) :: ([true], 1) :: s.L,
    ([false], 1) :: ([true], 1) :: rcons a3 (2 * s.u) (([true], 1) :: rcons a3 (2 * s.v) s.R), .D⟩

theorem ofSN_spec (s : SN) : (ofSN s).toCfg = s.cfg := by
  obtain ⟨L, u, v, R⟩ := s
  show (⟨den (([true], 1) :: ([true], 1) :: L),
    den (([false], 1) :: ([true], 1) :: rcons a3 (2 * u) (([true], 1) :: rcons a3 (2 * v) R)), St.D⟩ : Config) = _
  simp only [den_cons, den_rcons, SN.cfg, rep_double_word] <;> rfl

/-- The end of the transfer (`transfer_end_gen`): the runs at the boundary are `(001)^(2u)` and `(001)^(2v+2)`
and nothing follows. -/
def endS (s : SN) : RCfg St :=
  ⟨([true], 1) :: ([true], 1) :: ([true], 1) :: s.L,
    [([false], 1), ([true], 1), (a3, 8 * s.u + 2 * s.v + 5)], .B⟩

theorem endS_spec (s : SN) (hb : isBlank s.R = true) : ∃ k, 0 < k ∧ steps k s.cfg1 = some (endS s).toCfg := by
  obtain ⟨L, u, v, R⟩ := s
  obtain ⟨k, hk, h⟩ := transfer_end_gen u v (den L)
  refine ⟨k, hk, ?_⟩
  simp only at hb
  simp only [SN.cfg1, den_isBlank R hb]
  exact h

/-- The turn at the end of the list (`term_turn_gen`), when the terminator `0 1` and a counter follow the two
entries at the boundary. -/
def termS (s : SN) (R' : Side) : RCfg St :=
  ⟨([true], 1) :: ([true], 1) :: (c3, 2 * (s.v + 1)) :: ([true], 1) :: rcons c3 (2 * s.u)
      (pushCells [false, true, true, true] s.L),
    pushCells [false, false, true] R', .C⟩

theorem termS_spec (s : SN) {R' : Side} (h : expect [false, true, false, false, true] s.R = some R') :
    ∃ k, 0 < k ∧ steps k s.cfg1 = some (termS s R').toCfg := by
  obtain ⟨L, u, v, R⟩ := s
  simp only at h
  refine ⟨6 * u + 18 * v + 23, by omega, ?_⟩
  show _ = some (⟨den (([true], 1) :: ([true], 1) :: (c3, 2 * (v + 1)) :: ([true], 1) :: rcons c3 (2 * u)
      (pushCells [false, true, true, true] L)), den (pushCells [false, false, true] R'), St.C⟩ : Config)
  simp only [SN.cfg1, den_cons, den_rcons, den_pushCells, rep_double_word, expect_spec h]
  exact term_turn_gen u v (den L) (den R')

/-- The turn at the terminator when the counter is used up (`term_empty_gen`): the terminator `0 1` follows the
two entries at the boundary, and nothing else. -/
def emptyS (s : SN) : RCfg St :=
  ⟨s.L, [([true], 1), (a3, 2 * s.u + 1), ([false], 1), (a3, 2 * (s.v + 1) + 1)], .F⟩

theorem emptyS_spec (s : SN) {R' : Side} (h : expect [false, true] s.R = some R') (hb : isBlank R' = true) :
    ∃ k, 0 < k ∧ steps k s.cfg1 = some (emptyS s).toCfg := by
  obtain ⟨L, u, v, R⟩ := s
  simp only at h
  refine ⟨12 * u + 24 * v + 36, by omega, ?_⟩
  show _ = some (⟨den L, den [([true], 1), (a3, 2 * u + 1), ([false], 1), (a3, 2 * (v + 1) + 1)], St.F⟩ : Config)
  simp only [SN.cfg1, den_cons, den_nil, a_odd, expect_spec h, den_isBlank R' hb]
  exact term_empty_gen u v (den L)

/-- What ends a run of transfer steps, when the second run at the boundary is not empty: the end of the transfer
if nothing is left on the right; if the terminator `0 1` follows, the turn there, with a counter or without. -/
def finS : SN → Option (RCfg St)
  | ⟨L, u, v + 1, R⟩ =>
    if isBlank R = true then some (endS ⟨L, u, v, R⟩)
    else
      match expect [false, true, false, false, true] R with
      | some R' => some (termS ⟨L, u, v, R⟩ R')
      | none =>
        match expect [false, true] R with
        | some R' => if isBlank R' = true then some (emptyS ⟨L, u, v, R⟩) else none
        | none => none
  | _ => none

theorem finS_spec {s : SN} {c : RCfg St} (h : finS s = some c) : ∃ k, 0 < k ∧ steps k s.cfg = some c.toCfg := by
  obtain ⟨L, u, v, R⟩ := s
  cases v with
  | zero => simp [finS] at h
  | succ v =>
    simp only [finS] at h
    split at h
    · next hb =>
      cases h
      exact endS_spec ⟨L, u, v, R⟩ hb
    · split at h
      · next R' hx =>
        cases h
        exact termS_spec ⟨L, u, v, R⟩ hx
      · split at h
        · next R' hx =>
          split at h
          · next hb =>
            cases h
            exact emptyS_spec ⟨L, u, v, R⟩ hx hb
          · cases h
        · cases h

/-! ## The complementing pass to the left (`Sweep.lean`) -/

/-- `w^n` in front of `u`, as cells. -/
def repL : Nat → List Bool → List Bool → List Bool
  | 0, _, u => u
  | n + 1, w, u => w ++ repL n w u

theorem app_repL : ∀ (n : Nat) (w u : List Bool) (X : Tape), app (repL n w u) X = rep n w (app u X)
  | 0, _, _, _ => rfl
  | n + 1, w, u, X => by
    show app (w ++ repL n w u) X = _
    rw [← app_app, app_repL n w u X]; rfl

/-- The cells of a side, up to where it is blank. -/
def cellsOf : Side → List Bool
  | [] => []
  | (w, n) :: s => repL n w (cellsOf s)

theorem den_cellsOf : ∀ (s : Side), den s = app (cellsOf s) blank
  | [] => rfl
  | (w, n) :: s => by
    show rep n w (den s) = app (repL n w (cellsOf s)) blank
    rw [app_repL, den_cellsOf s]

/-- Put cells in front of a side, folding them into runs of the words of `ws` on the way. -/
def pushF : List Bool → Side → Side
  | [], s => s
  | b :: u, s => fold [a3, c3, [false, false, false, true], [true, false, true, true]] (pushCells [b] (pushF u s))

theorem den_pushF : ∀ (u : List Bool) (s : Side), den (pushF u s) = app u (den s)
  | [], _ => rfl
  | b :: u, s => by
    show den (fold [a3, c3, [false, false, false, true], [true, false, true, true]] (pushCells [b] (pushF u s))) = _
    rw [den_fold, den_pushCells, den_pushF u s]; rfl

/-- The pass: from any state and cell, run left as far as the five left-moving transitions go, if that is at
least twelve cells. Two blank cells are added so that the pass always ends at a cell it cannot cross. -/
def sweepJ (c : RCfg St) : Option (RCfg St × Nat) :=
  match pop c.r with
  | (a0, r1) =>
    match sw (cellsOf c.l ++ [false, false]) c.st a0 [] with
    | (q, a, acc, rest) =>
      if 12 ≤ acc.length then some (⟨pushF rest [], pushF (a :: acc) r1, q⟩, 1) else none

theorem sweepJ_ok {c c' : RCfg St} {n : Nat} (h : sweepJ c = some (c', n)) : ReachGe trans c.toCfg c'.toCfg n := by
  obtain ⟨l, r, st⟩ := c
  unfold sweepJ at h
  have ep := den_pop r
  generalize pop r = p at ep h
  obtain ⟨a0, r1⟩ := p
  simp only at ep h
  have el : den l = app (cellsOf l ++ [false, false]) blank := by
    rw [← app_app, den_cellsOf l]
    show _ = app (cellsOf l) (cons false (cons false blank))
    rw [cons_false_blank, cons_false_blank]
  obtain ⟨m, hm, hs⟩ := sw_spec (cellsOf l ++ [false, false]) st a0 [] blank (den r1)
  generalize sw (cellsOf l ++ [false, false]) st a0 [] = p at hm hs h
  obtain ⟨q, a, acc, rest⟩ := p
  simp only at hm hs h
  split at h
  · next hc =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨m, by simp only [List.length_nil] at hm; omega, ?_⟩
    show steps m (⟨den l, den r, st⟩ : Config) = some (⟨den (pushF rest []), den (pushF (a :: acc) r1), q⟩ : Config)
    rw [el, ep, den_pushF, den_pushF]
    exact hs
  · cases h

/-- The pass to the right (`swR_spec`): from any state and cell, run right as far as the six right-moving
transitions go, if that is at least twelve cells. Three blank cells are added; no pass to the right crosses more
than two. -/
def sweepRJ (c : RCfg St) : Option (RCfg St × Nat) :=
  match swR (cellsOf c.r ++ [false, false, false]) c.st [] with
  | (q, acc, rest) =>
    if 12 ≤ acc.length then some (⟨pushF acc c.l, pushF rest [], q⟩, 1) else none

theorem sweepRJ_ok {c c' : RCfg St} {n : Nat} (h : sweepRJ c = some (c', n)) : ReachGe trans c.toCfg c'.toCfg n := by
  obtain ⟨l, r, st⟩ := c
  unfold sweepRJ at h
  have er : den r = app (cellsOf r ++ [false, false, false]) blank := by
    rw [← app_app, den_cellsOf r]
    show _ = app (cellsOf r) (cons false (cons false (cons false blank)))
    rw [cons_false_blank, cons_false_blank, cons_false_blank]
  obtain ⟨m, hm, hs⟩ := swR_spec (cellsOf r ++ [false, false, false]) st [] (den l) blank
  generalize swR (cellsOf r ++ [false, false, false]) st [] = p at hm hs h
  obtain ⟨q, acc, rest⟩ := p
  simp only at hm hs h
  split at h
  · next hc =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨m, by simp only [List.length_nil] at hm; omega, ?_⟩
    show steps m (⟨den l, den r, st⟩ : Config) = some (⟨den (pushF acc l), den (pushF rest []), q⟩ : Config)
    rw [er, den_pushF, den_pushF]
    exact hs
  · cases h

/-- The jump rule: at the boundary shape, as many conveyor steps as apply, and the end of the cycle if the counter
is used up; at the boundary the turnaround leaves, the start-up of the next cycle first; at the shape of the
transfer back, as many of its steps as apply, then its end if the list on the right is used up, or the turn at
the terminator if a counter is left; and a pass to the left or to the right of at least twelve cells. The number
counts the steps taken. -/
def jump (c : RCfg St) : Option (RCfg St × Nat) :=
  match toCN c with
  | some s =>
    match tailJ s with
    | (c', j) => if j = 0 then none else some (c', j)
  | none =>
    match startJ c with
    | some s =>
      match tailJ s with
      | (c', j) => some (c', j + 1)
    | none =>
      match toSN c with
      | some s =>
        match sloop rfuel s with
        | (t, j) =>
          match finS t with
          | some c' => some (c', j + 1)
          | none => if j = 0 then none else some (ofSN t, j)
      | none =>
        match sweepJ c with
        | some x => some x
        | none => sweepRJ c

theorem jump_ok : JumpOK trans jump := by
  intro c c' n h
  unfold jump at h
  split at h
  · next s hs =>
    obtain ⟨k, hk, hsteps⟩ := tailJ_spec s
    generalize tailJ s = p at hk hsteps h
    obtain ⟨t, j⟩ := p
    simp only at hk hsteps h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [toCN_spec hs]
      exact ⟨k, hk, hsteps⟩
  · split at h
    · next s hs =>
      obtain ⟨k1, p1, h1⟩ := startJ_spec hs
      obtain ⟨k, hk, hsteps⟩ := tailJ_spec s
      generalize tailJ s = p at hk hsteps h
      obtain ⟨t, j⟩ := p
      simp only [Option.some.injEq, Prod.mk.injEq] at hk hsteps h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨k1 + k, by omega, steps_seq trans h1 hsteps⟩
    · split at h
      · next s hs =>
        obtain ⟨k, hk, hsteps⟩ := sloop_spec rfuel s
        generalize sloop rfuel s = p at hk hsteps h
        obtain ⟨t, j⟩ := p
        simp only at hk hsteps h
        rw [toSN_spec hs]
        split at h
        · next ce hf =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨k2, p2, h2⟩ := finS_spec hf
          exact ⟨k + k2, by omega, steps_seq trans hsteps h2⟩
        · split at h
          · cases h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rw [ofSN_spec]
            exact ⟨k, hk, hsteps⟩
      · split at h
        · next x hx =>
          cases h
          exact sweepJ_ok hx
        · exact sweepRJ_ok h

/-- The words the simulator folds literal cells into: `001`, `011`, and the smallest entry `0001` with the block
`1011` it becomes at the left end of the tape (so that the simulator crosses runs of them in one move). -/
def ws : List (List Bool) := [a3, c3, [false, false, false, true], [true, false, true, true]]

/-- The start of the run from blank tape. -/
def start : RCfg St := ⟨[], [], .A⟩

/-- The empty tape in state `q`. -/
def startAt (q : St) : RCfg St := ⟨[], [], q⟩

/-- The same for the empty tape in any state (the runs of the two same-table holdouts, `Siblings.lean`). -/
theorem halts_iff_at (q : St) : Halts trans (blankCfg q) ↔ ∃ k, runP trans ws jump k (startAt q) = true :=
  halts_iff_runP trans ws jump_ok (startAt q)

/-- **The machine halts from blank tape if and only if the accelerated run stops.** No hypothesis. -/
theorem halts_iff : HaltsFromBlank ↔ ∃ k, runP trans ws jump k start = true :=
  halts_iff_runP trans ws jump_ok start

end H29687
