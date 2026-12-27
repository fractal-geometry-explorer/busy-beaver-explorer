import Never

/-!
# 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---: sweeps on walls and gaps, as checked moves

A sample tape is written as `(1000)^g0 W₁ (1000)^g₁ W₂ (1000)^g₂ …` (`tapeOf g0 ts`, with `ts` the list of words and
gaps; the last token is the end `1001` with gap 0, then blank tape).  The standard sweeps are the moves `mv_*`.
`canon` reads a tape again in a canonical form, and `step1` makes one sweep on this form, with every case a theorem of
`Sweep.lean` or of this file (`step1_sound`): the standard moves, bounces at merged words, overflows, the single `0`
wall, the turn right after an overflow, and a merged wall that a sweep passes through.
-/

namespace H144992

open TM

abbrev Toks := List (List Bool × Nat)

/-- Tokens in front of a tape. -/
def TT : Toks → Tape → Tape
  | [], Z => Z
  | (w, g) :: ts, Z => app w (rep g c (TT ts Z))

def tapeOf (g0 : Nat) (ts : Toks) : Tape := rep g0 c (TT ts blank)

abbrev SC (g0 : Nat) (ts : Toks) : Config := Sample (tapeOf g0 ts)

abbrev W0 : List Bool := [true, false, false, true]
abbrev W1 : List Bool := [true, false, false, true, true, false, false]
abbrev W2 : List Bool := [true, false, false, true, true, false]
abbrev WZ : List Bool := [false]

theorem TT_append (as bs : Toks) (Z : Tape) : TT (as ++ bs) Z = TT as (TT bs Z) := by
  induction as with
  | nil => rfl
  | cons a as ih => obtain ⟨w, g⟩ := a; simp only [List.cons_append, TT, ih]

theorem TT_CH (w : List Bool) (gs : List Nat) (Z : Tape) : TT (gs.map (fun g => (w, g))) Z = CH w gs Z := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, TT, CH, ih]

theorem CH_block (w : List Bool) (gs : List Nat) (h : Nat) (Z : Tape) :
    CH w (gs ++ [h]) (app c Z) = CH w (gs ++ [h + 1]) Z := by
  rw [CH_append, CH_append, rep_app_comm]

/-- The carried walls (`10011`) at the front of a token list, and the rest. -/
def carried : Toks → List Nat × Toks
  | (w, g) :: ts => if w = w3 then ((carried ts).1.cons g, (carried ts).2) else ([], (w, g) :: ts)
  | [] => ([], [])

theorem carried_spec : ∀ ts : Toks, ts = (carried ts).1.map (fun g => (w3, g)) ++ (carried ts).2
  | [] => rfl
  | (w, g) :: ts => by
    unfold carried
    split
    · rename_i h; subst h; simp only [List.map_cons, List.cons_append]; exact congrArg _ (carried_spec ts)
    · rfl

theorem sweep1_eq (x : Nat) (gs : List Nat) (ts : Toks) :
    tapeOf (x + 1) (gs.map (fun g => (w3, g)) ++ ts) = rep (x + 1) c (CH w3 gs (TT ts blank)) := by
  rw [tapeOf, TT_append, TT_CH]

theorem sweep4_eq (x : Nat) (gs : List Nat) (ts : Toks) :
    tapeOf x (gs.map (fun g => (w4, g)) ++ ts) = rep x c (CH w4 gs (TT ts blank)) := by
  rw [tapeOf, TT_append, TT_CH]

/-- The sweep moves, one per kind of wall met. -/
theorem mv_w0 (x : Nat) (gs : List Nat) (g : Nat) (ts : Toks) :
    Reach1 (SC (x + 1) (gs.map (fun g => (w3, g)) ++ (W0, g + 1) :: ts))
      (SC (x + 2) (gs.map (fun g => (w4, g)) ++ (W1, g) :: ts)) := by
  simp only [SC, tapeOf, TT_append, TT_CH]
  exact chain_w0 x gs (app [false, false] (rep g c (TT ts blank)))

theorem mv_w1 (x : Nat) (gs : List Nat) (g : Nat) (ts : Toks) :
    Reach1 (SC (x + 1) (gs.map (fun g => (w3, g)) ++ (W1, g) :: ts))
      (SC (x + 2) (gs.map (fun g => (w4, g)) ++ (W2, g) :: ts)) := by
  simp only [SC, tapeOf, TT_append, TT_CH]
  exact chain_w1 x gs (rep g c (TT ts blank))

theorem mv_w2 (x : Nat) (gs : List Nat) (g : Nat) (ts : Toks) :
    Reach1 (SC (x + 1) (gs.map (fun g => (w3, g)) ++ (W2, g) :: ts))
      (SC (x + 2) (gs.map (fun g => (w4, g)) ++ (w3, g) :: ts)) := by
  simp only [SC, tapeOf, TT_append, TT_CH]
  exact chain_w2 x gs (rep g c (TT ts blank))

theorem mv_w4_first (x : Nat) (g : Nat) (ts : Toks) :
    Reach1 (SC (x + 1) ((w4, g + 1) :: ts)) (SC (x + 3) ((W0, g) :: ts)) := by
  have h := chain_w4 x [] (rep g c (TT ts blank))
  show Reach1 (Sample (rep (x + 1) c (app w4 (rep (g + 1) c (TT ts blank)))))
    (Sample (rep (x + 3) c (app W0 (rep g c (TT ts blank)))))
  rw [show rep (x + 3) c (app W0 (rep g c (TT ts blank))) = rep (x + 2) c (app c (app W0 (rep g c (TT ts blank)))) from
    (rep_app_comm _ _ _).symm]
  exact h

theorem mv_w4 (x : Nat) (gs : List Nat) (h g : Nat) (ts : Toks) :
    Reach1 (SC (x + 1) ((gs ++ [h]).map (fun g => (w3, g)) ++ (w4, g + 1) :: ts))
      (SC (x + 2) ((gs ++ [h + 1]).map (fun g => (w4, g)) ++ (W0, g) :: ts)) := by
  have e := chain_w4 x (gs ++ [h]) (rep g c (TT ts blank))
  simp only [SC, tapeOf, TT_append, TT_CH, TT]
  rw [← CH_block]
  exact e

theorem mv_z (x : Nat) (gs : List Nat) (h g : Nat) (ts : Toks) :
    Reach1 (SC (x + 1) ((gs ++ [h + 1]).map (fun g => (w3, g)) ++ (WZ, g + 1) :: ts))
      (SC (x + 2) ((gs ++ [h]).map (fun g => (w4, g)) ++ (W0, g + 1) :: ts)) := by
  simp only [SC, tapeOf, TT_append, TT_CH]
  exact sweep_z x h gs (rep g c (TT ts blank))

theorem mv_z0 (x : Nat) (g : Nat) (ts : Toks) :
    Reach1 (SC (x + 2) ((WZ, g + 1) :: ts)) (SC (x + 2) ((W0, g + 1) :: ts)) := by
  simp only [SC, tapeOf, TT]
  exact sweep_z0 x (rep g c (TT ts blank))

theorem mv_hat (g : Nat) (ts : Toks) : Reach1 (SC 0 ((W0, g + 1) :: ts)) (SC 1 ((W1, g) :: ts)) :=
  ⟨42, s_hat (rep g c (TT ts blank))⟩

/-! ## Canonical form -/

def addc (b : Bool) : Nat × Toks → Nat × Toks
  | (0, (v, h) :: ts) => (0, (b :: v, h) :: ts)
  | (a, ts) => (0, ([b], a) :: ts)

theorem addc_spec (b : Bool) (p : Nat × Toks) (Z : Tape) :
    cons b (rep p.1 c (TT p.2 Z)) = rep (addc b p).1 c (TT (addc b p).2 Z) := by
  rcases p with ⟨_ | a, _ | ⟨⟨v, h⟩, ts⟩⟩ <;> rfl

/-- `tk w g`: the token `(w, g)` read again, blocks `1000` inside `w` moved out: `app w (rep g c Z) = rep a c (TT ts Z)`. -/
def tk (w : List Bool) (g : Nat) : Nat × Toks :=
  match w with
  | [] => (g, [])
  | b :: w' =>
    if b = true ∧ w'.take 3 = [false, false, false] then ((tk (w'.drop 3) g).1 + 1, (tk (w'.drop 3) g).2)
    else addc b (tk w' g)
termination_by w.length

theorem tk_spec (g : Nat) (Z : Tape) : ∀ (n : Nat) (w : List Bool), w.length ≤ n →
    app w (rep g c Z) = rep (tk w g).1 c (TT (tk w g).2 Z)
  | _, [], _ => by rw [tk]; rfl
  | 0, _ :: _, h => by simp at h
  | n + 1, b :: w', h => by
    rw [tk]
    split
    · rename_i hb
      obtain ⟨rfl, h3⟩ := hb
      have hw : w' = [false, false, false] ++ w'.drop 3 := by
        conv => lhs; rw [← List.take_append_drop 3 w']
        rw [h3]
      rw [rep_succ, ← tk_spec g Z n (w'.drop 3) (by simp at h ⊢; omega)]
      conv => lhs; rw [hw]
      rfl
    · rw [← addc_spec, ← tk_spec g Z n w' (by simp at h ⊢; omega)]; rfl


/-- Re-read a token list: `TT ts Z = rep a c (TT ts' Z)`. -/
def norm : Toks → Nat × Toks
  | [] => (0, [])
  | (w, g) :: ts => ((tk w (g + (norm ts).1)).1, (tk w (g + (norm ts).1)).2 ++ (norm ts).2)

theorem norm_spec (Z : Tape) : ∀ ts : Toks, TT ts Z = rep (norm ts).1 c (TT (norm ts).2 Z)
  | [] => rfl
  | (w, g) :: ts => by
    simp only [norm, TT]
    rw [norm_spec Z ts, ← rep_add, tk_spec _ _ _ w (Nat.le_refl _), TT_append]

/-- Join a word with gap 0 to the next word. -/
def mergeZ : Toks → Toks
  | [] => []
  | [t] => [t]
  | (w, g) :: (v, h) :: ts => if g = 0 then mergeZ ((w ++ v, h) :: ts) else (w, g) :: mergeZ ((v, h) :: ts)
termination_by ts => ts.length

theorem mergeZ_spec (Z : Tape) : ∀ ts : Toks, TT (mergeZ ts) Z = TT ts Z
  | [] => by rw [mergeZ]
  | [t] => by rw [mergeZ]
  | (w, g) :: (v, h) :: ts => by
    rw [mergeZ]
    split
    · rename_i hg; subst hg
      rw [mergeZ_spec Z ((w ++ v, h) :: ts)]; simp only [TT, rep_zero, app_app]
    · simp only [TT]; rw [mergeZ_spec Z ((v, h) :: ts)]; rfl
termination_by ts => ts.length

/-- The canonical form of a sample tape. -/
def canon (g0 : Nat) (ts : Toks) : Nat × Toks :=
  (g0 + (norm ts).1 + (norm (mergeZ (norm ts).2)).1, (norm (mergeZ (norm ts).2)).2)

theorem canon_spec (g0 : Nat) (ts : Toks) : tapeOf g0 ts = tapeOf (canon g0 ts).1 (canon g0 ts).2 := by
  simp only [tapeOf, canon]
  rw [norm_spec blank ts, ← mergeZ_spec blank (norm ts).2, norm_spec blank (mergeZ (norm ts).2), ← rep_add, ← rep_add]

/-! ## Taking a known word off the front -/

/-- `peel u ts = some ts'` when `TT ts Z = app u (TT ts' Z)` (blocks of the gaps are read as cells when needed). -/
def peel : Nat → List Bool → Toks → Option Toks
  | _, [], ts => some ts
  | 0, _ :: _, _ => none
  | f + 1, a :: u, (b :: w, g) :: ts => if a = b then peel f u ((w, g) :: ts) else none
  | f + 1, a :: u, ([], g + 1) :: ts => peel f (a :: u) ((c, g) :: ts)
  | f + 1, a :: u, ([], 0) :: ts => peel f (a :: u) ts
  | f + 1, false :: u, [] => peel f u []
  | _ + 1, true :: _, [] => none

theorem peel_spec (Z : Tape) (hZ : Z = blank) : ∀ (f : Nat) (u : List Bool) (ts ts' : Toks), peel f u ts = some ts' →
    TT ts Z = app u (TT ts' Z)
  | _, [], ts, ts', h => by simp [peel] at h; subst h; rfl
  | 0, _ :: _, _, _, h => by simp [peel] at h
  | f + 1, a :: u, (b :: w, g) :: ts, ts', h => by
    simp only [peel] at h
    split at h
    · rename_i hab; subst hab
      have := peel_spec Z hZ f u ((w, g) :: ts) ts' h
      simp only [TT, app_cons] at this ⊢; rw [this]
    · cases h
  | f + 1, a :: u, ([], g + 1) :: ts, ts', h => by
    simp only [peel] at h
    rw [← peel_spec Z hZ f (a :: u) ((c, g) :: ts) ts' h]; rfl
  | f + 1, a :: u, ([], 0) :: ts, ts', h => by
    simp only [peel] at h
    rw [← peel_spec Z hZ f (a :: u) ts ts' h]; rfl
  | f + 1, false :: u, [], ts', h => by
    simp only [peel] at h
    have := peel_spec Z hZ f u [] ts' h
    simp only [TT] at this ⊢; rw [app_cons, ← this, hZ, cons_false_blank]
  | _ + 1, true :: _, [], _, h => by simp [peel] at h


/-! ## The moves -/

theorem orElse_some {α : Type} (a : α) (f : Unit → Option α) : (some a).orElse f = some a := rfl
theorem orElse_none {α : Type} (f : Unit → Option α) : (none : Option α).orElse f = f () := rfl


/-- A bounce of `Sweep.lean`: `000 u` comes back as `00 u2`. -/
structure BP where
  u : List Bool
  u2 : List Bool
  hb : ∀ L R, Reach ⟨L, app ([false, false, false] ++ u) R, .D⟩ ⟨app [true, false, true] L, app ([false, false] ++ u2) R, .A⟩

def bps : List BP := [⟨_, _, hb_w0⟩, ⟨_, _, hb_w1⟩, ⟨_, _, hb_w4⟩, ⟨_, _, hb_w4w3⟩, ⟨_, _, hb_w4w4⟩, ⟨_, _, hb_one1⟩,
  ⟨_, _, hb_m101⟩]

/-- An overflow turning point of `Sweep.lean`. -/
structure OP where
  u : List Bool
  u2 : List Bool
  hb : ∀ L R, Reach ⟨L, app ([false, false, false] ++ u) R, .D⟩ ⟨app [false, true] L, app (true :: u2) R, .D⟩

theorem ob_101 (L R : Tape) : steps 44 ⟨L, app [false, false, false, true, false, false, true, false, true, true, false] R, .D⟩ =
    some ⟨app [false, true] L, app [true, false, false, false, true, false, false, true, true] R, .D⟩ := rfl

def ops : List OP :=
  [⟨[true, false, false, true, false, false, false], [false, false, false, true, false, false, true], fun L R => .of (ob_000 L R)⟩,
   ⟨[true, false, false, true, false, true, false, true, false, false, false],
    [false, false, false, true, false, false, false, true, false, false, true], fun L R => .of (ob_010 L R)⟩,
   ⟨[true, false, false, true, false, true, true, false], [false, false, false, true, false, false, true, true],
    fun L R => .of (ob_101 L R)⟩]

/-- A merged word that starts with `10011` is read as a carried wall with gap 0 in front of the rest. -/
def expandW3 : Nat → Toks → Toks
  | 0, ts => ts
  | f + 1, ts =>
    match (carried ts).2 with
    | (w, g) :: r =>
      if w.take 5 = w3 ∧ 5 < w.length then expandW3 f ((carried ts).1.map (fun g => (w3, g)) ++ (w3, 0) :: (w.drop 5, g) :: r)
      else ts
    | [] => ts

theorem expandW3_spec (Z : Tape) : ∀ (f : Nat) (ts : Toks), TT (expandW3 f ts) Z = TT ts Z
  | 0, ts => rfl
  | f + 1, ts => by
    simp only [expandW3]
    split
    · rename_i w g r hr
      split
      · rename_i hw
        rw [expandW3_spec Z f]
        conv => rhs; rw [carried_spec ts, hr]
        simp only [TT_append, TT, rep_zero, app_app]
        congr 2
        conv => rhs; rw [← List.take_append_drop 5 w]
        rw [hw.1]
      · rfl
    · rfl

theorem TT_CHO (gs : List Nat) (Z : Tape) :
    TT (gs.map (fun g => ([true, false, false, false, false], g))) Z = CHO gs Z := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, TT, CHO, ih]

def tryBP (gs : List Nat) (rest : Toks) : List BP → Option (List Bool × Toks)
  | [] => none
  | b :: bs => match peel 64 b.u rest with
    | some ts' => some (b.u2, ts')
    | none => tryBP gs rest bs

theorem tryBP_spec (gs : List Nat) (rest : Toks) : ∀ (bs : List BP) (u2 : List Bool) (ts' : Toks),
    tryBP gs rest bs = some (u2, ts') → ∃ b ∈ bs, b.u2 = u2 ∧ TT rest blank = app b.u (TT ts' blank)
  | [], _, _, h => by simp [tryBP] at h
  | b :: bs, u2, ts', h => by
    simp only [tryBP] at h
    split at h
    · rename_i ts'' e; simp at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨b, by simp, rfl, peel_spec blank rfl 64 b.u rest _ e⟩
    · obtain ⟨b', hb', h1, h2⟩ := tryBP_spec gs rest bs u2 ts' h
      exact ⟨b', by simp [hb'], h1, h2⟩

/-- A bounce at the first wall after the carried ones (`f`: how many merged words to read as a carried wall first). -/
def mvBounceE (f : Nat) (g0 : Nat) (ts : Toks) : Option (Nat × Toks) :=
  match g0 with
  | 0 => none
  | x + 1 =>
    match tryBP (carried (expandW3 f ts)).1 (carried (expandW3 f ts)).2 bps with
    | some (u2, ts') => some (x + 2, (carried (expandW3 f ts)).1.map (fun g => (w4, g)) ++ (true :: u2, 0) :: ts')
    | none => none

theorem mvBounceE_sound (f g0 : Nat) (ts : Toks) (r : Nat × Toks) (h : mvBounceE f g0 ts = some r) :
    Reach1 (SC g0 ts) (SC r.1 r.2) := by
  unfold mvBounceE at h
  split at h
  · cases h
  · rename_i x
    split at h
    · rename_i u2 ts' e
      simp at h; subst h
      obtain ⟨b, -, rfl, hr⟩ := tryBP_spec _ _ bps u2 ts' e
      have e1 : tapeOf (x + 1) ts = rep (x + 1) c (CH w3 (carried (expandW3 f ts)).1 (app b.u (TT ts' blank))) := by
        have e0 : TT (expandW3 f ts) blank = CH w3 (carried (expandW3 f ts)).1 (TT (carried (expandW3 f ts)).2 blank) := by
          conv => lhs; rw [carried_spec (expandW3 f ts)]
          rw [TT_append, TT_CH]
        rw [tapeOf, ← expandW3_spec blank f ts, e0, hr]
      have e2 := sweep b.hb x (carried (expandW3 f ts)).1 (TT ts' blank)
      simp only [SC, Sample]
      rw [e1]
      simp only [tapeOf, TT_append, TT_CH]
      exact e2
    · cases h

def mvBounce (g0 : Nat) (ts : Toks) : Option (Nat × Toks) :=
  (mvBounceE 0 g0 ts).orElse fun _ => (mvBounceE 1 g0 ts).orElse fun _ => mvBounceE 2 g0 ts

theorem mvBounce_sound (g0 : Nat) (ts : Toks) (r : Nat × Toks) (h : mvBounce g0 ts = some r) :
    Reach1 (SC g0 ts) (SC r.1 r.2) := by
  unfold mvBounce at h
  cases e1 : mvBounceE 0 g0 ts with
  | some a => rw [e1, orElse_some] at h; cases h; exact mvBounceE_sound 0 g0 ts _ e1
  | none =>
    rw [e1, orElse_none] at h
    cases e2 : mvBounceE 1 g0 ts with
    | some a => rw [e2, orElse_some] at h; cases h; exact mvBounceE_sound 1 g0 ts _ e2
    | none => rw [e2, orElse_none] at h; exact mvBounceE_sound 2 g0 ts _ h

def tryOP (rest : Toks) : List OP → Option (List Bool × Toks)
  | [] => none
  | b :: bs => match peel 64 b.u rest with
    | some ts' => some (b.u2, ts')
    | none => tryOP rest bs

theorem tryOP_spec (rest : Toks) : ∀ (bs : List OP) (u2 : List Bool) (ts' : Toks),
    tryOP rest bs = some (u2, ts') → ∃ b ∈ bs, b.u2 = u2 ∧ TT rest blank = app b.u (TT ts' blank)
  | [], _, _, h => by simp [tryOP] at h
  | b :: bs, u2, ts', h => by
    simp only [tryOP] at h
    split at h
    · rename_i ts'' e; simp at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨b, by simp, rfl, peel_spec blank rfl 64 b.u rest _ e⟩
    · obtain ⟨b', hb', h1, h2⟩ := tryOP_spec rest bs u2 ts' h
      exact ⟨b', by simp [hb'], h1, h2⟩

/-- An overflow: every wall before the turning point is `10011`. -/
def mvOver (g0 : Nat) (ts : Toks) : Option (Nat × Toks) :=
  match g0 with
  | 0 => none
  | x + 1 =>
    match tryOP (carried ts).2 ops with
    | some (u2, ts') => some (0, (W0, x + 1) :: (carried ts).1.map (fun g => ([true, false, false, false, false], g)) ++
        (true :: u2, 0) :: ts')
    | none => none

theorem mvOver_sound (g0 : Nat) (ts : Toks) (r : Nat × Toks) (h : mvOver g0 ts = some r) :
    Reach1 (SC g0 ts) (SC r.1 r.2) := by
  unfold mvOver at h
  split at h
  · cases h
  · rename_i x
    split at h
    · rename_i u2 ts' e
      simp at h; subst h
      obtain ⟨b, -, rfl, hr⟩ := tryOP_spec _ ops u2 ts' e
      have e0 : TT ts blank = CH w3 (carried ts).1 (TT (carried ts).2 blank) := by
        conv => lhs; rw [carried_spec ts]
        rw [TT_append, TT_CH]
      have e1 : tapeOf (x + 1) ts = rep (x + 1) c (CH w3 (carried ts).1 (app b.u (TT ts' blank))) := by
        rw [tapeOf, e0, hr]
      have e2 := sweep_overflow_at b.hb x (carried ts).1 (TT ts' blank)
      simp only [SC, Sample]
      rw [e1]
      simp only [tapeOf, TT, TT_append, TT_CHO, rep_zero]
      exact e2
    · cases h

/-- The single `0` wall takes a block from the gap on its left. -/
def mvZ (g0 : Nat) (ts : Toks) : Option (Nat × Toks) :=
  match (carried ts).2 with
  | (w, g + 1) :: r =>
    if w = WZ then
      match (carried ts).1.reverse, g0 with
      | [], x + 2 => some (x + 2, (W0, g + 1) :: r)
      | (h + 1) :: gr, x + 1 => some (x + 2, (gr.reverse ++ [h]).map (fun g => (w4, g)) ++ (W0, g + 1) :: r)
      | _, _ => none
    else none
  | _ => none

theorem mvZ_sound (g0 : Nat) (ts : Toks) (r : Nat × Toks) (h : mvZ g0 ts = some r) :
    Reach1 (SC g0 ts) (SC r.1 r.2) := by
  unfold mvZ at h
  split at h
  · rename_i w g rr hc
    split at h
    · rename_i hw; subst hw
      have hts := carried_spec ts
      rw [hc] at hts
      split at h
      · rename_i x hrev
        have h := Option.some.inj h; subst h
        have : (carried ts).1 = [] := by simpa using hrev
        rw [this] at hts; simp at hts; rw [hts]
        exact mv_z0 x g rr
      · rename_i hh gr x hrev
        have h := Option.some.inj h; subst h
        have : (carried ts).1 = gr.reverse ++ [hh + 1] := by
          rw [← List.reverse_reverse (carried ts).1, hrev]; simp
        rw [this] at hts; rw [hts]
        exact mv_z x gr.reverse hh g rr
      · cases h
    · cases h
  · cases h

/-- The sweep right after an overflow, when the tape starts with the new wall. -/
def mvHat (g0 : Nat) (ts : Toks) : Option (Nat × Toks) :=
  match g0, ts with
  | 0, (w, g + 1) :: r => if w = W0 then some (1, (W1, g) :: r) else none
  | _, _ => none

theorem mvHat_sound (g0 : Nat) (ts : Toks) (r : Nat × Toks) (h : mvHat g0 ts = some r) :
    Reach1 (SC g0 ts) (SC r.1 r.2) := by
  unfold mvHat at h
  split at h
  · rename_i w g rr
    split at h
    · rename_i hw; subst hw; simp at h; subst h; exact mv_hat g rr
    · cases h
  · cases h

/-! ### A merged wall that a sweep passes through

`10010100` (left by a collision) is crossed by the right-moving sweep like a gap of two blocks: the gaps on both
sides of it join. -/

abbrev PW : List Bool := [true, false, false, true, false, true, false, false]

theorem s_pass (L R : Tape) : steps 18 ⟨L, app ([false, false, false] ++ PW) R, .D⟩ =
    some ⟨rep 2 p L, app [false, false, false] R, .D⟩ := rfl

theorem LT_rep_cons (k n x : Nat) (ns : List Nat) : rep k p (LT (n :: ns) x) = LT ((k + n) :: ns) x := by
  simp only [LT, List.foldr_cons]; rw [rep_add]

theorem LT_rep_nil (k x : Nat) : rep k p (LT [] x) = LT [] (k + x) := by
  simp only [LT, List.foldr_nil]; rw [rep_add]

theorem sweep_pass {u u'' : List Bool}
    (hb : ∀ L R, Reach ⟨L, app ([false, false, false] ++ u) R, .D⟩ ⟨app [true, false, true] L, app ([false, false] ++ u'') R, .A⟩)
    (x : Nat) (gs1 : List Nat) (h g : Nat) (gs2 : List Nat) (R : Tape) :
    Reach1 ⟨blank, rep (x + 1) c (CH w3 (gs1 ++ [h]) (app PW (rep g c (CH w3 gs2 (app u R))))), .D⟩
      ⟨blank, rep (x + 2) c (CH w4 (gs1 ++ [g + (2 + h)] ++ gs2) (app (true :: u'') R)), .D⟩ := by
  have h1 := right_start x (CH w3 (gs1 ++ [h]) (app PW (rep g c (CH w3 gs2 (app u R)))))
  have h2 := right_pass x (app PW (rep g c (CH w3 gs2 (app u R)))) (gs1 ++ [h]) []
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    List.append_nil] at h2
  have h3 := Reach.of (s_pass (LT (h :: gs1.reverse) x) (rep g c (CH w3 gs2 (app u R))))
  rw [LT_rep_cons] at h3
  have h4 := cross_gap_r g (LT ((2 + h) :: gs1.reverse) x) (CH w3 gs2 (app u R))
  rw [LT_rep_cons] at h4
  have h5 := right_pass x (app u R) gs2 ((g + (2 + h)) :: gs1.reverse)
  have h6 := hb (LT (gs2.reverse ++ (g + (2 + h)) :: gs1.reverse) x) R
  have h7 := ret x (gs2.reverse ++ (g + (2 + h)) :: gs1.reverse) (app u'' R)
  have e : gs2.reverse ++ (g + (2 + h)) :: gs1.reverse = (gs1 ++ [g + (2 + h)] ++ gs2).reverse := by simp
  rw [e, readout, ro_read] at h7
  rw [e] at h6 h5
  exact h1.tr (h2.tr (h3.tr (h4.tr (h5.tr (h6.tr h7)))))

theorem sweep_pass0 {u u'' : List Bool}
    (hb : ∀ L R, Reach ⟨L, app ([false, false, false] ++ u) R, .D⟩ ⟨app [true, false, true] L, app ([false, false] ++ u'') R, .A⟩)
    (x : Nat) (g : Nat) (gs2 : List Nat) (R : Tape) :
    Reach1 ⟨blank, rep (x + 1) c (app PW (rep g c (CH w3 gs2 (app u R)))), .D⟩
      ⟨blank, rep (g + (2 + x) + 2) c (CH w4 gs2 (app (true :: u'') R)), .D⟩ := by
  have h1 := right_start x (app PW (rep g c (CH w3 gs2 (app u R))))
  have h3 := Reach.of (s_pass (LT [] x) (rep g c (CH w3 gs2 (app u R))))
  rw [LT_rep_nil] at h3
  have h4 := cross_gap_r g (LT [] (2 + x)) (CH w3 gs2 (app u R))
  rw [LT_rep_nil] at h4
  have h5 := right_pass (g + (2 + x)) (app u R) gs2 []
  have h6 := hb (LT (gs2.reverse ++ []) (g + (2 + x))) R
  have h7 := ret (g + (2 + x)) (gs2.reverse ++ []) (app u'' R)
  rw [List.append_nil] at h5 h6 h7
  rw [readout, ro_read] at h7
  exact h1.tr (h3.tr (h4.tr (h5.tr (h6.tr h7))))

def mvPass (g0 : Nat) (ts : Toks) : Option (Nat × Toks) :=
  match g0 with
  | 0 => none
  | x + 1 =>
    match (carried ts).2 with
    | (w, g) :: ts2 =>
      if w = PW then
        match tryBP (carried ts2).1 (carried ts2).2 bps with
        | some (u2, ts') =>
          match (carried ts).1.reverse with
          | [] => some (g + (2 + x) + 2, (carried ts2).1.map (fun g => (w4, g)) ++ (true :: u2, 0) :: ts')
          | h :: rs => some (x + 2, (rs.reverse ++ [g + (2 + h)] ++ (carried ts2).1).map (fun g => (w4, g)) ++
              (true :: u2, 0) :: ts')
        | none => none
      else none
    | [] => none

theorem mvPass_sound (g0 : Nat) (ts : Toks) (r : Nat × Toks) (hm : mvPass g0 ts = some r) :
    Reach1 (SC g0 ts) (SC r.1 r.2) := by
  unfold mvPass at hm
  split at hm
  · cases hm
  · rename_i x
    split at hm
    · rename_i w g ts2 e
      split at hm
      · rename_i hw
        subst hw
        split at hm
        · rename_i u2 ts' e2
          obtain ⟨b, -, rfl, hr⟩ := tryBP_spec _ _ bps u2 ts' e2
          have e3 : TT ts2 blank = CH w3 (carried ts2).1 (app b.u (TT ts' blank)) := by
            conv => lhs; rw [carried_spec ts2]
            rw [TT_append, TT_CH, hr]
          have e1 : ts = (carried ts).1.map (fun g => (w3, g)) ++ (PW, g) :: ts2 := by
            conv => lhs; rw [carried_spec ts]
            rw [e]
          split at hm
          · rename_i e4
            have e5 : (carried ts).1 = [] := by simpa using e4
            cases hm
            simp only [SC, Sample, tapeOf]
            rw [e1, e5]
            simp only [List.map_nil, List.nil_append, TT, TT_append, TT_CH]
            rw [e3]
            exact sweep_pass0 b.hb x g (carried ts2).1 (TT ts' blank)
          · rename_i h rs e4
            have e5 : (carried ts).1 = rs.reverse ++ [h] := by
              rw [← List.reverse_reverse (carried ts).1, e4]; simp
            cases hm
            simp only [SC, Sample, tapeOf]
            rw [e1, e5]
            simp only [TT, TT_append, TT_CH]
            rw [e3]
            exact sweep_pass b.hb x rs.reverse h g (carried ts2).1 (TT ts' blank)
        · cases hm
      · cases hm
    · cases hm

/-- **One sweep**, by the first move that applies, then the canonical form. -/
def step1 (g0 : Nat) (ts : Toks) : Option (Nat × Toks) :=
  match (mvHat g0 ts).orElse fun _ => (mvZ g0 ts).orElse fun _ => (mvBounce g0 ts).orElse fun _ =>
    (mvPass g0 ts).orElse fun _ => mvOver g0 ts with
  | some r => some (canon r.1 r.2)
  | none => none

theorem step1_sound (g0 : Nat) (ts : Toks) (r : Nat × Toks) (h : step1 g0 ts = some r) :
    Reach1 (SC g0 ts) (SC r.1 r.2) := by
  unfold step1 at h
  split at h
  · rename_i r0 e
    simp at h; subst h
    have hc : SC r0.1 r0.2 = SC (canon r0.1 r0.2).1 (canon r0.1 r0.2).2 := by
      simp only [SC]; rw [canon_spec]
    rw [← hc]
    cases e1 : mvHat g0 ts with
    | some a => rw [e1, orElse_some] at e; cases e; exact mvHat_sound g0 ts _ e1
    | none =>
      rw [e1, orElse_none] at e
      cases e2 : mvZ g0 ts with
      | some a => rw [e2, orElse_some] at e; cases e; exact mvZ_sound g0 ts _ e2
      | none =>
        rw [e2, orElse_none] at e
        cases e3 : mvBounce g0 ts with
        | some a => rw [e3, orElse_some] at e; cases e; exact mvBounce_sound g0 ts _ e3
        | none =>
          rw [e3, orElse_none] at e
          cases e4 : mvPass g0 ts with
          | some a => rw [e4, orElse_some] at e; cases e; exact mvPass_sound g0 ts _ e4
          | none => rw [e4, orElse_none] at e; exact mvOver_sound g0 ts _ e
  · cases h

end H144992
