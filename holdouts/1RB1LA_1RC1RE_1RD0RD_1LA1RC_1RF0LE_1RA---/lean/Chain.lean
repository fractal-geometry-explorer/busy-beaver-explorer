import SecondStock

/-!
# A tape simulator with rules for blocks, stocks, conversions and levels: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  The tape left of the head is a list of segments: blocks `u^n`, runs `w^n` and plain cells (`Sg`).  `ev` computes what one
packet, k packets, k packets across a stock, or the conversion of a block make of such a tape.  It runs the machine on short windows and
uses four rules that hold for any cells around them: a packet passes a block unchanged, it crosses a stock of any length, a conversion
turns three words u into one word w, and a level sends one packet of four on.  `ev_sound` is the one theorem about it.  `drive` repeats
trips, counts levels and jumps over the rounds of a stock; `drive_sound` says that the machine gets there, after at least 4^g trips.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 20000

inductive Sg where
  | u (n : Nat)
  | w (n : Nat)
  | lit (l : List Bool)
  deriving Repr, DecidableEq

def encS : List Sg → Tape → Tape
  | [], L => L
  | .u n :: T, L => rep n uL (encS T L)
  | .w n :: T, L => rep n wL (encS T L)
  | .lit l :: T, L => app l (encS T L)

/-! ## Putting segments in front of a tape -/

def cU (n : Nat) : List Sg → List Sg
  | .u m :: T => .u (n + m) :: T
  | T => if n = 0 then T else .u n :: T

theorem cU_enc (n : Nat) (T : List Sg) (L : Tape) : encS (cU n T) L = rep n uL (encS T L) := by
  unfold cU; split
  · simp only [encS, rep_add]
  · split
    · rename_i h; subst h; rfl
    · rfl

def cW (n : Nat) : List Sg → List Sg
  | .w m :: T => .w (n + m) :: T
  | T => if n = 0 then T else .w n :: T

theorem cW_enc (n : Nat) (T : List Sg) (L : Tape) : encS (cW n T) L = rep n wL (encS T L) := by
  unfold cW; split
  · simp only [encS, rep_add]
  · split
    · rename_i h; subst h; rfl
    · rfl

/-- The words p at the front of a list. -/
def peel (p : List Bool) : Nat → List Bool → Nat × List Bool
  | 0, l => (0, l)
  | f + 1, l => match splitPre p l with
    | some r => ((peel p f r).1 + 1, (peel p f r).2)
    | none => (0, l)

theorem peel_app (p : List Bool) (T : Tape) : ∀ (f : Nat) (l : List Bool), app l T = rep (peel p f l).1 p (app (peel p f l).2 T)
  | 0, l => rfl
  | f + 1, l => by
    unfold peel; split
    · rename_i r h
      rw [splitPre_sound _ _ _ h, ← app_app, peel_app p T f r]; rfl
    · rfl

/-- Cells that do not start with a word u, before a tape that does not start with cells; words at their end join the run behind them. -/
def cEnd (l : List Bool) (T : List Sg) : List Sg :=
  if l = [] then T else
  match T with
  | .w m :: T2 =>
    let p := peel wL.reverse l.length l.reverse
    if p.1 ≠ 0 ∧ l = p.2.reverse ++ Wn p.1 then
      if p.2 = [] then .w (p.1 + m) :: T2 else .lit p.2.reverse :: .w (p.1 + m) :: T2
    else .lit l :: T
  | .u m :: T2 =>
    let p := peel uL.reverse l.length l.reverse
    if p.1 ≠ 0 ∧ l = p.2.reverse ++ U p.1 then
      if p.2 = [] then .u (p.1 + m) :: T2 else .lit p.2.reverse :: .u (p.1 + m) :: T2
    else .lit l :: T
  | _ => .lit l :: T

theorem cEnd_enc (l : List Bool) (T : List Sg) (L : Tape) : encS (cEnd l T) L = app l (encS T L) := by
  unfold cEnd; split
  · rename_i h; subst h; rfl
  · split
    · rename_i m T2
      simp only
      generalize peel wL.reverse l.length l.reverse = p
      split
      · rename_i h
        conv => rhs; rw [h.2]
        split
        · rename_i h2; simp only [encS, h2, List.reverse_nil, List.nil_append, app_Wn, rep_add]
        · simp only [encS, ← app_app, app_Wn, rep_add]
      · rfl
    · rename_i m T2
      simp only
      generalize peel uL.reverse l.length l.reverse = p
      split
      · rename_i h
        conv => rhs; rw [h.2]
        split
        · rename_i h2; simp only [encS, h2, List.reverse_nil, List.nil_append, app_U, rep_add]
        · simp only [encS, ← app_app, app_U, rep_add]
      · rfl
    · rfl

/-- The first eight words u inside a list of cells: what stands before them and from them on. -/
def findU : List Bool → List Bool → Option (List Bool × List Bool)
  | _, [] => none
  | p, a :: l => if (splitPre (U 8) (a :: l)).isSome then some (p.reverse, a :: l) else findU (a :: p) l

/-- Plain cells as a segment; a long list with a block u^n inside is split there. -/
def mkLit (l : List Bool) (T : List Sg) : List Sg :=
  if (l.drop 300).isEmpty then .lit l :: T else
  match findU [] l with
  | some (a, b) =>
    if l = a ++ b then .lit a :: .u (peel uL b.length b).1 :: .lit (peel uL b.length b).2 :: T else .lit l :: T
  | none => .lit l :: T

theorem mkLit_enc (l : List Bool) (T : List Sg) (L : Tape) : encS (mkLit l T) L = app l (encS T L) := by
  unfold mkLit; split
  · rfl
  · split
    · rename_i a b _
      split
      · rename_i h
        rw [h, ← app_app, peel_app uL (encS T L) b.length b]; rfl
      · rfl
    · rfl

/-- Cells in front of a tape. -/
def cLit (l : List Bool) : List Sg → List Sg
  | .lit l2 :: T =>
    if (l2.drop 4000).isEmpty then let p := peel uL (l.length + 200) (l ++ l2); cU p.1 (if p.2 = [] then T else mkLit p.2 T)
    else let p := peel uL l.length l; cU p.1 (if p.2 = [] then .lit l2 :: T else .lit p.2 :: .lit l2 :: T)
  | T => let p := peel uL l.length l; cU p.1 (cEnd p.2 T)

theorem cLit_enc (l : List Bool) (T : List Sg) (L : Tape) : encS (cLit l T) L = app l (encS T L) := by
  unfold cLit; split
  · rename_i l2 T
    simp only [encS]
    split
    · rw [app_app l l2, peel_app uL (encS T L) (l.length + 200) (l ++ l2)]
      generalize peel uL (l.length + 200) (l ++ l2) = p
      simp only [cU_enc]
      split
      · rename_i h; rw [h]; rfl
      · rw [mkLit_enc]
    · rw [peel_app uL (app l2 (encS T L)) l.length l]
      generalize peel uL l.length l = p
      simp only [cU_enc]
      split
      · rename_i h; rw [h]; rfl
      · rfl
  · simp only [cU_enc, cEnd_enc, ← peel_app]

/-! ## Taking cells off a tape -/

/-- The next cells the head gets: one word of a run, or at most 64 plain cells. -/
def pull : List Sg → Option (List Bool × List Sg)
  | .u (n + 1) :: T => some (uL, .u n :: T)
  | .w (n + 1) :: T => some (wL, .w n :: T)
  | .u 0 :: T => pull T
  | .w 0 :: T => pull T
  | .lit [] :: T => pull T
  | .lit (a :: l) :: T => if (l.drop 63).isEmpty then some (a :: l, T) else some ((a :: l).take 64, .lit ((a :: l).drop 64) :: T)
  | [] => none

theorem pull_enc : ∀ (T : List Sg) {p : List Bool × List Sg}, pull T = some p → ∀ L, encS T L = app p.1 (encS p.2 L) := by
  intro T
  induction T with
  | nil => intro p h; simp [pull] at h
  | cons s T ih =>
    intro p h L
    match s, h with
    | .u (n + 1), h => simp only [pull, Option.some.injEq] at h; subst h; rfl
    | .w (n + 1), h => simp only [pull, Option.some.injEq] at h; subst h; rfl
    | .u 0, h => exact ih (by simpa [pull] using h) L
    | .w 0, h => exact ih (by simpa [pull] using h) L
    | .lit [], h => exact ih (by simpa [pull] using h) L
    | .lit (a :: l), h =>
      simp only [pull] at h; split at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · simp only [Option.some.injEq] at h; subst h
        simp only [encS]; rw [app_app, List.take_append_drop]

/-- The first k cells. -/
def takeC : Nat → Nat → List Sg → Option (List Bool × List Sg)
  | 0, _, _ => none
  | f + 1, k, T => if k = 0 then some ([], cLit [] T) else
    (pull T).bind fun p => if p.1.length ≤ k then (takeC f (k - p.1.length) p.2).map fun x => (p.1 ++ x.1, x.2)
      else some (p.1.take k, cLit (p.1.drop k) p.2)

theorem takeC_enc : ∀ (f k : Nat) (T : List Sg) {p : List Bool × List Sg}, takeC f k T = some p → ∀ L, encS T L = app p.1 (encS p.2 L)
  | 0, _, _, _, h, _ => by simp [takeC] at h
  | f + 1, k, T, p, h, L => by
    unfold takeC at h; split at h
    · simp only [Option.some.injEq] at h; subst h; simp only [cLit_enc]; rfl
    · obtain ⟨q, h1, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨x, h2, h⟩ := Option.map_eq_some_iff.mp h
        subst h
        rw [pull_enc T h1 L, takeC_enc f _ _ h2 L, app_app]
      · simp only [Option.some.injEq] at h; subst h
        rw [pull_enc T h1 L, cLit_enc, app_app, List.take_append_drop]

/-- The string p off the front. -/
def cutS (p : List Bool) (T : List Sg) : Option (List Sg) :=
  (takeC (p.length + 1) p.length T).bind fun x => if x.1 = p then some x.2 else none

theorem cutS_enc {p : List Bool} {T T' : List Sg} (h : cutS p T = some T') (L : Tape) : encS T L = app p (encS T' L) := by
  obtain ⟨x, h1, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i e; simp only [Option.some.injEq] at h; subst h; rw [takeC_enc _ _ _ h1 L, e]
  · cases h

/-- About k cells, to look at. -/
def look : Nat → Nat → List Sg → List Bool
  | 0, _, _ => []
  | f + 1, k, T => if k = 0 then [] else match pull T with
    | some p => p.1 ++ look f (k - p.1.length) p.2
    | none => []

/-! ## Markers -/

def tryMark (m0 : List Bool) : Option Mark :=
  (runS 0 [] m0 pk .E).bind fun a => (splitPre (U 1) a).bind fun m1 => (runS 0 [] m1 pk .E).bind fun b => (splitPre (U 2) b).bind fun m2 =>
    (runS 0 [] m2 pk .E).bind fun c => (splitPre (U 1) c).bind fun m3 => if Mark.ok ⟨m0, m1, m2, m3⟩ = true then some ⟨m0, m1, m2, m3⟩ else none

inductive Hit where
  | lev (M : Mark)
  | ink (I : List Bool)

/-- The first prefix of c, up to a word u, that is a marker at digit 0 or an inert string. -/
def findHit (c : List Bool) : Nat → Nat → Option Hit
  | 0, _ => none
  | f + 1, k =>
    if (splitPre uL (c.drop k)).isSome then
      match tryMark (c.take k) with
      | some M => some (.lev M)
      | none => if inkOk (c.take k) = true then some (.ink (c.take k)) else findHit c f (k + 2)
    else if k < c.length then findHit c f (k + 2) else none

inductive Bulk where
  | lev (n : Nat) (M : Mark) (X : List Sg)
  | ink (n : Nat) (I : List Bool) (X : List Sg)
  | no

/-- A tape that starts with a level at digit 0 or with an inert string. -/
def bulk : List Sg → Bulk
  | .u (n + 1) :: T =>
    match findHit (look 100 260 T) 130 8 with
    | some (.lev M) => if M.ok = true then match cutS M.m0 T with
      | some X => .lev n M X
      | none => .no
      else .no
    | some (.ink I) => if inkOk I = true then match cutS I T with
      | some X => .ink n I X
      | none => .no
      else .no
    | none => .no
  | _ => .no

theorem bulk_lev {T X : List Sg} {n : Nat} {M : Mark} (h : bulk T = .lev n M X) :
    M.ok = true ∧ ∀ L, encS T L = rep (n + 1) uL (app M.m0 (encS X L)) := by
  unfold bulk at h; split at h
  · split at h
    · split at h
      · rename_i hM
        split at h
        · rename_i e; cases h; exact ⟨hM, fun L => by simp only [encS]; rw [cutS_enc e L]⟩
        · cases h
      · cases h
    · split at h
      · split at h <;> cases h
      · cases h
    · cases h
  · cases h

theorem bulk_ink {T X : List Sg} {n : Nat} {I : List Bool} (h : bulk T = .ink n I X) :
    inkOk I = true ∧ ∀ L, encS T L = rep (n + 1) uL (app I (encS X L)) := by
  unfold bulk at h; split at h
  · split at h
    · split at h
      · split at h <;> cases h
      · cases h
    · split at h
      · rename_i hM
        split at h
        · rename_i e; cases h; exact ⟨hM, fun L => by simp only [encS]; rw [cutS_enc e L]⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- k packets of a level, counted. -/
theorem Mark.levelN {M : Mark} (hM : M.ok = true) : ∀ {j : Nat} (n : Nat) {X X' : Tape}, Trips j X X' →
    Trips (4 * j) (rep (n + 1) uL (app M.m0 X)) (rep (n + 1 + 2 * j) uL (app M.m0 X'))
  | 0, n, X, X', h => by cases h; rfl
  | j + 1, n, X, X', ⟨Y, hw, h⟩ => by
    have h2 := Mark.levelN (M := M) hM (n + 2) h
    simp only [Mark.ok, Bool.and_eq_true] at hM
    obtain ⟨⟨⟨h0, h1⟩, h3⟩, h4⟩ := hM
    rw [show 4 * (j + 1) = 4 + 4 * j by omega, show n + 1 + 2 * (j + 1) = n + 2 + 1 + 2 * j by omega]
    refine Trips.add ?_ h2
    exact ⟨_, ⟨_, rfl, turn_V h0 n X⟩, _, ⟨_, rfl, turn_V h1 n X⟩, _, ⟨_, rfl, turn_V h3 (n + 1) X⟩, _, ⟨_, rfl, pass_V h4 (n + 1) hw⟩, rfl⟩

theorem ConvT.add : ∀ {i j : Nat} {X Y Z : Tape}, ConvT i X Y → ConvT j Y Z → ConvT (i + j) X Z
  | 0, j, _, _, _, h, h2 => by cases h; rwa [Nat.zero_add]
  | i + 1, j, _, _, _, ⟨Y1, h, h1⟩, h2 => by rw [Nat.succ_add]; exact ⟨Y1, h, ConvT.add h1 h2⟩

/-- Four steps of the conversion of a block before a marker at digit 0 use six words and send one packet on. -/
theorem Mark.conv4 {M : Mark} (hM : M.ok = true) : ∀ {i : Nat} (n : Nat) {X X' : Tape}, Trips i X X' →
    ConvT (4 * i) (rep (n + 2 + 6 * i) uL (app M.m0 X)) (rep (n + 2) uL (app M.m0 X'))
  | 0, n, X, X', h => by cases h; rfl
  | i + 1, n, X, X', ⟨Y, hw, h⟩ => by
    have h2 := Mark.conv4 (M := M) hM n h
    simp only [Mark.ok, Bool.and_eq_true] at hM
    obtain ⟨⟨⟨h0, h1⟩, h3⟩, h4⟩ := hM
    rw [show 4 * (i + 1) = 4 + 4 * i by omega, show n + 2 + 6 * (i + 1) = 3 + (n + 5 + 6 * i) by omega]
    refine ConvT.add (Y := rep (n + 2 + 6 * i) uL (app M.m0 Y)) ?_ h2
    refine ⟨_, ⟨_, rep_add _ _ _ _, turn_V h0 _ X⟩, _, ⟨rep (n + 3 + 6 * i) uL (app M.m1 X), ?_, turn_V h1 _ X⟩,
      _, ⟨rep (n + 2 + 6 * i) uL (app M.m2 X), ?_, turn_V h3 _ X⟩, _, ⟨rep (n + 6 * i) uL (app M.m3 X), ?_, ?_⟩, rfl⟩
    · rw [← rep_add]; congr 1; omega
    · rw [← rep_add]; congr 1; omega
    · rw [← rep_add]; congr 1; omega
    · have := pass_V h4 (n + 6 * i) hw
      rwa [show n + 6 * i + 2 = n + 2 + 6 * i by omega] at this

/-- k packets over a string that hands every packet on. -/
theorem Fars.pass {X : List Bool} (hX : runG .C 0 [1] X cA .A = some (tl ++ X)) : ∀ {k : Nat} {T T' : Tape}, Trips k T T' →
    Fars k (app X T) (app X T')
  | 0, _, _, h => by cases h; rfl
  | _ + 1, _, _, ⟨Y, ⟨Z, hz, hv⟩, h2⟩ => ⟨_, far_any hX (Y' := Y) ⟨Y, ⟨Z, hz, hv⟩, rfl⟩, Fars.pass hX h2⟩

/-- The first prefix of c, up to a word u, that hands every packet on that has crossed the stock. -/
def findPass (c : List Bool) : Nat → Nat → Option (List Bool)
  | 0, _ => none
  | f + 1, k =>
    if (splitPre uL (c.drop k)).isSome then
      if runG .C 0 [1] (c.take k) cA .A = some (tl ++ c.take k) then some (c.take k) else findPass c f (k + 2)
    else if k < c.length then findPass c f (k + 2) else none

/-! ## The evaluator -/

inductive Job where
  | pkt (T : List Sg)
  | go (qe : St) (l r : List Bool) (q : St) (T : List Sg)
  | trips (k : Nat) (T : List Sg)
  | fars (k : Nat) (T : List Sg)
  | conv (T : List Sg)

/-- What a result means. -/
def Job.Ok (L : Tape) : Job → Nat × List Sg → Prop
  | .pkt T, p => V (encS T L) (encS p.2 L)
  | .go qe l r q T, p => ∀ R, ∃ s, steps s ⟨app l (encS T L), app r R, q⟩ = some ⟨encS p.2 L, R, qe⟩
  | .trips k T, p => Trips k (encS T L) (encS p.2 L)
  | .fars k T, p => Fars k (encS T L) (encS p.2 L)
  | .conv T, p => ConvT p.1 (encS T L) (encS p.2 L)

/-- The head stands before twelve zeros and a long block: a conversion. -/
def convStart (l r : List Bool) (q : St) (T : List Sg) : Option (List Bool) :=
  match T with
  | .u n :: _ => if l = [] ∧ q = .D ∧ 9 ≤ n then splitPre Z12 r else none
  | _ => none

theorem convStart_sound {l r r1 : List Bool} {q : St} {T : List Sg} (h : convStart l r q T = some r1) : l = [] ∧ q = .D ∧ r = Z12 ++ r1 := by
  unfold convStart at h; split at h
  · split at h
    · rename_i e; exact ⟨e.1, e.2.1, splitPre_sound _ _ _ h⟩
    · cases h
  · cases h

def ev : Nat → Job → Option (Nat × List Sg)
  | 0, _ => none
  | f + 1, .pkt (.u n :: T) => (ev f (.pkt T)).map fun p => (0, cU n p.2)
  | f + 1, .pkt T => (pull T).bind fun x => ev f (.go .D x.1 pk .E x.2)
  | f + 1, .go qe l r q T =>
    match convStart l r q T with
    | some r1 => (ev f (.conv T)).bind fun p => (ev f (.go .D [] Z12 .D p.2)).bind fun p2 => ev f (.go qe [] r1 .D (cW p.1 p2.2))
    | none =>
      match lrun trans 20000 0 l r q with
      | some (.exR _ l' q') => if q' = qe then some (0, cLit l' T) else none
      | some (.exL _ r' q') =>
        match (if q' = .E then splitPre pk1 r' else none) with
        | some r1 => (ev f (.pkt T)).bind fun p => ev f (.go qe [] r1 .D p.2)
        | none =>
          match (if q' = .A then splitPre cA r' else none), T with
          | some r1, .w n :: B => (ev f (.fars 1 B)).bind fun p => ev f (.go qe tl r1 .C (cW n p.2))
          | _, _ => match pull T with
            | some (a :: l2, T2) => ev f (.go qe l2 (a :: r') q' T2)
            | _ => none
      | _ => none
  | f + 1, .trips k T =>
    if k = 0 then some (0, T) else
    match (if 8 ≤ k ∧ k % 5 = 0 then bulk T else .no) with
    | .lev n M X => (ev f (.trips (k / 4) X)).bind fun p => ev f (.trips (k % 4) (cU (n + 1 + 2 * (k / 4)) (cLit M.m0 p.2)))
    | .ink n I X => (ev f (.trips k X)).map fun p => (0, cU (n + 1) (cLit I p.2))
    | .no => (cutS uL T).bind fun T1 => (ev f (.pkt T1)).bind fun p => ev f (.trips (k - 1) p.2)
  | f + 1, .fars k T =>
    if k = 0 then some (0, T) else
    match (if 8 ≤ k ∧ k % 5 = 0 then findPass (look 100 460 T) 230 8 else none) with
    | some X => if runG .C 0 [1] X cA .A = some (tl ++ X) then
        (cutS X T).bind fun T1 => (ev f (.trips k T1)).map fun p => (0, cLit X p.2)
      else none
    | none => (pull T).bind fun x => (ev f (.go .C x.1 cA .A x.2)).bind fun p => (cutS tl p.2).bind fun T1 => ev f (.fars (k - 1) T1)
  | f + 1, .conv T =>
    match (if f % 5 = 0 then bulk T else .no) with
    | .lev n M X =>
      if 14 ≤ n then
        (ev f (.trips ((n - 1) / 6) X)).bind fun p => (ev f (.conv (cU (n - 1 - 6 * ((n - 1) / 6) + 2) (cLit M.m0 p.2)))).map fun p2 =>
          (4 * ((n - 1) / 6) + p2.1, p2.2)
      else match cutS (U 3) T with
        | some T1 => (ev f (.pkt T1)).bind fun p => (ev f (.conv p.2)).map fun p2 => (p2.1 + 1, p2.2)
        | none => some (0, T)
    | _ => match cutS (U 3) T with
        | some T1 => (ev f (.pkt T1)).bind fun p => (ev f (.conv p.2)).map fun p2 => (p2.1 + 1, p2.2)
        | none => some (0, T)

theorem wr_tl (n : Nat) (X : Tape) : rep n wr (app tl X) = app tl (rep n wL X) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [← rep_app_comm, show app wr (app tl X) = app tl (app wL X) from rfl, ih, rep_app_comm]

theorem V.trip {X Y : Tape} {k : Nat} {Z : Tape} (h : V X Y) (h2 : Trips k Y Z) : Trips (k + 1) (app uL X) Z := ⟨Y, ⟨X, rfl, h⟩, h2⟩

theorem go_pull {qe q : St} {l2 r : List Bool} {a : Bool} {X Y : Tape}
    (h : ∀ R, ∃ s, steps s ⟨app l2 X, app (a :: r) R, q⟩ = some ⟨Y, R, qe⟩) (R : Tape) :
    ∃ s, steps s (lcfg (app (a :: l2) X) (app r R) q) = some ⟨Y, R, qe⟩ := h R

theorem ev_sound (L : Tape) : ∀ (f : Nat) (j : Job) (p : Nat × List Sg), ev f j = some p → j.Ok L p := by
  intro f
  induction f with
  | zero => intro j p h; simp [ev] at h
  | succ f ih =>
    intro j p h
    have conv1 : ∀ {T : List Sg} {p : Nat × List Sg}, (match cutS (U 3) T with
        | some T1 => (ev f (.pkt T1)).bind fun p => (ev f (.conv p.2)).map fun p2 => (p2.1 + 1, p2.2)
        | none => some (0, T)) = some p → ConvT p.1 (encS T L) (encS p.2 L) := by
      intro T p h
      split at h
      · rename_i T1 h1
        obtain ⟨p1, h2, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨p2, h3, h⟩ := Option.map_eq_some_iff.mp h
        subst h
        exact ⟨_, ⟨_, by rw [cutS_enc h1 L, app_U], ih _ _ h2⟩, ih _ _ h3⟩
      · simp only [Option.some.injEq] at h; subst h; rfl
    match j, h with
    | .pkt T, h =>
      unfold ev at h; split at h
      all_goals first | cases ‹Nat.succ _ = 0› | skip
      all_goals try contradiction
      · rename_i e1 e2; cases e1; cases e2
        obtain ⟨p1, h1, h⟩ := Option.map_eq_some_iff.mp h
        subst h
        simp only [Job.Ok, encS, cU_enc]
        exact V.blk _ (ih _ _ h1)
      · rename_i e1 e2; cases e1; cases e2
        obtain ⟨x, h1, h⟩ := Option.bind_eq_some_iff.mp h
        have := ih _ _ h
        simp only [Job.Ok] at this ⊢
        rw [pull_enc _ h1 L]; exact this
    | .go qe l r q T, h =>
      simp only [ev] at h
      simp only [Job.Ok]
      intro R
      split at h
      · rename_i r1 hc
        obtain ⟨rfl, rfl, rfl⟩ := convStart_sound hc
        obtain ⟨p1, h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨p2, h2, h⟩ := Option.bind_eq_some_iff.mp h
        have k1 : ConvT p1.1 (encS T L) (encS p1.2 L) := ih _ _ h1
        obtain ⟨s1, k1⟩ := k1.run (app r1 R)
        obtain ⟨s2, k2⟩ := (ih _ _ h2 : ∀ R, _) (rep p1.1 cw (app r1 R))
        obtain ⟨s3, k3⟩ := cross_cw p1.1 (encS p2.2 L) (app r1 R)
        obtain ⟨s4, k4⟩ := (ih _ _ h : ∀ R, _) R
        rw [cW_enc] at k4
        rw [← app_app]
        exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans k1 k2) k3) k4⟩
      · split at h
        · rename_i n l' q' e
          split at h
          · rename_i hq
            simp only [Option.some.injEq] at h; subst h; subst hq
            have := lrun_sound trans 20000 0 _ r q _ e (encS T L) R
            exact ⟨_, by rw [cLit_enc]; exact this⟩
          · cases h
        · rename_i n r' q' e
          have s0 := lrun_sound trans 20000 0 _ r q _ e (encS T L) R
          split at h
          · rename_i r1 h1
            split at h1
            · rename_i hq; subst hq
              obtain ⟨p1, h2, h⟩ := Option.bind_eq_some_iff.mp h
              rw [splitPre_sound _ _ _ h1, ← app_app] at s0
              obtain ⟨s1, k1⟩ := (ih _ _ h2 : V _ _).lcfg (app r1 R)
              obtain ⟨s2, k2⟩ := (ih _ _ h : ∀ R, _) R
              exact ⟨_, steps_seq trans (steps_seq trans s0 k1) k2⟩
            · cases h1
          · split at h
            · rename_i r1 n B h1 _
              split at h1
              · rename_i hq; subst hq
                obtain ⟨p1, h2, h⟩ := Option.bind_eq_some_iff.mp h
                rw [splitPre_sound _ _ _ h1, ← app_app] at s0
                obtain ⟨Y, h3, h4⟩ := (ih _ _ h2 : Fars 1 _ _)
                have h4 : Y = encS p1.2 L := h4
                subst h4
                obtain ⟨s1, k1⟩ := cA_lcfg (h3 n (app r1 R)) (by simp)
                obtain ⟨s2, k2⟩ := (ih _ _ h : ∀ R, _) R
                rw [cW_enc] at k2
                rw [wr_tl] at k1
                exact ⟨_, steps_seq trans (steps_seq trans s0 k1) k2⟩
              · cases h1
            · split at h
              · rename_i a l2 T2 h1
                rw [pull_enc _ h1 L] at s0 ⊢
                obtain ⟨s1, k1⟩ := go_pull (ih _ _ h : ∀ R, _) R
                exact ⟨_, steps_seq trans s0 k1⟩
              · cases h
        · cases h
    | .trips k T, h =>
      simp only [ev] at h
      simp only [Job.Ok]
      split at h
      · rename_i hk; simp only [Option.some.injEq] at h; subst h; subst hk; rfl
      · rename_i hk
        split at h
        · rename_i n M X hb
          split at hb
          · obtain ⟨p1, h1, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨hM, e⟩ := bulk_lev hb
            have k1 := Mark.levelN hM n (ih _ _ h1 : Trips _ _ _)
            have k2 : Trips _ _ _ := ih _ _ h
            rw [cU_enc, cLit_enc] at k2
            rw [e L]
            have := Trips.add k1 k2
            rwa [Nat.div_add_mod] at this
          · cases hb
        · rename_i n I X hb
          split at hb
          · obtain ⟨p1, h1, h⟩ := Option.map_eq_some_iff.mp h
            subst h
            obtain ⟨hI, e⟩ := bulk_ink hb
            simp only [cU_enc, cLit_enc, e L]
            exact Trips.ink hI n (ih _ _ h1 : Trips _ _ _)
          · cases hb
        · obtain ⟨T1, h1, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨p1, h2, h⟩ := Option.bind_eq_some_iff.mp h
          have := V.trip (ih _ _ h2 : V _ _) (ih _ _ h : Trips _ _ _)
          rw [← cutS_enc h1 L, Nat.sub_add_cancel (by omega)] at this
          exact this
    | .fars k T, h =>
      simp only [ev] at h
      simp only [Job.Ok]
      split at h
      · rename_i hk; simp only [Option.some.injEq] at h; subst h; subst hk; rfl
      · rename_i hk
        split at h
        · rename_i X hb
          split at h
          · rename_i hX
            obtain ⟨T1, h1, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨p1, h2, h⟩ := Option.map_eq_some_iff.mp h
            subst h
            simp only [cLit_enc, cutS_enc h1 L]
            exact Fars.pass hX (ih _ _ h2 : Trips _ _ _)
          · cases h
        · obtain ⟨x, h1, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨p1, h2, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨T1, h3, h⟩ := Option.bind_eq_some_iff.mp h
          have k1 : ∀ R, ∃ s, steps s ⟨app x.1 (encS x.2 L), app cA R, .A⟩ = some ⟨encS p1.2 L, R, .C⟩ := ih _ _ h2
          rw [← pull_enc _ h1 L, cutS_enc h3 L] at k1
          have kf : Far (encS T L) (encS T1 L) := by
            intro n R
            obtain ⟨s1, j1⟩ := far_ws n (encS T L) R
            obtain ⟨s2, j2⟩ := k1 (rep n cwA R)
            obtain ⟨s3, j3⟩ := far_cs n (app tl (encS T1 L)) R
            exact ⟨_, steps_seq trans (steps_seq trans j1 j2) j3⟩
          obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          exact ⟨_, kf, ih _ _ h⟩
    | .conv T, h =>
      simp only [ev] at h
      simp only [Job.Ok]
      split at h
      · rename_i n M X hb
        split at h
        · rename_i hn
          have hb : bulk T = .lev n M X := by split at hb; exact hb; cases hb
          obtain ⟨hM, e⟩ := bulk_lev hb
          obtain ⟨p1, h1, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨p2, h2, h⟩ := Option.map_eq_some_iff.mp h
          subst h
          have k1 := Mark.conv4 hM (n - 1 - 6 * ((n - 1) / 6)) (ih _ _ h1 : Trips _ _ _)
          have k2 : ConvT _ _ _ := ih _ _ h2
          rw [cU_enc, cLit_enc] at k2
          have := ConvT.add k1 k2
          rw [show n - 1 - 6 * ((n - 1) / 6) + 2 + 6 * ((n - 1) / 6) = n + 1 by omega, ← e L] at this
          exact this
        · exact conv1 h
      · exact conv1 h

/-! ## Rows with stocks inside -/

/-- f puts l levels at digit 0, and inert strings, in front of a tape.  A level may hold a whole stock in its marker (`lev_in`), over a
string X0 that hands on every packet that has crossed the stock. -/
inductive RowS : Nat → (Tape → Tape) → Prop
  | nil : RowS 0 id
  | lev {l : Nat} {f : Tape → Tape} (M : Mark) (hM : M.ok = true) (n : Nat) (h : RowS l f) : RowS (l + 1) (fun X => rep (n + 1) uL (app M.m0 (f X)))
  | ink {l : Nat} {f : Tape → Tape} (I : List Bool) (hI : inkOk I = true) (n : Nat) (h : RowS l f) : RowS l (fun X => rep (n + 1) uL (app I (f X)))
  | inn {l : Nat} {f : Tape → Tape} (X0 : List Bool) (hX : runG .C 0 [1] X0 cA .A = some (tl ++ X0)) (n j : Nat) (h : RowS l f) :
      RowS (l + 1) (fun X => rep (n + 1) uL (app inW0 (rep (j + 1) wL (app X0 (f X)))))

theorem RowS.of {l : Nat} {f : Tape → Tape} (h : Row l f) : RowS l f := by
  induction h with
  | nil => exact .nil
  | lev M hM n _ ih => exact .lev M hM n ih
  | ink I hI n _ ih => exact .ink I hI n ih

theorem inn_level {X0 : List Bool} (hX : runG .C 0 [1] X0 cA .A = some (tl ++ X0)) (j : Nat) : ∀ {k : Nat} (n : Nat) {X X' : Tape}, Trips k X X' →
    ∃ n', Trips (4 * k) (rep (n + 1) uL (app inW0 (rep (j + 1) wL (app X0 X)))) (rep (n' + 1) uL (app inW0 (rep (j + 1) wL (app X0 X'))))
  | 0, n, _, _, h => by cases h; exact ⟨n, rfl⟩
  | k + 1, n, _, _, ⟨Y, ⟨Z, hz, hv⟩, h⟩ => by
    obtain ⟨n', h2⟩ := inn_level hX j (n + 2) h
    refine ⟨n', ?_⟩
    rw [show 4 * (k + 1) = 4 + 4 * k by omega]
    exact Trips.add (H60438.lev_in n j (far_any hX (Y' := Y) ⟨Y, ⟨Z, hz, hv⟩, rfl⟩)) h2

theorem RowS.trips {l : Nat} {f : Tape → Tape} (h : RowS l f) : ∀ {j : Nat} {X X' : Tape}, Trips j X X' →
    ∃ f', RowS l f' ∧ Trips (4 ^ l * j) (f X) (f' X') := by
  induction h with
  | nil => intro j X X' h; exact ⟨id, .nil, by simpa using h⟩
  | lev M hM n _ ih =>
    intro j X X' h
    obtain ⟨f', h1, h2⟩ := ih h
    obtain ⟨n', h3⟩ := M.level hM n h2
    exact ⟨_, .lev M hM n' h1, by rw [Nat.pow_succ, Nat.mul_comm _ 4, Nat.mul_assoc]; exact h3⟩
  | ink I hI n _ ih =>
    intro j X X' h
    obtain ⟨f', h1, h2⟩ := ih h
    exact ⟨_, .ink I hI n h1, Trips.ink hI n h2⟩
  | inn X0 hX n i _ ih =>
    intro j X X' h
    obtain ⟨f', h1, h2⟩ := ih h
    obtain ⟨n', h3⟩ := inn_level hX i n h2
    exact ⟨_, .inn X0 hX n' i h1, by rw [Nat.pow_succ, Nat.mul_comm _ 4, Nat.mul_assoc]; exact h3⟩

theorem RowS.comp {a b : Nat} {f g : Tape → Tape} (hf : RowS a f) (hg : RowS b g) : RowS (a + b) (f ∘ g) := by
  induction hf with
  | nil => rw [Nat.zero_add]; exact hg
  | lev M hM n _ ih => rw [Nat.succ_add]; exact .lev M hM n ih
  | ink I hI n _ ih => exact .ink I hI n ih
  | inn X0 hX n i _ ih => rw [Nat.succ_add]; exact .inn X0 hX n i ih

/-! ## The driver -/

structure Run where
  (v g : Nat) (T : List Sg) (log : List (Nat × Nat))

/-- A run of w behind the bottom S: its length and the tape left of it. -/
def stock (S : List Bool) (T : List Sg) : Option (Nat × List Sg) :=
  match cutS S T with
  | some (.w m :: B) => some (m, B)
  | _ => none

theorem stock_enc {S : List Bool} {T : List Sg} {p : Nat × List Sg} (h : stock S T = some p) (L : Tape) :
    encS T L = app S (rep p.1 wL (encS p.2 L)) := by
  unfold stock at h; split at h
  · rename_i m B e; simp only [Option.some.injEq] at h; subst h; exact cutS_enc e L
  · cases h

/-- A tape that starts with a level that holds a stock: the block, the stock, the string behind it, and the rest. -/
def inner : List Sg → Option (Nat × Nat × List Bool × List Sg)
  | .u (n + 1) :: T1 =>
    match stock inW0 T1 with
    | some (m + 1, B) =>
      match findPass (look 100 460 B) 230 8 with
      | some X0 => if runG .C 0 [1] X0 cA .A = some (tl ++ X0) then (cutS X0 B).map fun X => (n, m, X0, X) else none
      | none => none
    | _ => none
  | _ => none

theorem inner_enc {T X : List Sg} {n m : Nat} {X0 : List Bool} (h : inner T = some (n, m, X0, X)) :
    runG .C 0 [1] X0 cA .A = some (tl ++ X0) ∧ ∀ L, encS T L = rep (n + 1) uL (app inW0 (rep (m + 1) wL (app X0 (encS X L)))) := by
  unfold inner at h; split at h
  · split at h
    · rename_i hs
      split at h
      · split at h
        · rename_i hX
          obtain ⟨X1, h1, h⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          refine ⟨hX, fun L => ?_⟩
          simp only [encS]
          rw [stock_enc hs L]; simp only [cutS_enc h1 L]
        · cases h
      · cases h
    · cases h
  · cases h

/-- One step of the driver: many rounds of a stock, a level or an inert string put aside, or one trip. -/
def next (f : Nat) (x : Run) : Option Run :=
  match stock (BL 0) x.T with
  | some (m, B) =>
    if 42 ≤ m then (ev f (.fars ((m - 20) / 11) B)).map fun p =>
      ⟨x.v + 2 * ((m - 20) / 11), x.g, cLit (BL 0) (cW (m - 11 * ((m - 20) / 11)) p.2), (m, x.v + 2 * ((m - 20) / 11)) :: x.log⟩
    else rest f x
  | none =>
    match stock botB x.T with
    | some (m, B) =>
      if 80 ≤ m then (ev f (.fars (5 * ((m - 40) / 27)) B)).map fun p =>
        ⟨x.v + 4 * ((m - 40) / 27), x.g, cLit botB (cW (m - 27 * ((m - 40) / 27)) p.2), (m, x.v + 4 * ((m - 40) / 27)) :: x.log⟩
      else rest f x
    | none => rest f x
where rest (f : Nat) (x : Run) : Option Run :=
  match bulk x.T with
  | .lev _ _ X => some ⟨x.v + 1, x.g, X, x.log⟩
  | .ink _ _ X => some ⟨x.v, x.g, X, x.log⟩
  | .no => match inner x.T with
    | some (_, m, _, X) => some ⟨x.v + 1, x.g, X, (m + 1, 0) :: x.log⟩
    | none => (cutS uL x.T).bind fun T1 => (ev f (.pkt T1)).map fun p => ⟨x.v, x.v, p.2, x.log⟩

/-- From the tape X0 the machine gets to x, after at least 4^g trips. -/
def Gets (L X0 : Tape) (x : Run) : Prop := ∃ t f, RowS x.v f ∧ Trips t X0 (f (encS x.T L)) ∧ (4 ^ x.g ≤ t ∨ x.g = 0)

theorem Gets.jump {L X0 : Tape} {x : Run} (h : Gets L X0 x) {t2 k : Nat} {f2 : Tape → Tape} {T : List Sg} {lg : List (Nat × Nat)}
    (hr : RowS k f2) (ht : Trips t2 (encS x.T L) (f2 (encS T L))) : Gets L X0 ⟨x.v + k, x.g, T, lg⟩ := by
  obtain ⟨t, f, r, k1, hg⟩ := h
  obtain ⟨f', r', k2⟩ := r.trips ht
  refine ⟨t + 4 ^ x.v * t2, f' ∘ f2, r'.comp hr, Trips.add k1 k2, ?_⟩
  rcases hg with h | h
  · exact .inl (Nat.le_trans h (Nat.le_add_right _ _))
  · exact .inr h

theorem next_sound {fu : Nat} {L X0 : Tape} {x y : Run} (h : next fu x = some y) (hx : Gets L X0 x) : Gets L X0 y := by
  have hrest : ∀ {y}, next.rest fu x = some y → Gets L X0 y := by
    intro y h
    unfold next.rest at h
    split at h
    · rename_i n M X hb
      obtain ⟨hM, e⟩ := bulk_lev hb
      simp only [Option.some.injEq] at h; subst h
      exact hx.jump (t2 := 0) (k := 1) (RowS.lev M hM n .nil) (e L)
    · rename_i n I X hb
      obtain ⟨hI, e⟩ := bulk_ink hb
      simp only [Option.some.injEq] at h; subst h
      exact hx.jump (t2 := 0) (k := 0) (RowS.ink I hI n .nil) (e L)
    · split at h
      · rename_i n m X0 X hi
        obtain ⟨hX, e⟩ := inner_enc hi
        simp only [Option.some.injEq] at h; subst h
        exact hx.jump (t2 := 0) (k := 1) (RowS.inn X0 hX n m .nil) (e L)
      · obtain ⟨T1, h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨p, h2, h⟩ := Option.map_eq_some_iff.mp h
        subst h
        obtain ⟨t, f, r, k1, -⟩ := hx
        have w : W (encS x.T L) (encS p.2 L) := ⟨_, cutS_enc h1 L, ev_sound L _ _ _ h2⟩
        obtain ⟨f', r', k2⟩ := r.trips (Trips.one w)
        exact ⟨_, f', r', Trips.add k1 k2, .inl (by rw [Nat.mul_one]; exact Nat.le_add_left _ _)⟩
  unfold next at h
  split at h
  · rename_i m B hs
    split at h
    · rename_i hm
      obtain ⟨p, h1, h⟩ := Option.map_eq_some_iff.mp h
      subst h
      obtain ⟨t, f, -, r, k⟩ := roundsA ((m - 20) / 11) (m - 11 * ((m - 20) / 11) - 9) (ev_sound L _ _ _ h1 : Fars _ _ _)
      rw [show 11 * ((m - 20) / 11) + (m - 11 * ((m - 20) / 11) - 9 + 9) = m by omega, ← stock_enc hs L] at k
      refine hx.jump (.of r) (t2 := t) ?_
      rw [cLit_enc, cW_enc]
      rwa [show m - 11 * ((m - 20) / 11) - 9 + 9 = m - 11 * ((m - 20) / 11) by omega] at k
    · exact hrest h
  · split at h
    · rename_i m B hs
      split at h
      · rename_i hm
        obtain ⟨p, h1, h⟩ := Option.map_eq_some_iff.mp h
        subst h
        obtain ⟨t, f, -, r, k⟩ := roundsB ((m - 40) / 27) (m - 27 * ((m - 40) / 27)) (ev_sound L _ _ _ h1 : Fars _ _ _)
        rw [show 27 * ((m - 40) / 27) + (m - 27 * ((m - 40) / 27)) = m by omega, ← stock_enc hs L] at k
        refine hx.jump (.of r) (t2 := t) ?_
        rw [cLit_enc, cW_enc]; exact k
      · exact hrest h
    · exact hrest h

/-- n steps of the driver, or as many as it can. -/
def drive (fu : Nat) : Nat → Run → Run
  | 0, x => x
  | n + 1, x => match next fu x with
    | some y => drive fu n y
    | none => x

theorem drive_sound {fu : Nat} {L X0 : Tape} : ∀ (n : Nat) {x : Run}, Gets L X0 x → Gets L X0 (drive fu n x)
  | 0, _, h => h
  | n + 1, x, h => by
    unfold drive; split
    · rename_i y e; exact drive_sound n (next_sound e h)
    · exact h

/-- The list form of a counter as segments. -/
def ofIt : List It → List Sg
  | [] => []
  | .lev d n :: r => cU n (cLit (SL d) (ofIt r))
  | .ink k :: r => cU 1 (cLit (IL k) (ofIt r))
  | .zone b m x :: r => cLit (BL b) (cW m (cLit (XL x) (ofIt r)))

theorem ofIt_encS (l : List It) (L : Tape) : encS (ofIt l) L = encN l L := by
  induction l with
  | nil => rfl
  | cons i r ih => cases i <;> simp only [ofIt, encN, cU_enc, cW_enc, cLit_enc, ih] <;> rfl

end H60438

#print axioms H60438.ev_sound
#print axioms H60438.drive_sound
#print axioms H60438.ofIt_encS
