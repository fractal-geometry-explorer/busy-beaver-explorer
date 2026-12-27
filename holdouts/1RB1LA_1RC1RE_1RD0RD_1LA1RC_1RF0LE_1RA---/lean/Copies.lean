import GapStock

/-!
# Tapes with k copies of a word: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  `exS` runs a list of carries on a tape that is given as plain strings and blocks of k - a copies of a word, for all k at once.
The moves inside a carry are given as a list of commands, and each command is checked: a window run (`lrun`) on the plain cells next to the
head, or a crossing of a whole block of copies, for which one copy is run.  `exS_cost`: a checked list of carries is true for every k, every tape on the
left that answers the packets (`RS`) and every tape on the right, and `costS` counts its packets.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 20000

/-- Plain cells, or k - a copies of a word. -/
inductive Seg where
  | lit (w : List Bool)
  | cop (w : List Bool) (a : Nat)
  deriving DecidableEq

def den (k : Nat) : List Seg → Tape → Tape
  | [], T => T
  | .lit w :: S, T => app w (den k S T)
  | .cop w a :: S, T => rep (k - a) w (den k S T)

/-- At most so many copies are taken off a block, so k must be at least this. -/
def kMin : Nat := 40

/-! ## The same tape written in another way -/

inductive Re where
  | cat | nil | ins | un | rollA | rollB
  | cut (n : Nat) | rotA (n : Nat) | rotB (n : Nat)
  | at (r : Re)

def re : Re → List Seg → Option (List Seg)
  | .cat, .lit v :: .lit w :: S => some (.lit (v ++ w) :: S)
  | .nil, .lit [] :: S => some S
  | .ins, S => some (.lit [] :: S)
  | .un, .cop w a :: S => if a < kMin then some (.lit w :: .cop w (a + 1) :: S) else none
  | .rollA, .cop w (a + 1) :: .lit v :: S => if a < kMin then (splitPre w v).map fun v' => .cop w a :: .lit v' :: S else none
  | .rollB, .lit v :: .cop w (a + 1) :: S =>
    if a < kMin ∧ v = v.take (v.length - w.length) ++ w then some (.lit (v.take (v.length - w.length)) :: .cop w a :: S) else none
  | .cut n, .lit w :: S => some (.lit (w.take n) :: .lit (w.drop n) :: S)
  | .rotA n, .cop w a :: .lit v :: S => (splitPre (w.take n) v).map fun v' => .lit (w.take n) :: .cop (w.drop n ++ w.take n) a :: .lit v' :: S
  | .rotB n, .lit v :: .cop w a :: S =>
    if v = v.take (v.length - (w.length - n)) ++ w.drop n then
      some (.lit (v.take (v.length - (w.length - n))) :: .cop (w.drop n ++ w.take n) a :: .lit (w.drop n) :: S) else none
  | .at r, s :: S => (re r S).map (s :: ·)
  | _, _ => none

theorem rep_rot (x y : List Bool) (n : Nat) (T : Tape) : rep n (x ++ y) (app x T) = app x (rep n (y ++ x) T) :=
  (rep_rotate n x (y ++ x) (x ++ y) (by simp) T).symm

theorem rep_un {k a : Nat} (h : a < k) (w : List Bool) (T : Tape) : app w (rep (k - (a + 1)) w T) = rep (k - a) w T := by
  rw [show k - a = (k - (a + 1)) + 1 by omega]; rfl

theorem re_sound : ∀ (r : Re) {S S' : List Seg}, re r S = some S' → ∀ {k : Nat}, kMin ≤ k → ∀ T, den k S T = den k S' T := by
  intro r
  induction r with
  | «at» r ih =>
    intro S S' h k hk T
    match S, h with
    | s :: S, h =>
      simp only [re, Option.map_eq_some_iff] at h
      obtain ⟨S1, h1, rfl⟩ := h
      cases s <;> simp only [den, ih h1 hk T]
  | ins =>
    intro S S' h k hk T
    simp only [re, Option.some.injEq] at h
    subst h; rfl
  | _ =>
    intro S S' h k hk T
    unfold re at h
    split at h <;> simp only [reduceCtorEq, Option.some.injEq, Option.map_eq_some_iff, Option.ite_none_right_eq_some] at h
    all_goals first
      | cases ‹_ = Re.at _›
      | (subst h; simp only [den, app_app, List.take_append_drop]; try rfl)
      | (obtain ⟨h1, rfl⟩ := h; simp only [den]; exact (rep_un (Nat.lt_of_lt_of_le h1 hk) _ _).symm)
      | (obtain ⟨h1, v, h2, rfl⟩ := h; rw [splitPre_sound _ _ _ h2]; simp only [den]
         rw [← app_app, rep_app_comm, ← rep_un (Nat.lt_of_lt_of_le h1 hk)]; rfl)
      | (obtain ⟨⟨h1, h2⟩, rfl⟩ := h; simp only [den]; rw [← rep_un (Nat.lt_of_lt_of_le h1 hk), app_app, ← h2])
      | (obtain ⟨v, h2, rfl⟩ := h; rw [splitPre_sound _ _ _ h2]; simp only [den]
         rw [← app_app, ← rep_rot, List.take_append_drop])
      | (obtain ⟨h2, rfl⟩ := h; simp only [den]; rw [rep_rot, List.take_append_drop, app_app, ← h2])

/-! ## The commands of a carry -/

/-- The head on a tape of segments: it reads the first cell on the right, or (`fl`) the first cell on the left. -/
structure Cf where
  (L : List Seg) (q : St) (R : List Seg) (fl : Bool)
  deriving DecidableEq

def Cf.conf (k : Nat) (Y T : Tape) (c : Cf) : Config :=
  if c.fl then lcfg (den k c.L Y) (den k c.R T) c.q else ⟨den k c.L Y, den k c.R T, c.q⟩

/-- `run`: a window run.  `zipL n`, `zipR n`: the head crosses all copies, with n cells in front of it that stay.  `pull`, `pullw`: the tape on the left
gives a word.  `pkt`: a packet leaves to the left and comes back.  `pktQ`: the same when a copy follows.  `zipW n a`: every copy sends a packet.
`conv`: the block on the left is turned into words w. -/
inductive Cmd where
  | run | ent | pull | pullw | pkt | pktQ | conv
  | reL (r : Re) | reR (r : Re)
  | zipL (n : Nat) | zipR (n : Nat) | zipW (n a : Nat)

def topL : List Seg → List Bool × List Seg
  | .lit l :: S => (l, S)
  | S => ([], S)

theorem topL_den (k : Nat) (S : List Seg) (T : Tape) : den k S T = app (topL S).1 (den k (topL S).2 T) := by
  unfold topL; split <;> rfl

def cmd : Cmd → Cf → Option Cf
  | .run, ⟨L, q, .lit r :: R, false⟩ =>
    match lrun trans 20000 0 (topL L).1 r q with
    | some (.exR _ l' q') => some ⟨.lit l' :: (topL L).2, q', R, false⟩
    | some (.exL _ r' q') => some ⟨(topL L).2, q', .lit r' :: R, true⟩
    | _ => none
  | .ent, ⟨.lit (a :: l) :: L, q, .lit r :: R, true⟩ => some ⟨.lit l :: L, q, .lit (a :: r) :: R, false⟩
  | .pull, ⟨[], q, R, f⟩ => some ⟨[.lit uL], q, R, f⟩
  | .pullw, ⟨[], q, R, f⟩ => some ⟨[.lit wL], q, R, f⟩
  | .pkt, ⟨[], .E, .lit r :: R, true⟩ => (splitPre pk1 r).map fun r' => ⟨[], .D, .lit r' :: R, false⟩
  | .pktQ, ⟨[.lit I, .cop Q a], .E, .lit r :: R, true⟩ =>
    if Q = uL ++ I ∧ inkOk I = true then (splitPre pk1 r).map fun r' => ⟨[.lit Q, .cop Q a], .D, .lit r' :: R, false⟩ else none
  | .conv, ⟨[], .D, .lit r :: R, false⟩ => (splitPre Z12 r).map fun r' => ⟨[], .D, .lit r' :: R, false⟩
  | .reL r, ⟨L, q, R, f⟩ => (re r L).map fun L' => ⟨L', q, R, f⟩
  | .reR r, ⟨L, q, R, f⟩ => (re r R).map fun R' => ⟨L, q, R', f⟩
  | .zipL n, ⟨.cop (c :: w) a :: L, q, .lit r :: R, true⟩ =>
    match lrun trans 20000 0 w (c :: r.take n) q with
    | some (.exL _ r' q') => if q' = q then (splitPre (r.take n) r').map fun T => ⟨L, q, .lit (r.take n) :: .cop T a :: .lit (r.drop n) :: R, true⟩ else none
    | _ => none
  | .zipR n, ⟨L, q, .cop T a :: R, false⟩ =>
    match lrun trans 20000 0 ((topL L).1.take n) T q with
    | some (.exR _ l' q') =>
      if q' = q then (splitPre ((topL L).1.take n) l').map fun C =>
        ⟨.lit ((topL L).1.take n) :: .cop C a :: .lit ((topL L).1.drop n) :: (topL L).2, q, R, false⟩ else none
    | _ => none
  | .zipW n a, ⟨[.cop Q b], .D, .lit r :: R, false⟩ =>
    if a = b ∧ inkOk (Q.drop 6) = true ∧ Q = uL ++ Q.drop 6 then
      match lrun trans 20000 0 (Q ++ uL) (r.take n) .D with
      | some (.exL _ r' .E) => (splitPre (pk1 ++ r.take n) r').map fun T => ⟨[], .D, .lit (r.take n) :: .cop T a :: .lit (r.drop n) :: R, false⟩
      | _ => none
    else none
  | _, _ => none

/-- M steps of the conversion, and what the head does at the end of the block: M words w instead. -/
def Conv (M : Nat) (Y Y' : Tape) : Prop :=
  ∃ (lit e : List Bool) (as : List Nat) (b : Nat) (Y3 Y4 : Tape),
    ConvT M Y (app lit Y3) ∧ runS b as lit Z12 .D = some e ∧ Resp as b Y3 Y4 ∧ Y' = rep M wL (app e Y4)

/-- What a command asks of the tape on the left. -/
def BE (k M : Nat) : Cmd → Tape → Tape → Prop
  | .pull, Y, Y' => Y = app uL Y'
  | .pullw, Y, Y' => Y = app wL Y'
  | .pkt, Y, Y' => V Y Y'
  | .pktQ, Y, Y' => W Y Y'
  | .zipW _ a, Y, Y' => Trips (k - a) Y Y'
  | .conv, Y, Y' => Conv M Y Y'
  | _, Y, Y' => Y = Y'

theorem W.copies {I : List Bool} (hI : inkOk I = true) : ∀ (n : Nat) {X X' : Tape}, W X X' → W (rep n (uL ++ I) X) (rep n (uL ++ I) X')
  | 0, _, _, h => h
  | n + 1, X, X', h => by
    have h1 := pass_V (g := 1) hI 0 (W.copies hI n h)
    refine ⟨app I (rep n (uL ++ I) X), (app_app _ _ _).symm, ?_⟩
    show V _ (app (uL ++ I) (rep n (uL ++ I) X'))
    rw [← app_app]; exact h1

theorem zipL_run {w P T : List Bool} {c : Bool} {q : St} {n0 : Nat} (h : lrun trans 20000 0 w (c :: P) q = some (.exL n0 (P ++ T) q)) :
    ∀ (n : Nat) (X R : Tape), ∃ s, steps s (lcfg (rep n (c :: w) X) (app P R) q) = some (lcfg X (app P (rep n T R)) q)
  | 0, X, R => ⟨0, rfl⟩
  | n + 1, X, R => by
    have h1 := lrun_sound trans 20000 0 _ _ _ _ h (rep n (c :: w) X) R
    obtain ⟨s, h2⟩ := zipL_run h n X (app T R)
    rw [← app_app] at h1
    rw [rep_app_comm] at h2
    exact ⟨_, steps_seq trans h1 h2⟩

theorem zipR_run {B C T : List Bool} {q : St} {n0 : Nat} (h : lrun trans 20000 0 B T q = some (.exR n0 (B ++ C) q)) :
    ∀ (n : Nat) (X R : Tape), ∃ s, steps s ⟨app B X, rep n T R, q⟩ = some ⟨app B (rep n C X), R, q⟩
  | 0, X, R => ⟨0, rfl⟩
  | n + 1, X, R => by
    have h1 := lrun_sound trans 20000 0 _ _ _ _ h X (rep n T R)
    obtain ⟨s, h2⟩ := zipR_run h n (app C X) R
    rw [← app_app] at h1
    rw [rep_app_comm] at h2
    exact ⟨_, steps_seq trans h1 h2⟩

theorem zipW_run {I P T : List Bool} {n0 : Nat} (hI : inkOk I = true)
    (h : lrun trans 20000 0 ((uL ++ I) ++ uL) P .D = some (.exL n0 (pk1 ++ P ++ T) .E)) :
    ∀ (n : Nat) {X X' : Tape}, Trips n X X' → ∀ R, ∃ s, steps s ⟨rep n (uL ++ I) X, app P R, .D⟩ = some ⟨X', app P (rep n T R), .D⟩
  | 0, X, X', ht, R => by cases ht; exact ⟨0, rfl⟩
  | n + 1, X, X', ⟨Y, hw, ht⟩, R => by
    obtain ⟨X1, e1, hv⟩ := W.copies hI n hw
    have h1 := lrun_sound trans 20000 0 _ _ _ _ h X1 R
    rw [← app_app, ← app_app, ← app_app, ← e1] at h1
    obtain ⟨s2, h2⟩ := hv.lcfg (app P (app T R))
    obtain ⟨s3, h3⟩ := zipW_run hI h n ht (app T R)
    rw [rep_app_comm] at h3
    exact ⟨_, steps_seq trans (steps_seq trans h1 h2) h3⟩

theorem Conv.run {M : Nat} {Y Y' : Tape} (h : Conv M Y Y') (R : Tape) : ∃ s, steps s ⟨Y, app Z12 R, .D⟩ = some ⟨Y', R, .D⟩ := by
  obtain ⟨lit, e, as, b, Y3, Y4, h1, h2, h3, rfl⟩ := h
  obtain ⟨n3, s3⟩ := h1.run R
  obtain ⟨n4, s4⟩ := runS_sound b as lit Z12 .D e h2 h3 (rep M cw R)
  obtain ⟨n5, s5⟩ := cross_cw M (app e Y4) R
  exact ⟨_, steps_seq trans (steps_seq trans s3 s4) s5⟩

theorem cmd_sound {c : Cmd} {x x' : Cf} (h : cmd c x = some x') {k M : Nat} (hk : kMin ≤ k) {Y Y' : Tape} (hy : BE k M c Y Y') (T : Tape) :
    ∃ s, steps s (x.conf k Y T) = some (x'.conf k Y' T) := by
  unfold cmd at h
  split at h
  · -- run
    rename_i L q r R
    cases (show Y = Y' from hy)
    split at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    · rename_i n l' q' e
      subst h
      refine ⟨n - 0, ?_⟩
      show steps _ ⟨den k L Y, app r (den k R T), q⟩ = some ⟨app l' (den k (topL L).2 Y), den k R T, q'⟩
      rw [topL_den k L]; exact lrun_sound trans 20000 0 _ _ _ _ e _ _
    · rename_i n r' q' e
      subst h
      refine ⟨n - 0, ?_⟩
      show steps _ ⟨den k L Y, app r (den k R T), q⟩ = some (lcfg (den k (topL L).2 Y) (app r' (den k R T)) q')
      rw [topL_den k L]; exact lrun_sound trans 20000 0 _ _ _ _ e _ _
  · cases (show Y = Y' from hy); simp only [Option.some.injEq] at h; subst h; exact ⟨0, rfl⟩
  · cases (show Y = app uL Y' from hy); simp only [Option.some.injEq] at h; subst h; exact ⟨0, rfl⟩
  · cases (show Y = app wL Y' from hy); simp only [Option.some.injEq] at h; subst h; exact ⟨0, rfl⟩
  · -- pkt
    obtain ⟨r', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨s, h2⟩ := (show V Y Y' from hy).lcfg (app r' (den k _ T))
    rw [splitPre_sound _ _ _ h1]
    refine ⟨s, ?_⟩
    show steps s (lcfg Y (app (pk1 ++ r') _) .E) = _
    rw [← app_app]; exact h2
  · -- pktQ
    rename_i I Q a r R
    split at h
    · rename_i hc
      obtain ⟨r', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, hI⟩ := hc
      have h3 := pass_V (g := 1) hI 0 (W.copies hI (k - a) (show W Y Y' from hy))
      obtain ⟨s, h2⟩ := h3.lcfg (app r' (den k R T))
      rw [splitPre_sound _ _ _ h1]
      refine ⟨s, ?_⟩
      show steps s (lcfg (app I (rep (k - a) (uL ++ I) Y)) (app (pk1 ++ r') _) .E) =
        some ⟨app (uL ++ I) (rep (k - a) (uL ++ I) Y'), app r' (den k R T), .D⟩
      rw [← app_app, ← app_app]; exact h2
    · cases h
  · -- conv
    obtain ⟨r', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨s, h2⟩ := (show Conv M Y Y' from hy).run (app r' (den k _ T))
    rw [splitPre_sound _ _ _ h1]
    refine ⟨s, ?_⟩
    show steps s ⟨Y, app (Z12 ++ r') _, .D⟩ = _
    rw [← app_app]; exact h2
  · cases (show Y = Y' from hy)
    obtain ⟨L', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨0, ?_⟩
    simp only [Cf.conf, re_sound _ h1 hk Y]; rfl
  · cases (show Y = Y' from hy)
    obtain ⟨L', h1, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨0, ?_⟩
    simp only [Cf.conf, re_sound _ h1 hk T]; rfl
  · -- zipL
    rename_i n c w a L q r R
    cases (show Y = Y' from hy)
    split at h
    · rename_i n0 r' q' e
      split at h
      · rename_i hq; subst hq
        obtain ⟨T1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [splitPre_sound _ _ _ h1] at e
        obtain ⟨s, h2⟩ := zipL_run e (k - a) (den k L Y) (app (r.drop n) (den k R T))
        refine ⟨s, ?_⟩
        rw [app_app, List.take_append_drop] at h2
        exact h2
      · cases h
    · cases h
  · -- zipR
    rename_i n L q T0 a R
    cases (show Y = Y' from hy)
    split at h
    · rename_i n0 r' q' e
      split at h
      · rename_i hq; subst hq
        obtain ⟨T1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [splitPre_sound _ _ _ h1] at e
        obtain ⟨s, h2⟩ := zipR_run e (k - a) (app ((topL L).1.drop n) (den k (topL L).2 Y)) (den k R T)
        refine ⟨s, ?_⟩
        rw [app_app, List.take_append_drop, ← topL_den] at h2
        exact h2
      · cases h
    · cases h
  · -- zipW
    rename_i n a Q b r R
    split at h
    · rename_i hc
      obtain ⟨rfl, hI, hQ⟩ := hc
      split at h
      · rename_i n0 r' e
        obtain ⟨T1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [splitPre_sound _ _ _ h1] at e
        rw [hQ] at e
        obtain ⟨s, h2⟩ := zipW_run hI e (k - a) (show Trips (k - a) Y Y' from hy) (app (r.drop n) (den k R T))
        refine ⟨s, ?_⟩
        rw [app_app, List.take_append_drop, ← hQ] at h2
        exact h2
      · cases h
    · cases h
  · cases h

/-! ## Carries and lists of carries -/

def stepsC : List Cmd → Cf → Option Cf
  | [], x => some x
  | c :: p, x => (cmd c x).bind (stepsC p)

def RC (k M : Nat) : List Cmd → Tape → Tape → Prop
  | [], Y, Y' => Y = Y'
  | c :: p, Y, Y' => ∃ Y1, BE k M c Y Y1 ∧ RC k M p Y1 Y'

theorem stepsC_sound {k M : Nat} (hk : kMin ≤ k) : ∀ (p : List Cmd) {x x' : Cf}, stepsC p x = some x' → ∀ {Y Y' : Tape}, RC k M p Y Y' → ∀ T,
    ∃ s, steps s (x.conf k Y T) = some (x'.conf k Y' T)
  | [], x, x', h, Y, Y', hy, T => by
    simp only [stepsC, Option.some.injEq] at h; subst h; cases (show Y = Y' from hy); exact ⟨0, rfl⟩
  | c :: p, x, x', h, Y, Y', ⟨Y1, h1, hy⟩, T => by
    obtain ⟨x1, e1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s1, h2⟩ := cmd_sound e1 hk h1 T
    obtain ⟨s2, h3⟩ := stepsC_sound hk p h hy T
    exact ⟨_, steps_seq trans h2 h3⟩

/-- A carry, a finished level or inert string, or the tape written in another way. -/
inductive COp where
  | go (cs : List Cmd)
  | lev (k : Nat) (M : Mark)
  | ink (k : Nat) (I : List Bool)
  | re (r : Re)

def goS (cs : List Cmd) : List Seg → Option (List Seg)
  | .lit s :: S => (splitPre uL s).bind fun s1 => match stepsC cs ⟨.lit s1 :: S, .E, [.lit pk], false⟩ with
    | some ⟨L, .D, [], false⟩ => some L
    | _ => none
  | _ => none

def exS : List COp → List Seg → Option (List Seg)
  | [], S => some S
  | .go cs :: p, S => (goS cs S).bind (exS p)
  | .lev n M :: p, .lit s :: S => if n ≠ 0 ∧ M.ok = true then (splitPre (U n ++ M.m0) s).bind fun s1 => exS p (.lit s1 :: S) else none
  | .ink n I :: p, .lit s :: S => if n ≠ 0 ∧ inkOk I = true then (splitPre (U n ++ I) s).bind fun s1 => exS p (.lit s1 :: S) else none
  | .re r :: p, S => (re r S).bind (exS p)
  | _, _ => none

def levS : List COp → Nat
  | [] => 0
  | .lev _ _ :: p => levS p + 1
  | _ :: p => levS p

/-- The number of packets. -/
def costS : List COp → Nat
  | [] => 0
  | .go _ :: p => costS p + 1
  | .lev _ _ :: p => 4 * costS p
  | _ :: p => costS p

/-- The tape on the left answers. -/
def RS (k M : Nat) : List COp → Tape → Tape → Prop
  | [], Y, Y' => Y = Y'
  | .go cs :: p, Y, Y' => ∃ Y1, RC k M cs Y Y1 ∧ RS k M p Y1 Y'
  | _ :: p, Y, Y' => RS k M p Y Y'

theorem goS_sound {k M : Nat} (hk : kMin ≤ k) {cs : List Cmd} {S S' : List Seg} (h : goS cs S = some S') {Y Y' : Tape} (hy : RC k M cs Y Y') :
    W (den k S Y) (den k S' Y') := by
  unfold goS at h
  split at h
  · rename_i s S1
    obtain ⟨s1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i L e
      simp only [Option.some.injEq] at h; subst h
      refine ⟨app s1 (den k S1 Y), by rw [splitPre_sound _ _ _ h1]; simp only [den, app_app], fun R => ?_⟩
      exact stepsC_sound hk cs e hy R
    · cases h
  · cases h

theorem exS_cost {k M : Nat} (hk : kMin ≤ k) : ∀ (p : List COp) {S S' : List Seg}, exS p S = some S' → ∀ {Y Y' : Tape}, RS k M p Y Y' →
    ∃ f, Row (levS p) f ∧ Trips (costS p) (den k S Y) (f (den k S' Y'))
  | [], S, S', h, Y, Y', hy => by
    simp only [exS, Option.some.injEq] at h; subst h; cases (show Y = Y' from hy); exact ⟨id, .nil, rfl⟩
  | .go cs :: p, S, S', h, Y, Y', ⟨Y1, h1, hy⟩ => by
    obtain ⟨S1, e1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f, hf, ht⟩ := exS_cost hk p h hy
    exact ⟨f, hf, _, goS_sound hk e1 h1, ht⟩
  | .lev n M' :: p, .lit s :: S, S', h, Y, Y', hy => by
    simp only [exS] at h
    split at h
    · rename_i hn
      obtain ⟨s1, e1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨f, hf, ht⟩ := exS_cost hk p h hy
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.1
      obtain ⟨n', h2⟩ := M'.level hn.2 n ht
      refine ⟨_, .lev M' hn.2 n' hf, ?_⟩
      rw [splitPre_sound _ _ _ e1]
      show Trips _ (app (U (n + 1) ++ M'.m0 ++ s1) (den k S Y)) _
      rw [← app_app, ← app_app, app_U]; exact h2
    · cases h
  | .ink n I :: p, .lit s :: S, S', h, Y, Y', hy => by
    simp only [exS] at h
    split at h
    · rename_i hn
      obtain ⟨s1, e1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨f, hf, ht⟩ := exS_cost hk p h hy
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.1
      refine ⟨_, .ink I hn.2 n hf, ?_⟩
      rw [splitPre_sound _ _ _ e1]
      show Trips _ (app (U (n + 1) ++ I ++ s1) (den k S Y)) _
      rw [← app_app, ← app_app, app_U]; exact Trips.ink hn.2 n ht
    · cases h
  | .re r :: p, S, S', h, Y, Y', hy => by
    obtain ⟨S1, e1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f, hf, ht⟩ := exS_cost hk p h hy
    exact ⟨f, hf, by rw [re_sound r e1 hk Y]; exact ht⟩

end H60438
