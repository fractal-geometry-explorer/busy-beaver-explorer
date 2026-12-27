import Round
import Blank
import TM.RLE
import TM.Sync

/-! # A run of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC that jumps over whole rounds

The Lean counterpart of `c/round_sim.cpp`. The tape right of the head is kept in three parts: the cells that were
touched lately (`R`), a list `E` of entries `0 (001)^(2w+1)`, and the terminator with the counter. When the boundary
shape comes up, the theorem `round` is applied: the head is put back on the left side, two entries are added to `E`
and the counter loses one unit, without reading `E`. Otherwise the machine makes one step. `go_ok` says that the
number of steps kept with the configuration is exact, and `halts_iff_go` that the machine halts from the empty tape
(in any state) if and only if this run stops. -/

namespace H29687

open TM

/-- What stands right of the touched cells: entries and a counter `0 1 (001)^m`, or nothing. -/
inductive Far where
  | list (E : List Nat) (m : Nat)
  | none

def Far.den : Far → Tape
  | .list E m => entries E (cons false (cons true (rep m [false, false, true] blank)))
  | .none => blank

/-- The last entry of the list, if there is one, is at least `(001)^3`. -/
def Far.ok : Far → Prop
  | .list E _ => E = [] ∨ lastOk 0 E
  | .none => True

/-- What the list adds to the steps of a round. -/
def weight (E : List Nat) : Nat := 24 * E.sum + 10 * E.length

def Far.weighs : Far → Nat → Prop
  | .list E _, k => k = weight E
  | .none, _ => True

/-- A configuration, the number of steps made so far, and the weight of the list. -/
structure Rst where
  L : List Bool
  q : St
  b : Bool
  R : List Bool
  far : Far
  wt : Nat
  n : Nat
  ok : far.ok
  hw : far.weighs wt

def Rst.cfg (s : Rst) : Config := ⟨app s.L blank, cons s.b (app s.R s.far.den), s.q⟩

/-! ## Reading the cells -/

/-- Words `001` at the front. -/
def units : List Bool → Nat → Nat × List Bool
  | false :: false :: true :: r, k => units r (k + 1)
  | r, k => (k, r)

theorem units_spec : ∀ (r : List Bool) (k : Nat) (X : Tape),
    rep k [false, false, true] (app r X) = rep (units r k).1 [false, false, true] (app (units r k).2 X)
  | false :: false :: true :: r, k, X => by
    rw [units, ← units_spec r (k + 1) X, ← rep_app_comm]; rfl
  | [], _, _ => rfl
  | [true], _, _ => rfl
  | [false], _, _ => rfl
  | [true, _], _, _ => rfl
  | [false, true], _, _ => rfl
  | [false, false], _, _ => rfl
  | true :: _ :: _ :: _, _, _ => rfl
  | false :: true :: _ :: _, _, _ => rfl
  | false :: false :: false :: _, _, _ => rfl

theorem rep_even (u : Nat) (X : Tape) :
    rep (2 * u) [false, false, true] X = rep u [false, false, true, false, false, true] X := by
  induction u with
  | zero => rfl
  | succ u ih => rw [show 2 * (u + 1) = 2 * u + 1 + 1 by omega, rep_succ, rep_succ, ih]; rfl

theorem rep_odd (u : Nat) (X : Tape) : cons false (rep (2 * u + 1) [false, false, true] X) = ent u X := by
  rw [← rep_app_comm, rep_even]; rfl

/-- The touched cells as entries with odd runs; `f` is fuel. -/
def readE : Nat → List Bool → Option (List Nat)
  | _, [] => some []
  | f + 1, false :: r =>
    let p := units r 0
    if p.1 % 2 = 1 then (readE f p.2).map (p.1 / 2 :: ·) else none
  | _, _ => none

theorem readE_spec : ∀ (f : Nat) (r : List Bool) (E : List Nat) (X : Tape), readE f r = some E →
    app r X = entries E X
  | f, [], E, X, h => by
    cases f <;> (simp only [readE, Option.some.injEq] at h; subst h; rfl)
  | 0, false :: r, E, X, h => by simp [readE] at h
  | 0, true :: r, E, X, h => by simp [readE] at h
  | f + 1, true :: r, E, X, h => by simp [readE] at h
  | f + 1, false :: r, E, X, h => by
    simp only [readE] at h
    have hu := units_spec r 0 X
    generalize units r 0 = p at h hu
    obtain ⟨g, r2⟩ := p
    simp only at h hu
    split at h
    · next hg =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨E2, h2, rfl⟩ := h
      have ih := readE_spec f r2 E2 X h2
      rw [app_cons, ← rep_zero [false, false, true] (app r X), hu, ih]
      rw [show g = 2 * (g / 2) + 1 by omega, rep_odd]
      rw [show (2 * (g / 2) + 1) / 2 = g / 2 by omega]
      rfl
    · cases h

/-- The touched cells as entries followed by the terminator, the counter and blank cells. -/
def readAll : Nat → List Bool → Option (List Nat × Nat)
  | _, false :: true :: r =>
    let p := units r 0
    if p.2.all (· == false) then some ([], p.1) else none
  | f + 1, false :: r =>
    let p := units r 0
    if p.1 % 2 = 1 then (readAll f p.2).map (fun x => (p.1 / 2 :: x.1, x.2)) else none
  | _, _ => none

theorem app_zeros : ∀ (w : List Bool), (w.all (· == false)) = true → app w blank = blank
  | [], _ => rfl
  | b :: w, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [app_cons, app_zeros w h.2, h.1, cons_false_blank]

theorem readAll_spec (f : Nat) (r : List Bool) : ∀ (E : List Nat) (m : Nat), readAll f r = some (E, m) →
    app r blank = (Far.list E m).den := by
  induction f generalizing r with
  | zero =>
    intro E m h
    unfold readAll at h
    split at h
    · next r' =>
      have hu := units_spec r' 0 blank
      generalize units r' 0 = p at h hu
      obtain ⟨g, r2⟩ := p
      simp only at h hu
      split at h
      · next hz =>
        cases h
        simp only [app_cons, Far.den, entries]
        rw [← rep_zero [false, false, true] (app r' blank), hu, app_zeros r2 hz]
      · cases h
    · next _ _ _ heq => cases heq
    · cases h
  | succ f ih =>
    intro E m h
    unfold readAll at h
    split at h
    · next r' =>
      have hu := units_spec r' 0 blank
      generalize units r' 0 = p at h hu
      obtain ⟨g, r2⟩ := p
      simp only at h hu
      split at h
      · next hz =>
        cases h
        simp only [app_cons, Far.den, entries]
        rw [← rep_zero [false, false, true] (app r' blank), hu, app_zeros r2 hz]
      · cases h
    · next f' r' _ heq =>
      cases heq
      have hu := units_spec r' 0 blank
      generalize units r' 0 = p at h hu
      obtain ⟨g, r2⟩ := p
      simp only at h hu
      split at h
      · next hg =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨E2, m2⟩, h2, h3⟩ := h
        simp only [Prod.mk.injEq] at h3
        obtain ⟨rfl, rfl⟩ := h3
        have e := ih r2 E2 m2 h2
        rw [app_cons, ← rep_zero [false, false, true] (app r' blank), hu, e]
        rw [show g = 2 * (g / 2) + 1 by omega, rep_odd]
        rw [show (2 * (g / 2) + 1) / 2 = g / 2 by omega]
        rfl
      · cases h
    · cases h

/-! ## The jump -/

def lastOkB : Nat → List Nat → Bool
  | v, [] => decide (0 < v)
  | _, w :: E => lastOkB w E

theorem lastOkB_spec : ∀ (E : List Nat) (v : Nat), lastOkB v E = true → lastOk v E
  | [], v, h => show 0 < v from of_decide_eq_true h
  | w :: E, _, h => show lastOk w E from lastOkB_spec E w h

theorem lastOk_append : ∀ (A : List Nat) (B : List Nat) (v : Nat), B ≠ [] → lastOk 0 B → lastOk v (A ++ B)
  | [], _ :: _, _, _, h => h
  | [], [], _, hn, _ => absurd rfl hn
  | a :: A, B, _, hn, h => lastOk_append A B a hn h

theorem weight_append (A B : List Nat) : weight (A ++ B) = weight A + weight B := by
  simp only [weight, List.sum_append, List.length_append]; omega

theorem entries_append : ∀ (A B : List Nat) (X : Tape), entries (A ++ B) X = entries A (entries B X)
  | [], _, _ => rfl
  | a :: A, B, X => by
    show ent a (entries (A ++ B) X) = ent a (entries A (entries B X))
    rw [entries_append A B X]

/-- Read the list: the touched cells `r` after the two runs, then `far`. Returns the list and the counter when the
last entry is large enough (`v` is half of the second run) and the counter is not empty. -/
def readFar (r : List Bool) (v : Nat) (s : Rst) :
    Option { x : List Nat × Nat × Nat // app r s.far.den = (Far.list x.1 (x.2.1 + 1)).den ∧ lastOk v x.1 ∧ x.2.2 = weight x.1 } :=
  match hf : s.far with
  | .list [] (m + 1) =>
    match hr : readE r.length r with
    | some A =>
      if ho : lastOkB v A = true then
        some ⟨(A, m, weight A), readE_spec _ _ _ _ hr, lastOkB_spec _ _ ho, rfl⟩
      else none
    | none => none
  | .list (w :: E) (m + 1) =>
    match hr : readE r.length r with
    | some A => some ⟨(A ++ w :: E, m, weight A + s.wt), by
        simp only [Far.den, entries_append]; exact readE_spec _ _ _ _ hr, by
        have h := s.ok
        rw [hf] at h
        rcases h with h | h
        · cases h
        · exact lastOk_append A (w :: E) v (List.cons_ne_nil _ _) h, by
        have h := s.hw
        rw [hf] at h
        have h' : s.wt = weight (w :: E) := h
        simp only [weight_append]; rw [h']⟩
    | none => none
  | .list _ 0 => none
  | .none =>
    match hr : readAll r.length r with
    | some (E, m + 1) =>
      if ho : lastOkB v E = true then
        some ⟨(E, m, weight E), readAll_spec _ _ _ _ hr, lastOkB_spec _ _ ho, rfl⟩
      else none
    | _ => none

theorem lastOk_up : ∀ (E : List Nat) (u v : Nat), lastOk v E → lastOk 0 (u :: v :: E)
  | _, _, _, h => h

theorem app_tail_head (L : List Bool) : onLeft (app L blank) = fun Y q =>
    (⟨app L.tail blank, cons (L.headD false) Y, q⟩ : Config) := by
  funext Y q
  cases L <;> rfl

/-- The configuration after a round. -/
def land (s : Rst) (L : List Bool) (u v : Nat) (E : List Nat) (m wt : Nat) (hl : lastOk v E) (hw : wt = weight E) : Rst :=
  ⟨L.tail, .C, L.headD false, [], .list (u :: v :: E) m, wt + 24 * u + 24 * v + 20,
    s.n + (13 + 12 * u + 24 * v + wt), Or.inr (lastOk_up E u v hl), by
      show _ = weight _
      rw [hw]; simp only [weight, List.sum_cons, List.length_cons]; omega⟩

/-- The two runs of the boundary, read off the touched cells right of the head: their halves and the cells after. -/
def readRuns (r : List Bool) : Option (Nat × Nat × List Bool) :=
  match units r 0 with
  | (g1, true :: r2) =>
    match units r2 0 with
    | (g2, r3) => if g1 % 2 = 0 ∧ g2 % 2 = 0 then some (g1 / 2, g2 / 2, r3) else none
  | _ => none

theorem readRuns_spec {r r3 : List Bool} {u v : Nat} (h : readRuns r = some (u, v, r3)) (X : Tape) :
    app r X = rep u [false, false, true, false, false, true] (cons true
      (rep v [false, false, true, false, false, true] (app r3 X))) := by
  unfold readRuns at h
  have hu := units_spec r 0 X
  generalize units r 0 = p at h hu
  obtain ⟨g1, r1⟩ := p
  split at h
  · next g1' r2 heq =>
    cases heq
    have hu2 := units_spec r2 0 X
    generalize units r2 0 = p2 at h hu2
    obtain ⟨g2, r3'⟩ := p2
    simp only at h hu hu2
    split at h
    · next hg =>
      cases h
      rw [← rep_zero [false, false, true] (app r X), hu]
      simp only [app_cons]
      rw [← rep_zero [false, false, true] (app r2 X), hu2, ← rep_even, ← rep_even,
        show 2 * (g1 / 2) = g1 by omega, show 2 * (g2 / 2) = g2 by omega]
    · cases h
  · cases h

/-- The jump over one round. -/
def jumpR (s : Rst) : Option Rst :=
  match s.q, s.b, s.L, s.R with
  | .D, false, true :: true :: L, true :: r =>
    match readRuns r with
    | some (u, v, r3) =>
      match readFar r3 v s with
      | some x => some (land s L u v x.1.1 x.1.2.1 x.1.2.2 x.2.2.1 x.2.2.2)
      | none => none
    | none => none
  | _, _, _, _ => none

theorem jumpR_ok {s s' : Rst} (h : jumpR s = some s') :
    ∃ k, 0 < k ∧ s'.n = s.n + k ∧ steps k s.cfg = some s'.cfg := by
  unfold jumpR at h
  split at h
  · next L r hq hb hL hR =>
    split at h
    · next u v r3 hr3 =>
      split at h
      · next x _ =>
        obtain ⟨⟨E, m, wt⟩, hd, hl, hwt⟩ := x
        simp only at hd hl hwt h
        cases h
        refine ⟨13 + 12 * u + 24 * v + wt, by omega, rfl, ?_⟩
        have hr := round E u v (app L blank) (rep m [false, false, true] blank) hl
        rw [roundSteps_eq] at hr
        have es : s.cfg = bound u v (app L blank)
            (entries E (cons false (cons true (cons false (cons false (cons true (rep m [false, false, true] blank))))))) := by
          unfold Rst.cfg bound
          rw [hq, hb, hL, hR]
          simp only [app_cons]
          rw [readRuns_spec hr3, hd]
          rfl
        have en : 13 + 12 * u + 24 * v + wt = 13 + 12 * u + 24 * v + 24 * E.sum + 10 * E.length := by
          rw [hwt]; unfold weight; omega
        rw [es, en, hr, app_tail_head]
        rfl
      · cases h
    · cases h
  · cases h

/-! ## One step -/

/-- Take the next cells off `far`. -/
def Far.open : Far → List Bool × Far
  | .list [] m => (false :: true :: (List.replicate m [false, false, true]).flatten, .none)
  | .list (w :: E) m => (false :: (List.replicate (2 * w + 1) [false, false, true]).flatten, .list E m)
  | .none => ([false], .none)

theorem app_replicate (u : List Bool) (X : Tape) : ∀ m : Nat, app (List.replicate m u).flatten X = rep m u X
  | 0 => rfl
  | m + 1 => by
    rw [List.replicate_succ, List.flatten_cons, ← app_app, app_replicate u X m]; rfl

theorem Far.open_den (f : Far) : app f.open.1 f.open.2.den = f.den := by
  match f with
  | .list [] m => simp only [Far.open, app_cons, app_replicate]; rfl
  | .list (w :: E) m =>
    simp only [Far.open, app_cons, app_replicate]
    rw [rep_odd]; rfl
  | .none => exact cons_false_blank

theorem Far.open_ne (f : Far) : f.open.1 ≠ [] := by
  match f with
  | .list [] m => exact List.cons_ne_nil _ _
  | .list (w :: E) m => exact List.cons_ne_nil _ _
  | .none => exact List.cons_ne_nil _ _

theorem Far.open_ok (f : Far) (h : f.ok) : f.open.2.ok := by
  match f with
  | .list [] m => trivial
  | .list [w] m => exact Or.inl rfl
  | .list (w :: v :: E) m =>
    rcases h with h | h
    · cases h
    · exact Or.inr h
  | .none => trivial

/-- The weight after `open`. -/
def Far.openW : Far → Nat → Nat
  | .list (w :: _) _, k => k - 24 * w - 10
  | _, k => k

theorem Far.open_w (f : Far) (k : Nat) (h : f.weighs k) : f.open.2.weighs (f.openW k) := by
  match f with
  | .list [] m => trivial
  | .list (w :: E) m =>
    have h' : k = weight (w :: E) := h
    show k - 24 * w - 10 = weight E
    rw [h']; simp only [weight, List.sum_cons, List.length_cons]; omega
  | .none => trivial

/-- One step of the machine; `none` when it halts. -/
def stepR (s : Rst) : Option Rst :=
  match trans s.q s.b with
  | none => none
  | some (w, .L, q) => some ⟨s.L.tail, q, s.L.headD false, w :: s.R, s.far, s.wt, s.n + 1, s.ok, s.hw⟩
  | some (w, .R, q) =>
    match s.R with
    | c :: R => some ⟨w :: s.L, q, c, R, s.far, s.wt, s.n + 1, s.ok, s.hw⟩
    | [] => some ⟨w :: s.L, q, s.far.open.1.headD false, s.far.open.1.tail, s.far.open.2, s.far.openW s.wt, s.n + 1,
        Far.open_ok _ s.ok, Far.open_w _ _ s.hw⟩

theorem cons_headD_tail : ∀ (l : List Bool) (X : Tape), l ≠ [] → cons (l.headD false) (app l.tail X) = app l X
  | [], _, h => absurd rfl h
  | _ :: _, _, _ => rfl

theorem stepR_some {s s' : Rst} (h : stepR s = some s') : s'.n = s.n + 1 ∧ step s.cfg = some s'.cfg := by
  unfold stepR at h
  split at h
  · cases h
  · next w q ht =>
    cases h
    refine ⟨rfl, ?_⟩
    show TM.step trans s.cfg = _
    unfold TM.step
    have : trans s.cfg.st (s.cfg.r 0) = some (w, .L, q) := ht
    rw [this]
    cases hl : s.L <;> simp only [Rst.cfg, hl] <;> rfl
  · next w q ht =>
    have this : trans s.cfg.st (s.cfg.r 0) = some (w, .R, q) := ht
    split at h
    · next c R hR =>
      cases h
      refine ⟨rfl, ?_⟩
      show TM.step trans s.cfg = _
      unfold TM.step
      rw [this]
      simp only [Rst.cfg, hR]
      rfl
    · next hR =>
      cases h
      refine ⟨rfl, ?_⟩
      show TM.step trans s.cfg = _
      unfold TM.step
      rw [this]
      simp only [Rst.cfg, hR]
      rw [cons_headD_tail _ _ (Far.open_ne _), Far.open_den]
      rfl

theorem stepR_none {s : Rst} (h : stepR s = none) : step s.cfg = none := by
  unfold stepR at h
  split at h
  · next ht =>
    show TM.step trans s.cfg = none
    unfold TM.step
    have : trans s.cfg.st (s.cfg.r 0) = none := ht
    rw [this]
  · cases h
  · split at h <;> cases h

/-! ## The run -/

/-- One move: the jump if it applies, else one step. -/
def moveR (s : Rst) : Option Rst :=
  match jumpR s with
  | some t => some t
  | none => stepR s

theorem moveR_some {s s' : Rst} (h : moveR s = some s') :
    ∃ k, 0 < k ∧ s'.n = s.n + k ∧ steps k s.cfg = some s'.cfg := by
  unfold moveR at h
  split at h
  · next t hj => cases h; exact jumpR_ok hj
  · obtain ⟨h1, h2⟩ := stepR_some h
    exact ⟨1, Nat.one_pos, h1, by rw [show (1 : Nat) = 0 + 1 from rfl]; exact (steps_succ_of_step trans 0 h2)⟩

theorem moveR_none {s : Rst} (h : moveR s = none) : step s.cfg = none := by
  unfold moveR at h
  split at h
  · cases h
  · exact stepR_none h

/-- At most `f` moves, stopping early once `goal` steps are made; `none` if the machine halts. -/
def go (goal : Nat) : Nat → Rst → Option Rst
  | 0, s => some s
  | f + 1, s =>
    if goal ≤ s.n then some s
    else
      match moveR s with
      | some t => go goal f t
      | none => none

theorem go_ok (goal : Nat) : ∀ (f : Nat) (s s' : Rst), go goal f s = some s' →
    ∃ k, s'.n = s.n + k ∧ steps k s.cfg = some s'.cfg
  | 0, s, s', h => by cases h; exact ⟨0, rfl, rfl⟩
  | f + 1, s, s', h => by
    unfold go at h
    split at h
    · cases h; exact ⟨0, rfl, rfl⟩
    · split at h
      · next t ht =>
        obtain ⟨k1, _, n1, h1⟩ := moveR_some ht
        obtain ⟨k2, n2, h2⟩ := go_ok goal f t s' h
        exact ⟨k1 + k2, by omega, steps_seq trans h1 h2⟩
      · cases h

/-- The empty tape in state `q`. -/
def begin (q : St) : Rst := ⟨[], q, false, [], .none, 0, 0, trivial, trivial⟩

theorem begin_cfg (q : St) : (begin q).cfg = blankCfg q := by
  show (⟨blank, cons false blank, q⟩ : Config) = ⟨blank, blank, q⟩
  rw [cons_false_blank]

/-- The run without a goal; `true` when it stops. -/
def stops : Nat → Rst → Bool
  | 0, _ => false
  | f + 1, s =>
    match moveR s with
    | some t => stops f t
    | none => true

theorem stops_halts : ∀ (f : Nat) (s : Rst), stops f s = true → Halts trans s.cfg
  | 0, _, h => by cases h
  | f + 1, s, h => by
    unfold stops at h
    split at h
    · next t ht =>
      obtain ⟨k, _, _, hk⟩ := moveR_some ht
      obtain ⟨n, c, h1, h2⟩ := stops_halts f t h
      exact ⟨k + n, c, steps_seq trans hk h1, h2⟩
    · next hn => exact ⟨0, s.cfg, rfl, moveR_none hn⟩

theorem msteps_add (m k : Nat) (c : Config) : steps (m + k) c = (steps m c).bind (steps k) := Sync.steps_add trans m k c

theorem halts_stops : ∀ (T : Nat) (s : Rst) (c : Config), steps T s.cfg = some c → step c = none →
    ∃ f, stops f s = true := by
  intro T
  induction T using Nat.strongRecOn with
  | _ T ih =>
    intro s c hT hc
    cases hm : moveR s with
    | none => exact ⟨1, by simp [stops, hm]⟩
    | some t =>
      obtain ⟨k, hk, _, hs⟩ := moveR_some hm
      have hle : k ≤ T := by
        apply Nat.le_of_not_lt
        intro hlt
        have h1 : steps (T + 1) s.cfg = none := by
          rw [msteps_add T 1, hT]
          show steps 1 c = none
          unfold steps TM.steps
          rw [show TM.step trans c = none from hc]
        rw [show k = (T + 1) + (k - (T + 1)) by omega, msteps_add (T + 1), h1] at hs
        cases hs
      rw [show T = k + (T - k) by omega, msteps_add k, hs] at hT
      obtain ⟨f, hf⟩ := ih (T - k) (by omega) t c hT hc
      exact ⟨f + 1, by simp [stops, hm, hf]⟩

/-- **From the empty tape in state `q`, the machine halts if and only if the run with rounds jumped stops.** -/
theorem halts_iff_stops (q : St) : Halts trans (blankCfg q) ↔ ∃ f, stops f (begin q) = true := by
  rw [← begin_cfg]
  constructor
  · rintro ⟨T, c, h1, h2⟩; exact halts_stops T _ c h1 h2
  · rintro ⟨f, h⟩; exact stops_halts f _ h

/-- Does the run reach `goal` steps within `f` moves? -/
def reaches (goal f : Nat) (q : St) : Bool :=
  match go goal f (begin q) with
  | some s => decide (goal ≤ s.n)
  | none => false

/-- If it does, the machine makes `goal` steps from the empty tape without halting. -/
theorem reaches_spec {goal f : Nat} {q : St} (h : reaches goal f q = true) :
    ∃ c, steps goal (blankCfg q) = some c := by
  unfold reaches at h
  split at h
  · next s hs =>
    obtain ⟨k, hn, hk⟩ := go_ok goal f _ s hs
    have hle : goal ≤ s.n := of_decide_eq_true h
    have hz : (begin q).n = 0 := rfl
    rw [begin_cfg] at hk
    exact ReachGe.runs trans ⟨k, by omega, hk⟩
  · cases h

end H29687

#print axioms H29687.halts_iff_stops
#print axioms H29687.reaches_spec
