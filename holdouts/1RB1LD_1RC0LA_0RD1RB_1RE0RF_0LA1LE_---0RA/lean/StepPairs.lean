import Machine
import TM.Sync

/-!
# Six open machines in three pairs that run in step

Table W is the table of `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF`, table H is this machine's.  Six open holdouts are
these two tables with the states renamed, each table started in three states.  This file proves that the starts go in
pairs: the two runs of a pair come again and again to a *near-equal position*, where the tapes are the same except for
one extra cell next to the head of table H.  There are 11 such positions (45 with the nearest two cells on each
side), and from each of them the two tables reach the next one within a few steps, whatever stands farther away,
unless the cells near the head show one of three *events* (`events`):

* event 0: both are in C, H on `0 0 1` (W without the first 0): table W halts within two steps (table H need not);
* event 1: the same with H on `0 1 0`: table H halts within three steps (table W need not);
* event 2: the same with H on `0 1 1 1`: from there they can part.

So (`in_step`, for each pair) either neither machine halts, or the two runs are in step until one of the events comes
up.  This does not say that the two machines of a pair halt together.  The events can be seen on H alone
(`neither_halts`): if every 0 that C reads in H's run is followed by `0 0` or by `1 1 0`, neither machine halts.

Written by `py/steppairs.py`; the certificate is `certs`, checked by `decide`.
-/

namespace StepPairs

open TM TM.Sync H164391

/-- The table of 1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF, on this machine's state names. -/
def transW : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .C)
  | .B, false => some (true, .R, .C)
  | .B, true => some (true, .R, .A)
  | .C, false => some (true, .R, .D)
  | .C, true => some (false, .R, .F)
  | .D, false => some (false, .L, .E)
  | .D, true => none
  | .E, false => some (true, .L, .A)
  | .E, true => some (true, .L, .E)
  | .F, false => some (false, .R, .A)
  | .F, true => some (false, .R, .F)

/-- This machine's table. -/
abbrev transH := H164391.trans

/-- A window of table W and a window of table H, to be put on the same rest of the tape. -/
structure Pos where
  w : Win St
  h : Win St

/-- The two configurations of a position on a common rest of the tape. -/
def Pos.On (P : Pos) (c d : Cfg St) : Prop := ∃ L R, c = emb P.w L R ∧ d = emb P.h L R

/-- The three events. -/
def events : List Pos := [
  ⟨⟨[], [false, true], .C⟩, ⟨[], [false, false, true], .C⟩⟩,
  ⟨⟨[], [true, false], .C⟩, ⟨[], [false, true, false], .C⟩⟩,
  ⟨⟨[], [true, true, true], .C⟩, ⟨[], [false, true, true, true], .C⟩⟩]

/-- The near-equal positions, with two more cells on each side. -/
def positions : List Pos := [
  ⟨⟨[false, false], [true, false], .E⟩, ⟨[false, false, false], [true, false], .A⟩⟩,
  ⟨⟨[false, false], [false, true], .A⟩, ⟨[false, false], [false, false, true], .A⟩⟩,
  ⟨⟨[false, true], [false, true], .F⟩, ⟨[false, true], [true, false, true], .F⟩⟩,
  ⟨⟨[false, false], [false, true], .E⟩, ⟨[false, false, false], [false, true], .D⟩⟩,
  ⟨⟨[false, true], [false, true], .E⟩, ⟨[false, false, true], [false, true], .D⟩⟩,
  ⟨⟨[true, false], [true, false], .B⟩, ⟨[true, false], [false, true, false], .B⟩⟩,
  ⟨⟨[true, false], [true, true], .B⟩, ⟨[true, false], [false, true, true], .B⟩⟩,
  ⟨⟨[false, false], [true, false], .A⟩, ⟨[false, false], [false, true, false], .A⟩⟩,
  ⟨⟨[false, false], [true, true], .A⟩, ⟨[false, false], [false, true, true], .A⟩⟩,
  ⟨⟨[false, false], [false, true], .A⟩, ⟨[false, false, false], [false, true], .E⟩⟩,
  ⟨⟨[false, true], [false, true], .A⟩, ⟨[false, false, true], [false, true], .E⟩⟩,
  ⟨⟨[true, false], [false, true], .A⟩, ⟨[false, true, false], [false, true], .E⟩⟩,
  ⟨⟨[true, true], [false, true], .A⟩, ⟨[false, true, true], [false, true], .E⟩⟩,
  ⟨⟨[true, true], [false, false], .A⟩, ⟨[true, true], [true, false, false], .C⟩⟩,
  ⟨⟨[true, true], [false, true], .A⟩, ⟨[true, true], [true, false, true], .C⟩⟩,
  ⟨⟨[true, true], [true, false], .A⟩, ⟨[true, true], [true, true, false], .C⟩⟩,
  ⟨⟨[true, true], [true, true], .A⟩, ⟨[true, true], [true, true, true], .C⟩⟩,
  ⟨⟨[false, true], [true, false], .E⟩, ⟨[false, false, true], [true, false], .A⟩⟩,
  ⟨⟨[true, true], [true, false], .B⟩, ⟨[true, true], [false, true, false], .B⟩⟩,
  ⟨⟨[true, true], [true, true], .B⟩, ⟨[true, true], [false, true, true], .B⟩⟩,
  ⟨⟨[true, true], [false, false], .B⟩, ⟨[true, true], [false, false, false], .B⟩⟩,
  ⟨⟨[true, true], [false, true], .B⟩, ⟨[true, true], [false, false, true], .B⟩⟩,
  ⟨⟨[true, false], [true, false], .C⟩, ⟨[true, true, false], [true, false], .A⟩⟩,
  ⟨⟨[true, true], [true, false], .C⟩, ⟨[true, true, true], [true, false], .A⟩⟩,
  ⟨⟨[true, false], [false, true], .E⟩, ⟨[false, true, false], [false, true], .D⟩⟩,
  ⟨⟨[true, true], [false, true], .E⟩, ⟨[false, true, true], [false, true], .D⟩⟩,
  ⟨⟨[true, true], [false, false], .C⟩, ⟨[true, true], [false, false, false], .C⟩⟩,
  ⟨⟨[true, true], [false, true], .C⟩, ⟨[true, true], [false, false, true], .C⟩⟩,
  ⟨⟨[true, true], [true, false], .C⟩, ⟨[true, true], [false, true, false], .C⟩⟩,
  ⟨⟨[true, true], [true, true], .C⟩, ⟨[true, true], [false, true, true], .C⟩⟩,
  ⟨⟨[false, true], [false, false], .F⟩, ⟨[false, true], [true, false, false], .F⟩⟩,
  ⟨⟨[true, false], [true, false], .E⟩, ⟨[false, true, false], [true, false], .A⟩⟩,
  ⟨⟨[true, true], [true, false], .E⟩, ⟨[false, true, true], [true, false], .A⟩⟩,
  ⟨⟨[false, false], [true, false], .C⟩, ⟨[true, false, false], [true, false], .A⟩⟩,
  ⟨⟨[false, true], [true, false], .C⟩, ⟨[true, false, true], [true, false], .A⟩⟩,
  ⟨⟨[false, true], [true, false], .F⟩, ⟨[false, true], [true, true, false], .D⟩⟩,
  ⟨⟨[false, false], [false, false], .A⟩, ⟨[false, false], [false, false, false], .A⟩⟩,
  ⟨⟨[false, false], [true, true], .E⟩, ⟨[true, false, false], [true, true], .E⟩⟩,
  ⟨⟨[false, true], [true, true], .E⟩, ⟨[true, false, true], [true, true], .E⟩⟩,
  ⟨⟨[true, false], [true, true], .E⟩, ⟨[true, true, false], [true, true], .E⟩⟩,
  ⟨⟨[true, true], [true, true], .E⟩, ⟨[true, true, true], [true, true], .E⟩⟩,
  ⟨⟨[false, false], [false, false], .F⟩, ⟨[false, false], [true, false, false], .F⟩⟩,
  ⟨⟨[false, false], [false, true], .F⟩, ⟨[false, false], [true, false, true], .F⟩⟩,
  ⟨⟨[true, false], [false, false], .B⟩, ⟨[true, false], [false, false, false], .B⟩⟩,
  ⟨⟨[true, false], [false, true], .B⟩, ⟨[true, false], [false, false, true], .B⟩⟩]

/-- From a position: `go n m k` reaches position `k` after `n` steps of W and `m` of H, `event k` shows event `k`,
`left` and `right` look at one more cell (0 first, then 1). -/
inductive Cert where
  | go (n m k : Nat)
  | event (k : Nat)
  | left (a b : Cert)
  | right (a b : Cert)

def certs : List Cert := [
  .left (.go 1 1 3) (.go 1 1 4),
  .right (.go 1 1 5) (.go 1 1 6),
  .right (.go 1 1 7) (.go 1 1 8),
  .left (.go 1 3 9) (.go 1 3 10),
  .left (.go 1 3 11) (.go 1 3 12),
  .right (.go 1 1 13) (.go 1 1 14),
  .right (.go 1 1 15) (.go 1 1 16),
  .left (.go 3 2 0) (.go 3 2 17),
  .left (.go 3 2 0) (.go 3 2 17),
  .right (.go 1 2 5) (.go 1 2 6),
  .right (.go 1 2 5) (.go 1 2 6),
  .right (.go 1 2 18) (.go 1 2 19),
  .right (.go 1 2 18) (.go 1 2 19),
  .right (.go 1 1 20) (.go 1 1 21),
  .right (.go 1 1 18) (.go 1 1 19),
  .left (.go 1 2 22) (.go 1 2 23),
  .left (.go 1 2 22) (.go 1 2 23),
  .left (.go 1 1 24) (.go 1 1 25),
  .right (.go 1 1 13) (.go 1 1 14),
  .right (.go 1 1 15) (.go 1 1 16),
  .right (.go 1 1 26) (.go 1 1 27),
  .right (.go 1 1 28) (.go 1 1 29),
  .right (.go 1 2 30) (.go 1 2 2),
  .right (.go 1 2 30) (.go 1 2 2),
  .left (.left (.go 4 4 0) (.go 4 4 17)) (.left (.go 4 4 31) (.go 4 4 32)),
  .left (.left (.go 2 4 33) (.go 2 4 34)) (.left (.go 2 4 22) (.go 2 4 23)),
  .go 2 3 32,
  .event 0,
  .event 1,
  .right (.go 1 1 35) (.event 2),
  .right (.go 1 1 36) (.go 1 1 1),
  .left (.go 1 3 37) (.go 1 3 38),
  .left (.go 1 3 39) (.go 1 3 40),
  .right (.go 1 2 41) (.go 1 2 42),
  .right (.go 1 2 41) (.go 1 2 42),
  .right (.go 1 1 41) (.go 1 1 42),
  .right (.go 1 1 43) (.go 1 1 44),
  .left (.left (.go 2 2 9) (.go 2 2 10)) (.left (.go 2 2 11) (.go 2 2 12)),
  .left (.left (.left (.go 5 3 0) (.go 5 3 17)) (.left (.go 5 3 31) (.go 5 3 32))) (.left (.left (.go 3 3 33) (.go 3 3 34)) (.left (.go 3 3 22) (.go 3 3 23))),
  .left (.go 1 1 37) (.go 1 1 38),
  .left (.go 1 1 39) (.go 1 1 40),
  .right (.go 1 1 36) (.go 1 1 1),
  .right (.go 1 1 7) (.go 1 1 8),
  .right (.go 1 1 26) (.go 1 1 27),
  .right (.go 1 1 28) (.go 1 1 29)]

/-- The windows `a` and `b` are position `P` with the same cells beyond it. -/
def fits (P : Pos) (a b : Win St) : Bool :=
  a.st == P.w.st && b.st == P.h.st &&
  a.l == P.w.l ++ a.l.drop P.w.l.length && b.l == P.h.l ++ a.l.drop P.w.l.length &&
  a.r == P.w.r ++ a.r.drop P.w.r.length && b.r == P.h.r ++ a.r.drop P.w.r.length

/-- `n` steps of W from `a` and `m` steps of H from `b` lead to position `P`. -/
def leads (P : Pos) (n m : Nat) (a b : Win St) : Bool :=
  match wrun transW n a, wrun transH m b with
  | .ok a', .ok b' => fits P a' b'
  | _, _ => false

def ext (w : Win St) (l r : List Bool) : Win St := ⟨w.l ++ l, w.r ++ r, w.st⟩

/-- In the first `m` steps of H from `b`, the start left out, C reads no 0. -/
def quiet (m : Nat) (b : Win St) : Bool :=
  (List.range m).all fun i => i == 0 || match wrun transH i b with
    | .ok x => x.st != .C || x.r.head? == some true
    | _ => false

def Quiet (m : Nat) (d : Cfg St) : Prop :=
  ∀ i x, 0 < i → i < m → steps transH i d = some x → x.st = .C → x.r 0 = true

theorem quiet_on {m : Nat} {b : Win St} (h : quiet m b = true) (L R : Tape) : Quiet m (emb b L R) := by
  intro i x hi hm hx hC
  have h1 := (List.all_eq_true.1 h) i (List.mem_range.2 hm)
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  have h2 := h1.resolve_left (by omega)
  split at h2
  · next y hy =>
    rw [wrun_ok transH i hy L R] at hx
    cases hx
    obtain ⟨l, r, q⟩ := y
    cases r with
    | nil => simp_all [emb]
    | cons a r => simp_all [emb, app, cons]
  · cases h2

def chk (P : Pos) : Cert → List Bool → List Bool → Bool
  | .go n m k, l, r => 0 < n && 0 < m && m ≤ 3 * n && m ≤ 4 && quiet m (ext P.h l r) &&
      (positions[k]?).any (fun Q => leads Q n m (ext P.w l r) (ext P.h l r))
  | .event k, l, r => (events[k]?).any (fun E => fits E (ext P.w l r) (ext P.h l r))
  | .left a b, l, r => chk P a (l ++ [false]) r && chk P b (l ++ [true]) r
  | .right a b, l, r => chk P a l (r ++ [false]) && chk P b l (r ++ [true])

/-- Both configurations are at a near-equal position. -/
def Rel (c d : Cfg St) : Prop := ∃ P ∈ positions, P.On c d

/-- Both runs have come to one of the three events. -/
def Event (c d : Option (Cfg St)) : Prop := ∃ E ∈ events, ∃ L R, c = some (emb E.w L R) ∧ d = some (emb E.h L R)

theorem app_append (a b : List Bool) (t : Tape) : app (a ++ b) t = app a (app b t) := (app_app a b t).symm

theorem fits_on {P : Pos} {a b : Win St} (h : fits P a b = true) (L R : Tape) : P.On (emb a L R) (emb b L R) := by
  simp only [fits, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨app (a.l.drop P.w.l.length) L, app (a.r.drop P.w.r.length) R, ?_, ?_⟩
  · simp only [emb, ← app_append, ← h3, ← h5, h1]
  · simp only [emb, ← app_append, ← h4, ← h6, h2]

theorem leads_on {P : Pos} {n m : Nat} {a b : Win St} (h : leads P n m a b = true) (L R : Tape) :
    ∃ c d, steps transW n (emb a L R) = some c ∧ steps transH m (emb b L R) = some d ∧ P.On c d := by
  unfold leads at h
  split at h
  · rename_i a' b' ha hb
    exact ⟨_, _, wrun_ok transW n ha L R, wrun_ok transH m hb L R, fits_on h L R⟩
  · cases h

/-- What the certificate gives at a pair of configurations. -/
def Next (c d : Cfg St) : Prop :=
  (∃ n m c' d', 0 < n ∧ 0 < m ∧ m ≤ 3 * n ∧ steps transW n c = some c' ∧ steps transH m d = some d' ∧ Rel c' d' ∧
    m ≤ 4 ∧ Quiet m d) ∨
    Event (some c) (some d)

theorem snoc_cell (w : List Bool) (t : Tape) : app w t = app (w ++ [t 0]) (tail t) := by
  rw [app_append]; simp [app, CTL.cons_head_tail]

theorem chk_sound (P : Pos) : ∀ (c : Cert) (l r : List Bool), chk P c l r = true → ∀ L R : Tape,
    Next (emb (ext P.w l r) L R) (emb (ext P.h l r) L R)
  | .go n m k, l, r, h, L, R => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hn, hm⟩, h3⟩, h5⟩, h6⟩, Q, hQ, h⟩ := h
    obtain ⟨c, d, h1, h2, h4⟩ := leads_on h L R
    exact Or.inl ⟨n, m, c, d, hn, hm, h3, h1, h2, ⟨Q, List.mem_of_getElem? hQ, h4⟩, h5, quiet_on h6 L R⟩
  | .event k, l, r, h, L, R => by
    simp only [chk, Option.any_eq_true] at h
    obtain ⟨E, hE, h⟩ := h
    obtain ⟨L', R', h1, h2⟩ := fits_on h L R
    exact Or.inr ⟨E, List.mem_of_getElem? hE, L', R', by rw [h1], by rw [h2]⟩
  | .left a b, l, r, h, L, R => by
    simp only [chk, Bool.and_eq_true] at h
    have key : Next (emb (ext P.w (l ++ [L 0]) r) (tail L) R) (emb (ext P.h (l ++ [L 0]) r) (tail L) R) := by
      cases L 0
      · exact chk_sound P a _ _ h.1 _ _
      · exact chk_sound P b _ _ h.2 _ _
    simpa only [emb, ext, ← List.append_assoc, ← snoc_cell] using key
  | .right a b, l, r, h, L, R => by
    simp only [chk, Bool.and_eq_true] at h
    have key : Next (emb (ext P.w l (r ++ [R 0])) L (tail R)) (emb (ext P.h l (r ++ [R 0])) L (tail R)) := by
      cases R 0
      · exact chk_sound P a _ _ h.1 _ _
      · exact chk_sound P b _ _ h.2 _ _
    simpa only [emb, ext, ← List.append_assoc, ← snoc_cell] using key

theorem checked : (positions.length == certs.length &&
    (certs.zip positions).all (fun e => chk e.2 e.1 [] [])) = true := by decide

theorem rel_next {c d : Cfg St} (h : Rel c d) : Next c d := by
  obtain ⟨P, hP, L, R, rfl, rfl⟩ := h
  have hc := checked
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨t, ht⟩ := exists_zip certs positions hc.1.symm P hP
  simpa [ext] using chk_sound P t [] [] (hc.2 _ ht) L R

/-- After `n` steps of table W from blank tape in state `p` and `m` steps of table H in state `q`, the two are at a
near-equal position. -/
def Start (p q : St) (n m : Nat) : Prop :=
  ∃ c d, steps transW n (blankCfg p) = some c ∧ steps transH m (blankCfg q) = some d ∧ Rel c d

theorem app_blank : ∀ k : Nat, app (List.replicate k false) blank = blank
  | 0 => rfl
  | k + 1 => by
    show cons false (app (List.replicate k false) blank) = blank
    rw [app_blank k]; funext i; cases i <;> rfl

theorem blank_window (q : St) (a b : Nat) :
    emb ⟨List.replicate a false, List.replicate b false, q⟩ blank blank = blankCfg q := by
  simp [emb, app_blank, blankCfg]

theorem start_of {p q : St} {n m a b a' b' : Nat} (k : Nat)
    (h : (positions[k]?).any (fun P => leads P n m ⟨List.replicate a false, List.replicate b false, p⟩
      ⟨List.replicate a' false, List.replicate b' false, q⟩) = true) : Start p q n m := by
  simp only [Option.any_eq_true] at h
  obtain ⟨P, hP, h⟩ := h
  obtain ⟨c, d, h1, h2, h3⟩ := leads_on h blank blank
  rw [blank_window] at h1 h2
  exact ⟨c, d, h1, h2, P, List.mem_of_getElem? hP, h3⟩

/-- In step for ever, or up to an event. -/
theorem far {p q : St} {n m : Nat} (h : Start p q n m) (N : Nat) :
    (∃ n m, N ≤ n ∧ N ≤ m ∧ Start p q n m) ∨
      ∃ n m, Event (steps transW n (blankCfg p)) (steps transH m (blankCfg q)) := by
  induction N with
  | zero => exact Or.inl ⟨n, m, Nat.zero_le _, Nat.zero_le _, h⟩
  | succ N ih =>
    rcases ih with ⟨n, m, hn, hm, c, d, h1, h2, h3⟩ | h
    · rcases rel_next h3 with ⟨n', m', c', d', hn', hm', _, h4, h5, h6, _⟩ | he
      · exact Or.inl ⟨n + n', m + m', by omega, by omega, c', d', steps_seq transW h1 h4, steps_seq transH h2 h5, h6⟩
      · exact Or.inr ⟨n, m, by rw [h1, h2]; exact he⟩
    · exact Or.inr h

/-- Two runs that come to a near-equal position never halt, unless they come to one of the three events. -/
theorem together {p q : St} {n m : Nat} (h : Start p q n m) :
    (¬ Halts transW (blankCfg p) ∧ ¬ Halts transH (blankCfg q)) ∨
      ∃ n m, Event (steps transW n (blankCfg p)) (steps transH m (blankCfg q)) := by
  by_cases he : ∃ n m, Event (steps transW n (blankCfg p)) (steps transH m (blankCfg q))
  · exact Or.inr he
  · refine Or.inl ⟨?_, ?_⟩
    · rintro ⟨N, c, h1, h2⟩
      rcases far h (N + 1) with ⟨n', m', hn, _, c', d', h3, _, _⟩ | h'
      · have := (halt_after transW h3 h1 h2).1
        omega
      · exact he h'
    · rintro ⟨N, c, h1, h2⟩
      rcases far h (N + 1) with ⟨n', m', _, hm, c', d', _, h3, _⟩ | h'
      · have := (halt_after transH h3 h1 h2).1
        omega
      · exact he h'

/-- At event 0 table W halts. -/
theorem event0_halts (L R : Tape) : ∀ E, events[0]? = some E → Halts transW (emb E.w L R) := by
  intro E hE
  simp only [events, List.getElem?_cons_zero, Option.some.injEq] at hE
  subst hE
  exact wrun_halt transW 2 (by rfl) L R

/-- At event 1 table H halts. -/
theorem event1_halts (L R : Tape) : ∀ E, events[1]? = some E → Halts transH (emb E.h L R) := by
  intro E hE
  simp only [events, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hE
  subst hE
  exact wrun_halt transH 3 (by rfl) L R

/-- Every 0 that state C reads in this run of table H is the start of `0 0 0` or of `0 1 1 0`. -/
def Calm (q : St) : Prop := ∀ n c, steps transH n (blankCfg q) = some c → c.st = .C → c.r 0 = false →
  (c.r 1 = false ∧ c.r 2 = false) ∨ (c.r 1 = true ∧ c.r 2 = true ∧ c.r 3 = false)

/-- At an event C reads a 0 of table H's tape that starts neither `0 0 0` nor `0 1 1 0`. -/
theorem no_event {q : St} (h : Calm q) (x : Option (Cfg St)) (m : Nat) : ¬ Event x (steps transH m (blankCfg q)) := by
  rintro ⟨E, hE, L, R, -, h2⟩
  simp only [events, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl <;> have := h _ _ h2 rfl rfl <;> simp [emb, app, cons] at this

/-! ## 1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF and 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA -/

namespace PairI

/-- The table of 1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF. -/
def transX : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .C)
  | .B, false => some (true, .R, .C)
  | .B, true => some (true, .R, .A)
  | .C, false => some (true, .R, .D)
  | .C, true => some (false, .R, .F)
  | .D, false => some (false, .L, .E)
  | .D, true => none
  | .E, false => some (true, .L, .A)
  | .E, true => some (true, .L, .E)
  | .F, false => some (false, .R, .A)
  | .F, true => some (false, .R, .F)

/-- The table of 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA. -/
def transY : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .L, .D)
  | .B, false => some (true, .R, .C)
  | .B, true => some (false, .L, .A)
  | .C, false => some (false, .R, .D)
  | .C, true => some (true, .R, .B)
  | .D, false => some (true, .R, .E)
  | .D, true => some (false, .R, .F)
  | .E, false => some (false, .L, .A)
  | .E, true => some (true, .L, .E)
  | .F, false => none
  | .F, true => some (false, .R, .A)

/-- The states of the table W as states of the first machine. -/
def ρX : St → St
  | .A => .A | .B => .B | .C => .C | .D => .D | .E => .E | .F => .F

/-- The states of the table H as states of the second machine. -/
def ρY : St → St
  | .A => .A | .B => .B | .C => .C | .D => .D | .E => .E | .F => .F

theorem renX (q : St) (b : Bool) : transX (ρX q) b = (transW q b).map (fun t => (t.1, t.2.1, ρX t.2.2)) := by
  cases q <;> cases b <;> rfl

theorem renY (q : St) (b : Bool) : transY (ρY q) b = (transH q b).map (fun t => (t.1, t.2.1, ρY t.2.2)) := by
  cases q <;> cases b <;> rfl

/-- After 21 and 26 steps from blank tape the two tables are in position 0 of the list. -/
theorem start : Start .A .A 21 26 :=
  start_of (a := 12) (b := 12) (a' := 12) (b' := 13) 0 (by decide)

/-- **Either neither machine halts from blank tape, or their runs, in step until then, come to one of the three
events.** -/
theorem in_step : (¬ Halts transX (blankCfg .A) ∧ ¬ Halts transY (blankCfg .A)) ∨
    ∃ n m, Event (steps transW n (blankCfg .A)) (steps transH m (blankCfg .A)) := by
  have hX := halts_of_map transW transX (renameCfg ρX) (step_renameCfg transW transX ρX renX) (blankCfg .A)
  have hY := halts_of_map transH transY (renameCfg ρY) (step_renameCfg transH transY ρY renY) (blankCfg .A)
  rcases together start with h | h
  · exact Or.inl ⟨fun hx => h.1 (hX.2 hx), fun hy => h.2 (hY.2 hy)⟩
  · exact Or.inr h

/-- If either machine halts from blank tape, one of the three events comes first. -/
theorem event_of_halt (h : Halts transX (blankCfg .A) ∨ Halts transY (blankCfg .A)) :
    ∃ n m, Event (steps transW n (blankCfg .A)) (steps transH m (blankCfg .A)) := by
  rcases in_step with ⟨h1, h2⟩ | h'
  · exact (h.elim h1 h2).elim
  · exact h'

/-- **If every 0 that C reads in the run of table H starts `0 0 0` or `0 1 1 0`, neither machine halts.** -/
theorem neither_halts (h : Calm .A) : ¬ Halts transX (blankCfg .A) ∧ ¬ Halts transY (blankCfg .A) := by
  rcases in_step with h' | ⟨n, m, h'⟩
  · exact h'
  · exact (no_event h _ m h').elim

end PairI

#print axioms PairI.in_step
#print axioms PairI.neither_halts

/-! ## 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF and 1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE -/

namespace PairJ

/-- The table of 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF. -/
def transX : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .R, .E)
  | .B, false => some (true, .R, .C)
  | .B, true => some (false, .R, .F)
  | .C, false => some (false, .L, .D)
  | .C, true => none
  | .D, false => some (true, .L, .E)
  | .D, true => some (true, .L, .D)
  | .E, false => some (true, .R, .A)
  | .E, true => some (false, .L, .B)
  | .F, false => some (false, .R, .E)
  | .F, true => some (false, .R, .F)

/-- The table of 1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE. -/
def transY : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .E)
  | .B, false => some (false, .R, .C)
  | .B, true => some (true, .R, .A)
  | .C, false => some (true, .R, .D)
  | .C, true => some (false, .R, .F)
  | .D, false => some (false, .L, .E)
  | .D, true => some (true, .L, .D)
  | .E, false => some (true, .R, .A)
  | .E, true => some (true, .L, .C)
  | .F, false => none
  | .F, true => some (false, .R, .E)

/-- The states of the table W as states of the first machine. -/
def ρX : St → St
  | .A => .E | .B => .A | .C => .B | .D => .C | .E => .D | .F => .F

/-- The states of the table H as states of the second machine. -/
def ρY : St → St
  | .A => .E | .B => .A | .C => .B | .D => .C | .E => .D | .F => .F

theorem renX (q : St) (b : Bool) : transX (ρX q) b = (transW q b).map (fun t => (t.1, t.2.1, ρX t.2.2)) := by
  cases q <;> cases b <;> rfl

theorem renY (q : St) (b : Bool) : transY (ρY q) b = (transH q b).map (fun t => (t.1, t.2.1, ρY t.2.2)) := by
  cases q <;> cases b <;> rfl

/-- After 21 and 29 steps from blank tape the two tables are in position 1 of the list. -/
theorem start : Start .B .B 21 29 :=
  start_of (a := 12) (b := 12) (a' := 12) (b' := 13) 1 (by decide)

/-- **Either neither machine halts from blank tape, or their runs, in step until then, come to one of the three
events.** -/
theorem in_step : (¬ Halts transX (blankCfg .A) ∧ ¬ Halts transY (blankCfg .A)) ∨
    ∃ n m, Event (steps transW n (blankCfg .B)) (steps transH m (blankCfg .B)) := by
  have hX := halts_of_map transW transX (renameCfg ρX) (step_renameCfg transW transX ρX renX) (blankCfg .B)
  have hY := halts_of_map transH transY (renameCfg ρY) (step_renameCfg transH transY ρY renY) (blankCfg .B)
  rcases together start with h | h
  · exact Or.inl ⟨fun hx => h.1 (hX.2 hx), fun hy => h.2 (hY.2 hy)⟩
  · exact Or.inr h

/-- If either machine halts from blank tape, one of the three events comes first. -/
theorem event_of_halt (h : Halts transX (blankCfg .A) ∨ Halts transY (blankCfg .A)) :
    ∃ n m, Event (steps transW n (blankCfg .B)) (steps transH m (blankCfg .B)) := by
  rcases in_step with ⟨h1, h2⟩ | h'
  · exact (h.elim h1 h2).elim
  · exact h'

/-- **If every 0 that C reads in the run of table H starts `0 0 0` or `0 1 1 0`, neither machine halts.** -/
theorem neither_halts (h : Calm .B) : ¬ Halts transX (blankCfg .A) ∧ ¬ Halts transY (blankCfg .A) := by
  rcases in_step with h' | ⟨n, m, h'⟩
  · exact h'
  · exact (no_event h _ m h').elim

end PairJ

#print axioms PairJ.in_step
#print axioms PairJ.neither_halts

/-! ## 1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF and 1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC -/

namespace PairK

/-- The table of 1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF. -/
def transX : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .R, .F)
  | .B, false => some (false, .L, .C)
  | .B, true => none
  | .C, false => some (true, .L, .D)
  | .C, true => some (true, .L, .C)
  | .D, false => some (true, .R, .E)
  | .D, true => some (false, .L, .A)
  | .E, false => some (true, .R, .A)
  | .E, true => some (true, .R, .D)
  | .F, false => some (false, .R, .D)
  | .F, true => some (false, .R, .F)

/-- The table of 1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC. -/
def transY : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .R, .F)
  | .B, false => some (false, .L, .C)
  | .B, true => some (true, .L, .B)
  | .C, false => some (true, .R, .D)
  | .C, true => some (true, .L, .A)
  | .D, false => some (true, .R, .E)
  | .D, true => some (false, .L, .C)
  | .E, false => some (false, .R, .A)
  | .E, true => some (true, .R, .D)
  | .F, false => none
  | .F, true => some (false, .R, .C)

/-- The states of the table W as states of the first machine. -/
def ρX : St → St
  | .A => .D | .B => .E | .C => .A | .D => .B | .E => .C | .F => .F

/-- The states of the table H as states of the second machine. -/
def ρY : St → St
  | .A => .C | .B => .D | .C => .E | .D => .A | .E => .B | .F => .F

theorem renX (q : St) (b : Bool) : transX (ρX q) b = (transW q b).map (fun t => (t.1, t.2.1, ρX t.2.2)) := by
  cases q <;> cases b <;> rfl

theorem renY (q : St) (b : Bool) : transY (ρY q) b = (transH q b).map (fun t => (t.1, t.2.1, ρY t.2.2)) := by
  cases q <;> cases b <;> rfl

/-- After 21 and 32 steps from blank tape the two tables are in position 2 of the list. -/
theorem start : Start .C .D 21 32 :=
  start_of (a := 12) (b := 12) (a' := 13) (b' := 12) 2 (by decide)

/-- **Either neither machine halts from blank tape, or their runs, in step until then, come to one of the three
events.** -/
theorem in_step : (¬ Halts transX (blankCfg .A) ∧ ¬ Halts transY (blankCfg .A)) ∨
    ∃ n m, Event (steps transW n (blankCfg .C)) (steps transH m (blankCfg .D)) := by
  have hX := halts_of_map transW transX (renameCfg ρX) (step_renameCfg transW transX ρX renX) (blankCfg .C)
  have hY := halts_of_map transH transY (renameCfg ρY) (step_renameCfg transH transY ρY renY) (blankCfg .D)
  rcases together start with h | h
  · exact Or.inl ⟨fun hx => h.1 (hX.2 hx), fun hy => h.2 (hY.2 hy)⟩
  · exact Or.inr h

/-- If either machine halts from blank tape, one of the three events comes first. -/
theorem event_of_halt (h : Halts transX (blankCfg .A) ∨ Halts transY (blankCfg .A)) :
    ∃ n m, Event (steps transW n (blankCfg .C)) (steps transH m (blankCfg .D)) := by
  rcases in_step with ⟨h1, h2⟩ | h'
  · exact (h.elim h1 h2).elim
  · exact h'

/-- **If every 0 that C reads in the run of table H starts `0 0 0` or `0 1 1 0`, neither machine halts.** -/
theorem neither_halts (h : Calm .D) : ¬ Halts transX (blankCfg .A) ∧ ¬ Halts transY (blankCfg .A) := by
  rcases in_step with h' | ⟨n, m, h'⟩
  · exact h'
  · exact (no_event h _ m h').elim

end PairK

#print axioms PairK.in_step
#print axioms PairK.neither_halts

end StepPairs
