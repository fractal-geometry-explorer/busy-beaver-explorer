import TM.Meet

/-!
# A proved simulator for tapes made of long repeated words with irregular spots between them

This is `TM.Meet` for any repeated word in place of `0101...`.  The tape is a list of *spots* (short words) and *stretches*, a
word repeated many times.  What happens at a spot depends only on the spot, the side, the state and a few copies of the
words around it, so each *meeting* (`Mt`) is run once on single cells, checked (`Mt.chk`) and remembered.  It ends when the head
travels on over a stretch: from then on it crosses `P` copies of the word at a time, coming out in the same state with the same
cells `u` just behind it.

The numbers of copies are linear forms in two variables (`RS.Lin`), so a cycle of meetings can be run once for all lengths, and
then many cycles are done at once (`jump_more`), with the rest of the tape as an unknown frame.

A configuration is written in the direction of travel, as in `TM.Meet`: `beh` is what lies behind the head, `ahead` what lies
ahead, both from the head outwards.  Which meeting to prepare and which cycles to try is unproved code (`TM.SpanFind`).
-/

namespace TM
namespace Span

open RS (Lin flat app_flat)
open Meet (mach abs steps_abs abs_turn)

/-! ## The tape as stretches and spots -/

/-- A stretch and the spot after it: the word, the number of copies, the spot. -/
structure Gap where
  w : List Bool
  n : Lin
  sp : List Bool
  hw : UInt64  -- hashes of `w` and `sp`, for the finder
  h : UInt64
  deriving DecidableEq, Inhabited

abbrev Side := List Gap

/-- The tape of a side, with the tape `X` after the last spot. -/
def den (v : Nat × Nat) (X : Tape) : Side → Tape
  | [] => X
  | g :: t => rep (g.n.ev v) g.w (app g.sp (den v X t))

theorem den_append (v : Nat × Nat) (X : Tape) : ∀ (a b : Side), den v X (a ++ b) = den v (den v X b) a
  | [], _ => rfl
  | g :: a, b => by simp only [List.cons_append, den, den_append v X a b]

/-- The first `k` copies of the first stretch taken off. -/
def red (k : Nat) : Side → Side
  | [] => []
  | g :: t => { g with n := ⟨g.n.a - k, g.n.b, g.n.c⟩ } :: t

/-- Copies of a word, or blank cells beyond the last spot. -/
def ctx (w : List Bool) (k : Nat) (edge : Bool) : List Bool := if edge then List.replicate k false else flat k w

/-- The first stretch repeats `w` at least `k` times; or there is none, at a blank end (`edge`). -/
def room (w : List Bool) (k : Nat) (edge free : Bool) : Side → Bool
  | [] => edge && free
  | g :: _ => !edge && g.w == w && decide (k ≤ g.n.a)

theorem den_red {w : List Bool} {k : Nat} {edge free : Bool} {S : Side} (h : room w k edge free S = true) (v : Nat × Nat)
    {X : Tape} (hX : free = true → X = blank) : den v X S = app (ctx w k edge) (den v X (red k S)) := by
  cases S with
  | nil =>
    simp only [room, Bool.and_eq_true] at h
    simp only [ctx, h.1, ite_true, den, red, hX h.2]
    exact RS.blank_eq_app_false k
  | cons g t =>
    simp only [room, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [ctx, h1, Bool.false_eq_true, ite_false, den, red, app_flat, h2]
    rw [← rep_add]
    congr 1
    simp only [Lin.ev]; omega

/-- Spots, each with a stretch after it: the spot, the word of the stretch, the number of copies (and two hashes). -/
abbrev Items := List (List Bool × UInt64 × List Bool × UInt64 × Nat)

def icells : Items → List Bool
  | [] => []
  | (sp, _, w, _, k) :: t => sp ++ (flat k w ++ icells t)

/-- The word of the last stretch, `g` if there is none. -/
def endWord (g : List Bool) : Items → List Bool
  | [] => g
  | (_, _, w, _, _) :: t => endWord w t

/-- The length of the last stretch (`1` if there is no spot). -/
def endGap : Items → Nat
  | [] => 1
  | [(_, _, _, _, k)] => k
  | _ :: t => endGap t

/-- `k` copies of `g`, the items, and the cells `y`, in front of the side `S`, whose first stretch goes on. -/
def build (g : List Bool) (hg : UInt64) (k : Nat) (y : List Bool) : Items → Side → Side
  | [], [] => []
  | [], G :: t =>
    let n : Lin := ⟨G.n.a + k, G.n.b, G.n.c⟩
    match y with
    | [] => { G with n := n } :: t
    | _ => ⟨g, n, y ++ G.sp, hg, hash (y ++ G.sp)⟩ :: t
  | (sp, h, g', hg', k') :: its, S => ⟨g, Lin.k k, sp, hg, h⟩ :: build g' hg' k' y its S

/-- The side `S` fits after these cells: the last word goes over into the one of `S` when `y` stands between them. -/
def fits (g y : List Bool) (its : Items) : Side → Bool
  | [] => endGap its == 0 && y == []
  | G :: _ => y ++ G.w == endWord g its ++ y

theorem den_build (v : Nat × Nat) (X : Tape) (y : List Bool) : ∀ (its : Items) (g : List Bool) (hg : UInt64) (k : Nat) (S : Side),
    fits g y its S = true → den v X (build g hg k y its S) = rep k g (app (icells its) (app y (den v X S)))
  | [], g, hg, k, [], h => by simp [fits, endGap] at h
  | [], g, hg, k, G :: t, h => by
    simp only [fits, endWord, beq_iff_eq] at h
    have e : (Lin.mk (G.n.a + k) G.n.b G.n.c).ev v = k + G.n.ev v := by simp only [Lin.ev]; omega
    cases y with
    | nil =>
      simp only [List.nil_append, List.append_nil] at h
      simp only [build, den, icells, app, e, ← h, rep_add]
    | cons a y =>
      simp only [build, den, icells, app, e, rep_add, ← app_app]
      have h1 := rep_rotate (G.n.ev v) _ _ _ h (app G.sp (den v X t))
      simp only [app] at h1
      rw [h1]
  | [(sp, _, g', hg', k')], g, hg, k, [], h => by
    simp only [fits, endGap, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [build, den, icells, RS.Lin.ev_k, flat, List.replicate_zero, List.flatten_nil, List.append_nil, app]
  | (sp, _, g', hg', k') :: i :: its, g, hg, k, [], h => by
    have ih := den_build v X y (i :: its) g' hg' k' [] (by simpa only [fits, endGap] using h)
    show rep ((Lin.k k).ev v) g (app sp (den v X (build g' hg' k' y (i :: its) []))) = _
    rw [ih]
    simp only [icells, ← app_app, app_flat, RS.Lin.ev_k]
  | (sp, _, g', hg', k') :: its, g, hg, k, G :: t, h => by
    have ih := den_build v X y its g' hg' k' (G :: t) (by simpa only [fits, endWord] using h)
    show rep ((Lin.k k).ev v) g (app sp (den v X (build g' hg' k' y its (G :: t)))) = _
    rw [ih]
    simp only [icells, ← app_app, app_flat, RS.Lin.ev_k]

/-- `n` more copies in front of the first stretch. -/
def ext (n : Lin) : Side → Side
  | [] => []
  | g :: t => { g with n := n.add g.n } :: t

theorem build_head (g : List Bool) (hg : UInt64) (k : Nat) (y : List Bool) (its : Items) (S : Side) (h : fits g y its S = true) :
    ∃ G t, build g hg k y its S = G :: t ∧ G.w = g := by
  cases its with
  | nil =>
    cases S with
    | nil => simp [fits, endGap] at h
    | cons G t =>
      cases y with
      | nil => exact ⟨_, _, rfl, by simpa [fits, endWord] using h⟩
      | cons a y => exact ⟨_, _, rfl, rfl⟩
  | cons i its => obtain ⟨sp, h, g', hg', k'⟩ := i; exact ⟨_, _, rfl, rfl⟩

theorem den_ext (v : Nat × Nat) (X : Tape) (n : Lin) {g : Gap} (t : Side) :
    den v X (ext n (g :: t)) = rep (n.ev v) g.w (den v X (g :: t)) := by
  simp only [ext, den, RS.Lin.ev_add]
  rw [rep_add]

/-! ## Configurations -/

/-- The head at a spot (`pre` cells of it behind the head, `sp` ahead), travelling to the right (`d`) or to the left. -/
structure C (Q : Type) where
  d : Bool
  s : Q
  pre : List Bool
  sp : List Bool
  hp : UInt64  -- hashes of `pre` and `sp`, for the finder
  h : UInt64
  beh : Side
  ahead : Side
  deriving DecidableEq

variable {Q : Type}

/-- The configuration, with `L` and `R` beyond the outermost spots. -/
def C.den (v : Nat × Nat) (L R : Tape) (c : C Q) : Cfg Q :=
  abs c.d ⟨app c.pre (Span.den v (if c.d then L else R) c.beh), app c.sp (Span.den v (if c.d then R else L) c.ahead), c.s⟩

/-- `c'` is reached from `c` in `s` steps, for all values of the variables and all tapes beyond the outermost spots; only
blank ones where `eL`, `eR` say so. -/
def OK (δ : Q → Bool → Option (Bool × Dir × Q)) (eL eR : Bool) (c c' : C Q) (s : Lin) : Prop :=
  ∀ v L R, (eL = true → L = blank) → (eR = true → R = blank) → steps δ (s.ev v) (c.den v L R) = some (c'.den v L R)

theorem OK.trans {δ : Q → Bool → Option (Bool × Dir × Q)} {eL eR : Bool} {c₁ c₂ c₃ : C Q} {s t : Lin}
    (h₁ : OK δ eL eR c₁ c₂ s) (h₂ : OK δ eL eR c₂ c₃ t) : OK δ eL eR c₁ c₃ (s.add t) := fun v L R hL hR => by
  rw [RS.Lin.ev_add]; exact steps_seq δ (h₁ v L R hL hR) (h₂ v L R hL hR)

theorem OK.of_eq {δ : Q → Bool → Option (Bool × Dir × Q)} {eL eR : Bool} {c c' : C Q}
    (h : ∀ v L R, c.den v L R = c'.den v L R) : OK δ eL eR c c' (Lin.k 0) := fun v L R _ _ => by
  rw [RS.Lin.ev_k, steps_zero, h]

/-- The spot joined with the next one ahead. -/
def joinA (c : C Q) : Option (C Q) :=
  match c.ahead with
  | [] => none
  | g :: t =>
    if g.n.isK then
      let w := c.sp ++ (flat g.n.a g.w ++ g.sp)
      some { c with sp := w, h := hash w, ahead := t }
    else none

/-- The spot joined with the next one behind. -/
def joinB (c : C Q) : Option (C Q) :=
  match c.beh with
  | [] => none
  | g :: t =>
    if g.n.isK then
      let p := c.pre ++ (flat g.n.a g.w ++ g.sp)
      some { c with pre := p, hp := hash p, beh := t }
    else none

theorem joinA_den {c c' : C Q} (h : joinA c = some c') (v : Nat × Nat) (L R : Tape) : c.den v L R = c'.den v L R := by
  unfold joinA at h
  split at h
  · cases h
  · rename_i g t e
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h
      subst h
      simp only [C.den, e, Span.den, ← app_app, app_flat, RS.Lin.ev_of_isK v hk]
    · cases h

theorem joinB_den {c c' : C Q} (h : joinB c = some c') (v : Nat × Nat) (L R : Tape) : c.den v L R = c'.den v L R := by
  unfold joinB at h
  split at h
  · cases h
  · rename_i g t e
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h
      subst h
      simp only [C.den, e, Span.den, ← app_app, app_flat, RS.Lin.ev_of_isK v hk]
    · cases h

/-! ## Meetings -/

/-- What happens at a spot.  The first part is the question: direction, state, the spot, the words of the stretches behind
(`wb`) and ahead (`wa`) or that there are none (`eb`, `ea`).  The rest is the answer: `nb` copies behind and `na` ahead are used, and
after `st` steps the head goes on (`pass`), or it turns with one step more, in state `s'`.  Then it crosses `P` copies of the next
stretch in `stR` steps, with the cells `u` behind it before and after, leaving `j` copies of `g`.  Behind `u` the meeting leaves
`k0` copies of `g`, the spots `its` and the cells `y`. -/
structure Mt (Q : Type) where
  d : Bool
  s : Q
  pre : List Bool
  sp : List Bool
  wb : List Bool
  wa : List Bool
  eb : Bool
  ea : Bool
  nb : Nat
  na : Nat
  st : Nat
  pass : Bool
  s' : Q
  u : List Bool
  hu : UInt64
  P : Nat
  stR : Nat
  g : List Bool
  hg : UInt64
  j : Nat
  k0 : Nat
  its : Items
  y : List Bool

/-- The word of the stretch the head travels over after the meeting. -/
def Mt.w' (m : Mt Q) : List Bool := if m.pass then m.wa else m.wb

/-- The cells left behind, from the head outwards. -/
def Mt.out (m : Mt Q) : List Bool := m.u ++ (flat m.k0 m.g ++ (icells m.its ++ m.y))

/-- The cells left behind are the given ones; at a blank end up to blank cells. -/
def Mt.same (m : Mt Q) (x : List Bool) (edge : Bool) (keep : List Bool) : Bool :=
  let y := m.out
  if edge then x ++ List.replicate (y.length - x.length) false == y ++ List.replicate (x.length - y.length) false &&
    (endGap m.its == 0 && m.y == [])
  else x == y && m.y ++ keep == endWord m.g m.its ++ m.y

variable [DecidableEq Q]

def Mt.chk (δ : Q → Bool → Option (Bool × Dir × Q)) (m : Mt Q) : Bool :=
  (match bsteps (mach δ m.d) m.st (m.pre ++ ctx m.wb m.nb m.eb, m.sp ++ ctx m.wa m.na m.ea, m.s) with
  | some (l, r, s1) =>
    if m.pass then s1 == m.s' && !m.ea && r == [] && m.same l m.eb m.wb
    else !m.eb && l == [] && (match r with
      | [] => false
      | x :: r => match mach δ m.d s1 x with
        | some (b, .L, s2) => s2 == m.s' && m.same (b :: r) m.ea m.wa
        | _ => false)
  | none => false)
  && 0 < m.P && bsteps (mach δ (if m.pass then m.d else !m.d)) m.stR (m.u, flat m.P m.w', m.s') ==
    some (m.u ++ flat m.j m.g, [], m.s')

omit [DecidableEq Q] in
theorem same_app {m : Mt Q} {x : List Bool} {edge : Bool} {keep : List Bool} (h : m.same x edge keep = true) {X : Tape}
    (hX : edge = true → X = blank) : app x X = app m.out X := by
  unfold Mt.same at h
  cases edge with
  | false => simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1]
  | true =>
    simp only [ite_true, Bool.and_eq_true, beq_iff_eq] at h
    rw [hX rfl, ← RS.app_append_false_blank x, h.1, RS.app_append_false_blank]

omit [DecidableEq Q] in
theorem same_fits {m : Mt Q} {x w : List Bool} {edge free : Bool} {k : Nat} (h : m.same x edge w = true) {S : Side}
    (hS : room w k edge free S = true) : fits m.g m.y m.its (red k S) = true := by
  unfold Mt.same at h
  cases S with
  | nil =>
    simp only [room, Bool.and_eq_true] at hS
    simp only [hS.1, ite_true, Bool.and_eq_true] at h
    simp only [red, fits, Bool.and_eq_true]; exact h.2
  | cons g t =>
    simp only [room, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hS
    simp only [hS.1.1, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
    simp only [red, fits, hS.1.2]; exact h.2

omit [DecidableEq Q] in
theorem room_blank {w : List Bool} {k : Nat} {edge free : Bool} {S : Side} (h : room w k edge free S = true) (he : edge = true)
    (v : Nat × Nat) {X : Tape} (hX : free = true → X = blank) : den v X (red k S) = blank := by
  cases S with
  | nil => simp only [room, Bool.and_eq_true] at h; simp only [red, den]; exact hX h.2
  | cons g t => rw [he] at h; simp [room] at h

/-- The travel after a meeting over the first stretch of `dst`, leaving `keep` behind. -/
def travel (m : Mt Q) (d : Bool) (dst keep : Side) : Option (C Q × Lin) :=
  match dst with
  | [] => none
  | G :: t =>
    if G.n.b % m.P = 0 ∧ G.n.c % m.P = 0 then
      let K := G.n.divP m.P
      let r := G.n.a % m.P
      let S := build m.g m.hg m.k0 m.y m.its keep
      let c : C Q := match r with
        | 0 => ⟨d, m.s', m.u, G.sp, m.hu, G.h, ext (K.mulc m.j) S, t⟩
        | _ => let sp := flat r G.w ++ G.sp
          ⟨d, m.s', m.u, sp, m.hu, hash sp, ext (K.mulc m.j) S, t⟩
      some (c, K.mulc m.stR)
    else none

/-- One meeting and the way to the next spot. -/
def move (eL eR : Bool) (m : Mt Q) (c : C Q) : Option (C Q × Lin) :=
  if c.d = m.d ∧ c.s = m.s ∧ c.sp = m.sp ∧ c.pre = m.pre ∧ room m.wb m.nb m.eb (if c.d then eL else eR) c.beh = true ∧
      room m.wa m.na m.ea (if c.d then eR else eL) c.ahead = true then
    let (st, x) := if m.pass then (m.st, travel m c.d (red m.na c.ahead) (red m.nb c.beh))
      else (m.st + 1, travel m (!c.d) (red m.nb c.beh) (red m.na c.ahead))
    match x with
    | none => none
    | some (c', s) => some (c', (Lin.k st).add s)
  else none

theorem travel_ok {δ : Q → Bool → Option (Bool × Dir × Q)} {m : Mt Q} {d : Bool} {dst keep : Side} {c' : C Q} {s : Lin}
    (h : travel m d dst keep = some (c', s)) (hw : ∀ G t, dst = G :: t → G.w = m.w')
    (hr : bsteps (mach δ d) m.stR (m.u, flat m.P m.w', m.s') = some (m.u ++ flat m.j m.g, [], m.s'))
    (hf : fits m.g m.y m.its keep = true) (v : Nat × Nat) (L R : Tape) :
    steps δ (s.ev v) (abs d ⟨app m.out (den v (if d then L else R) keep), den v (if d then R else L) dst, m.s'⟩) =
      some (c'.den v L R) := by
  unfold travel at h
  split at h
  · cases h
  · rename_i G t
    have hw := hw G t rfl
    split at h
    · rename_i hd
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hc, rfl⟩ := h
      have h1 := cross_r (mach δ d) (s := m.stR) (q := m.s') (u := m.u) (w := flat m.P m.w') (v := flat m.j m.g) (fun L R => by
        have := bsteps_spec _ _ hr L R
        rw [← app_app] at this; exact this) ((G.n.divP m.P).ev v)
        (app (flat m.k0 m.g ++ (icells m.its ++ m.y)) (den v (if d then L else R) keep))
        (rep (G.n.a % m.P) m.w' (app G.sp (den v (if d then R else L) t)))
      have h2 := steps_abs δ d h1
      obtain ⟨G', t', hb, hb'⟩ := build_head m.g m.hg m.k0 m.y m.its keep hf
      have hS : den v (if d then L else R) (ext ((G.n.divP m.P).mulc m.j) (build m.g m.hg m.k0 m.y m.its keep)) =
          rep ((G.n.divP m.P).ev v) (flat m.j m.g)
            (app (flat m.k0 m.g ++ (icells m.its ++ m.y)) (den v (if d then L else R) keep)) := by
        rw [hb, den_ext, ← hb, den_build _ _ _ _ _ _ _ _ hf, RS.Lin.ev_mulc, RS.rep_mul_flat, ← app_app, app_flat, ← app_app, hb']
      have hD : den v (if d then R else L) (G :: t) = rep ((G.n.divP m.P).ev v) (flat m.P m.w')
          (rep (G.n.a % m.P) m.w' (app G.sp (den v (if d then R else L) t))) := by
        simp only [den]
        rw [RS.Lin.ev_divP v G.n m.P hd.1 hd.2, rep_add, RS.rep_mul_flat, hw]
      have hO : app m.out (den v (if d then L else R) keep) =
          app m.u (app (flat m.k0 m.g ++ (icells m.its ++ m.y)) (den v (if d then L else R) keep)) := by
        unfold Mt.out; rw [← app_app]
      rw [RS.Lin.ev_mulc, hD, hO, h2, ← hS]
      congr 1
      split at hc
      · rename_i e; subst hc
        simp only [C.den, e, rep]
      · subst hc
        simp only [C.den, ← app_app, app_flat, hw]
    · cases h

theorem turn_step {δ : Q → Bool → Option (Bool × Dir × Q)} (d : Bool) {s s' : Q} {x b : Bool} (h : mach δ d s x = some (b, .L, s'))
    (X R : Tape) : steps δ 1 (abs d ⟨X, cons x R, s⟩) = some (abs (!d) ⟨cons b R, X, s'⟩) := by
  have h1 : steps (mach δ d) 1 ⟨X, cons x R, s⟩ = some ⟨tail X, cons (X 0) (cons b R), s'⟩ := by
    have h0 : (cons x R) 0 = x := rfl
    simp only [steps, step, h0, h, tail_cons]
  rw [steps_abs δ d h1, abs_turn, cons_head_tail]

theorem move_ok {δ : Q → Bool → Option (Bool × Dir × Q)} {eL eR : Bool} {m : Mt Q} (hm : m.chk δ = true) {c c' : C Q} {s : Lin}
    (h : move eL eR m c = some (c', s)) : OK δ eL eR c c' s := by
  intro v L R hL hR
  unfold move at h
  by_cases hc : c.d = m.d ∧ c.s = m.s ∧ c.sp = m.sp ∧ c.pre = m.pre ∧
      room m.wb m.nb m.eb (if c.d then eL else eR) c.beh = true ∧ room m.wa m.na m.ea (if c.d then eR else eL) c.ahead = true
  · rw [ite_eq_left hc] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
    have hX : (if c.d then eL else eR) = true → (if c.d then L else R) = blank := by
      cases hd : c.d <;> simp <;> assumption
    have hY : (if c.d then eR else eL) = true → (if c.d then R else L) = blank := by
      cases hd : c.d <;> simp <;> assumption
    unfold Mt.chk at hm
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
    obtain ⟨⟨hb, -⟩, hr⟩ := hm
    split at hb
    · rename_i l r s1 e
      have e1 := bsteps_spec _ _ e (den v (if c.d then L else R) (red m.nb c.beh)) (den v (if c.d then R else L) (red m.na c.ahead))
      have e2 := steps_abs δ m.d e1
      have hden : c.den v L R = abs m.d ⟨app (m.pre ++ ctx m.wb m.nb m.eb) (den v (if c.d then L else R) (red m.nb c.beh)),
          app (m.sp ++ ctx m.wa m.na m.ea) (den v (if c.d then R else L) (red m.na c.ahead)), m.s⟩ := by
        unfold C.den
        rw [den_red h5 v hX, den_red h6 v hY, app_app, app_app, h1, h2, h3, h4]
      rw [← hden] at e2
      have hword : ∀ {w : List Bool} {k : Nat} {edge free : Bool} {S : Side}, room w k edge free S = true →
          ∀ G t, red k S = G :: t → G.w = w := by
        intro w k edge free S hS G t hG
        cases S with
        | nil => cases hG
        | cons g1 t1 =>
          simp only [room, Bool.and_eq_true, beq_iff_eq] at hS
          simp only [red, List.cons.injEq] at hG
          rw [← hG.1]; exact hS.1.2
      cases hp : m.pass with
      | true =>
        simp only [hp, ite_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb h hr
        obtain ⟨⟨⟨rfl, ha⟩, rfl⟩, hsame⟩ := hb
        rw [← h1] at hr
        split at h
        · cases h
        · rename_i c1 s1 ht
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h7 := travel_ok ht (by unfold Mt.w'; rw [hp]; exact hword h6) hr (same_fits hsame h5) v L R
          rw [RS.Lin.ev_add, RS.Lin.ev_k]
          refine steps_seq δ e2 ?_
          rw [← h7, same_app hsame (fun he => room_blank h5 he v hX), ← h1]
          rfl
      | false =>
        simp only [hp, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb h hr
        obtain ⟨⟨ha, rfl⟩, hb⟩ := hb
        cases r with
        | nil => cases hb
        | cons x r =>
          simp only at hb
          split at hb
          · rename_i b s2 hs
            simp only [Bool.and_eq_true, beq_iff_eq] at hb
            obtain ⟨rfl, hsame⟩ := hb
            rw [← h1] at hr
            split at h
            · cases h
            · rename_i c1 s3 ht
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have h7 := travel_ok ht (by unfold Mt.w'; rw [hp]; exact hword h5) hr (same_fits hsame h6) v L R
              have hf1 : (if (!c.d) = true then L else R) = if c.d then R else L := by cases c.d <;> rfl
              have hf2 : (if (!c.d) = true then R else L) = if c.d then L else R := by cases c.d <;> rfl
              rw [RS.Lin.ev_add, RS.Lin.ev_k]
              refine steps_seq δ (steps_seq δ e2 (turn_step m.d hs _ _)) ?_
              rw [← h7, hf1, hf2, ← same_app hsame (fun he => room_blank h6 he v hY), ← h1]
              rfl
          · cases hb
    · cases hb
  · rw [ite_eq_right hc] at h; cases h

/-! ## Stops on the way -/

/-- The first spot of these items followed by `y` and the side `S`, and the rest as a side. -/
def part (I : Items) (y : List Bool) (S : Side) : List Bool × UInt64 × Side :=
  match I with
  | [] => (y, hash y, S)
  | (p, h, g, hg, k) :: its => (p, h, build g hg k y its S)

/-- The cells `x` are the given ones, in front of copies of `kw` or of blank tape. -/
def partOK (x : List Bool) (edge : Bool) (kw : List Bool) (I : Items) (y : List Bool) : Bool :=
  let z := icells I ++ y
  match I with
  | [] => x == y
  | _ => if edge then x ++ List.replicate (z.length - x.length) false == z ++ List.replicate (x.length - z.length) false &&
      (endGap I == 0 && y == [])
    else x == z && y ++ kw == endWord [] I ++ y

theorem part_den {x kw y : List Bool} {k : Nat} {edge free : Bool} {I : Items} (h : partOK x edge kw I y = true) {S : Side}
    (hS : room kw k edge free S = true) (v : Nat × Nat) {X : Tape} (hX : free = true → X = blank) :
    app (part I y (red k S)).1 (den v X (part I y (red k S)).2.2) = app x (den v X (red k S)) := by
  match I with
  | [] => simp only [partOK, beq_iff_eq] at h; rw [h]; rfl
  | (p, hp, g, hg, k1) :: its =>
    unfold partOK at h
    cases S with
    | nil =>
      simp only [room, Bool.and_eq_true] at hS
      simp only [hS.1, ite_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h1, h2, rfl⟩ := h
      rw [List.append_nil] at h1
      simp only [red, part, den]
      rw [hX hS.2, ← RS.app_append_false_blank x, h1, RS.app_append_false_blank]
      cases its with
      | nil => simp only [endGap] at h2; subst h2; simp [build, den, icells, flat]
      | cons i its =>
        rw [den_build v blank [] (i :: its) g hg k1 [] (by simpa [fits, endGap] using h2)]
        simp only [icells, ← app_app, app_flat, app, den]
    | cons G t =>
      simp only [room, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hS
      simp only [hS.1.1, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq, endWord] at h
      simp only [red, part]
      rw [den_build _ _ _ _ _ _ _ _ (by simp only [fits, beq_iff_eq, hS.1.2]; exact h.2), h.1]
      simp only [icells, ← app_app, app_flat]

/-- A stop on the way: the first part is the question, as in `Mt`; after `st` steps the state is `s'` and the cells behind and
ahead of the head are `lI`, `ly` and `rI`, `ry`. -/
structure Rest (Q : Type) where
  d : Bool
  s : Q
  pre : List Bool
  sp : List Bool
  wb : List Bool
  wa : List Bool
  eb : Bool
  ea : Bool
  nb : Nat
  na : Nat
  st : Nat
  s' : Q
  lI : Items
  ly : List Bool
  rI : Items
  ry : List Bool

def Rest.chk (δ : Q → Bool → Option (Bool × Dir × Q)) (m : Rest Q) : Bool :=
  match bsteps (mach δ m.d) m.st (m.pre ++ ctx m.wb m.nb m.eb, m.sp ++ ctx m.wa m.na m.ea, m.s) with
  | some (l, r, s1) => s1 == m.s' && partOK l m.eb m.wb m.lI m.ly && partOK r m.ea m.wa m.rI m.ry
  | none => false

def moveRest (eL eR : Bool) (m : Rest Q) (c : C Q) : Option (C Q × Lin) :=
  if c.d = m.d ∧ c.s = m.s ∧ c.sp = m.sp ∧ c.pre = m.pre ∧ room m.wb m.nb m.eb (if c.d then eL else eR) c.beh = true ∧
      room m.wa m.na m.ea (if c.d then eR else eL) c.ahead = true then
    let l := part m.lI m.ly (red m.nb c.beh)
    let r := part m.rI m.ry (red m.na c.ahead)
    some (⟨c.d, m.s', l.1, r.1, l.2.1, r.2.1, l.2.2, r.2.2⟩, Lin.k m.st)
  else none

theorem moveRest_ok {δ : Q → Bool → Option (Bool × Dir × Q)} {eL eR : Bool} {m : Rest Q} (hm : m.chk δ = true) {c c' : C Q}
    {s : Lin} (h : moveRest eL eR m c = some (c', s)) : OK δ eL eR c c' s := by
  intro v L R hL hR
  unfold moveRest at h
  by_cases hc : c.d = m.d ∧ c.s = m.s ∧ c.sp = m.sp ∧ c.pre = m.pre ∧
      room m.wb m.nb m.eb (if c.d then eL else eR) c.beh = true ∧ room m.wa m.na m.ea (if c.d then eR else eL) c.ahead = true
  · rw [ite_eq_left hc] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
    have hX : (if c.d then eL else eR) = true → (if c.d then L else R) = blank := by
      cases hd : c.d <;> simp <;> assumption
    have hY : (if c.d then eR else eL) = true → (if c.d then R else L) = blank := by
      cases hd : c.d <;> simp <;> assumption
    unfold Rest.chk at hm
    split at hm
    · rename_i l r s1 e
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨rfl, hl⟩, hr⟩ := hm
      have e1 := bsteps_spec _ _ e (den v (if c.d then L else R) (red m.nb c.beh)) (den v (if c.d then R else L) (red m.na c.ahead))
      have e2 := steps_abs δ m.d e1
      have hden : c.den v L R = abs m.d ⟨app (m.pre ++ ctx m.wb m.nb m.eb) (den v (if c.d then L else R) (red m.nb c.beh)),
          app (m.sp ++ ctx m.wa m.na m.ea) (den v (if c.d then R else L) (red m.na c.ahead)), m.s⟩ := by
        unfold C.den
        rw [den_red h5 v hX, den_red h6 v hY, app_app, app_app, h1, h2, h3, h4]
      rw [RS.Lin.ev_k, hden, e2]
      simp only [C.den]
      rw [part_den hl h5 v hX, part_den hr h6 v hY, h1]
    · cases hm
  · rw [ite_eq_right hc] at h; cases h

/-- What the simulator remembers: a meeting, or a stop on the way. -/
inductive Rule (Q : Type) where
  | meet (m : Mt Q)
  | rest (m : Rest Q)

def Rule.chk (δ : Q → Bool → Option (Bool × Dir × Q)) : Rule Q → Bool
  | .meet m => m.chk δ
  | .rest m => m.chk δ

def Rule.move (eL eR : Bool) : Rule Q → C Q → Option (C Q × Lin)
  | .meet m => Span.move eL eR m
  | .rest m => moveRest eL eR m

theorem rule_ok {δ : Q → Bool → Option (Bool × Dir × Q)} {eL eR : Bool} {m : Rule Q} (hm : m.chk δ = true) {c c' : C Q}
    {s : Lin} (h : m.move eL eR c = some (c', s)) : OK δ eL eR c c' s := by
  cases m with
  | meet m => exact move_ok hm h
  | rest m => exact moveRest_ok hm h

/-! ## Many cycles at once -/

def shiftS (s : Side) : Side := s.map fun g => { g with n := g.n.shift }
def shiftOKS (s : Side) : Bool := s.all fun g => decide (g.n.c ≤ g.n.a + g.n.b)
def instS (v : Nat × Nat) (s : Side) : Side := s.map fun g => { g with n := g.n.inst v }

theorem den_shiftS (x y : Nat) (X : Tape) : ∀ (s : Side), shiftOKS s = true → den (x, y + 1) X (shiftS s) = den (x + 1, y) X s
  | [], _ => rfl
  | g :: s, h => by
    simp only [shiftOKS, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := den_shiftS x y X s h.2
    simp only [shiftS, List.map_cons, den] at ih ⊢
    rw [ih, RS.Lin.ev_shift x y g.n h.1]

theorem den_instS (v w : Nat × Nat) (X : Tape) : ∀ (s : Side), den w X (instS v s) = den v X s
  | [] => rfl
  | g :: s => by
    have ih := den_instS v w X s
    simp only [instS, List.map_cons, den] at ih ⊢
    rw [ih]; simp only [Lin.inst, RS.Lin.ev_k]

def C.shift (c : C Q) : C Q := { c with beh := shiftS c.beh, ahead := shiftS c.ahead }
def C.shiftOK (c : C Q) : Bool := shiftOKS c.beh && shiftOKS c.ahead
def C.inst (v : Nat × Nat) (c : C Q) : C Q := { c with beh := instS v c.beh, ahead := instS v c.ahead }
/-- More tape beyond both ends of what the configuration shows. -/
def C.more (c : C Q) (B A : Side) : C Q := { c with beh := c.beh ++ B, ahead := c.ahead ++ A }

omit [DecidableEq Q] in
theorem den_shift (x y : Nat) (L R : Tape) (c : C Q) (h : c.shiftOK = true) :
    c.shift.den (x, y + 1) L R = c.den (x + 1, y) L R := by
  simp only [C.shiftOK, Bool.and_eq_true] at h
  unfold C.den C.shift
  rw [den_shiftS x y _ _ h.1, den_shiftS x y _ _ h.2]

omit [DecidableEq Q] in
theorem den_inst (v w : Nat × Nat) (L R : Tape) (c : C Q) : (c.inst v).den w L R = c.den v L R := by
  unfold C.den C.inst
  rw [den_instS, den_instS]

omit [DecidableEq Q] in
/-- **Many cycles at once.** One cycle from `T` to `shift T`, proved for all values, gives `y` cycles. -/
theorem jump_ok {δ : Q → Bool → Option (Bool × Dir × Q)} {eL eR : Bool} {T : C Q} {s : Lin} (hT : OK δ eL eR T T.shift s)
    (hok : T.shiftOK = true) {L R : Tape} (hL : eL = true → L = blank) (hR : eR = true → R = blank) :
    ∀ (y x : Nat), steps δ (RS.sumS s x y) (T.den (x, y) L R) = some (T.den (x + y, 0) L R)
  | 0, x => by simp [RS.sumS]
  | y + 1, x => by
    have h1 := hT (x, y + 1) L R hL hR
    rw [den_shift x y L R T hok] at h1
    have h2 := jump_ok hT hok hL hR y (x + 1)
    rw [show x + 1 + y = x + (y + 1) by omega] at h2
    exact steps_seq δ h1 h2

omit [DecidableEq Q] in
/-- The same inside a longer tape, for lengths that are numbers. `B` and `A` are the rest of the tape behind and ahead of the head;
they may be left out of the cycle, and only an end without a rest counts as blank. -/
theorem jump_more {δ : Q → Bool → Option (Bool × Dir × Q)} {c T : C Q} {B A : Side} {eL eR : Bool} {s : Lin} {y : Nat}
    (hc : c = (T.inst (0, y)).more B A) (hL : eL = (if c.d then B else A).isEmpty) (hR : eR = (if c.d then A else B).isEmpty)
    (hT : OK δ eL eR T T.shift s) (hok : T.shiftOK = true) :
    steps δ (RS.sumS0 s y) (c.den (0, 0) blank blank) = some (((T.inst (y, 0)).more B A).den (0, 0) blank blank) := by
  have key : ∀ v, ((T.inst v).more B A).den (0, 0) blank blank =
      T.den v (den (0, 0) blank (if T.d then B else A)) (den (0, 0) blank (if T.d then A else B)) := by
    intro v
    obtain ⟨d, s, pre, w, h, b, a⟩ := T
    unfold C.den C.more C.inst
    cases d <;> simp only [den_append, den_instS] <;> rfl
  have hd : c.d = T.d := by rw [hc]; rfl
  rw [hc, key, key, RS.sumS0_eq]
  have := jump_ok hT hok (L := den (0, 0) blank (if T.d then B else A)) (R := den (0, 0) blank (if T.d then A else B)) ?_ ?_ y 0
  · rw [Nat.zero_add] at this; exact this
  · intro h; rw [hL, hd, List.isEmpty_iff] at h; rw [h]; rfl
  · intro h; rw [hR, hd, List.isEmpty_iff] at h; rw [h]; rfl

end Span
end TM
