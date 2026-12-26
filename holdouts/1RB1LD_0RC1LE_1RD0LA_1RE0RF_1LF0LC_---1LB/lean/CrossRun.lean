import Machine

/-!
# A small checked run on tapes with repeated words

A side of the tape is a list of tokens, nearest first: a cell, or a word repeated `e i` times, where the counts `e` are
not known.  `run` makes ordinary steps inside the cells and crosses a repeated word in one move when a rule of its list
allows it (`Rule.ok` tests a rule on one copy; `TM.cross_r` and `TM.cross_l` give all copies).  `run_ok`: what `run`
reaches, the machine reaches, for all counts and any tape beyond the tokens.
-/

namespace H180047.CrossRun

open TM

inductive Tok where
  | c (b : Bool)
  | k (i : Nat) (w : List Bool)
  deriving DecidableEq, Repr

/-- The tape of a token list in front of the tape `B`. -/
def tp (e : Nat → Nat) (B : Tape) : List Tok → Tape
  | [] => B
  | .c b :: t => cons b (tp e B t)
  | .k i w :: t => rep (e i) w (tp e B t)

abbrev cells (w : List Bool) : List Tok := w.map .c

theorem tp_append (e B) (s t : List Tok) : tp e B (s ++ t) = tp e (tp e B t) s := by
  induction s with
  | nil => rfl
  | cons a s ih => cases a <;> simp [tp, ih]

theorem tp_cells (e B) (w : List Bool) : tp e B (cells w) = app w B := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [tp, ih]

/-- Take the cells `u` off the front. -/
def strip : List Bool → List Tok → Option (List Tok)
  | [], t => some t
  | b :: u, .c b' :: t => if b = b' then strip u t else none
  | _ :: _, _ => none

theorem strip_ok {e B} : ∀ {u : List Bool} {t t' : List Tok}, strip u t = some t' → tp e B t = app u (tp e B t')
  | [], t, t', h => by simp only [strip, Option.some.injEq] at h; subst h; rfl
  | b :: u, .c b' :: t, t', h => by
    simp only [strip] at h
    split at h
    · next hb => subst hb; simp [tp, strip_ok h]
    · simp at h
  | _ :: _, [], _, h => by simp [strip] at h
  | _ :: _, .k _ _ :: _, _, h => by simp [strip] at h

/-! ## Steps on finite words, and rules -/

/-- One step that stays on the words `l`, `r`. -/
def cstep (l r : List Bool) (q : St) : Option (List Bool × List Bool × St) :=
  match r with
  | [] => none
  | b :: r =>
    match trans q b, l with
    | some (w, .R, s), l => some (w :: l, r, s)
    | some (w, .L, s), a :: l => some (l, a :: w :: r, s)
    | _, _ => none

def crun : Nat → List Bool → List Bool → St → Option (List Bool × List Bool × St)
  | 0, l, r, q => some (l, r, q)
  | n + 1, l, r, q =>
    match cstep l r q with
    | some (l, r, q) => crun n l r q
    | none => none

theorem cstep_ok {l r q l' r' q'} (h : cstep l r q = some (l', r', q')) (L R : Tape) :
    step ⟨app l L, app r R, q⟩ = some ⟨app l' L, app r' R, q'⟩ := by
  unfold cstep at h
  split at h
  · simp at h
  · split at h
    · next ht => simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
                 simp [step, TM.step, ht]
    · next ht => simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
                 simp [step, TM.step, ht]
    · simp at h

theorem crun_ok : ∀ {n l r q l' r' q'}, crun n l r q = some (l', r', q') → ∀ L R : Tape,
    steps n ⟨app l L, app r R, q⟩ = some ⟨app l' L, app r' R, q'⟩
  | 0, l, r, q, l', r', q', h, L, R => by
    simp only [crun, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | n + 1, l, r, q, l', r', q', h, L, R => by
    simp only [crun] at h
    split at h
    · next hs => exact (steps_succ_of_step trans n (cstep_ok hs L R)).trans (crun_ok h L R)
    · simp at h

/-- In state `q` with the word `u` behind the head, one copy of `w` is crossed in `n` steps and becomes `v`. -/
structure Rule where
  d : Dir
  q : St
  u : List Bool
  w : List Bool
  v : List Bool
  n : Nat

def Rule.ok (x : Rule) : Bool :=
  match x.d with
  | .R => crun x.n x.u x.w x.q == some (x.u ++ x.v, [], x.q)
  | .L => crun x.n x.w x.u x.q == some ([], x.u ++ x.v, x.q)

/-! ## The run -/

structure SC where
  l : List Tok
  r : List Tok
  q : St
  deriving DecidableEq

def SC.cfg (c : SC) (e : Nat → Nat) (L R : Tape) : Config := ⟨tp e L c.l, tp e R c.r, c.q⟩

def cross (c : SC) (x : Rule) : Option SC :=
  if x.q = c.q then
    match x.d with
    | .R =>
      match c.r with
      | .k i w :: r => if w = x.w then (strip x.u c.l).map fun l => ⟨cells x.u ++ .k i x.v :: l, r, c.q⟩ else none
      | _ => none
    | .L =>
      match c.l with
      | .k i w :: l => if w = x.w then (strip x.u c.r).map fun r => ⟨l, cells x.u ++ .k i x.v :: r, c.q⟩ else none
      | _ => none
  else none

def isK : List Tok → Bool
  | .k _ _ :: _ => true
  | _ => false

/-- One ordinary step; `z` says that the left side ends in blank tape, `y` that the right side does. -/
def plain (z y : Bool) (c : SC) : Option SC :=
  match c.r, y with
  | .c b :: r, _ =>
    match trans c.q b, c.l, z with
    | some (w, .R, s), l, _ => some ⟨.c w :: l, r, s⟩
    | some (w, .L, s), .c a :: l, _ => some ⟨l, .c a :: .c w :: r, s⟩
    | some (w, .L, s), [], true => some ⟨[], .c false :: .c w :: r, s⟩
    | _, _, _ => none
  | [], true => some ⟨c.l, [.c false], c.q⟩
  | _, _ => none

def move (X : List Rule) (z y : Bool) (c : SC) : Option SC :=
  match isK c.l || isK c.r with
  | true => (X.findSome? (cross c)).or (plain z y c)
  | false => plain z y c

def run (X : List Rule) (z y : Bool) : Nat → SC → Option SC
  | 0, c => some c
  | n + 1, c =>
    match move X z y c with
    | some c => run X z y n c
    | none => none

/-- `c'` is reached from `c`. -/
def Reach (c c' : Config) : Prop := ∃ t, steps t c = some c'

theorem Reach.refl (c) : Reach c c := ⟨0, rfl⟩
theorem Reach.trans {a b c} : Reach a b → Reach b c → Reach a c
  | ⟨s, hs⟩, ⟨t, ht⟩ => ⟨s + t, steps_seq _ hs ht⟩

theorem cross_ok {x : Rule} (hx : x.ok = true) {c c' : SC} (h : cross c x = some c') (e L R) :
    Reach (c.cfg e L R) (c'.cfg e L R) := by
  obtain ⟨l, r, q⟩ := c
  obtain ⟨d, q', u, w', v, n⟩ := x
  unfold cross at h
  split at h
  case isFalse => simp at h
  case isTrue hq =>
  dsimp only at hq; subst hq
  cases d
  · dsimp only at h
    split at h
    case h_2 => simp at h
    case h_1 i w l =>
    split at h
    case isFalse => simp at h
    case isTrue hw =>
    subst hw
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨r', hr, rfl⟩ := h
    simp only [Rule.ok, beq_iff_eq] at hx
    refine ⟨e i * n, ?_⟩
    simp only [SC.cfg, tp, tp_append, tp_cells, strip_ok hr]
    exact cross_l trans (fun L R => by simpa [app_app] using crun_ok hx L R) (e i) _ _
  · dsimp only at h
    split at h
    case h_2 => simp at h
    case h_1 i w r =>
    split at h
    case isFalse => simp at h
    case isTrue hw =>
    subst hw
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨l', hr, rfl⟩ := h
    simp only [Rule.ok, beq_iff_eq] at hx
    refine ⟨e i * n, ?_⟩
    simp only [SC.cfg, tp, tp_append, tp_cells, strip_ok hr]
    exact cross_r trans (fun L R => by simpa [app_app] using crun_ok hx L R) (e i) _ _

theorem plain_ok {z y c c'} (h : plain z y c = some c') (e L R) (hz : z = true → L = blank) (hy : y = true → R = blank) :
    Reach (c.cfg e L R) (c'.cfg e L R) := by
  obtain ⟨l, r, q⟩ := c
  unfold plain at h
  dsimp only at h
  split at h
  · split at h
    · next ht =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨1, by simp [SC.cfg, tp, steps, TM.steps, TM.step, ht]⟩
    · next ht =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨1, by simp [SC.cfg, tp, steps, TM.steps, TM.step, ht]⟩
    · next ht =>
      simp only [Option.some.injEq] at h; subst h
      obtain rfl := hz rfl
      exact ⟨1, by simp [SC.cfg, tp, steps, TM.steps, TM.step, ht, tail_blank, blank]⟩
    · simp at h
  · simp only [Option.some.injEq] at h; subst h
    obtain rfl := hy rfl
    exact ⟨0, by simp [SC.cfg, tp, cons_false_blank]⟩
  · simp at h

theorem run_ok {X : List Rule} (hX : X.all Rule.ok = true) {z y e L R} (hz : z = true → L = blank)
    (hy : y = true → R = blank) : ∀ {n c c'}, run X z y n c = some c' → Reach (c.cfg e L R) (c'.cfg e L R)
  | 0, c, c', h => by simp only [run, Option.some.injEq] at h; subst h; exact .refl _
  | n + 1, c, c', h => by
    simp only [run] at h
    split at h
    case h_2 => simp at h
    case h_1 d hd =>
    refine .trans ?_ (run_ok hX hz hy h)
    unfold move at hd
    split at hd
    · rcases Option.or_eq_some_iff.1 hd with hd | ⟨-, hd⟩
      · obtain ⟨x, hx, hd⟩ := List.exists_of_findSome?_eq_some hd
        exact cross_ok (List.all_eq_true.1 hX x hx) hd e L R
      · exact plain_ok hd e L R hz hy
    · exact plain_ok hd e L R hz hy

/-! ## Comparing tapes: copies of the word behind a repeated word are moved in front of it -/

def pull (i : Nat) (w : List Bool) : Nat → List Tok → List Tok
  | 0, t => .k i w :: t
  | n + 1, t =>
    match strip w t with
    | some t' => cells w ++ pull i w n t'
    | none => .k i w :: t

def norm : List Tok → List Tok
  | [] => []
  | .c b :: t => .c b :: norm t
  | .k i w :: t => pull i w 40 (norm t)

theorem pull_ok (e B i w) : ∀ n t, tp e B (pull i w n t) = rep (e i) w (tp e B t)
  | 0, t => rfl
  | n + 1, t => by
    unfold pull
    split
    · next h => rw [tp_append, tp_cells, pull_ok e B i w n, strip_ok h, rep_app_comm]; rfl
    · rfl

theorem norm_ok (e B) : ∀ t, tp e B (norm t) = tp e B t
  | [] => rfl
  | .c b :: t => by simp [norm, tp, norm_ok e B t]
  | .k i w :: t => by simp [norm, tp, pull_ok, norm_ok e B t]

theorem norm_eq {s t : List Tok} (h : norm s = norm t) (e B) : tp e B s = tp e B t := by
  rw [← norm_ok e B s, h, norm_ok]

theorem zeros_ok (e) : ∀ t : List Tok, t.all (· == .c false) = true → tp e blank t = blank
  | [], _ => rfl
  | a :: t, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp [tp, zeros_ok e t h, cons_false_blank]

end H180047.CrossRun
