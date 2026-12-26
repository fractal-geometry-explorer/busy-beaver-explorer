import FrontSteps

/-!
# A checked run whose repeated words have counts `c + a n + b j`

A side of the tape is a list of items: a cell, or a word repeated `c + a n + b j` times, for unknown `n` and `j`.  Unlike in
`CrossRun`, whole copies can be taken off a repeated word or put back, and equal neighbours are joined, so one run needs no
choice of how the blocks are cut.  Besides single steps and the crossings of `rules`, `move` uses four proved loops, each
for any number of rounds:

* `rounds`, `twelve`: at the left end, the words (0,3) behind the front (0,2) or (0,2) (2,12) go into the next block of ones;
* `loopB`: `X W^w | H V^(i+1) 000 11` becomes `X | H V^(i+w+1) 000 1^(5w) 11`;
* `loopM`: `X W^w | H V^(i+1) 0 1111 V^(k+w) 000 111` becomes `X | H V^(i+2w+1) 0 1111 V^k 000 1^(5w) 111`.

The last two also with `X 0 1111` in place of `X`, and with `1^5 0 1^5`, `0 1^5 0 1^5` in state A in place of `X`, `W` in
state D.  `run_ok`: what `run` reaches, the machine reaches, for all `n` and `j`.
-/

namespace H180047.CountRun

open TM CrossRun VRule FrontSteps

local notation "O" => false
local notation "I" => true

/-! ## Counts and sides -/

/-- The count `c + a n + b j`. -/
structure Cnt where
  c : Nat
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

namespace Cnt
def ev (v : Nat × Nat) (k : Cnt) : Nat := k.c + k.a * v.1 + k.b * v.2
def add (k m : Cnt) : Cnt := ⟨k.c + m.c, k.a + m.a, k.b + m.b⟩
def mul (k : Cnt) (s : Nat) : Cnt := ⟨k.c * s, k.a * s, k.b * s⟩
def pred (k : Cnt) : Cnt := ⟨k.c - 1, k.a, k.b⟩
def zero (k : Cnt) : Bool := k.c == 0 && k.a == 0 && k.b == 0
/-- `k - m`, when it is a count. -/
def sub? (k m : Cnt) : Option Cnt :=
  if m.c ≤ k.c ∧ m.a ≤ k.a ∧ m.b ≤ k.b then some ⟨k.c - m.c, k.a - m.a, k.b - m.b⟩ else none

theorem ev_add (v k m) : (add k m).ev v = k.ev v + m.ev v := by simp only [ev, add, Nat.add_mul]; omega
theorem ev_mul (v k s) : (mul k s).ev v = k.ev v * s := by
  simp only [ev, mul, Nat.add_mul, Nat.mul_right_comm]
theorem ev_pred (v) {k : Cnt} (h : 1 ≤ k.c) : k.ev v = (pred k).ev v + 1 := by simp only [ev, pred]; omega
theorem ev_zero (v) {k : Cnt} (h : k.zero = true) : k.ev v = 0 := by
  simp only [zero, Bool.and_eq_true, beq_iff_eq] at h; simp [ev, h]
theorem ev_sub {v k m d} (h : sub? k m = some d) : k.ev v = d.ev v + m.ev v := by
  unfold sub? at h; split at h
  · next hh =>
    simp only [Option.some.injEq] at h; subst h
    have e : k = add ⟨k.c - m.c, k.a - m.a, k.b - m.b⟩ m := by
      cases k; simp only [add, Cnt.mk.injEq] at hh ⊢; omega
    conv => lhs; rw [e]
    exact ev_add ..
  · simp at h
end Cnt

inductive It where
  | c (b : Bool)
  | r (w : List Bool) (k : Cnt)
  deriving DecidableEq, Repr

def den (v : Nat × Nat) (B : Tape) : List It → Tape
  | [] => B
  | .c b :: t => cons b (den v B t)
  | .r w k :: t => rep (k.ev v) w (den v B t)

/-- The cells `w` in front of `t`. -/
def lay : List Bool → List It → List It
  | [], t => t
  | b :: w, t => .c b :: lay w t

@[simp] theorem den_lay (v B w t) : den v B (lay w t) = app w (den v B t) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [lay, den, ih]

/-- The run `w^k` in front of `t`; nothing when `k = 0`. -/
def mk (w : List Bool) (k : Cnt) (t : List It) : List It := if k.zero then t else .r w k :: t

@[simp] theorem den_mk (v B w k t) : den v B (mk w k t) = rep (k.ev v) w (den v B t) := by
  unfold mk; split
  · next h => rw [Cnt.ev_zero v h]; rfl
  · rfl

/-- The first cell and the rest; a run gives a copy when `c ≥ 1`. -/
def pop : List It → Option (Bool × List It)
  | .c b :: t => some (b, t)
  | .r (b :: u) k :: t => if 1 ≤ k.c then some (b, lay u (mk (b :: u) k.pred t)) else none
  | _ => none

theorem pop_ok {v B s b t} (h : pop s = some (b, t)) : den v B s = cons b (den v B t) := by
  unfold pop at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  · split at h
    · next hk =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [den, den_lay, den_mk, Cnt.ev_pred v hk, rep_succ, app_cons]
    · simp at h
  · simp at h

/-- The cells `w` taken off the front. -/
def take : List Bool → List It → Option (List It)
  | [], t => some t
  | b :: w, t =>
    match pop t with
    | some (b', t) => if b = b' then take w t else none
    | none => none

theorem take_ok {v B} : ∀ {w s t}, take w s = some t → den v B s = app w (den v B t)
  | [], s, t, h => by simp only [take, Option.some.injEq] at h; subst h; rfl
  | b :: w, s, t, h => by
    simp only [take] at h
    split at h
    · next hp =>
      split at h
      · next hb => subst hb; rw [pop_ok hp, take_ok h]; rfl
      · simp at h
    · simp at h

/-- The same for literal cells only. -/
def takeC : List Bool → List It → Option (List It)
  | [], t => some t
  | b :: w, .c b' :: t => if b = b' then takeC w t else none
  | _, _ => none

theorem takeC_ok {v B} : ∀ {w s t}, takeC w s = some t → den v B s = app w (den v B t)
  | [], s, t, h => by simp only [takeC, Option.some.injEq] at h; subst h; rfl
  | b :: w, .c b' :: s, t, h => by
    simp only [takeC] at h
    split at h
    · next hb => subst hb; simp [den, takeC_ok h]
    · simp at h
  | _ :: _, [], _, h => by simp [takeC] at h
  | _ :: _, .r _ _ :: _, _, h => by simp [takeC] at h

/-! ## Collecting copies -/

/-- `u` as copies of `w`: how many. -/
def mult (w u : List Bool) : Option Nat :=
  if u = w then some 1 else
  let n := u.length / w.length
  if u = copies n w then some n else none

theorem mult_ok {w u n} (h : mult w u = some n) (k : Nat) (s : Tape) : rep k u s = rep (k * n) w s := by
  have : u = copies n w := by
    unfold mult at h
    split at h
    · next hu => simp only [Option.some.injEq] at h; subst h; simp [hu, copies]
    · dsimp only at h
      split at h
      · next hu => simp only [Option.some.injEq] at h; subst h; exact hu
      · simp at h
  subst this
  induction k with
  | zero => simp
  | succ k ih => rw [rep_succ, ih, copies_ok, Nat.succ_mul, Nat.add_comm, rep_add]

/-- The literal cells in front, at most `n`. -/
def lits : Nat → List It → List Bool × List It
  | n + 1, .c b :: t => ((b :: (lits n t).1), (lits n t).2)
  | _, t => ([], t)

theorem lits_ok (v B) : ∀ n s, den v B s = app (lits n s).1 (den v B (lits n s).2)
  | 0, s => by cases s <;> rfl
  | n + 1, [] => rfl
  | n + 1, .c b :: t => by simp [lits, den, ← lits_ok v B n t]
  | n + 1, .r _ _ :: t => rfl

/-- `w^acc` in front of `s` as `w^k` in front of the rest, with as many copies as can be found; with `rot`, also from runs of
`y x` behind the cells `x` when `w = x y`. -/
def runs (rot : Bool) (w : List Bool) : Nat → Cnt → List It → Cnt × List It
  | 0, k, s => (k, s)
  | f + 1, k, .r u m :: t =>
    match mult w u with
    | some n => runs rot w f (k.add (m.mul n)) t
    | none => (k, .r u m :: t)
  | f + 1, k, .c b :: s =>
    match takeC w (.c b :: s) with
    | some t => runs rot w f (k.add ⟨1, 0, 0⟩) t
    | none =>
      if rot then
        match lits w.length (.c b :: s) with
        | (x, .r u m :: t) => if x ++ u = w ++ x then runs rot w f (k.add m) (lay x t) else (k, .c b :: s)
        | _ => (k, .c b :: s)
      else (k, .c b :: s)
  | _, k, s => (k, s)

theorem runs_ok (v B rot w) : ∀ f k s, rep (k.ev v) w (den v B s) = rep ((runs rot w f k s).1.ev v) w (den v B (runs rot w f k s).2)
  | 0, k, s => rfl
  | f + 1, k, [] => rfl
  | f + 1, k, .r u m :: t => by
    simp only [runs]
    split
    · next n hn => rw [← runs_ok v B rot w f, Cnt.ev_add, rep_add, Cnt.ev_mul, ← mult_ok hn]; rfl
    · rfl
  | f + 1, k, .c b :: s => by
    simp only [runs]
    split
    · next t ht =>
      rw [← runs_ok v B rot w f, Cnt.ev_add, rep_add, takeC_ok ht]
      simp [Cnt.ev]
    · split
      · split
        · next x u m t hl =>
          split
          · next hx =>
            have h := lits_ok v B w.length (.c b :: s)
            rw [hl] at h
            rw [← runs_ok v B rot w f, Cnt.ev_add, rep_add, h, den_lay]
            simp only [den]
            rw [rep_rotate _ _ _ _ hx]
          · rfl
        · rfl
      · rfl

/-- The copies of `w` at the front. -/
def gather (w : List Bool) (s : List It) : Cnt × List It := runs true w 2000 ⟨0, 0, 0⟩ s

theorem gather_ok (v B) {w s k t} (h : gather w s = (k, t)) : den v B s = rep (k.ev v) w (den v B t) := by
  have g := runs_ok v B true w 2000 ⟨0, 0, 0⟩ s
  unfold gather at h
  rw [h] at g
  simpa [Cnt.ev] using g

/-- The cells of `a` in front of `t`, the first one nearest to `t`. -/
def layR : List Bool → List It → List It
  | [], t => t
  | b :: a, t => layR a (.c b :: t)

@[simp] theorem den_layR (v B) : ∀ a t, den v B (layR a t) = app a.reverse (den v B t)
  | [], t => rfl
  | b :: a, t => by rw [layR, den_layR v B a]; simp [den, ← app_app]

/-- Copies of `w` at the end of the cells before a run (`a` is reversed, `z` is `w` reversed). -/
def behind (z : List Bool) : Nat → List Bool → Nat → List Bool × Nat
  | 0, a, n => (a, n)
  | f + 1, a, n => if z.isPrefixOf a then behind z f (a.drop z.length) (n + 1) else (a, n)

theorem behind_ok (w : List Bool) (s : Tape) : ∀ f a n, app a.reverse (rep n w s) =
    app (behind w.reverse f a n).1.reverse (rep (behind w.reverse f a n).2 w s)
  | 0, a, n => rfl
  | f + 1, a, n => by
    simp only [behind]
    split
    · next h =>
      obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.1 h
      rw [← behind_ok w s f, List.drop_left, rep_succ]
      simp [← app_app]
    · rfl

/-- The first run (within 60 cells) takes the copies on both sides of it. -/
def tidyGo : Nat → List Bool → List It → List It
  | n + 1, a, .c b :: t => tidyGo n (b :: a) t
  | _, a, .r w k :: t =>
    let (k, t) := runs false w 2000 k t
    let (a, n) := if a = [] then (a, 0) else behind w.reverse 60 a 0
    layR a (.r w (k.add ⟨n, 0, 0⟩) :: t)
  | _, a, t => layR a t

theorem tidyGo_ok (v B) : ∀ n a s, den v B (tidyGo n a s) = app a.reverse (den v B s) := by
  intro n a s
  induction n, a, s using tidyGo.induct with
  | case1 n a b t ih => rw [tidyGo, ih]; simp [den, ← app_app]
  | case2 n a w k t k' t' h1 a' n' h2 =>
    have g := runs_ok v B false w 2000 k t
    rw [h1] at g
    have g2 : app a.reverse (rep 0 w (rep (k'.ev v) w (den v B t'))) = app a'.reverse (rep n' w (rep (k'.ev v) w (den v B t'))) := by
      split at h2
      · simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2; rfl
      · have := behind_ok w (rep (k'.ev v) w (den v B t')) 60 a 0
        rw [h2] at this; exact this
    unfold tidyGo
    simp only [h1, h2, den_layR, den, Cnt.ev_add]
    rw [g]
    simp only [rep_zero] at g2
    rw [g2, ← rep_add, Nat.add_comm]
    simp [Cnt.ev]
  | case3 n a t h1 h2 => rw [tidyGo.eq_3 _ _ _ h1 h2]; simp

def tidy (s : List It) : List It := tidyGo 60 [] s
@[simp] theorem den_tidy (v B s) : den v B (tidy s) = den v B s := by simp [tidy, tidyGo_ok]

/-- A run of ones in front, cut into words of twelve. -/
def conv : List It → List It
  | .r w k :: t =>
    if w = [I] ∧ k.a % 12 = 0 ∧ k.b % 12 = 0 then mk (ones 12) ⟨k.c / 12, k.a / 12, k.b / 12⟩ (lay (ones (k.c % 12)) t) else .r w k :: t
  | s => s

@[simp] theorem den_conv (v B) : ∀ s, den v B (conv s) = den v B s
  | [] => rfl
  | .c _ :: _ => rfl
  | .r w k :: t => by
    simp only [conv]
    split
    · next h =>
      obtain ⟨rfl, ha, hb⟩ := h
      simp only [den_mk, den_lay, den]
      rw [← rep_ones, ← rep_mul, ← rep_add]
      congr 1
      have h1 := Nat.div_add_mod k.c 12
      have h2 : 12 * (k.a / 12) = k.a := by omega
      have h3 : 12 * (k.b / 12) = k.b := by omega
      simp only [Cnt.ev, Nat.mul_add, ← Nat.mul_assoc, h2, h3]
      omega
    · rfl

/-- One copy out of a run in front. -/
def peel : List It → List It
  | .r w k :: t => if 1 ≤ k.c then lay w (mk w k.pred t) else .r w k :: t
  | s => s

@[simp] theorem den_peel (v B) : ∀ s, den v B (peel s) = den v B s
  | [] => rfl
  | .c _ :: _ => rfl
  | .r w k :: t => by
    simp only [peel]; split
    · next h => simp [den, Cnt.ev_pred v h]
    · rfl

/-! ## The moves -/

structure SC where
  l : List It
  r : List It
  q : St
  deriving DecidableEq, Repr

def SC.cfg (c : SC) (v : Nat × Nat) : Config := ⟨den v blank c.l, den v blank c.r, c.q⟩

/-- `f` says where the machine goes. -/
def Good (f : SC → Option SC) : Prop := ∀ c c', f c = some c' → ∀ v, Reach (c.cfg v) (c'.cfg v)

/-- Two crossings more than `VRule.rules`. -/
def rulesC : List Rule := rules ++ [
  ⟨.L, .A, [I, O, O, O], [I, I, I, I, I, I, I, I, I, I, I, I], [O, I, I, I, I, I, O, I, I, I, I, I], 64⟩,
  ⟨.L, .A, [O, O, O, O, O], [I, I, I, I, I, I, I, I, I, I, I, I], [O, I, I, I, I, I, O, I, I, I, I, I], 64⟩]

theorem rulesC_ok : ∀ x ∈ rulesC, x.ok = true := List.all_eq_true.1 (by decide +kernel)

def crossR (c : SC) : Option SC :=
  match c.r with
  | .r w k :: r => rulesC.findSome? fun x =>
    if x.d = .R ∧ x.q = c.q ∧ x.w = w then (takeC x.u c.l).map fun l => ⟨tidy (lay x.u (.r x.v k :: l)), tidy r, c.q⟩ else none
  | _ => none

def crossL (c : SC) : Option SC :=
  match c.l with
  | .r w k :: l => rulesC.findSome? fun x =>
    if x.d = .L ∧ x.q = c.q ∧ x.w = w then (takeC x.u c.r).map fun r => ⟨tidy l, tidy (lay x.u (.r x.v k :: r)), c.q⟩ else none
  | _ => none

theorem crossR_ok : Good crossR := by
  intro c c' h v
  obtain ⟨l, r, q⟩ := c
  unfold crossR at h
  dsimp only at h
  split at h
  case h_2 => simp at h
  case h_1 w k r =>
  obtain ⟨x, hm, g⟩ := List.exists_of_findSome?_eq_some h
  have hx := rulesC_ok x hm
  clear h hm
  split at g
  case isFalse => simp at g
  case isTrue hh =>
  obtain ⟨d, q', u, w', v', n⟩ := x
  obtain ⟨hd, hq, hw⟩ := hh
  dsimp only at hd hq hw
  subst hd; subst hq; subst hw
  simp only [Option.map_eq_some_iff] at g
  obtain ⟨l', hl, rfl⟩ := g
  simp only [Rule.ok, beq_iff_eq] at hx
  refine ⟨k.ev v * n, ?_⟩
  simp only [SC.cfg, den_tidy, den_lay, den, takeC_ok hl]
  exact cross_r trans (fun L R => by simpa [app_app] using crun_ok hx L R) _ _ _

theorem crossL_ok : Good crossL := by
  intro c c' h v
  obtain ⟨l, r, q⟩ := c
  unfold crossL at h
  dsimp only at h
  split at h
  case h_2 => simp at h
  case h_1 w k l =>
  obtain ⟨x, hm, g⟩ := List.exists_of_findSome?_eq_some h
  have hx := rulesC_ok x hm
  clear h hm
  split at g
  case isFalse => simp at g
  case isTrue hh =>
  obtain ⟨d, q', u, w', v', n⟩ := x
  obtain ⟨hd, hq, hw⟩ := hh
  dsimp only at hd hq hw
  subst hd; subst hq; subst hw
  simp only [Option.map_eq_some_iff] at g
  obtain ⟨r', hr, rfl⟩ := g
  simp only [Rule.ok, beq_iff_eq] at hx
  refine ⟨k.ev v * n, ?_⟩
  simp only [SC.cfg, den_tidy, den_lay, den, takeC_ok hr]
  exact cross_l trans (fun L R => by simpa [app_app] using crun_ok hx L R) _ _ _

/-- One step of the machine on cells. -/
def one (c : SC) : Option SC :=
  match c.r with
  | .c b :: r =>
    match trans c.q b, c.l with
    | some (w, .R, s), l => some ⟨.c w :: l, r, s⟩
    | some (w, .L, s), .c a :: l => some ⟨l, .c a :: .c w :: r, s⟩
    | some (w, .L, s), [] => some ⟨[], .c false :: .c w :: r, s⟩
    | _, _ => none
  | [] => some ⟨c.l, [.c false], c.q⟩
  | _ => none

theorem one_ok : Good one := by
  intro c c' h v
  obtain ⟨l, r, q⟩ := c
  unfold one at h
  dsimp only at h
  split at h
  · split at h
    · next ht =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨1, by simp [SC.cfg, den, steps, TM.steps, TM.step, ht]⟩
    · next ht =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨1, by simp [SC.cfg, den, steps, TM.steps, TM.step, ht]⟩
    · next ht =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨1, by simp [SC.cfg, den, steps, TM.steps, TM.step, ht, tail_blank, blank]⟩
    · simp at h
  · simp only [Option.some.injEq] at h; subst h
    exact ⟨0, by simp [SC.cfg, den, cons_false_blank]⟩
  · simp at h

theorem Good.or {f g} (hf : Good f) (hg : Good g) : Good fun c => (f c).or (g c) := by
  intro c c' h v
  rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
  · exact hf _ _ h v
  · exact hg _ _ h v

theorem Good.pre {f} (hf : Good f) (g : SC → SC) (hg : ∀ c v, (g c).cfg v = c.cfg v) : Good fun c => f (g c) := by
  intro c c' h v
  rw [← hg]; exact hf _ _ h v

/-- One move without a loop. -/
def plain (c : SC) : Option SC :=
  match c.l, c.r with
  | .c _ :: _, .c _ :: _ => one c
  | _, _ =>
    let c : SC := ⟨conv c.l, conv c.r, c.q⟩
    (crossR c).or (let c : SC := ⟨c.l, peel c.r, c.q⟩; (crossL c).or (one ⟨peel c.l, c.r, c.q⟩))

theorem plain_ok : Good plain := by
  intro c c' h v
  unfold plain at h
  split at h
  · exact one_ok _ _ h v
  · exact (crossR_ok.or ((crossL_ok.or (one_ok.pre (fun c => ⟨peel c.l, c.r, c.q⟩) (by simp [SC.cfg]))).pre
      (fun c => ⟨c.l, peel c.r, c.q⟩) (by simp [SC.cfg]))).pre (fun c => ⟨conv c.l, conv c.r, c.q⟩) (by simp [SC.cfg]) _ _ h v

theorem reach_of {a b c d : Config} (h : Reach a b) (ha : c = a) (hb : b = d) : Reach c d := ha ▸ hb ▸ h

/-! ## The loops at the left end -/

theorem rounds_all (R : Tape) : ∀ k m, Reach (shape 7 [(0, 2)] k m R) (shape 7 [(0, 2)] 0 (m + 10 * k) R)
  | 0, m => .refl _
  | k + 1, m => by
    refine .trans ?_ (rounds_all R k (m + 10) |> fun h => by rwa [show m + 10 + 10 * k = m + 10 * (k + 1) by omega] at h)
    have e13 : ∀ R, rep (m + 10 + 3) [I] R = app (ones 13) (rep m [I] R) := fun R => ones_three m 10 R
    simp only [shape, three, e13]
    cases k with
    | zero => exact round_one _
    | succ k => exact round_two k _

/-- The head is in state F on a 1 at the left end. -/
def atLeft (c : SC) : Bool :=
  c.q == .F && (match c.r with | .c true :: _ => true | _ => false) && c.l.all (· == .c false)

theorem den_zeros (v) : ∀ s : List It, s.all (· == .c false) = true → den v blank s = blank
  | [], _ => rfl
  | a :: t, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp [den, den_zeros v t h, cons_false_blank]

/-- The front `ps`, then `V^k 000 1^m`, m ≥ 3, and the rest. -/
def front (ps : List (Nat × Nat)) (c : SC) : Option (Cnt × Cnt × List It) :=
  match atLeft c, take (ones 11 ++ word ps) c.r with
  | true, some s =>
    let (k, s) := gather V s
    match take [O, O, O] s with
    | some s =>
      let (m, s) := gather [I] s
      if k.zero = false ∧ 3 ≤ m.c then some (k, m, s) else none
    | none => none
  | _, _ => none

theorem ev_three {v : Nat × Nat} {m : Cnt} (h : 3 ≤ m.c) : ∃ x, m.ev v = x + 3 := ⟨m.ev v - 3, by simp only [Cnt.ev]; omega⟩

theorem front_ok {ps c k m s} (h : front ps c = some (k, m, s)) (v) :
    ∃ x, m.ev v = x + 3 ∧ c.cfg v = shape 7 ps (k.ev v) x (den v blank s) := by
  unfold front at h
  split at h
  case h_2 => simp at h
  case h_1 s1 h1 h2 =>
  split at h; rename_i k' s2 h3
  split at h
  case h_2 => simp at h
  case h_1 s3 h4 =>
  split at h; rename_i m' s4 h5
  split at h
  case isFalse => simp at h
  case isTrue h6 =>
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨x, hx⟩ := ev_three (v := v) h6.2
  refine ⟨x, hx, ?_⟩
  simp only [atLeft, Bool.and_eq_true, beq_iff_eq] at h1
  simp only [SC.cfg, shape, den_zeros v _ h1.2, h1.1.1, take_ok h2, gather_ok v _ h3, take_ok h4, gather_ok v _ h5, hx, ← app_app]

def rounds (c : SC) : Option SC :=
  match front [(0, 2)] c with
  | some (k, m, s) => some ⟨[], lay (ones 11 ++ word [(0, 2)] ++ [O, O, O]) (mk [I] (m.add (k.mul 10)) s), .F⟩
  | none => none

theorem rounds_ok : Good rounds := by
  intro c c' h v
  unfold rounds at h
  split at h
  case h_2 => simp at h
  case h_1 k m s hs =>
  simp only [Option.some.injEq] at h; subst h
  obtain ⟨x, hx, e⟩ := front_ok hs v
  rw [e]
  refine reach_of (rounds_all _ _ _) rfl ?_
  simp only [shape, SC.cfg, den, den_lay, den_mk, Cnt.ev_add, Cnt.ev_mul, hx, rep_zero, ← app_app]
  rw [show x + 10 * k.ev v + 3 = x + 3 + k.ev v * 10 by omega]

def twelves (c : SC) : Option SC :=
  match front twelve c with
  | some (k, m, s) =>
    if k.a % 4 = 0 ∧ k.b % 4 = 0 ∧ 4 ≤ k.c then
      some ⟨[], lay (ones 11 ++ word twelve ++ copies (k.c % 4) V ++ [O, O, O]) (mk [I] (m.add (Cnt.mul ⟨k.c / 4, k.a / 4, k.b / 4⟩ 50)) s), .F⟩
    else none
  | none => none

theorem twelves_ok : Good twelves := by
  intro c c' h v
  unfold twelves at h
  split at h
  case h_2 => simp at h
  case h_1 k m s hs =>
  split at h
  case isFalse => simp at h
  case isTrue h4 =>
  simp only [Option.some.injEq] at h; subst h
  obtain ⟨x, hx, e⟩ := front_ok hs v
  have hk : k.ev v = 4 * (Cnt.ev v ⟨k.c / 4, k.a / 4, k.b / 4⟩) + k.c % 4 := by
    have h2 : 4 * (k.a / 4) = k.a := by omega
    have h3 : 4 * (k.b / 4) = k.b := by omega
    simp only [Cnt.ev, Nat.mul_add, ← Nat.mul_assoc, h2, h3]
    omega
  rw [e, hk]
  refine reach_of (twelve_all _ _ _ _) rfl ?_
  simp only [shape, SC.cfg, den, den_lay, den_mk, Cnt.ev_add, Cnt.ev_mul, hx, ← app_app, copies_ok]
  rw [show ∀ y, x + 50 * y + 3 = x + 3 + y * 50 by omega]

/-! ## The two loops in the middle -/

/-- The words on the left of a loop: `x`, then copies of `w`. -/
structure Lft where
  x : List Bool
  w : List Bool
  q : St
  nB : Nat
  nM : Nat

def lefts : List Lft := [⟨X, W, .D, 210, 300⟩, ⟨X ++ [O, I, I, I, I], W, .D, 170, 260⟩,
  ⟨[I, I, I, I, I, O, I, I, I, I, I], [O, I, I, I, I, I, O, I, I, I, I, I], .A, 130, 220⟩]

def Lft.checkB (y : Lft) : Bool :=
  goes false false y.nB ⟨cells (y.x ++ y.w), cells H ++ .k 0 V :: cells (V ++ [O, O, O, I, I]), y.q⟩
    (cells y.x) (cells H ++ .k 0 V :: cells (V ++ V ++ [O, O, O, I, I] ++ ones 5)) y.q

def Lft.checkM (y : Lft) : Bool :=
  goes false false y.nM ⟨cells (y.x ++ y.w), cells H ++ .k 0 V :: cells (V ++ [O, I, I, I, I]) ++ .k 1 V :: cells (V ++ [O, O, O, I, I, I]), y.q⟩
    (cells y.x) (cells H ++ .k 0 V :: cells (V ++ V ++ V ++ [O, I, I, I, I]) ++ .k 1 V :: cells ([O, O, O, I, I, I] ++ ones 5)) y.q

theorem lefts_ok : ∀ y ∈ lefts, y.checkB = true ∧ y.checkM = true := by decide +kernel

theorem Lft.loopB {y : Lft} (hy : y ∈ lefts) (L : Tape) : ∀ (n j : Nat) (R : Tape),
    Reach ⟨app y.x (rep n y.w L), app H (rep (j + 1) V (app [O, O, O, I, I] R)), y.q⟩
      ⟨app y.x L, app H (rep (j + 1 + n) V (app [O, O, O, I, I] (rep (n * 5) [I] R))), y.q⟩
  | 0, j, R => by simpa using Reach.refl _
  | n + 1, j, R => by
    have g := goes_ok (lefts_ok y hy).1 (fun _ => j) (rep n y.w L) R (by simp) (by simp)
    simp only [CrossRun.SC.cfg, tp_append, tp_cells, tp, ← app_app] at g
    have h := loopB hy L n (j + 1) (app (ones 5) R)
    rw [VRule.rep_one j, rep_succ n]
    refine .trans g ?_
    rw [← rep_two]
    rwa [show j + 1 + 1 + n = j + 1 + (n + 1) by omega, ← rep_ones, ← rep_add, show n * 5 + 5 = (n + 1) * 5 by omega] at h

theorem Lft.loopM {y : Lft} (hy : y ∈ lefts) (L : Tape) : ∀ (n i k : Nat) (R : Tape),
    Reach ⟨app y.x (rep n y.w L), app H (rep (i + 1) V (app [O, I, I, I, I] (rep (k + n) V (app [O, O, O, I, I, I] R)))), y.q⟩
      ⟨app y.x L, app H (rep (i + 1 + n * 2) V (app [O, I, I, I, I] (rep k V (app [O, O, O, I, I, I] (rep (n * 5) [I] R))))), y.q⟩
  | 0, i, k, R => by simpa using Reach.refl _
  | n + 1, i, k, R => by
    have g := goes_ok (lefts_ok y hy).2 (fun a => if a = 0 then i else k + n) (rep n y.w L) R (by simp) (by simp)
    simp only [CrossRun.SC.cfg, tp_append, tp_cells, tp, ← app_app, ite_true, Nat.one_ne_zero, ite_false] at g
    have h := loopM hy L n (i + 2) k (app (ones 5) R)
    rw [VRule.rep_one i, rep_succ n, ← Nat.add_assoc k n 1, VRule.rep_one (k + n)]
    refine .trans g ?_
    rw [← rep_two, ← VRule.rep_one]
    rwa [show i + 2 + 1 + n * 2 = i + 1 + (n + 1) * 2 by omega, ← rep_ones, ← rep_add, show n * 5 + 5 = (n + 1) * 5 by omega] at h

theorem two (m : Nat) (R : Tape) : app [O, O, O] (rep (2 + m) [I] R) = app [O, O, O, I, I] (rep m [I] R) := by
  rw [rep_add]; rfl

/-- `x w^n` on the left, `H V^i` on the right, i ≥ 1. -/
def mid (y : Lft) (c : SC) : Option (Cnt × List It × Cnt × List It) :=
  if c.q = y.q then
    match takeC H c.r, take y.x c.l with
    | some r, some l =>
      let (n, l) := gather y.w l
      let (i, r) := gather V r
      if n.zero = false ∧ 1 ≤ i.c then some (n, l, i, r) else none
    | _, _ => none
  else none

theorem mid_ok {y c n l i r} (h : mid y c = some (n, l, i, r)) (v) : ∃ j, i.ev v = j + 1 ∧
    c.cfg v = ⟨app y.x (rep (n.ev v) y.w (den v blank l)), app H (rep (j + 1) V (den v blank r)), y.q⟩ := by
  unfold mid at h
  split at h
  case isFalse => simp at h
  case isTrue hq =>
  split at h
  case h_2 => simp at h
  case h_1 r1 l1 h1 h2 =>
  split at h; rename_i n' l2 h3
  split at h; rename_i i' r2 h4
  split at h
  case isFalse => simp at h
  case isTrue h5 =>
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  have hj : i'.ev v = (i'.ev v - 1) + 1 := by have := h5.2; simp only [Cnt.ev]; omega
  refine ⟨i'.ev v - 1, hj, ?_⟩
  rw [← hj]
  simp only [SC.cfg, hq, takeC_ok h1, take_ok h2, gather_ok v _ h3, gather_ok v _ h4]

def midB (y : Lft) (c : SC) : Option SC :=
  match mid y c with
  | some (n, l, i, r) =>
    match take [O, O, O] r with
    | some r =>
      let (m, r) := gather [I] r
      if 2 ≤ m.c then some ⟨tidy (lay y.x l), tidy (lay H (mk V (i.add n) (lay [O, O, O] (mk [I] (m.add (n.mul 5)) r)))), y.q⟩ else none
    | none =>
      match take [O, I, I, I, I] r with
      | none => none
      | some r =>
      let (k, r) := gather V r
      match k.sub? n, take [O, O, O] r with
      | some k, some r =>
        let (m, r) := gather [I] r
        if 3 ≤ m.c then some ⟨tidy (lay y.x l), tidy (lay H (mk V (i.add (n.mul 2)) (lay [O, I, I, I, I] (mk V k
          (lay [O, O, O] (mk [I] (m.add (n.mul 5)) r)))))), y.q⟩ else none
      | _, _ => none
  | none => none

theorem midB_ok {y} (hy : y ∈ lefts) : Good (midB y) := by
  intro c c' h v
  unfold midB at h
  split at h
  case h_2 => simp at h
  case h_1 n l i r hm =>
  obtain ⟨j, hj, e⟩ := mid_ok hm v
  rw [e]
  split at h
  case h_1 r1 h1 =>
    split at h; rename_i m r2 h2
    split at h
    case isFalse => simp at h
    case isTrue h3 =>
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x, hx⟩ : ∃ x, m.ev v = 2 + x := ⟨m.ev v - 2, by simp only [Cnt.ev]; omega⟩
    refine reach_of (y.loopB hy (den v blank l) (n.ev v) j (rep x [I] (den v blank r2))) ?_ ?_
    · rw [take_ok h1, gather_ok v _ h2, hx, two]
    · simp only [SC.cfg, den_tidy, den_lay, den_mk, Cnt.ev_add, Cnt.ev_mul, hj, hx]
      rw [← rep_add, Nat.add_comm (n.ev v * 5) x, Nat.add_assoc 2 x, two]
  case h_2 =>
    split at h
    case h_1 => simp at h
    case h_2 r1 h1 =>
    split at h; rename_i k r2 h2
    split at h
    case h_2 => simp at h
    case h_1 d r3 h3 h4 =>
    split at h; rename_i m r4 h5
    split at h
    case isFalse => simp at h
    case isTrue h6 =>
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x, hx⟩ : ∃ x, m.ev v = x + 3 := ⟨m.ev v - 3, by simp only [Cnt.ev]; omega⟩
    refine reach_of (y.loopM hy (den v blank l) (n.ev v) j (d.ev v) (rep x [I] (den v blank r4))) ?_ ?_
    · rw [take_ok h1, gather_ok v _ h2, take_ok h4, gather_ok v _ h5, hx, three, Cnt.ev_sub h3]
    · simp only [SC.cfg, den_tidy, den_lay, den_mk, Cnt.ev_add, Cnt.ev_mul, hj, hx]
      rw [← rep_add, show n.ev v * 5 + x = x + n.ev v * 5 by omega, show x + 3 + n.ev v * 5 = x + n.ev v * 5 + 3 by omega, three]

/-! ## The run -/

def move (c : SC) : Option SC :=
  if atLeft c then (rounds c).or ((twelves c).or (plain c))
  else
    match c.q with
    | .D | .A => (lefts.findSome? (midB · c)).or (plain c)
    | _ => plain c

theorem move_ok : Good move := by
  intro c c' h v
  have hl : Good fun c => (lefts.findSome? (midB · c)).or (plain c) :=
    Good.or (fun c c' h v => by
      obtain ⟨y, hy, h⟩ := List.exists_of_findSome?_eq_some h
      exact midB_ok hy _ _ h v) plain_ok
  unfold move at h
  split at h
  · exact (rounds_ok.or (twelves_ok.or plain_ok)) _ _ h v
  · split at h
    · exact hl _ _ h v
    · exact hl _ _ h v
    · exact plain_ok _ _ h v

/-- Moves until `stop` finds something at the left end. -/
def run {α : Type} (stop : SC → Option α) : Nat → SC → Option (α × SC)
  | 0, _ => none
  | f + 1, c =>
    match (if atLeft c then stop c else none) with
    | some a => some (a, c)
    | none =>
      match move c with
      | some c => run stop f c
      | none => none

theorem run_ok {α : Type} {stop : SC → Option α} : ∀ {f c a c'}, run stop f c = some (a, c') →
    stop c' = some a ∧ atLeft c' = true ∧ ∀ v, Reach (c.cfg v) (c'.cfg v)
  | 0, c, a, c', h => by simp [run] at h
  | f + 1, c, a, c', h => by
    simp only [run] at h
    split at h
    · next hs =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      split at hs
      · next hl => exact ⟨hs, hl, fun v => .refl _⟩
      · simp at hs
    · split at h
      · next hm =>
        obtain ⟨h1, hl, h2⟩ := run_ok h
        exact ⟨h1, hl, fun v => .trans (move_ok _ _ hm v) (h2 v)⟩
      · simp at h

end H180047.CountRun
