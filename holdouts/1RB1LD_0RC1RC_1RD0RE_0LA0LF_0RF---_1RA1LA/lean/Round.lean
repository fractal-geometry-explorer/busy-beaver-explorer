import Phase
import TM.RSim

/-!
# One round of 1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA, for every length of the body

A round starts at `start n Z`: `Z (110)^n 01 A> 0^inf`.  `round bot s r` runs one round on the top blocks `s` of the zone
with `n = N + r + 8 x`, `x` a variable: the growth and the stall phase are jumped over with `growth_phase` and
`stall_phase` (`Phase.lean`), everything else is run step by step or by crossing a repeated word, with counts `a + b x`.
Every move carries its proof, so `round bot s r = .ok u a _` gives the round for every `x` and every tape beyond `s`
(blank tape if `bot`).  `need` means that the head left `s`.
-/

namespace H179721
namespace Rd

open TM

/-- The count `a + b x`. -/
structure Cnt where
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

def Cnt.ev (x : Nat) (n : Cnt) : Nat := n.a + n.b * x

abbrev Side := List (List Bool × Cnt)

def dn (x : Nat) (B : Tape) : Side → Tape
  | [] => B
  | (w, n) :: t => rep (n.ev x) w (dn x B t)

structure SC where
  ll : List Bool
  L : Side
  rr : List Bool
  R : Side
  q : St

def SC.den (x : Nat) (B : Tape) (c : SC) : Config := ⟨app c.ll (dn x B c.L), app c.rr (dn x blank c.R), c.q⟩

/-- `c` leads to `c'` for every `x` and every tape `B` beyond the zone (blank if `bot`). -/
def OK (bot : Bool) (c c' : SC) : Prop :=
  ∀ x B, (bot = true → B = blank) → ∃ t, steps t (c.den x B) = some (c'.den x B)

theorem OK.trans {bot : Bool} {c c' c'' : SC} (h : OK bot c c') (h' : OK bot c' c'') : OK bot c c'' := fun x B hB => by
  obtain ⟨t, ht⟩ := h x B hB
  obtain ⟨t', ht'⟩ := h' x B hB
  exact ⟨t + t', steps_seq H179721.trans ht ht'⟩

theorem OK.of_eq {bot : Bool} {c c' : SC} (h : ∀ x B, (bot = true → B = blank) → c.den x B = c'.den x B) : OK bot c c' :=
  fun x B hB => ⟨0, by rw [h x B hB]; rfl⟩

abbrev Mv (bot : Bool) (c : SC) := { c' : SC // OK bot c c' }

/-! ## Moves -/

def dropBlank (l : List Bool) : List Bool := (l.reverse.dropWhile (· == false)).reverse

theorem app_dropBlank (l : List Bool) : app (dropBlank l) blank = app l blank := by
  have key : ∀ r : List Bool, app (r.dropWhile (· == false)).reverse blank = app r.reverse blank := by
    intro r
    induction r with
    | nil => rfl
    | cons a t ih =>
      cases a with
      | true => rfl
      | false =>
        rw [List.dropWhile_cons_of_pos (by rfl), ih, List.reverse_cons, ← app_app]
        simp [app_cons, cons_false_blank]
  have := key l.reverse
  simpa [dropBlank] using this

def clean (s : Side) : Side := s.filter fun i => decide (i.2 ≠ ⟨0, 0⟩)

theorem clean_eq (x : Nat) (B : Tape) : ∀ s : Side, dn x B (clean s) = dn x B s
  | [] => rfl
  | (w, n) :: t => by
    unfold clean
    by_cases h : n = ⟨0, 0⟩
    · subst h
      simp only [List.filter, ne_eq, not_true_eq_false, decide_false]
      exact (clean_eq x B t).trans (by simp [dn, Cnt.ev])
    · simp only [List.filter, ne_eq, h, not_false_eq_true, decide_true]
      simp only [dn]
      rw [← clean_eq x B t]; rfl

/-- Forget written zeros at the right end. -/
def mNorm (bot : Bool) (c : SC) : Mv bot c :=
  match h : clean c.R with
  | [] => ⟨{ c with rr := dropBlank c.rr, R := [] }, OK.of_eq fun x B _ => by
      have := clean_eq x blank c.R; rw [h] at this
      simp only [SC.den, ← this, dn, app_dropBlank]⟩
  | [(w, n)] => if h1 : n = ⟨1, 0⟩ ∧ c.rr = [] then ⟨{ c with rr := dropBlank w, R := [] }, OK.of_eq fun x B _ => by
      have := clean_eq x blank c.R; rw [h, h1.1] at this
      simp only [SC.den, ← this, h1.2, dn, app_nil, app_dropBlank, Cnt.ev, Nat.zero_mul, Nat.add_zero]; simp⟩
    else ⟨c, OK.of_eq fun _ _ _ => rfl⟩
  | _ => ⟨c, OK.of_eq fun _ _ _ => rfl⟩

def mPlain (bot : Bool) (c : SC) : Mv bot c :=
  let r := RS.runBuf2 trans 1000000000000 c.ll c.rr c.q 0
  ⟨⟨r.1, c.L, r.2.1, c.R, r.2.2.1⟩, fun x B _ => ⟨r.2.2.2, by
    have h := (RS.runBuf_spec trans 1000000000000 (c.ll, c.rr, c.q) 0).2
    simp only [Nat.sub_zero] at h
    have := bsteps_spec trans _ h (dn x B c.L) (dn x blank c.R)
    simp only [r, RS.runBuf2_eq]
    simpa [SC.den] using this⟩⟩

theorem ev_pred (x : Nat) (n : Cnt) (h : 1 ≤ n.a) : n.ev x = Cnt.ev x ⟨n.a - 1, n.b⟩ + 1 := by
  simp only [Cnt.ev]; omega

theorem dn_zero (x : Nat) (B : Tape) (w : List Bool) (t : Side) : dn x B ((w, ⟨0, 0⟩) :: t) = dn x B t := by
  simp [dn, Cnt.ev]

theorem dn_one (x : Nat) (B : Tape) (w : List Bool) (t : Side) : dn x B ((w, ⟨1, 0⟩) :: t) = app w (dn x B t) := by
  simp [dn, Cnt.ev]

theorem dn_unroll (x : Nat) (B : Tape) (w : List Bool) (n : Cnt) (h : 1 ≤ n.a) (t : Side) :
    dn x B ((w, n) :: t) = app w (dn x B ((w, ⟨n.a - 1, n.b⟩) :: t)) := by
  simp only [dn]; rw [ev_pred x n h]; rfl

/-- One item of the left side into the empty left buffer. -/
def mFetchL (bot : Bool) (c : SC) : Option (Mv bot c) :=
  if hl : c.ll = [] then
    match hL : c.L with
    | [] => if hb : bot = true then some ⟨{ c with ll := [false], L := [] }, OK.of_eq fun x B hB => by
          simp only [SC.den, hl, hL, dn, app_nil, app_cons, hB hb, cons_false_blank]⟩ else none
    | (w, n) :: t =>
      if h0 : n = ⟨0, 0⟩ then some ⟨{ c with L := t }, OK.of_eq fun x B _ => by simp only [SC.den, hl, hL, h0, dn_zero]⟩
      else if h : 1 ≤ n.a then some ⟨{ c with ll := w, L := (w, ⟨n.a - 1, n.b⟩) :: t }, OK.of_eq fun x B _ => by
          simp only [SC.den, hl, hL, app_nil, dn_unroll x B w n h]⟩
      else none
  else none

def mFetchR (bot : Bool) (c : SC) : Option (Mv bot c) :=
  if hl : c.rr = [] then
    match hL : c.R with
    | [] => some ⟨{ c with rr := [false], R := [] }, OK.of_eq fun x B _ => by
          simp only [SC.den, hl, hL, dn, app_nil, app_cons, cons_false_blank]⟩
    | (w, n) :: t =>
      if h0 : n = ⟨0, 0⟩ then some ⟨{ c with R := t }, OK.of_eq fun x B _ => by simp only [SC.den, hl, hL, h0, dn_zero]⟩
      else if h : 1 ≤ n.a then some ⟨{ c with rr := w, R := (w, ⟨n.a - 1, n.b⟩) :: t }, OK.of_eq fun x B _ => by
          simp only [SC.den, hl, hL, app_nil, dn_unroll x blank w n h]⟩
      else none
  else none

theorem dn_split (x : Nat) (B : Tape) (w : List Bool) (n : Cnt) (P : Nat) (hb : n.b % P = 0) (t : Side) :
    dn x B ((w, n) :: t) = rep (Cnt.ev x ⟨n.a / P, n.b / P⟩) (RS.flat P w) (dn x B ((w, ⟨n.a % P, 0⟩) :: t)) := by
  simp only [dn]
  rw [← RS.rep_mul_flat, ← rep_add]
  congr 1
  simp only [Cnt.ev, Nat.zero_mul, Nat.add_zero]
  have h1 := Nat.div_add_mod n.a P
  have h2 : n.b = n.b / P * P := by have := Nat.div_add_mod n.b P; rw [hb, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
  have h3 : n.b * x = n.b / P * x * P := by conv => lhs; rw [h2]
                                            rw [Nat.mul_right_comm]
  rw [h3, Nat.add_mul]
  have h4 : n.a / P * P = P * (n.a / P) := Nat.mul_comm _ _
  omega

theorem app_take_drop (k : Nat) (l : List Bool) (s : Tape) : app l s = app (l.take k) (app (l.drop k) s) := by
  rw [app_app, List.take_append_drop]

/-- Cross the first item of the right side with `k` cells of the left buffer travelling along, `P` copies at a time. -/
def mCrossR (bot : Bool) (c : SC) (k P : Nat) : Option (Mv bot c) :=
  if hl : c.rr = [] then
    match hR : c.R with
    | [] => none
    | (w, n) :: t =>
      if hb : n.b % P = 0 then
        let u := c.ll.take k
        let r := RS.runBuf2 trans 64 u (RS.flat P w) c.q 0
        let v := r.1.drop u.length
        if h : bsteps trans r.2.2.2 (u, RS.flat P w, c.q) = some (u ++ v, [], c.q) then
          some ⟨⟨u, (v, ⟨n.a / P, n.b / P⟩) :: (c.ll.drop k, ⟨1, 0⟩) :: c.L, [], (w, ⟨n.a % P, 0⟩) :: t, c.q⟩, fun x B _ =>
            ⟨_, by
              have hc := cross_r trans (s := r.2.2.2) (q := c.q) (u := u) (w := RS.flat P w) (v := v)
                (fun L R => by have := bsteps_spec trans _ h L R; simpa [← app_app] using this)
                (Cnt.ev x ⟨n.a / P, n.b / P⟩) (app (c.ll.drop k) (dn x B c.L)) (dn x blank ((w, ⟨n.a % P, 0⟩) :: t))
              simp only [SC.den, hl, hR, app_nil]
              rw [dn_split x blank w n P hb t, app_take_drop k c.ll]
              rw [show dn x B ((v, ⟨n.a / P, n.b / P⟩) :: (c.ll.drop k, ⟨1, 0⟩) :: c.L)
                = rep (Cnt.ev x ⟨n.a / P, n.b / P⟩) v (app (c.ll.drop k) (dn x B c.L)) by rw [← dn_one]; rfl]
              exact hc⟩⟩
        else none
      else none
  else none

def mCrossL (bot : Bool) (c : SC) (k P : Nat) : Option (Mv bot c) :=
  if hl : c.ll = [] then
    match hR : c.L with
    | [] => none
    | (w, n) :: t =>
      if hb : n.b % P = 0 then
        let u := c.rr.take k
        let r := RS.runBuf2 trans 64 (RS.flat P w) u c.q 0
        let v := r.2.1.drop u.length
        if h : bsteps trans r.2.2.2 (RS.flat P w, u, c.q) = some ([], u ++ v, c.q) then
          some ⟨⟨[], (w, ⟨n.a % P, 0⟩) :: t, u, (v, ⟨n.a / P, n.b / P⟩) :: (c.rr.drop k, ⟨1, 0⟩) :: c.R, c.q⟩, fun x B _ =>
            ⟨_, by
              have hc := cross_l trans (s := r.2.2.2) (q := c.q) (u := u) (w := RS.flat P w) (v := v)
                (fun L R => by have := bsteps_spec trans _ h L R; simpa [← app_app] using this)
                (Cnt.ev x ⟨n.a / P, n.b / P⟩) (dn x B ((w, ⟨n.a % P, 0⟩) :: t)) (app (c.rr.drop k) (dn x blank c.R))
              simp only [SC.den, hl, hR, app_nil]
              rw [dn_split x B w n P hb t, app_take_drop k c.rr]
              rw [show dn x blank ((v, ⟨n.a / P, n.b / P⟩) :: (c.rr.drop k, ⟨1, 0⟩) :: c.R)
                = rep (Cnt.ev x ⟨n.a / P, n.b / P⟩) v (app (c.rr.drop k) (dn x blank c.R)) by rw [← dn_one]; rfl]
              exact hc⟩⟩
        else none
      else none
  else none

/-! ## The left side as `pre w^n post` -/

/-- Constant items in front, written out. -/
def spill : Side → List Bool × Side
  | [] => ([], [])
  | (w, n) :: t => if n.b = 0 then let r := spill t; (RS.flat n.a w ++ r.1, r.2) else ([], (w, n) :: t)

theorem spill_eq (x : Nat) (B : Tape) : ∀ s : Side, dn x B s = app (spill s).1 (dn x B (spill s).2)
  | [] => rfl
  | (w, n) :: t => by
    unfold spill
    split
    · rename_i h
      simp only [dn, ← app_app]
      rw [← spill_eq x B t, RS.app_flat]
      simp [Cnt.ev, h]
    · rfl

structure PW where
  pre : List Bool   -- last cell first
  w : List Bool
  n : Cnt
  post : List Bool

def PW.den (x : Nat) (B : Tape) (p : PW) : Tape := app p.pre.reverse (rep (p.n.ev x) p.w (app p.post B))

abbrev PEq (p p' : PW) : Prop := ∀ x B, p.den x B = p'.den x B

theorem rot (n : Nat) (a : Bool) (w : List Bool) (s : Tape) : cons a (rep n (w ++ [a]) s) = rep n (a :: w) (cons a s) := by
  have := rep_rotate n [a] (w ++ [a]) (a :: w) (by simp) s
  simpa using this

/-- Move the run one cell towards the head, as long as possible. -/
def near : Nat → (p : PW) → { p' : PW // PEq p p' }
  | 0, p => ⟨p, fun _ _ => rfl⟩
  | f + 1, p =>
    match hp : p.pre with
    | [] => ⟨p, fun _ _ => rfl⟩
    | a :: pr =>
      if h : p.w = p.w.dropLast ++ [a] then
        let r := near f ⟨pr, a :: p.w.dropLast, p.n, a :: p.post⟩
        ⟨r.1, fun x B => by
          rw [← r.2 x B]
          simp only [PW.den, hp, List.reverse_cons, ← app_app, app_cons, app_nil]
          rw [h, rot]; simp⟩
      else ⟨p, fun _ _ => rfl⟩

/-- One cell away from the head. -/
def far (p : PW) : Option { p' : PW // PEq p p' } :=
  match hw : p.w, hq : p.post with
  | a :: w, b :: q =>
    if h : a = b then some ⟨⟨a :: p.pre, w ++ [a], p.n, q⟩, fun x B => by
      simp only [PW.den, hw, hq, List.reverse_cons, ← app_app, app_cons, app_nil]
      rw [rot, h]⟩
    else none
  | _, _ => none

/-- The left side of `c` as a `PW`. -/
def toPW (c : SC) : Option { p : PW // ∀ x B, app c.ll (dn x B c.L) = p.den x B } :=
  match h1 : (spill c.L).2 with
  | (w, n) :: t =>
    if h2 : (spill t).2 = [] then
      some ⟨⟨(c.ll ++ (spill c.L).1).reverse, w, n, (spill t).1⟩, fun x B => by
        rw [spill_eq x B c.L, h1]
        simp only [PW.den, List.reverse_reverse, ← app_app, dn]
        rw [spill_eq x B t, h2]; rfl⟩
    else none
  | [] => none

/-! ## Phases -/

abbrev lits (l : List Bool) : List Bool × Cnt := (l, ⟨1, 0⟩)

theorem scfg_den (n j : Nat) (L : Tape) :
    scfg n j L = ⟨app [true, true, true, false, true, true] (rep j T3 (rep n U L)), blank, .D⟩ := rfl

/-- The stall phase, for a configuration in the shape of `scfg`. -/
def mStall (bot : Bool) (c : SC) (p : PW) (hp : ∀ x B, app c.ll (dn x B c.L) = p.den x B) : Option (Mv bot c) :=
  let j := (p.pre.length - 6) / 3
  if h : c.q = .D ∧ c.rr = [] ∧ c.R = [] ∧ p.w = U ∧ p.n.b % 4 = 0
      ∧ p.pre.reverse = [true, true, true, false, true, true] ++ RS.flat j T3 then
    some ⟨⟨[true, true, true, false, true, true], [(T3, ⟨j + 4 * (p.n.a / 4), p.n.b⟩), (U, ⟨p.n.a % 4, 0⟩), lits p.post], [], [], .D⟩,
      fun x B _ => by
        obtain ⟨hq, hr, hR, hw, hb, hpre⟩ := h
        obtain ⟨t, ht⟩ := stall_phase (p.n.a / 4 + p.n.b / 4 * x) (p.n.a % 4) j (app p.post B)
        refine ⟨t, ?_⟩
        have e1 : c.den x B = scfg (p.n.a % 4 + 4 * (p.n.a / 4 + p.n.b / 4 * x)) j (app p.post B) := by
          simp only [SC.den, hp x B, hq, hr, hR, PW.den, hpre, hw, scfg_den, ← app_app, RS.app_flat, dn, app_nil]
          congr 5
          simp only [Cnt.ev]
          have h1 := Nat.div_add_mod p.n.a 4
          have h2 : p.n.b * x = 4 * (p.n.b / 4 * x) := by
            rw [← Nat.mul_assoc]; congr 1; omega
          omega
        rw [e1, ht]
        simp only [SC.den, scfg_den, dn, app_nil]
        have e2 : j + 4 * (p.n.a / 4 + p.n.b / 4 * x) = Cnt.ev x ⟨j + 4 * (p.n.a / 4), p.n.b⟩ := by
          simp only [Cnt.ev]
          have h2 : p.n.b * x = 4 * (p.n.b / 4 * x) := by
            rw [← Nat.mul_assoc]; congr 1; omega
          omega
        rw [e2]
        simp [Cnt.ev]⟩
  else none

/-- The start of a round: `Z (110)^n 01 A> 0^inf`. -/
def start (n : Nat) (Z : Tape) : Config := ⟨app [true, false] (rep n U Z), blank, .A⟩

/-- The cells of a list of blocks, from the right end of the zone: a 0 and `x` ones for each block. -/
def cells : List Nat → List Bool
  | [] => []
  | x :: t => false :: (List.replicate x true ++ cells t)

def blocks : List Bool → List Nat
  | [] => []
  | false :: t => ((t.takeWhile id).length) :: blocks (t.dropWhile id)
  | true :: t => blocks t
termination_by l => l.length
decreasing_by
  · have := (List.dropWhile_sublist (l := t) id).length_le
    simp; omega
  · simp

def strip2 : List Nat → Nat → List Nat × Nat
  | 2 :: t, n => strip2 t (n + 1)
  | l, n => (l, n)

theorem strip2_eq (x k : Nat) (B : Tape) : ∀ (l : List Nat) (n : Nat),
    rep (n + k * x) U (app (cells l) B) = rep ((strip2 l n).2 + k * x) U (app (cells (strip2 l n).1) B) := by
  intro l
  induction l with
  | nil => intro n; rfl
  | cons a t ih =>
    intro n
    by_cases h : a = 2
    · subst h
      simp only [strip2]
      rw [← ih (n + 1), show n + 1 + k * x = n + k * x + 1 by omega, ← rep_app_comm]
      rfl
    · have e : strip2 (a :: t) n = (a :: t, n) := by
        unfold strip2; split
        · rename_i h1; injection h1 with h2; exact absurd h2 h
        · rfl
      rw [e]

/-- What is left at the end of a round. -/
inductive Out (bot : Bool) (P : Nat → Tape → Config) where
  | ok (u : List Nat) (a : Nat) (h : ∀ x B, (bot = true → B = blank) →
      ∃ t, steps t (P x B) = some (start (a + 12 * x) (app (cells u) B)))
  | need
  | halt
  | stuck (why : String)

def finish (bot : Bool) (c : SC) (p : PW) (hp : ∀ x B, app c.ll (dn x B c.L) = p.den x B) :
    Option (Out bot (fun x B => c.den x B)) :=
  let post := if bot then dropBlank p.post else p.post
  let bl := blocks post
  if h : c.q = .A ∧ c.rr = [] ∧ c.R = [] ∧ p.w = U ∧ p.n.b = 12 ∧ p.pre = [false, true] ∧ cells bl = post
      ∧ (bot = true → post ++ List.replicate (p.post.length - post.length) false = p.post) then
    let r := strip2 bl p.n.a
    some (.ok r.1 r.2 fun x B hB => ⟨0, by
      obtain ⟨hq, hr, hR, hw, hb, hpre, hc, hz⟩ := h
      have e : app p.post B = app (cells bl) B := by
        rw [hc]
        cases bot with
        | false => simp [post]
        | true => rw [← hz rfl, hB rfl, RS.app_append_false_blank]
      simp only [SC.den, hp x B, hq, hr, hR, PW.den, hpre, hw, hb, start, dn, app_nil, e, Cnt.ev]
      rw [strip2_eq x 12 B bl p.n.a]
      rfl⟩)
  else none

/-! ## Running -/

def firstSome {α : Type} (l : List (Unit → Option α)) : Option α :=
  match l with
  | [] => none
  | f :: t => match f () with
    | some a => some a
    | none => firstSome t

def Out.pre {bot : Bool} {c c' : SC} (h : OK bot c c') :
    Out bot (fun x B => c'.den x B) → Out bot (fun x B => c.den x B)
  | .ok u a h' => .ok u a fun x B hB => by
      obtain ⟨t, ht⟩ := h x B hB
      obtain ⟨t', ht'⟩ := h' x B hB
      exact ⟨t + t', steps_seq H179721.trans ht ht'⟩
  | .need => .need
  | .halt => .halt
  | .stuck w => .stuck w

/-- At the front (blank to the right): the end of the round, or the stall phase, if the shape fits. -/
def front (bot : Bool) (c : SC) : Option (Out bot (fun x B => c.den x B) ⊕ Mv bot c) :=
  match toPW c with
  | none => none
  | some p =>
    let p0 := near p.1.pre.length p.1
    let rec go : Nat → (p : PW) → (∀ x B, app c.ll (dn x B c.L) = p.den x B) → Option (Out bot (fun x B => c.den x B) ⊕ Mv bot c)
      | 0, _, _ => none
      | f + 1, p, hp =>
        match finish bot c p hp with
        | some o => some (.inl o)
        | none =>
          match mStall bot c p hp with
          | some m => some (.inr m)
          | none =>
            match far p with
            | some p' => go f p'.1 fun x B => (hp x B).trans (p'.2 x B)
            | none => none
    go 4 p0.1 fun x B => (p.2 x B).trans (p0.2 x B)

def tries : List (Nat × Nat) :=
  [1, 2, 4].flatMap fun P => (List.range 9).map fun k => (k, P)

def crossAny {α : Type} (f : Nat → Nat → Option α) : List (Nat × Nat) → Option α
  | [] => none
  | (k, P) :: t => match f k P with
    | some a => some a
    | none => crossAny f t

/-- Worth crossing (rather than writing out)? -/
def big : Side → Bool
  | [] => false
  | (_, n) :: _ => decide (n.b ≠ 0) || decide (6 ≤ n.a)

def bs (l : List Bool) : String := String.ofList (l.map fun b => if b then '1' else '0')

def shw (c : SC) : String :=
  s!"{bs c.ll} | {c.L.map fun (w, n) => (bs w, n.a, n.b)} <{repr c.q}> {bs c.rr} | {c.R.map fun (w, n) => (bs w, n.a, n.b)}"

def run (bot : Bool) : Nat → (c : SC) → Out bot (fun x B => c.den x B)
  | 0, _ => .stuck "fuel"
  | f + 1, c =>
    let m0 := mPlain bot c
    let m1 := mNorm bot m0.1
    let m : Mv bot c := ⟨m1.1, m0.2.trans m1.2⟩
    let d := m.1
    if m0.1.rr.isEmpty && !d.rr.isEmpty then (run bot f d).pre m.2 else
    match (if d.rr.isEmpty && d.R.isEmpty then front bot d else none) with
    | some (.inl o) => o.pre m.2
    | some (.inr m') => (run bot f m'.1).pre (m.2.trans m'.2)
    | none =>
      if m0.1.rr.isEmpty then
        match (if big d.R then crossAny (mCrossR bot d) tries else none) with
        | some m' => (run bot f m'.1).pre (m.2.trans m'.2)
        | none => match mFetchR bot d with
          | some m' => (run bot f m'.1).pre (m.2.trans m'.2)
          | none => .stuck ("right " ++ shw d)
      else if (trans d.q (d.rr.headD false)).isNone then .halt
      else
        match (if big d.L then crossAny (mCrossL bot d) tries else none) with
        | some m' => (run bot f m'.1).pre (m.2.trans m'.2)
        | none => match mFetchL bot d with
          | some m' => (run bot f m'.1).pre (m.2.trans m'.2)
          | none => if d.L.isEmpty then .need else .stuck ("left " ++ shw d)

/-! ## A round -/

/-- The least length of the body used. -/
abbrev N : Nat := 168

/-- After the growth phase. -/
def grown (s : List Nat) (r : Nat) : SC :=
  ⟨[true, false, false, true, true], [(T3, ⟨6 * ((N + r - 1) / 4), 12⟩), (U, ⟨(N + r - 1) % 4, 0⟩), lits (cells s)], [], [], .A⟩

theorem growth_pos (i n j : Nat) (L : Tape) (hi : 1 ≤ i) :
    ∃ t, 1 ≤ t ∧ steps t (gcfg (n + 4 * i) j L) = some (gcfg n (j + 6 * i) L) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨t, ht⟩ := growth_phase k n (j + 6) L
  refine ⟨32 * j + 186 + t, by omega, ?_⟩
  have h1 := growth_step (n + 4 * k) j L
  rw [show n + 4 * (k + 1) = n + 4 * k + 4 by omega, show j + 6 * (k + 1) = j + 6 + 6 * k by omega]
  exact steps_seq trans h1 ht

theorem start_gcfg (n : Nat) (Z : Tape) : start (n + 1) Z = gcfg n 0 Z := rfl

theorem start_grown (s : List Nat) (r x : Nat) (B : Tape) :
    ∃ t, 1 ≤ t ∧ steps t (start (N + r + 8 * x) (app (cells s) B)) = some ((grown s r).den x B) := by
  obtain ⟨t, h1, ht⟩ := growth_pos ((N + r - 1) / 4 + 2 * x) ((N + r - 1) % 4) 0 (app (cells s) B) (by simp only [N]; omega)
  refine ⟨t, h1, ?_⟩
  have e : N + r + 8 * x = (N + r - 1) % 4 + 4 * ((N + r - 1) / 4 + 2 * x) + 1 := by simp only [N]; omega
  rw [e, start_gcfg, ht]
  have e2 : 0 + 6 * ((N + r - 1) / 4 + 2 * x) = Cnt.ev x ⟨6 * ((N + r - 1) / 4), 12⟩ := by simp only [Cnt.ev]; omega
  rw [e2]
  simp [SC.den, grown, gcfg, dn, lits, Cnt.ev]

/-- One round on the top blocks `s` with `n = N + r + 8 x`. -/
def round (bot : Bool) (s : List Nat) (r : Nat) : Out bot (fun x B => (grown s r).den x B) := run bot 100000 (grown s r)

def Out.val {bot P} : Out bot P → String ⊕ (List Nat × Nat)
  | .ok u a _ => .inr (u, a)
  | .need => .inl "need"
  | .halt => .inl "halt"
  | .stuck w => .inl w

theorem round_ok {bot : Bool} {s : List Nat} {r : Nat} {u : List Nat} {a : Nat}
    (h : (round bot s r).val = .inr (u, a)) (x : Nat) (B : Tape) (hB : bot = true → B = blank) :
    ∃ t, 1 ≤ t ∧ steps t (start (N + r + 8 * x) (app (cells s) B)) = some (start (a + 12 * x) (app (cells u) B)) := by
  cases e : round bot s r with
  | ok u' a' h' =>
    rw [e] at h
    simp only [Out.val, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨t, h1, ht⟩ := start_grown s r x B
    obtain ⟨t', ht'⟩ := h' x B hB
    exact ⟨t + t', by omega, steps_seq trans ht ht'⟩
  | need => rw [e] at h; cases h
  | halt => rw [e] at h; cases h
  | stuck w => rw [e] at h; cases h

end Rd
end H179721
