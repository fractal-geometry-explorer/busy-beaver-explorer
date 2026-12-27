import Machine

/-!
# A checked simulator for tapes with blocks of any size

A side of the tape is a list of literal cells and blocks `v w a i`: the word `w` repeated `a + x i` times, where `x i` is a
size left open.  `adv` makes one move: a machine step on literal cells, or the crossing of a whole block, allowed when
one copy of `w` is crossed in a way that repeats (`cross_l`, `cross_r`).  If a block has to be entered instead, one of the `a`
copies is unrolled; with `a = 0` the simulator gives up.  `norm` only re-brackets.

`go_reach` and `goHalt_halts`: what the simulator computes is a run of the machine for **every** choice of the sizes `x`.
Which moves are tried is unproved code; a bad choice can only make it give up.  Taken from `Sizes.lean` of
1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---, with other stopping rules.
-/

namespace H65987
namespace Sizes

open TM

inductive It where
  | c (b : Bool)
  | v (w : List Bool) (a i : Nat)
  deriving DecidableEq, Repr

abbrev Side := List It

/-- The tape a side stands for, with sizes `x`; blank beyond its end. -/
def den (x : Nat → Nat) : Side → Tape
  | [] => blank
  | .c b :: s => cons b (den x s)
  | .v w a i :: s => rep (a + x i) w (den x s)

def lits (w : List Bool) (s : Side) : Side := w.map .c ++ s

theorem den_lits (x : Nat → Nat) (w : List Bool) (s : Side) : den x (lits w s) = app w (den x s) := by
  induction w with
  | nil => rfl
  | cons b w ih => show cons b (den x (lits w s)) = _; rw [ih]; rfl

/-- The first cell. -/
def pop : Side → Option (Bool × Side)
  | [] => some (false, [])
  | .c b :: s => some (b, s)
  | .v (b :: w) (a + 1) i :: s => some (b, lits w (.v (b :: w) a i :: s))
  | _ => none

theorem pop_spec {x : Nat → Nat} {s s' : Side} {b : Bool} (h : pop s = some (b, s')) :
    den x s = cons b (den x s') := by
  unfold pop at h
  split at h
  · simp at h; obtain ⟨rfl, rfl⟩ := h; exact cons_false_blank.symm
  · simp at h; obtain ⟨rfl, rfl⟩ := h; rfl
  · rename_i b' w a i s0
    simp at h; obtain ⟨rfl, rfl⟩ := h
    rw [den_lits]
    simp only [den]
    rw [show a + 1 + x i = (a + x i) + 1 by omega]; rfl
  · cases h

/-- The first `j` cells, all literal. -/
def peel : Nat → Side → Option (List Bool × Side)
  | 0, s => some ([], s)
  | j + 1, .c b :: s =>
    match peel j s with
    | some (u, s') => some (b :: u, s')
    | none => none
  | j + 1, [] =>
    match peel j [] with
    | some (u, s') => some (false :: u, s')
    | none => none
  | _, _ => none

theorem peel_spec {x : Nat → Nat} : ∀ {j : Nat} {s s' : Side} {u : List Bool}, peel j s = some (u, s') →
    den x s = app u (den x s')
  | 0, s, s', u, h => by simp [peel] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | j + 1, .c b :: s, s', u, h => by
    simp only [peel] at h
    cases e : peel j s with
    | none => rw [e] at h; cases h
    | some p =>
      obtain ⟨u', s''⟩ := p
      rw [e] at h; simp at h; obtain ⟨rfl, rfl⟩ := h
      simp only [den, app_cons, peel_spec e]
  | j + 1, [], s', u, h => by
    simp only [peel] at h
    cases e : peel j [] with
    | none => rw [e] at h; cases h
    | some p =>
      obtain ⟨u', s''⟩ := p
      rw [e] at h; simp at h; obtain ⟨rfl, rfl⟩ := h
      rw [app_cons, ← peel_spec e]; exact cons_false_blank.symm
  | j + 1, .v _ _ _ :: _, _, _, h => by simp [peel] at h

/-! ## One copy of a block between two unknown tapes -/

/-- Run on finite words until `stop`; `none` if the head leaves them or the fuel runs out. -/
def fin (stop : List Bool → List Bool → St → Bool) : Nat → List Bool → List Bool → St → Option (List Bool × List Bool)
  | 0, _, _, _ => none
  | f + 1, l, r, q =>
    if stop l r q then some (l, r) else
    match r with
    | [] => none
    | b :: r' =>
      match trans q b with
      | none => none
      | some (w, .R, q') => fin stop f (w :: l) r' q'
      | some (w, .L, q') =>
        match l with
        | [] => none
        | b' :: l' => fin stop f l' (b' :: w :: r') q'

theorem fin_sound {stop : List Bool → List Bool → St → Bool} {q₀ : St} (hs : ∀ l r q, stop l r q = true → q = q₀) :
    ∀ (f : Nat) (l r l' r' : List Bool) (q : St), fin stop f l r q = some (l', r') →
      ∃ n, ∀ L R : Tape, steps n ⟨app l L, app r R, q⟩ = some ⟨app l' L, app r' R, q₀⟩ := by
  intro f
  induction f with
  | zero => intro l r l' r' q h; simp [fin] at h
  | succ f ih =>
    intro l r l' r' q h
    unfold fin at h
    split at h
    · rename_i hst
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨0, fun L R => by rw [← hs _ _ _ hst]; rfl⟩
    · split at h
      · cases h
      · rename_i b r0 hns
        split at h
        · cases h
        · rename_i w q' ht
          obtain ⟨n, hn⟩ := ih _ _ _ _ _ h
          refine ⟨n + 1, fun L R => ?_⟩
          have e : step ⟨app l L, app (b :: r0) R, q⟩ = some ⟨app (w :: l) L, app r0 R, q'⟩ := by
            simp [step, TM.step, ht]
          simp only [steps, TM.steps]
          rw [show TM.step trans _ = _ from e]
          exact hn L R
        · rename_i w q' ht
          split at h
          · cases h
          · rename_i b' l0
            obtain ⟨n, hn⟩ := ih _ _ _ _ _ h
            refine ⟨n + 1, fun L R => ?_⟩
            have e : step ⟨app (b' :: l0) L, app (b :: r0) R, q⟩ = some ⟨app l0 L, app (b' :: w :: r0) R, q'⟩ := by
              simp [step, TM.step, ht]
            simp only [steps, TM.steps]
            rw [show TM.step trans _ = _ from e]
            exact hn L R

/-! ## Moves -/

structure C where
  l : Side
  r : Side
  q : St
  deriving DecidableEq, Repr

def C.cfg (c : C) (x : Nat → Nat) : Config := ⟨den x c.l, den x c.r, c.q⟩

def Reach (c c' : C) : Prop := ∀ x : Nat → Nat, ∃ n, steps n (c.cfg x) = some (c'.cfg x)

theorem Reach.refl (c : C) : Reach c c := fun _ => ⟨0, rfl⟩

theorem Reach.trans {a b c : C} (h : Reach a b) (h' : Reach b c) : Reach a c := fun x => by
  obtain ⟨m, hm⟩ := h x
  obtain ⟨n, hn⟩ := h' x
  exact ⟨m + n, steps_seq H65987.trans hm hn⟩

/-- One copy of `w` on the left of the head is crossed to the left with `u` in front of the head. -/
def tryL (c : C) : Nat → Option C
  | 0 => none
  | k + 1 =>
    let j := 24 - k
    match c.l, peel j c.r with
    | .v w a i :: l', some (u, r') =>
      match fin (fun l r q => l.isEmpty && q == c.q && r.take j == u && r.length == j + w.length) 400 w u c.q with
      | some (l1, r1) =>
        let v := r1.drop j
        if l1 = [] ∧ r1 = u ++ v then some ⟨l', lits u (.v v a i :: r'), c.q⟩ else tryL c k
      | none => tryL c k
    | _, _ => none

theorem tryL_reach {c : C} : ∀ {k : Nat} {c' : C}, tryL c k = some c' → Reach c c'
  | 0, _, h => by simp [tryL] at h
  | k + 1, c', h => by
    unfold tryL at h
    simp only at h
    split at h
    · rename_i w a i l' u r' hl hp
      split at h
      · rename_i l1 r1 hf
        split at h
        · rename_i hv
          obtain ⟨rfl, hv⟩ := hv
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨n, hn⟩ := fin_sound (q₀ := c.q) (fun l r q hh => by simp at hh; exact hh.1.1.2) _ _ _ _ _ _ hf
          intro x
          rw [hv] at hn
          have hc := cross_l trans (s := n) (q := c.q) (u := u) (w := w) (v := r1.drop (24 - k))
            (fun L R => by rw [app_app]; exact hn L R) (a + x i) (den x l') (den x r')
          refine ⟨(a + x i) * n, Eq.trans (b := _) ?_ (Eq.trans hc ?_)⟩
          · simp only [C.cfg]; rw [hl, peel_spec hp]; rfl
          · simp only [C.cfg, den_lits]; rfl
        · exact tryL_reach h
      · exact tryL_reach h
    · cases h

/-- One copy of `w` under the head is crossed to the right with `u` behind the head. -/
def tryR (c : C) : Nat → Option C
  | 0 => none
  | k + 1 =>
    let j := 24 - k
    match c.r, peel j c.l with
    | .v w a i :: r', some (u, l') =>
      match fin (fun l r q => r.isEmpty && q == c.q && l.take j == u && l.length == j + w.length) 400 u w c.q with
      | some (l1, r1) =>
        let v := l1.drop j
        if r1 = [] ∧ l1 = u ++ v then some ⟨lits u (.v v a i :: l'), r', c.q⟩ else tryR c k
      | none => tryR c k
    | _, _ => none

theorem tryR_reach {c : C} : ∀ {k : Nat} {c' : C}, tryR c k = some c' → Reach c c'
  | 0, _, h => by simp [tryR] at h
  | k + 1, c', h => by
    unfold tryR at h
    simp only at h
    split at h
    · rename_i w a i r' u l' hr hp
      split at h
      · rename_i l1 r1 hf
        split at h
        · rename_i hv
          obtain ⟨rfl, hv⟩ := hv
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨n, hn⟩ := fin_sound (q₀ := c.q) (fun l r q hh => by simp at hh; exact hh.1.1.2) _ _ _ _ _ _ hf
          intro x
          rw [hv] at hn
          have hc := cross_r trans (s := n) (q := c.q) (u := u) (w := w) (v := l1.drop (24 - k))
            (fun L R => by rw [app_app]; exact hn L R) (a + x i) (den x l') (den x r')
          refine ⟨(a + x i) * n, Eq.trans (b := _) ?_ (Eq.trans hc ?_)⟩
          · simp only [C.cfg]; rw [hr, peel_spec hp]; rfl
          · simp only [C.cfg, den_lits]; rfl
        · exact tryR_reach h
      · exact tryR_reach h
    · cases h

/-- One machine step on literal cells. -/
def one (c : C) : Option C :=
  match pop c.r with
  | none => none
  | some (b, r') =>
    match trans c.q b with
    | none => none
    | some (w, .R, q') => some ⟨.c w :: c.l, r', q'⟩
    | some (w, .L, q') =>
      match pop c.l with
      | none => none
      | some (b', l') => some ⟨l', .c b' :: .c w :: r', q'⟩

theorem one_reach {c c' : C} (h : one c = some c') : Reach c c' := by
  intro x
  refine ⟨1, ?_⟩
  unfold one at h
  split at h
  · cases h
  · rename_i b r' hr
    have er := pop_spec (x := x) hr
    split at h
    · cases h
    · rename_i w q' ht
      simp only [Option.some.injEq] at h; subst h
      simp [steps, TM.steps, TM.step, C.cfg, er, ht, den]
    · rename_i w q' ht
      split at h
      · cases h
      · rename_i b' l' hl
        have el := pop_spec (x := x) hl
        simp only [Option.some.injEq] at h; subst h
        simp [steps, TM.steps, TM.step, C.cfg, er, el, ht, den]

/-- One move. -/
def adv (c : C) : Option C :=
  match c.r with
  | .v _ _ _ :: _ =>
    match tryR c 25 with
    | some c' => some c'
    | none => one c
  | _ =>
    match c.l with
    | .v _ _ _ :: _ =>
      match pop c.r with
      | some (b, _) =>
        match trans c.q b with
        | some (_, .L, _) =>
          match tryL c 25 with
          | some c' => some c'
          | none => one c
        | _ => one c
      | none => none
    | _ => one c

theorem adv_reach {c c' : C} (h : adv c = some c') : Reach c c' := by
  unfold adv at h
  split at h
  · split at h
    · rename_i h1; simp only [Option.some.injEq] at h; subst h; exact tryR_reach h1
    · exact one_reach h
  · split at h
    · split at h
      · split at h
        · split at h
          · rename_i h1; simp only [Option.some.injEq] at h; subst h; exact tryL_reach h1
          · exact one_reach h
        · exact one_reach h
      · cases h
    · exact one_reach h

/-! ## Re-bracketing -/

/-- Put a block in front, taking in the copies of `w` that follow it. -/
def absorb (w : List Bool) (i : Nat) : Nat → Nat → Side → Side
  | 0, a, s => .v w a i :: s
  | f + 1, a, s =>
    match peel w.length s with
    | some (u, s') => if u = w ∧ s ≠ [] then absorb w i f (a + 1) s' else .v w a i :: s
    | none => .v w a i :: s

theorem den_absorb (x : Nat → Nat) (w : List Bool) (i : Nat) : ∀ (f a : Nat) (s : Side),
    den x (absorb w i f a s) = rep (a + x i) w (den x s)
  | 0, _, _ => rfl
  | f + 1, a, s => by
    unfold absorb
    split
    · rename_i u s' hp
      split
      · rename_i hu
        rw [den_absorb x w i f, peel_spec hp, hu.1, rep_app_comm]
        congr 1; omega
      · rfl
    · rfl

/-- Put one cell in front, rotated through a block that ends with the same cell. -/
def put (b : Bool) : Side → Side
  | .v w a i :: s =>
    if w = w.dropLast ++ [b] then absorb (b :: w.dropLast) i 1000 a (put b s) else .c b :: .v w a i :: s
  | s => .c b :: s

theorem den_put (x : Nat → Nat) (b : Bool) : ∀ s : Side, den x (put b s) = cons b (den x s)
  | [] => rfl
  | .c _ :: _ => rfl
  | .v w a i :: s => by
    unfold put
    split
    · rename_i hw
      rw [den_absorb, den_put x b s]
      show rep (a + x i) (b :: w.dropLast) (app [b] (den x s)) = app [b] (rep (a + x i) w (den x s))
      exact (rep_rotate _ [b] w (b :: w.dropLast) (congrArg (List.cons b) hw) _).symm
    · rfl

def norm : Side → Side
  | [] => []
  | .c b :: s => put b (norm s)
  | .v w a i :: s => absorb w i 1000 a (norm s)

theorem den_norm (x : Nat → Nat) : ∀ s : Side, den x (norm s) = den x s
  | [] => rfl
  | .c b :: s => by rw [norm, den_put, den_norm x s]; rfl
  | .v w a i :: s => by rw [norm, den_absorb, den_norm x s]; rfl

/-! ## Runs -/

/-- Only blank cells. -/
def allBlank : Side → Bool
  | [] => true
  | .c false :: s => allBlank s
  | _ => false

theorem den_allBlank (x : Nat → Nat) : ∀ s : Side, allBlank s = true → den x s = blank
  | [], _ => rfl
  | .c false :: s, h => by
    show cons false (den x s) = blank
    rw [den_allBlank x s (by simpa [allBlank] using h)]; exact cons_false_blank
  | .c true :: _, h => by simp [allBlank] at h
  | .v _ _ _ :: _, h => by simp [allBlank] at h

/-- At least one move, until the tape is blank left of the head and `t` from the head on, in state `q`. -/
def go (q : St) (t : Side) : Nat → C → Bool
  | 0, _ => false
  | f + 1, c =>
    match adv c with
    | none => false
    | some c' => if c'.q = q ∧ allBlank c'.l = true ∧ norm c'.r = norm t then true else go q t f c'

theorem go_reach (q : St) (t : Side) : ∀ (f : Nat) (c : C), go q t f c = true → Reach c ⟨[], t, q⟩
  | 0, _, h => by simp [go] at h
  | f + 1, c, h => by
    unfold go at h
    split at h
    · cases h
    · rename_i c' h1
      split at h
      · rename_i hh
        obtain ⟨hq, hl, hr⟩ := hh
        refine (adv_reach h1).trans fun x => ⟨0, ?_⟩
        have e : den x c'.r = den x t := by rw [← den_norm x c'.r, hr, den_norm]
        simp only [steps, TM.steps, C.cfg, hq, den_allBlank x _ hl, e]; rfl
      · exact (adv_reach h1).trans (go_reach q t f c' h)

/-- Run until the machine halts. -/
def goHalt : Nat → C → Bool
  | 0, _ => false
  | f + 1, c =>
    match adv c with
    | some c' => goHalt f c'
    | none =>
      match pop c.r with
      | some (b, _) => (trans c.q b).isNone
      | none => false

theorem goHalt_halts : ∀ (f : Nat) (c : C), goHalt f c = true → ∀ x, Halts trans (c.cfg x)
  | 0, _, h, _ => by simp [goHalt] at h
  | f + 1, c, h, x => by
    unfold goHalt at h
    split at h
    · rename_i c' h1
      obtain ⟨n, hn⟩ := adv_reach h1 x
      obtain ⟨m, c2, hm, h2⟩ := goHalt_halts f c' h x
      exact ⟨n + m, c2, steps_seq H65987.trans hn hm, h2⟩
    · split at h
      · rename_i b r' hr
        refine ⟨0, _, rfl, ?_⟩
        have er := pop_spec (x := x) hr
        have e : trans c.q b = none := by simpa using h
        simp [TM.step, C.cfg, er, e]
      · cases h

end Sizes
end H65987
