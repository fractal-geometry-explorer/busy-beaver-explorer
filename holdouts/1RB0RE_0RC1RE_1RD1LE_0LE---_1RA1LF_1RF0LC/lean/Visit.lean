import Macro

/-! # Every visit of 1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC, as a map on wall words

`Macro.lean` proves the counting visit and the annihilation. This file proves the whole rule table of the decode:
the right sweep passes any mix of walls `0` with gaps (`It.one`) and `000` pairs (`It.pair`) and turns at a wall `1`,
at a wall `0` right before a wall `1` (annihilation) or at the blank end (overflow); the left sweep comes back in
normal mode (state E on a 1) or in D-mode (state F on a 1). A pair switches the mode (normal → D: the gap in front
loses one copy and the pair becomes `[1] 2 [0]`; D → normal: the pair disappears and the gaps merge), the overflow
returns in D-mode, and a D-mode return adds a new lowest wall at the left end. All of it is composed from ten short
runs checked by `rfl` and the crossings (`Ret`, `res_ret`, `visit_E`, `visit_F`); `visit_word_E`, `visit_word_F` state it
on wall words. `wstep` is the resulting map on `(a0, walls)`, `wstep_sound` its proof, and `never_halts_of_wIter`:
**the machine never halts if `wstep` can be applied for ever from the word `w0` reached at step 38.** `wstep` is
undefined only where a halt can come from (three walls `0` with no gaps, or a pair returned in normal mode with gap 1 in
front) or on words that do not occur (a wall `1` with no gap). Checked against the machine: `py/word_twin.py`.
-/

namespace H18046

open TM

/-- The right sweep passes a `000` pair: `E> 0 0 0 1 → 1 1 1 0 E>`. -/
theorem pass_pair (L R : Tape) :
    steps 6 ⟨L, cons false (cons false (cons false (cons true R))), .E⟩ =
      some ⟨app [false, true, true, true] L, R, .E⟩ := rfl

/-- The left sweep in D-mode (state F on a 1) crosses pairs. -/
theorem fl_pair (n : Nat) (L R : Tape) :
    steps (n * 4) ⟨rep n [false, true] L, cons true R, .F⟩ = some ⟨L, cons true (rep n [true, false] R), .F⟩ := by
  have c : ∀ L R : Tape, steps 4 ⟨app [false, true] L, app [true] R, .F⟩ = some ⟨L, app [true] (app [true, false] R), .F⟩ :=
    fun _ _ => rfl
  exact cross_l trans c n L R

theorem fl_ones (L R : Tape) :
    steps 3 ⟨app [true, true, true] L, cons true R, .F⟩ = some ⟨L, cons true (app [true, true, false] R), .F⟩ := rfl

theorem fl_pairleft (L R : Tape) :
    steps 6 ⟨app [false, true, true, true] L, cons true R, .F⟩ = some ⟨L, cons true (app [true, false, true, false] R), .E⟩ := rfl

theorem el_pairleft (L R : Tape) :
    steps 20 ⟨app [false, true, true, true] (app [false, true] L), cons true R, .E⟩ =
      some ⟨L, cons true (app [true, true, false, true, false, false] R), .F⟩ := rfl

theorem end_D (L Z : Tape) :
    steps 4 ⟨cons false (cons false L), cons true Z, .F⟩ = some ⟨L, cons false (cons true (cons false Z)), .F⟩ := rfl

/-! ## Returns -/

/-- From `E> (01)^p 0 X` (`X` starts with a wall cell) the head runs right, turns, and comes back to its cell, now a
`1`, in state `st` (E: normal return, F: D-mode), with `G p` behind it, in `6 p + k` steps, for every `p ≥ pmin`. -/
def Ret (X : Tape) (G : Nat → Tape) (st : St) (k pmin : Nat) : Prop :=
  ∀ p L, pmin ≤ p → steps (6 * p + k) ⟨L, rep p [false, true] (cons false X), .E⟩ = some ⟨L, cons true (G p), st⟩

theorem ret_of_turn {X Y : Tape} (h : Turn X Y) : Ret X (fun p => rep p [true, false] Y) .E 6 0 :=
  fun p L _ => h p L

theorem ret_overflow : Ret blank (fun p => rep p [true, false] (app [true, true, false, false] blank)) .F 10 0 := by
  intro p L _
  have h1 := e_cross p L (cons false blank)
  have h2 : steps 10 ⟨rep p [false, true] L, cons false blank, .E⟩ =
      some ⟨rep p [false, true] L, cons true (app [true, true, false, false] blank), .F⟩ := rfl
  have h3 := fl_pair p L (app [true, true, false, false] blank)
  exact steps_congr trans (by omega) (steps_seq trans h1 (steps_seq trans h2 h3))

theorem rep_one_ten (m : Nat) (X : Tape) :
    rep (m + 1) [true, false] X = cons true (cons false (rep m [true, false] X)) := rfl

/-- A passed wall `0` with gap `m + 1`, returned over in normal mode. -/
theorem ret_one_E {X : Tape} {G : Nat → Tape} {k pmin : Nat} (m : Nat) (h : Ret X G .E k pmin) (hm : pmin ≤ m) :
    Ret (cons false (rep (m + 1) [true, false] X)) (fun p => rep p [true, false] (app [true, false, true] (G m)))
      .E (6 * m + k + 6) 0 := by
  intro p L _
  have h1 := e_cross p L (cons false (cons false (rep (m + 1) [true, false] X)))
  have h2 : steps 3 ⟨rep p [false, true] L, cons false (cons false (rep (m + 1) [true, false] X)), .E⟩ =
      some ⟨app [true, true, true] (rep p [false, true] L), rep m [false, true] (cons false X), .E⟩ := by
    rw [rep_one_ten, ← zero_rot]; exact pass _ _
  have h3 := h m (app [true, true, true] (rep p [false, true] L)) hm
  have h4 := el_ones (rep p [false, true] L) (G m)
  have h5 := el_pair p L (app [true, false, true] (G m))
  exact steps_congr trans (by omega) (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3
    (steps_seq trans h4 h5))))

/-- The same in D-mode. -/
theorem ret_one_F {X : Tape} {G : Nat → Tape} {k pmin : Nat} (m : Nat) (h : Ret X G .F k pmin) (hm : pmin ≤ m) :
    Ret (cons false (rep (m + 1) [true, false] X)) (fun p => rep p [true, false] (app [true, true, false] (G m)))
      .F (6 * m + k + 6) 0 := by
  intro p L _
  have h1 := e_cross p L (cons false (cons false (rep (m + 1) [true, false] X)))
  have h2 : steps 3 ⟨rep p [false, true] L, cons false (cons false (rep (m + 1) [true, false] X)), .E⟩ =
      some ⟨app [true, true, true] (rep p [false, true] L), rep m [false, true] (cons false X), .E⟩ := by
    rw [rep_one_ten, ← zero_rot]; exact pass _ _
  have h3 := h m (app [true, true, true] (rep p [false, true] L)) hm
  have h4 := fl_ones (rep p [false, true] L) (G m)
  have h5 := fl_pair p L (app [true, true, false] (G m))
  exact steps_congr trans (by omega) (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3
    (steps_seq trans h4 h5))))

/-- A passed `000` pair (gap `b + 1` behind it) returned over in D-mode: the return goes back to normal. -/
theorem ret_pair_F {X : Tape} {G : Nat → Tape} {k pmin : Nat} (b : Nat) (h : Ret X G .F k pmin) (hb : pmin ≤ b) :
    Ret (cons false (cons false (rep (b + 1) [true, false] X)))
      (fun p => rep p [true, false] (app [true, false, true, false] (G b))) .E (6 * b + k + 12) 0 := by
  intro p L _
  have h1 := e_cross p L (cons false (cons false (cons false (rep (b + 1) [true, false] X))))
  have h2 : steps 6 ⟨rep p [false, true] L, cons false (cons false (cons false (rep (b + 1) [true, false] X))), .E⟩ =
      some ⟨app [false, true, true, true] (rep p [false, true] L), rep b [false, true] (cons false X), .E⟩ := by
    rw [rep_one_ten, ← zero_rot]; exact pass_pair _ _
  have h3 := h b (app [false, true, true, true] (rep p [false, true] L)) hb
  have h4 := fl_pairleft (rep p [false, true] L) (G b)
  have h5 := el_pair p L (app [true, false, true, false] (G b))
  exact steps_congr trans (by omega) (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3
    (steps_seq trans h4 h5))))

/-- A passed `000` pair returned over in normal mode, with gap `p ≥ 1` in front: the return switches to D-mode and
the gap in front loses one copy. -/
theorem ret_pair_E {X : Tape} {G : Nat → Tape} {k pmin : Nat} (b : Nat) (h : Ret X G .E k pmin) (hb : pmin ≤ b) :
    Ret (cons false (cons false (rep (b + 1) [true, false] X)))
      (fun p => rep (p - 1) [true, false] (app [true, true, false, true, false, false] (G b))) .F (6 * b + k + 22) 1 := by
  intro p L hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have h1 := e_cross (q + 1) L (cons false (cons false (cons false (rep (b + 1) [true, false] X))))
  have h2 : steps 6 ⟨rep (q + 1) [false, true] L, cons false (cons false (cons false (rep (b + 1) [true, false] X))), .E⟩ =
      some ⟨app [false, true, true, true] (rep (q + 1) [false, true] L), rep b [false, true] (cons false X), .E⟩ := by
    rw [rep_one_ten, ← zero_rot]; exact pass_pair _ _
  have h3 := h b (app [false, true, true, true] (rep (q + 1) [false, true] L)) hb
  have h4 := el_pairleft (rep q [false, true] L) (G b)
  have h5 := fl_pair q L (app [true, true, false, true, false, false] (G b))
  simp only [Nat.add_sub_cancel]
  exact steps_congr trans (by omega) (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3
    (steps_seq trans h4 h5))))

/-- A `000` pair right before a wall `1` (gap `p ≥ 1` in front): the pair is passed and the head turns at once, in
normal mode, so the pair is returned over as in `ret_pair_E`. -/
theorem ret_pt (c : Nat) (R : Tape) :
    Ret (cons false (cons false (cons true (rep (c + 1) [true, false] R))))
      (fun p => rep (p - 1) [true, false] (app [true, true, false, true, false, false] (cons false (rep c [true, false] R))))
      .F 22 1 := by
  intro p L hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have h1 := e_cross (q + 1) L (cons false (cons false (cons false (cons true (rep (c + 1) [true, false] R)))))
  have h2 := pass_pair (rep (q + 1) [false, true] L) (rep (c + 1) [true, false] R)
  have h3 := el_pairleft (rep q [false, true] L) (cons false (rep c [true, false] R))
  have h4 := fl_pair q L (app [true, true, false, true, false, false] (cons false (rep c [true, false] R)))
  simp only [Nat.add_sub_cancel]
  exact steps_congr trans (by omega) (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4)))

/-! ## Any visit -/

/-- What the right sweep passes: a wall `0` with gap `m + 1`, or a `000` pair (two walls `0`, no gap) with gap
`b + 1` behind it. -/
inductive It where
  | one (m : Nat)
  | pair (b : Nat)

/-- Where it turns: a wall `1` with gap `c + 1`, a wall `0` right before a wall `1` (annihilation), or the blank end
(overflow). -/
inductive Tn where
  | one (c : Nat) (R : Tape)
  | ann (c : Nat) (R : Tape)
  | ovf
  | pt (c : Nat) (R : Tape)

def encI : List It → Tape → Tape
  | [], X => X
  | .one m :: is, X => cons false (rep (m + 1) [true, false] (encI is X))
  | .pair b :: is, X => cons false (cons false (rep (b + 1) [true, false] (encI is X)))

def encT : Tn → Tape
  | .one c R => cons true (rep (c + 1) [true, false] R)
  | .ann c R => cons false (cons true (rep (c + 1) [true, false] R))
  | .ovf => blank
  | .pt c R => cons false (cons false (cons true (rep (c + 1) [true, false] R)))

structure Res where
  G : Nat → Tape
  st : St
  k : Nat
  pmin : Nat
  ok : Prop

def resT : Tn → Res
  | .one c R => ⟨fun p => rep p [true, false] (app [true, false] (cons false (rep c [true, false] R))), .E, 6, 0, True⟩
  | .ann c R => ⟨fun p => rep p [true, false] (app [true, false] (rep (c + 1) [true, false] R)), .E, 6, 0, True⟩
  | .ovf => ⟨fun p => rep p [true, false] (app [true, true, false, false] blank), .F, 10, 0, True⟩
  | .pt c R => ⟨fun p => rep (p - 1) [true, false] (app [true, true, false, true, false, false]
      (cons false (rep c [true, false] R))), .F, 22, 1, True⟩

def resI : It → Res → Res
  | .one m, r =>
    ⟨fun p => rep p [true, false] (app (if r.st = .F then [true, true, false] else [true, false, true]) (r.G m)),
      r.st, 6 * m + r.k + 6, 0, r.ok ∧ r.pmin ≤ m⟩
  | .pair b, r =>
    if r.st = .F then
      ⟨fun p => rep p [true, false] (app [true, false, true, false] (r.G b)), .E, 6 * b + r.k + 12, 0, r.ok ∧ r.pmin ≤ b⟩
    else
      ⟨fun p => rep (p - 1) [true, false] (app [true, true, false, true, false, false] (r.G b)), .F, 6 * b + r.k + 22, 1,
        r.ok ∧ r.pmin ≤ b⟩

def res (is : List It) (t : Tn) : Res := is.foldr resI (resT t)

theorem resT_ret (t : Tn) : Ret (encT t) (resT t).G (resT t).st (resT t).k (resT t).pmin ∧
    ((resT t).st = .E ∨ (resT t).st = .F) ∧ (resT t).pmin ≤ 1 := by
  cases t with
  | one c R => exact ⟨ret_of_turn (turn_one c R), Or.inl rfl, by simp [resT]⟩
  | ann c R => exact ⟨ret_of_turn (turn_annihilate c R), Or.inl rfl, by simp [resT]⟩
  | ovf => exact ⟨ret_overflow, Or.inr rfl, by simp [resT]⟩
  | pt c R => exact ⟨ret_pt c R, Or.inr rfl, by simp [resT]⟩

theorem res_ret (t : Tn) : ∀ is : List It, (res is t).ok →
    Ret (encI is (encT t)) (res is t).G (res is t).st (res is t).k (res is t).pmin ∧
      ((res is t).st = .E ∨ (res is t).st = .F) ∧ (res is t).pmin ≤ 1 ∧ (res is t).ok
  | [], hok => ⟨(resT_ret t).1, (resT_ret t).2.1, (resT_ret t).2.2, hok⟩
  | i :: is, hok => by
    have hres : res (i :: is) t = resI i (res is t) := rfl
    rw [hres] at hok ⊢
    cases i with
    | one m =>
      simp only [resI] at hok ⊢
      obtain ⟨hr, hst, -, -⟩ := res_ret t is hok.1
      refine ⟨?_, hst, by omega, hok⟩
      rcases hst with h | h
      · rw [h] at hr; simp only [h]; exact ret_one_E m hr hok.2
      · rw [h] at hr; simp only [h, ite_true]; exact ret_one_F m hr hok.2
    | pair b =>
      simp only [resI] at hok ⊢
      obtain ⟨hr, hst, -, -⟩ := res_ret t is (by split at hok <;> exact hok.1)
      rcases hst with h | h
      · have hne : (res is t).st ≠ .F := by rw [h]; decide
        simp only [hne, ite_false] at hok ⊢
        rw [h] at hr
        exact ⟨ret_pair_E b hr hok.2, by simp, by simp, hok⟩
      · simp only [h, ite_true] at hok ⊢
        rw [h] at hr
        exact ⟨ret_pair_F b hr hok.2, by simp, by simp, hok⟩

/-- **A visit in normal mode.** -/
theorem visit_E (a0 : Nat) (is : List It) (t : Tn) (L : Tape) (hok : (res is t).ok) (hst : (res is t).st = .E) :
    steps (6 * a0 + (res is t).k + 10)
      ⟨cons false (cons false L), cons false (cons true (rep a0 [true, false] (encI is (encT t)))), .F⟩ =
      some ⟨L, cons false (cons true ((res is t).G (a0 + 1))), .F⟩ := by
  obtain ⟨hr, -, hp, -⟩ := res_ret t is hok
  have h0 : steps 3 ⟨cons false (cons false L), cons false (cons true (rep a0 [true, false] (encI is (encT t)))), .F⟩
      = some ⟨cons false L, cons false (cons true (cons false (rep a0 [true, false] (encI is (encT t))))), .E⟩ := rfl
  rw [zero_rot] at h0
  have h1 := hr (a0 + 1) (cons false L) (by omega)
  rw [hst] at h1
  have h2 : steps 1 ⟨cons false L, cons true ((res is t).G (a0 + 1)), .E⟩
      = some ⟨L, cons false (cons true ((res is t).G (a0 + 1))), .F⟩ := rfl
  exact steps_congr trans (by omega) (steps_seq trans h0 (steps_seq trans h1 h2))

/-- **A visit that ends in D-mode**: the left end gets a new lowest wall. -/
theorem visit_F (a0 : Nat) (is : List It) (t : Tn) (L : Tape) (hok : (res is t).ok) (hst : (res is t).st = .F) :
    steps (6 * a0 + (res is t).k + 13)
      ⟨cons false (cons false (cons false L)), cons false (cons true (rep a0 [true, false] (encI is (encT t)))), .F⟩ =
      some ⟨L, cons false (cons true (cons false ((res is t).G (a0 + 1)))), .F⟩ := by
  obtain ⟨hr, -, hp, -⟩ := res_ret t is hok
  have h0 : steps 3 ⟨cons false (cons false (cons false L)), cons false (cons true (rep a0 [true, false] (encI is (encT t)))), .F⟩
      = some ⟨cons false (cons false L), cons false (cons true (cons false (rep a0 [true, false] (encI is (encT t))))), .E⟩ := rfl
  rw [zero_rot] at h0
  have h1 := hr (a0 + 1) (cons false (cons false L)) (by omega)
  rw [hst] at h1
  have h2 := end_D L ((res is t).G (a0 + 1))
  exact steps_congr trans (by omega) (steps_seq trans h0 (steps_seq trans h1 h2))

/-! ## The visit as a rule on wall words -/

/-- Walls with the gaps behind them: `(s, g)` is the cell `s` (0: wall `00`, 1: wall `11`) and `(10)^g`. -/
def encW : List (Bool × Nat) → Tape
  | [] => blank
  | (s, g) :: ws => cons s (rep g [true, false] (encW ws))

/-- The tape right of F at a visit: `0 1 (10)^a0`, then the walls. -/
def visitR (a0 : Nat) (ws : List (Bool × Nat)) : Tape := cons false (cons true (rep a0 [true, false] (encW ws)))

inductive Tw where
  | one (c : Nat) (rest : List (Bool × Nat))
  | ann (c : Nat) (rest : List (Bool × Nat))
  | ovf
  | pt (c : Nat) (rest : List (Bool × Nat))

def toT : Tw → Tn
  | .one c r => .one c (encW r)
  | .ann c r => .ann c (encW r)
  | .ovf => .ovf
  | .pt c r => .pt c (encW r)

/-- The walls of a visit that passes `is` and turns at `t`. -/
def wIn : List It → Tw → List (Bool × Nat)
  | [], .one c r => (true, c + 1) :: r
  | [], .ann c r => (false, 0) :: (true, c + 1) :: r
  | [], .ovf => []
  | [], .pt c r => (false, 0) :: (false, 0) :: (true, c + 1) :: r
  | .one m :: is, t => (false, m + 1) :: wIn is t
  | .pair b :: is, t => (false, 0) :: (false, b + 1) :: wIn is t

theorem enc_wIn (t : Tw) : ∀ is : List It, encW (wIn is t) = encI is (encT (toT t))
  | [] => by cases t <;> rfl
  | .one m :: is => by simp only [wIn, encW, encI, enc_wIn t is]
  | .pair b :: is => by simp only [wIn, encW, encI, enc_wIn t is]; rfl

/-- What a return leaves: `G p = (10)^(p + d - e)` and then the walls `ws`. -/
structure WR where
  d : Nat
  e : Nat
  ws : List (Bool × Nat)

def wT : Tw → WR
  | .one c r => ⟨1, 0, (false, c) :: r⟩
  | .ann c r => ⟨c + 2, 0, r⟩
  | .ovf => ⟨0, 0, [(true, 1)]⟩
  | .pt c r => ⟨0, 1, (true, 2) :: (false, 0) :: (false, c) :: r⟩

def wI : It → St → WR → WR
  | .one m, st, w =>
    if st = .F then ⟨0, 0, (true, m + w.d - w.e + 1) :: w.ws⟩ else ⟨1, 0, (true, m + w.d - w.e) :: w.ws⟩
  | .pair b, st, w =>
    if st = .F then ⟨b + w.d - w.e + 2, 0, w.ws⟩ else ⟨0, 1, (true, 2) :: (false, b + w.d - w.e) :: w.ws⟩

def wres (t : Tw) : List It → WR
  | [] => wT t
  | i :: is => wI i (res is (toT t)).st (wres t is)

theorem G_eq (t : Tw) : ∀ is : List It, (res is (toT t)).ok →
    (wres t is).e = (res is (toT t)).pmin ∧ ∀ p, (res is (toT t)).pmin ≤ p →
      (res is (toT t)).G p = rep (p + (wres t is).d - (wres t is).e) [true, false] (encW (wres t is).ws)
  | [], _ => by
    cases t with
    | one c r =>
      refine ⟨rfl, fun p _ => ?_⟩
      show rep p [true, false] (app [true, false] (cons false (rep c [true, false] (encW r)))) = _
      rw [rep_app_comm]; rfl
    | ann c r =>
      refine ⟨rfl, fun p _ => ?_⟩
      show rep p [true, false] (app [true, false] (rep (c + 1) [true, false] (encW r))) =
        rep (p + (c + 2) - 0) [true, false] (encW r)
      rw [rep_app_comm, ← rep_add]; congr 1; omega
    | ovf =>
      refine ⟨rfl, fun p _ => ?_⟩
      show rep p [true, false] (app [true, true, false, false] blank) = rep (p + 0 - 0) [true, false] (encW [(true, 1)])
      rw [Nat.add_zero, Nat.sub_zero]
      congr 1
      show cons true (cons true (cons false (cons false blank))) = cons true (cons true (cons false blank))
      rw [cons_false_blank, cons_false_blank]
    | pt c r =>
      refine ⟨rfl, fun p _ => ?_⟩
      rfl
  | i :: is, hok => by
    have hres : res (i :: is) (toT t) = resI i (res is (toT t)) := rfl
    have hw : wres t (i :: is) = wI i (res is (toT t)).st (wres t is) := rfl
    rw [hres] at hok ⊢
    rw [hw]
    have hok' : (res is (toT t)).ok := by cases i <;> simp only [resI] at hok <;> (try split at hok) <;> exact hok.1
    obtain ⟨he, hG⟩ := G_eq t is hok'
    obtain ⟨-, hst, hp1, -⟩ := res_ret (toT t) is hok'
    cases i with
    | one m =>
      simp only [resI] at hok
      refine ⟨by simp only [wI]; split <;> rfl, fun p _ => ?_⟩
      simp only [resI, wI]
      rw [hG m hok.2]
      split
      · simp only []
        show rep p [true, false] (cons true (app [true, false] (rep (m + (wres t is).d - (wres t is).e) [true, false]
          (encW (wres t is).ws)))) = _
        rw [Nat.add_zero, Nat.sub_zero]; rfl
      · simp only []
        show rep p [true, false] (app [true, false] (cons true (rep (m + (wres t is).d - (wres t is).e) [true, false]
          (encW (wres t is).ws)))) = _
        rw [rep_app_comm]; rfl
    | pair b =>
      simp only [resI] at hok ⊢
      split at hok
      · rename_i hF
        simp only [hF, ite_true, wI]
        refine ⟨by first | rfl | trivial, fun p _ => ?_⟩
        rw [hG b hok.2]
        show rep p [true, false] (app [true, false] (app [true, false] (rep (b + (wres t is).d - (wres t is).e)
          [true, false] (encW (wres t is).ws)))) = _
        rw [rep_app_comm, rep_app_comm, ← rep_add]; congr 1; omega
      · rename_i hF
        simp only [hF, ite_false, wI]
        refine ⟨by first | rfl | trivial, fun p _ => ?_⟩
        rw [hG b hok.2]
        simp only [Nat.add_zero]
        rfl

/-- **The visit rule on words, normal return**: from `F> 0 1 (10)^a0 W` with `W` the walls of `is` and `t`, the
machine reaches `F> 0 1 (10)^(a0 + 1 + d - e) W'`, two cells further left. -/
theorem visit_word_E (a0 : Nat) (is : List It) (t : Tw) (L : Tape) (hok : (res is (toT t)).ok)
    (hst : (res is (toT t)).st = .E) :
    steps (6 * a0 + (res is (toT t)).k + 10) ⟨cons false (cons false L), visitR a0 (wIn is t), .F⟩ =
      some ⟨L, visitR (a0 + 1 + (wres t is).d - (wres t is).e) (wres t is).ws, .F⟩ := by
  have h := visit_E a0 is (toT t) L hok hst
  obtain ⟨he, hG⟩ := G_eq t is hok
  obtain ⟨-, -, hp1, -⟩ := res_ret (toT t) is hok
  rw [hG (a0 + 1) (by omega)] at h
  simpa only [visitR, enc_wIn] using h

/-- **The visit rule on words, D-mode return**: the left end gets a new lowest wall `0`. -/
theorem visit_word_F (a0 : Nat) (is : List It) (t : Tw) (L : Tape) (hok : (res is (toT t)).ok)
    (hst : (res is (toT t)).st = .F) :
    steps (6 * a0 + (res is (toT t)).k + 13) ⟨cons false (cons false (cons false L)), visitR a0 (wIn is t), .F⟩ =
      some ⟨L, visitR 0 ((false, a0 + 1 + (wres t is).d - (wres t is).e) :: (wres t is).ws), .F⟩ := by
  have h := visit_F a0 is (toT t) L hok hst
  obtain ⟨he, hG⟩ := G_eq t is hok
  obtain ⟨-, -, hp1, -⟩ := res_ret (toT t) is hok
  rw [hG (a0 + 1) (by omega)] at h
  simp only [visitR, enc_wIn]; exact h

/-! ## The word map, and the run from blank tape -/

/-- Split a wall word into what the right sweep passes and where it turns (`none`: a wall `1` with no gap, or two
walls `0` with no gap followed by another wall without a gap, or a pair at the very end). -/
def wparse : List (Bool × Nat) → Option (List It × Tw)
  | [] => some ([], .ovf)
  | (true, 0) :: _ => none
  | (true, c + 1) :: r => some ([], .one c r)
  | (false, m + 1) :: r => (wparse r).map fun x => (.one m :: x.1, x.2)
  | (false, 0) :: (true, c + 1) :: r => some ([], .ann c r)
  | (false, 0) :: (false, b + 1) :: r => (wparse r).map fun x => (.pair b :: x.1, x.2)
  | (false, 0) :: (false, 0) :: (true, c + 1) :: r => some ([], .pt c r)
  | (false, 0) :: _ => none

theorem wparse_wIn : ∀ (ws : List (Bool × Nat)) (is : List It) (t : Tw), wparse ws = some (is, t) → wIn is t = ws
  | [], is, t, h => by simp [wparse] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | (true, 0) :: _, _, _, h => by simp [wparse] at h
  | (true, c + 1) :: r, is, t, h => by simp [wparse] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | (false, m + 1) :: r, is, t, h => by
    simp only [wparse, Option.map_eq_some_iff] at h
    obtain ⟨⟨is', t'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    simp only [wIn, wparse_wIn r is' t' h1]
  | [(false, 0)], _, _, h => by simp [wparse] at h
  | (false, 0) :: (true, 0) :: _, _, _, h => by simp [wparse] at h
  | (false, 0) :: (true, c + 1) :: r, is, t, h => by simp [wparse] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | (false, 0) :: (false, 0) :: (true, 0) :: _, _, _, h => by simp [wparse] at h
  | (false, 0) :: (false, 0) :: (true, c + 1) :: r, is, t, h => by
    simp [wparse] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | (false, 0) :: (false, 0) :: (false, _) :: _, _, _, h => by simp [wparse] at h
  | [(false, 0), (false, 0)], _, _, h => by simp [wparse] at h
  | (false, 0) :: (false, b + 1) :: r, is, t, h => by
    simp only [wparse, Option.map_eq_some_iff] at h
    obtain ⟨⟨is', t'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    simp only [wIn, wparse_wIn r is' t' h1]

/-- The side conditions of `Res.ok` as a test: a pair returned in normal mode needs a gap of at least 2 in front. -/
def okB (t : Tw) : List It → Bool
  | [] => true
  | .one m :: is => okB t is && decide ((res is (toT t)).pmin ≤ m)
  | .pair b :: is => okB t is && decide ((res is (toT t)).pmin ≤ b)

theorem okB_ok (t : Tw) : ∀ is : List It, okB t is = true → (res is (toT t)).ok
  | [], _ => by cases t <;> trivial
  | .one m :: is, h => by
    simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨okB_ok t is h.1, h.2⟩
  | .pair b :: is, h => by
    simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at h
    show (resI (.pair b) (res is (toT t))).ok
    simp only [resI]; split <;> exact ⟨okB_ok t is h.1, h.2⟩

/-- Drop walls `0` with no gap at the very end: they are blank cells. -/
def trimW : List (Bool × Nat) → List (Bool × Nat)
  | [] => []
  | (s, g) :: ws => if trimW ws = [] ∧ s = false ∧ g = 0 then [] else (s, g) :: trimW ws

theorem encW_trimW : ∀ ws : List (Bool × Nat), encW (trimW ws) = encW ws
  | [] => rfl
  | (s, g) :: ws => by
    simp only [trimW]
    split
    · rename_i h
      obtain ⟨h1, rfl, rfl⟩ := h
      have := encW_trimW ws
      rw [h1] at this
      show blank = cons false (encW ws)
      rw [← this]; exact cons_false_blank.symm
    · simp only [encW, encW_trimW ws]

/-- **The word map**: one visit, on `(a0, walls)`. -/
def wstep (w : Nat × List (Bool × Nat)) : Option (Nat × List (Bool × Nat)) :=
  match wparse w.2 with
  | some (is, t) =>
    if okB t is then
      if (res is (toT t)).st = .E then some (w.1 + 1 + (wres t is).d - (wres t is).e, trimW (wres t is).ws)
      else some (0, trimW ((false, w.1 + 1 + (wres t is).d - (wres t is).e) :: (wres t is).ws))
    else none
  | none => none

theorem blank3 : cons false (cons false (cons false blank)) = blank := by simp only [cons_false_blank]

theorem wstep_sound (w w' : Nat × List (Bool × Nat)) (h : wstep w = some w') :
    ∃ n, 0 < n ∧ steps n ⟨blank, visitR w.1 w.2, .F⟩ = some ⟨blank, visitR w'.1 w'.2, .F⟩ := by
  obtain ⟨a0, ws⟩ := w
  unfold wstep at h
  simp only at h
  split at h
  · rename_i is t hp
    have hw := wparse_wIn ws is t hp
    subst hw
    split at h
    · rename_i hok
      have hok' := okB_ok t is hok
      split at h
      · rename_i hst
        simp only [Option.some.injEq] at h; subst h
        have h1 := visit_word_E a0 is t blank hok' hst
        simp only [cons_false_blank] at h1
        simp only [visitR] at h1
        refine ⟨_, ?_, by simp only [visitR, encW_trimW]; exact h1⟩
        omega
      · rename_i hst
        have hF : (res is (toT t)).st = .F := by
          rcases (res_ret (toT t) is hok').2.1 with h' | h'
          · exact absurd h' hst
          · exact h'
        simp only [Option.some.injEq] at h; subst h
        have h1 := visit_word_F a0 is t blank hok' hF
        simp only [cons_false_blank] at h1
        simp only [visitR] at h1
        refine ⟨_, ?_, by simp only [visitR, encW_trimW]; exact h1⟩
        omega
    · simp at h
  · simp at h

def wIter : Nat → Nat × List (Bool × Nat) → Option (Nat × List (Bool × Nat))
  | 0, w => some w
  | j + 1, w => (wstep w).bind (wIter j)

theorem wIter_sound (j : Nat) : ∀ (w w' : Nat × List (Bool × Nat)), wIter j w = some w' →
    ∃ n, j ≤ n ∧ steps n ⟨blank, visitR w.1 w.2, .F⟩ = some ⟨blank, visitR w'.1 w'.2, .F⟩ := by
  induction j with
  | zero => intro w w' h; simp only [wIter, Option.some.injEq] at h; subst h; exact ⟨0, Nat.le_refl _, rfl⟩
  | succ j ih =>
    intro w w' h
    simp only [wIter] at h
    cases hs : wstep w with
    | none => simp [hs] at h
    | some w1 =>
      simp only [hs, Option.bind_some] at h
      obtain ⟨n1, hn1, h1⟩ := wstep_sound w w1 hs
      obtain ⟨n2, hn2, h2⟩ := ih w1 w' h
      exact ⟨n1 + n2, by omega, steps_seq trans h1 h2⟩

/-- The word of the visit at step 38 from blank tape. -/
def w0 : Nat × List (Bool × Nat) := (0, [(false, 2), (true, 1)])

theorem reach_w0 : steps 38 init = some ⟨blank, visitR w0.1 w0.2, .F⟩ := by
  have h := blank_reaches trans (n := 38) (q := St.A)
    (c := ⟨[], [false, true, false, true, false, true, false, true, true, false, false], .F⟩) (by decide)
  show TM.steps trans 38 (blankCfg St.A) = _
  rw [h]
  simp only [FCfg.toCfg, app_nil, visitR, w0, encW]
  congr 2
  simp only [app, rep, cons_false_blank]

/-- **The machine never halts if the word map can be applied for ever from `w0`.** -/
theorem never_halts_of_wIter (h : ∀ j, (wIter j w0).isSome) : ¬ HaltsFromBlank := by
  rintro ⟨n, d, hd, hs⟩
  obtain ⟨w', hw⟩ := Option.isSome_iff_exists.1 (h (n + 1))
  obtain ⟨m, hm, hr⟩ := wIter_sound _ w0 w' hw
  have hr' := steps_seq trans reach_w0 hr
  obtain ⟨k, hk⟩ : ∃ k, 38 + m = n + (k + 1) := ⟨38 + m - n - 1, by omega⟩
  rw [hk] at hr'
  have : TM.steps trans (n + (k + 1)) init = some ⟨blank, visitR w'.1 w'.2, .F⟩ := hr'
  rw [steps_halt trans hd hs k] at this
  cases this

theorem first_visits : (wIter 300 w0).isSome = true := by decide +kernel

end H18046
