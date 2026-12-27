import Cycle
import Sizes
import Reach

/-!
# The phases of the early regime, for every size

A phase starts with `P X Y t`: the gadget, `(10)^X`, the marker `111 0`, `(10)^Y`, a `0`, `(10)^t`, then blank tape; the head
is on the first cell in state C.  `next` gives the next phase from the three numbers, or says that the machine halts.

* `next_go`: if `next X Y t = .go X' Y' t'`, the machine goes from `P X Y t` to `P X' Y' t'`.
* `next_halts`: if `next X Y t = .halts`, the machine halts from `P X Y t`.

Both hold for all `X`, `Y`, `t`.  `next` gives no answer (`.none`) when `X` is odd, when `X % 12 = 2` (but for one case with `t = 1`), when
the head finds the end `0 (10)^t` in state D with `t` odd and at least 3, and when `Y + 15 (X / 12) < 26`.

A phase is `X / 12` transfer cycles (`Cycle.lean`) and an end.  The sixteen ends are computed by the checked simulator of
`Sizes.lean`, with the size of the block left open.

`blank_reaches_230`: from blank tape the machine comes to `P 230 14 3`.  There `next` has no answer: `230 % 12 = 2`.
-/

namespace H65987

open TM
open Sizes (lits C go goHalt go_reach goHalt_halts den_lits)

def gw : List Bool := [false, true, false, true, false, true, true, true, false, true, false, false, true, false, true, true, false]
def mk : List Bool := [true, true, true, false]
def t1 : List Bool := [true, false]
def t2 : List Bool := [true, false, true, false]

/-- The start of a phase. -/
def P (X Y t : Nat) : Config :=
  ⟨blank, app gw (rep X t1 (app mk (rep Y t1 (cons false (rep t t1 blank))))), .C⟩

inductive Next where
  | go (X Y t : Nat)
  | halts
  | none
  deriving DecidableEq, Repr

/-- The next phase; `N` is the length of the block after the transfer cycles, `r` what is left of `X`. -/
def nextN (r N t : Nat) : Next :=
  if N < 26 then .none else
  match r, N % 2, t with
  | 0, 1, t + 1 => .go (N - 7) 11 t
  | 4, 0, t + 1 => .go (N) 8 t
  | 6, 1, t + 1 => .go (N + 5) 5 t
  | 8, 0, t + 1 => .go (N + 10) 2 t
  | 10, 1, t + 1 => .go (N + 3) 14 t
  | 0, 0, 1 => .halts
  | 2, 1, 1 => .halts
  | 4, 1, 1 => .halts
  | 6, 0, 1 => .halts
  | 8, 1, 1 => .halts
  | 10, 0, 1 => .halts
  | 0, 0, t + 2 => if t % 2 = 0 then .go (N - 10) 12 (t + 5) else .none
  | 4, 1, t + 2 => if t % 2 = 0 then .go (N - 3) 9 (t + 5) else .none
  | 6, 0, t + 2 => if t % 2 = 0 then .go (N + 2) 6 (t + 5) else .none
  | 8, 1, t + 2 => if t % 2 = 0 then .go (N + 7) 3 (t + 5) else .none
  | 10, 0, t + 2 => if t % 2 = 0 then .go (N + 12) 0 (t + 5) else .none
  | _, _, _ => .none

def next (X Y t : Nat) : Next := nextN (X % 12) (Y + 15 * (X / 12)) t

/-! ### The ends of a phase, with the block left open -/

def ten (n : Nat) : List Bool := (List.replicate n t1).flatten

theorem app_ten (n : Nat) (T : Tape) : app (ten n) T = rep n t1 T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : ten (n + 1) = t1 ++ ten n := rfl
    rw [e, ← app_app, ih]; rfl

theorem rep_t2 (n : Nat) (T : Tape) : rep n t2 T = rep (2 * n) t1 T := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega, rep_succ, rep_succ]; rfl

/-- Gadget, `(10)^r`, marker, `(10)^(2 (12 + x 0) + e)`, then `T`. -/
def st (r e : Nat) (T : Sizes.Side) : C := ⟨[], lits gw (lits (ten r) (lits mk (.v t2 12 0 :: lits (ten e) T))), .C⟩
/-- Gadget, `(10)^(2 (k + x 0))`, marker, `(10)^b`, then `T`. -/
def en (k b : Nat) (T : Sizes.Side) : Sizes.Side := lits gw (.v t2 k 0 :: lits mk (lits (ten b) T))

theorem st_cfg (r e m : Nat) (T : Sizes.Side) (x : Nat → Nat) (hx : x 0 = m) :
    (st r e T).cfg x = ⟨blank, app gw (rep r t1 (app mk (rep (2 * (12 + m) + e) t1 (Sizes.den x T)))), .C⟩ := by
  simp only [st, C.cfg, den_lits, Sizes.den, app_ten, rep_t2, hx, rep_add]

theorem en_cfg (k b m : Nat) (T : Sizes.Side) (x : Nat → Nat) (hx : x 0 = m) :
    Sizes.den x (en k b T) = app gw (rep (2 * (k + m)) t1 (app mk (rep b t1 (Sizes.den x T)))) := by
  simp only [en, den_lits, Sizes.den, app_ten, rep_t2, hx]

def pick (m s : Nat) : Nat → Nat := fun i => if i = 0 then m else s

/-- The transfer cycles of a phase. -/
theorem to_end (q r Y t : Nat) :
    steps (ccost r q) (P (12 * q + 2 * r) Y t) =
      some ⟨blank, app gw (rep (2 * r) t1 (app mk (rep (Y + 15 * q) t1 (cons false (rep t t1 blank))))), .C⟩ := by
  have h := cycles q r (rep Y t1 (cons false (rep t t1 blank)))
  have e : ∀ x R, cyc x R = ⟨blank, app gw (rep (2 * x) t1 (app mk R)), .C⟩ := fun x R => by
    rw [← rep_t2]; rfl
  rw [e, e] at h
  rw [show 2 * (r + 6 * q) = 12 * q + 2 * r by omega] at h
  rw [show Y + 15 * q = 15 * q + Y by omega, rep_add]
  exact h

def tA : Sizes.Side := [.c false, .c true, .c false, .v t1 0 1]
def tA' : Sizes.Side := [.c false, .v t1 0 1]
def tD : Sizes.Side := [.c false, .v t2 1 1]
def tD' : Sizes.Side := [.c false, .v t2 2 1, .c true, .c false]
def tH : Sizes.Side := [.c false, .c true, .c false]

theorem end_A {r e k b : Nat} (h : go .C (en k b tA') 5000 (st (2 * r) e tA) = true) (q Y t m : Nat)
    (hm : Y + 15 * q = 2 * (12 + m) + e) : ∃ n, steps n (P (12 * q + 2 * r) Y (t + 1)) = some (P (2 * (k + m)) b t) := by
  obtain ⟨n, hn⟩ := go_reach _ _ _ _ h (pick m t)
  rw [st_cfg _ _ m _ _ rfl] at hn
  have h1 := to_end q r Y (t + 1)
  rw [hm] at h1
  have e1 : Sizes.den (pick m t) tA = cons false (rep (t + 1) t1 blank) := by
    show cons false (cons true (cons false (rep (0 + t) t1 blank))) = _
    rw [Nat.zero_add]; rfl
  have e2 : Sizes.den (pick m t) tA' = cons false (rep t t1 blank) := by
    show cons false (rep (0 + t) t1 blank) = _
    rw [Nat.zero_add]
  rw [e1] at hn
  refine ⟨_, steps_seq trans h1 (Eq.trans hn ?_)⟩
  simp only [C.cfg, en_cfg k b m _ (pick m t) rfl, P, e2]; rfl

theorem end_D {r e k b : Nat} (h : go .C (en k b tD') 5000 (st (2 * r) e tD) = true) (q Y s m : Nat)
    (hm : Y + 15 * q = 2 * (12 + m) + e) :
    ∃ n, steps n (P (12 * q + 2 * r) Y (2 * s + 2)) = some (P (2 * (k + m)) b (2 * s + 5)) := by
  obtain ⟨n, hn⟩ := go_reach _ _ _ _ h (pick m s)
  rw [st_cfg _ _ m _ _ rfl] at hn
  have h1 := to_end q r Y (2 * s + 2)
  rw [hm] at h1
  have e1 : Sizes.den (pick m s) tD = cons false (rep (2 * s + 2) t1 blank) := by
    simp only [tD, Sizes.den, pick, rep_t2]
    rw [show 2 * (1 + if (1 : Nat) = 0 then m else s) = 2 * s + 2 by simp; omega]
  have e2 : Sizes.den (pick m s) tD' = cons false (rep (2 * s + 5) t1 blank) := by
    simp only [tD', Sizes.den, pick, rep_t2]
    rw [show 2 * (2 + if (1 : Nat) = 0 then m else s) = 2 * s + 4 by simp; omega]
    rw [show 2 * s + 5 = 2 * s + 4 + 1 by omega, rep_add (2 * s + 4) 1]; rfl
  rw [e1] at hn
  refine ⟨_, steps_seq trans h1 (Eq.trans hn ?_)⟩
  simp only [C.cfg, en_cfg k b m _ (pick m s) rfl, P, e2]; rfl

theorem end_H {r e : Nat} (h : goHalt 5000 (st (2 * r) e tH) = true) (q Y m : Nat)
    (hm : Y + 15 * q = 2 * (12 + m) + e) : Halts trans (P (12 * q + 2 * r) Y 1) := by
  obtain ⟨n, c, hn, hc⟩ := goHalt_halts _ _ h (pick m 0)
  rw [st_cfg _ _ m _ _ rfl] at hn
  have h1 := to_end q r Y 1
  rw [hm] at h1
  exact ⟨_, c, steps_seq trans h1 hn, hc⟩

theorem A0 : go .C (en 9 11 tA') 5000 (st (2 * 0) 1 tA) = true := by decide +kernel
theorem A4 : go .C (en 12 8 tA') 5000 (st (2 * 2) 0 tA) = true := by decide +kernel
theorem A6 : go .C (en 15 5 tA') 5000 (st (2 * 3) 1 tA) = true := by decide +kernel
theorem A8 : go .C (en 17 2 tA') 5000 (st (2 * 4) 0 tA) = true := by decide +kernel
theorem A10 : go .C (en 14 14 tA') 5000 (st (2 * 5) 1 tA) = true := by decide +kernel
theorem D0 : go .C (en 7 12 tD') 5000 (st (2 * 0) 0 tD) = true := by decide +kernel
theorem D4 : go .C (en 11 9 tD') 5000 (st (2 * 2) 1 tD) = true := by decide +kernel
theorem D6 : go .C (en 13 6 tD') 5000 (st (2 * 3) 0 tD) = true := by decide +kernel
theorem D8 : go .C (en 16 3 tD') 5000 (st (2 * 4) 1 tD) = true := by decide +kernel
theorem D10 : go .C (en 18 0 tD') 5000 (st (2 * 5) 0 tD) = true := by decide +kernel
theorem Z0 : goHalt 5000 (st (2 * 0) 0 tH) = true := by decide +kernel
theorem Z2 : goHalt 5000 (st (2 * 1) 1 tH) = true := by decide +kernel
theorem Z4 : goHalt 5000 (st (2 * 2) 1 tH) = true := by decide +kernel
theorem Z6 : goHalt 5000 (st (2 * 3) 0 tH) = true := by decide +kernel
theorem Z8 : goHalt 5000 (st (2 * 4) 1 tH) = true := by decide +kernel
theorem Z10 : goHalt 5000 (st (2 * 5) 0 tH) = true := by decide +kernel

/-! ### The map -/

theorem split_X {X r : Nat} (h : X % 12 = 2 * r) : X = 12 * (X / 12) + 2 * r := by omega

set_option maxHeartbeats 2000000 in
/-- **The next phase.** -/
theorem next_go {X Y t X' Y' t' : Nat} (h : next X Y t = .go X' Y' t') : ∃ n, steps n (P X Y t) = some (P X' Y' t') := by
  unfold next nextN at h
  split at h
  · cases h
  rename_i hN
  split at h
  · rename_i t0 hr he
    injection h with h1 h2 h3; subst h2 h3
    have hx := split_X (r := 0) hr
    have := end_A A0 (X / 12) Y t0 ((Y + 15 * (X / 12) - 25) / 2) (by omega)
    rw [← hx] at this
    rwa [show 2 * (9 + (Y + 15 * (X / 12) - 25) / 2) = X' by omega] at this
  · rename_i t0 hr he
    injection h with h1 h2 h3; subst h2 h3
    have hx := split_X (r := 2) hr
    have := end_A A4 (X / 12) Y t0 ((Y + 15 * (X / 12) - 24) / 2) (by omega)
    rw [← hx] at this
    rwa [show 2 * (12 + (Y + 15 * (X / 12) - 24) / 2) = X' by omega] at this
  · rename_i t0 hr he
    injection h with h1 h2 h3; subst h2 h3
    have hx := split_X (r := 3) hr
    have := end_A A6 (X / 12) Y t0 ((Y + 15 * (X / 12) - 25) / 2) (by omega)
    rw [← hx] at this
    rwa [show 2 * (15 + (Y + 15 * (X / 12) - 25) / 2) = X' by omega] at this
  · rename_i t0 hr he
    injection h with h1 h2 h3; subst h2 h3
    have hx := split_X (r := 4) hr
    have := end_A A8 (X / 12) Y t0 ((Y + 15 * (X / 12) - 24) / 2) (by omega)
    rw [← hx] at this
    rwa [show 2 * (17 + (Y + 15 * (X / 12) - 24) / 2) = X' by omega] at this
  · rename_i t0 hr he
    injection h with h1 h2 h3; subst h2 h3
    have hx := split_X (r := 5) hr
    have := end_A A10 (X / 12) Y t0 ((Y + 15 * (X / 12) - 25) / 2) (by omega)
    rw [← hx] at this
    rwa [show 2 * (14 + (Y + 15 * (X / 12) - 25) / 2) = X' by omega] at this
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · rename_i t0 hr he
    split at h
    · rename_i ht
      injection h with h1 h2 h3; subst h2 h3
      have hx := split_X (r := 0) hr
      have := end_D D0 (X / 12) Y (t0 / 2) ((Y + 15 * (X / 12) - 24) / 2) (by omega)
      rw [← hx] at this
      rwa [show 2 * (7 + (Y + 15 * (X / 12) - 24) / 2) = X' by omega, show 2 * (t0 / 2) + 2 = t0 + 2 by omega,
        show 2 * (t0 / 2) + 5 = t0 + 5 by omega] at this
    · cases h
  · rename_i t0 hr he
    split at h
    · rename_i ht
      injection h with h1 h2 h3; subst h2 h3
      have hx := split_X (r := 2) hr
      have := end_D D4 (X / 12) Y (t0 / 2) ((Y + 15 * (X / 12) - 25) / 2) (by omega)
      rw [← hx] at this
      rwa [show 2 * (11 + (Y + 15 * (X / 12) - 25) / 2) = X' by omega, show 2 * (t0 / 2) + 2 = t0 + 2 by omega,
        show 2 * (t0 / 2) + 5 = t0 + 5 by omega] at this
    · cases h
  · rename_i t0 hr he
    split at h
    · rename_i ht
      injection h with h1 h2 h3; subst h2 h3
      have hx := split_X (r := 3) hr
      have := end_D D6 (X / 12) Y (t0 / 2) ((Y + 15 * (X / 12) - 24) / 2) (by omega)
      rw [← hx] at this
      rwa [show 2 * (13 + (Y + 15 * (X / 12) - 24) / 2) = X' by omega, show 2 * (t0 / 2) + 2 = t0 + 2 by omega,
        show 2 * (t0 / 2) + 5 = t0 + 5 by omega] at this
    · cases h
  · rename_i t0 hr he
    split at h
    · rename_i ht
      injection h with h1 h2 h3; subst h2 h3
      have hx := split_X (r := 4) hr
      have := end_D D8 (X / 12) Y (t0 / 2) ((Y + 15 * (X / 12) - 25) / 2) (by omega)
      rw [← hx] at this
      rwa [show 2 * (16 + (Y + 15 * (X / 12) - 25) / 2) = X' by omega, show 2 * (t0 / 2) + 2 = t0 + 2 by omega,
        show 2 * (t0 / 2) + 5 = t0 + 5 by omega] at this
    · cases h
  · rename_i t0 hr he
    split at h
    · rename_i ht
      injection h with h1 h2 h3; subst h2 h3
      have hx := split_X (r := 5) hr
      have := end_D D10 (X / 12) Y (t0 / 2) ((Y + 15 * (X / 12) - 24) / 2) (by omega)
      rw [← hx] at this
      rwa [show 2 * (18 + (Y + 15 * (X / 12) - 24) / 2) = X' by omega, show 2 * (t0 / 2) + 2 = t0 + 2 by omega,
        show 2 * (t0 / 2) + 5 = t0 + 5 by omega] at this
    · cases h
  · cases h

set_option maxHeartbeats 2000000 in
/-- **The halting phases.** -/
theorem next_halts {X Y t : Nat} (h : next X Y t = .halts) : Halts trans (P X Y t) := by
  unfold next nextN at h
  split at h
  · cases h
  rename_i hN
  split at h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · rename_i hr he
    have := end_H Z0 (X / 12) Y ((Y + 15 * (X / 12) - 24) / 2) (by omega)
    rwa [← split_X (r := 0) hr] at this
  · rename_i hr he
    have := end_H Z2 (X / 12) Y ((Y + 15 * (X / 12) - 25) / 2) (by omega)
    rwa [← split_X (r := 1) hr] at this
  · rename_i hr he
    have := end_H Z4 (X / 12) Y ((Y + 15 * (X / 12) - 25) / 2) (by omega)
    rwa [← split_X (r := 2) hr] at this
  · rename_i hr he
    have := end_H Z6 (X / 12) Y ((Y + 15 * (X / 12) - 24) / 2) (by omega)
    rwa [← split_X (r := 3) hr] at this
  · rename_i hr he
    have := end_H Z8 (X / 12) Y ((Y + 15 * (X / 12) - 25) / 2) (by omega)
    rwa [← split_X (r := 4) hr] at this
  · rename_i hr he
    have := end_H Z10 (X / 12) Y ((Y + 15 * (X / 12) - 24) / 2) (by omega)
    rwa [← split_X (r := 5) hr] at this
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · cases h

/-! ### Many phases -/

/-- Follow `next` for at most `n` phases. -/
def follow : Nat → Nat × Nat × Nat → Next
  | 0, (X, Y, t) => .go X Y t
  | n + 1, (X, Y, t) =>
    match next X Y t with
    | .go X' Y' t' => follow n (X', Y', t')
    | o => o

theorem follow_go : ∀ (n : Nat) {X Y t X' Y' t' : Nat}, follow n (X, Y, t) = .go X' Y' t' →
    ∃ k, steps k (P X Y t) = some (P X' Y' t')
  | 0, _, _, _, _, _, _, h => by
    simp only [follow] at h; injection h with h1 h2 h3; subst h1 h2 h3; exact ⟨0, rfl⟩
  | n + 1, X, Y, t, _, _, _, h => by
    unfold follow at h
    split at h
    · rename_i h1
      obtain ⟨a, ha⟩ := next_go h1
      obtain ⟨b, hb⟩ := follow_go n h
      exact ⟨a + b, steps_seq trans ha hb⟩
    · rename_i hh; exact absurd h (hh _ _ _)

theorem follow_halts : ∀ (n : Nat) {X Y t : Nat}, follow n (X, Y, t) = .halts → Halts trans (P X Y t)
  | 0, _, _, _, h => by simp [follow] at h
  | n + 1, X, Y, t, h => by
    unfold follow at h
    split at h
    · rename_i h1
      obtain ⟨a, ha⟩ := next_go h1
      obtain ⟨b, c, hb, hc⟩ := follow_halts n h
      exact ⟨a + b, c, steps_seq trans ha hb, hc⟩
    · exact next_halts h

/-- From blank tape the machine comes to the phase `P 230 14 3`; there `next` has no answer. -/
theorem blank_reaches_230 : ∃ n, steps n init = some (P 230 14 3) := by
  have h := reach_16718
  have e : cyc 32 R0 = P 64 15 4 := by
    have e4 : rep 3 [true, false] (cons true blank) = rep 4 t1 blank := by
      rw [show (4 : Nat) = 3 + 1 by rfl, rep_add]
      show _ = rep 3 t1 (cons true (cons false blank))
      rw [cons_false_blank]; rfl
    show (⟨blank, app gw (rep 32 t2 (app mk (rep 15 t1 (cons false (rep 3 [true, false] (cons true blank)))))), .C⟩ : Config) = _
    rw [rep_t2, e4]; rfl
  rw [e] at h
  obtain ⟨n, hn⟩ := follow_go 5 (show follow 5 (64, 15, 4) = .go 230 14 3 by decide)
  exact ⟨16718 + n, steps_seq trans h hn⟩

/-- A phase that ends in a halt. -/
theorem halts_66 : Halts trans (P 66 5 1) := next_halts (by decide)

/-- Two phases: `P 78 5 2`, `P 100 5 1`, halt (after 51,469 steps on a simulator). -/
theorem halts_78 : Halts trans (P 78 5 2) := follow_halts 2 (by decide)

end H65987

#print axioms H65987.next_go
#print axioms H65987.next_halts
#print axioms H65987.blank_reaches_230
