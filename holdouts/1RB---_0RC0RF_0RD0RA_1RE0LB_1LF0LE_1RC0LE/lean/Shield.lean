import Machine
import TM.Shield
import Insert_1RB0RA1LC0RA0

/-!
# 1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE and 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE halt together

`Insert_1RB0RA1LC0RA0.lean` reduces the pair to `GoodPair`.  This file proves the conclusion without it, by a
different argument: cut the tape at a fixed cell and show that the part left of the cut is a *shield*
(`tools/lean/TM/Shield.lean`).

The second machine is this table started in state E (`halts_partner`).  Run this table from E for 73 steps and from A
for 152 steps.  Both heads are then on the first cell of the same right part `1101` (followed by blank tape), in
state F, and the parts left of the head are

    E run:  (10)^2 110101011010        A run:  (10)^2 11010101010101011010

(left to right; blank tape further left).  The A run's part is the E run's with the word `01010101` inserted.

Left of the cut the tape is always `(10)^m t`: a block `(10)^m` that the machine lengthens by one pair at each
visit to the left end, then a short tail `t`.  `pairs` lists 26 pairs of tails (with the parity of `m`), the E run's
and the A run's.  For each pair and each state in which the head can cross the cut leftwards (B, E, F), the head
comes back across the cut in the same state in both runs, with a pair of tails from the list again (`allOK`, checked
by the kernel with `asim`, an abstract run in which a visit to the block is one step: `gadget`).  Nothing is assumed
about the tape right of the cut, which is where the irregular region of defects lives.  So the runs from E and from A
halt together (`halts_iff_partner`), whatever that region does.

Kernel only (no `native_decide`).
-/

namespace H21494

open TM

set_option maxRecDepth 100000
set_option linter.deprecated false

/-! ## The block `(10)^m` -/

/-- E sweeps left over `1 0 1 0 ...`, two cells per two steps. -/
theorem sweepL : ∀ (j : Nat) (L X : Tape),
    TM.steps trans (2 * j) ⟨rep j [true, false] L, cons false X, .E⟩ =
      some ⟨L, cons false (rep j [false, true] X), .E⟩ := by
  intro j
  induction j with
  | zero => intro L X; rfl
  | succ j ih =>
    intro L X
    have h2 : TM.steps trans 2 ⟨rep (j + 1) [true, false] L, cons false X, .E⟩ =
        some ⟨rep j [true, false] L, cons false (app [false, true] X), .E⟩ := rfl
    have := steps_seq trans h2 (ih L (app [false, true] X))
    rw [rep_app_comm] at this
    exact steps_congr trans (by omega) this

/-- A sweeps right over `0 1 0 1 ...`, four cells per four steps (states A B F C). -/
theorem sweepR : ∀ (j : Nat) (L X : Tape),
    TM.steps trans (4 * j) ⟨L, rep (2 * j) [false, true] X, .A⟩ =
      some ⟨rep (2 * j) [false, true] L, X, .A⟩ := by
  intro j
  induction j with
  | zero => intro L X; rfl
  | succ j ih =>
    intro L X
    have e : 2 * (j + 1) = 2 * j + 2 := by omega
    have h4 : TM.steps trans 4 ⟨L, rep (2 * j + 2) [false, true] X, .A⟩ =
        some ⟨rep 2 [false, true] L, rep (2 * j) [false, true] X, .A⟩ := by
      show TM.steps trans 4 ⟨L, app [false, true] (app [false, true] (rep (2 * j) [false, true] X)), .A⟩ = _
      rfl
    have := steps_seq trans h4 (ih (rep 2 [false, true] L) X)
    rw [← rep_add] at this
    rw [e]
    exact steps_congr trans (by omega) this

/-- **A visit to the block.**  E on the block's right end (a 0) sweeps to the left end of the tape, adds one pair
there and returns: `4m + 3` steps later the head is just right of the block `(10)^(m+1)`, in A if `m` is even and in
F if `m` is odd. -/
theorem gadget (m : Nat) (R : Tape) :
    TM.steps trans (4 * m + 3) ⟨rep m [true, false] blank, cons false R, .E⟩ =
      some ⟨rep (m + 1) [false, true] blank, R, if m % 2 = 0 then .A else .F⟩ := by
  have h1 := sweepL m blank R
  have h3 : TM.steps trans 3 ⟨blank, cons false (rep m [false, true] R), .E⟩ =
      some ⟨app [false, true] blank, rep m [false, true] R, .A⟩ := rfl
  have h13 := steps_seq trans h1 h3
  obtain ⟨j, hj | hj⟩ : ∃ j, m = 2 * j ∨ m = 2 * j + 1 := ⟨m / 2, by omega⟩
  · subst hj
    have h5 := steps_seq trans h13 (sweepR j (app [false, true] blank) R)
    rw [rep_app_comm] at h5
    have e : (2 * j) % 2 = 0 := by omega
    rw [if_pos e]
    exact steps_congr trans (by omega) h5
  · subst hj
    have e1 : rep (2 * j + 1) [false, true] R = rep (2 * j) [false, true] (app [false, true] R) := by
      rw [rep_app_comm]
    rw [e1] at h13
    have h5 := steps_seq trans h13 (sweepR j (app [false, true] blank) (app [false, true] R))
    have h6 : TM.steps trans 2 ⟨rep (2 * j) [false, true] (app [false, true] blank), app [false, true] R, .A⟩ =
        some ⟨app [false, true] (rep (2 * j) [false, true] (app [false, true] blank)), R, .F⟩ := rfl
    have h7 := steps_seq trans h5 h6
    have e2 : app [false, true] (rep (2 * j) [false, true] (app [false, true] blank)) =
        rep (2 * j + 1 + 1) [false, true] blank := by
      rw [rep_app_comm]; rfl
    rw [e2] at h7
    have e : ¬ (2 * j + 1) % 2 = 0 := by omega
    rw [if_neg e]
    exact steps_congr trans (by omega) h7

/-- The block seen from its right end, after the head has stepped onto its last cell. -/
theorem block_tail (m : Nat) : tail (rep (m + 1) [false, true] blank) = rep (m + 1) [true, false] blank := by
  show cons true (rep m [false, true] blank) = rep (m + 1) [true, false] blank
  have h1 : cons true (rep m [false, true] blank) = rep m [true, false] (app [true] blank) :=
    rep_rotate m [true] [false, true] [true, false] rfl blank
  have h2 : rep (m + 1) [true, false] blank = rep m [true, false] (app [true, false] blank) := by
    rw [rep_app_comm]
  rw [h1, h2]
  show rep m [true, false] (cons true blank) = rep m [true, false] (cons true (cons false blank))
  rw [cons_false_blank]

/-! ## The abstract run of a visit -/

/-- Parity as a number. -/
def pm (p : Bool) : Nat := if p then 1 else 0

/-- A run on `(10)^m` followed by the finite word `lw` (left of the head, nearest first) and `rw` (head on its first
cell), until the head leaves `rw` at its right end.  Only the parity `p` of `m` and a lower bound `n` for `m` are
known.  When the head steps left onto the block in state E, the visit to the block is `gadget`; in another state the
block's last pair is moved into the word (a *split*).  Result: parity, lower bound, word, state. -/
def asim : Nat → Bool → Nat → List Bool → List Bool → St → Option (Bool × Nat × List Bool × St)
  | _, p, n, lw, [], s => some (p, n, lw, s)
  | 0, _, _, _, _ :: _, _ => none
  | f + 1, p, n, lw, a :: rw, s =>
    match trans s a with
    | none => none
    | some (w, .R, s') => asim f p n (w :: lw) rw s'
    | some (w, .L, s') =>
      match lw with
      | b :: lw' => asim f p n lw' (b :: w :: rw) s'
      | [] =>
        if s' = .E then
          (if 1 ≤ n then asim f (!p) (n + 1) [] (w :: rw) (if p then .F else .A) else none)
        else if 2 ≤ n then asim f (!p) (n - 1) [true] (false :: w :: rw) s'
        else none

theorem pm_not (p : Bool) (m : Nat) (h : m % 2 = pm p) : (m + 1) % 2 = pm (!p) := by
  cases p <;> simp [pm] at * <;> omega

theorem asim_sound : ∀ (f : Nat) (p : Bool) (n : Nat) (lw rw : List Bool) (s : St) (r : Bool × Nat × List Bool × St),
    asim f p n lw rw s = some r → ∀ m, n ≤ m → m % 2 = pm p →
      (m - n + r.2.1) % 2 = pm r.1 ∧ r.2.1 ≤ m - n + r.2.1 ∧ ∃ k, ∀ R : Tape,
        TM.steps trans k ⟨app lw (rep m [false, true] blank), app rw R, s⟩ =
          some ⟨app r.2.2.1 (rep (m - n + r.2.1) [false, true] blank), R, r.2.2.2⟩ := by
  intro f
  induction f with
  | zero =>
    intro p n lw rw s r h m hm hp
    cases rw with
    | nil =>
      simp only [asim, Option.some.injEq] at h; subst h
      refine ⟨by simpa [Nat.sub_add_cancel hm] using hp, by omega, 0, fun R => ?_⟩
      simp only [Nat.sub_add_cancel hm]; rfl
    | cons a rw => simp [asim] at h
  | succ f ih =>
    intro p n lw rw s r h m hm hp
    cases rw with
    | nil =>
      simp only [asim, Option.some.injEq] at h; subst h
      refine ⟨by simpa [Nat.sub_add_cancel hm] using hp, by omega, 0, fun R => ?_⟩
      simp only [Nat.sub_add_cancel hm]; rfl
    | cons a rw =>
      simp only [asim] at h
      rcases ht : trans s a with _ | ⟨w, d, s'⟩
      · rw [ht] at h; cases h
      · rw [ht] at h
        cases d with
        | R =>
          simp only at h
          obtain ⟨h1, h2, k, hk⟩ := ih p n (w :: lw) rw s' r h m hm hp
          refine ⟨h1, h2, k + 1, fun R => ?_⟩
          have hs : TM.step trans ⟨app lw (rep m [false, true] blank), app (a :: rw) R, s⟩ =
              some ⟨app (w :: lw) (rep m [false, true] blank), app rw R, s'⟩ := by
            simp [TM.step, ht]
          rw [steps_succ_of_step trans k hs]; exact hk R
        | L =>
          simp only at h
          cases lw with
          | cons b lw' =>
            simp only at h
            obtain ⟨h1, h2, k, hk⟩ := ih p n lw' (b :: w :: rw) s' r h m hm hp
            refine ⟨h1, h2, k + 1, fun R => ?_⟩
            have hs : TM.step trans ⟨app (b :: lw') (rep m [false, true] blank), app (a :: rw) R, s⟩ =
                some ⟨app lw' (rep m [false, true] blank), app (b :: w :: rw) R, s'⟩ := by
              simp [TM.step, ht]
            rw [steps_succ_of_step trans k hs]; exact hk R
          | nil =>
            simp only at h
            by_cases hE : s' = .E
            · rw [if_pos hE] at h
              by_cases hn : 1 ≤ n
              · rw [if_pos hn] at h
                subst hE
                obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
                obtain ⟨h1, h2, k, hk⟩ := ih (!p) (n + 1) [] (w :: rw) _ r h (m' + 2) (by omega)
                  (pm_not p _ hp)
                have e3 : m' + 2 - (n + 1) + r.2.1 = m' + 1 - n + r.2.1 := by omega
                rw [e3] at h1 h2 hk
                refine ⟨h1, h2, 1 + (4 * (m' + 1) + 3) + k, fun R => ?_⟩
                have hs : TM.steps trans 1 ⟨app [] (rep (m' + 1) [false, true] blank), app (a :: rw) R, s⟩ =
                    some ⟨rep (m' + 1) [true, false] blank, cons false (cons w (app rw R)), .E⟩ := by
                  rw [← block_tail]; simp [TM.steps, TM.step, ht]
                have hg := gadget (m' + 1) (cons w (app rw R))
                have hst : (if (m' + 1) % 2 = 0 then St.A else St.F) = (if p then .F else .A) := by
                  cases p <;> simp [pm] at hp <;> simp <;> omega
                rw [hst] at hg
                exact steps_seq trans (steps_seq trans hs hg) (hk R)
              · rw [if_neg hn] at h; cases h
            · rw [if_neg hE] at h
              by_cases hn : 2 ≤ n
              · rw [if_pos hn] at h
                obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
                have hp' : m' % 2 = pm (!p) := by cases p <;> simp [pm] at * <;> omega
                obtain ⟨h1, h2, k, hk⟩ := ih (!p) (n - 1) [true] (false :: w :: rw) s' r h m' (by omega) hp'
                have e3 : m' - (n - 1) + r.2.1 = m' + 1 - n + r.2.1 := by omega
                rw [e3] at h1 h2 hk
                refine ⟨h1, h2, k + 1, fun R => ?_⟩
                have hs : TM.step trans ⟨app [] (rep (m' + 1) [false, true] blank), app (a :: rw) R, s⟩ =
                    some ⟨app [true] (rep m' [false, true] blank), app (false :: w :: rw) R, s'⟩ := by
                  simp [TM.step, ht]
                rw [steps_succ_of_step trans k hs]; exact hk R
              · rw [if_neg hn] at h; cases h

/-! ## The 26 pairs of tails -/

/-- `(parity of m, tail, parity of m, tail)` for the E run and the A run; tails as left streams (nearest cell
first).  Written by `py/shield.py`, which finds them from the two runs and closes the set under every visit. -/
def pairs : List (Bool × List Bool × Bool × List Bool) := [
  (false, [false, false, false, false, true, false, true, false, true, false, true, true], false, [false, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true]),
  (false, [false, false, true, false, true, false, true, false, true, false], false, [false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false]),
  (false, [false, false, true, false, true, false, true, false, true, false, true, true], false, [false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true]),
  (false, [false, true, false, false, true, false, true, false, true, false], false, [false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false]),
  (false, [false, true, false, false, true, false, true, false, true, false, true, true], false, [false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true]),
  (false, [false, true, false, true, true, false, true, false, true, false], false, [false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false]),
  (false, [false, true, false, true, true, false, true, false, true, false, true, true], false, [false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true]),
  (false, [false, true, true, false, true, false, true, false, true, false], false, [false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false]),
  (false, [false, true, true, false, true, false, true, false, true, false, true, true], false, [false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true]),
  (false, [true, false, false, false, true, false, true, false, true, false, true, true], false, [true, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true]),
  (false, [true, false, true, false, true, false, true, false, true, false], false, [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false]),
  (false, [true, false, true, false, true, false, true, false, true, false, true, true], false, [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true]),
  (false, [true, true, false, false, true, false, true, false, true, false], false, [true, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false]),
  (false, [true, true, false, false, true, false, true, false, true, false, true, true], false, [true, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true]),
  (false, [true, true, false, true, true, false, true, false, true, false], false, [true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false]),
  (false, [true, true, false, true, true, false, true, false, true, false, true, true], false, [true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true]),
  (false, [true, true, true, false, true, false, true, false, true, false], false, [true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false]),
  (false, [true, true, true, false, true, false, true, false, true, false, true, true], false, [true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true]),
  (true, [false, false, true, false, true, false, true, false, true, false, true, true], true, [false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true]),
  (true, [false, true, false, false, true, false, true, false, true, false, true, true], true, [false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true]),
  (true, [false, true, false, true, true, false, true, false, true, false, true, true], true, [false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true]),
  (true, [false, true, true, false, true, false, true, false, true, false, true, true], true, [false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true]),
  (true, [true, false, true, false, true, false, true, false, true, false, true, true], true, [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true]),
  (true, [true, true, false, false, true, false, true, false, true, false, true, true], true, [true, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true]),
  (true, [true, true, false, true, true, false, true, false, true, false, true, true], true, [true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true]),
  (true, [true, true, true, false, true, false, true, false, true, false, true, true], true, [true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true])
]

/-- The word `(01)^j` as a left stream: `(10)^j` read leftwards. -/
def padFT (j : Nat) : List Bool := (List.replicate j [false, true]).flatten

theorem app_padFT (j : Nat) (S : Tape) : app (padFT j) S = rep j [false, true] S := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show app ([false, true] ++ padFT j) S = rep (j + 1) [false, true] S
    rw [← app_app, ih]; rfl

/-- `lw` is the tail `t` followed by `j` more pairs of the block. -/
def matchTail (lw t : List Bool) : Option Nat :=
  if lw = t ++ padFT ((lw.length - t.length) / 2) then some ((lw.length - t.length) / 2) else none

theorem matchTail_eq {lw t : List Bool} {j : Nat} (h : matchTail lw t = some j) : lw = t ++ padFT j := by
  unfold matchTail at h
  split at h
  · rename_i hh; cases h; exact hh
  · cases h

def FUEL : Nat := 2000

/-- The least block length a pair needs: 2 if its tails begin (at the left) with a 0, else 1. -/
def needOf (e : Bool × List Bool × Bool × List Bool) : Nat := if e.2.1.getLast? = some false then 2 else 1

/-- One pair and one state of entry: both visits come back in the same state, with a pair of the list. -/
def visitOK (e : Bool × List Bool × Bool × List Bool) (q : St) : Bool :=
  match e with
  | (ps, a :: ts, pl, b :: tl) =>
    match asim FUEL ps (needOf e) ts [a] q, asim FUEL pl (needOf e) tl [b] q with
    | some (ps', ns, lws, ss), some (pl', nl, lwl, sl) =>
      ss == sl && pairs.any (fun e' =>
        match matchTail lws e'.2.1, matchTail lwl e'.2.2.2 with
        | some js, some jl =>
          (xor ps' (js % 2 == 1)) == e'.1 && (xor pl' (jl % 2 == 1)) == e'.2.2.1 &&
            decide (needOf e' ≤ ns + js) && decide (needOf e' ≤ nl + jl)
        | _, _ => false)
    | _, _ => false
  | _ => false

def allOK : Bool := pairs.all (fun e => visitOK e .B && visitOK e .E && visitOK e .F)

theorem allOK_true : allOK = true := by decide

/-! ## The shield -/

/-- The two left parts: a pair of tails from the list, after blocks of at least two pairs with the right parities. -/
def P (Ls Ll : Tape) : Prop :=
  ∃ e ∈ pairs, ∃ a b : Nat, needOf e ≤ a ∧ needOf e ≤ b ∧ a % 2 = pm e.1 ∧ b % 2 = pm e.2.2.1 ∧
    Ls = app e.2.1 (rep a [false, true] blank) ∧ Ll = app e.2.2.2 (rep b [false, true] blank)

theorem parity_step (p : Bool) (x j : Nat) (hx : x % 2 = pm p) (q : Bool)
    (hq : (xor p (j % 2 == 1)) = q) : (x + j) % 2 = pm q := by
  subst hq
  have h := Nat.add_mod x j 2
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;> cases p <;> simp [pm, hj] at hx ⊢ <;> omega

theorem left_moves (s : St) (b w : Bool) (q : St) (h : trans s b = some (w, .L, q)) :
    q = .B ∨ q = .E ∨ q = .F := by
  cases s <;> cases b <;> simp [trans] at h <;> obtain ⟨_, rfl⟩ := h <;> simp

theorem visit (e : Bool × List Bool × Bool × List Bool) (he : e ∈ pairs) (q : St) (hv : visitOK e q = true)
    (a b : Nat) (ha : needOf e ≤ a) (hb : needOf e ≤ b) (hpa : a % 2 = pm e.1) (hpb : b % 2 = pm e.2.2.1) :
    ∃ ks kl s' Ls' Ll', P Ls' Ll' ∧ ∀ R : Tape,
      TM.steps trans ks ⟨tail (app e.2.1 (rep a [false, true] blank)),
        cons (app e.2.1 (rep a [false, true] blank) 0) R, q⟩ = some ⟨Ls', R, s'⟩ ∧
      TM.steps trans kl ⟨tail (app e.2.2.2 (rep b [false, true] blank)),
        cons (app e.2.2.2 (rep b [false, true] blank) 0) R, q⟩ = some ⟨Ll', R, s'⟩ := by
  obtain ⟨ps, ts, pl, tl⟩ := e
  cases ts with
  | nil => simp [visitOK] at hv
  | cons a0 ts =>
    cases tl with
    | nil => simp [visitOK] at hv
    | cons b0 tl =>
      simp only [visitOK] at hv
      generalize hn0 : needOf (ps, a0 :: ts, pl, b0 :: tl) = n0 at hv ha hb
      rcases h1 : asim FUEL ps n0 ts [a0] q with _ | ⟨ps', ns, lws, ss⟩ <;> rw [h1] at hv
      · simp at hv
      rcases h2 : asim FUEL pl n0 tl [b0] q with _ | ⟨pl', nl, lwl, sl⟩ <;> rw [h2] at hv
      · simp at hv
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hv
      obtain ⟨hss, e', he', hm⟩ := hv
      rcases hj1 : matchTail lws e'.2.1 with _ | js <;> rw [hj1] at hm
      · simp at hm
      rcases hj2 : matchTail lwl e'.2.2.2 with _ | jl <;> rw [hj2] at hm
      · simp at hm
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      obtain ⟨⟨⟨hq1, hq2⟩, hn1⟩, hn2⟩ := hm
      obtain ⟨hA1, hA2, ks, hks⟩ := asim_sound FUEL ps n0 ts [a0] q _ h1 a ha hpa
      obtain ⟨hB1, hB2, kl, hkl⟩ := asim_sound FUEL pl n0 tl [b0] q _ h2 b hb hpb
      simp only at hA1 hA2 hks hB1 hB2 hkl
      refine ⟨ks, kl, ss, app e'.2.1 (rep (a - n0 + ns + js) [false, true] blank),
        app e'.2.2.2 (rep (b - n0 + nl + jl) [false, true] blank), ?_, fun R => ⟨?_, ?_⟩⟩
      · exact ⟨e', he', _, _, by omega, by omega, parity_step _ _ _ hA1 _ hq1, parity_step _ _ _ hB1 _ hq2,
          rfl, rfl⟩
      · have := hks R
        rw [matchTail_eq hj1, ← app_app, app_padFT, (rep_add _ _ _ _).symm] at this
        rw [show a - n0 + ns + js = js + (a - n0 + ns) by omega]; exact this
      · have := hkl R
        rw [matchTail_eq hj2, ← app_app, app_padFT, (rep_add _ _ _ _).symm, ← hss] at this
        rw [show b - n0 + nl + jl = jl + (b - n0 + nl) by omega]; exact this

theorem shield : Shield trans P := by
  intro Ls Ll hP s b w q hq
  obtain ⟨e, he, a, b', ha, hb, hpa, hpb, rfl, rfl⟩ := hP
  have hall := allOK_true
  simp only [allOK, List.all_eq_true, Bool.and_eq_true] at hall
  obtain ⟨⟨hB, hE⟩, hF⟩ := hall e he
  rcases left_moves s b w q hq with rfl | rfl | rfl
  · exact visit e he _ hB a b' ha hb hpa hpb
  · exact visit e he _ hE a b' ha hb hpa hpb
  · exact visit e he _ hF a b' ha hb hpa hpb

/-! ## The start -/

theorem at_E : TM.fsteps trans 73 (FCfg.blank .E) =
    some ⟨[false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true],
      [true, true, false, true], .F⟩ := by decide

theorem at_A : TM.fsteps trans 152 (FCfg.blank .A) =
    some ⟨[false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false,
      true, false, true, true, false, true, false, true], [true, true, false, true], .F⟩ := by decide

theorem P_start : P (app [false, true, false, true, true, false, true, false, true, false, true, true, false, true,
      false, true] blank)
    (app [false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false,
      true, false, true, true, false, true, false, true] blank) := by
  refine ⟨(false, [false, true, false, true, true, false, true, false, true, false, true, true],
    false, [false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true]), by decide, 2, 2, by decide, by decide, rfl, rfl, ?_, ?_⟩
  · show _ = app _ (app [false, true, false, true] blank)
    rw [app_app]; rfl
  · show _ = app _ (app [false, true, false, true] blank)
    rw [app_app]; rfl

/-- **The table started in E and started in A halt together**, with no condition. -/
theorem halts_E_iff_A : Halts trans (blankCfg .E) ↔ Halts trans (blankCfg .A) := by
  rw [halts_iff_of_steps' trans (blank_reaches trans at_E), halts_iff_of_steps' trans (blank_reaches trans at_A)]
  exact halts_iff_of_shield trans shield P_start [] _ _

/-- **1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE halts from blank tape if and only if
1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE does.** -/
theorem halts_iff_partner : Halts trans (blankCfg .A) ↔ Halts Y1RB0RA1LC0RA.trans (blankCfg .A) := by
  rw [← halts_E_iff_A]; exact halts_partner

end H21494
