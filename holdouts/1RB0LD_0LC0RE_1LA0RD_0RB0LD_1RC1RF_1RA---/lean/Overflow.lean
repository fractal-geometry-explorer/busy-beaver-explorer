import Machine
import No111
import LongP2
import ChainRules
import Chain

/-!
# 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---: what the carry does at the far end of the chain

`Chain.lean` follows `n` calls through a chain of regions as long as the carry stays inside it. Here the carry may
run off the far end into the tape beyond (the left end of the tape, which in the run is blank or `1 0`):

* `chain_gen`: `n` calls into a chain do what `absorbC` computes, and pass `(absorbC rs n).2` calls of protocol
  `lastNx` into the tape beyond, whatever those calls do there;
* `end_q0`: two blank cells take one Q0 call and become `1 0` (the left end grows), so
  `long_p2_blank_end`: **a long P2 whose carry passes at most one call off a chain ending in a Q0 region, onto two
  blank cells, comes back to a `Good` configuration**: an overflow onto a blank end is harmless;
* `end_break`, `break_digits`: a C-call into `1 0` followed by two blank cells does not keep the protocol: it comes
  back in D, and so does a C-call through any number of d0 digits 1 in front of it;
* `halt_one_end`: **a long P2 whose left tape is `1 1 0 1`, then `k` d0 digits 1, then `1 0` and two blank cells,
  halts** (after `28 + 12 k` steps), for every `k` and every tape beyond.

So at a long P2 the carry off the chain's far end is harmless onto a blank end and fatal onto `1 0`; which end the
run has at its overflows, and that its long P2s never meet a full counter, is what is still missing.
-/

namespace H122751

open TM

/-- The protocol the tape beyond a chain is called with (`t` for the empty chain). -/
def lastNx : Nat → List Reg → Nat
  | t, [] => t
  | _, r :: rs => lastNx r.nx rs

/-- What `n` calls do to a chain, and how many calls it passes on beyond its far end. -/
def absorbC : List Reg → Nat → List Reg × Nat
  | [], n => ([], n)
  | r :: rs, n => (r.upd n :: (absorbC rs (r.carry n)).1, (absorbC rs (r.carry n)).2)

/-- `n` calls into a chain: the chain does what `absorbC` says, and the calls passed beyond its far end do whatever
they do to the tape there. -/
theorem chain_gen : ∀ (rs : List Reg) (t : Nat), WF rs → (∀ r ∈ rs.head?, r.ty = t) →
    ∀ (n : Nat) (L L' : Tape), Pn (Q (lastNx t rs)) (absorbC rs n).2 L L' →
      Pn (Q t) n (encs rs L) (encs (absorbC rs n).1 L') := by
  intro rs
  induction rs with
  | nil => intro t _ _ n L L' h; exact h
  | cons r rs ih =>
    intro t hwf hty n L L' h
    have hwf' : WF rs := by
      cases rs with
      | nil => trivial
      | cons r2 rs => exact hwf.2
    have hty' : ∀ r2 ∈ rs.head?, r2.ty = r.nx := by
      cases rs with
      | nil => intro r2 hr; simp at hr
      | cons r2 rs => intro r3 hr; simp at hr; subst hr; exact hwf.1
    have := reg_n r n (encs rs L) (encs (absorbC rs (r.carry n)).1 L') (ih r.nx hwf' hty' (r.carry n) L L' h)
    have ht : r.ty = t := hty r (by simp)
    rw [ht] at this
    exact this

/-- Two blank cells, then `Z`. -/
def wz (Z : Tape) : Tape := cons false (cons false Z)

/-- The cells `1 0` (nearest the head first `0`, then `1`), then `Z`. -/
def wo (Z : Tape) : Tape := cons false (cons true Z)

/-- Two blank cells take one Q0 call and become `1 0`. -/
theorem end_q0 (Z : Tape) : Q0 (wz Z) (wo Z) := by
  refine ⟨?_, ?_⟩
  · intro R; exact ⟨1, rfl⟩
  · left; intro R; exact ⟨3, rfl⟩

/-- At most one call into two blank cells. -/
theorem end_pn (Z : Tape) (c : Nat) (hc : c ≤ 1) : ∃ L', Pn Q0 c (wz Z) L' := by
  rcases c with _ | _ | c
  · exact ⟨wz Z, rfl⟩
  · exact ⟨wo Z, wo Z, end_q0 Z, rfl⟩
  · omega

/-- The window run of `Chain.lean` for any three Q0 calls into the tape left of `1 1 0 1`. -/
theorem window_run (L L' R : Tape) (hc : Pn Q0 3 L L') :
    ∃ k l', 0 < k ∧ steps k ⟨wp L, cons false (cons true (cons true R)), .C⟩ =
      some ⟨l', cons true (cons true (cons true R)), .C⟩ ∧ l' 0 = true ∧ l' 1 = false := by
  obtain ⟨k, hk⟩ := r_window L L' R hc
  refine ⟨k, wp L', ?_, hk, rfl, rfl⟩
  rcases k with _ | k
  · exfalso
    have h0 : (some (⟨wp L, cons false (cons true (cons true R)), .C⟩ : Config)) =
        some ⟨wp L', cons true (cons true (cons true R)), .C⟩ := hk
    have h1 := congrArg (fun o => (Option.map (fun c : Config => c.r 0) o)) h0
    simp [TM.cons] at h1
  · omega

/-- A long P2 whose three calls pass at most one call off the far end of a chain (ending in a region that speaks Q0
to the tape beyond) onto two blank cells comes back to a `Good` configuration: an overflow onto a blank end is
harmless. -/
theorem long_p2_blank_end (c : Config) (hg : Good c) (hp : LongP2 c) (rs : List Reg) (Z : Tape) (hwf : WF rs)
    (hty : ∀ r ∈ rs.head?, r.ty = 0) (hlast : lastNx 0 rs = 0) (hcar : (absorbC rs 3).2 ≤ 1)
    (hl : c.l = wp (encs rs (wz Z))) :
    ∃ k c', 0 < k ∧ steps k c = some c' ∧ Good c' := by
  obtain ⟨L', hL'⟩ := end_pn Z _ hcar
  have hq : Pn (Q (lastNx 0 rs)) (absorbC rs 3).2 (wz Z) L' := by rw [hlast]; exact hL'
  have hc : Pn Q0 3 (encs rs (wz Z)) (encs (absorbC rs 3).1 L') := chain_gen rs 0 hwf hty 3 (wz Z) L' hq
  obtain ⟨l, r, s⟩ := c
  obtain ⟨⟨hst, h0, h1, h2⟩, _, _, _⟩ := hp
  simp only at hst h0 h1 h2 hl; subst hst
  obtain ⟨R, hRdef⟩ : ∃ R, R = tail (tail (tail r)) := ⟨_, rfl⟩
  have hr : r = cons false (cons true (cons true R)) := by
    have := tape_eq3 r; rw [h0, h1, h2] at this; rw [hRdef]; exact this
  have hR0 : R 0 = false := by
    have := hg.right 0
    simp only [W3] at this
    have h3 : r 3 = false := by
      cases h : r 3
      · rfl
      · exact (this ⟨h1, h2, h⟩).elim
    rw [hRdef]; exact h3
  have hRk : ∀ k, ¬ W3 R (k + 1) := by
    intro k hw
    apply hg.right (k + 3)
    rw [hRdef] at hw
    exact hw
  subst hl
  rw [hr]
  obtain ⟨k, l', hk, hrun, hl0, hl1⟩ := window_run _ _ R hc
  exact ⟨k, _, hk, hrun, good_end l' R hR0 hRk ⟨hl0, hl1⟩⟩

/-- A d0 digit after a call that broke the protocol: `0 0 1 0` (nearest the head first `0`, `1`, `0`, `0`). -/
def wbrk (L : Tape) : Tape := cons false (cons true (cons false (cons false L)))

/-- `k` d0 digits 1 in front of `L`. -/
def dones : Nat → Tape → Tape
  | 0, L => L
  | k + 1, L => wd0t (dones k L)

/-- `k` broken d0 digits in front of `L`. -/
def brks : Nat → Tape → Tape
  | 0, L => L
  | k + 1, L => wbrk (brks k L)

/-- A C-call into `1 0` and two blank cells comes back in D (not E or B): the protocol breaks. -/
theorem end_break (Z : Tape) : Call (wo (wz Z)) .C (wd0t Z) .D := by
  intro R; exact ⟨9, rfl⟩

theorem dones_wo (k : Nat) (X : Tape) : ∃ L0, dones k (wo X) = cons false L0 := by
  cases k with
  | zero => exact ⟨_, rfl⟩
  | succ k => exact ⟨_, rfl⟩

/-- The broken return goes up through any number of d0 digits 1, each 12 steps. -/
theorem break_digits (Z : Tape) : ∀ k, Call (dones k (wo (wz Z))) .C (brks k (wd0t Z)) .D := by
  intro k
  induction k with
  | zero => exact end_break Z
  | succ k ih =>
    obtain ⟨L0, hL⟩ := dones_wo k (wz Z)
    rw [hL] at ih
    show Call (wd0t (dones k (wo (wz Z)))) .C (wbrk (brks k (wd0t Z))) .D
    rw [hL]
    intro R
    have h1 : steps 8 ⟨cons true (cons false (cons true (cons false L0))), cons false R, .C⟩ =
        some ⟨L0, cons false (cons false (cons true (cons false (cons true R)))), .C⟩ := rfl
    obtain ⟨n, h2⟩ := ih (cons false (cons true (cons false (cons true R))))
    have h3 : steps 4 ⟨brks k (wd0t Z), cons false (cons true (cons false (cons true R))), .D⟩ =
        some ⟨wbrk (brks k (wd0t Z)), R, .D⟩ := rfl
    exact ⟨_, sx (sx h1 h2) h3⟩

/-- A long P2 whose left tape is `1 1 0 1`, then `k` d0 digits 1, then `1 0` and two blank cells, halts. -/
theorem halt_one_end (k : Nat) (Z R : Tape) :
    ∃ n c', steps n ⟨wp (dones k (wo (wz Z))), cons false (cons true (cons true R)), .C⟩ = some c' ∧
      step c' = none := by
  obtain ⟨L0, hL⟩ := dones_wo k (wz Z)
  have hb := break_digits Z k
  rw [hL] at hb ⊢
  have h1 : steps 9 ⟨wp (cons false L0), cons false (cons true (cons true R)), .C⟩ =
      some ⟨L0, cons false (cons false (cons false (cons true (cons false (cons true (cons true (cons true R))))))),
        .C⟩ := rfl
  obtain ⟨n, h2⟩ := hb (cons false (cons false (cons true (cons false (cons true (cons true (cons true R)))))))
  obtain ⟨L1, hL1⟩ : ∃ L1, brks k (wd0t Z) = cons false L1 := by
    cases k with
    | zero => exact ⟨_, rfl⟩
    | succ k => exact ⟨_, rfl⟩
  rw [hL1] at h2
  obtain ⟨c', h3, hstop⟩ : ∃ c', steps 10 ⟨cons false L1, cons false (cons false (cons true (cons false (cons true
      (cons true (cons true R)))))), .D⟩ = some c' ∧ step c' = none := ⟨_, rfl, rfl⟩
  exact ⟨_, c', sx (sx h1 h2) h3, hstop⟩

end H122751
