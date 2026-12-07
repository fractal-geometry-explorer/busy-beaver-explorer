import Machine
import No111
import LongP2
import ChainRules

/-!
# 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---: the carry after a long P2 runs up a chain of counters

The tape left of a long P2 window (`1 1 0 1` at `a-4 .. a-1`) is read, nearest the head first, as a list of
regions (`ChainRules.lean`): binary digits `d0` (`1000` = 0, `1010` = 1), `d1` (`0100`, `0101`), `d2` (`0001`,
`0101`) and four fixed multiplier regions `M` = `0110`, `X1` = `1`, `X2` = `101`, `P` = `1101`. In the run from
blank tape a unit of the chain is

    d0^k0  M  d1^k1  X1  d2^k2  X2  d2^k3  P

(the counters L0, L1, L2, L3 of the README, least significant digit nearest the head), and units repeat to the left.

The head talks to the region on its left only through calls (`Call`), in one of three protocols `Q0`, `Q1`, `Q2`,
each meaning "add one". `ChainRules.lean` proves, region by region, that a digit adds one and passes one call on
when it wraps, and that each multiplier region passes three calls on (`r_*`). Here the regions are put together:

* `digit_n`, `mult_n`: `n` calls into a region make `carry r n` calls into the region on its left;
* `chain_n`: for a list of regions whose protocols fit (`WF`), `n` calls into the chain do what `absorb` computes,
  as long as the carry does not run off the end of the list (`absorb … = some …`);
* `long_p2_chain`: a long P2 whose left tape is `P` followed by such a chain absorbing 3 comes back to a `Good`
  configuration;
* `halts_needs_unabsorbed_long_p2`: **a halt needs a long P2 whose `+3` carries through every level of the chain
  into the tape beyond it.**
-/

namespace H122751

open TM

/-- The regions of the chain. -/
inductive Reg where
  | d0 (b : Bool) | m | d1 (b : Bool) | x1 | d2 (b : Bool) | x2 | p
  deriving DecidableEq

/-- The protocol a region answers to. -/
def Reg.ty : Reg → Nat
  | .d0 _ => 0 | .m => 0 | .d1 _ => 1 | .x1 => 1 | .d2 _ => 2 | .x2 => 2 | .p => 2

/-- The protocol a region uses on the region to its left. -/
def Reg.nx : Reg → Nat
  | .d0 _ => 0 | .m => 1 | .d1 _ => 1 | .x1 => 2 | .d2 _ => 2 | .x2 => 2 | .p => 0

/-- The number of calls a region makes on its left when it gets `n`. -/
def Reg.carry : Reg → Nat → Nat
  | .d0 b, n => (b.toNat + n) / 2
  | .d1 b, n => (b.toNat + n) / 2
  | .d2 b, n => (b.toNat + n) / 2
  | _, n => 3 * n

/-- The region after `n` calls. -/
def Reg.upd : Reg → Nat → Reg
  | .d0 b, n => .d0 ((b.toNat + n) % 2 == 1)
  | .d1 b, n => .d1 ((b.toNat + n) % 2 == 1)
  | .d2 b, n => .d2 ((b.toNat + n) % 2 == 1)
  | r, _ => r

def dig (z o : Tape → Tape) : Bool → Tape → Tape
  | true, L => o L
  | false, L => z L

/-- The cells of a region in front of the tape `L`. -/
def Reg.enc : Reg → Tape → Tape
  | .d0 b, L => dig wd0f wd0t b L
  | .m, L => wm L
  | .d1 b, L => dig wd1f wd1t b L
  | .x1, L => wx1 L
  | .d2 b, L => dig wd2f wd2t b L
  | .x2, L => wx2 L
  | .p, L => wp L

def Q : Nat → Tape → Tape → Prop
  | 0 => Q0
  | 1 => Q1
  | _ => Q2

theorem pn_add {P : Tape → Tape → Prop} : ∀ (a b : Nat) (L L' : Tape), Pn P (a + b) L L' →
    ∃ L1, Pn P a L L1 ∧ Pn P b L1 L' := by
  intro a
  induction a with
  | zero => intro b L L' h; exact ⟨L, rfl, by rw [Nat.zero_add] at h; exact h⟩
  | succ a ih =>
    intro b L L' h
    rw [show a + 1 + b = (a + b) + 1 by omega] at h
    obtain ⟨L1, h1, h2⟩ := h
    obtain ⟨L2, h3, h4⟩ := ih b L1 L' h2
    exact ⟨L2, ⟨L1, h1, h3⟩, h4⟩

theorem digit_n {P : Tape → Tape → Prop} (z o : Tape → Tape) (h0 : ∀ L, P (z L) (o L))
    (h1 : ∀ L L', P L L' → P (o L) (z L')) :
    ∀ (n : Nat) (b : Bool) (L L' : Tape), Pn P ((b.toNat + n) / 2) L L' →
      Pn P n (dig z o b L) (dig z o ((b.toNat + n) % 2 == 1) L') := by
  intro n
  induction n with
  | zero =>
    intro b L L' h
    cases b
    · have h' : L = L' := h
      subst h'; rfl
    · have h' : L = L' := h
      subst h'; rfl
  | succ n ih =>
    intro b L L' h
    cases b
    · have e1 : (false.toNat + (n + 1)) / 2 = (true.toNat + n) / 2 := by
        show (0 + (n + 1)) / 2 = (1 + n) / 2; omega
      have e2 : ((false.toNat + (n + 1)) % 2 == 1) = ((true.toNat + n) % 2 == 1) := by
        show ((0 + (n + 1)) % 2 == 1) = ((1 + n) % 2 == 1)
        rw [show (0 + (n + 1)) % 2 = (1 + n) % 2 by omega]
      rw [e1] at h; rw [e2]
      exact ⟨o L, h0 L, ih true L L' h⟩
    · have e1 : (true.toNat + (n + 1)) / 2 = (false.toNat + n) / 2 + 1 := by
        show (1 + (n + 1)) / 2 = (0 + n) / 2 + 1; omega
      have e2 : ((true.toNat + (n + 1)) % 2 == 1) = ((false.toNat + n) % 2 == 1) := by
        show ((1 + (n + 1)) % 2 == 1) = ((0 + n) % 2 == 1)
        rw [show (1 + (n + 1)) % 2 = (0 + n) % 2 by omega]
      rw [e1] at h; rw [e2]
      obtain ⟨L1, hL1, h2⟩ := h
      exact ⟨z L1, h1 L L1 hL1, ih false L1 L' h2⟩

theorem mult_n {P P' : Tape → Tape → Prop} (w : Tape → Tape) (h : ∀ L L', Pn P' 3 L L' → P (w L) (w L')) :
    ∀ (n : Nat) (L L' : Tape), Pn P' (3 * n) L L' → Pn P n (w L) (w L') := by
  intro n
  induction n with
  | zero => intro L L' h0; have h' : L = L' := h0; subst h'; rfl
  | succ n ih =>
    intro L L' h3
    rw [show 3 * (n + 1) = 3 + 3 * n by omega] at h3
    obtain ⟨L1, ha, hb⟩ := pn_add 3 (3 * n) L L' h3
    exact ⟨w L1, h L L1 ha, ih L1 L' hb⟩

/-- `n` calls into a region make `carry r n` calls into the region on its left. -/
theorem reg_n (r : Reg) (n : Nat) (L L' : Tape) (h : Pn (Q r.nx) (r.carry n) L L') :
    Pn (Q r.ty) n (r.enc L) ((r.upd n).enc L') := by
  cases r with
  | d0 b => exact digit_n (P := Q0) wd0f wd0t r_d0f r_d0t n b L L' h
  | d1 b => exact digit_n (P := Q1) wd1f wd1t r_d1f r_d1t n b L L' h
  | d2 b => exact digit_n (P := Q2) wd2f wd2t r_d2f r_d2t n b L L' h
  | m => exact mult_n (P := Q0) (P' := Q1) wm r_m n L L' h
  | x1 => exact mult_n (P := Q1) (P' := Q2) wx1 r_x1 n L L' h
  | x2 => exact mult_n (P := Q2) (P' := Q2) wx2 r_x2 n L L' h
  | p => exact mult_n (P := Q2) (P' := Q0) wp r_p n L L' h

/-- A list of regions, nearest the head first, in front of `L`. -/
def encs : List Reg → Tape → Tape
  | [], L => L
  | r :: rs, L => r.enc (encs rs L)

/-- What `n` calls do to a chain of regions; `none` when the carry runs off its far end. -/
def absorb : List Reg → Nat → Option (List Reg)
  | [], n => if n = 0 then some [] else none
  | r :: rs, n => (absorb rs (r.carry n)).map (fun rs' => r.upd n :: rs')

/-- Each region speaks the protocol its left neighbour answers to. -/
def WF : List Reg → Prop
  | [] => True
  | [_] => True
  | r :: r2 :: rs => r2.ty = r.nx ∧ WF (r2 :: rs)

theorem chain_n : ∀ (rs : List Reg) (t : Nat), WF rs → (∀ r ∈ rs.head?, r.ty = t) →
    ∀ (n : Nat) (rs' : List Reg) (L : Tape), absorb rs n = some rs' → Pn (Q t) n (encs rs L) (encs rs' L) := by
  intro rs
  induction rs with
  | nil =>
    intro t _ _ n rs' L h
    simp only [absorb] at h
    by_cases hn : n = 0
    · subst hn; simp at h; subst h; rfl
    · simp [hn] at h
  | cons r rs ih =>
    intro t hwf hty n rs' L h
    simp only [absorb, Option.map_eq_some_iff] at h
    obtain ⟨rs2, h2, h3⟩ := h
    subst h3
    have hwf' : WF rs := by
      cases rs with
      | nil => trivial
      | cons r2 rs => exact hwf.2
    have hty' : ∀ r2 ∈ rs.head?, r2.ty = r.nx := by
      cases rs with
      | nil => intro r2 hr; simp at hr
      | cons r2 rs => intro r3 hr; simp at hr; subst hr; exact hwf.1
    have := reg_n r n (encs rs L) (encs rs2 L) (ih r.nx hwf' hty' (r.carry n) rs2 L h2)
    have ht : r.ty = t := hty r (by simp)
    rw [ht] at this
    exact this

/-- The left tape of a long P2 is the window's `1 1 0 1` and a chain that can absorb 3. -/
def chainShape (l : Tape) : Prop :=
  ∃ (rs rs' : List Reg) (L : Tape), WF rs ∧ (∀ r ∈ rs.head?, r.ty = 0) ∧ absorb rs 3 = some rs' ∧
    l = wp (encs rs L)

theorem chainShape_run (l R : Tape) (h : chainShape l) :
    ∃ k l', 0 < k ∧ steps k ⟨l, cons false (cons true (cons true R)), .C⟩ =
      some ⟨l', cons true (cons true (cons true R)), .C⟩ ∧ l' 0 = true ∧ l' 1 = false := by
  obtain ⟨rs, rs', L, hwf, hty, hab, hl⟩ := h
  subst hl
  have hc : Pn Q0 3 (encs rs L) (encs rs' L) := chain_n rs 0 hwf hty 3 rs' L hab
  obtain ⟨k, hk⟩ := r_window (encs rs L) (encs rs' L) R hc
  refine ⟨k, wp (encs rs' L), ?_, hk, rfl, rfl⟩
  rcases k with _ | k
  · exfalso
    have h0 : (some (⟨wp (encs rs L), cons false (cons true (cons true R)), .C⟩ : Config)) =
        some ⟨wp (encs rs' L), cons true (cons true (cons true R)), .C⟩ := hk
    have h1 := congrArg (fun o => (Option.map (fun c : Config => c.r 0) o)) h0
    simp [TM.cons] at h1
  · omega

/-- A long P2 whose left tape is a chain that absorbs the `+3` comes back to a `Good` configuration. -/
theorem long_p2_chain (c : Config) (hg : Good c) (hp : LongP2 c) (hs : chainShape c.l) :
    ∃ k c', 0 < k ∧ steps k c = some c' ∧ Good c' := by
  obtain ⟨l, r, s⟩ := c
  obtain ⟨⟨hst, h0, h1, h2⟩, _, _, _⟩ := hp
  simp only at hst h0 h1 h2 hs; subst hst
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
  rw [hr]
  obtain ⟨k, l', hk, hrun, hl0, hl1⟩ := chainShape_run l R hs
  exact ⟨k, _, hk, hrun, good_end l' R hR0 hRk ⟨hl0, hl1⟩⟩

/-- **The chain reduction.** If the machine halts from blank tape, its run reaches a long P2 whose left tape is not
`1 1 0 1` followed by a chain of regions that absorbs the `+3`: the carry runs through every level of every reading of
the tape as such a chain. -/
theorem halts_needs_unabsorbed_long_p2 (h : HaltsFromBlank) :
    ∃ n c, steps n init = some c ∧ LongP2 c ∧ ¬ chainShape c.l := by
  obtain ⟨n, c', hc', hstop⟩ := h
  have hnone : steps (n + 1) init = none := by
    have := steps_add_eq 1 n init c' hc'
    rw [show 1 + n = n + 1 by omega] at this
    rw [this]; simp [steps, TM.steps, hstop]
  refine Classical.byContradiction fun hno => ?_
  exact good_run_S (fun d => chainShape d.l) (fun d hg hp hs => long_p2_chain d hg hp hs) (n + 1) init good_init
    (fun m _ d hd hl => Classical.byContradiction fun hs => hno ⟨m, d, hd, hl, hs⟩) hnone

end H122751
