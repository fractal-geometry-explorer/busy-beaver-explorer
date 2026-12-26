import Calls
import TM.SameTable

/-!
# 1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB runs on the same rules, and calls in bulk on an even digit

* `twin_halts`: 1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB halts from blank tape if and only if the machine of this folder halts from
  the round tape `3 2 1`.  So every theorem of `Calls.lean` is about that machine too.
* `even_bulk`: `q * 2^m + r` calls (1 <= r <= 2^m) on a block of length 6m+2 are `2q + 2` calls on the tape left of it, and what they leave
  at the right of that tape depends on `m` and `r` only, not on `q` or on what was on the left before.  With r = 2^m the block is back.
  This is the rule by which `py/blocksim.py` goes through a list once per round.

Kernel only.
-/

namespace H27795

open TM

/-- The table of 1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB (its state A is F here, B is D, C is E, D is A, E is B, F is C). -/
def twinTrans : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => none
  | .B, false => some (true, .R, .C)
  | .B, true => some (false, .L, .F)
  | .C, false => some (true, .R, .D)
  | .C, true => some (true, .R, .D)
  | .D, false => some (true, .R, .E)
  | .D, true => some (true, .R, .A)
  | .E, false => some (true, .L, .F)
  | .E, true => some (false, .R, .C)
  | .F, false => some (true, .L, .C)
  | .F, true => some (true, .L, .B)

def back43527 : St → St
  | .F => .A | .D => .B | .E => .C | .A => .D | .B => .E | .C => .F

/-- The round tape of a list whose last block (before the final 1) ends at the near end of `l`. -/
def roundTape (l : Tape) : Config := ⟨cons true (cons false l), blank, .A⟩

/-- Blocks 3 and 2. -/
def start32 : Tape := rep 2 [true] (cons false (rep 3 [true] blank))

/-- The first round tape of the other machine, at its step 25. -/
theorem twin_start : steps 25 (blankCfg .F) = some (roundTape start32) := by
  have h : fsteps 25 (FCfg.blank .F) = some ⟨[true, false, true, true, false, true, true, true], [], .A⟩ := by decide +kernel
  exact blank_reaches trans h

/-- 1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB halts from blank tape iff this machine halts from the round tape `3 2 1`. -/
theorem twin_halts : Halts twinTrans (blankCfg .A) ↔ Halts trans (roundTape start32) := by
  have h := halts_rename trans twinTrans back43527 (by intro q b; cases q <;> cases b <;> rfl) .F
  exact h.trans (halts_iff_of_steps' trans twin_start)

/-! ## Calls in bulk -/

theorem CallN.split : ∀ (a : Nat) {b : Nat} {l l'' : Tape}, CallN (a + b) l l'' → ∃ l', CallN a l l' ∧ CallN b l' l''
  | 0, b, l, _, h => ⟨l, .zero l, CallN.cast (by omega) h⟩
  | a + 1, b, _, _, h => by
    have h' := CallN.cast (show a + 1 + b = (a + b) + 1 by omega) h
    cases h' with
    | succ c h1 =>
      obtain ⟨l', h2, h3⟩ := CallN.split a h1
      exact ⟨l', .succ c h2, h3⟩

/-- `q` whole periods of the digit 6m+2. -/
theorem even_periods (m : Nat) : ∀ (q : Nat) {l l' : Tape}, CallN (2 * q) l l' →
    CallN (q * 2 ^ m) (rep (6 * m + 2) [true] (cons false l)) (rep (6 * m + 2) [true] (cons false l'))
  | 0, _, _, h => by
    cases CallN.cast (show 2 * 0 = 0 by omega) h
    exact CallN.cast (by omega) (.zero _)
  | q + 1, _, _, h => by
    cases CallN.cast (show 2 * (q + 1) = (2 * q + 1) + 1 by omega) h with
    | succ c₁ h1 =>
      cases h1 with
      | succ c₂ h2 =>
        have p : (q + 1) * 2 ^ m = 2 ^ m + q * 2 ^ m := by rw [Nat.succ_mul]; omega
        exact CallN.cast p.symm ((even_period m c₁ c₂).add (even_periods m q h2))

/-- `q * 2^m + r` calls on a block of length 6m+2, 1 <= r <= 2^m. -/
theorem even_bulk (m r : Nat) (h1 : 1 ≤ r) (h2 : r ≤ 2 ^ m) :
    ∃ f : Tape → Tape, ∀ (q : Nat) (l l' : Tape), CallN (2 * q + 2) l l' →
      CallN (q * 2 ^ m + r) (rep (6 * m + 2) [true] (cons false l)) (f l') := by
  have h : ∀ l' : Tape, ∃ t, CallN (r - 1) (rep m five (cons true (cons true (cons false l')))) t := by
    intro l'
    obtain ⟨c, hc, hm⟩ := fives_merge m (cons true (cons true (cons false l')))
    obtain ⟨t, ht, _⟩ := CallN.split (r - 1) (CallN.cast (show c = (r - 1) + (c - (r - 1)) by omega) hm)
    exact ⟨t, ht⟩
  refine ⟨fun l' => Classical.choose (h l'), ?_⟩
  intro q l l' hq
  obtain ⟨k, hk, hr⟩ := CallN.split (2 * q) hq
  cases hr with
  | succ c₁ hr =>
    cases hr with
    | succ c₂ hr =>
      cases hr
      have a := even_periods m q hk
      have b := CallN.one (even_call m c₁ c₂)
      exact CallN.cast (by omega) (a.add (b.add (Classical.choose_spec (h l'))))

end H27795
