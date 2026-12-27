import Map
import Transient

/-!
# 1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---: the checked rebuild map with hints found inside Lean

`rstep` (`Map.lean`) needs a hint per rebuild.  Here the hint is computed too (`guess`, the search of `py/gen_map.py`), so
the map can be run by compiled code.  Nothing is proved about `guess`, and nothing has to be: `rstep` checks every hint.

`far_map`: if `n + 1` rebuilds lead to a single block of `3 (k + 1)` cells, the machine makes `2^(k - 1)` steps from
blank tape without halting (the last collapse alone takes that long, `rstep_long`).
-/

namespace H4320

open TM

/-! ## The hint (a guess) -/

/-- The groups of 3 bits that a transient reads (the automaton of `py/rebuild_map.py`; 7 = stop). -/
def auto : Array (Array Nat) :=
  #[#[0, 1, 2, 2, 3, 7, 0, 4], #[1, 5, 1, 1, 7, 2, 7, 7], #[1, 2, 2, 3, 7, 0, 4, 2], #[7, 1, 2, 2, 6, 7, 4, 4],
    #[7, 7, 2, 2, 6, 6, 4, 4], #[5, 7, 7, 2, 2, 6, 6, 4], #[5, 1, 1, 7, 2, 7, 7, 6]]

partial def groups (s J r : Nat) : Nat :=
  if r = 0 then J else
  let s := (auto[s]!)[r % 8]!
  if s = 7 then J + 1 else groups s (J + 1) (r >>> 3)

/-- The first 0 bit of `r` from `p` on with `z` more 0 bits before it, or `m`. -/
partial def cutAt (m r p z : Nat) : Nat :=
  if m ≤ p then m else if r.testBit p then cutAt m r (p + 1) z else if z ≤ 1 then p else cutAt m r (p + 1) (z - 1)

def step1 (top : Bool) (x : Nat × List Nat) : Option (Nat × List Nat) :=
  if top then gstep x else match gstepF x with
    | some r => r
    | none => none

partial def jump (top : Bool) (x : Nat × List Nat) (s : Nat) : Option (Nat × (Nat × List Nat)) :=
  match step1 top (x.1 - 4 * s, x.2) with
  | some y => some (s, (y.1 + 4 * s, y.2))
  | none => if s = 0 then none else jump top x (s - 1)

/-- The most sub-rounds, at most `N`, that the counter makes. -/
partial def most (top : Bool) (N M : Nat) (x : Nat × List Nat) : Nat × (Nat × List Nat) :=
  if N = 0 then (M, x) else
  match jump top x (pick N ((x.1 - 1) / 4)) with
  | none => (M, x)
  | some (s, y) => most top (N - 2 ^ s) (M + 2 ^ s) y

/-- Passes until the blocks are digits and the counter can move. -/
partial def passes (top : Bool) (fuel N : Nat) (bs : List Nat) (l : Nat) (Z : List Nat) :
    Option (Nat × List Nat × (Nat × List Nat)) :=
  match subF top fuel bs l Z with
  | some (.moment bs l Z _) =>
    if bs.all (· % 3 == 2) && (step1 top (l, Z)).isSome then some (N + 1, bs.map (· / 3), (l, Z))
    else passes top fuel (N + 1) bs l Z
  | _ => none

def reg (x : Nat × List Nat) : Bool := x.1 % 4 == 1 && x.2.all (· % 4 == 3)

partial def segments (top : Bool) (fuel : Nat) (acc : List Seg) (F : List Nat) (x : Nat × List Nat) :
    Option (List Seg × List Nat × (Nat × List Nat)) :=
  if reg x && !acc.isEmpty then some (acc.reverse, F, x) else
  let (M, y) := most top (2 ^ (sig F - 1)) 0 x
  if M ≠ 0 then
    let (F₁, F₂) := cutF (M.log2 + 2) F
    segments top fuel (.adv M :: acc) (tinv (F₁.length + sig F₁) (T F₁ - M) ++ F₂) y
  else match passes top fuel 0 (F.map fd) x.1 x.2 with
    | none => none
    | some (N, F, x) => segments top fuel (.pass N :: acc) F x

/-- The hint with margin `a`. -/
def guess (fuel a k m r : Nat) : Option Hint :=
  let J := groups 0 0 r
  let c := min (k - 1) (4 * J + 5 * a)
  let p := cutAt m r (min (3 * J + a) m) (a / 2)
  match startT (czb (bits p r)) with
  | none => none
  | some x =>
    match segments (p == m) fuel [] (List.replicate c 0) x with
    | none => none
    | some (segs, F, y) =>
      let j := joinC p m r (decode y)
      some ⟨p, c, segs, (2 ^ (j.1 + 1) - j.2 + (T F + 2 ^ sig F * (2 ^ (k - c) - 1))).log2⟩

/-! ## The run -/

/-- One rebuild, with the first margin that works. -/
def tryStep (fuel : Nat) : List Nat → Nat × Nat × Nat → Option (Nat × Nat × Nat)
  | [], _ => none
  | a :: as, s =>
    match guess fuel a s.1 s.2.1 s.2.2 with
    | none => tryStep fuel as s
    | some hh =>
      if hh.c < s.1 then
        match rstep fuel hh s.1 s.2.1 s.2.2 with
        | some s' => some s'
        | none => tryStep fuel as s
      else tryStep fuel as s

theorem tryStep_ok (fuel : Nat) : ∀ (as : List Nat) (s s' : Nat × Nat × Nat), tryStep fuel as s = some s' →
    ∃ n, 2 ^ (s'.1 - 1) ≤ n ∧ steps n (rcfg s.1 s.2.1 s.2.2) = some (rcfg s'.1 s'.2.1 s'.2.2)
  | [], _, _, h => by cases h
  | a :: as, s, s', h => by
    unfold tryStep at h
    split at h
    · exact tryStep_ok fuel as s s' h
    · split at h
      · next hc =>
        split at h
        · next e =>
          cases h
          obtain ⟨n, h1, h2⟩ := rstep_long fuel _ _ _ _ _ _ _ e
          exact ⟨n, h1 hc, h2⟩
        · exact tryStep_ok fuel as s s' h
      · exact tryStep_ok fuel as s s' h

def margins : List Nat := [8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 1000000000]

/-- `n` rebuilds. -/
def runMap (fuel : Nat) : Nat → Nat × Nat × Nat → Option (Nat × Nat × Nat)
  | 0, s => some s
  | n + 1, s =>
    match tryStep fuel margins s with
    | none => none
    | some s' => runMap fuel n s'

theorem runMap_ok (fuel : Nat) : ∀ (n : Nat) (s s' : Nat × Nat × Nat), runMap fuel n s = some s' →
    ∃ c, (0 < n → 2 ^ (s'.1 - 1) ≤ c) ∧ steps c (rcfg s.1 s.2.1 s.2.2) = some (rcfg s'.1 s'.2.1 s'.2.2)
  | 0, s, s', h => by cases h; exact ⟨0, fun h => absurd h (by omega), rfl⟩
  | n + 1, s, s', h => by
    unfold runMap at h
    split at h
    · cases h
    · next s₁ e =>
      obtain ⟨c₁, a₁, b₁⟩ := tryStep_ok fuel _ _ _ e
      obtain ⟨c₂, a₂, b₂⟩ := runMap_ok fuel n _ _ h
      refine ⟨c₁ + c₂, fun _ => ?_, steps_seq trans b₁ b₂⟩
      cases n with
      | zero => cases h; omega
      | succ n => have := a₂ (by omega); omega

/-- The third single block, a rebuild state. -/
theorem third_block : ∃ n, steps n init = some (rcfg 29 28 28950) := by
  obtain ⟨n₁, h₁⟩ := second_transient
  have e : ((9 : Nat), [3, 3, 3, 3, 3, 3, 3]) = cz 9 4 := by decide
  have hg := giter_cz 536840942 9 4 28 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨n₂, h₂⟩ := collapse 536840942 1 D2 (cz 9 4) _ T_D2 hg
  rw [mass_D2, show 2 ^ (28 + 1) - (2 ^ (9 + 1) - 4 + 536840942) = 28950 by decide] at h₂
  rw [← e] at h₂
  exact ⟨n₁ + n₂, steps_seq trans h₁ h₂⟩

/-- `n + 1` rebuilds from the third single block lead to a single block of at least `3 (K + 2)` cells. -/
def farMap (fuel n K : Nat) : Bool :=
  match runMap fuel (n + 1) (29, 28, 28950) with
  | none => false
  | some s => decide (K + 1 ≤ s.1)

theorem far_map {fuel n K : Nat} (h : farMap fuel n K = true) : ∃ c, steps (2 ^ K) init = some c := by
  unfold farMap at h
  split at h
  · cases h
  · next s e =>
    have hK := of_decide_eq_true h
    obtain ⟨c₁, h₁⟩ := third_block
    obtain ⟨c₂, a, h₂⟩ := runMap_ok fuel _ _ _ e
    have hb := Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by omega) (show K ≤ s.1 - 1 by omega)) (a (by omega))
    have r := steps_seq trans h₁ h₂
    rw [show c₁ + c₂ = 2 ^ K + (c₁ + c₂ - 2 ^ K) by omega] at r
    exact steps_le trans r

end H4320
#print axioms H4320.far_map
