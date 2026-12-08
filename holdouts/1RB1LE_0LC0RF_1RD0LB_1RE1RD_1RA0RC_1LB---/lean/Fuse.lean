import Bulk

/-!
# Fuses in the XOR bulk: two passes keep them (brainstorm-20-dec08 item 4)

In the right-end layer (README, "Particles and fuses") a *fuse* is a stretch of odd groups all of size 3 (mod 4)
behind an even group of size 2 (mod 4): at the next visit the even group burns through the whole stretch in one
round trip, and a halt needs a fuse that ends exactly at the `1` in front of a touching `1` (`... e 3 3 3 1 1_0`).

In letters (`s = true`), a group of size `2k+1` is `s c^k`.  Its size is 3 (mod 4) exactly when `k` is odd, that is
when the block has even length, so in a list of groups that are all 3 (mod 4) every `s` stands at an even position
and every odd position holds `c`.  So: **a stretch is a fuse iff its odd-position letters are all `c`**
(`odds_groups3`).

Split a letter word `w` into `odds w` (the letters at odd positions) and `pairx w` (the XOR of the two letters of each
aligned pair).  One pass of the bulk (`pxor`, proved to be the round trip in `Bulk.lean`) acts on the two halves by
a swap and a prefix XOR (`odds_pxor`, `pairx_pxor`):

    odds (pxor c w) = pxor c (pairx w)        pairx (pxor c w) = odds w

so two passes act on the odd-position letters by one prefix XOR at half speed (`odds_two_passes`):

    odds (pxor d (pxor c w)) = pxor d (odds w).

Consequences (`fuse_two_passes`): if the first `n` odd-position letters are `c` (a fuse of `2n` letters), they are
still `c` after any two passes whose second carry is `false` (the stretch starts in a first slot); with carry `true`
they all become `s`.  This is the rule-102 form of the "Pascal depth" of 1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB:
the length of the fuse at the front of a segment is a two-pass invariant of the bulk, and only turns (freezes,
doubles, carries at particles) change it.

Kernel only, no `native_decide`.
-/

namespace H76942

/-- The letters at odd positions (positions 1, 3, 5, ...). -/
def odds : List Bool → List Bool
  | _ :: y :: r => y :: odds r
  | _ => []

/-- The XOR of the two letters of each aligned pair (positions 0-1, 2-3, ...); a last odd letter is dropped. -/
def pairx : List Bool → List Bool
  | x :: y :: r => (x ^^ y) :: pairx r
  | _ => []

theorem odds_pxor (c : Bool) : ∀ w : List Bool, odds (pxor c w) = pxor c (pairx w)
  | [] => rfl
  | [_] => rfl
  | x :: y :: r => by
    simp only [pxor, odds, pairx, Bool.xor_assoc]
    rw [odds_pxor (c ^^ (x ^^ y)) r]

theorem pairx_pxor (c : Bool) : ∀ w : List Bool, pairx (pxor c w) = odds w
  | [] => rfl
  | [_] => rfl
  | x :: y :: r => by
    simp only [pxor, odds, pairx]
    rw [pairx_pxor _ r]
    congr 1
    cases c <;> cases x <;> cases y <;> rfl

/-- **Two passes act on the odd-position letters by one prefix XOR.** -/
theorem odds_two_passes (c d : Bool) (w : List Bool) : odds (pxor d (pxor c w)) = pxor d (odds w) := by
  rw [odds_pxor, pairx_pxor]

/-- **A fuse survives two passes.**  If the odd-position letters start with `n` letters `c`, then after two passes
(second carry `false`) they still do, and the rest is the prefix XOR of the rest. -/
theorem fuse_two_passes (c : Bool) (w t : List Bool) (n : Nat) (h : odds w = List.replicate n false ++ t) :
    odds (pxor false (pxor c w)) = List.replicate n false ++ pxor false t := by
  rw [odds_two_passes, h, pxor_append, pxor_replicate_false, foldl_replicate_false]

/-- With second carry `true` the fuse's odd positions all become `s`. -/
theorem fuse_two_passes_carry (c : Bool) (w t : List Bool) (n : Nat) (h : odds w = List.replicate n false ++ t) :
    odds (pxor true (pxor c w)) = List.replicate n true ++ pxor true t := by
  rw [odds_two_passes, h, pxor_append, pxor_replicate_false, foldl_replicate_false]

/-! ## Groups of size 3 (mod 4) are exactly the words with no `s` at an odd position -/

/-- The letter word of a list of odd groups, each given by its `k` (size `2k+1`): `s c^k`. -/
def glet : List Nat → List Bool
  | [] => []
  | k :: ks => (true :: List.replicate k false) ++ glet ks

theorem odds_append_even : ∀ (u v : List Bool), u.length % 2 = 0 → odds (u ++ v) = odds u ++ odds v
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | x :: y :: r, v, h => by
    simp only [List.cons_append, odds, List.cons_append]
    rw [odds_append_even r v (by simp at h; omega)]

theorem odds_block (j : Nat) : odds (true :: List.replicate (2 * j + 1) false) = List.replicate (j + 1) false := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
    rw [e, ← List.replicate_append_replicate]
    have : (true :: (List.replicate (2 * j + 1) false ++ List.replicate 2 false)) =
        (true :: List.replicate (2 * j + 1) false) ++ [false, false] := rfl
    rw [this, odds_append_even _ _ (by simp; omega), ih]
    simp [odds, List.replicate_succ']

/-- **A list of groups all of size 3 (mod 4) (every `k` odd) has `c` at every odd position.** -/
theorem odds_groups3 : ∀ ks : List Nat, (∀ k ∈ ks, k % 2 = 1) →
    ∃ n, odds (glet ks) = List.replicate n false
  | [], _ => ⟨0, rfl⟩
  | k :: ks, h => by
    obtain ⟨n, hn⟩ := odds_groups3 ks (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hk : k % 2 = 1 := h k List.mem_cons_self
    obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    refine ⟨j + 1 + n, ?_⟩
    simp only [glet]
    rw [odds_append_even _ _ (by simp; omega), odds_block, hn, List.replicate_append_replicate]

/-- Conversely, an `s` at an odd position means some group has even `k` (size 1 mod 4) -- the group where a
fuse stops. -/
theorem groups3_of_odds : ∀ ks : List Nat, (∀ n, odds (glet ks) ≠ List.replicate n false) →
    ∃ k ∈ ks, k % 2 = 0 := by
  intro ks h
  by_cases hc : ∃ k ∈ ks, k % 2 = 0
  · exact hc
  · exfalso
    obtain ⟨n, hn⟩ := odds_groups3 ks (fun k hk => by
      have : ¬ k % 2 = 0 := fun h0 => hc ⟨k, hk, h0⟩
      omega)
    exact h n hn

end H76942
