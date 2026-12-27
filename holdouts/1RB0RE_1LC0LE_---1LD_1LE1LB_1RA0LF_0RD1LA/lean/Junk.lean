import Junk1
import Junk2
import Junk3
import Junk4

/-!
# The kinds of junk, and the next visit for each

Written by `py/junk.py`.
-/

namespace H39050.Endings

open TM Lists Fast Phases

/-- A kind of junk, the bound for its table (N ≥ 12 Q + 12), and the table. -/
structure Junk where
  kind : Kind
  Q : Nat
  tab : List Turn

def junks : List Junk := [
  ⟨⟨[], none, none⟩, 2, junk1_1⟩,
  ⟨⟨[5], none, none⟩, 2, junk1_2⟩,
  ⟨⟨[5, 5], none, none⟩, 2, junk1_3⟩,
  ⟨⟨[6, 10], none, none⟩, 3, junk1_4⟩,
  ⟨⟨[0, 0, 5], none, none⟩, 4, junk1_5⟩,
  ⟨⟨[0, 0, 10], none, none⟩, 4, junk1_6⟩,
  ⟨⟨[4, 5], none, none⟩, 2, junk1_7⟩,
  ⟨⟨[6, 0, 0, 8, 5, 5], none, none⟩, 3, junk1_8⟩,
  ⟨⟨[0, 0, 5, 0, 0, 10, 0, 0, 5], none, none⟩, 3, junk1_9⟩,
  ⟨⟨[0, 0], (some 1), none⟩, 4, junk2_1⟩,
  ⟨⟨[0, 0], (some 2), none⟩, 3, junk2_2⟩,
  ⟨⟨[6], (some 0), none⟩, 2, junk2_3⟩,
  ⟨⟨[6], (some 1), none⟩, 4, junk2_4⟩,
  ⟨⟨[4], (some 1), none⟩, 2, junk2_5⟩,
  ⟨⟨[0, 0, 10], (some 0), none⟩, 4, junk2_6⟩,
  ⟨⟨[5, 5], none, (some [0, 0, 5, 0, 0, 5, 6, 0, 0, 5])⟩, 3, junk2_7⟩,
  ⟨⟨[6, 15, 6, 0, 0, 5], none, (some [])⟩, 4, junk2_8⟩,
  ⟨⟨[0, 0, 10, 6, 0, 0, 5], none, (some [])⟩, 9, junk2_9⟩,
  ⟨⟨[0, 0], (some 5), (some [6, 6, 10, 6, 0, 0, 5])⟩, 4, junk3_1⟩,
  ⟨⟨[0, 0], (some 6), (some [6, 6, 10, 6, 0, 0, 5])⟩, 3, junk3_2⟩,
  ⟨⟨[6], (some 4), (some [6, 6, 10, 6, 0, 0, 5])⟩, 2, junk3_3⟩,
  ⟨⟨[6], (some 5), (some [6, 6, 10, 6, 0, 0, 5])⟩, 4, junk3_4⟩,
  ⟨⟨[4], (some 5), (some [6, 6, 10, 6, 0, 0, 5])⟩, 2, junk3_5⟩,
  ⟨⟨[0, 0], (some 4), (some [0, 0, 8, 5, 5, 0, 0, 10])⟩, 4, junk3_6⟩,
  ⟨⟨[0, 0], (some 5), (some [0, 0, 8, 5, 5, 0, 0, 10])⟩, 3, junk3_7⟩,
  ⟨⟨[6], (some 3), (some [0, 0, 8, 5, 5, 0, 0, 10])⟩, 2, junk3_8⟩,
  ⟨⟨[6], (some 4), (some [0, 0, 8, 5, 5, 0, 0, 10])⟩, 4, junk3_9⟩,
  ⟨⟨[4], (some 4), (some [0, 0, 8, 5, 5, 0, 0, 10])⟩, 2, junk3_10⟩,
  ⟨⟨[0, 0], (some 16), (some [15, 6, 0, 0, 5])⟩, 4, junk4_1⟩,
  ⟨⟨[0, 0], (some 17), (some [15, 6, 0, 0, 5])⟩, 3, junk4_2⟩,
  ⟨⟨[6], (some 16), (some [15, 6, 0, 0, 5])⟩, 4, junk4_3⟩,
  ⟨⟨[6], (some 17), (some [15, 6, 0, 0, 5])⟩, 2, junk4_4⟩,
  ⟨⟨[4], (some 16), (some [15, 6, 0, 0, 5])⟩, 2, junk4_5⟩]

theorem junks_cover : ∀ x ∈ junks, covers x.kind.tail.isNone x.kind.its x.Q 0 0 x.tab = true := by
  simp only [junks, List.forall_mem_cons]
  exact ⟨junk1_1_covers, junk1_2_covers, junk1_3_covers, junk1_4_covers, junk1_5_covers, junk1_6_covers, junk1_7_covers, junk1_8_covers, junk1_9_covers, junk2_1_covers, junk2_2_covers, junk2_3_covers, junk2_4_covers, junk2_5_covers, junk2_6_covers, junk2_7_covers, junk2_8_covers, junk2_9_covers, junk3_1_covers, junk3_2_covers, junk3_3_covers, junk3_4_covers, junk3_5_covers, junk3_6_covers, junk3_7_covers, junk3_8_covers, junk3_9_covers, junk3_10_covers, junk4_1_covers, junk4_2_covers, junk4_3_covers, junk4_4_covers, junk4_5_covers, fun _ h => nomatch h⟩

theorem junks_small : ∀ x ∈ junks, x.Q ≤ 9 := by decide

/-- **Every ending with junk behind the ones.** N ≥ 126 ones after two empty blocks, behind one of the seven fronts with K ≥ 4
words; then one of the kinds of junk with m pieces; then C ≥ 3 words, two empty blocks, D ones and any list R, or blank tape. The
next visit is given by a row of the table for this kind, and R is not touched. -/
theorem phase_junk {x : Junk} (hx : x ∈ junks) {f : Front} (hf : f ∈ fronts) {N K m C : Nat} (hN : 126 ≤ N) (hK : 4 ≤ K)
    (h : x.kind.fits m C) (D : Nat) (R : List Nat) :
    ∃ r ∈ x.tab, ∃ v : Env, v.c = C - 3 ∧ v.i = (m - 2) / 2 - x.kind.five.getD 0 / 2 ∧ v.y = D ∧
      Gos (home (f.list K ++ 0 :: 0 :: N :: x.kind.list m C D R)) (home (den v (x.kind.rest R) r.p)) :=
  phase_kind (junks_cover x hx) hf (by have := junks_small x hx; omega) hK h D R

/-- Junk with a separator in it, in front of a list that counts passes: `4`, `6 4` or `6 0 0 5`. -/
def fars : List (List Nat × List Turn) := [([4], far1), ([6, 4], far2), ([6, 0, 0, 5], far3)]

theorem phase_far {x : List Nat × List Turn} (hx : x ∈ fars) {f : Front} (hf : f ∈ fronts) {N K : Nat} (hN : 126 ≤ N) (hK : 4 ≤ K)
    {X : Nat → List Nat} {M : Nat} (hX : Far X M) (hM : N / 12 + 16 ≤ M) :
    ∃ r ∈ x.2, ∃ v : Env, r.a + r.b * v.j ≤ N / 12 + 16 ∧
      Gos (home (f.list K ++ 0 :: 0 :: N :: (x.1 ++ X 0))) (home (den v (X (r.a + r.b * v.j)) r.p)) := by
  have hc : covers true (x.1.map .n) 9 17 1 x.2 = true := by
    simp only [fars, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact far1_covers
    · exact far2_covers
    · exact far3_covers
  obtain ⟨r, hr, v, _, _, _, h1, h2⟩ := phase_of hc hf (by omega) hK (fun _ => hX) (fun h => by cases h)
    (show 17 + 1 * (N / 12 - 1) ≤ M by omega) 0 0 0
  rw [den_map] at h2
  exact ⟨r, hr, v, by omega, h2⟩

end H39050.Endings
