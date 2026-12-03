import Route
import Jump

/-! # 1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB: a far-end configuration on the halting route halts

Written by hand (2 December 2026).  It joins the four far-end sweeps of `Route.lean` with the closed-form jump of
`Jump.lean`: the top wall `100`, a drained gadget `11000` directly below it, a first digit T with run 0 and `p + 1`
further T digits with enough blocks.  This is the case a = 0, r = 0, W = T of the halting condition in
`holdouts/recent-proofs/nested-counter-levels-nov26.md`, for every number of lower digits. -/

namespace H49413

open TM

theorem Halts_of_Reach {a b : Cfg St} (h : Reach a b) (hb : Halts trans b) : Halts trans a := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, c, hm, hc⟩ := hb
  exact ⟨n + m, c, steps_seq trans hn hm, hc⟩

/-- `sweepFuse` with the chain listed top first. -/
theorem fuse' (z a : Nat) (l : List Nat) :
    Reach (sample z (Tacc (a :: l) (gad0 top12))) (sample (z + 1) (Zacc ((a + 1) :: l) top31)) := by
  have h := sweepFuse z a l.reverse
  rw [← Zacc_eq, Tc_append] at h
  simp only [sample, Tacc, Tacc_eq]
  exact ⟨_, h⟩

/-- `sweepB31` with the chain listed top first. -/
theorem b31' (z a : Nat) (l : List Nat) :
    Reach (sample z (Tacc (a :: l) top31)) (sample (z + 1) (Zacc (a :: l) top22)) := by
  have h := sweepB31 z a l.reverse
  rw [← Zacc_eq, Tc_append] at h
  simp only [sample, Tacc, Tacc_eq]
  exact ⟨_, h⟩

/-- `sweepFuseO` with the chain listed top first. -/
theorem fuseO' (z a : Nat) (l : List Nat) :
    Reach (sample z (Tacc (a :: l) (Odig 0 top22))) (sample (z + 1) (Zacc (a :: l) top24)) := by
  have h := sweepFuseO z a l.reverse
  rw [← Zacc_eq, Tc_append] at h
  simp only [sample, Tacc, Tacc_eq]
  exact ⟨_, h⟩

/-- `haltB24` with the chain listed top first. -/
theorem halt' (z a : Nat) (l : List Nat) : Halts trans (sample z (Tacc (a :: l) top24)) := by
  have h := haltB24 z a l.reverse
  rw [Tc_append] at h
  simp only [sample, Tacc, Tacc_eq]
  exact h

/-- The lower runs when the top wall `1110` takes its carry. -/
def lB (p : Nat) (l : List Nat) : List Nat := sh p (sh p (bump (sh p l)))
/-- The lower runs when the O digit of run 0 fuses with the top wall `1100`. -/
def lC (p : Nat) (l : List Nat) : List Nat := sh p (bump (sh p (lB p l)))

/-- Enough blocks in the lower digits for every jump on the route. -/
def okRoute (p : Nat) (l : List Nat) : Prop :=
  ok (p + 1) (1 :: l) ∧ ok p (lB p l) ∧ ok p (bump (sh p (lB p l))) ∧ ok p (lC p l)

/-- **The route halts.**  Top wall `100`, a drained gadget `11000` directly below it, a first digit T with run 0,
and `p + 1` further T digits with runs `l` (top first) that have enough blocks: the machine halts, for every `p`,
every last run `z`.  On the way the top wall becomes `1110`, `1100` and `110000`. -/
theorem route_halts (p : Nat) (l : List Nat) (z : Nat) (hl : l.length = p + 1) (h : okRoute (p + 1) l) :
    Halts trans (sample z (Tacc (0 :: l) (gad0 top12))) := by
  obtain ⟨o1, o2, o3, o4⟩ := h
  have n1 : (sh (p + 1) l).length = p + 1 := sh_length _ _ hl
  have n2 : (lB (p + 1) l).length = p + 1 :=
    sh_length _ _ (sh_length _ _ (by rw [bump_length]; exact n1))
  have n3 : (sh (p + 1) (lB (p + 1) l)).length = p + 1 := sh_length _ _ n2
  have n4 : (lC (p + 1) l).length = p + 1 := sh_length _ _ (by rw [bump_length]; exact n3)
  have n5 : (sh (p + 1) (lC (p + 1) l)).length = p + 1 := sh_length _ _ n4
  -- the fusion into `1110`, then the whole counter under it, all Z to all T
  have a1 := fuse' z 0 l
  have a2 := jump (p + 1 + 1) (1 :: l) (z + 1) top31 (by simp [hl]) o1
  have e2 : sh (p + 1 + 1) (1 :: l) = 0 :: lB (p + 1) l := rfl
  rw [e2] at a2
  -- `1110` becomes `1100`; the first digit is a Z of run 0
  have a3 := b31' (zs (p + 1 + 1) (z + 1)) 0 (lB (p + 1) l)
  -- the lower counter runs, the first digit becomes an O of run 0, the lower counter runs again
  have a4 := jump (p + 1) (lB (p + 1) l) (zs (p + 1 + 1) (z + 1) + 1) (Zdig 0 top22) n2 o2
  have a5 := carryZ (zs (p + 1) (zs (p + 1 + 1) (z + 1) + 1)) 0 (sh (p + 1) (lB (p + 1) l)) top22
  have a6 := jump (p + 1) (bump (sh (p + 1) (lB (p + 1) l))) (if sh (p + 1) (lB (p + 1) l) = [] then (zs (p + 1) (zs (p + 1 + 1) (z + 1) + 1)) + 2 else (zs (p + 1) (zs (p + 1 + 1) (z + 1) + 1)) + 1) (Odig 0 top22)
    (by rw [bump_length]; exact n3) o3
  -- the fusion into `110000`, the lower counter once more, and the halt
  obtain ⟨c, lc, hc⟩ : ∃ c lc, lC (p + 1) l = c :: lc := by
    cases hh : lC (p + 1) l with
    | nil => rw [hh] at n4; simp at n4
    | cons c lc => exact ⟨c, lc, rfl⟩
  have a7 := fuseO' (zs (p + 1) (if sh (p + 1) (lB (p + 1) l) = [] then (zs (p + 1) (zs (p + 1 + 1) (z + 1) + 1)) + 2 else (zs (p + 1) (zs (p + 1 + 1) (z + 1) + 1)) + 1)) c lc
  rw [← hc] at a7
  have a8 := jump (p + 1) (lC (p + 1) l) ((zs (p + 1) (if sh (p + 1) (lB (p + 1) l) = [] then (zs (p + 1) (zs (p + 1 + 1) (z + 1) + 1)) + 2 else (zs (p + 1) (zs (p + 1 + 1) (z + 1) + 1)) + 1)) + 1) top24 n4 o4
  obtain ⟨d, ld, hd⟩ : ∃ d ld, sh (p + 1) (lC (p + 1) l) = d :: ld := by
    cases hh : sh (p + 1) (lC (p + 1) l) with
    | nil => rw [hh] at n5; simp at n5
    | cons d ld => exact ⟨d, ld, rfl⟩
  rw [hd] at a8
  exact Halts_of_Reach (a1.seq (a2.seq (a3.seq (a4.seq (a5.seq (a6.seq (a7.seq a8))))))) (halt' _ d ld)

/-- An instance with one lower digit of 20 blocks: `100 11000 100000 (1000)^20 100000 (1000)^z 100` halts (the
direct simulator agrees: it halts after 5,261 steps for z = 5). -/
example (z : Nat) : Halts trans (sample z (Tacc [0, 20] (gad0 top12))) :=
  route_halts 0 [20] z rfl (by simp [okRoute, ok, sh, bump, lB, lC])

/-- An instance with three lower digits (direct simulation: it halts after 302,893 steps for z = 5). -/
example (z : Nat) : Halts trans (sample z (Tacc [0, 30, 60, 200] (gad0 top12))) :=
  route_halts 2 [30, 60, 200] z rfl (by simp [okRoute, ok, sh, bump, lB, lC])

end H49413
