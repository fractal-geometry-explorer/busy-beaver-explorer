import Orbits
import Adic.Machines

/-!
# One checker run for the three machines of orbit O2

`Adic.halts_of_seg` turns a verdict of the 2-adic checker into a halt of one machine.  Here the verdict is turned
back into the map's own halting criterion: if the checker's abstract orbit of (context i, n) meets a halting entry,
then `VLC.check K (ctx i, n, t) = true` for some K (`VLC.Adic.check_of_meets`).  `O2.halts_of_check_Z` then makes
it a halt of each of the three machines on the orbit.  So one evaluation,

    theorem halts : ... := O2.halts_of_seg_all (2 ^ 35) 24 64 22 (by decide) (by native_decide)

proves that `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---`, `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF` and
`1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA` halt from blank tape (`run/Halt.lean`, `run/README.md`).
-/

namespace VLC.Adic

open TM

/-- The table's rewrite, read as the map `nextE` (the form of `nextOK` without the machine). -/
theorem nextE_of (c : List Bool) (n : Nat) x c' a (h6 : 6 ≤ n) (hl : Core.look c = some x)
    (hp : (if b (n % 4) then x.2 else x.1) = some (c', a)) :
    nextE c n = some (c', (3 * n + (e (n % 4 % 2) + 2 * a)) / 2) := by
  unfold nextE
  rw [hl]
  simp only [show ¬ n < 6 by omega, ↓reduceIte, pick_eq x n h6, hp, Option.map_some, mOf_eq n a h6]

theorem haltE_of (c : List Bool) (n : Nat) x (h6 : 6 ≤ n) (hl : Core.look c = some x)
    (hp : (if b (n % 4) then x.2 else x.1) = none) : haltE c n = true := by
  unfold haltE
  rw [hl]
  simp only [show ¬ n < 6 by omega, decide_false, Bool.not_false, Bool.true_and, pick_eq x n h6, hp,
    Option.isNone_none]

/-- One pass of the checker's abstract map is one pass of `nextE`. -/
theorem step_nextE {i n : Nat} {y : Nat × Nat} (h6 : 6 ≤ n) (h : _root_.Adic.step tab (i, n) = some y) :
    nextE (_root_.Adic.ctx i) n = some (_root_.Adic.ctx y.1, y.2) ∧ 6 ≤ y.2 := by
  unfold _root_.Adic.step at h
  simp only at h
  unfold tab at h
  rw [_root_.Adic.get_mkTab e b i (n % 4) (Nat.mod_lt _ (by decide))] at h
  split at h
  · next c d hg =>
    split at h
    · next he =>
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨?_, by simp only; omega⟩
      split at hg
      · unfold _root_.Adic.mkRes at hg
        split at hg
        · cases hg
        · next x hl =>
          split at hg
          · cases hg
          · next y hp =>
            split at hg
            · cases hg
            · next j hj =>
              split at hg
              · next hc =>
                simp only [_root_.Adic.Res.go.injEq] at hg
                obtain ⟨rfl, rfl⟩ := hg
                rw [hc]
                exact nextE_of _ n x y.1 y.2 h6 hl hp
              · cases hg
      · cases hg
    · cases h
  · cases h

/-- A halting entry of the checker's table is a halting entry of the map. -/
theorem H_haltE {i n : Nat} (h6 : 6 ≤ n) (h : _root_.Adic.H tab (i, n)) :
    haltE (_root_.Adic.ctx i) n = true := by
  unfold _root_.Adic.H at h
  simp only at h
  unfold tab at h
  rw [_root_.Adic.get_mkTab e b i (n % 4) (Nat.mod_lt _ (by decide))] at h
  split at h
  · unfold _root_.Adic.mkRes at h
    split at h
    · cases h
    · next x hl =>
      split at h
      · next hp => exact haltE_of _ n x h6 hl hp
      · split at h
        · cases h
        · split at h <;> cases h
  · cases h

/-- **The adapter**: a halting entry met by the checker's orbit is met by the map's orbit, so `check` holds. -/
theorem check_of_meets : ∀ (j i n : Nat) (y : Nat × Nat) (t : Nat), 6 ≤ n →
    _root_.Adic.iter tab j (i, n) = some y → _root_.Adic.H tab y →
    ∃ K, check K (_root_.Adic.ctx i, n, t) = true := by
  intro j
  induction j with
  | zero =>
    intro i n y t h6 hy hH
    simp only [_root_.Adic.iter, Option.some.injEq] at hy
    subst hy
    exact ⟨0, H_haltE h6 hH⟩
  | succ j ih =>
    intro i n y t h6 hy hH
    simp only [_root_.Adic.iter] at hy
    cases hs : _root_.Adic.step tab (i, n) with
    | none => rw [hs] at hy; cases hy
    | some z =>
      rw [hs] at hy
      obtain ⟨hn, z6⟩ := step_nextE h6 hs
      obtain ⟨K, hK⟩ := ih z.1 z.2 y (t + n) z6 hy hH
      refine ⟨K + 1, ?_⟩
      simp only [check, hn, hK, Bool.or_true]

end VLC.Adic

namespace O2

/-- **One checker run, three halts.** If the 2-adic checker finds a halt on the orbit of
`1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` (`VLC`, from context 0 and n = 19), all three machines of orbit O2 halt
from blank tape. -/
theorem halts_of_seg_all (L Lf f s : Nat) (hL : 1 ≤ L)
    (h : Adic.seg VLC.Adic.tab L Lf f (3 ^ L) s 0 [19] = true) :
    H92948.HaltsFromBlank ∧ H119593.HaltsFromBlank ∧ H121010.HaltsFromBlank := by
  have hv : Adic.val L [19] = 19 := by simp [Adic.val]
  obtain ⟨j, y, hy, hH⟩ := Adic.seg_sound _ L Lf f hL s 0 [19] h
  rw [hv] at hy
  obtain ⟨K, hK⟩ := VLC.Adic.check_of_meets j 0 19 y 153 (by decide) hy hH
  rw [H121010.x0_ctx] at hK
  exact halts_of_check_Z K hK

end O2

namespace VLC.Adic.Test

/-- The adapter on a real halt (the checker's test case, `Adic/Test.lean`): from context 43 with n = 13,913 the
checker meets a halting entry, so the map's own criterion `check` holds there. Kernel only. -/
theorem halt_seg : _root_.Adic.seg tab 8 4 3 (3 ^ 8) 3 43 [13913] = true := by decide +kernel

theorem check_example : ∃ K, check K (_root_.Adic.ctx 43, 13913, 0) = true := by
  obtain ⟨j, y, hy, hH⟩ := _root_.Adic.seg_sound _ 8 4 3 (by decide) 3 43 [13913] halt_seg
  exact check_of_meets j 43 13913 y 0 (by decide) hy hH

end VLC.Adic.Test
