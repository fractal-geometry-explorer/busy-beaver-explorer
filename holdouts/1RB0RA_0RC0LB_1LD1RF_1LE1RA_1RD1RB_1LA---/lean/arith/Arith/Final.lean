import Arith.Fourth
import Arith.LogTwo
import Arith.Pstep

/-! # The third machine: from the first round start to a halting block

The exact run up to 272,335,087 blocks, `log_φ 2` to 408,503,000 bits, the reading of the first 775 long blocks, and the reading
of the blocks behind them up to a fatal one. -/

namespace H97509

/-- rounds lead to a first block that halts the machine -/
def Dead (s : Nums) : Prop := ∃ t, Rounds s t ∧ (Fatal t ∨ ExactHalt t)

theorem rules : Rules Dead where
  back := fun r ⟨t, h, k⟩ => ⟨t, r.trans h, k⟩
  fatal := fun h => ⟨_, .refl _, .inl h⟩
  r2 := fun m a n r N h1 h2 => ⟨_, .refl _, .inr ⟨m, a, n, r, N, rfl, .inl ⟨h1, h1 ▸ h2⟩⟩⟩
  r3 := fun m a n r N h1 h2 => by
    subst h1
    exact ⟨_, _, by simpa using Rounds.one (.inr (.wlow (m+1) n r N h2))⟩
  r4 := fun m a n r N h1 h2 h3 => by
    subst h1
    exact ⟨_, _, by simpa using Rounds.one (.inr (.wnest (m+1) n r N h2 h3))⟩
  r5 := fun m a n r N h1 h2 => ⟨_, .refl _, .inr ⟨m, a, n, r, N, rfl, .inr ⟨h1, h2⟩⟩⟩

/-- the whole computation: `lims` are the places where the climbs of the exact run are cut, `P`, `E` the working precision and its
margin, `KP` the number of pairs of blocks before the fatal one that are read, `w`, `q` the bits of `log_φ 2` -/
def check2 (lims : List ℕ) (P E KP w q : ℕ) : Bool :=
  match xrun 100000 lims x2 with
  | none => false
  | some x => match stage1 x P E with
    | none => false
    | some y => match l2Of w q with
      | none => false
      | some l => stage2 y P E KP q l

theorem check2_sound {lims : List ℕ} {P E KP w q : ℕ} (h : check2 lims P E KP w q = true) : Dead start2 := by
  unfold check2 at h
  split at h
  · cases h
  rename_i x hx
  split at h
  · cases h
  rename_i y hy
  split at h
  · cases h
  rename_i l hl
  obtain ⟨w, N, hw⟩ := stage1_sound (xrun_ok x2_ok hx) hy
  obtain ⟨h1, h2⟩ := l2Of_ok hl
  exact stage2_sound rules pstep_sound h h1 h2 hw

#print axioms check2_sound

end H97509
