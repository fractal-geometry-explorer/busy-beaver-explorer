import Scan
import Counter

/-!
# The turns are always defined: only the tokens can fail

`spass` (`Scan.lean`) can fail in two ways: the old tape does not split into tokens, or the pass on the groups has no
turn. The second never happens. Call a list of groups *good* (`Counter.Good`) if every group has `q ≥ 1` and `p ≥ 2`,
except that the leftmost one (the last in the list) may have `p = 1`. On a good list the pass always has a turn, or
it is an overflow (which `xpass` handles), and the groups after the end move are good again, whatever the old tape
(`spass_total`). Whether `scan` succeeds depends only on the bits it reads, not on the open group
(`scan_isSome_indep`), so `tokOk y` says whether the end move can read `y`.

So the open statement for the four machines is now a statement about the old tape alone: `never_halt_A''` and
`never_halt_E''` need only that every frame reached has `tokOk y`.
-/

namespace U89727

open TM

/-- The end move can read the old tape `y` (then blank) in tokens. -/
def tokOk (y : List Bool) : Bool :=
  match pad y with
  | false :: t => (scan 2 0 [] t).isSome
  | _ => false

/-- Whether `scan` succeeds depends only on the word. -/
theorem scan_isSome_indep : ∀ (n : Nat) (y : List Bool), y.length ≤ n → ∀ (p q : Nat) (acc : List Grp)
    (p' q' : Nat) (acc' : List Grp), (scan p q acc y).isSome = true → (scan p' q' acc' y).isSome = true := by
  intro n
  induction n with
  | zero =>
    intro y hy p q acc p' q' acc' _
    have : y = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [scan]
  | succ n ih =>
    intro y hy p q acc p' q' acc' h
    match y with
    | true :: false :: t =>
      simp only [List.length_cons] at hy
      simp only [scan] at h ⊢
      exact ih t (by omega) _ _ _ _ _ _ h
    | false :: true :: false :: false :: t =>
      simp only [List.length_cons] at hy
      simp only [scan] at h ⊢
      split at h <;> split <;> exact ih t (by omega) _ _ _ _ _ _ h
    | false :: false :: true :: false :: t =>
      simp only [List.length_cons] at hy
      simp only [scan] at h ⊢
      split at h
      · split
        · exact ih t (by omega) _ _ _ _ _ _ h
        · split <;> exact ih t (by omega) _ _ _ _ _ _ h
      · split at h
        · split
          · exact ih t (by omega) _ _ _ _ _ _ h
          · split <;> exact ih t (by omega) _ _ _ _ _ _ h
        · split
          · exact ih t (by omega) _ _ _ _ _ _ h
          · split <;> exact ih t (by omega) _ _ _ _ _ _ h
    | false :: true :: false :: true :: t => simp [scan]
    | [] => simp [scan]
    | [b] => cases b <;> simp_all [scan]
    | [b, c] => cases b <;> cases c <;> simp_all [scan]
    | [b, c, d] => cases b <;> cases c <;> cases d <;> simp_all [scan]
    | true :: true :: t => simp_all [scan]
    | false :: false :: false :: t => simp_all [scan]
    | false :: true :: true :: t => simp_all [scan]
    | false :: false :: true :: true :: t => simp_all [scan]

theorem good_push (p q : Nat) (l : List Grp) (hp : 1 ≤ p) (hq : 1 ≤ q) (h2 : l = [] ∨ 2 ≤ p) (hl : Good l) :
    Good ((p, q) :: l) := by
  rcases h2 with rfl | h2
  · exact good_single _ ⟨hp, hq⟩
  · exact good_cons _ _ ⟨h2, hq⟩ hl

/-- The groups that `scan` closes keep a list good: each has `q ≥ 1`, and `p ≥ 2` unless it goes at the far end. -/
theorem scan_good : ∀ (n : Nat) (y : List Bool), y.length ≤ n → ∀ (p q : Nat) (acc base out : List Grp)
    (y' : List Bool), scan p q acc y = some (out, y') → 1 ≤ p → (acc ++ base = [] ∨ 2 ≤ p) →
    Good (acc ++ base) → Good (out ++ base) := by
  intro n
  induction n with
  | zero =>
    intro y hy p q acc base out y' h hp h2 hg
    have : y = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp only [scan, List.all_nil, ite_true, Option.some.injEq] at h
    split at h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, -⟩ := h
    · exact hg
    · exact good_push p q _ hp (by omega) h2 hg
  | succ n ih =>
    intro y hy p q acc base out y' h hp h2 hg
    unfold scan at h
    split at h
    · rename_i t
      simp only [List.length_cons] at hy
      exact ih t (by omega) p (q + 1) acc base out y' h hp h2 hg
    · rename_i t
      simp only [List.length_cons] at hy
      split at h
      · exact ih t (by omega) (p + 2) 0 acc base out y' h (by omega) (Or.inr (by omega)) hg
      · rename_i hq
        exact ih t (by omega) 2 0 ((p, q) :: acc) base out y' h (by omega) (Or.inr (Nat.le_refl 2))
          (good_push p q _ hp (by omega) h2 hg)
    · rename_i t
      simp only [List.length_cons] at hy
      split at h
      · exact ih t (by omega) (p + 2) 0 acc base out y' h (by omega) (Or.inr (by omega)) hg
      · split at h
        · exact ih t (by omega) (p + 3) 0 acc base out y' h (by omega) (Or.inr (by omega)) hg
        · rename_i hq0 hq1
          exact ih t (by omega) 3 0 ((p, q - 1) :: acc) base out y' h (by omega) (Or.inr (by omega))
            (good_push p (q - 1) _ hp (by omega) h2 hg)
    · rename_i t
      simp only [Option.some.injEq] at h
      split at h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, -⟩ := h
      · exact hg
      · exact good_push p q _ hp (by omega) h2 hg
    · split at h
      · simp only [Option.some.injEq] at h
        split at h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, -⟩ := h
        · exact hg
        · exact good_push p q _ hp (by omega) h2 hg
      · simp at h

theorem tokOk_pad (y : List Bool) (h : tokOk y = true) : ∃ t, pad y = false :: t ∧ (scan 2 0 [] t).isSome = true := by
  unfold tokOk at h
  split at h
  · exact ⟨_, ‹_›, h⟩
  · simp at h

theorem scanC_total (out : List Grp) (y : List Bool) (ho : Good out) (ht : tokOk y = true) :
    ∃ f, scanC out y = some f ∧ Good f.gs := by
  obtain ⟨t, hpt, hs⟩ := tokOk_pad y ht
  obtain ⟨⟨o, y'⟩, hx⟩ := Option.isSome_iff_exists.1 hs
  refine ⟨⟨o ++ out, y'⟩, by simp [scanC, hpt, hx], ?_⟩
  exact scan_good t.length t (Nat.le_refl _) 2 0 [] out o y' hx (by omega) (Or.inr (Nat.le_refl 2)) ho

theorem scanE_total (P : Nat) (r : List Grp) (y : List Bool) (hP : 1 ≤ P) (hr : Good r) (h2 : r = [] ∨ 2 ≤ P)
    (ht : tokOk y = true) : ∃ f, scanE P r y = some f ∧ Good f.gs := by
  obtain ⟨t, hpt, hs⟩ := tokOk_pad y ht
  obtain ⟨⟨o, y'⟩, hx⟩ := Option.isSome_iff_exists.1
    (scan_isSome_indep t.length t (Nat.le_refl _) 2 0 [] P 2 [] hs)
  refine ⟨⟨o ++ r, y'⟩, by simp [scanE, hP, hpt, hx], ?_⟩
  exact scan_good t.length t (Nat.le_refl _) P 2 [] r o y' hx hP (by simpa using h2) (by simpa using hr)

/-- **On good groups the token pass is defined whenever the end move can read the old tape, and the groups stay
good.** -/
theorem spass_total (gs : List Grp) (y : List Bool) (hg : Good gs) (ht : tokOk y = true) :
    ∃ f', spass ⟨gs, y⟩ = some f' ∧ Good f'.gs := by
  have hsplit : gs = gs.takeWhile isPass ++ gs.dropWhile isPass := (List.takeWhile_append_dropWhile).symm
  have hpre : ∀ g ∈ gs.takeWhile isPass, isPass g = true := fun g hg => mem_takeWhile hg
  have hrest : Good (gs.dropWhile isPass) := good_suffix _ _ (hsplit ▸ hg)
  have hhead : ∀ g r, gs.dropWhile isPass = g :: r → isPass g = false := dw_head isPass gs
  simp only [spass, core, xpass]
  generalize gs.takeWhile isPass = pre at *
  generalize gs.dropWhile isPass = rest at *
  rcases rest with _ | ⟨⟨p, q⟩, r⟩
  · -- the carry reaches the far end
    simp only [turn]
    rcases hs : splitLast pre with _ | ⟨a, g⟩
    · have := splitLast_none pre hs
      subst this
      exact scanE_total 1 [] y (Nat.le_refl 1) good_nil (Or.inl rfl) ht
    · have hpa := splitLast_eq pre a g hs
      subst hpa
      have hgp : isPass g = true := hpre g (by simp)
      have ha : ∀ x ∈ a, isPass x = true := fun x hx => hpre x (by simp [hx])
      refine scanC_total _ y ?_ ht
      rw [List.append_assoc]
      exact good_append _ _ (flatMap_Rs_strong a ha) (MRs_good g hgp 1 (Nat.le_refl 1) [] good_nil (by simp))
  · have hnp := hhead (p, q) r rfl
    obtain ⟨hw, hs⟩ := good_head _ _ hrest
    have hr : Good r := good_suffix [(p, q)] r hrest
    simp only [Weak] at hw
    have hnp' : ¬ (1 ≤ p ∧ 2 ≤ q ∧ q % 3 ≠ 1) := by
      intro h; rw [← isPass_iff] at h; simp [h] at hnp
    have hq : q % 3 = 1 := by omega
    by_cases hp : 2 ≤ p
    · by_cases hq1 : q = 1
      · -- E-turn
        subst hq1
        have ht' : turn ((p, 1) :: r) = some (.inr (p + 1, r)) := by simp [turn, hp]
        rw [ht']
        rcases hsl : splitLast pre with _ | ⟨a, g⟩
        · have := splitLast_none pre hsl
          subst this
          exact scanE_total (p + 1) r y (by omega) hr (Or.inr (by omega)) ht
        · have hpa := splitLast_eq pre a g hsl
          subst hpa
          have hgp : isPass g = true := hpre g (by simp)
          have ha : ∀ x ∈ a, isPass x = true := fun x hx => hpre x (by simp [hx])
          refine scanC_total _ y ?_ ht
          rw [List.append_assoc]
          exact good_append _ _ (flatMap_Rs_strong a ha)
            (MRs_good g hgp (p + 1) (by omega) r hr (fun _ => by omega))
      · -- C-turn
        have hq4 : 4 ≤ q := by omega
        have ht' : turn ((p, q) :: r) =
            some (.inl (List.replicate ((q - 4) / 3) (2, 1) ++ [(p + 1, 3)] ++ r)) := by
          simp [turn, hp, hq4, hq]; omega
        rw [ht']
        refine scanC_total _ y ?_ ht
        refine good_append _ _ (flatMap_Rs_strong pre hpre) ?_
        rw [List.append_assoc]
        refine good_append _ _
          (by intro x hx; simp [List.mem_replicate] at hx; obtain ⟨-, rfl⟩ := hx; simp [Strong]) ?_
        exact good_cons _ _ ⟨by omega, by omega⟩ hr
    · -- p = 1: the leftmost group, an overflow
      have hr0 : r = [] := by
        cases r with
        | nil => rfl
        | cons x r' => have := (hs (by simp)).1; simp at this; omega
      subst hr0
      obtain rfl : p = 1 := by omega
      have ht' : turn [(1, q)] = none := by simp [turn]
      rw [ht']
      simp only [overflowX]
      by_cases hq1 : q = 1
      · subst hq1; exact ⟨_, rfl, good_nil⟩
      · have hq4 : 4 ≤ q ∧ q % 3 = 1 := ⟨by omega, hq⟩
        simp only [hq1, hq4, ite_false, ite_true, and_self]
        exact ⟨_, rfl, good_single _ ⟨Nat.le_refl 1, Nat.le_refl 1⟩⟩

theorem sIter_succ' : ∀ (j : Nat) (f : XF), sIter (j + 1) f = (sIter j f).bind spass
  | 0, f => by simp [sIter]
  | j + 1, f => by
    calc sIter (j + 1 + 1) f = (spass f).bind (fun g => sIter (j + 1) g) := rfl
      _ = (spass f).bind (fun g => (sIter j g).bind spass) := by simp only [sIter_succ' j]
      _ = ((spass f).bind (sIter j)).bind spass := by rw [Option.bind_assoc]
      _ = (sIter (j + 1) f).bind spass := rfl

/-- From a good frame, if every frame reached can be read in tokens, every number of token passes is defined. -/
theorem sIter_total (f0 : XF) (hg : Good f0.gs) (htok : ∀ j f, sIter j f0 = some f → tokOk f.y = true) :
    ∀ j, ∃ f, sIter j f0 = some f ∧ Good f.gs := by
  intro j
  induction j with
  | zero => exact ⟨f0, rfl, hg⟩
  | succ j ih =>
    obtain ⟨f, hf, hgf⟩ := ih
    obtain ⟨f', hs, hg'⟩ := spass_total f.gs f.y hgf (htok j f hf)
    exact ⟨f', by rw [sIter_succ', hf]; exact hs, hg'⟩

theorem startA_good : Good Start.startA.gs :=
  good_append [(6, 1), (5, 1), (2, 3), (6, 8)] [(1, 3)] (by simp [Strong]) (good_single _ ⟨by decide, by decide⟩)

theorem startE_good : Good Start.startE.gs :=
  good_append [(5, 1), (5, 1)] [(1, 3)] (by simp [Strong]) (good_single _ ⟨by decide, by decide⟩)

/-- **If every frame reached from `startA` can be read in tokens, neither machine with start A halts.** -/
theorem never_halt_A'' (h : ∀ j f, sIter j Start.startA = some f → tokOk f.y = true) :
    ¬ H89727.HaltsFromBlank ∧ ¬ Halts Link.H71717 (blankCfg .A) :=
  never_halt_A' fun j => by
    obtain ⟨f, hf, -⟩ := sIter_total _ startA_good h j
    simp [hf]

/-- **If every frame reached from `startE` can be read in tokens, neither machine with start E halts.** -/
theorem never_halt_E'' (h : ∀ j f, sIter j Start.startE = some f → tokOk f.y = true) :
    ¬ Halts Link.H87823 (blankCfg .A) ∧ ¬ Halts Link.H149064 (blankCfg .A) :=
  never_halt_E' fun j => by
    obtain ⟨f, hf, -⟩ := sIter_total _ startE_good h j
    simp [hf]

end U89727
