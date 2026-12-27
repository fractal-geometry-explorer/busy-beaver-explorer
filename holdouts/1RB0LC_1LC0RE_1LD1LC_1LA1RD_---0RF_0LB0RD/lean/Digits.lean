import Machine
import Rules
import Wave
import Steps

/-!
# 1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD: a wave in digit form

`Wave.lean` describes a wave with slots left of the head (`wave n ds ss`).  Here the same wave is a map on the digit
list (as in `py/model.py`): a wave with value `a` at a digit, followed by the digits `ds`,

* `a` odd: the digit becomes `a/2 + 4`, the next digit gains `a/2 + 1` (a new digit past the end), and it stops;
* `a` even: the digit becomes `a/2 + 1` and the wave goes on to the next digit with carry `a/2 - 1`; on the last
  digit an even `a ≤ 2` halts (`endW`).

`fw c D` is a wave arriving with carry `c` at the first digit of `D`; its cost is `zc (a - 2)` per digit, as in
`waveC`.  `nextC_eq` says that a cycle (`nextC`) is the wave with carry 4 followed by the wave with carry 0.
-/

namespace H100296

open TM

/-- A wave with value `a` at the last digit (cost included); `none` is a halt. -/
def endW (a : Nat) : Option (List Nat × Nat) :=
  if a % 2 = 1 then some ([a / 2 + 4, a / 2 + 1], zc (a - 2))
  else if a ≤ 2 then none
  else (endW (a / 2 - 1)).map (fun p => ((a / 2 + 1) :: p.1, zc (a - 2) + p.2))
termination_by a
decreasing_by omega

/-- A wave with value `a` at a digit followed by the digits `ds`. -/
def fullW (a : Nat) : List Nat → Option (List Nat × Nat)
  | [] => endW a
  | r :: ds =>
    if a % 2 = 1 then some ((a / 2 + 4) :: (r + a / 2 + 1) :: ds, zc (a - 2))
    else (fullW (r + (a / 2 - 1)) ds).map (fun p => ((a / 2 + 1) :: p.1, zc (a - 2) + p.2))

/-- A wave arriving with carry `c` at the first digit of `D` (past the end if `D = []`). -/
def fw (c : Nat) : List Nat → Option (List Nat × Nat)
  | [] => endW c
  | d :: ds => fullW (d + c) ds

theorem ret_push {h s : Nat} (ss : List Nat) (t : List Nat) (hh : 2 ≤ h) (hs : 1 ≤ s) :
    ret (s :: ss) (h - 2) t = ret ss (s + 1 - 2) (h :: t) := by
  simp only [ret]
  rw [show h - 2 + 2 = h by omega, show s - 1 = s + 1 - 2 by omega]

theorem endW_shape : ∀ (a : Nat) (L : List Nat) (c : Nat), endW a = some (L, c) → ∃ h t, L = h :: t ∧ 2 ≤ h := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
  intro L c h
  unfold endW at h
  by_cases h1 : a % 2 = 1
  · simp only [h1, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨_, _, h.1.symm, by omega⟩
  · by_cases h2 : a ≤ 2
    · simp [h1, h2] at h
    · simp only [h1, h2, ite_false] at h
      cases he : endW (a / 2 - 1) with
      | none => rw [he] at h; cases h
      | some p =>
        rw [he] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨_, _, h.1.symm, by omega⟩

theorem fullW_shape : ∀ (ds : List Nat) (a : Nat) (L : List Nat) (c : Nat), 2 ≤ a → fullW a ds = some (L, c) →
    ∃ h t, L = h :: t ∧ 2 ≤ h := by
  intro ds
  induction ds with
  | nil => intro a L c _ h; exact endW_shape a L c h
  | cons r ds _ =>
    intro a L c ha h
    simp only [fullW] at h
    by_cases h1 : a % 2 = 1
    · simp only [h1, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨_, _, h.1.symm, by omega⟩
    · simp only [h1, ite_false] at h
      cases he : fullW (r + (a / 2 - 1)) ds with
      | none => rw [he] at h; cases h
      | some p =>
        rw [he] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨_, _, h.1.symm, by omega⟩

/-- The last digit: `waveL` is `endW`. -/
theorem endW_eq : ∀ (a : Nat) (ss : List Nat), 2 ≤ a → (∀ s ∈ ss, 1 ≤ s) →
    (endW a = none → waveL (a - 2) ss = none) ∧
    (∀ h t c, endW a = some (h :: t, c) → waveL (a - 2) ss = some (ret ss (h - 2) t) ∧ waveLC (a - 2) = c) := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
  intro ss ha hs
  by_cases h1 : a % 2 = 1
  · have e : endW a = some ([a / 2 + 4, a / 2 + 1], zc (a - 2)) := by
      unfold endW; simp only [h1, ite_true]
    rw [e]
    refine ⟨(fun h => by cases h), ?_⟩
    intro h t c hh
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hh
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
    unfold waveL waveLC
    have h1' : (a - 2) % 2 = 1 := by omega
    simp only [h1', ite_true]
    rw [show (a - 2) / 2 + 3 = a / 2 + 4 - 2 by omega, show (a - 2) / 2 + 2 = a / 2 + 1 by omega]
    simp
  by_cases h2 : a = 2
  · subst h2
    have e : endW 2 = none := by unfold endW; decide
    rw [e]
    refine ⟨fun _ => by rw [waveL]; simp, fun h t c hh => by cases hh⟩
  by_cases h4 : a = 4
  · subst h4
    have e : endW 4 = some ([3, 4, 1], zc 2 + zc 0) := by
      unfold endW; simp only [show (4 : Nat) % 2 = 1 ↔ False by decide, ite_false,
        show ¬ (4 : Nat) ≤ 2 by decide]
      unfold endW; simp only [show (4 / 2 - 1 : Nat) % 2 = 1 by decide, ite_true]
      rfl
    rw [e]
    refine ⟨(fun h => by cases h), ?_⟩
    intro h t c hh
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hh
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
    unfold waveL waveLC
    simp only [show (4 - 2 : Nat) % 2 = 1 ↔ False by decide, ite_false, show (4 - 2 : Nat) = 2 by decide,
      show ¬ ((2 : Nat) = 0) by decide, ite_true]
    refine ⟨?_, by decide⟩
    simp only [ret]
  · -- a even, at least 6
    have h6 : 6 ≤ a := by omega
    have e : endW a = (endW (a / 2 - 1)).map (fun p => ((a / 2 + 1) :: p.1, zc (a - 2) + p.2)) := by
      rw [endW]; simp only [h1, ite_false, show ¬ a ≤ 2 by omega]
    have ew : waveL (a - 2) ss = waveL (a / 2 - 1 - 2) (((a - 2) / 2 + 1) :: ss) := by
      rw [waveL]
      simp only [show ¬ ((a - 2) % 2 = 1) by omega, show ¬ (a - 2 = 0) by omega, show ¬ (a - 2 = 2) by omega,
        ite_false]
      rw [show (a - 2) / 2 - 2 = a / 2 - 1 - 2 by omega]
    have ec : waveLC (a - 2) = zc (a - 2) + waveLC (a / 2 - 1 - 2) := by
      rw [waveLC]
      simp only [show ¬ ((a - 2) % 2 = 1) by omega, show ¬ (a - 2 = 0) by omega, show ¬ (a - 2 = 2) by omega,
        ite_false]
      rw [show (a - 2) / 2 - 2 = a / 2 - 1 - 2 by omega]
    obtain ⟨ihn, ihs⟩ := ih (a / 2 - 1) (by omega) (((a - 2) / 2 + 1) :: ss) (by omega)
      (slots_cons hs (by omega))
    rw [e, ew, ec]
    cases he : endW (a / 2 - 1) with
    | none => exact ⟨fun _ => ihn he, fun h t c hh => by cases hh⟩
    | some p =>
      obtain ⟨L, c0⟩ := p
      refine ⟨(fun h => by cases h), ?_⟩
      intro h t c hh
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hh
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
      obtain ⟨h', t', rfl, hh'⟩ := endW_shape _ _ _ he
      obtain ⟨r1, r2⟩ := ihs h' t' c0 he
      refine ⟨?_, by rw [r2]⟩
      rw [r1, ret_push ss t' hh' (by omega)]
      rw [show (a - 2) / 2 + 1 + 1 - 2 = a / 2 + 1 - 2 by omega]

/-- A wave inside the digits: `wave` is `fullW`. -/
theorem fullW_eq : ∀ (ds : List Nat) (a : Nat) (ss : List Nat), 2 ≤ a → Good ds → (∀ s ∈ ss, 1 ≤ s) →
    (fullW a ds = none → wave (a - 2) ds ss = none) ∧
    (∀ h t c, fullW a ds = some (h :: t, c) → wave (a - 2) ds ss = some (ret ss (h - 2) t) ∧
      waveC (a - 2) ds = c) := by
  intro ds
  induction ds with
  | nil =>
    intro a ss ha _ hs
    obtain ⟨h1, h2⟩ := endW_eq a ss ha hs
    exact ⟨fun h => by simp only [wave]; exact h1 h, fun h t c hh => by simp only [wave, waveC]; exact h2 h t c hh⟩
  | cons r ds ih =>
    intro a ss ha hg hs
    by_cases h1 : a % 2 = 1
    · have e : fullW a (r :: ds) = some ((a / 2 + 4) :: (r + a / 2 + 1) :: ds, zc (a - 2)) := by
        simp only [fullW, h1, ite_true]
      rw [e]
      refine ⟨(fun h => by cases h), ?_⟩
      intro h t c hh
      simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hh
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
      have h1' : (a - 2) % 2 = 1 := by omega
      simp only [wave, waveC, h1', ite_true]
      rw [show (a - 2) / 2 + 3 = a / 2 + 4 - 2 by omega, show r + (a - 2) / 2 + 2 = r + a / 2 + 1 by omega]
      simp
    · have e : fullW a (r :: ds) = (fullW (r + (a / 2 - 1)) ds).map
          (fun p => ((a / 2 + 1) :: p.1, zc (a - 2) + p.2)) := by
        simp only [fullW, h1, ite_false]
      have h1' : ¬ ((a - 2) % 2 = 1) := by omega
      rw [e]
      by_cases h2 : 2 ≤ r + (a - 2) / 2
      · have ew : wave (a - 2) (r :: ds) ss = wave (r + (a / 2 - 1) - 2) ds (((a - 2) / 2 + 1) :: ss) := by
          simp only [wave, h1', h2, ite_false, ite_true]
          rw [show r + (a - 2) / 2 - 2 = r + (a / 2 - 1) - 2 by omega]
        have ec : waveC (a - 2) (r :: ds) = zc (a - 2) + waveC (r + (a / 2 - 1) - 2) ds := by
          simp only [waveC, h1', h2, ite_false, ite_true]
          rw [show r + (a - 2) / 2 - 2 = r + (a / 2 - 1) - 2 by omega]
        obtain ⟨ihn, ihs⟩ := ih (r + (a / 2 - 1)) (((a - 2) / 2 + 1) :: ss) (by omega) (good_tail hg)
          (slots_cons hs (by omega))
        rw [ew, ec]
        cases he : fullW (r + (a / 2 - 1)) ds with
        | none => exact ⟨fun _ => ihn he, fun h t c hh => by cases hh⟩
        | some p =>
          obtain ⟨L, c0⟩ := p
          refine ⟨(fun h => by cases h), ?_⟩
          intro h t c hh
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hh
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
          obtain ⟨h', t', rfl, hh'⟩ := fullW_shape _ _ _ _ (by omega) he
          obtain ⟨r1, r2⟩ := ihs h' t' c0 he
          refine ⟨?_, by rw [r2]⟩
          rw [r1, ret_push ss t' hh' (by omega)]
          rw [show (a - 2) / 2 + 1 + 1 - 2 = a / 2 + 1 - 2 by omega]
      · -- only a last digit 1 with a = 2
        obtain ⟨hr, hds⟩ : r = 1 ∧ ds = [] := by
          cases ds with
          | nil => simp only [Good] at hg; exact ⟨by omega, rfl⟩
          | cons e ds => have := hg.1; omega
        have ha2 : a = 2 := by omega
        subst hr; subst hds; subst ha2
        have e1 : fullW (1 + 2 / 2 - 1) [] = some ([4, 1], 0) := by
          simp only [fullW]; unfold endW; decide
        rw [e1]
        refine ⟨(fun h => by cases h), ?_⟩
        intro h t c hh
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hh
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
        simp only [wave, waveC, show ¬ ((2 - 2 : Nat) % 2 = 1) by decide, show ¬ (2 ≤ 1 + (2 - 2) / 2) by decide,
          ite_false]
        refine ⟨?_, by decide⟩
        simp only [ret]

/-- A cycle is the wave with carry 4 followed by the wave with carry 0. -/
theorem nextC_eq (D : List Nat) (hi : Inv D) :
    nextC D = (fw 4 D).bind (fun p => (fw 0 p.1).map (fun q => (q.1, 60 + p.2 + q.2))) := by
  obtain ⟨hne, hg⟩ := hi
  match D, hne, hg with
  | x :: rs, _, hg =>
    obtain ⟨n1, s1⟩ := fullW_eq rs (x + 4) [] (by omega) (good_tail hg) (by simp)
    simp only [nextC, fw]
    rw [show x + 2 = x + 4 - 2 by omega]
    cases e1 : fullW (x + 4) rs with
    | none => rw [n1 e1]; rfl
    | some p =>
      obtain ⟨L, c1⟩ := p
      obtain ⟨h, t, rfl, hh⟩ := fullW_shape _ _ _ _ (by omega) e1
      obtain ⟨w1, k1⟩ := s1 h t c1 e1
      rw [w1]
      simp only [ret, Option.bind_some]
      -- the second wave
      have g1 : Good t := by
        have := (wave_some (SL blank [2]) rs (x + 4 - 2) [] (h - 2) t (by simp) (good_tail hg) w1).2
        exact this
      obtain ⟨n2, s2⟩ := fullW_eq t (h + 0) [] (by omega) g1 (by simp)
      rw [show h - 2 = h + 0 - 2 by omega]
      cases e2 : fullW (h + 0) t with
      | none => rw [n2 e2]; rfl
      | some q =>
        obtain ⟨L2, c2⟩ := q
        obtain ⟨h2, t2, rfl, hh2⟩ := fullW_shape _ _ _ _ (by omega) e2
        obtain ⟨w2, k2⟩ := s2 h2 t2 c2 e2
        rw [w2]
        simp only [ret, Option.map_some]
        rw [show h2 - 2 + 2 = h2 by omega, k1, k2]

end H100296
