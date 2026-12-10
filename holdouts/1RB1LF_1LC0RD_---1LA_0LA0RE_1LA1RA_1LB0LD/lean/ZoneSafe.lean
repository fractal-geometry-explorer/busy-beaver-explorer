import ZoneCert
import ReductionU

/-!
# The zone simulator of 1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD never gets stuck

`zone_safe : ZoneSafe` (the hypothesis of `halts_iff_safe` in `ReductionU.lean`), from the generated certificate
`ZoneCert.lean` (checked by the kernel, `cert_check`) and the generic step lemma `TM.Zone.Safe.step_ok`:

* every configuration reachable from `ini c T` (`1 ≤ c ≤ 3`, any tail `T`) before a round start is in the invariant
  `Inv` (`inv_reach`): `ini c T` is, because its key depends only on `T.take 3` (`start_ok` checks all 45 cases),
  and `step_ok` keeps it, since `stopC` holds only on configurations that `decode` reads (`stop_sound`);
* from the invariant, `astep` is not `stuck`.

So `halts_iff_uncond` decides the machine's halting by the round map with fuel alone.
-/

namespace H176107

open TM TM.Zone TM.Zone.Safe ZoneCert

/-- The invariant of the certificate. -/
abbrev ZInv := Inv 7 zD zS 0 qn zA zT

theorem zD_ok : tabOK zD = true := by decide

/-! ## The stop predicate holds only where `decode` reads a round start -/

/-- The cells (head first) that bring the stop DFA from state 0 to state `s`, before a run of ones. -/
def sfx : Nat → List Bool
  | 1 => [false]
  | 2 => [true, false]
  | 3 => [true, true, false]
  | 4 => [true, true, true, false]
  | 5 => [false, true, true, true, false]
  | 6 => [false, false, true, true, true, false]
  | _ => []

theorem srun_inv : ∀ r : List Bool, srun zS 0 (r.map Bool.toNat) = 7 ∨
    (srun zS 0 (r.map Bool.toNat) < 7 ∧ ∃ n, r = sfx (srun zS 0 (r.map Bool.toNat)) ++ List.replicate n true)
  | [] => Or.inr ⟨by decide, 0, rfl⟩
  | x :: r => by
    rw [List.map_cons, srun_cons]
    rcases srun_inv r with h | ⟨hlt, n, hr⟩
    · rw [h]; left; cases x <;> rfl
    · generalize srun zS 0 (r.map Bool.toNat) = t at hlt hr ⊢
      subst hr
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 by omega)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases x <;>
        first
        | exact Or.inl rfl
        | exact Or.inr ⟨by decide, n, rfl⟩
        | exact Or.inr ⟨by decide, n + 1, rfl⟩

theorem ones_replicate : ∀ n : Nat, (ones (List.replicate n true)).2 = []
  | 0 => rfl
  | n + 1 => by simp only [List.replicate_succ, ones]; exact ones_replicate n

theorem stop_sound {c : ACfg St} (h : stopC 7 zD zS 0 stopA c = true) : (decode c).isSome = true := by
  obtain ⟨z, a, b, m, o, q⟩ := c
  cases z with
  | R => simp [stopC] at h
  | L =>
    cases b with
    | nil => simp [stopC, stk, labs] at h
    | cons x b' =>
      simp only [stopC, stk, List.map_cons, labs] at h
      obtain ⟨l1, -, l3⟩ := lab_parts x.toNat _ (srun zS 0 (b'.map Bool.toNat)) (toNat_le x)
        (ite_le (b'.map Bool.toNat))
      simp only [stopA, key, l1, l3, Bool.and_eq_true, Bool.not_false] at h
      obtain ⟨⟨⟨⟨⟨-, hq⟩, hm⟩, hw⟩, -⟩, hs⟩ := h
      replace hq := of_decide_eq_true hq
      replace hm := of_decide_eq_true hm
      replace hw := of_decide_eq_true hw
      replace hs : dstep zS (srun zS 0 (b'.map Bool.toNat)) x.toNat = 6 := by simpa using hs
      subst hq hm
      have ha : a = [] := by
        have h1 := (pop_digits (by decide : 0 < 7) a).1
        rw [hw] at h1
        cases a with
        | nil => rfl
        | cons y _ => cases y <;> simp [c3] at h1
      subst ha
      rw [← srun_cons, ← List.map_cons] at hs
      rcases srun_inv (x :: b') with h7 | ⟨-, n, hr⟩
      · rw [hs] at h7; cases h7
      · rw [hs] at hr
        rw [hr]
        simp [decode, sfx, headWord, ones_replicate]

theorem stopC_false {c : ACfg St} (h : (decode c).isSome = false) : stopC 7 zD zS 0 stopA c = false := by
  cases e : stopC 7 zD zS 0 stopA c with
  | false => rfl
  | true => rw [stop_sound e] at h; cases h

/-! ## The starts -/

theorem win_congr : ∀ (k : Nat) (l l' : List Bool), l.take k = l'.take k → win k l = win k l'
  | 0, _, _, _ => rfl
  | k + 1, [], [], _ => rfl
  | k + 1, [], _ :: _, h => by simp at h
  | k + 1, _ :: _, [], h => by simp at h
  | k + 1, x :: l, y :: l', h => by
    simp only [List.take_succ_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [win, c3, List.tail_cons, win_congr k l l' h]

theorem key_ini (c : Nat) (T : List Bool) : key 7 zD (ini c T) = key 7 zD (ini c (T.take 3)) := by
  have h : win 7 ([true, true, true, false] ++ (List.replicate c true ++ T)) =
      win 7 ([true, true, true, false] ++ (List.replicate c true ++ T.take 3)) := by
    apply win_congr
    simp only [List.take_append, List.take_take, List.length_cons, List.length_nil,
      List.length_replicate]
    congr 3
    omega
  simp only [key, ini, List.tail_cons, List.cons_append, List.nil_append] at h ⊢
  rw [h]
  rfl

/-- The tails of length at most 3. -/
def short3 : List (List Bool) :=
  [[], [false], [true], [false, false], [false, true], [true, false], [true, true],
   [false, false, false], [false, false, true], [false, true, false], [false, true, true],
   [true, false, false], [true, false, true], [true, true, false], [true, true, true]]

theorem take3_mem (T : List Bool) : T.take 3 ∈ short3 := by
  rcases T with _ | ⟨a, _ | ⟨b, _ | ⟨c, T⟩⟩⟩ <;>
    (try cases a) <;> (try cases b) <;> (try cases c) <;> simp [short3]

set_option maxRecDepth 100000 in
theorem start_ok : ([1, 2, 3] : List Nat).all (fun c => short3.all fun T =>
    anyK 7 qn zT (key 7 zD (ini c T)) fun p => accepts zA p (labs zS 0 (stk (ini c T)))) = true := by
  decide +kernel

theorem inv_ini {c : Nat} (T : List Bool) (h1 : 1 ≤ c) (h3 : c ≤ 3) : ZInv (ini c T) := by
  have hc : c ∈ ([1, 2, 3] : List Nat) := by simp; omega
  have h := start_ok
  simp only [List.all_eq_true] at h
  obtain ⟨p, hp, hacc⟩ := anyK_inv (h c hc _ (take3_mem T))
  refine ⟨p, ?_, SL.of_accepts hacc⟩
  rw [key_ini]
  exact hp

/-! ## Safety -/

theorem inv_reach {c : Nat} {T : List Bool} (h1 : 1 ≤ c) (h3 : c ≤ 3) {x : ACfg St} (hx : ZReach c T x) :
    ZInv x := by
  induction hx with
  | ini => exact inv_ini T h1 h3
  | step _ hd ha ih => exact (step_ok cert_check (by decide) zD_ok ih (stopC_false hd)).2 _ ha

theorem zone_safe : ZoneSafe := fun _ _ h1 h3 _ hx hd =>
  (step_ok cert_check (by decide) zD_ok (inv_reach h1 h3 hx) (stopC_false hd)).1

/-- **The reduction without hypotheses**: the machine halts from blank iff some fuel makes the round map halt. -/
theorem halts_iff_uncond : HaltsFromBlank ↔ ∃ f i, orbitF f i = .halt := halts_iff_safe zone_safe

end H176107
