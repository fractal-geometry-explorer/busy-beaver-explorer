import EpochMap
import Twin

/-!
# The long runs of the epoch map, as compiled definitions, and the twin's run beside this one's

Compiled with the map (`check_long.sh`), so that `EpochLong.lean` evaluates them with native code.
-/

namespace H38519

open TM

/-- The floor on the running time checked in `EpochLong.lean`. -/
def longN : Nat := 10 ^ 11817000

/-- 2^25 epochs are passed, with room for `longN` steps after them. -/
def longOK : Bool := passes 10000 25 longN

/-- The first runs of the tail at gap 840, the same in this machine's run and in its twin's. -/
def top : List Bool :=
  List.replicate 11 true ++ List.replicate 20 false ++ List.replicate 4 true ++ List.replicate 18 false ++
    List.replicate 8 true

/-- What lies below `top` in this machine's run: `0^28 1^4 0^2 1^4`. -/
def bottomThis : List Bool :=
  List.replicate 28 false ++ List.replicate 4 true ++ List.replicate 2 false ++ List.replicate 4 true

/-- What lies below `top` in the twin's run: `0^10 1^8`. -/
def bottomTwin : List Bool := List.replicate 10 false ++ List.replicate 8 true

/-- Equality of two words, by a loop that works on very long ones. -/
def same : List Bool → List Bool → Bool
  | [], [] => true
  | a :: v, b :: w => if a = b then same v w else false
  | _, _ => false

theorem same_eq : ∀ {v w : List Bool}, same v w = true → v = w
  | [], [], _ => rfl
  | a :: v, b :: w, h => by
    simp only [same] at h
    split at h
    · rename_i e; rw [e, same_eq h]
    · cases h
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- The tail `T` is `P` followed by the word `b`. -/
def splitAt (b T : List Bool) : Option (List Bool) :=
  let n := T.length - b.length
  if T.drop n = b then some (T.take n) else none

/-- 2^t epochs from gap 840 on the two bottoms: the same gap, and the same tail above the bottoms. -/
def lockOK (t : Nat) : Bool :=
  match fast 10000 t 840 (top ++ bottomThis), fast 10000 t 840 (top ++ bottomTwin) with
  | .ok X T, .ok X' T' => decide (X = X') && (match splitAt bottomThis T, splitAt bottomTwin T' with
    | some P, some P' => same P P'
    | _, _ => false)
  | _, _ => false

theorem splitAt_eq {b T P : List Bool} (h : splitAt b T = some P) : T = P ++ b := by
  simp only [splitAt] at h
  split at h
  · rename_i hd
    injection h with h
    rw [← h]
    exact (List.take_append_drop _ T).symm.trans (by rw [hd])
  · cases h

theorem lock_of {t : Nat} (h : lockOK t = true) : ∃ X P,
    phases 10000 (2 ^ t) 840 (top ++ bottomThis) = .ok X (P ++ bottomThis) ∧
    phases 10000 (2 ^ t) 840 (top ++ bottomTwin) = .ok X (P ++ bottomTwin) := by
  simp only [lockOK, fast_eq] at h
  split at h
  · rename_i X T X' T' h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · rename_i P P' p1 p2
      obtain rfl := same_eq h
      exact ⟨X, P, by rw [h1, splitAt_eq p1], by rw [h2, splitAt_eq p2]⟩
    · cases h
  · cases h

/-! ## What the runs mean for the two machines -/

/-- Going forward along a run does not change whether the machine halts. -/
theorem halts_forward {δ : St → Bool → Option (Bool × Dir × St)} {m : Nat} {c c' : Config}
    (h : TM.steps δ m c = some c') : TM.Halts δ c ↔ TM.Halts δ c' := by
  constructor
  · rintro ⟨n, d, hn, hd⟩
    rcases Nat.lt_or_ge n m with hlt | hge
    · have := steps_halt δ hn hd (m - n - 1)
      rw [show n + (m - n - 1 + 1) = m by omega, h] at this
      cases this
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
      obtain ⟨e, he⟩ : ∃ e, TM.steps δ k c' = some e := by
        cases hk : TM.steps δ k c' with
        | some e => exact ⟨e, rfl⟩
        | none =>
          exfalso
          have : ∀ (m : Nat) (c : Config), TM.steps δ m c = some c' → TM.steps δ (m + k) c = none := by
            intro m
            induction m with
            | zero => intro c h; cases h; rw [Nat.zero_add]; exact hk
            | succ m ih =>
              intro c h
              rw [show m + 1 + k = (m + k) + 1 by omega]
              simp only [TM.steps] at h ⊢
              cases hs : TM.step δ c with
              | none => rfl
              | some c₁ => rw [hs] at h; exact ih c₁ h
          rw [this m c h] at hn
          cases hn
      have h2 := steps_seq δ h he
      rw [hn] at h2
      cases h2
      exact ⟨k, d, he, hd⟩
  · rintro ⟨n, d, hn, hd⟩
    exact ⟨m + n, d, steps_seq δ h hn, hd⟩

theorem halts_phases_iff {f n X X' : Nat} {T T' : List Bool} (hX : 24 ≤ X) (h : phases f n X T = .ok X' T') :
    TM.Halts trans (S X T) ↔ TM.Halts trans (S X' T') := by
  have hs := phases_spec f n X T hX
  rw [h] at hs
  obtain ⟨-, m, -, hm⟩ := hs
  exact halts_forward hm

/-- The twin's first phase start with gap 24 (its state A is called D here): tail `1^4 0^7 1^4`. -/
def T₁ : List Bool := [true, true, true, true, false, false, false, false, false, false, false, true, true, true, true]

theorem twin_start : TM.steps twin 727 (blankCfg .D) = some (S 24 T₁) :=
  blank_reaches twin (n := 727)
    (c := ⟨[], false :: true :: (List.replicate 24 false ++ T₁), .A⟩) (by decide +kernel)

theorem this_840 : HaltsFromBlank ↔ TM.Halts trans (S 840 (top ++ bottomThis)) :=
  (halts_forward blank_start).trans
    (halts_phases_iff (f := 1000) (n := 10) (by omega) (by decide +kernel))

/-- The twin from blank tape, in its own start state, as a question about this machine. -/
theorem twin_840 : TM.Halts twin (blankCfg .D) ↔ TM.Halts trans (S 840 (top ++ bottomTwin)) :=
  ((halts_forward twin_start).trans (halts_iff_twin _ (by simp [S])).symm).trans
    (halts_phases_iff (f := 1000) (n := 9) (by omega) (by decide +kernel))

/-- **The two holdouts in step.**  After `2^t` more epochs both questions are about the same machine, the same gap
and the same tail, but for the last cells of the tail (36 here, 18 in the twin). -/
theorem in_step {t : Nat} (h : lockOK t = true) : ∃ X P,
    (HaltsFromBlank ↔ TM.Halts trans (S X (P ++ bottomThis))) ∧
    (TM.Halts twin (blankCfg .D) ↔ TM.Halts trans (S X (P ++ bottomTwin))) := by
  obtain ⟨X, P, h1, h2⟩ := lock_of h
  exact ⟨X, P, this_840.trans (halts_phases_iff (by omega) h1), twin_840.trans (halts_phases_iff (by omega) h2)⟩

theorem in_step_1024 : ∃ X P,
    (HaltsFromBlank ↔ TM.Halts trans (S X (P ++ bottomThis))) ∧
    (TM.Halts twin (blankCfg .D) ↔ TM.Halts trans (S X (P ++ bottomTwin))) :=
  in_step (t := 10) (by native_decide)

end H38519
