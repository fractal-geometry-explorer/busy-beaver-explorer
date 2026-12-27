import DMMap
import TM.History

/-!
# Few solid starts lead to a halt

DeepMind's map `DM.next`, with its two long rows of equal moves done at once (`turn`), from the tape `E n 0 0` with one block of `n` ones.

Take two starts `n < n'` whose runs make the same kinds of turns (`kind`, twelve kinds).  The tapes then always have the same shape, the last block
`c` is equal in both runs, and no other number is larger in the first run (`Ord`).  Some number is a constant now and then, but the one that decides
over a halt is always strictly smaller in the first run (`ord_step`).  A halt fixes it (`a = 1`, or `b = 1` with `k = 0`), so the two runs
cannot both halt.

`few`: of all `n`, fewer than `13^(R + 1)` halt within `R + 1` turns.  `runs`: from all others the machine makes at least `R` steps.
-/

set_option autoImplicit false

namespace H25239.Few

open TM TM.History DM

/-! ## Turns -/

/-- One turn: a row of moves that shorten `a` (or `k`) by 2, down to 3 (or to 0 or 1), or a single move. -/
def turn : State → Option State
  | .E false a b c => next (.E false a b c)
  | .E true a b c => if 5 ≤ a ∧ a % 2 = 1 then some (.E true 3 (b + 3 * (a - 3)) c) else next (.E true a b c)
  | .F_even d k b c => if 2 ≤ k then some (.F_even (d + k / 2) (k % 2) (b + 3 * (k / 2)) c) else next (.F_even d k b c)

theorem E_row (i : Nat) : ∀ b c, i ≠ 0 → TM.Plus trans (enc (.E true (3 + 2 * i) b c)) (enc (.E true 3 (b + 6 * i) c)) := by
  induction i with
  | zero => intro b c h; exact absurd rfl h
  | succ i ih =>
    intro b c _
    have e : next (.E true (3 + 2 * (i + 1)) b c) = some (.E true (3 + 2 * i) (b + 6) c) := by
      rw [show 3 + 2 * (i + 1) = 2 * i + 4 + 1 by omega]
      simp only [next, enterF_d1]
      simp (disch := omega) only [ite_eq_right]
      rw [show 2 * i + 4 + 1 - 2 = 3 + 2 * i by omega]
    have s := step_enc (.E true (3 + 2 * (i + 1)) b c)
    rw [e] at s
    obtain ⟨d, s, rfl⟩ := s
    by_cases z : i = 0
    · subst z; exact s
    · have h := ih (b + 6) c z
      rw [show b + 6 + 6 * i = b + 6 * (i + 1) by omega] at h
      exact s.trans h

theorem F_row (i : Nat) : ∀ d k b c, i ≠ 0 → TM.Plus trans (enc (.F_even d (k + 2 * i) b c)) (enc (.F_even (d + i) k (b + 3 * i) c)) := by
  induction i with
  | zero => intro d k b c h; exact absurd rfl h
  | succ i ih =>
    intro d k b c _
    have s := step_enc (.F_even d (k + 2 * i + 2) b c)
    have e : next (.F_even d (k + 2 * i + 2) b c) = some (.F_even (d + 1) (k + 2 * i) (b + 3) c) := by cases d <;> rfl
    rw [e] at s
    obtain ⟨d', s, rfl⟩ := s
    rw [show k + 2 * (i + 1) = k + 2 * i + 2 by omega]
    by_cases z : i = 0
    · subst z; exact s
    · have h := ih (d + 1) k (b + 3) c z
      rw [show b + 3 + 3 * i = b + 3 * (i + 1) by omega, show d + 1 + i = d + (i + 1) by omega] at h
      exact s.trans h

/-- The machine follows the turns. -/
theorem link {x y : State} (e : turn x = some y) : TM.Plus trans (enc x) (enc y) := by
  have one : ∀ {x y : State}, next x = some y → TM.Plus trans (enc x) (enc y) := by
    intro x y e
    have s := step_enc x; rw [e] at s; obtain ⟨d, s, rfl⟩ := s; exact s
  cases x with
  | E q a b c =>
    cases q with
    | false => exact one e
    | true =>
      simp only [turn] at e
      split at e
      · rename_i h
        cases e
        have r := E_row ((a - 3) / 2) b c (by omega)
        rwa [show 3 + 2 * ((a - 3) / 2) = a by omega, show b + 6 * ((a - 3) / 2) = b + 3 * (a - 3) by omega] at r
      · exact one e
  | F_even d k b c =>
    simp only [turn] at e
    split at e
    · rename_i h
      cases e
      have r := F_row (k / 2) d (k % 2) b c (by omega)
      rwa [show k % 2 + 2 * (k / 2) = k by omega] at r
    · exact one e

/-! ## Two states in order -/

/-- The same shape, with the first state below the second. -/
inductive Ord : State → State → Prop
  | E {q a a' b b' c} : (q = true ↔ a % 2 = 1) → a % 2 = a' % 2 → a < a' → b ≤ b' → Ord (.E q a b c) (.E q a' b' c)
  | three {b b' c} : b < b' → Ord (.E true 3 b c) (.E true 3 b' c)
  | k {d d' k k' b b' c} : d ≤ d' → k < k' → b ≤ b' → Ord (.F_even d k b c) (.F_even d' k' b' c)
  | b {d d' k b b' c} : k ≤ 1 → d < d' → b < b' → Ord (.F_even d k b c) (.F_even d' k b' c)

/-- The kind of a turn. -/
def kind : State → Nat
  | .E false _ _ _ => 0
  | .E true a b _ => if a = 1 then 0 else if a = 3 then 1 + b % 2 else 3
  | .F_even d k b _ =>
    if 2 ≤ k then k % 2
    else if k = 1 then (if d = 0 then 2 else if d = 1 then 3 else 4 + d % 2)
    else if b = 0 then 6 else if b % 2 = 0 then 7 else if b = 1 then 8 else if b = 3 then 9 else 10 + d % 2

theorem kind_lt (x : State) : kind x < 12 := by
  match x with
  | .E false _ _ _ => simp [kind]
  | .E true _ _ _ => simp only [kind]; repeat' split
                     all_goals omega
  | .F_even _ _ _ _ => simp only [kind]; repeat' split
                       all_goals omega

theorem ord_mk {m m' b b' : Nat} (c : Nat) (h : m < m') (e : m % 2 = m' % 2) (l : b ≤ b') : Ord (mkE m b c) (mkE m' b' c) := by
  unfold mkE; rw [e]; exact .E (by simp [e]) e h l

def Keeps (x y : State) : Prop :=
  (turn x = none → turn y = none → False) ∧ ∀ x' y', turn x = some x' → turn y = some y' → Ord x' y'

theorem keep {x y x' y' : State} (hx : turn x = some x') (hy : turn y = some y') (o : Ord x' y') : Keeps x y := by
  refine ⟨fun h => ?_, fun a b h h' => ?_⟩
  · rw [hx] at h; cases h
  · rw [hx] at h; rw [hy] at h'; cases h; cases h'; exact o

/-! ## The turns, case by case -/

theorem t_E0 (i b c : Nat) : turn (.E false (2 * i) b c) = some (.F_even 0 i b c) := by
  simp only [turn, next, enterF_d0]; rw [ite_eq_left (by omega), show 2 * i / 2 = i by omega]
theorem t_E5 {a b c : Nat} (h : 5 ≤ a) (o : a % 2 = 1) : turn (.E true a b c) = some (.E true 3 (b + 3 * (a - 3)) c) := by
  simp only [turn]; exact ite_eq_left ⟨h, o⟩
theorem t_E3 (b c : Nat) : turn (.E true 3 b c) = some (mkE (b + 3) (c + 3) 0) := rfl
theorem t_F2 {d k b c : Nat} (h : 2 ≤ k) : turn (.F_even d k b c) = some (.F_even (d + k / 2) (k % 2) (b + 3 * (k / 2)) c) := by
  simp only [turn]; exact ite_eq_left h
theorem t_F1 (d b c : Nat) : turn (.F_even (d + 2) 1 b c) = some (mkE (d + 1) (b + 4) c) := rfl
theorem t_even (d i c : Nat) : turn (.F_even d 0 (2 * i + 2) c) = some (.F_even (d + 1) (i + 1) c 0) := by
  have e : turn (.F_even d 0 (2 * i + 2) c) = enterF_c0 (d + 1) (2 * i + 1 + 1) c := by cases d <;> rfl
  rw [e]; simp only [enterF_c0]; rw [ite_eq_left (by omega), show (2 * i + 1 + 1) / 2 = i + 1 by omega]
theorem t_odd (d i c : Nat) : turn (.F_even d 0 (2 * i + 5) c) = some (mkE (d + 2) (2 * i + 1) (c + 3)) := by
  have e : turn (.F_even d 0 (2 * i + 5) c) = enterF_c0 (d + 1) (2 * i + 4 + 1) c := by cases d <;> rfl
  rw [e]; simp only [enterF_c0]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show 2 * i + 4 + 1 - 4 = 2 * i + 1 by omega]

/-- **One turn keeps the order, and not both runs halt.** -/
theorem ord_step {x y : State} (o : Ord x y) (hk : kind x = kind y) : Keeps x y := by
  cases o with
  | @E q a a' b b' c hq h l hb =>
    cases q with
    | false =>
      have : a % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one a with e | e
        · exact e
        · exact absurd (hq.2 e) (by decide)
      obtain ⟨i, rfl⟩ : ∃ i, a = 2 * i := ⟨a / 2, by omega⟩
      obtain ⟨i', rfl⟩ : ∃ i, a' = 2 * i := ⟨a' / 2, by omega⟩
      exact keep (t_E0 _ _ _) (t_E0 _ _ _) (.k (Nat.le_refl _) (by omega) hb)
    | true =>
      have := hq.1 rfl
      simp only [kind] at hk
      have g : 5 ≤ a := by
        repeat' split at hk
        all_goals omega
      exact keep (t_E5 g (by omega)) (t_E5 (by omega) (by omega)) (.three (by omega))
  | @three b b' c h =>
    have : b % 2 = b' % 2 := by simp only [kind] at hk; simpa using hk
    exact keep (t_E3 _ _) (t_E3 _ _) (ord_mk _ (by omega) (by omega) (Nat.le_refl _))
  | @k d d' k k' b b' c hd hk' hb =>
    simp only [kind] at hk
    have g : 2 ≤ k ∧ k % 2 = k' % 2 := by
      repeat' split at hk
      all_goals omega
    have e := t_F2 (d := d') (b := b') (c := c) (show 2 ≤ k' by omega)
    rw [← g.2] at e
    exact keep (t_F2 g.1) e (.b (by omega) (by omega) (by omega))
  | @b d d' k b b' c h hd hb =>
    simp only [kind] at hk
    rcases (by omega : k = 1 ∨ k = 0) with rfl | rfl
    · have g : 2 ≤ d ∧ d % 2 = d' % 2 := by
        simp only [show ¬ 2 ≤ 1 by omega, ite_false, ite_true] at hk
        repeat' split at hk
        all_goals omega
      obtain ⟨i, rfl⟩ : ∃ i, d = i + 2 := ⟨d - 2, by omega⟩
      obtain ⟨i', rfl⟩ : ∃ i, d' = i + 2 := ⟨d' - 2, by omega⟩
      exact keep (t_F1 _ _ _) (t_F1 _ _ _) (ord_mk _ (by omega) (by omega) (by omega))
    · simp only [show ¬ 2 ≤ 0 by omega, show ¬ (0 : Nat) = 1 by omega, ite_false] at hk
      have g : (b % 2 = 0 ∧ 2 ≤ b ∧ b' % 2 = 0) ∨ (b % 2 = 1 ∧ 5 ≤ b ∧ b' % 2 = 1 ∧ d % 2 = d' % 2) := by
        repeat' split at hk
        all_goals omega
      rcases g with ⟨g₁, g₂, g₃⟩ | ⟨g₁, g₂, g₃, g₄⟩
      · obtain ⟨i, rfl⟩ : ∃ i, b = 2 * i + 2 := ⟨b / 2 - 1, by omega⟩
        obtain ⟨i', rfl⟩ : ∃ i, b' = 2 * i + 2 := ⟨b' / 2 - 1, by omega⟩
        exact keep (t_even _ _ _) (t_even _ _ _) (.k (by omega) (by omega) (Nat.le_refl _))
      · obtain ⟨i, rfl⟩ : ∃ i, b = 2 * i + 5 := ⟨(b - 5) / 2, by omega⟩
        obtain ⟨i', rfl⟩ : ∃ i, b' = 2 * i + 5 := ⟨(b' - 5) / 2, by omega⟩
        exact keep (t_odd _ _ _) (t_odd _ _ _) (ord_mk _ (by omega) (by omega) (by omega))

theorem ord_irr {x : State} : ¬ Ord x x := by
  intro h; cases h <;> omega

/-! ## Few starts -/

/-- The tape with one block of `n` ones: `0^inf E> 0 1^n 0^inf` for even `n` and `0^inf E> 0 0 1^n 0^inf` for odd `n`. -/
def solid (n : Nat) : State := mkE n 0 0

/-- **Few starts halt.**  Of all `n` with the parity `p`, fewer than `13^(R + 1)` halt from `solid n` within `R + 1` turns. -/
theorem few (p R : Nat) : ∃ L : List Nat, L.length < 13 ^ (R + 1) ∧ ∀ n, n % 2 = p → Ends turn R (solid n) → n ∈ L := by
  obtain ⟨l, hl, L, a, b⟩ := count_all (turn := turn) Ord ord_irr kind_lt ord_step R (fun x => ∃ n, n % 2 = p ∧ x = solid n) (by
    rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact .inr (.inl (ord_mk _ h (by omega) (Nat.le_refl _)))
    · exact .inl (by rw [h])
    · exact .inr (.inr (ord_mk _ h (by omega) (Nat.le_refl _))))
  refine ⟨L.map fun | .E _ a _ _ => a | _ => 0, by simp only [List.length_map]; exact Nat.lt_of_le_of_lt a hl, fun n h h' => ?_⟩
  exact List.mem_map.2 ⟨_, b _ ⟨⟨n, h, rfl⟩, h'⟩, rfl⟩

/-- **All others run on.** -/
theorem runs (R n : Nat) (h : ¬ Ends turn R (solid n)) : ∃ k c, R ≤ k ∧ steps k (enc (solid n)) = some c :=
  runs_all (δ := trans) (enc := enc) (fun {x y} e => by
    obtain ⟨n, e⟩ := link e; exact ⟨n + 1, by omega, e⟩) R _ h

#print axioms few
#print axioms runs

end H25239.Few
