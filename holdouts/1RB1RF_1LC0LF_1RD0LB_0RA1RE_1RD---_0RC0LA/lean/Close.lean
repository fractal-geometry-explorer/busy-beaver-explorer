import Scan

/-!
# Only the overflows are left

`spass` (the token pass of `Scan.lean`) is defined at every pass whose old tape `y` reads as tokens after its first
cell (`J`) and whose groups are well formed (`GD`: every group `p ≥ 1`, `q ≥ 1`, and a group with `p = 1` that
cannot be passed only last).  Both hold at the start frames (`inv_startA`, `inv_startE`), and every pass keeps them
(`step_ok`):

* a reading of a token word never fails, and leaves a token word behind (`scan_ok`; `tk` is the token reading);
* the groups made by a pass (`core_GD`, the groups closed by the reading) are well formed again;
* with well-formed groups, a pass that is neither a return nor an E-turn is an overflow (`Ovf`: the carry runs through
  every group to a last group `1.q`), and the overflow writes words that read as tokens (`tk_cv0`, `tk_cv1`, `tk_z`)
  in front of the old tape.  The only thing it needs from the old tape is that it also reads as tokens from its
  first cell (`K`).

So (`never_halt_A_ovf`, `never_halt_E_ovf`) the four machines of `Link.lean` never halt if, at every overflow of
the token pass, the old tape reads as tokens from its first cell.  In 600 million passes from each start there are
14 overflows, and at each the old tape is blank or `0101`.  Kernel only (axioms propext, Classical.choice, Quot.sound).
-/

set_option linter.unusedSimpArgs false

namespace U89727

open TM

def tk : List Bool → Bool
  | true :: false :: w => tk w
  | false :: true :: false :: false :: w => tk w
  | false :: false :: true :: false :: w => tk w
  | false :: true :: false :: true :: w => tk w
  | w => w.all (· == false)

theorem tk_10 (w : List Bool) : tk (true :: false :: w) = tk w := by simp only [tk]
theorem tk_0100 (w : List Bool) : tk (false :: true :: false :: false :: w) = tk w := by simp only [tk]
theorem tk_0010 (w : List Bool) : tk (false :: false :: true :: false :: w) = tk w := by simp only [tk]
theorem tk_0101 (w : List Bool) : tk (false :: true :: false :: true :: w) = tk w := by simp only [tk]

theorem repw_cons (n : Nat) (w : List Bool) : repw (n + 1) w = w ++ repw n w := rfl

theorem tk_zeros : ∀ n, tk (List.replicate n false) = true
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | n + 4 => by
    simp only [List.replicate_succ, tk, List.all_cons, List.all_replicate]; simp

theorem tk_allfalse (w : List Bool) (h : w.all (· == false) = true) : tk w = true := by
  have : w = List.replicate w.length false := by
    apply List.eq_replicate_iff.2; refine ⟨rfl, fun b hb => ?_⟩
    have := List.all_eq_true.1 h b hb; simpa using this
  rw [this]; exact tk_zeros _

theorem tk_snoc : ∀ n (w : List Bool), w.length ≤ n → tk w = true → tk (w ++ [false]) = true := by
  intro n
  induction n with
  | zero => intro w hw _; rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)]; rfl
  | succ n ih =>
    intro w hw h
    unfold tk at h
    split at h
    · simp only [List.cons_append, tk_10]; exact ih _ (by simp at hw; omega) h
    · simp only [List.cons_append, tk_0100]; exact ih _ (by simp at hw; omega) h
    · simp only [List.cons_append, tk_0010]; exact ih _ (by simp at hw; omega) h
    · simp only [List.cons_append, tk_0101]; exact ih _ (by simp at hw; omega) h
    · apply tk_allfalse; simp only [List.all_append, h, List.all_cons, List.all_nil]; rfl

theorem tk_app_zeros (w : List Bool) (h : tk w = true) : ∀ k, tk (w ++ List.replicate k false) = true
  | 0 => by simpa using h
  | k + 1 => by
    rw [List.replicate_succ', ← List.append_assoc]
    exact tk_snoc _ _ (Nat.le_refl _) (tk_app_zeros w h k)

/-! ## Words read away -/

theorem tk_rep10 (X : List Bool) : ∀ n, tk (repw n [true, false] ++ X) = tk X
  | 0 => rfl
  | n + 1 => by rw [repw_cons, List.append_assoc]; simp only [List.cons_append, List.nil_append, tk_10]; exact tk_rep10 X n

theorem tk_rep01_even (X : List Bool) : ∀ n, tk (repw (2 * n) [false, true] ++ X) = tk X
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, repw_cons, repw_cons]
    simp only [List.append_assoc, List.cons_append, List.nil_append, tk_0101]; exact tk_rep01_even X n

theorem tk_z (X : List Bool) : ∀ k, tk (zrun k ++ X) = tk X
  | 0 => rfl
  | k + 1 => by
    show tk (repw (k + 1) Z6 ++ X) = _
    rw [repw_cons, List.append_assoc]; simp only [Z6, List.cons_append, List.nil_append, tk_0100, tk_10]
    exact tk_z X k

/-- In the middle of a token `010`, a run of `Z6` is read away. -/
theorem tk_010_z (X : List Bool) : ∀ k, tk (false :: true :: false :: (zrun k ++ X)) = tk (false :: true :: false :: X)
  | 0 => rfl
  | k + 1 => by
    show tk (false :: true :: false :: (repw (k + 1) Z6 ++ X)) = _
    rw [repw_cons, List.append_assoc]; simp only [Z6, List.cons_append, List.nil_append, tk_0100, tk_10]
    exact tk_010_z X k

theorem tk_1_01 (X : List Bool) : ∀ n, tk (true :: (repw n [false, true] ++ X)) = tk (true :: X)
  | 0 => rfl
  | n + 1 => by
    rw [repw_cons, List.append_assoc]; simp only [List.cons_append, List.nil_append, tk_10]
    exact tk_1_01 X n

theorem tk_010_01 (X : List Bool) (n : Nat) :
    tk (false :: true :: false :: (repw (n + 1) [false, true] ++ X)) = tk (true :: X) := by
  rw [repw_cons, List.append_assoc]; simp only [List.cons_append, List.nil_append, tk_0100]
  exact tk_1_01 X n

theorem tk_1_z (X : List Bool) (k : Nat) : tk (true :: (zrun (k + 1) ++ X)) = tk (false :: true :: false :: X) := by
  show tk (true :: (repw (k + 1) Z6 ++ X)) = _
  rw [repw_cons, List.append_assoc]; simp only [Z6, List.cons_append, List.nil_append, tk_10]
  exact tk_010_z X k

/-- A passing group's word is read away, from a token boundary (`cv0`) or from inside a token `010` (`cv1`). -/
def PassG (g : Grp) : Prop := 1 ≤ g.1 ∧ 2 ≤ g.2 ∧ g.2 % 3 ≠ 1

theorem cvw_split (g : Grp) (h : PassG g) :
    (g.2 % 3 = 0 ∧ ∃ k, cvw g = repw g.1 [false, true] ++ zrun (k + 1)) ∨
    (g.2 % 3 = 2 ∧ cvw g = repw g.1 [false, true] ++ ([false] ++ zrun (g.2 / 3) ++ [false, true, false])) := by
  obtain ⟨_, h2, h3⟩ := h
  unfold cvw
  by_cases h0 : g.2 % 3 = 0
  · left; refine ⟨h0, g.2 / 3 - 1, ?_⟩; rw [if_pos h0, show g.2 / 3 - 1 + 1 = g.2 / 3 by omega]
  · right; refine ⟨by omega, ?_⟩; rw [if_neg h0]; simp only [List.append_assoc]

theorem tk_cv0 (X : List Bool) (g : Grp) (h : PassG g) : tk (cvw g ++ X) = tk X := by
  obtain ⟨p, q⟩ := g
  have hp : 1 ≤ p := h.1
  obtain ⟨n, rfl | rfl⟩ : ∃ n, p = 2 * n ∨ p = 2 * n + 1 := ⟨p / 2, by omega⟩
  · rcases cvw_split _ h with ⟨_, k, he⟩ | ⟨_, he⟩ <;> rw [he, List.append_assoc, tk_rep01_even]
    · exact tk_z X _
    · rcases hq : q / 3 with _ | k
      · simp only [List.cons_append, List.nil_append, List.append_assoc]; simp [zrun, repw, tk_0010]
      · simp only [List.cons_append, List.nil_append, List.append_assoc]
        show tk (false :: (repw (k + 1) Z6 ++ _)) = _
        rw [repw_cons, List.append_assoc]; simp only [Z6, List.cons_append, List.nil_append, tk_0010]
        rw [show repw k [false, true, false, false, true, false] = zrun k from rfl, tk_010_z]; simp only [List.cons_append, List.nil_append, tk_0100, tk_10]
  · rcases cvw_split _ h with ⟨_, k, he⟩ | ⟨_, he⟩ <;>
      rw [he, show 2 * n + 1 = (2 * n) + 1 from rfl, repw_succ', List.append_assoc, List.append_assoc, tk_rep01_even]
    · show tk ([false, true] ++ (repw (k + 1) Z6 ++ X)) = _
      rw [repw_cons, List.append_assoc]; simp only [Z6, List.cons_append, List.nil_append, tk_0101, tk_0010]
      exact tk_z X k
    · simp only [List.cons_append, List.nil_append, List.append_assoc]
      rw [tk_010_z]; simp only [List.cons_append, List.nil_append, tk_0100, tk_10]

theorem tk_cv1 (X : List Bool) (g : Grp) (h : PassG g) :
    tk (false :: true :: false :: (cvw g ++ X)) = tk (false :: true :: false :: X) := by
  obtain ⟨p, q⟩ := g
  have hp : 1 ≤ p := h.1
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  rcases cvw_split _ h with ⟨_, k, he⟩ | ⟨_, he⟩ <;> rw [he, List.append_assoc, tk_010_01]
  · exact tk_1_z X k
  · simp only [List.cons_append, List.nil_append, List.append_assoc, tk_10]
    rw [tk_z]

/-! ## The old tape after a reading -/

/-- The old tape `y` reads as tokens after its first cell, which is `0`. -/
def J (y : List Bool) : Prop := ∃ w, pad y = false :: w ∧ tk w = true

theorem rot01 (Y : List Bool) : ∀ p, repw p [false, true] ++ false :: Y = false :: (repw p [true, false] ++ Y)
  | 0 => rfl
  | p + 1 => by
    rw [repw_cons, List.append_assoc, List.cons_append, List.cons_append, List.nil_append, rot01 Y p]; rfl

theorem J_tok (p : Nat) (w : List Bool) (h : tk w = true) : J (repw p [false, true] ++ false :: w) := by
  refine ⟨repw p [true, false] ++ (w ++ [false, false, false, false]), ?_, ?_⟩
  · simp only [pad, List.append_assoc, List.cons_append]; rw [rot01]
  · rw [tk_rep10]; exact tk_app_zeros w h 4

theorem J_cons (w : List Bool) (h : tk w = true) : J (false :: w) := ⟨_, rfl, tk_app_zeros w h 4⟩

theorem J_end (p : Nat) : J (repw p [false, true]) := by
  refine ⟨repw p [true, false] ++ [false, false, false], ?_, ?_⟩
  · simp only [pad]; rw [rot01]
  · rw [tk_rep10]; rfl

theorem J_nil : J [] := ⟨_, rfl, rfl⟩

/-! ## Groups -/

/-- A group of the counter: `p ≥ 1`, `q ≥ 1`. -/
def W (g : Grp) : Prop := 1 ≤ g.1 ∧ 1 ≤ g.2
/-- A group that may stand before others: also passing when `p = 1`. -/
def S (g : Grp) : Prop := W g ∧ (g.1 = 1 → PassG g)
/-- Group lists: every group `W`, every group but the last `S`. -/
def GD (l : List Grp) : Prop := (∀ g ∈ l.dropLast, S g) ∧ ∀ g ∈ l, W g

theorem S_of (g : Grp) (h1 : 2 ≤ g.1) (h2 : 1 ≤ g.2) : S g := ⟨⟨by omega, h2⟩, fun h => by omega⟩

theorem GD_append (l₁ l₂ : List Grp) (h₁ : ∀ g ∈ l₁, S g) (h₂ : GD l₂) : GD (l₁ ++ l₂) := by
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · rw [List.dropLast_append] at hg
    split at hg
    · exact h₁ g (List.dropLast_subset _ hg)
    · rcases List.mem_append.1 hg with h | h
      · exact h₁ g h
      · exact h₂.1 g h
  · rcases List.mem_append.1 hg with h | h
    · exact (h₁ g h).1
    · exact h₂.2 g h

theorem GD_suffix (l₁ l₂ : List Grp) (h : GD (l₁ ++ l₂)) : GD l₂ := by
  refine ⟨fun g hg => ?_, fun g hg => h.2 g (List.mem_append_right _ hg)⟩
  apply h.1
  have hne : l₂ ≠ [] := by rintro rfl; simp at hg
  rw [List.dropLast_append_of_ne_nil hne]; exact List.mem_append_right _ hg

theorem GD_head (g : Grp) (r : List Grp) (hr : r ≠ []) (h : GD (g :: r)) : S g := by
  apply h.1; rw [List.dropLast_cons_of_ne_nil hr]; exact List.mem_cons_self

theorem Rs_S (g : Grp) (hg : 1 ≤ g.1) : ∀ x ∈ Rs g, S x := by
  intro x hx
  unfold Rs at hx
  split at hx <;> rcases List.mem_append.1 hx with h | h <;>
    first
    | (obtain ⟨_, rfl⟩ := List.mem_replicate.1 h; exact S_of _ (by decide) (by decide))
    | (simp only [List.mem_singleton] at h; subst h; exact S_of _ (Nat.le_refl _) (by dsimp only; omega))

theorem MRs_S (g : Grp) (P : Nat) (hP : 2 ≤ P) : ∀ x ∈ MRs g P, S x := by
  intro x hx
  unfold MRs at hx
  split at hx <;> rcases List.mem_append.1 hx with h | h <;>
    first
    | (obtain ⟨_, rfl⟩ := List.mem_replicate.1 h; exact S_of _ (by decide) (by decide))
    | (simp only [List.mem_singleton] at h; subst h; exact S_of _ hP (by simp))

theorem MRs_GD (g : Grp) : GD (MRs g 1) := by
  unfold MRs
  split
  · refine GD_append _ _ (fun x hx => ?_) ⟨by simp, by simp [W]⟩
    obtain ⟨_, rfl⟩ := List.mem_replicate.1 hx; exact S_of _ (by decide) (by decide)
  · refine GD_append _ _ (fun x hx => ?_) ⟨by simp, by simp [W]⟩
    obtain ⟨_, rfl⟩ := List.mem_replicate.1 hx; exact S_of _ (by decide) (by decide)

theorem pass_of_takeWhile {gs : List Grp} {g : Grp} (h : g ∈ gs.takeWhile isPass) : 1 ≤ g.1 := by
  have := mem_takeWhile h
  simp only [isPass, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1

theorem isPass_PassG {g : Grp} (h : isPass g = true) : PassG g := by
  simp only [isPass, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩

theorem turn_cases (rest : List Grp) (o) (h : turn rest = some o) :
    (rest = [] ∧ o = .inr (1, [])) ∨
    (∃ p r, 2 ≤ p ∧ rest = (p, 1) :: r ∧ o = .inr (p + 1, r)) ∨
    (∃ p q r, 2 ≤ p ∧ 4 ≤ q ∧ rest = (p, q) :: r ∧
      o = .inl (List.replicate ((q - 4) / 3) (2, 1) ++ [(p + 1, 3)] ++ r)) := by
  match rest, h with
  | [], h => simp only [turn, Option.some.injEq] at h; exact Or.inl ⟨rfl, h.symm⟩
  | (p, q) :: r, h =>
    simp only [turn] at h
    split at h
    · simp only [Option.some.injEq] at h; rename_i hc
      exact Or.inr (Or.inl ⟨p, r, hc.1, by rw [hc.2], h.symm⟩)
    · split at h
      · simp only [Option.some.injEq] at h; rename_i _ hc
        exact Or.inr (Or.inr ⟨p, q, r, hc.1, hc.2.1, rfl, h.symm⟩)
      · cases h

theorem core_GD (gs out : List Grp) (hg : GD gs) (h : core gs = some out) : GD out := by
  have hsplit : gs.takeWhile isPass ++ gs.dropWhile isPass = gs := List.takeWhile_append_dropWhile
  have hrest : GD (gs.dropWhile isPass) := GD_suffix _ _ (by rw [hsplit]; exact hg)
  have hpre : ∀ x ∈ (gs.takeWhile isPass).flatMap Rs, S x := by
    intro x hx; obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx; exact Rs_S a (pass_of_takeWhile ha) x hx
  simp only [core] at h
  split at h
  · cases h
  · rename_i out' ht
    simp only [Option.some.injEq] at h; subst h
    refine GD_append _ _ hpre ?_
    rcases turn_cases _ _ ht with ⟨_, h⟩ | ⟨_, _, _, _, h⟩ | ⟨p, q, r, hp, hq, hr, h⟩
    · cases h
    · cases h
    · simp only [Sum.inl.injEq] at h; subst h
      rw [hr] at hrest
      rw [List.append_assoc]
      refine GD_append _ _ ?_ (GD_append _ _ ?_ (GD_suffix [(p, q)] r hrest))
      · intro x hx; obtain ⟨_, rfl⟩ := List.mem_replicate.1 hx; exact S_of _ (by decide) (by decide)
      · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact S_of _ (by dsimp only; omega) (by dsimp only; omega)
  · rename_i P r ht
    split at h
    · cases h
    · rename_i a g hs
      simp only [Option.some.injEq] at h; subst h
      rw [List.append_assoc]
      have hl := splitLast_eq _ _ _ hs
      have ha : ∀ x ∈ a.flatMap Rs, S x := fun x hx => hpre x (by
        obtain ⟨b, hb, hx⟩ := List.mem_flatMap.1 hx
        exact List.mem_flatMap.2 ⟨b, by rw [hl]; exact List.mem_append_left _ hb, hx⟩)
      refine GD_append _ _ ha ?_
      rcases turn_cases _ _ ht with ⟨h0, h⟩ | ⟨p, r', hp, hr, h⟩ | ⟨_, _, _, _, _, _, h⟩
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rw [List.append_nil]; exact MRs_GD g
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rw [hr] at hrest
        exact GD_append _ _ (MRs_S g _ (by omega)) (GD_suffix [(p, 1)] _ hrest)
      · cases h

/-! ## A reading of a token word never fails -/

def AccOK (p0 : Nat) (acc : List Grp) : Prop :=
  (∀ g ∈ acc.dropLast, S g) ∧ (∀ g ∈ acc, W g) ∧ (2 ≤ p0 → ∀ g ∈ acc, S g)

theorem push_ok {p0 p q : Nat} {acc : List Grp} (ha : AccOK p0 acc) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hne : acc ≠ [] → 2 ≤ p) (h0 : 2 ≤ p0 → 2 ≤ p) : AccOK p0 ((p, q) :: acc) := by
  refine ⟨fun g hg => ?_, fun g hg => ?_, fun h2 g hg => ?_⟩
  · cases acc with
    | nil => simp at hg
    | cons a l =>
      rw [List.dropLast_cons_of_ne_nil (by simp)] at hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact S_of _ (hne (by simp)) hq
      · exact ha.1 g hg
  · rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨hp, hq⟩
    · exact ha.2.1 g hg
  · rcases List.mem_cons.1 hg with rfl | hg
    · exact S_of _ (h0 h2) hq
    · exact ha.2.2 h2 g hg

theorem scan_zeros (p q : Nat) (acc : List Grp) : ∀ k, scan p q acc (List.replicate k false) =
    some (if q = 0 then (acc, repw p [false, true]) else ((p, q) :: acc, []))
  | 0 => by simp [scan]
  | 1 => by simp [scan]
  | 2 => by simp [scan]
  | 3 => by simp [scan]
  | k + 4 => by simp [scan, List.replicate_succ]

theorem scan_ok : ∀ n (w : List Bool), w.length ≤ n → tk w = true →
    ∀ p0 p q acc, 1 ≤ p → (acc ≠ [] → 2 ≤ p) → (2 ≤ p0 → 2 ≤ p) → AccOK p0 acc →
    ∃ r, scan p q acc w = some r ∧ AccOK p0 r.1 ∧ J r.2 := by
  intro n
  induction n with
  | zero =>
    intro w hw _ p0 p q acc _ _ _ ha
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)]
    refine ⟨_, scan_zeros p q acc 0, ?_⟩
    split
    · exact ⟨ha, J_end p⟩
    · exact ⟨push_ok ha (by omega) (by omega) (by assumption) (by assumption), J_nil⟩
  | succ n ih =>
    intro w hw h p0 p q acc hp hne h0 ha
    unfold tk at h
    split at h
    · rename_i w'
      simp only [scan]
      exact ih w' (by simp at hw; omega) h p0 p (q + 1) acc hp hne h0 ha
    · rename_i w'
      simp only [scan]
      split
      · exact ih w' (by simp at hw; omega) h p0 (p + 2) 0 acc (by omega) (fun h' => by have := hne h'; omega)
          (fun h' => by have := h0 h'; omega) ha
      · exact ih w' (by simp at hw; omega) h p0 2 0 _ (by omega) (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
          (push_ok ha hp (by omega) hne h0)
    · rename_i w'
      simp only [scan]
      split
      · exact ih w' (by simp at hw; omega) h p0 (p + 2) 0 acc (by omega) (fun h' => by have := hne h'; omega)
          (fun h' => by have := h0 h'; omega) ha
      · split
        · exact ih w' (by simp at hw; omega) h p0 (p + 3) 0 acc (by omega) (fun h' => by have := hne h'; omega)
            (fun h' => by have := h0 h'; omega) ha
        · exact ih w' (by simp at hw; omega) h p0 3 0 _ (by omega) (fun _ => by omega) (fun _ => by omega)
            (push_ok ha hp (by omega) hne h0)
    · rename_i w'
      simp only [scan]
      refine ⟨_, rfl, ?_⟩
      split
      · exact ⟨ha, J_tok p w' h⟩
      · exact ⟨push_ok ha hp (by omega) hne h0, J_cons w' h⟩
    · have hw' : w = List.replicate w.length false := by
        apply List.eq_replicate_iff.2; refine ⟨rfl, fun b hb => ?_⟩
        have := List.all_eq_true.1 h b hb; simpa using this
      rw [hw']
      refine ⟨_, scan_zeros p q acc _, ?_⟩
      split
      · exact ⟨ha, J_end p⟩
      · exact ⟨push_ok ha hp (by omega) hne h0, J_nil⟩

/-! ## One pass -/

theorem tk_cvl0 (X : List Bool) : ∀ l : List Grp, (∀ g ∈ l, PassG g) → tk ((l.map cvw).flatten ++ X) = tk X
  | [], _ => rfl
  | g :: l, h => by
    rw [List.map_cons, List.flatten_cons, List.append_assoc, tk_cv0 _ g (h g List.mem_cons_self)]
    exact tk_cvl0 X l (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem tk_cvl1 (X : List Bool) : ∀ l : List Grp, (∀ g ∈ l, PassG g) →
    tk (false :: true :: false :: ((l.map cvw).flatten ++ X)) = tk (false :: true :: false :: X)
  | [], _ => rfl
  | g :: l, h => by
    rw [List.map_cons, List.flatten_cons, List.append_assoc, tk_cv1 _ g (h g List.mem_cons_self)]
    exact tk_cvl1 X l (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem pre_pass (gs : List Grp) : ∀ g ∈ (gs.takeWhile isPass).reverse, PassG g :=
  fun g hg => isPass_PassG (mem_takeWhile (List.mem_reverse.1 hg))

/-- The invariant: well-formed groups, and the old tape reads as tokens after its first cell. -/
def TInv (f : XF) : Prop := GD f.gs ∧ J f.y

/-- An overflow: the carry runs through all groups to a last group `1.q`. -/
def Ovf (f : XF) : Prop := ∃ q, f.gs.dropWhile isPass = [(1, q)]

/-- The old tape reads as tokens from its first cell. -/
def K (y : List Bool) : Prop := tk (pad y) = true

theorem dropWhile_head {l r : List Grp} {g : Grp} (h : l.dropWhile isPass = g :: r) : isPass g = false := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.dropWhile_cons] at h
    split at h
    · exact ih h
    · rename_i ha; simp only [List.cons.injEq] at h; rw [← h.1]; simpa using ha

theorem splitLast_some' (g : Grp) : ∀ l, ∃ x, splitLast (g :: l) = some x
  | [] => ⟨_, rfl⟩
  | h :: l => by obtain ⟨x, hx⟩ := splitLast_some' h l; exact ⟨_, by simp only [splitLast, hx]; rfl⟩

theorem core_none_inr {gs : List Grp} {P : Nat} {r : List Grp} (hc : core gs = none)
    (ht : turn (gs.dropWhile isPass) = some (.inr (P, r))) : gs.takeWhile isPass = [] := by
  simp only [core, ht] at hc
  split at hc
  · rename_i hs
    cases h : gs.takeWhile isPass with
    | nil => rfl
    | cons g l => rw [h] at hs; obtain ⟨x, hx⟩ := splitLast_some' g l; rw [hx] at hs; cases hs
  · cases hc

theorem step_ok (f : XF) (hi : TInv f) (hk : Ovf f → K f.y) : ∃ f', spass f = some f' ∧ TInv f' := by
  obtain ⟨gs, y⟩ := f
  obtain ⟨hg, w, hpad, hw⟩ := hi
  simp only at hk hpad
  have hsplit : gs.takeWhile isPass ++ gs.dropWhile isPass = gs := List.takeWhile_append_dropWhile
  have hrest : GD (gs.dropWhile isPass) := GD_suffix _ _ (by rw [hsplit]; exact hg)
  unfold spass
  cases hc : core gs with
  | some out =>
    simp only
    unfold scanC; rw [hpad]; simp only
    obtain ⟨r, hr, hacc, hJ⟩ := scan_ok _ w (Nat.le_refl _) hw 2 2 0 [] (by decide) (by simp) (fun _ => Nat.le_refl _)
      ⟨by simp, by simp, by simp⟩
    rw [hr]
    exact ⟨_, rfl, GD_append _ _ (hacc.2.2 (Nat.le_refl _)) (core_GD gs out hg hc), hJ⟩
  | none =>
    simp only
    split
    · rename_i P r hpre ht
      have hP : 1 ≤ P ∧ (r ≠ [] → 2 ≤ P) ∧ GD r := by
        rcases turn_cases _ _ ht with ⟨h0, h⟩ | ⟨p, r', hp, hr, h⟩ | ⟨_, _, _, _, _, _, h⟩
        · simp only [Sum.inr.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨Nat.le_refl _, fun h => absurd rfl h, by simp [GD]⟩
        · simp only [Sum.inr.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          rw [hr] at hrest
          exact ⟨by omega, fun _ => by omega, GD_suffix [(p, 1)] _ hrest⟩
        · cases h
      unfold scanE; rw [if_pos hP.1, hpad]; simp only
      obtain ⟨x, hx, hacc, hJ⟩ := scan_ok _ w (Nat.le_refl _) hw P P 2 [] hP.1 (by simp) id ⟨by simp, by simp, by simp⟩
      rw [hx]
      refine ⟨_, rfl, ?_, hJ⟩
      by_cases hr : r = []
      · subst hr; show GD (x.1 ++ []); rw [List.append_nil]; exact ⟨hacc.1, hacc.2.1⟩
      · exact GD_append _ _ (hacc.2.2 (hP.2.1 hr)) hP.2.2
    · rename_i hnot
      -- the turn is undefined, and the last group is `1.q`
      have ht : turn (gs.dropWhile isPass) = none := by
        cases ht : turn (gs.dropWhile isPass) with
        | none => rfl
        | some o =>
          rcases o with out | ⟨P, r⟩
          · simp only [core, ht] at hc; cases hc
          · exact absurd ht (by have := core_none_inr hc ht; exact hnot P r this)
      obtain ⟨q, hq, hq3⟩ : ∃ q, gs.dropWhile isPass = [(1, q)] ∧ (q = 1 ∨ (4 ≤ q ∧ q % 3 = 1)) := by
        cases hr : gs.dropWhile isPass with
        | nil => rw [hr] at ht; simp [turn] at ht
        | cons g r =>
          obtain ⟨p, q⟩ := g
          have hnp := dropWhile_head hr
          rw [hr] at ht hrest
          have hW := hrest.2 (p, q) List.mem_cons_self
          simp only [W] at hW
          simp only [turn] at ht
          simp only [isPass, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnp
          have hp1 : p = 1 := by
            refine Classical.byContradiction (fun hp => ?_)
            split at ht
            · cases ht
            · split at ht
              · cases ht
              · rename_i h1 h2; omega
          subst hp1
          have hr0 : r = [] := by
            refine Classical.byContradiction (fun hne => ?_)
            have hS := GD_head _ _ hne hrest
            have := hS.2 rfl
            simp only [PassG] at this
            omega
          subst hr0
          exact ⟨q, rfl, by omega⟩
      have hK : K y := hk ⟨q, hq⟩
      simp only [K] at hK
      unfold xpass; rw [hc]; simp only; rw [ht, hq]; simp only
      unfold overflowX
      rcases hq3 with rfl | ⟨hq4, hq3⟩
      · simp only [if_true]
        refine ⟨_, rfl, by simp [GD],
          ⟨[false, true, false, true] ++ (cvList (gs.takeWhile isPass) ++ (y ++ [false, false, false, false])),
            by simp [pad], ?_⟩⟩
        simp only [List.cons_append, List.nil_append, tk_0101]
        rw [cvList, tk_cvl0 _ _ (pre_pass gs)]; exact hK
      · rw [if_neg (by omega), if_pos ⟨hq4, hq3⟩]
        refine ⟨_, rfl, ⟨by simp, by simp [W]⟩,
          ⟨[true, false, false, true, false] ++ (zrun ((q - 4) / 3) ++ (cvList (gs.takeWhile isPass) ++
            (y ++ [false, false, false, false]))), ?_, ?_⟩⟩
        · simp only [pad, List.append_assoc]
          show repw ((q - 4) / 3 + 1) Z6 ++ _ = _
          rw [repw_cons]; rfl
        · simp only [List.cons_append, List.nil_append, tk_10]
          rw [tk_010_z, cvList, tk_cvl1 _ _ (pre_pass gs)]
          rw [show y ++ [false, false, false, false] = pad y from rfl, hpad, tk_0100]; exact hw

/-! ## The theorem -/

theorem all_defined : ∀ (j : Nat) (f0 : XF), TInv f0 → (∀ j' f, sIter j' f0 = some f → Ovf f → K f.y) →
    (sIter j f0).isSome
  | 0, _, _, _ => rfl
  | j + 1, f0, hi, hov => by
    obtain ⟨f1, h1, hi1⟩ := step_ok f0 hi (hov 0 f0 rfl)
    simp only [sIter, h1, Option.bind_some]
    exact all_defined j f1 hi1 (fun j' f h => hov (j' + 1) f (by simp only [sIter, h1, Option.bind_some]; exact h))

theorem inv_startA : TInv Start.startA := by
  refine ⟨⟨fun g hg => ?_, fun g hg => ?_⟩, ⟨_, rfl, rfl⟩⟩ <;> simp [Start.startA] at hg <;>
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [S, W, PassG]
theorem inv_startE : TInv Start.startE := by
  refine ⟨⟨fun g hg => ?_, fun g hg => ?_⟩, ⟨_, rfl, rfl⟩⟩ <;> simp [Start.startE] at hg <;>
    rcases hg with rfl | rfl | rfl <;> simp [S, W, PassG]

/-- **Neither machine with start A halts if, at every overflow of the token pass, the old tape reads as tokens from
its first cell.** -/
theorem never_halt_A_ovf (hov : ∀ j f, sIter j Start.startA = some f → Ovf f → K f.y) :
    ¬ H89727.HaltsFromBlank ∧ ¬ Halts Link.H71717 (blankCfg .A) :=
  never_halt_A' (fun j => all_defined j _ inv_startA hov)

/-- **The same for the two machines with start E.** -/
theorem never_halt_E_ovf (hov : ∀ j f, sIter j Start.startE = some f → Ovf f → K f.y) :
    ¬ Halts Link.H87823 (blankCfg .A) ∧ ¬ Halts Link.H149064 (blankCfg .A) :=
  never_halt_E' (fun j => all_defined j _ inv_startE hov)

end U89727
