import Rebuild

/-!
# 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---: what has to happen before a halt

`halt` needs an empty counter with a separator 1 on both sides.  Only one kind of visit can make such a counter: a
rebuild at an empty counter whose left neighbour is exactly 1 and still has a separator 1 on its left.  So a run that
starts without such a counter and never shows the *trigger*

    ... 1 (10)^1 0 (10)^0 0 ...        in pairs, nearest first: (0, 0), (0, 1), (1, d)

never halts (`no_halt_of_no_trigger`).  The converse is false: a trigger need not lead to a halt.  Written by hand.
-/

namespace H16609

open TM

/-- No empty counter has a separator 1 on both sides. -/
def Clean : List (Bool × Nat) → Prop
  | [] => True
  | p :: r => (p = (true, 0) → ∀ d r', r ≠ (true, d) :: r') ∧ Clean r

/-- The trigger does not occur. -/
def NoTrig : List (Bool × Nat) → Prop
  | [] => True
  | p :: r => (p = (false, 0) → ∀ d r', r ≠ (false, 1) :: (true, d) :: r') ∧ NoTrig r

theorem clean_false {c : Nat} {r : List (Bool × Nat)} (h : Clean r) : Clean ((false, c) :: r) :=
  ⟨fun e => by simp at e, h⟩

theorem clean_pos {s : Bool} {c : Nat} {r : List (Bool × Nat)} (hc : 1 ≤ c) (h : Clean r) : Clean ((s, c) :: r) :=
  ⟨fun e => by simp at e; omega, h⟩

theorem clean_falses : ∀ (l : List Nat) {r : List (Bool × Nat)}, Clean r → Clean (l.map (fun p => (false, p)) ++ r)
  | [], _, h => h
  | _ :: l, _, h => clean_false (clean_falses l h)

theorem clean_back (bl : List Nat) {r : List (Bool × Nat)} (h : Clean r) : Clean (back bl ++ r) :=
  clean_falses bl.reverse h

theorem clean_ones : ∀ (l : List Nat) {r : List (Bool × Nat)}, (∀ p ∈ l, 1 ≤ p) → Clean r →
    Clean (l.map (fun b => (true, b)) ++ r)
  | [], _, _, h => h
  | p :: l, _, hl, h => clean_pos (hl p (by simp)) (clean_ones l (fun q hq => hl q (by simp [hq])) h)

/-- An outcome that is a clean list. -/
def OK : Out → Prop
  | .go _ ps => Clean ps
  | .halt => False
  | .stuck => True

theorem rebuild_clean (k : Nat) (bl : List Nat) (w : Nat) {left : List (Bool × Nat)} (hbl : ∀ p ∈ bl.drop 1, 1 ≤ p)
    (h : Clean left) : OK (rebuild k bl w left) := by
  cases bl with
  | nil => exact clean_false h
  | cons v bl =>
    refine clean_false (clean_ones _ ?_ (clean_pos (by omega) h))
    intro p hp
    exact hbl p (by simpa using hp)

theorem lose_clean (k : Nat) (bl : List Nat) (c : Nat) {rest : List (Bool × Nat)} (h : Clean rest) :
    OK (lose k bl c rest) := by
  unfold lose
  cases bl with
  | nil => exact clean_false h
  | cons v bl =>
    by_cases hv : v = 0
    · simp only [hv, ↓reduceIte]; trivial
    · simp only [hv, ↓reduceIte]; exact clean_back bl (clean_false (clean_false h))

theorem lower_clean (k : Nat) (bl : List Nat) (c : Nat) (rest : List (Bool × Nat)) (hbl : ∀ p ∈ bl.drop 1, 1 ≤ p)
    (h : Clean rest) (ht : NoTrig ((false, c) :: rest)) : OK (lower k bl c rest) := by
  unfold lower
  split
  · exact clean_back bl (clean_false h)
  · rename_i x r
    refine rebuild_clean k bl 0 hbl ⟨fun e d r' e2 => ?_, h.2⟩
    have hx : x = 0 := by simpa using e
    subst hx
    exact ht.1 rfl d r' (by rw [e2])
  · exact rebuild_clean k bl _ hbl h.2.2
  · trivial

theorem carry_clean : ∀ (ps : List (Bool × Nat)) (k : Nat) (bl : List Nat), (∀ p ∈ bl.drop 1, 1 ≤ p) → Clean ps →
    NoTrig ps → OK (carry k bl ps)
  | [], k, bl, hbl, _, _ => by
    unfold carry
    by_cases hv : bl.headD k % 2 = 1
    · rw [ite_eq_left hv]
      refine rebuild_clean k (0 :: bl) 0 ?_ trivial
      intro p hp
      cases bl with
      | nil => simp at hp
      | cons v bl' =>
        simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons] at hp
        rcases hp with rfl | hp
        · simp [List.headD] at hv; omega
        · exact hbl p (by simpa using hp)
    · rw [ite_eq_right hv]; exact rebuild_clean k bl 0 hbl trivial
  | (false, c) :: rest, k, bl, hbl, h, ht => by
    unfold carry
    by_cases hv : bl.headD k % 2 = 1
    · rw [ite_eq_left hv]
      refine carry_clean rest k (c :: bl) ?_ h.2 ht.2
      intro p hp
      cases bl with
      | nil => simp at hp
      | cons v bl' =>
        simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons] at hp
        rcases hp with rfl | hp
        · simp [List.headD] at hv; omega
        · exact hbl p (by simpa using hp)
    · rw [ite_eq_right hv]; exact lower_clean k bl c rest hbl h.2 ht
  | (true, c + 1) :: rest, k, bl, _, h, _ => by
    unfold carry
    by_cases hv : bl.headD k % 2 = 1
    · rw [ite_eq_left hv]; exact clean_back bl (clean_false h.2)
    · rw [ite_eq_right hv]; exact lose_clean k bl (c + 1) h.2
  | [(true, 0)], k, bl, hbl, _, _ => by
    unfold carry
    by_cases hv : bl.headD k % 2 = 1
    · rw [ite_eq_left hv]; exact rebuild_clean _ _ 0 (by rw [drop_join]; exact hbl) trivial
    · rw [ite_eq_right hv]; exact lose_clean k bl 0 trivial
  | (true, 0) :: (false, d) :: r, k, bl, hbl, h, ht => by
    unfold carry
    by_cases hv : bl.headD k % 2 = 1
    · rw [ite_eq_left hv]; exact carry_clean r _ _ (by rw [drop_join]; exact hbl) h.2.2 ht.2.2
    · rw [ite_eq_right hv]; exact lose_clean k bl 0 h.2
  | (true, 0) :: (true, d) :: r, _, _, _, h, _ => absurd rfl (h.1 rfl d r)

/-- `red` keeps a clean list clean; it puts a separator 1 behind an unchanged empty counter only if one was there. -/
theorem red_clean : ∀ (ps : List (Bool × Nat)) (c : Nat), Clean ps →
    Clean (red c ps).2 ∧ ((red c ps).1 = 0 → ∀ d r, (red c ps).2 = (true, d) :: r → ∃ d' r', ps = (true, d') :: r')
  | [], _, _ => ⟨trivial, fun _ d r e => by cases e⟩
  | (s, d) :: ps, c, h => by
    obtain ⟨h1, h2⟩ := red_clean ps d h.2
    have h0 := (red_spec ps d).1
    unfold red
    generalize red d ps = q at h0 h1 h2
    obtain ⟨d', ps'⟩ := q
    simp only at h0 h1 h2
    cases s with
    | true =>
      refine ⟨⟨fun e a r e2 => ?_, h1⟩, fun _ _ _ _ => ⟨d, ps, rfl⟩⟩
      have hd' : d' = 0 := by simpa using e
      obtain ⟨a', r', e3⟩ := h2 hd' a r e2
      exact h.1 (by rw [show d = 0 by omega]) a' r' e3
    | false =>
      cases d' with
      | succ d' => exact ⟨clean_false h1, fun _ a r e => by simp at e⟩
      | zero =>
        cases ps' with
        | nil => exact ⟨trivial, fun _ a r e => by cases e⟩
        | cons p r =>
          obtain ⟨t, a⟩ := p
          cases t with
          | false => exact ⟨clean_false h1, fun _ a r e => by simp at e⟩
          | true => exact ⟨h1.2, fun e => by simp at e⟩

/-- **Without the trigger, a visit from a clean list does not halt and gives a clean list.** -/
theorem visit_clean (k : Nat) (ps : List (Bool × Nat)) (h : Clean ps) (ht : NoTrig ps) : OK (visit k ps) := by
  have hc := carry_clean ps k [] (by simp) h ht
  unfold visit
  cases e : carry k [] ps with
  | go k' ps' => rw [e] at hc; exact (red_clean ps' k' hc).1
  | halt => rw [e] at hc; exact hc
  | stuck => trivial

/-- **A run that starts clean and never shows the trigger never halts.** -/
theorem no_halt_of_no_trigger (k : Nat) (ps : List (Bool × Nat)) (hk : 1 ≤ k) (hn : NF ps) (hc : Clean ps)
    (ht : ∀ n k' ps', orbit n (.go k ps) = .go k' ps' → NoTrig ps') : ¬ TM.Halts trans (V k ps) := by
  rw [halts_iff k ps hk hn]
  rintro ⟨n, h⟩
  have key : ∀ (n k : Nat) (ps : List (Bool × Nat)), Clean ps → 1 ≤ k → NF ps →
      (∀ n k' ps', orbit n (.go k ps) = .go k' ps' → NoTrig ps') → orbit n (.go k ps) ≠ .halt := by
    intro n
    induction n with
    | zero => intro k ps _ _ _ _ h; simp [orbit] at h
    | succ n ih =>
      intro k ps hc hk hn ht h
      have h1 := visit_clean k ps hc (ht 0 k ps rfl)
      have h2 := visit_ok k hk ps hn
      have h' : orbit n (visit k ps) = .halt := h
      cases e : visit k ps with
      | go k1 ps1 =>
        rw [e] at h1 h2 h'
        refine ih k1 ps1 h1 h2.1 h2.2.1 (fun m k' ps' e' => ht (m + 1) k' ps' ?_) h'
        show orbit m (visit k ps) = _
        rw [e]; exact e'
      | halt => rw [e] at h1; exact h1
      | stuck => rw [e] at h2; exact h2
  exact key n k ps hc hk hn ht h

end H16609
