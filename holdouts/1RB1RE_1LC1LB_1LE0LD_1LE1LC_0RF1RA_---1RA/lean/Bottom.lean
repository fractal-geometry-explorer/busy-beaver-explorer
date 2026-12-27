import Visit

/-!
# 1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA: a halt needs the whole stack used up

The visit map copies everything after the run that follows the first odd run.  So the last run, a 1 from the start, stays
as it is until a visit at which every run except the last two is even, and `halt_needs` says that such a visit comes before
any halt.
-/

namespace H175628

open TM

/-- The cascade copies the end of the list. -/
theorem cascC_keep (e : List Nat) : ∀ (hs a : List Nat), (∀ h ∈ hs, 1 ≤ h) → lastGe hs → (hs = [] → 5 ≤ a.length) →
    2 ≤ a.length → ∃ b, cascC hs (a ++ e) = b ++ e
  | [], a, _, _, h5, _ => ⟨6 :: 4 :: a.drop 5, by
      show 6 :: 4 :: (a ++ e).drop 5 = _
      rw [List.drop_append_of_le_length (h5 rfl)]; rfl⟩
  | [c], a, _, _, _, h2 => ⟨(2 * c + 3 + (a ++ e).getD 1 1) :: a.drop 2, by
      show _ :: (a ++ e).drop 2 = _
      rw [List.drop_append_of_le_length h2]; rfl⟩
  | c :: t :: hs, a, hp, hok, _, h2 => by
    have ht : 1 ≤ t := hp t (by simp)
    show ∃ b, cascC hs (List.replicate t 1 ++ (2 * c + 4 + (a ++ e).getD 1 1) :: (a ++ e).drop 2) = b ++ e
    rw [List.drop_append_of_le_length h2, ← List.cons_append, ← List.append_assoc]
    refine cascC_keep e hs _ (fun h hh => hp h (by simp [hh])) (lastGe_tail _ _ (lastGe_tail _ _ hok)) ?_ ?_
    · intro e0; subst e0
      have h7 : 7 ≤ t := hok
      simp; omega
    · simp; omega

theorem cascB_keep (e : List Nat) (hs : List Nat) (w : Nat) (hp : ∀ h ∈ hs, 1 ≤ h) (hok : lastGe hs) :
    ∃ b, cascB hs (w :: e) = b ++ e := by
  cases hs with
  | nil => exact ⟨[w], rfl⟩
  | cons t hs =>
    have ht : 1 ≤ t := hp t (by simp)
    show ∃ b, cascC hs (List.replicate t 1 ++ (w + 1) :: e) = b ++ e
    rw [show List.replicate t 1 ++ (w + 1) :: e = (List.replicate t 1 ++ [w + 1]) ++ e by simp]
    refine cascC_keep e hs _ (fun h hh => hp h (by simp [hh])) (lastGe_tail _ _ hok) ?_ ?_
    · intro e0; subst e0
      have h7 : 7 ≤ t := hok
      simp; omega
    · simp; omega

/-- Every run except the last two is even. -/
def Used (l : List Nat) : Prop := ∀ r ∈ l.dropLast.dropLast, r % 2 = 0

/-- The last run is a 1. -/
def Ends (l : List Nat) : Prop := l.getLast? = some 1

theorem Ends.append (b : List Nat) {l : List Nat} (h : Ends l) : Ends (b ++ l) := by
  unfold Ends at *; rw [List.getLast?_append, h]; rfl

theorem scan_keep : ∀ (l hs : List Nat), (∀ r ∈ l, 1 ≤ r) → (∀ h ∈ hs, 1 ≤ h) → lastGe hs → hs ≠ [] → Ends l → ¬ Used l →
    ∃ l', scan hs l = some l' ∧ Ends l'
  | [], _, _, _, _, _, _, hu => absurd (fun r hr => by cases hr) hu
  | [r], _, _, _, _, _, _, hu => absurd (fun r hr => by cases hr) hu
  | [r, r1], _, _, _, _, _, _, hu => absurd (fun r hr => by cases hr) hu
  | r :: r1 :: r2 :: l, hs, hl, hp, hok, hne, he, hu => by
    by_cases hev : r % 2 = 0
    · have h1 : 1 ≤ r := hl r (by simp)
      simp only [scan, hev, ite_true]
      refine scan_keep (r1 :: r2 :: l) ((r / 2) :: hs) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) ?_ ?_ (by simp) ?_ ?_
      · intro h hh
        rcases List.mem_cons.1 hh with rfl | hh
        · omega
        · exact hp h hh
      · cases hs with
        | nil => exact absurd rfl hne
        | cons y hs => exact hok
      · unfold Ends at *; rw [List.getLast?_cons_cons] at he; exact he
      · intro h
        refine hu fun x hx => ?_
        rcases List.mem_cons.1 (show x ∈ r :: (r1 :: r2 :: l).dropLast.dropLast by simpa using hx) with rfl | hx
        · exact hev
        · exact h x hx
    · simp only [scan, hev, ite_false]
      obtain ⟨b, hb⟩ := cascB_keep (r2 :: l) hs (r + r1 + 1) hp hok
      refine ⟨_, rfl, ?_⟩
      rw [hb]
      refine Ends.append b ?_
      unfold Ends at *; rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at he; exact he

theorem visit_keep (l : List Nat) (hD : D l) (he : Ends l) (hu : ¬ Used l) : ∃ l', visit l = some l' ∧ Ends l' := by
  obtain ⟨hall, x, tl, rfl, hx, hcase⟩ := hD
  rcases hcase with h12 | ⟨t, e⟩
  · cases tl with
    | nil => exact absurd (fun r hr => by cases hr) hu
    | cons a tl =>
      refine scan_keep (a :: tl) [(x + 2) / 2] (fun r hr => (hall r (List.mem_cons_of_mem _ hr)).1) ?_
        (show 7 ≤ (x + 2) / 2 by omega) (by simp) ?_ ?_
      · intro h hh; rcases List.mem_cons.1 hh with rfl | hh
        · omega
        · cases hh
      · unfold Ends at *; rw [List.getLast?_cons_cons] at he; exact he
      · intro h
        refine hu ?_
        cases tl with
        | nil => intro r hr; cases hr
        | cons b tl =>
          intro r hr
          rcases List.mem_cons.1 (show r ∈ x :: (a :: b :: tl).dropLast.dropLast by simpa using hr) with rfl | hr
          · exact hx
          · exact h r hr
  · cases e
    refine ⟨_, visit_small t, ?_⟩
    cases t with
    | nil => exact absurd (show ∀ r ∈ [6, 4], r % 2 = 0 by decide) hu
    | cons a t =>
      unfold Ends at *
      simp only [List.getLast?_cons_cons] at he ⊢
      exact he

/-- **What a halt needs.** Before the machine halts from blank tape there is a visit at which the last run is still the 1
from the start and every run except the last two is even: the whole stack has been used up. -/
theorem halt_needs (h : HaltsFromBlank) : ∃ n l, orbit n = some l ∧ Ends l ∧ Used l := by
  obtain ⟨n, hn⟩ := halts_iff.1 h
  refine Classical.byContradiction fun hc => ?_
  have : ∀ i, ∃ l, orbit i = some l ∧ Ends l := by
    intro i
    induction i with
    | zero => exact ⟨l0, rfl, rfl⟩
    | succ i ih =>
      obtain ⟨l, hl, he⟩ := ih
      obtain ⟨l', h1, h2⟩ := visit_keep l (orbit_reached i l hl).1 he (fun hu => hc ⟨i, l, hl, he, hu⟩)
      exact ⟨l', by rw [orbit, hl]; exact h1, h2⟩
  obtain ⟨l, hl, _⟩ := this n
  rw [hn] at hl
  cases hl

end H175628
