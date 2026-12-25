import ListMap
import TM.ListFrame

/-!
# What a halt needs

The map of `ListMap.lean` keeps a normal form: every number stored on the left is a multiple of 3.  It covers every tape
in the normal form except one rare case (`Rare`), and blank tape reaches the normal form after 5,328 steps.  So the
machine halts from blank tape only if it first meets the rare case and then halts from there (`halts_iff_rare`).
-/

namespace H69875

open TM

/-- Every run of the right part but the last is a multiple of 3. -/
def RunsOk : List (Bool × Nat) → Prop
  | [] => True
  | [_] => True
  | (_, q) :: p :: r => q % 3 = 0 ∧ RunsOk (p :: r)

/-- The normal form: the numbers on the left are multiples of 3, except N, which counts down; with a separator to the
right, the first run has the remainder of N and every later run but the last is a multiple of 3; the last run is free. -/
def Normal (J N : Nat) (l : List Nat) (k : Nat) (r : List (Bool × Nat)) : Prop :=
  0 < J ∧ J % 3 = 0 ∧ (∀ x ∈ l, x % 3 = 0) ∧ (J = 3 → N = 0 → 3 ≤ k ∧ r = []) ∧ (r ≠ [] → k % 3 = N % 3 ∧ RunsOk r)

/-- The one case the map does not cover: N = 0, one run left, of length 2, or 1 before the tail b. -/
def Rare (N k : Nat) (r : List (Bool × Nat)) (b : Bool) : Prop :=
  N = 0 ∧ r = [] ∧ (k = 2 ∨ (k = 1 ∧ b = true))

/-- The machine goes on, by at least one step, to a configuration in the normal form. -/
def Next (c : Config) : Prop := ∃ J N l k r b, Pl c (cfg (J :: N :: l) k r b) ∧ Normal J N l k r

theorem Next.pre {c c' : Config} (h : Pl c c') : Next c' → Next c := by
  rintro ⟨J, N, l, k, r, b, h', hn⟩
  exact ⟨J, N, l, k, r, b, h.trans h', hn⟩

theorem mid_cons (P : Nat) (l : List Nat) (k : Nat) (r : List (Bool × Nat)) (b : Bool) (hl : ∀ x ∈ l, x % 3 = 0)
    (hP : P % 3 = 0 ∨ (r = [] ∧ 3 ≤ k)) (hk : 2 ≤ k) (hr : r ≠ [] → k % 3 = 2 ∧ RunsOk r) :
    Next (mid (P :: l) k r b) := by
  cases P with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    refine ⟨6, 0, l, k, r, b, mid_refill l k r b, by omega, by omega, hl, by omega, fun h => ?_⟩
    have := hr h
    exact ⟨by omega, this.2⟩
  | succ P =>
    refine ⟨3, P, l, k, r, b, mid_pop P l k r b, by omega, by omega, hl, fun _ h0 => ?_, fun h => ?_⟩
    · subst h0
      rcases hP with h | h
      · omega
      · exact ⟨h.2, h.1⟩
    · have := hr h
      rcases hP with h' | h'
      · exact ⟨by omega, this.2⟩
      · exact absurd h'.1 h

theorem mid_next (l : List Nat) (k : Nat) (r : List (Bool × Nat)) (b : Bool) (hl : ∀ x ∈ l, x % 3 = 0) (hk : 2 ≤ k)
    (hr : r ≠ [] → k % 3 = 2 ∧ RunsOk r) : Next (mid l k r b) := by
  cases l with
  | nil => rw [mid_nil]; exact mid_cons 0 [] k r b (by simp) (Or.inl rfl) hk hr
  | cons P l =>
    exact mid_cons P l k r b (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (Or.inl (hl P List.mem_cons_self)) hk hr

theorem runsOk_cons {s : Bool} {q : Nat} {r : List (Bool × Nat)} (h : r ≠ [] → q % 3 = 0 ∧ RunsOk r) :
    RunsOk ((s, q) :: r) := by
  cases r with
  | nil => trivial
  | cons p r => exact h (by simp)

theorem runsOk_tail {p : Bool × Nat} {r : List (Bool × Nat)} (h : RunsOk (p :: r)) (hr : r ≠ []) :
    p.2 % 3 = 0 ∧ RunsOk r := by
  cases r with
  | nil => exact absurd rfl hr
  | cons p' r => exact h

/-- From the normal form the machine reaches the normal form again, except in the rare case. -/
theorem normal_next {J N : Nat} {l : List Nat} {k : Nat} {r : List (Bool × Nat)} {b : Bool} (h : Normal J N l k r)
    (hx : ¬ Rare N k r b) : Next (cfg (J :: N :: l) k r b) := by
  obtain ⟨hJ, hJ3, hl, h3, hr⟩ := h
  obtain ⟨j, rfl⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
  cases k with
  | zero =>
    cases r with
    | cons p r =>
      -- push
      obtain ⟨hk, hR⟩ := hr (by simp)
      have hl' : ∀ x ∈ N :: l, x % 3 = 0 := by
        intro x hx'
        rcases List.mem_cons.1 hx' with rfl | hx'
        · omega
        · exact hl x hx'
      obtain ⟨s, q⟩ := p
      cases s
      · exact ⟨3, j + 1, N :: l, q, r, b, pushS j (N :: l) q r b, by omega, by omega, hl', by omega,
          fun hne => ⟨by have := (runsOk_tail hR hne).1; simp only at this; omega, (runsOk_tail hR hne).2⟩⟩
      · exact ⟨6, j + 1, N :: l, q, r, b, pushT j (N :: l) q r b, by omega, by omega, hl', by omega,
          fun hne => ⟨by have := (runsOk_tail hR hne).1; simp only at this; omega, (runsOk_tail hR hne).2⟩⟩
    | nil =>
      cases b with
      | false =>
        have hsmall : ¬ (j = 2 ∧ N = 0) := fun h => by have := (h3 (by omega) h.2).1; omega
        refine Next.pre ((tail_a j (N :: l)).trans_star (fin_bounces N (j + 1) l)) ?_
        rcases Nat.mod_two_eq_zero_or_one (j + 1 + 1 + 2 * N) with he | ho
        · obtain ⟨i, hi⟩ : ∃ i, j + 1 + 1 + 2 * N = 2 * i + 2 := ⟨(j + 2 * N) / 2, by omega⟩
          rw [hi]
          exact Next.pre (fin_even i l) (mid_next l (i + 1) [] false hl (by omega) (by simp))
        · obtain ⟨i, hi⟩ : ∃ i, j + 1 + 1 + 2 * N = 2 * i + 3 := ⟨(j + 2 * N - 1) / 2, by omega⟩
          rw [hi]
          exact Next.pre (fin_odd i l) (mid_next l i [] true hl (by omega) (by simp))
      | true =>
        refine Next.pre ((tail_b j (N :: l)).trans_star (fin_bounces (j + 1) 3 (N :: l))) ?_
        rw [show 3 + 1 + 2 * (j + 1) = 2 * (j + 2) + 2 by omega]
        exact Next.pre (fin_even (j + 2) (N :: l))
          (mid_cons N l (j + 2 + 1) [] false hl (Or.inr ⟨rfl, by omega⟩) (by omega) (by simp))
  | succ k =>
    cases N with
    | succ N =>
      refine ⟨j + 4, N, l, k, r, b, count j N l k r b, by omega, by omega, hl, by omega, fun hne => ?_⟩
      have := hr hne
      exact ⟨by omega, this.2⟩
    | zero =>
      by_cases hk : 2 ≤ k
      · -- pop
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
        have hR : r ≠ [] → k % 3 = 0 ∧ RunsOk r := fun hne => by
          have := hr hne
          exact ⟨by omega, this.2⟩
        rcases Nat.mod_two_eq_zero_or_one j with he | ho
        · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i := ⟨j / 2, by omega⟩
          exact Next.pre (popS i l k r b)
            (mid_next l (i + 1) ((false, k) :: r) b hl (by omega) (fun _ => ⟨by omega, runsOk_cons hR⟩))
        · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i + 1 := ⟨j / 2, by omega⟩
          exact Next.pre (popT i l k r b)
            (mid_next l i ((true, k) :: r) b hl (by omega) (fun _ => ⟨by omega, runsOk_cons hR⟩))
      · -- k + 1 is 1 or 2: no separator to the right, so the rare case or one gap before the tail a
        have hr0 : r = [] := by
          cases r with
          | nil => rfl
          | cons p r => have := hr (by simp); omega
        subst hr0
        have hk0 : k = 0 := by
          rcases Nat.eq_zero_or_pos k with h | h
          · exact h
          · exact absurd ⟨rfl, rfl, Or.inl (by omega)⟩ hx
        subst hk0
        cases b with
        | true => exact absurd ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩ hx
        | false =>
          have hsmall : j ≠ 2 := fun h => by have := (h3 (by omega) rfl).1; omega
          rcases Nat.mod_two_eq_zero_or_one j with he | ho
          · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i := ⟨j / 2, by omega⟩
            exact Next.pre (one_odd i l) (mid_next l i [] true hl (by omega) (by simp))
          · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i + 1 := ⟨j / 2, by omega⟩
            exact Next.pre (one_even i l) (mid_next l (i + 2) [] false hl (by omega) (by simp))

theorem steps_split (a m : Nat) {c d : Config} (ha : steps a c = some d) : steps (a + m) c = steps m d := by
  induction a generalizing c with
  | zero =>
    have : c = d := Option.some.inj ha
    rw [Nat.zero_add, this]
  | succ a ih =>
    cases hs : TM.step trans c with
    | none => simp [steps, TM.steps, hs] at ha
    | some c' =>
      rw [steps, steps_succ_of_step trans a hs] at ha
      rw [show a + 1 + m = (a + m) + 1 by omega, steps, steps_succ_of_step trans (a + m) hs]
      exact ih ha

/-- A halting run passes every configuration that is reached. -/
theorem halt_after {n a : Nat} {c d e : Config} (h : steps n c = some e) (he : step e = none) (ha : steps a c = some d) :
    a ≤ n ∧ steps (n - a) d = some e := by
  by_cases hle : a ≤ n
  · refine ⟨hle, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = a + m := ⟨n - a, by omega⟩
    rw [show a + m - a = m by omega]
    exact (steps_split a m ha).symm.trans h
  · exfalso
    obtain ⟨m, rfl⟩ : ∃ m, a = n + (m + 1) := ⟨a - n - 1, by omega⟩
    rw [steps, steps_halt trans h he m] at ha
    cases ha

/-- A run from the normal form that halts passes a rare case first. -/
theorem halts_rare (n : Nat) : ∀ {J N : Nat} {l : List Nat} {k : Nat} {r : List (Bool × Nat)} {b : Bool} {e : Config},
    Normal J N l k r → steps n (cfg (J :: N :: l) k r b) = some e → step e = none →
    ∃ J' l' k' b', Star trans (cfg (J :: N :: l) k r b) (cfg (J' :: 0 :: l') k' [] b') ∧ Normal J' 0 l' k' [] ∧
      (k' = 2 ∨ (k' = 1 ∧ b' = true)) ∧ Halts trans (cfg (J' :: 0 :: l') k' [] b') := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro J N l k r b e hN hn he
    by_cases hx : Rare N k r b
    · obtain ⟨rfl, rfl, hk⟩ := hx
      exact ⟨J, l, k, b, Star.refl _, hN, hk, n, e, hn, he⟩
    · obtain ⟨J₁, N₁, l₁, k₁, r₁, b₁, ⟨m, hm⟩, hN₁⟩ := normal_next hN hx
      obtain ⟨hle, hrest⟩ := halt_after hn he hm
      obtain ⟨J', l', k', b', hs, h⟩ := ih (n - (m + 1)) (by omega) hN₁ hrest he
      exact ⟨J', l', k', b', Star.trans ⟨m + 1, hm⟩ hs, h⟩

def startL : List Bool := (List.replicate 21 u).flatten ++ [false, true]
def startR : List Bool := [false, true, true, true, true, true, false, false, true, false, false, true]

/-- After 5,328 steps from blank tape the machine is in the normal form (checked by Lean's kernel). -/
theorem blank_normal : steps 5328 init = some (cfg [21, 1] 0 [] true) := by
  have h : (match fsteps 5328 (FCfg.blank .A) with
      | some c => decide (stripF c.l = startL) && decide (stripF c.r = startR) && decide (c.st = .C)
      | none => false) = true := by decide +kernel
  split at h
  · rename_i c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hr⟩, hq⟩ := h
    refine (blank_reaches trans hc).trans (congrArg some ?_)
    have e : (⟨app c.l blank, app c.r blank, c.st⟩ : Config) = ⟨app startL blank, app startR blank, .C⟩ := by
      rw [← hl, ← hr, app_stripF, app_stripF, hq]
    refine e.trans (cfg_eq ?_ rfl)
    show rep 21 u (cons false (cons true blank)) = rep 21 u (cons false (cons true (cons false (cons false (cons false blank)))))
    rw [cons_false_blank, cons_false_blank, cons_false_blank]
  · cases h

/-- **What a halt needs.**  If the machine halts from blank tape, it first reaches a tape in the normal form whose right
part is a single run of length 1 or 2 just as the counting number N has reached 0. -/
theorem halts_iff_rare : HaltsFromBlank ↔ ∃ J l k b, Star trans init (cfg (J :: 0 :: l) k [] b) ∧ Normal J 0 l k [] ∧
    (k = 2 ∨ (k = 1 ∧ b = true)) ∧ Halts trans (cfg (J :: 0 :: l) k [] b) := by
  constructor
  · rintro ⟨n, e, hn, he⟩
    obtain ⟨_, hrest⟩ := halt_after hn he blank_normal
    obtain ⟨J, l, k, b, hs, h⟩ := halts_rare _ (b := true)
      (show Normal 21 1 [] 0 [] from ⟨by omega, by omega, by simp, by omega, by simp⟩) hrest he
    exact ⟨J, l, k, b, Star.trans ⟨5328, blank_normal⟩ hs, h⟩
  · rintro ⟨J, l, k, b, hs, _, _, hh⟩
    exact Halts.pre hs hh

/-- If the rare case never comes up, the machine never halts. -/
theorem no_halt_of_no_rare (h : ∀ J l k b, Star trans init (cfg (J :: 0 :: l) k [] b) → Normal J 0 l k [] →
    ¬ (k = 2 ∨ (k = 1 ∧ b = true))) : ¬ HaltsFromBlank := by
  rw [halts_iff_rare]
  rintro ⟨J, l, k, b, hs, hn, hk, _⟩
  exact h J l k b hs hn hk

end H69875
