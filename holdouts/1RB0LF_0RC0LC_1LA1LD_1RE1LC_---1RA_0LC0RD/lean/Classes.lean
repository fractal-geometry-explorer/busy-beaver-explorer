import Pass

/-!
# Every gap keeps its remainder mod 22

Ten visits move a wall 22 cells to the left and bring its digit back.  So the place of a wall, corrected for its digit
(`off`), keeps its remainder mod 22 up to a shift that is the same for all walls, and the distance of two neighbours
keeps its remainder (`gapClass`) from one merge or birth to the next: `pass_classes`, `passN_classes`.
-/

namespace H66058

open TM

/-- The correction of a wall's place for its digit, in cells. -/
def off : Nat → Int
  | 0 => 0 | 1 => 2 | 2 => -5 | 3 => 2 | 4 => -3 | 5 => -3 | 6 => -8 | 7 => -8 | 8 => -8 | _ => -15

/-- Distance between a wall with digit `s` and the next wall to the left (digit `t`, `n` blocks between them), corrected for
the digits, mod 22. -/
def gapClass (s n t : Nat) : Int := ((wlit t).length + 7 * (n : Int) - off s + off t) % 22

/-- The remainders of all gaps, nearest first. -/
def classes : List (Nat × Nat) → List Int
  | (s, n) :: (t, m) :: ws => gapClass s n t :: classes ((t, m) :: ws)
  | _ => []

theorem visit_left : ∀ s < 10, isT s = false →
    (7 * (lup s : Int) - 7 * need s - off (nxt s) + off s) % 22 = 0 := by decide

theorem visit_both : ∀ s < 10, ∀ t < 10, isT s = true →
    (((wlit (nxt t)).length : Int) + 7 * dout t + off (nxt t) - (wlit t).length - off t
      - 7 * need s - off (nxt s) + off s) % 22 = 0 := by decide

theorem mpass_classes (lam : Nat) : ∀ (ws : List (Nat × Nat)) (lam' o : Nat) (ws' : List (Nat × Nat)) (S : Nat),
    (∀ p ∈ ws, p.1 < 10) → mpass lam ws = some (lam', o, ws', S) →
    classes ws' = classes ws ∧ (∀ s n r, ws = (s, n) :: r → ∃ n' r', ws' = (nxt s, n') :: r' ∧ o = dout s)
  | [], lam', o, ws', S, _, h => by
    refine ⟨?_, fun _ _ _ h => by cases h⟩
    unfold mpass at h
    split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h
  | (s, n) :: ws, lam', o, ws', S, hlt, h => by
    have hs : s < 10 := hlt (s, n) (List.mem_cons_self ..)
    unfold mpass at h
    split at h
    · rename_i hT
      split at h
      · rename_i hn
        split at h
        · rename_i l1 o1 w1 S1 hm
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          obtain ⟨h1, h2⟩ := mpass_classes lam ws _ _ _ _ (fun p hp => hlt p (List.mem_cons_of_mem _ hp)) hm
          refine ⟨?_, fun _ _ _ e => by cases e; exact ⟨_, _, rfl, rfl⟩⟩
          match ws, hlt with
          | [], _ =>
            have : w1 = [] := by
              unfold mpass at hm
              split at hm
              · cases hm; rfl
              · split at hm
                · cases hm; rfl
                · cases hm
            subst this; rfl
          | (t, m) :: r, hlt =>
            obtain ⟨n', r', rfl, rfl⟩ := h2 t m r rfl
            have ht : t < 10 := hlt (t, m) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            have key := visit_both s hs t ht hT
            simp only [classes, h1]
            congr 1
            simp only [gapClass]
            omega
        · cases h
      · cases h
    · rename_i hT
      split at h
      · rename_i hn
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        refine ⟨?_, fun _ _ _ e => by cases e; exact ⟨_, _, rfl, rfl⟩⟩
        match ws with
        | [] => rfl
        | (t, m) :: r =>
          have key := visit_left s hs (by simpa using hT)
          simp only [classes]
          congr 1
          simp only [gapClass]
          omega
      · cases h

/-- **One sweep keeps the remainder of every gap.** -/
theorem pass_classes {lam n0 lam' n0' S : Nat} {ws ws' : List (Nat × Nat)} (hlt : ∀ p ∈ ws, p.1 < 10)
    (h : pass lam n0 ws = some (lam', n0', ws', S)) : classes ws' = classes ws := by
  unfold pass at h
  split at h
  · rename_i l o w s hm
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, _⟩ := h
    exact (mpass_classes lam ws _ _ _ _ hlt hm).1
  · cases h

/-- The same for any number of sweeps, on the machine: the record `ws'` is reached and has the gap remainders of `ws`. -/
theorem passN_classes : ∀ (k lam n0 : Nat) (ws : List (Nat × Nat)) (lam' n0' : Nat) (ws' : List (Nat × Nat)) (S : Nat),
    passN k lam n0 ws = some (lam', n0', ws', S) →
    classes ws' = classes ws ∧ steps S (record lam n0 ws) = some (record lam' n0' ws') := by
  intro k lam n0 ws lam' n0' ws' S h
  refine ⟨?_, passN_spec k lam n0 ws lam' n0' ws' S h⟩
  induction k generalizing lam n0 ws lam' n0' ws' S with
  | zero =>
    simp only [passN, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2.2.1]
  | succ k ih =>
    simp only [passN] at h
    split at h
    · rename_i hok
      split at h
      · rename_i hp
        split at h
        · rename_i hq
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, _⟩ := h
          exact (ih _ _ _ _ _ _ _ hq).trans
            (pass_classes (fun p hp => by simpa using List.all_eq_true.mp hok p hp) hp)
        · cases h
      · cases h
    · cases h

end H66058

#print axioms H66058.passN_classes
#print axioms H66058.pass_classes
