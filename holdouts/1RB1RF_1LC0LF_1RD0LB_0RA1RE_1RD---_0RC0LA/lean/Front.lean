import Pass

/-! # The front of an overflow excursion

After an overflow the groups no longer end at the blank: right of them lies the converted old tape. At the front of
the excursion that tape reads `V Z^k R` with `V = 0101010001` and `Z = 00101001`, and the counter runs on the groups
as in `Pass.lean`. Here:

* `core` is the part of a pass that does not look right of the groups: from the carry start
  `⟨GL gs blank, U1 Y, B⟩` to the return arrival `⟨U0 (GL out blank), Y, C⟩`, for any `Y` (`core_sound`);
* `front_W` is the steady end move at the front: the return arrival in front of `V Z` becomes the next carry start
  with one more group W = 2.2 and one `Z` fewer;
* `front_step` and `front_run` chain them: as long as `core` is defined, every pass adds a W and eats a `Z`.
-/

namespace H89727

open TM

/-- `0101010001`, the head of the old tape at the front. -/
def V : List Bool := [false, true, false, true, false, true, false, false, false, true]
/-- `00101001`, one block of the converted old tape. -/
def Zp : List Bool := [false, false, true, false, true, false, false, true]

theorem front_W (L R : Tape) :
    ∃ n, 0 < n ∧ steps n ⟨app U0 L, app V (app Zp R), .C⟩ = some ⟨G (2, 2) L, app U1 (app V R), .B⟩ :=
  ⟨35, by omega, steps_bridge trans (frontW_raw L R) rfl rfl rfl⟩

/-- The return arrival reached by a pass, when the pass turns before reaching the groups' right end. -/
def core (gs : List Grp) : Option (List Grp) :=
  let pre := gs.takeWhile isPass
  let rest := gs.dropWhile isPass
  match turn rest with
  | none => none
  | some (.inl out) => some (pre.flatMap Rs ++ out)
  | some (.inr (P, r)) =>
    match splitLast pre with
    | none => none
    | some (a, g) => some (a.flatMap Rs ++ MRs g P ++ r)

theorem core_sound (gs out : List Grp) (h : core gs = some out) (Y : Tape) :
    ∃ n, 0 < n ∧ steps n ⟨GL gs blank, app U1 Y, .B⟩ = some ⟨app U0 (GL out blank), Y, .C⟩ := by
  simp only [core] at h
  have hsplit : gs = gs.takeWhile isPass ++ gs.dropWhile isPass := (List.takeWhile_append_dropWhile).symm
  have hpre : ∀ g ∈ gs.takeWhile isPass, isPass g = true := fun g hg => mem_takeWhile hg
  generalize gs.takeWhile isPass = pre at *
  generalize gs.dropWhile isPass = rest at *
  subst hsplit
  obtain ⟨n1, h1⟩ := carry_list pre hpre (GL rest blank) Y
  rw [GL_append]
  split at h
  · simp at h
  · rename_i out' hturn
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨m1, hm1⟩ := turn_C_sound rest out' hturn (CvL pre Y)
    obtain ⟨m2, hm2⟩ := ret_list pre hpre (GL out' blank) Y
    -- the turn takes at least one step: a C-turn changes the state from B to C
    have hpos : 0 < m1 := by
      rcases Nat.eq_zero_or_pos m1 with h0 | h0
      · subst h0; simp [steps] at hm1
      · exact h0
    refine ⟨n1 + m1 + m2, by omega, ?_⟩
    rw [GL_append (pre.flatMap Rs)]
    exact steps_seq trans (steps_seq trans h1 hm1) hm2
  · rename_i P r hturn
    obtain ⟨m1, hm1⟩ := turn_E_sound rest r P hturn (CvL pre Y)
    split at h
    · simp at h
    · rename_i a g hsl
      have hpa := splitLast_eq pre a g hsl
      subst hpa
      simp only [Option.some.injEq] at h
      subst h
      have hg : isPass g = true := hpre g (by simp)
      have ha : ∀ x ∈ a, isPass x = true := fun x hx => hpre x (by simp [hx])
      rw [CvL_snoc] at hm1 h1
      obtain ⟨m2, hm2⟩ := merge_one g hg P (GL r blank) (CvL a Y)
      obtain ⟨m3, hm3⟩ := ret_list a ha (GL (MRs g P) (GL r blank)) Y
      have hpos : 0 < m1 := by
        rcases Nat.eq_zero_or_pos m1 with h0 | h0
        · subst h0; simp [steps] at hm1
        · exact h0
      refine ⟨n1 + m1 + m2 + m3, by omega, ?_⟩
      rw [GL_append (a.flatMap Rs ++ MRs g P), GL_append (a.flatMap Rs)]
      exact steps_seq trans (steps_seq trans (steps_seq trans h1 hm1) hm2) hm3

/-- One pass at the front: the counter moves by `core`, and the front gains a W and eats a `Z`. -/
theorem front_step (gs out : List Grp) (h : core gs = some out) (k : Nat) (R : Tape) :
    ∃ n, 0 < n ∧ steps n ⟨GL gs blank, app U1 (app V (rep (k + 1) Zp R)), .B⟩ =
      some ⟨GL ((2, 2) :: out) blank, app U1 (app V (rep k Zp R)), .B⟩ := by
  obtain ⟨n1, h1, hs1⟩ := core_sound gs out h (app V (rep (k + 1) Zp R))
  obtain ⟨n2, h2, hs2⟩ := front_W (GL out blank) (rep k Zp R)
  exact ⟨n1 + n2, by omega, steps_seq trans hs1 hs2⟩

/-- The front step on group lists. -/
def frontNext (gs : List Grp) : Option (List Grp) := (core gs).map fun out => (2, 2) :: out

/-- `j` front steps in a row, if each is defined. -/
def frontIter : Nat → List Grp → Option (List Grp)
  | 0, gs => some gs
  | j + 1, gs => (frontNext gs).bind (frontIter j)

theorem front_run (j : Nat) (gs gs' : List Grp) (h : frontIter j gs = some gs') (k : Nat) (R : Tape) :
    ∃ n, steps n ⟨GL gs blank, app U1 (app V (rep (k + j) Zp R)), .B⟩ =
      some ⟨GL gs' blank, app U1 (app V (rep k Zp R)), .B⟩ := by
  induction j generalizing gs with
  | zero =>
    simp only [frontIter, Option.some.injEq] at h
    subst h; exact ⟨0, rfl⟩
  | succ j ih =>
    simp only [frontIter, frontNext] at h
    cases hc : core gs with
    | none => simp [hc] at h
    | some out =>
      simp only [hc, Option.map_some, Option.bind_some] at h
      obtain ⟨n1, -, hs1⟩ := front_step gs out hc (k + j) R
      obtain ⟨n2, hs2⟩ := ih ((2, 2) :: out) h
      rw [show k + (j + 1) = k + j + 1 by omega]
      exact ⟨n1 + n2, steps_seq trans hs1 hs2⟩

end H89727
