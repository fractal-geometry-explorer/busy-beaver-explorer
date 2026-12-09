import Pass

/-!
# Group-level facts behind the slot invariant (front/HALTS_IFF.md, counter-of-counters thread)

* `Rs_fst`, `MRs_fst`, `turnC_fst`: the pass core writes only groups `2.q`, `P.q` (the merged turning group) and
  `(p+1).3` (a C-turn on `p.q`).  So the core never writes `4.2`, `3.2` or `5.3` (`core_never_42` etc.).
* `full_carry`: a pass over a tape whose groups all pass rewrites every group: afterwards the tape is a list of
  groups `2.q` followed by one leftmost group `1.q`.  Nothing written before (for example by an excursion) survives.
-/

namespace H89727

theorem Rs_fst (g x : Grp) (h : x ∈ Rs g) : x.1 = 2 := by
  unfold Rs at h; split at h <;> simp at h <;> rcases h with h | h <;> simp_all

theorem MRs_fst (g x : Grp) (P : Nat) (h : x ∈ MRs g P) : x.1 = 2 ∨ x.1 = P := by
  unfold MRs at h; split at h <;> simp at h <;> rcases h with h | h <;> simp_all

theorem turnC_fst (p q : Nat) (r out : List Grp) (h : turn ((p, q) :: r) = some (.inl out)) (x : Grp)
    (hx : x ∈ out) : x ∈ r ∨ x.1 = 2 ∨ x.1 = p + 1 := by
  simp only [turn] at h
  split at h
  · simp at h
  · split at h
    · simp only [Option.some.injEq, Sum.inl.injEq] at h
      subst h
      simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hx
      rcases hx with (⟨_, rfl⟩ | rfl) | hx
      · right; left; rfl
      · right; right; rfl
      · left; exact hx
    · simp at h

theorem core_never_42 (g : Grp) (P : Nat) (hP : P ≠ 4) : (4, 2) ∉ Rs g ∧ (4, 2) ∉ MRs g P := by
  refine ⟨fun h => by have := Rs_fst g _ h; simp at this, fun h => ?_⟩
  rcases MRs_fst g _ P h with h | h <;> simp at h; exact hP h.symm

theorem takeWhile_all {p : Grp → Bool} : ∀ (l : List Grp), (∀ x ∈ l, p x = true) → l.takeWhile p = l
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.takeWhile_cons, h x (by simp)]
    rw [takeWhile_all l (fun y hy => h y (by simp [hy]))]; rfl

theorem dropWhile_all {p : Grp → Bool} : ∀ (l : List Grp), (∀ x ∈ l, p x = true) → l.dropWhile p = []
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.dropWhile_cons, h x (by simp)]
    exact dropWhile_all l (fun y hy => h y (by simp [hy]))

theorem splitLast_some : ∀ (l : List Grp), l ≠ [] → ∃ a g, splitLast l = some (a, g)
  | [], h => absurd rfl h
  | [g], _ => ⟨[], g, rfl⟩
  | g :: h :: gs, _ => by
    obtain ⟨a, x, hx⟩ := splitLast_some (h :: gs) (by simp)
    exact ⟨g :: a, x, by simp [splitLast, hx]⟩

/-- A full carry (every group passes) rewrites the whole tape into groups `2.q` and one leftmost group `1.q`. -/
theorem full_carry (f : Frame) (he : f.e ≠ 0) (hne : f.gs ≠ []) (hall : ∀ x ∈ f.gs, isPass x = true) :
    ∃ f' l k, pass f = some f' ∧ f'.gs = l ++ [(1, k)] ∧ ∀ x ∈ l, x.1 = 2 := by
  obtain ⟨a, g, hs⟩ := splitLast_some f.gs hne
  have ht := takeWhile_all f.gs hall
  have hd := dropWhile_all f.gs hall
  -- the output list: a.flatMap Rs ++ MRs g 1, behind the new end
  have hM : ∃ l0 k, MRs g 1 = l0 ++ [(1, k)] ∧ ∀ x ∈ l0, x.1 = 2 := by
    unfold MRs; split
    · exact ⟨_, _, rfl, fun x hx => by simp at hx; rw [hx.2]⟩
    · exact ⟨_, _, rfl, fun x hx => by simp at hx; rw [hx.2]⟩
  obtain ⟨l0, k, hMe, hl0⟩ := hM
  have hA : ∀ x ∈ a.flatMap Rs, x.1 = 2 := by
    intro x hx; simp only [List.mem_flatMap] at hx; obtain ⟨y, _, hy⟩ := hx; exact Rs_fst y x hy
  refine ⟨⟨(newEnd f.e (a.flatMap Rs ++ MRs g 1 ++ [])).1, (newEnd f.e (a.flatMap Rs ++ MRs g 1 ++ [])).2⟩,
    (if f.e = 1 then [] else [(2, f.e - 1)]) ++ (a.flatMap Rs ++ l0), k, ?_, ?_, ?_⟩
  · simp only [pass, he, ite_false, ht, hd, hs]; rfl
  · simp only [newEnd, hMe]; split <;> simp
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx | hx
    · split at hx <;> simp at hx; rw [hx]
    · exact hA x hx
    · exact hl0 x hx

end H89727
