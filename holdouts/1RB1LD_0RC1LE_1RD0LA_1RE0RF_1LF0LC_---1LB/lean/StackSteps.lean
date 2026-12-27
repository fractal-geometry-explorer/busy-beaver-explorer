import StackRuns

/-!
# From a number put away to the next arrival: the theorems

The 5616 cases of `StackCases` are run by `native_decide` (`StackRuns`), so these theorems trust the Lean compiler; all else is
checked by the kernel.  Hence, with `put_away`, the whole step for the last 16 of the 43 fronts of `FrontSteps`:

* `stack_step`: from `P (0,3)^J Q (0,3)^r (2,M) END e` to the next arrival, with the end e + 1;
* `whole_step`: from an arrival with one of the 16 fronts to the next one.
-/

namespace H180047.StackSteps

open TM CrossRun VRule FrontSteps CountRun StackCases StackRuns

theorem ways_list : ∀ w ∈ ways, (w.1.d = 2 ∧ w.2 = (6, 60, List.range 6) ∨ w.1.d = 10 ∧ w.2 = (72, 900, (List.range 12).map (6 * · + 5))) ∧
    ∃ i < 4, ways[i]? = some w := by decide +kernel

theorem solved_all {w} (hw : w ∈ ways) {r} (hr : r < w.1.d) : solved w r = true := by
  have hd := (ways_list w hw).1
  obtain ⟨i, hi, h⟩ := (ways_list w hw).2
  have d0 : ∀ i < 3, ∀ w, ways[i]? = some w → w.1.d = 2 := by
    intro i hi w h
    have : ∀ i < 3, ((ways[i]?).all fun w => w.1.d == 2) = true := by decide +kernel
    have := this i hi
    rw [h] at this; simpa using this
  have two : ∀ i < 3, ways[i]? = some w → r < 2 := fun i hi h => by have := d0 i hi w h; omega
  match i, hi with
  | 0, _ => simpa [h] using List.all_eq_true.1 solved_0 r (List.mem_range.2 (two 0 (by omega) h))
  | 1, _ => simpa [h] using List.all_eq_true.1 solved_1 r (List.mem_range.2 (two 1 (by omega) h))
  | 2, _ => simpa [h] using List.all_eq_true.1 solved_2 r (List.mem_range.2 (two 2 (by omega) h))
  | 3, _ => simpa [h] using List.all_eq_true.1 solved_3 r (List.mem_range.2 (by omega))

/-- **From a number put away to the next arrival.**  For each way `w`, every rest r and end e, and every number `J ≥ 12` of its
residues, once M is large enough against J: `Case.next` finds the next arrival, and the machine gets there. -/
theorem stack_step {w} (hw : w ∈ ways) {r e J M : Nat} (hr : r < w.1.d) (he : e < 3) (hJ : 12 ≤ J)
    (hJ' : (J - 12) % w.2.1 ∈ w.2.2.2) (hM : 1200 + w.2.2.1 * ((J - 12) / w.2.1) ≤ M) :
    let j := (J - 12) / w.2.1
    let N := M - 1200 - w.2.2.1 * j
    ∃ a, (caseOf w r e ((J - 12) % w.2.1) (N % 12)).next = some a ∧
      Reach (stack w.1.ps J w.1.qs r M (app (word (END e)) blank)) (a.cfg ((e + 1) % 3) (N / 12, j)) := by
  intro j N
  have h := solved_all hw hr
  simp only [solved, List.all_eq_true] at h
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h e (List.mem_range.2 he) _ hJ' (N % 12) (List.mem_range.2 (Nat.mod_lt _ (by omega))))
  refine ⟨a, ha, reach_of (Case.ok ha (N / 12) j) ?_ rfl⟩
  have e1 : 12 + (J - 12) % w.2.1 + w.2.1 * j = J := by
    have : w.2.1 * j + _ = _ := Nat.div_add_mod (J - 12) w.2.1
    omega
  have e2 : 1200 + N % 12 + 12 * (N / 12) + w.2.2.1 * j = M := by
    have : 1200 + w.2.2.1 * j ≤ M := hM
    omega
  simp only [caseOf, e1, e2]

/-- The first value of J, and what a loop adds to it, fit the residues of the way. -/
theorem fits {w : Loop × Nat × Nat × List Nat} {s K m c : Nat}
    (h : (w.1.d = 2 ∧ w.2 = (6, 60, List.range 6) ∨ w.1.d = 10 ∧ w.2 = (72, 900, (List.range 12).map (6 * · + 5))))
    (h4 : (w.1.d = 2 ∧ w.1.i' = w.1.i + 1 ∧ w.1.c = 10 ∧ s = 4) ∨ (w.1.d = 10 ∧ w.1.i' = w.1.i + 6 ∧ w.1.c = 50 ∧ s = 5))
    (hK : 173 ≤ K) (hm : 3 * K + 1200 ≤ m) :
    12 ≤ s + (w.1.i' - w.1.i) * (K / w.1.d) ∧ (s + (w.1.i' - w.1.i) * (K / w.1.d) - 12) % w.2.1 ∈ w.2.2.2 ∧
      1200 + w.2.2.1 * ((s + (w.1.i' - w.1.i) * (K / w.1.d) - 12) / w.2.1) ≤ m + c + w.1.c * (K / w.1.d) := by
  obtain ⟨⟨ps, qs, i, i', d, n, a, c'⟩, p, g, rs⟩ := w
  simp only [Prod.mk.injEq] at h h4 ⊢
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨-, rfl, rfl, rfl⟩ | ⟨h7, -⟩ := h4
    · simp only [Nat.add_sub_cancel_left, List.mem_range]
      omega
    · omega
  · obtain ⟨h7, -⟩ | ⟨-, rfl, rfl, rfl⟩ := h4
    · omega
    · simp only [Nat.add_sub_cancel_left, List.mem_map, List.mem_range]
      exact ⟨by omega, ⟨(5 + 6 * (K / 10) - 12) % 72 / 6, by omega, by omega⟩, by omega⟩

theorem toStack_small : ∀ x ∈ toStack, x.1.d ≤ 27 ∧ x.1.a ≤ x.1.d := by decide +kernel

/-- The loop of a front, as in `put_away`, and its way. -/
theorem toStack_way : ∀ x ∈ toStack, ∃ w ∈ ways, loops[x.2.1]? = some w.1 ∧
    ((w.1.d = 2 ∧ w.1.i' = w.1.i + 1 ∧ w.1.c = 10 ∧ x.2.2 = 4) ∨ (w.1.d = 10 ∧ w.1.i' = w.1.i + 6 ∧ w.1.c = 50 ∧ x.2.2 = 5)) := by
  decide +kernel

/-- **The whole step for the sixteen fronts that put a number away.**  From an arrival with such a front, k ≥ 200 and
m ≥ 3 k + 1200, the machine reaches the next arrival, with the end e + 1.  With `K = k - d + a` from `toStack` the case is given
by K, m and e, and `Case.next` computes the front and the counts. -/
theorem whole_step {x : Move × Nat × Nat} (hx : x ∈ toStack) {e k m K : Nat} (he : e < 3) (hk : 200 ≤ k) (hm : 3 * k + 1200 ≤ m)
    (hK : K = k - x.1.d + x.1.a) : ∃ w ∈ ways, loops[x.2.1]? = some w.1 ∧ ∃ rho v n j a,
      x.2.2 + (w.1.i' - w.1.i) * (K / w.1.d) = 12 + rho + w.2.1 * j ∧
      m + x.1.c + w.1.c * (K / w.1.d) = 1200 + v + 12 * n + w.2.2.1 * j ∧
      (caseOf w (K % w.1.d) e rho v).next = some a ∧
      Reach (arrival x.1.f x.1.ps k m e) (a.cfg ((e + 1) % 3) (n, j)) := by
  obtain ⟨hd, ha⟩ := toStack_small x hx
  obtain ⟨w, hw, hl, h4⟩ := toStack_way x hx
  obtain ⟨l, hl', -, g⟩ := put_away hx (k := k) (by omega) m (app (word (END e)) blank)
  obtain rfl : w.1 = l := Option.some.inj (hl.symm.trans hl')
  have g := g (K / w.1.d) (K % w.1.d) (by rw [Nat.div_add_mod, hK])
  have h5 := (ways_list w hw).1
  obtain ⟨h1, h2, h3⟩ := fits (c := x.1.c) h5 h4 (by omega : 173 ≤ K) (by omega : 3 * K + 1200 ≤ m)
  have hr : K % w.1.d < w.1.d := Nat.mod_lt _ (by omega)
  obtain ⟨a, ha, h⟩ := stack_step hw hr he h1 h2 h3
  refine ⟨w, hw, hl, _, _, _, _, a, ?_, ?_, ha, g.trans h⟩
  · have := Nat.div_add_mod (x.2.2 + (w.1.i' - w.1.i) * (K / w.1.d) - 12) w.2.1
    omega
  · omega

#print axioms stack_step
#print axioms whole_step

end H180047.StackSteps
