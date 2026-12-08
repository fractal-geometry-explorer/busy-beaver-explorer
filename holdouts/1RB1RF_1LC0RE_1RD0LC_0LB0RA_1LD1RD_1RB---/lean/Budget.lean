import OldCharge

/-! # Many arrivals at once

`reach B S` for the right part of the run has `B` around `10^113`: it is proved by a checker (`chk`) that
follows the orbit of `S` with three kinds of moves, each proved here to be a run of `sstep`:

* `jl`: `D` plain decrements of the ternary counter at once (the passes of group `i` are the borrows out of
  digit `i`), also through the wraps of the "A phase" (two empty groups at the end);
* rounds: `K` whole rounds at once, when every digit is 2 (each group loses `K` times its rate);
* single steps (`sstep` itself) at the events. -/

set_option linter.unusedSimpArgs false

namespace H40361

/-! ## Runs of the right part -/

/-- `ssteps D S S'`: `D` arrivals take `S` to `S'`. -/
inductive ssteps : Nat → List (Nat × Nat) → List (Nat × Nat) → Prop
  | refl (S : List (Nat × Nat)) : ssteps 0 S S
  | cons {D : Nat} {S S1 S2 : List (Nat × Nat)} : sstep S = some S1 → ssteps D S1 S2 → ssteps (D + 1) S S2

theorem ssteps_snoc {D : Nat} {S S1 S2 : List (Nat × Nat)} (h : ssteps D S S1) (h2 : sstep S1 = some S2) :
    ssteps (D + 1) S S2 := by
  induction h with
  | refl S => exact .cons h2 (.refl _)
  | cons h1 _ ih => exact .cons h1 (ih h2)

theorem ssteps_trans {D E : Nat} {S S1 S2 : List (Nat × Nat)} (h : ssteps D S S1) (h2 : ssteps E S1 S2) :
    ssteps (D + E) S S2 := by
  induction h with
  | refl S => simpa using h2
  | cons h1 _ ih => rw [Nat.add_right_comm]; exact .cons h1 (ih h2)

theorem reach_of_ssteps {D B : Nat} {S S' : List (Nat × Nat)} (h : ssteps D S S') (hr : reach B S') :
    reach (B + D) S := by
  induction h with
  | refl S => simpa using hr
  | cons h1 _ ih => rw [← Nat.add_assoc]; exact .step h1 (ih hr)

/-! ## Plain bounces -/

theorem norm_pass (n0 : Nat) (racc ms : List Nat) (G : List (Nat × Nat)) :
    norm n0 racc (ms.map (fun m => (0, m + 1)) ++ G) = norm n0 (ms.reverse ++ racc) G := by
  induction ms generalizing racc with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons, List.cons_append]
    rw [show norm n0 racc ((0, m + 1) :: (List.map (fun m => (0, m + 1)) ms ++ G)) =
      norm n0 (m :: racc) (List.map (fun m => (0, m + 1)) ms ++ G) by simp [norm], ih]
    simp

/-- A plain decrement: the borrow passes the groups `ms` and stops at a digit `e + 1`. -/
theorem bounce_dec (n0 : Nat) (ms : List Nat) (e n : Nat) (R : List (Nat × Nat)) (hz : (e, n) ≠ (0, 0)) :
    bounceM n0 (ms.map (fun m => (0, m + 1)) ++ (e + 1, n) :: R) =
      .next (n0 + 1) (ms.map (fun m => (2, m)) ++ (e, n) :: R) := by
  unfold bounceM
  rw [norm_pass, norm_stop _ _ _ (by simp [stops])]
  simp only [List.append_nil, List.reverse_reverse, term]
  unfold afterDec
  split
  · rename_i h; simp only [Prod.mk.injEq] at h; exact absurd (Prod.ext h.1 h.2) hz
  · rfl

/-- A wrap of the "A phase": every digit is 0 and two empty groups end the list. -/
theorem bounce_wrap (n0 : Nat) (ms : List Nat) :
    bounceM n0 (ms.map (fun m => (0, m + 1)) ++ [(0, 0), (0, 0)]) =
      .next (n0 + 1) (ms.map (fun m => (2, m)) ++ [(0, 0), (0, 0)]) := by
  unfold bounceM
  rw [norm_pass, norm_stop _ _ _ (by simp [stops])]
  simp [term]

/-! ## `D` decrements at once -/

/-- The groups after `D` decrements of the counter whose value is `V` (digit `i` is `V / 3^i % 3`) and whose block
lengths are `ns`: digit `i` is that of `V - D`, and group `i` is passed once for every borrow out of digit `i`,
that is `V / 3^(i+1) - (V - D) / 3^(i+1)` times.  (`V` may exceed `3^ns.length`: the excess counts the wraps.) -/
def jl : Nat → Nat → List Nat → List (Nat × Nat)
  | _, _, [] => []
  | V, D, n :: ns => ((V - D) % 3, n - (V / 3 - (V - D) / 3)) :: jl (V / 3) (V / 3 - (V - D) / 3) ns

/-- No group is passed more often than it is long. -/
def hon : Nat → Nat → List Nat → Bool
  | _, _, [] => true
  | V, D, n :: ns => decide (V / 3 - (V - D) / 3 ≤ n) && hon (V / 3) (V / 3 - (V - D) / 3) ns

/-- No group is the empty group `(0, 0)`. -/
def noZero (G : List (Nat × Nat)) : Bool := G.all (fun g => g != (0, 0))

theorem jl_step : ∀ (ns : List Nat) (V D : Nat), D < V → noZero (jl V D ns) = true →
    noZero (jl V (D + 1) ns) = true →
    (∃ (ms : List Nat) (e n : Nat) (R : List (Nat × Nat)), jl V D ns = ms.map (fun m => (0, m + 1)) ++ (e + 1, n) :: R ∧
      jl V (D + 1) ns = ms.map (fun m => (2, m)) ++ (e, n) :: R ∧ (e, n) ≠ (0, 0)) ∨
    (∃ ms : List Nat, jl V D ns = ms.map (fun m => (0, m + 1)) ∧ jl V (D + 1) ns = ms.map (fun m => (2, m)) ∧
      (V - D) % 3 ^ ns.length = 0)
  | [], V, D, _, _, _ => Or.inr ⟨[], by simp [jl], by simp [jl], by simp [Nat.mod_one]⟩
  | n :: ns, V, D, hD, h1, h2 => by
    have hw : V - (D + 1) = (V - D) - 1 := by omega
    simp only [jl, noZero, List.all_cons, Bool.and_eq_true] at h1 h2 ⊢
    rw [hw] at h2 ⊢
    by_cases h3 : (V - D) % 3 = 0
    · -- the borrow passes this group
      have e1 : (V - D - 1) % 3 = 2 := by omega
      have e2 : V / 3 - (V - D - 1) / 3 = (V / 3 - (V - D) / 3) + 1 := by omega
      rw [e1, e2] at h2 ⊢
      have hc : V / 3 - (V - D) / 3 < V / 3 := by omega
      have hn : n - (V / 3 - (V - D) / 3) ≠ 0 := by
        have := h1.1; simp [h3] at this; omega
      rcases jl_step ns (V / 3) _ hc h1.2 h2.2 with ⟨ms, e, n', R, a1, a2, a3⟩ | ⟨ms, a1, a2, a3⟩
      · left
        refine ⟨(n - (V / 3 - (V - D) / 3) - 1) :: ms, e, n', R, ?_, ?_, a3⟩
        · rw [a1, h3]; simp; omega
        · rw [a2]; simp; omega
      · right
        refine ⟨(n - (V / 3 - (V - D) / 3) - 1) :: ms, ?_, ?_, ?_⟩
        · rw [a1, h3]; simp; omega
        · rw [a2]; simp; omega
        · have : V / 3 - (V / 3 - (V - D) / 3) = (V - D) / 3 := by omega
          rw [this] at a3
          simp only [List.length_cons, Nat.pow_succ]
          rw [Nat.mul_comm, Nat.mod_mul, h3, a3]
    · -- the borrow stops here
      have e1 : (V - D - 1) % 3 = (V - D) % 3 - 1 := by omega
      have e2 : (V - D - 1) / 3 = (V - D) / 3 := by omega
      rw [e1, e2] at h2 ⊢
      left
      refine ⟨[], (V - D) % 3 - 1, n - (V / 3 - (V - D) / 3), jl (V / 3) (V / 3 - (V - D) / 3) ns, ?_, ?_, ?_⟩
      · simp; omega
      · simp
      · have := h2.1; simpa using this

theorem jl_back : ∀ (ns : List Nat) (V D : Nat), D < V → hon V (D + 1) ns = true →
    noZero (jl V (D + 1) ns) = true → hon V D ns = true ∧ noZero (jl V D ns) = true
  | [], V, D, _, _, _ => ⟨rfl, rfl⟩
  | n :: ns, V, D, hD, h1, h2 => by
    have hw : V - (D + 1) = (V - D) - 1 := by omega
    simp only [jl, hon, noZero, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
    rw [hw] at h1 h2
    by_cases h3 : (V - D) % 3 = 0
    · have e1 : (V - D - 1) % 3 = 2 := by omega
      have e2 : V / 3 - (V - D - 1) / 3 = (V / 3 - (V - D) / 3) + 1 := by omega
      rw [e1, e2] at h2; rw [e2] at h1
      have hc : V / 3 - (V - D) / 3 < V / 3 := by omega
      obtain ⟨b1, b2⟩ := jl_back ns (V / 3) _ hc h1.2 h2.2
      refine ⟨⟨by omega, b1⟩, ?_, b2⟩
      simp [h3]; omega
    · have e1 : (V - D - 1) % 3 = (V - D) % 3 - 1 := by omega
      have e2 : (V - D - 1) / 3 = (V - D) / 3 := by omega
      rw [e1, e2] at h2; rw [e2] at h1
      refine ⟨h1, ?_, h2.2⟩
      simp; omega

theorem sstep_of_bounce {G G' : List (Nat × Nat)} (h : bounceM 0 G = .next 1 G') : sstep G = some G' := by
  simp [sstep, h, strip]

/-- **`D` arrivals at once.**  `T` is the end of the list: if the counter does not run off the end
(`V < 3 ^ ns.length`), anything; otherwise the two empty groups of an A phase, and the counter wraps. -/
theorem jump_ssteps (ns : List Nat) (V : Nat) (T : List (Nat × Nat))
    (hT : V < 3 ^ ns.length ∨ T = [(0, 0), (0, 0)]) :
    ∀ D, D ≤ V → hon V D ns = true → noZero (jl V D ns) = true → ssteps D (jl V 0 ns ++ T) (jl V D ns ++ T) := by
  intro D
  induction D with
  | zero => intro _ _ _; exact .refl _
  | succ D ih =>
    intro hD h1 h2
    obtain ⟨b1, b2⟩ := jl_back ns V D (by omega) h1 h2
    refine ssteps_snoc (ih (by omega) b1 b2) ?_
    rcases jl_step ns V D (by omega) b2 h2 with ⟨ms, e, n, R, a1, a2, a3⟩ | ⟨ms, a1, a2, a3⟩
    · apply sstep_of_bounce
      rw [a1, a2, List.append_assoc, List.cons_append, bounce_dec 0 ms e n (R ++ T) a3]
      simp
    · rcases hT with hV | rfl
      · exfalso
        have h4 : 0 < V - D := by omega
        have h5 : V - D < 3 ^ ns.length := by omega
        have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero a3) h5
        omega
      · apply sstep_of_bounce
        rw [a1, a2, bounce_wrap]

/-! ## Whole rounds at once -/

/-- The block lengths after the decrements of a round, when every digit was 2: group `i` with `q` groups right of
it was passed `3^q - 1` times. -/
def zl : List Nat → List Nat
  | [] => []
  | c :: cs => (c - (3 ^ cs.length - 1)) :: zl cs

/-- `K` rounds: a group with `q ≥ 1` groups right of it loses `3^q` per round, the last group 2. -/
def subK (K : Nat) : List Nat → List Nat
  | [] => []
  | [c] => [c - 2 * K]
  | c :: c2 :: cs => (c - K * 3 ^ (cs.length + 1)) :: subK K (c2 :: cs)

/-- Every group holds at least `K` rounds' worth. -/
def okK (K : Nat) : List Nat → Bool
  | [] => true
  | [c] => decide (2 * K ≤ c)
  | c :: c2 :: cs => decide (K * 3 ^ (cs.length + 1) ≤ c) && okK K (c2 :: cs)

theorem pow3_pos (k : Nat) : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by omega)

theorem jl_twos : ∀ cs : List Nat, jl (3 ^ cs.length - 1) 0 cs = cs.map (fun c => (2, c))
  | [] => rfl
  | c :: cs => by
    have hp := pow3_pos cs.length
    have e1 : (3 ^ (cs.length + 1) - 1) % 3 = 2 := by rw [Nat.pow_succ]; omega
    have e2 : (3 ^ (cs.length + 1) - 1) / 3 = 3 ^ cs.length - 1 := by rw [Nat.pow_succ]; omega
    simp only [jl, List.length_cons, Nat.sub_zero, e1, e2, Nat.sub_self, List.map_cons]
    rw [jl_twos cs]

theorem jl_zeros : ∀ cs : List Nat, jl (3 ^ cs.length - 1) (3 ^ cs.length - 1) cs = (zl cs).map (fun c => (0, c))
  | [] => rfl
  | c :: cs => by
    have hp := pow3_pos cs.length
    have e2 : (3 ^ (cs.length + 1) - 1) / 3 = 3 ^ cs.length - 1 := by rw [Nat.pow_succ]; omega
    simp only [jl, List.length_cons, Nat.sub_self, Nat.zero_mod, Nat.zero_div, Nat.sub_zero, e2, zl,
      List.map_cons]
    rw [jl_zeros cs]

theorem hon_round : ∀ cs : List Nat, okK 1 cs = true → hon (3 ^ cs.length - 1) (3 ^ cs.length - 1) cs = true
  | [] => fun _ => rfl
  | [c] => fun h => by simp [hon, okK] at h ⊢
  | c :: c2 :: cs => fun h => by
    have hp := pow3_pos (cs.length + 1)
    have e2 : (3 ^ (cs.length + 1 + 1) - 1) / 3 = 3 ^ (cs.length + 1) - 1 := by
      rw [Nat.pow_succ 3 (cs.length + 1)]; omega
    simp only [okK, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := hon_round (c2 :: cs) h.2
    simp only [List.length_cons] at ih
    have key : hon (3 ^ (c :: c2 :: cs).length - 1) (3 ^ (c :: c2 :: cs).length - 1) (c :: c2 :: cs) =
        (decide ((3 ^ (cs.length + 1 + 1) - 1) / 3 - 0 ≤ c) &&
          hon ((3 ^ (cs.length + 1 + 1) - 1) / 3) ((3 ^ (cs.length + 1 + 1) - 1) / 3 - 0) (c2 :: cs)) := by
      simp only [List.length_cons]; rw [hon]; simp
    rw [key, e2, Nat.sub_zero]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, ih⟩

/-- After the decrements of a round: the passed lengths `A ++ [k]` (all groups at least 1 long, the last at least 2)
and what the end of the round leaves. -/
theorem zl_split : ∀ cs : List Nat, cs ≠ [] → okK 1 cs = true →
    (zl cs).all (fun c => decide (1 ≤ c)) = true ∧
    ∃ A k, (zl cs).map (fun c => c - 1) = A ++ [k] ∧ 1 ≤ k ∧ A ++ [k - 1] = subK 1 cs
  | [], h, _ => absurd rfl h
  | [c], _, h => by
    simp [okK] at h
    refine ⟨by simp [zl]; omega, [], c - 1, by simp [zl], by omega, by simp [subK]; omega⟩
  | c :: c2 :: cs, _, h => by
    simp only [okK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, A, k, e1, e2, e3⟩ := zl_split (c2 :: cs) (by simp) h.2
    have hp := pow3_pos (cs.length + 1)
    refine ⟨?_, (c - 3 ^ (cs.length + 1)) :: A, k, ?_, e2, ?_⟩
    · simp only [zl, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
      exact ⟨by simp only [List.length_cons]; omega, h1⟩
    · simp only [zl, List.map_cons, List.length_cons] at e1 ⊢
      rw [e1]; simp; omega
    · simp only [subK, List.cons_append, List.length_cons]
      rw [e3]; simp

/-- The end of a round: the borrow runs off the end (a new front group, which is not part of `S`, and an empty
group at the end), then the empty group at the end is used up and every group is passed once more. -/
theorem round_end (A : List Nat) (k : Nat) (hk : 1 ≤ k) :
    ssteps 2 ((A ++ [k]).map (fun m => (0, m + 1))) ((A ++ [k - 1]).map (fun m => (2, m))) := by
  have s1 : sstep ((A ++ [k]).map (fun m => (0, m + 1))) = some ((A ++ [k - 1]).map (fun m => (0, m + 1)) ++ [(0, 0)]) := by
    have : bounceM 0 ((A ++ [k]).map (fun m => (0, m + 1)) ++ []) = .next 0
        ((1, 1) :: A.map (fun m => (0, m + 1)) ++ [(0, k), (0, 0)]) := by
      unfold bounceM
      rw [norm_pass, norm_stop _ _ _ (by simp [stops])]
      simp [term]
    rw [List.append_nil] at this
    simp only [sstep, this, strip, ite_true, List.tail_cons]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp
  have s2 : sstep ((A ++ [k - 1]).map (fun m => (0, m + 1)) ++ [(0, 0)]) = some ((A ++ [k - 1]).map (fun m => (2, m))) := by
    apply sstep_of_bounce
    unfold bounceM
    rw [norm_pass, norm_stop _ _ _ (by simp [stops])]
    simp [term]
  exact .cons s1 (.cons s2 (.refl _))

/-- **One round** of the right part on its own, when every digit is 2. -/
theorem round_ssteps (cs : List Nat) (hne : cs ≠ []) (h : okK 1 cs = true) :
    ssteps (3 ^ cs.length + 1) (cs.map (fun c => (2, c))) ((subK 1 cs).map (fun c => (2, c))) := by
  have hp := pow3_pos cs.length
  obtain ⟨hz, A, k, e1, e2, e3⟩ := zl_split cs hne h
  have hj := jump_ssteps cs (3 ^ cs.length - 1) [] (Or.inl (by omega)) (3 ^ cs.length - 1) (Nat.le_refl _)
    (hon_round cs h) (by
      rw [jl_zeros]
      simp only [noZero, List.all_map, List.all_eq_true, Function.comp_apply] at hz ⊢
      intro c hc; have := hz c hc; simp at this ⊢; omega)
  rw [List.append_nil, List.append_nil, jl_twos, jl_zeros] at hj
  have hzm : (zl cs).map (fun c => (0, c)) = (A ++ [k]).map (fun m => (0, m + 1)) := by
    rw [← e1, List.map_map]
    apply List.map_congr_left
    intro c hc
    simp only [List.all_eq_true, decide_eq_true_eq] at hz
    have := hz c hc
    simp; omega
  rw [hzm] at hj
  have := ssteps_trans hj (round_end A k e2)
  rw [e3] at this
  rwa [show 3 ^ cs.length - 1 + 2 = 3 ^ cs.length + 1 by omega] at this

theorem subK_zero : ∀ cs : List Nat, subK 0 cs = cs
  | [] => rfl
  | [c] => by simp [subK]
  | c :: c2 :: cs => by simp only [subK, Nat.zero_mul, Nat.sub_zero]; rw [subK_zero (c2 :: cs)]

theorem subK_succ (K : Nat) : ∀ cs : List Nat, subK 1 (subK K cs) = subK (K + 1) cs
  | [] => rfl
  | [c] => by simp [subK]; omega
  | c :: c2 :: cs => by
    have ih := subK_succ K (c2 :: cs)
    have hl : ∀ K, (subK K (c2 :: cs)).length = cs.length + 1 := by
      intro K
      clear ih
      induction cs generalizing c2 with
      | nil => simp [subK]
      | cons c3 cs ih2 => simp [subK, ih2]
    obtain ⟨c2', cs', e⟩ : ∃ c2' cs', subK K (c2 :: cs) = c2' :: cs' := by
      cases h : subK K (c2 :: cs) with
      | nil => have := hl K; rw [h] at this; simp at this
      | cons a l => exact ⟨a, l, rfl⟩
    have hl' : cs'.length = cs.length := by have := hl K; rw [e] at this; simpa using this
    simp only [subK]
    rw [e, subK, hl', ← e, ih]
    congr 1
    rw [Nat.sub_sub, Nat.add_mul, Nat.one_mul]

theorem okK_step (K : Nat) : ∀ cs : List Nat, okK (K + 1) cs = true → okK K cs = true ∧ okK 1 (subK K cs) = true
  | [] => fun _ => ⟨rfl, rfl⟩
  | [c] => fun h => by simp [okK, subK] at h ⊢; omega
  | c :: c2 :: cs => fun h => by
    simp only [okK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨i1, i2⟩ := okK_step K (c2 :: cs) h.2
    refine ⟨?_, ?_⟩
    · simp only [okK, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by rw [Nat.add_mul] at h; omega, i1⟩
    · have hl : ∀ K, (subK K (c2 :: cs)).length = cs.length + 1 := by
        intro K
        clear i1 i2 h
        induction cs generalizing c2 with
        | nil => simp [subK]
        | cons c3 cs ih2 => simp [subK, ih2]
      obtain ⟨c2', cs', e⟩ : ∃ c2' cs', subK K (c2 :: cs) = c2' :: cs' := by
        cases h : subK K (c2 :: cs) with
        | nil => have := hl K; rw [h] at this; simp at this
        | cons a l => exact ⟨a, l, rfl⟩
      have hl' : cs'.length = cs.length := by have := hl K; rw [e] at this; simpa using this
      simp only [subK]
      rw [e, okK, hl', ← e]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, i2⟩
      rw [Nat.add_mul] at h; omega

theorem subK_length (K : Nat) : ∀ cs : List Nat, (subK K cs).length = cs.length
  | [] => rfl
  | [c] => rfl
  | c :: c2 :: cs => by simp only [subK, List.length_cons]; rw [subK_length K (c2 :: cs)]; simp

/-- **`K` rounds at once.** -/
theorem rounds_ssteps (cs : List Nat) (hne : cs ≠ []) :
    ∀ K, okK K cs = true → ssteps (K * (3 ^ cs.length + 1)) (cs.map (fun c => (2, c))) ((subK K cs).map (fun c => (2, c)))
  | 0, _ => by rw [subK_zero, Nat.zero_mul]; exact .refl _
  | K + 1, h => by
    obtain ⟨h1, h2⟩ := okK_step K cs h
    have a := rounds_ssteps cs hne K h1
    have hne' : subK K cs ≠ [] := by
      intro e; have := subK_length K cs; rw [e] at this; simp at this; exact hne (List.eq_nil_of_length_eq_zero this.symm)
    have b := round_ssteps (subK K cs) hne' h2
    rw [subK_length, subK_succ] at b
    have := ssteps_trans a b
    rwa [show K * (3 ^ cs.length + 1) + (3 ^ cs.length + 1) = (K + 1) * (3 ^ cs.length + 1) by rw [Nat.succ_mul]] at this

/-! ## The checker -/

/-- The value of the digits, least significant first. -/
def value : List (Nat × Nat) → Nat
  | [] => 0
  | (d, _) :: G => d + 3 * value G

/-- How many plain decrements can be done at once (`jump` of `py/model.py`): before the `n`-th pass of a group of
length `n`, and before the digit of an empty group reaches 0.  `Lp` is the value of the digits before the group,
`p` its place value.  (The checker verifies whatever this proposes.) -/
def jd : Nat → Nat → List (Nat × Nat) → Option Nat
  | _, _, [] => none
  | Lp, p, (d, n) :: G =>
    let L1 := Lp + d * p
    let ev := if 1 ≤ n then L1 + 1 + (n - 1) * (3 * p)
      else if 1 ≤ d then min (L1 + 1) (Lp + 1 + (d - 1) * p) else L1 + 1
    match jd L1 (3 * p) G with
    | none => some (ev - 1)
    | some b => some (min (ev - 1) b)

/-- The number of empty groups at the end. -/
def trailZ (S : List (Nat × Nat)) : Nat := (S.reverse.takeWhile (fun g => g == (0, 0))).length

/-- `D` decrements at once, checked: always `ssteps D S S'` (`jumpCheck_sound`; `D = 0` when a check fails). -/
def jumpCheck (S T : List (Nat × Nat)) (ns : List Nat) (V D : Nat) : Nat × List (Nat × Nat) :=
  if 0 < D ∧ jl V 0 ns ++ T = S ∧ D ≤ V ∧ hon V D ns = true ∧ noZero (jl V D ns) = true ∧
      (T = [(0, 0), (0, 0)] ∨ V < 3 ^ ns.length) then (D, jl V D ns ++ T) else (0, S)

theorem jumpCheck_sound (S T : List (Nat × Nat)) (ns : List Nat) (V D : Nat) :
    ssteps (jumpCheck S T ns V D).1 S (jumpCheck S T ns V D).2 := by
  unfold jumpCheck
  split
  · rename_i hc
    obtain ⟨-, e, hD, h1, h2, hk⟩ := hc
    have := jump_ssteps _ _ _ hk.symm _ hD h1 h2
    rwa [e] at this
  · exact .refl _

/-- The jump `py/model.py` would make (the end of the list `T`: its empty groups; with two of them the counter
wraps). -/
def tryJump (S : List (Nat × Nat)) : Nat × List (Nat × Nat) :=
  let k := trailZ S
  let H := S.take (S.length - k)
  let V0 := value H
  let b := jd 0 1 H
  let D := if k = 2 then b.getD 0 else (match b with | none => V0 | some b => min V0 b)
  let V := if k = 2 then V0 + (D + 1) * 3 ^ H.length else V0
  jumpCheck S (List.replicate k (0, 0)) (H.map Prod.snd) V D

theorem tryJump_sound (S : List (Nat × Nat)) : ssteps (tryJump S).1 S (tryJump S).2 :=
  jumpCheck_sound _ _ _ _ _

/-- At most `K` rounds for every group. -/
def minK : List Nat → Nat
  | [] => 0
  | [c] => c / 2
  | c :: c2 :: cs => min (c / 3 ^ (cs.length + 1)) (minK (c2 :: cs))

/-- Whole rounds, checked (`tryRound_sound`). -/
def tryRound (S : List (Nat × Nat)) : Nat × List (Nat × Nat) :=
  let cs := S.map Prod.snd
  let K := minK cs
  if cs ≠ [] ∧ cs.map (fun c => (2, c)) = S ∧ 0 < K ∧ okK K cs = true then
    (K * (3 ^ cs.length + 1), (subK K cs).map (fun c => (2, c)))
  else (0, S)

theorem tryRound_sound (S : List (Nat × Nat)) : ssteps (tryRound S).1 S (tryRound S).2 := by
  unfold tryRound
  simp only
  split
  · rename_i hc
    obtain ⟨hne, e, -, hk⟩ := hc
    have := rounds_ssteps _ hne _ hk
    rwa [e] at this
  · exact .refl _

/-- **One move of the checker**: whole rounds if it can, else a jump, else a single bounce; `B` is the budget of
arrivals left. -/
def move (B : Nat) (S : List (Nat × Nat)) : Option (Nat × List (Nat × Nat)) :=
  match tryRound S with
  | (D, S') =>
    if 0 < D ∧ D ≤ B then some (B - D, S') else
    match tryJump S with
    | (D, S') =>
      if 0 < D ∧ D ≤ B then some (B - D, S') else
      match sstep S with
      | some S' => if 1 ≤ B then some (B - 1, S') else none
      | none => none

theorem move_sound (B : Nat) (S : List (Nat × Nat)) (B' : Nat) (S' : List (Nat × Nat))
    (h : move B S = some (B', S')) (hr : reach B' S') : reach B S := by
  unfold move at h
  have hR := tryRound_sound S
  have hJ := tryJump_sound S
  revert hR hJ h
  generalize tryRound S = R
  generalize tryJump S = J
  obtain ⟨D1, S1⟩ := R
  obtain ⟨D2, S2⟩ := J
  intro h hR hJ
  simp only at h hR hJ
  split at h
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have := reach_of_ssteps hR hr
    rwa [Nat.sub_add_cancel hc.2] at this
  · split at h
    · rename_i _ hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have := reach_of_ssteps hJ hr
      rwa [Nat.sub_add_cancel hc.2] at this
    · split at h
      · rename_i S3 hs
        split at h
        · rename_i hb
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          have := reach.step hs hr
          rwa [Nat.sub_add_cancel hb] at this
        · cases h
      · cases h

/-- Up to `f` moves, stopping at a free tail. -/
def moves : Nat → Nat → List (Nat × Nat) → Option (Nat × List (Nat × Nat))
  | 0, B, S => some (B, S)
  | f + 1, B, S =>
    if freeS S = true then some (B, S) else
    match move B S with
    | some (B', S') => moves f B' S'
    | none => none

theorem moves_sound : ∀ (f B : Nat) (S : List (Nat × Nat)) (B' : Nat) (S' : List (Nat × Nat)),
    moves f B S = some (B', S') → reach B' S' → reach B S
  | 0, B, S, B', S', h, hr => by
    simp only [moves, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact hr
  | f + 1, B, S, B', S', h, hr => by
    unfold moves at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact hr
    · split at h
      · rename_i B1 S1 hm
        exact move_sound B S B1 S1 hm (moves_sound f B1 S1 B' S' h hr)
      · cases h

end H40361
