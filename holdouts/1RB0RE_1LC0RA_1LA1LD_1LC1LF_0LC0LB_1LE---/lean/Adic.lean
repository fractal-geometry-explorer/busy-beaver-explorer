import MapG

/-!
# What the halting question depends on: the base-3 digits of M (9 December 2026)

`halts_iff` (`MapG.lean`) reduces the machine to the orbit of `phiG` from PS(9, []).  This file shows that the
orbit is a 3-adic object and that no finite amount of it decides the question.

* `phiG_shift`: adding 3t ones to a phase start adds 8t ones to the next one and changes nothing else (same tail,
  same halt).  So which tail comes next depends only on the tail and on M mod 3, and the next M is (8M + c)/3 with
  c depending only on (M mod 3, tail).
* `orbG_shift`: n phases from M + 3^n t follow the orbit from M exactly, with 8^n t more ones at the end.  So the
  first n phases (their tails, and whether they halt) depend only on M mod 3^n.
* `steer`: if some phase start with tail T halts after L phases, then so does one in every class M + c t (c not a
  multiple of 3): each residue M mod 3 can be chosen in turn.
* `halts_A`: an explicit A (171 bits) with PS(A, []) halting after 108 phases (the fewest from the empty tail); the
  kernel evaluates the orbit.
* **`dense`**: for every phase start (M₀, T₀) with M₀ ≥ 5 and every n there is an M ≡ M₀ (mod 3^n) whose orbit
  halts.  With M₀ = 9: every finite stretch of the orbit of PS(9, []) — however many phases are computed — is also
  the start of a halting orbit.  So computing phases can only ever find a halt, never exclude one; non-halting
  would need a property of the number 9 itself (of all its base-3 digits under the map), like the Collatz problem.

Kernel only (no `native_decide`).
-/

namespace H103424

/-- Add d ones to a phase start; halt and fail unchanged. -/
def Out.shift (d : Nat) : Out → Out
  | .ps M T => .ps (M + d) T
  | o => o

theorem Out.shift_add (a b : Nat) (o : Out) : (o.shift a).shift b = o.shift (a + b) := by
  cases o <;> simp [Out.shift, Nat.add_assoc]

theorem Out.shift_halt {d : Nat} {o : Out} : o.shift d = .halt ↔ o = .halt := by
  cases o <;> simp [Out.shift]

/-! ## One phase -/

theorem endOnes_shift (k d j : Nat) (hk : 2 ≤ k) :
    endOnes (k + d) j = (endOnes k j).map fun p => (p.1 + 2 * d, p.2) := by
  cases j with
  | zero =>
    have h1 : 2 ≤ k + d := by omega
    simp only [endOnes, h1, hk, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    omega
  | succ j => simp only [endOnes, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]; omega

theorem endTwo_shift (k d j : Nat) (hk : 2 ≤ k) :
    endTwo (k + d) j = (endTwo k j).map fun p => (p.1 + 2 * d, p.2) := by
  cases j with
  | zero =>
    have h1 : 1 ≤ k + d := by omega
    have h2 : 1 ≤ k := by omega
    simp only [endTwo, h1, h2, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    omega
  | succ j => simp only [endTwo, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]; omega

theorem end2r_shift (k d j : Nat) (r : List Nat) (hk : 2 ≤ k) :
    end2r (k + d) j r = (end2r k j r).map fun p => (p.1 + 2 * d, p.2) := by
  match r with
  | [] => exact endOnes_shift k d j hk
  | [0] => exact endOnes_shift k d j hk
  | 0 :: y :: R => simp only [end2r, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]; omega
  | [2] => exact endTwo_shift k d j hk
  | 2 :: y :: R =>
    simp only [end2r]
    split
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]; omega
    · rfl
  | (x + 3) :: R =>
    simp only [end2r, show 3 ≤ x + 3 by omega, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq,
      and_true]
    omega
  | 1 :: R =>
    simp only [end2r, show ¬ 3 ≤ 1 by omega, ↓reduceIte, Option.map_none]

theorem end2_shift (k d : Nat) (T : List Nat) (hk : 2 ≤ k) :
    end2 (k + d) T = (end2 k T).map fun p => (p.1 + 2 * d, p.2) :=
  end2r_shift k d _ _ hk

theorem localEnd_shift (k d : Nat) (T : List Nat) (hk : 3 ≤ k) :
    localEnd (k + d) T = (localEnd k T).shift (2 * d) := by
  have h1 : ¬ k + d < 3 := by omega
  have h2 : ¬ k < 3 := by omega
  unfold localEnd
  simp only [h1, h2, ↓reduceIte]
  split <;> simp only [Out.shift, Out.ps.injEq, and_true] <;> omega

theorem end2G_shift (k d : Nat) (T : List Nat) (hk : 3 ≤ k) :
    end2G (k + d) T = (end2G k T).shift (2 * d) := by
  unfold end2G
  rw [end2_shift k d T (by omega)]
  cases end2 k T with
  | some p => rfl
  | none => exact localEnd_shift k d T hk

theorem dEndG_shift (d : Nat) : ∀ (T : List Nat) (k m : Nat), 3 ≤ k →
    dEndG (k + d) m T = (dEndG k m T).shift (2 * d)
  | [], k, 0, _ => by simp only [dEndG, Out.shift, Out.ps.injEq, and_true]; omega
  | u :: R, k, 0, _ => by simp only [dEndG, Out.shift, Out.ps.injEq, and_true]; omega
  | [], k, 1, _ => by simp only [dEndG, Out.shift, Out.ps.injEq, and_true]; omega
  | u :: R, k, 1, hk => by
    simp only [dEndG]
    rw [show k + d + 1 + 4 * (u / 3) = (k + 1 + 4 * (u / 3)) + d by omega]
    exact dEndG_shift d R _ _ (by omega)
  | T, k, 2, hk => by cases T <;> exact end2G_shift k d _ hk
  | [], k, m + 3, _ => rfl
  | _ :: _, k, m + 3, _ => rfl

theorem trimOut_shift (d : Nat) (o : Out) : trimOut (o.shift d) = (trimOut o).shift d := by
  cases o <;> rfl

/-- **Adding 3t ones to a phase start adds 8t ones to the next one** (same tail, same halt). -/
theorem phiG_shift (M t : Nat) (T : List Nat) (hM : 5 ≤ M) :
    phiG (M + 3 * t, T) = (phiG (M, T)).shift (8 * t) := by
  unfold phiG
  have h1 : ¬ M + 3 * t < 5 := by omega
  have h2 : ¬ M < 5 := by omega
  simp only [h1, h2, ↓reduceIte]
  have e1 : (M + 3 * t - 5) / 3 = (M - 5) / 3 + t := by omega
  have e2 : (M + 3 * t - 5) % 3 = (M - 5) % 3 := by omega
  rw [e1, e2, show 5 + 4 * ((M - 5) / 3 + t) = (5 + 4 * ((M - 5) / 3)) + 4 * t by omega,
    dEndG_shift (4 * t) T _ _ (by omega), trimOut_shift, show 2 * (4 * t) = 8 * t by omega]

/-! ## Many phases -/

/-- The orbit unfolded at the first phase instead of the last. -/
theorem orbG_succ' (s : Nat × List Nat) (n : Nat) :
    orbG s (n + 1) = match phiG s with
      | .ps M T => orbG (M, T) n
      | o => o := by
  induction n generalizing s with
  | zero =>
    show (match orbG s 0 with | .ps M T => phiG (M, T) | o => o) = _
    cases e : phiG s <;> simp [orbG, e]
  | succ n ih =>
    show (match orbG s (n + 1) with | .ps M T => phiG (M, T) | o => o) = _
    rw [ih s]
    cases e : phiG s with
    | ps M T => rfl
    | halt => rfl
    | fail => rfl

/-- Orbits compose. -/
theorem orbG_add (s : Nat × List Nat) (a b : Nat) :
    orbG s (a + b) = match orbG s a with
      | .ps M T => orbG (M, T) b
      | o => o := by
  induction b with
  | zero => cases e : orbG s a <;> simp [orbG]
  | succ b ih =>
    show (match orbG s (a + b) with | .ps M T => phiG (M, T) | o => o) = _
    rw [ih]
    cases e : orbG s a with
    | ps M T => rfl
    | halt => rfl
    | fail => rfl

/-- **n phases from M + 3^n t follow the orbit from M**, with 8^n t more ones. -/
theorem orbG_shift : ∀ (n M t : Nat) (T : List Nat), 5 ≤ M →
    orbG (M + 3 ^ n * t, T) n = (orbG (M, T) n).shift (8 ^ n * t)
  | 0, M, t, T, _ => by simp [orbG, Out.shift]
  | n + 1, M, t, T, hM => by
    rw [orbG_succ', orbG_succ', show 3 ^ (n + 1) * t = 3 * (3 ^ n * t) by
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ n) 3, Nat.mul_assoc], phiG_shift M _ T hM]
    have hg := phiG_good M T hM
    cases e : phiG (M, T) with
    | ps M' T' =>
      rw [e] at hg
      show orbG (M' + 8 * (3 ^ n * t), T') n = (orbG (M', T') n).shift (8 ^ (n + 1) * t)
      rw [show 8 * (3 ^ n * t) = 3 ^ n * (8 * t) by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm 8 (3 ^ n)],
        orbG_shift n M' (8 * t) T' hg,
        show 8 ^ n * (8 * t) = 8 ^ (n + 1) * t by rw [Nat.pow_succ, Nat.mul_assoc]]
    | halt => rfl
    | fail => rfl

/-! ## Steering the residues -/

/-- Some t < 3 puts M + c t in any residue class mod 3, if 3 does not divide c. -/
theorem pick (M c A : Nat) (hc : c % 3 ≠ 0) : ∃ t, t < 3 ∧ (M + c * t) % 3 = A % 3 := by
  have h1 : (M + c * 1) % 3 = (M % 3 + c % 3) % 3 := by omega
  have h2 : (M + c * 2) % 3 = (M % 3 + 2 * (c % 3)) % 3 := by omega
  have hc' : c % 3 = 1 ∨ c % 3 = 2 := by omega
  have hM : M % 3 = 0 ∨ M % 3 = 1 ∨ M % 3 = 2 := by omega
  have hA : A % 3 = 0 ∨ A % 3 = 1 ∨ A % 3 = 2 := by omega
  rcases hc' with hc' | hc' <;> rcases hM with hM | hM | hM <;> rcases hA with hA | hA | hA <;>
    first
    | exact ⟨0, by decide, by omega⟩
    | exact ⟨1, by decide, by omega⟩
    | exact ⟨2, by decide, by omega⟩

/-- Two phase starts with the same M mod 3 and the same tail: the next phases differ by a shift. -/
theorem phiG_same (M M' : Nat) (T : List Nat) (hM : 5 ≤ M) (hM' : 5 ≤ M') (h : M % 3 = M' % 3) :
    (M ≤ M' ∧ phiG (M', T) = (phiG (M, T)).shift (8 * ((M' - M) / 3))) ∨
    (M' ≤ M ∧ phiG (M, T) = (phiG (M', T)).shift (8 * ((M - M') / 3))) := by
  by_cases hle : M ≤ M'
  · left
    refine ⟨hle, ?_⟩
    have e : M' = M + 3 * ((M' - M) / 3) := by omega
    conv => lhs; rw [e]
    exact phiG_shift M _ T hM
  · right
    refine ⟨by omega, ?_⟩
    have e : M = M' + 3 * ((M - M') / 3) := by omega
    conv => lhs; rw [e]
    exact phiG_shift M' _ T hM'

theorem mod3_mul8 (c : Nat) (hc : c % 3 ≠ 0) : (8 * c) % 3 ≠ 0 := by
  rw [Nat.mul_mod]; have : c % 3 < 3 := Nat.mod_lt _ (by decide)
  have h3 : c % 3 = 1 ∨ c % 3 = 2 := by omega
  rcases h3 with h | h <;> rw [h] <;> decide

/-- **Steering**: if some phase start with tail T halts after L phases, then for every M ≥ 5 and every c not
divisible by 3 some M + c t halts after L phases too (the residues are chosen one phase at a time). -/
theorem steer : ∀ (L : Nat) (T : List Nat) (A : Nat), 5 ≤ A → orbG (A, T) L = .halt →
    ∀ M c, 5 ≤ M → c % 3 ≠ 0 → ∃ t, orbG (M + c * t, T) L = .halt
  | 0, T, A, _, h, _, _, _, _ => by simp [orbG] at h
  | L + 1, T, A, hA, h, M, c, hM, hc => by
    obtain ⟨t₀, -, ht₀⟩ := pick M c A hc
    have hMt : 5 ≤ M + c * t₀ := by omega
    rw [orbG_succ'] at h
    -- the phase from M + c t₀ has the same outcome kind as the phase from A
    have hsame := phiG_same A (M + c * t₀) T hA hMt ht₀.symm
    have hg := phiG_good (M + c * t₀) T hMt
    cases e : phiG (M + c * t₀, T) with
    | fail => rw [e] at hg; exact hg.elim
    | halt =>
      refine ⟨t₀, ?_⟩
      rw [orbG_succ', e]
    | ps B T' =>
      rw [e] at hg
      -- the phase from A goes to the same tail T'
      have hA' : ∃ A', 5 ≤ A' ∧ phiG (A, T) = .ps A' T' := by
        have hgA := phiG_good A T hA
        rcases hsame with ⟨_, hs⟩ | ⟨_, hs⟩
        · rw [e] at hs
          cases e' : phiG (A, T) with
          | ps A' T'' =>
            rw [e'] at hs; simp only [Out.shift, Out.ps.injEq] at hs
            rw [e'] at hgA; exact ⟨A', hgA, by rw [hs.2]⟩
          | halt => rw [e'] at hs; cases hs
          | fail => rw [e'] at hs; cases hs
        · rw [e] at hs
          have hB : 5 ≤ B := hg
          refine ⟨B + 8 * ((A - (M + c * t₀)) / 3), by omega, ?_⟩
          rw [hs]; rfl
      obtain ⟨A', hA'5, eA⟩ := hA'
      rw [eA] at h
      obtain ⟨s, hs⟩ := steer L T' A' hA'5 h B (8 * c) hg (mod3_mul8 c hc)
      refine ⟨t₀ + 3 * s, ?_⟩
      rw [orbG_succ', show M + c * (t₀ + 3 * s) = (M + c * t₀) + 3 * (c * s) by
        rw [Nat.mul_add, ← Nat.add_assoc, Nat.mul_left_comm], phiG_shift _ _ T hMt, e]
      show orbG (B + 8 * (c * s), T') L = .halt
      rw [← Nat.mul_assoc]; exact hs

/-! ## A halting orbit from the empty tail -/

/-- A phase start with the empty tail whose orbit halts after 108 phases (the fewest possible from the empty tail
in the random-residue model's breadth-first search). Found by choosing the residues M mod 3 one phase at a time
along the shortest halting path of tails. -/
def A₀ : Nat := 1975700577069254261393123959451562008800234946348086

theorem halts_A : orbG (A₀, []) 108 = .halt := by decide

theorem trim_length : ∀ L : List Nat, (trim L).length ≤ L.length
  | [] => Nat.le_refl _
  | u :: L => by
    have ih := trim_length L
    unfold trim
    split
    · exact Nat.zero_le _
    · simp only [List.length_cons]; omega

/-- From every tail some phase start halts. -/
theorem exists_halt_len : ∀ (n : Nat) (T : List Nat), T.length ≤ n → ∃ A L, 5 ≤ A ∧ orbG (A, T) L = .halt
  | _, [], _ => ⟨A₀, 108, by decide, halts_A⟩
  | n + 1, u :: R, hl => by
    have hR : (trim R).length ≤ n := by
      have := trim_length R; simp only [List.length_cons] at hl; omega
    obtain ⟨A, L, hA, h⟩ := exists_halt_len n (trim R) hR
    -- residue 0 pops the first block: phiG (5 + 3 s, u :: R) = PS(17 + u + 8 s, trim R)
    obtain ⟨s, hs⟩ := steer L (trim R) A hA h (17 + u) 8 (by omega) (by decide)
    refine ⟨5 + 3 * s, L + 1, by omega, ?_⟩
    rw [orbG_succ', phiG_shift 5 s _ (by decide)]
    have e : phiG (5, u :: R) = .ps (17 + u) (trim R) := by
      simp only [phiG, trimOut]
      show Out.ps (2 * 5 + 7 + u) (trim R) = _
      rw [show 2 * 5 + 7 + u = 17 + u by omega]
    rw [e]
    exact hs
  | 0, _ :: _, hl => by simp at hl

theorem exists_halt (T : List Nat) : ∃ A L, 5 ≤ A ∧ orbG (A, T) L = .halt :=
  exists_halt_len T.length T (Nat.le_refl _)

theorem pow8_mod3 (n : Nat) : (8 ^ n) % 3 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ, Nat.mul_comm]; exact mod3_mul8 _ ih

/-- **Density**: for every phase start (M₀, T₀) with M₀ ≥ 5 and every n, some M ≡ M₀ (mod 3^n) has a halting
orbit.  No finite part of an orbit (and no finite set of base-3 digits of M₀) can show that it never halts. -/
theorem dense (M₀ : Nat) (T₀ : List Nat) (h : 5 ≤ M₀) (n : Nat) :
    ∃ M, M % 3 ^ n = M₀ % 3 ^ n ∧ 5 ≤ M ∧ ∃ m, orbG (M, T₀) m = .halt := by
  have hg := orbG_good M₀ T₀ h n
  cases e : orbG (M₀, T₀) n with
  | halt => exact ⟨M₀, rfl, h, n, e⟩
  | fail => rw [e] at hg; exact hg.elim
  | ps Mn Tn =>
    rw [e] at hg
    obtain ⟨A, L, hA, hL⟩ := exists_halt Tn
    obtain ⟨t, ht⟩ := steer L Tn A hA hL Mn (8 ^ n) hg (pow8_mod3 n)
    refine ⟨M₀ + 3 ^ n * t, by rw [Nat.add_mul_mod_self_left], by omega, n + L, ?_⟩
    rw [orbG_add, orbG_shift n M₀ t T₀ h, e]
    exact ht

/-- For this machine: every finite stretch of the orbit of PS(9, []) is shared by a halting orbit. -/
theorem dense9 (n : Nat) : ∃ M, M % 3 ^ n = 9 % 3 ^ n ∧ ∃ m, orbG (M, []) m = .halt := by
  obtain ⟨M, h1, -, h2⟩ := dense 9 [] (by decide) n
  exact ⟨M, h1, h2⟩

end H103424
