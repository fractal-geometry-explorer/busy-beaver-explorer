import Fast

/-! # Every move of `Fast.lean` is a run of the machine -/

namespace H40361

open TM

/-! ## Runs between counter configurations -/

def Rch (n0 : Nat) (G : List (Nat × Nat)) (n0' : Nat) (G' : List (Nat × Nat)) : Prop :=
  ∃ t, steps t (ccfg n0 G) = some (ccfg n0' G')

theorem Rch.refl (n0 : Nat) (G : List (Nat × Nat)) : Rch n0 G n0 G := ⟨0, rfl⟩

theorem Rch.trans {a b c : Nat} {A B C : List (Nat × Nat)} (h : Rch a A b B) (h' : Rch b B c C) : Rch a A c C := by
  obtain ⟨t, h⟩ := h; obtain ⟨u, h'⟩ := h'
  exact ⟨t + u, steps_seq H40361.trans h h'⟩

theorem Rch.of_bounce {a b : Nat} {A B : List (Nat × Nat)} (h : bounceM a A = .next b B) : Rch a A b B := by
  obtain ⟨t, _, h⟩ := bounceM_next h; exact ⟨t, h⟩

/-- `jump_ssteps` for the whole list, with the front block. -/
theorem jump_rch (n0 : Nat) (ns : List Nat) (V : Nat) (T : List (Nat × Nat))
    (hT : V < 3 ^ ns.length ∨ T = [(0, 0), (0, 0)]) :
    ∀ D, D ≤ V → hon V D ns = true → noZero (jl V D ns) = true → Rch n0 (jl V 0 ns ++ T) (n0 + D) (jl V D ns ++ T) := by
  intro D
  induction D with
  | zero => intro _ _ _; exact .refl _ _
  | succ D ih =>
    intro hD h1 h2
    obtain ⟨b1, b2⟩ := jl_back ns V D (by omega) h1 h2
    refine (ih (by omega) b1 b2).trans (.of_bounce ?_)
    rcases jl_step ns V D (by omega) b2 h2 with ⟨ms, e, n, R, a1, a2, a3⟩ | ⟨ms, a1, a2, a3⟩
    · rw [a1, a2, List.append_assoc, List.cons_append, bounce_dec _ ms e n (R ++ T) a3]
      simp [Nat.add_assoc]
    · rcases hT with hV | rfl
      · exfalso
        have h4 : 0 < V - D := by omega
        have h5 : V - D < 3 ^ ns.length := by omega
        have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero a3) h5
        omega
      · rw [a1, a2, bounce_wrap]; simp [Nat.add_assoc]

/-! ## Two lists end to end, and two jumps one after the other -/

theorem jl_comp : ∀ (ns : List Nat) (V D E : Nat), D ≤ E → E ≤ V →
    jl (V - D) (E - D) ((jl V D ns).map Prod.snd) = jl V E ns
  | [], _, _, _, _, _ => rfl
  | n :: ns, V, D, E, h1, h2 => by
    simp only [jl, List.map_cons]
    rw [show V - D - (E - D) = V - E by omega]
    have := jl_comp ns (V / 3) (V / 3 - (V - D) / 3) (V / 3 - (V - E) / 3) (by omega) (by omega)
    rw [show V / 3 - (V / 3 - (V - D) / 3) = (V - D) / 3 by omega,
      show V / 3 - (V - E) / 3 - (V / 3 - (V - D) / 3) = (V - D) / 3 - (V - E) / 3 by omega] at this
    rw [this, show n - (V / 3 - (V - D) / 3) - ((V - D) / 3 - (V - E) / 3) = n - (V / 3 - (V - E) / 3) by omega]

theorem hon_comp : ∀ (ns : List Nat) (V D E : Nat), D ≤ E → E ≤ V → hon V E ns = true →
    hon (V - D) (E - D) ((jl V D ns).map Prod.snd) = true
  | [], _, _, _, _, _, _ => rfl
  | n :: ns, V, D, E, h1, h2, h => by
    simp only [jl, List.map_cons, hon, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rw [show V - D - (E - D) = V - E by omega]
    have := hon_comp ns (V / 3) (V / 3 - (V - D) / 3) (V / 3 - (V - E) / 3) (by omega) (by omega) h.2
    rw [show V / 3 - (V / 3 - (V - D) / 3) = (V - D) / 3 by omega,
      show V / 3 - (V - E) / 3 - (V / 3 - (V - D) / 3) = (V - D) / 3 - (V - E) / 3 by omega] at this
    exact ⟨by omega, this⟩

/-- Every jump of a whole round or less is possible, if the whole round is. -/
theorem back_all (ns : List Nat) (V : Nat) : ∀ k, k ≤ V → hon V V ns = true → noZero (jl V V ns) = true →
    hon V (V - k) ns = true ∧ noZero (jl V (V - k) ns) = true := by
  intro k
  induction k with
  | zero => intro _ h1 h2; exact ⟨h1, h2⟩
  | succ k ih =>
    intro hk h1 h2
    obtain ⟨a, b⟩ := ih (by omega) h1 h2
    refine jl_back ns V (V - (k + 1)) (by omega) ?_ ?_ <;> rwa [show V - (k + 1) + 1 = V - k by omega]

theorem jl_val (R : Nat) (ys : List Nat) : ∀ A : List (Nat × Nat), digs A = true →
    jl (val R A) 0 (A.map Prod.snd ++ ys) = A ++ jl R 0 ys
  | [], _ => rfl
  | g :: A, h => by
    simp only [digs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, List.cons_append, jl, val, Nat.sub_zero, Nat.sub_self]
    rw [show (g.1 + 3 * val R A) / 3 = val R A by omega, show (g.1 + 3 * val R A) % 3 = g.1 by omega, jl_val R ys A h.2]

/-- What `jmp` and `low` mean. -/
theorem jmp_ok (R : Nat) (ys : List Nat) : ∀ (A : List (Nat × Nat)) (V' : Nat), digs A = true → V' ≤ val R A →
    low (val R A) A ≤ V' →
    jl (val R A) (val R A - V') (A.map Prod.snd ++ ys) = (jmp (val R A) V' A).1 ++ jl R (R - (jmp (val R A) V' A).2) ys ∧
    (jmp (val R A) V' A).2 ≤ R ∧
    (hon R (R - (jmp (val R A) V' A).2) ys = true → hon (val R A) (val R A - V') (A.map Prod.snd ++ ys) = true) ∧
    (noZero (jl R (R - (jmp (val R A) V' A).2) ys) = true →
      noZero (jl (val R A) (val R A - V') (A.map Prod.snd ++ ys)) = true)
  | [], V', _, h, _ => ⟨rfl, h, id, id⟩
  | g :: A, V', hd, h, hl => by
    simp only [digs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hd
    have e : val R (g :: A) / 3 = val R A := by simp only [val]; omega
    have hl' := hl
    simp only [low, e] at hl'
    have hq : V' / 3 ≤ val R A := by rw [← e]; omega
    have hw : low (val R A) A ≤ V' / 3 := by split at hl' <;> omega
    obtain ⟨a1, a2, a3, a4⟩ := jmp_ok R ys A (V' / 3) hd.2 hq hw
    have e2 : val R (g :: A) - (val R (g :: A) - V') = V' := by omega
    simp only [jmp, List.map_cons, List.cons_append, jl, hon, noZero, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, e, e2]
    simp only [noZero] at a4
    refine ⟨by rw [a1], a2, fun x => ⟨?_, a3 x⟩, fun x => ⟨?_, a4 x⟩⟩
    · split at hl' <;> omega
    · simp only [bne_iff_ne, ne_eq, Prod.mk.injEq, not_and]
      split at hl' <;> omega

/-! ## A group that runs out -/

theorem merge_shape : ∀ (A : List (Nat × Nat)) (k : Nat) (A' : List (Nat × Nat)), merge A = some (k, A') →
    ∃ (ms : List Nat) (n : Nat) (R : List (Nat × Nat)), A = ms.map (fun m => (0, m + 1)) ++ (1, 0) :: (1, n) :: R ∧
      ((ms = [] ∧ k = n + 2 ∧ A' = R) ∨
        ∃ ms' m, ms = ms' ++ [m] ∧ k = 1 ∧ A' = ms'.map (fun m => (2, m)) ++ (2, m + 1 + n) :: R) := by
  intro A
  fun_induction merge A with
  | case1 n A => intro k A' h; cases h; exact ⟨[], n, A, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | case2 m n A => intro k A' h; cases h; exact ⟨[m], n, A, rfl, .inr ⟨[], m, rfl, rfl, rfl⟩⟩
  | case3 m A hne ih =>
    intro k A' h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨k1, A1⟩, h1, h2⟩ := h
    cases h2
    obtain ⟨ms, n, R, e1, e2⟩ := ih _ _ h1
    refine ⟨m :: ms, n, R, by simp [e1], .inr ?_⟩
    rcases e2 with ⟨rfl, _, _⟩ | ⟨ms', m', rfl, rfl, rfl⟩
    · exact absurd e1 (by intro e; exact hne _ _ e)
    · exact ⟨m :: ms', m', rfl, rfl, by simp⟩
  | case4 => intro k A' h; cases h

theorem merge_bounce {A : List (Nat × Nat)} {k : Nat} {A' : List (Nat × Nat)} (h : merge A = some (k, A')) (n0 : Nat)
    (Y : List (Nat × Nat)) : bounceM n0 (A ++ Y) = .next (n0 + k) (A' ++ Y) := by
  obtain ⟨ms, n, R, rfl, e⟩ := merge_shape A k A' h
  unfold bounceM
  rw [List.append_assoc, norm_pass, List.cons_append, norm_stop _ _ _ (by simp [stops])]
  simp only [List.append_nil, List.reverse_reverse, term, List.cons_append]
  rcases e with ⟨rfl, rfl, rfl⟩ | ⟨ms', m, rfl, rfl, rfl⟩
  · simp [afterDec]; omega
  · simp [afterDec]

/-! ## The states of the program -/

/-- The groups behind `A`. -/
def Sk.back (s : Sk) : List (Nat × Nat) := jl (s.P - 1) (s.P - 1 - s.R) (subK s.K (s.cs.map Prod.fst))

def Sk.list (s : Sk) : List (Nat × Nat) := s.A ++ s.back

def Go (s s' : Sk) : Prop := Rch s.n0 s.list s'.n0 s'.list

/-- Every group of the list lasts the number of rounds noted. -/
def okc : List (Nat × Nat) → Prop
  | [] => True
  | c :: cs => okK c.2 (c.1 :: cs.map Prod.fst) = true ∧ okc cs

structure Inv (s : Sk) : Prop where
  hP : s.P = 3 ^ s.cs.length
  hR : s.R < s.P
  hc : okc s.cs

theorem okK_mono {j : Nat} {cs : List Nat} : ∀ {k : Nat}, okK k cs = true → j ≤ k → okK j cs = true := by
  intro k
  induction k with
  | zero => intro h hj; rwa [show j = 0 by omega]
  | succ k ih =>
    intro h hj
    rcases Nat.lt_or_ge k j with h1 | h1
    · rwa [show j = k + 1 by omega]
    · exact ih (okK_step k cs h).1 h1

theorem back_nil {s : Sk} (h : s.cs = []) : s.back = [] := by simp [Sk.back, h, subK, jl]

theorem popS_ok {s s' : Sk} (hi : Inv s) (h : popS s = some s') : Go s s' ∧ Inv s' := by
  obtain ⟨n0, A, R, K, P, cs⟩ := s
  obtain ⟨hP, hR, hc⟩ := hi
  simp only at hP hR hc
  unfold popS at h
  split at h
  · cases h
  · rename_i c cs' hcs
    simp only at hcs
    subst hcs
    cases h
    have hp : P / 3 = 3 ^ cs'.length := by rw [hP, List.length_cons, Nat.pow_succ]; omega
    have h1 := pow3_pos cs'.length
    have h3 : P = 3 * 3 ^ cs'.length := by rw [hP, List.length_cons, Nat.pow_succ]; omega
    refine ⟨?_, ⟨hp, by simp only; omega, hc.2⟩⟩
    have key : ∀ a b : List (Nat × Nat), a = b → Rch n0 a n0 b := by rintro a _ rfl; exact .refl _ _
    refine key _ _ ?_
    simp only [Sk.list, Sk.back, List.append_assoc]
    congr 1
    cases cs' with
    | nil =>
      simp only [List.map_cons, List.map_nil, subK, jl, List.length_nil, Nat.pow_zero] at h3 ⊢
      subst h3
      rw [show 3 * 1 - 1 - (3 * 1 - 1 - R) = R by omega]
      simp
    | cons c2 cs2 =>
      simp only [List.map_cons, subK, jl, List.length_map]
      rw [show P - 1 - (P - 1 - R) = R by omega, show (P - 1) / 3 = P / 3 - 1 by omega,
        ← List.length_cons (a := c2), ← hp]
      simp

theorem pushS_ok {s : Sk} (hi : Inv s) : (pushS s).n0 = s.n0 ∧ (pushS s).list = s.list ∧ Inv (pushS s) := by
  have hs : s.n0 = s.n0 ∧ s.list = s.list ∧ Inv s := ⟨rfl, rfl, hi⟩
  obtain ⟨n0, A, R, K, P, cs⟩ := s
  obtain ⟨hP, hR, hc⟩ := hi
  simp only at hP hR hc
  unfold pushS
  split
  · rename_i h1
    simp only at h1
    split
    · rename_i c rA hA
      simp only at hA
      have hA' : A = rA.reverse ++ [(2, c)] := by rw [← List.reverse_reverse A, hA]; simp
      subst hA'
      split
      · rename_i hcs
        simp only at hcs
        subst hcs
        split
        · rename_i h2
          refine ⟨rfl, ?_, ⟨rfl, by simp, ?_⟩⟩
          · simp [Sk.list, Sk.back, subK, jl]
          · simp only [okc, List.map_nil, okK, decide_eq_true_eq, and_true]; omega
        · exact hs
      · rename_i c1 b cs' hcs
        simp only at hcs
        subst hcs
        split
        · rename_i h2
          simp only at h2
          have h3 := pow3_pos (cs'.length + 1)
          simp only [List.length_cons] at hP
          refine ⟨rfl, ?_, ⟨?_, ?_, ?_⟩⟩
          · simp only [Sk.list, Sk.back, List.append_assoc]
            congr 1
            simp only [List.map_cons, subK, List.length_map, List.cons_append, List.nil_append]
            rw [jl, show 3 * P - 1 - (3 * P - 1 - (3 * P - 1)) = 3 * P - 1 by omega, show (3 * P - 1) % 3 = 2 by omega,
              show (3 * P - 1) / 3 = P - 1 by omega, ← hP, show P - 1 - (P - 1) = 0 by omega, show P - 1 - R = 0 by omega]
            simp
          · simp only [List.length_cons]; rw [Nat.pow_succ 3 (cs'.length + 1), ← hP]; omega
          · simp only; omega
          · refine ⟨?_, hc⟩
            simp only [okK, List.map_cons, List.length_map, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨?_, okK_mono hc.1 (Nat.min_le_left _ _)⟩
            rw [← hP]
            have h5 : min b (K + c / P) * P ≤ (K + c / P) * P := Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
            have h6 : c / P * P ≤ c := Nat.div_mul_le_self c P
            rw [Nat.add_mul] at h5; omega
        · exact hs
    · exact hs
  · exact hs

theorem slow_ok {s s' : Sk} (hi : Inv s) (h : slow s = some s') : Go s s' ∧ Inv s' := by
  unfold slow at h
  split at h
  · rename_i s1 h1
    cases h; exact popS_ok hi h1
  · rename_i h1
    have hcs : s.cs = [] := by
      unfold popS at h1; split at h1
      · assumption
      · cases h1
    split at h
    · rename_i n0 A hb
      cases h
      have hi2 : Inv { s with n0 := n0, A := A } := ⟨hi.hP, hi.hR, hi.hc⟩
      obtain ⟨a1, a2, a3⟩ := pushS_ok hi2
      refine ⟨?_, a3⟩
      unfold Go
      rw [a1, a2]
      have e1 : s.list = s.A := by rw [Sk.list, back_nil hcs, List.append_nil]
      have e2 : Sk.list { s with n0 := n0, A := A } = A := by
        have := back_nil (s := { s with n0 := n0, A := A }) hcs
        simp only [Sk.list]; rw [this, List.append_nil]
      rw [e1, e2]; exact .of_bounce hb
    · cases h

theorem val_lt {R P : Nat} (h : R < P) : ∀ A : List (Nat × Nat), digs A = true → val R A < 3 ^ A.length * P
  | [], _ => by simpa [val] using h
  | g :: A, hd => by
    simp only [digs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hd
    have := val_lt h A hd.2
    simp only [val, List.length_cons, Nat.pow_succ]
    rw [show 3 ^ A.length * 3 * P = 3 * (3 ^ A.length * P) by rw [Nat.mul_comm (3 ^ A.length) 3, Nat.mul_assoc]]
    omega

theorem jumpZ_ok {s s' : Sk} (hi : Inv s) (hcs : s.cs = []) (h : jumpZ s = some s') : Go s s' ∧ Inv s' := by
  unfold jumpZ at h
  generalize s.A.reverse.dropWhile (fun g => g == (0, 0)) = rA at h
  simp only at h
  generalize s.A.length - rA.length = k at h
  generalize hr : (if k = 2 then (match rA with | g :: _ => g.2 + 1 | [] => 0) else 0) = r at h
  split at h
  · rename_i h0
    obtain ⟨h1, h2, h3⟩ := h0
    cases h
    refine ⟨?_, ⟨hi.hP, hi.hR, hi.hc⟩⟩
    unfold Go
    have e1 : s.list = rA.reverse ++ List.replicate k (0, 0) := by rw [Sk.list, back_nil hcs, List.append_nil]; exact h1
    rw [e1]
    simp only [Sk.list, Sk.back, hcs]
    obtain ⟨a1, a2, a3, a4⟩ := jmp_ok r [] rA.reverse _ h2 (Nat.le_of_lt h3) (Nat.le_refl _)
    have b := jl_val r [] rA.reverse h2
    simp only [List.append_nil, jl] at a1 a3 a4 b
    have hT : val r rA.reverse < 3 ^ (rA.reverse.map Prod.snd).length ∨ List.replicate k (0, 0) = [((0 : Nat), (0 : Nat)), (0, 0)] := by
      by_cases hk : k = 2
      · right; subst hk; rfl
      · left
        rw [ite_eq_right hk] at hr
        subst hr
        simpa using val_lt (R := 0) (P := 1) (by omega) rA.reverse h2
    have := jump_rch s.n0 _ _ _ hT _ (Nat.sub_le _ _) (a3 rfl) (a4 rfl)
    rw [a1, b] at this
    simpa [subK, jl] using this
  · cases h

/-- The groups of `back` do not run out in this round. -/
theorem back_whole {s : Sk} (hi : Inv s) (hl : live s = true) :
    hon (s.P - 1) (s.P - 1) (subK s.K (s.cs.map Prod.fst)) = true ∧
      noZero (jl (s.P - 1) (s.P - 1) (subK s.K (s.cs.map Prod.fst))) = true := by
  obtain ⟨n0, A, R, K, P, cs⟩ := s
  obtain ⟨hP, hR, hc⟩ := hi
  simp only at hP hR hc
  cases cs with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs =>
    simp only [live, decide_eq_true_eq] at hl
    simp only
    have h1 : okK 1 (subK K ((c :: cs).map Prod.fst)) = true :=
      (okK_step K _ (okK_mono hc.1 hl)).2
    have hlen : (subK K ((c :: cs).map Prod.fst)).length = (c :: cs).length := by rw [subK_length, List.length_map]
    have hne : subK K ((c :: cs).map Prod.fst) ≠ [] := by
      intro e; rw [e] at hlen; simp at hlen
    have a := hon_round _ h1
    have b := (zl_split _ hne h1).1
    rw [hlen, ← hP] at a
    refine ⟨a, ?_⟩
    have := jl_zeros (subK K ((c :: cs).map Prod.fst))
    rw [hlen, ← hP] at this
    rw [this]
    simp only [noZero, List.all_map, List.all_eq_true, Function.comp_apply] at b ⊢
    intro x hx; have := b x hx; simp at this ⊢; omega

theorem jump_ok {s : Sk} (hi : Inv s) (hl : live s = true) (hd : digs s.A = true)
    (h : low (val s.R s.A) s.A < val s.R s.A) :
    Go s { s with
      n0 := s.n0 + (val s.R s.A - low (val s.R s.A) s.A),
      A := (jmp (val s.R s.A) (low (val s.R s.A) s.A) s.A).1,
      R := (jmp (val s.R s.A) (low (val s.R s.A) s.A) s.A).2 } ∧
    (jmp (val s.R s.A) (low (val s.R s.A) s.A) s.A).2 ≤ s.R := by
  have hR := hi.hR
  let ns := subK s.K (s.cs.map Prod.fst)
  let zs := s.back.map Prod.snd
  obtain ⟨a1, a2, a3, a4⟩ := jmp_ok s.R zs s.A _ hd (Nat.le_of_lt h) (Nat.le_refl _)
  refine ⟨?_, a2⟩
  generalize (jmp (val s.R s.A) (low (val s.R s.A) s.A) s.A).2 = R' at a1 a2 a3 a4 ⊢
  obtain ⟨w1, w2⟩ := back_whole hi hl
  obtain ⟨c1, c2⟩ := back_all ns (s.P - 1) R' (by omega) w1 w2
  have e0 : s.P - 1 - (s.P - 1 - s.R) = s.R := by omega
  have e1 : s.P - 1 - R' - (s.P - 1 - s.R) = s.R - R' := by omega
  have j0 : jl s.R 0 zs = s.back := by
    have := jl_comp ns (s.P - 1) (s.P - 1 - s.R) (s.P - 1 - s.R) (Nat.le_refl _) (by omega)
    rwa [e0, Nat.sub_self] at this
  have j1 : jl s.R (s.R - R') zs = jl (s.P - 1) (s.P - 1 - R') ns := by
    have := jl_comp ns (s.P - 1) (s.P - 1 - s.R) (s.P - 1 - R') (by omega) (by omega)
    rwa [e0, e1] at this
  have j2 : hon s.R (s.R - R') zs = true := by
    have := hon_comp ns (s.P - 1) (s.P - 1 - s.R) (s.P - 1 - R') (by omega) (by omega) c1
    rwa [e0, e1] at this
  have b := jl_val s.R zs s.A hd
  have hT : val s.R s.A < 3 ^ (s.A.map Prod.snd ++ zs).length := by
    have hz : zs.length = s.cs.length := by
      have : ∀ (ns : List Nat) (V D : Nat), (jl V D ns).length = ns.length := by
        intro ns; induction ns with
        | nil => intro _ _; rfl
        | cons n ns ih => intro V D; simp [jl, ih]
      simp [zs, Sk.back, this, subK_length]
    rw [List.length_append, List.length_map, hz, Nat.pow_add, ← hi.hP]
    exact val_lt hR s.A hd
  have := jump_rch s.n0 _ _ [] (Or.inl hT) _ (Nat.sub_le _ _) (a3 j2) (a4 (by rw [j1]; exact c2))
  rw [a1, b, j0, j1, List.append_nil, List.append_nil] at this
  exact this

theorem zeros_ok (A : List (Nat × Nat)) (h : zeros A = true) : A = (A.map (fun g => g.2 - 1)).map (fun m => (0, m + 1)) := by
  induction A with
  | nil => rfl
  | cons g A ih =>
    obtain ⟨d, n⟩ := g
    simp only [zeros, List.all_cons, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    simp only [List.map_cons]
    rw [← ih h.2]
    obtain ⟨⟨rfl, h2⟩, _⟩ := h
    simp; omega

/-- The end of a round: three bounces. -/
theorem round_end3 (n0 : Nat) (A : List Nat) (k : Nat) (hk : 1 ≤ k) :
    Rch n0 ((A ++ [k]).map (fun m => (0, m + 1))) 2 ((2, n0) :: (A ++ [k - 1]).map (fun m => (2, m))) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have s1 : bounceM n0 ((A ++ [j + 1]).map (fun m => (0, m + 1)) ++ []) = .next 0
      ((1, n0 + 1) :: A.map (fun m => (0, m + 1)) ++ [(0, j + 1), (0, 0)]) := by
    unfold bounceM
    rw [norm_pass, norm_stop _ _ _ (by simp [stops])]
    simp [term]
  have s2 := bounce_dec 0 [] 0 (n0 + 1) (A.map (fun m => (0, m + 1)) ++ [(0, j + 1), (0, 0)]) (by simp)
  have s3 : bounceM 1 ((n0 :: (A ++ [j])).map (fun m => (0, m + 1)) ++ [(0, 0)]) = .next 2
      ((n0 :: (A ++ [j])).map (fun m => (2, m))) := by
    unfold bounceM
    rw [norm_pass, norm_stop _ _ _ (by simp [stops])]
    simp [term]
  rw [List.append_nil] at s1
  refine (Rch.of_bounce s1).trans ((Rch.of_bounce s2).trans ?_)
  have := Rch.of_bounce s3
  simpa using this

theorem rend_ok {s : Sk} (hi : Inv s) (hl : live s = true) (hne : s.cs ≠ []) (hR : s.R = 0) (hz : zeros s.A = true) :
    Go s (rend s) ∧ Inv (rend s) := by
  obtain ⟨n0, A, R, K, P, cs⟩ := s
  obtain ⟨hP, hR', hc⟩ := hi
  simp only at hP hR' hc hne hR hz
  subst hR
  refine ⟨?_, ⟨hP, by simp only [rend]; omega, hc⟩⟩
  have hK : okK (K + 1) (cs.map Prod.fst) = true := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons c cs => simp only [live, decide_eq_true_eq] at hl; exact okK_mono hc.1 hl
  have h1 := (okK_step K _ hK).2
  have hlen : (subK K (cs.map Prod.fst)).length = cs.length := by rw [subK_length, List.length_map]
  have hne' : subK K (cs.map Prod.fst) ≠ [] := by
    intro e; rw [e] at hlen; exact hne (List.eq_nil_of_length_eq_zero hlen.symm)
  obtain ⟨b1, X, k, e1, e2, e3⟩ := zl_split _ hne' h1
  have t0 : jl (P - 1) (P - 1 - 0) (subK K (cs.map Prod.fst)) = (X ++ [k]).map (fun m => (0, m + 1)) := by
    have := jl_zeros (subK K (cs.map Prod.fst))
    rw [hlen, ← hP] at this
    rw [Nat.sub_zero, this, ← e1, List.map_map]
    apply List.map_congr_left
    intro c hc
    simp only [List.all_eq_true, decide_eq_true_eq] at b1
    have := b1 c hc
    simp; omega
  have t1 : jl (P - 1) (P - 1 - (P - 1)) (subK (K + 1) (cs.map Prod.fst)) = (X ++ [k - 1]).map (fun m => (2, m)) := by
    have := jl_twos (subK (K + 1) (cs.map Prod.fst))
    rw [subK_length, List.length_map, ← hP] at this
    rw [Nat.sub_self, this, e3, subK_succ]
  have := round_end3 n0 (A.map (fun g => g.2 - 1) ++ X) k e2
  unfold Go
  simp only [Sk.list, Sk.back, rend]
  generalize hB : A.map (fun g => (2, g.2 - 1)) = B
  rw [t0, t1, zeros_ok A hz]
  subst hB
  simpa [Function.comp_def] using this

/-- **Every move of the program is a run of the machine.** -/
theorem step1_ok {s s' : Sk} (hi : Inv s) (h : step1 s = some s') : Go s s' ∧ Inv s' := by
  unfold step1 at h
  split at h
  · rename_i hl
    simp only at h
    split at h
    · rename_i h1
      cases h
      obtain ⟨a, b⟩ := jump_ok hi hl h1.2 h1.1
      exact ⟨a, ⟨hi.hP, Nat.lt_of_le_of_lt b hi.hR, hi.hc⟩⟩
    · split at h
      · rename_i n A hm
        cases h
        exact ⟨.of_bounce (merge_bounce hm s.n0 s.back), ⟨hi.hP, hi.hR, hi.hc⟩⟩
      · split at h
        · rename_i hcs
          split at h
          · rename_i s1 hj
            cases h; exact jumpZ_ok hi (List.isEmpty_iff.mp hcs) hj
          · exact slow_ok hi h
        · rename_i hcs
          split at h
          · rename_i h1
            cases h
            obtain ⟨a, b⟩ := rend_ok hi hl (fun e => hcs (by rw [e]; rfl)) h1.1 h1.2
            obtain ⟨c1, c2, c3⟩ := pushS_ok b
            refine ⟨?_, c3⟩
            unfold Go at a ⊢; rw [c1, c2]; exact a
          · exact slow_ok hi h
  · exact slow_ok hi h

theorem frun_ok : ∀ (k : Nat) (s s' : Sk), Inv s → frun k s = some s' → Go s s' := by
  intro k
  induction k with
  | zero => intro s s' _ h; cases h; exact .refl _ _
  | succ k ih =>
    intro s s' hi h
    simp only [frun] at h
    split at h
    · cases h
    · rename_i s1 e
      obtain ⟨a, b⟩ := step1_ok hi e
      exact a.trans (ih s1 s' b h)

/-! ## From blank tape -/

theorem xw_at (X : Tape) : ∀ (n i : Nat), i < n → rep n xw X (4 * i) = true := by
  intro n
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ i => exact ih i (by omega)

theorem front_le {t n0 : Nat} {G : List (Nat × Nat)} (h : steps t init = some (ccfg n0 G)) : n0 ≤ t := by
  cases n0 with
  | zero => exact Nat.zero_le _
  | succ n =>
    have := TM.PowSieve.time_ge h (i := 4 * n + 3) (Or.inr (xw_at _ (n + 1) n (by omega)))
    omega

/-- The counter configuration reached from blank tape at step 403 (`blank_to_counter`). -/
def start : Sk := ⟨0, [(1, 5), (0, 0)], 0, 0, 1, []⟩

/-- Whether the program runs `k` moves without a halt and ends with a front block of at least `B` words. -/
def far (k B : Nat) : Bool :=
  match frun k start with
  | none => false
  | some s => decide (B ≤ s.n0)

/-- **Bounded run**: then the machine does not halt from blank tape in its first `B` steps. -/
theorem far_ok {k B : Nat} (h : far k B = true) : ∀ t, t ≤ B → ∃ c, steps t init = some c := by
  unfold far at h
  split at h
  · cases h
  · rename_i s e
    obtain ⟨u, hu⟩ := frun_ok k start s ⟨rfl, by decide, trivial⟩ e
    have h1 : steps (403 + u) init = some (ccfg s.n0 s.list) := steps_seq trans blank_to_counter hu
    have h2 := front_le h1
    have hB := of_decide_eq_true h
    exact TM.PowSieve.runs_to fun _ => ⟨_, _, by omega, h1⟩

/-- No halt in the first 10^20 steps from blank tape, checked by the kernel. -/
theorem no_halt_kernel : ∀ t, t ≤ 10 ^ 20 → ∃ c, steps t init = some c := far_ok (k := 6192) (by decide +kernel)

end H40361
