import Arith.Third

/-! # The third machine: from block 272,334,775 to the halt -/

namespace H97509
open Real

theorem Bl.wide {lo hi lo1 hi1 f e a : ℕ} (h1 : lo1 ≤ lo) (h2 : hi ≤ hi1) (h : Bl lo hi f e a) : Bl lo1 hi1 f e a :=
  ⟨(Nat.mul_le_mul_left _ h1).trans h.1, h.2.trans (Nat.mul_le_mul_left _ h2)⟩

theorem Cl.wide {lo hi lo1 hi1 q : ℕ} (h1 : lo1 ≤ lo) (h2 : hi ≤ hi1) : ∀ {k e : ℕ} {l : List ℕ}, Cl lo hi q e k l → Cl lo1 hi1 q e k l
  | 0, _, _, h => h
  | _+1, _, _, ⟨a, b, l', rfl, g1, g2, g3, g4, g5⟩ => ⟨a, b, l', rfl, g1.wide h1 h2, g2.wide h1 h2, g3, g4, g5.wide h1 h2⟩

theorem Qs.wide {lo hi lo1 hi1 : ℕ} (h1 : lo1 ≤ lo) (h2 : hi ≤ hi1) : ∀ {ss : List Seg} {l : List ℕ}, Qs lo hi ss l → Qs lo1 hi1 ss l
  | [], _, h => h
  | .one _ _ _ :: _, _, ⟨b, l', rfl, g1, g2, g3⟩ => ⟨b, l', rfl, g1.wide h1 h2, g2, g3.wide h1 h2⟩
  | .climb _ _ _ :: _, _, ⟨l1, l2, rfl, g1, g3⟩ => ⟨l1, l2, rfl, g1.wide h1 h2, g3.wide h1 h2⟩

theorem Qs.app {lo hi : ℕ} {ss' : List Seg} {l' : List ℕ} (h' : Qs lo hi ss' l') : ∀ {ss : List Seg} {l : List ℕ}, Qs lo hi ss l → Qs lo hi (ss ++ ss') (l ++ l')
  | [], _, h => by cases h; exact h'
  | .one _ _ _ :: _, _, ⟨b, l1, rfl, g1, g2, g3⟩ => ⟨b, _, rfl, g1, g2, Qs.app h' g3⟩
  | .climb _ _ _ :: _, _, ⟨l1, l2, rfl, g1, g3⟩ => ⟨l1, _, by simp, g1, Qs.app h' g3⟩

/-- a bound for the levels at sizes about `2^e B` -/
def hBd (C : Con) (q l2 e : ℕ) : ℕ :=
  let u := shiftOf C.P q l2 e
  3 * u.1 + ((u.2.2 + C.B.2) / C.D).toNat + 13

theorem hBd_ok {C : Con} {lo hi q l2 : ℕ} (hC : C.Ok lo hi) (hq : C.P ≤ q) (h1 : (l2:ℝ) ≤ L 2 * 2^q) (h2 : L 2 * 2^q ≤ l2 + 1) (e : ℕ) :
    Hh hi e ≤ hBd C q l2 e := by
  obtain ⟨-, d2⟩ := shiftOf_ok (u := e) hq h1 h2
  unfold hBd Hh
  simp only
  generalize shiftOf C.P q l2 e = u at *
  have D0 := C.D_pos
  have hB := hC.B.2
  have hd := Int.lt_ediv_add_one_mul_self (u.2.2 + C.B.2) (by exact_mod_cast D0 : 0 < C.D)
  have ht := Int.self_le_toNat ((u.2.2 + C.B.2) / C.D)
  generalize (u.2.2 + C.B.2) / C.D = w at *
  have hd : ((u.2.2 + C.B.2 : ℤ):ℝ) < ((w+1)*C.D : ℤ) := by exact_mod_cast hd
  have ht : ((w:ℤ):ℝ) ≤ ((w.toNat : ℕ):ℝ) := by exact_mod_cast ht
  push_cast at hd ⊢
  have : (th hi + e * L 2 - 3 * u.1) * C.D ≤ (w+1) * C.D := by nlinarith
  have := le_of_mul_le_mul_right this D0
  linarith

/-- the numbers of the window: levels around the blocks of sizes `i` -/
def winA (C : Con) (E : ℕ) (d : ℤ × ℤ) : Win :=
  let K := C.K E
  let a1 := ((C.B.1 + d.1 - K.e - C.two.2) / C.D).toNat - 1
  let i := sint C d 3 0
  let a2 := ((i.1 - K.e) / C.D).toNat - 1
  ⟨a1, ((C.B.2 + d.2) / C.D).toNat + 14 - a1, a2, (i.2 / C.D).toNat + 14 - a2⟩

def stage2 (y : Mid1) (P E KP q l2 : ℕ) : Bool :=
  match mkCon P y.lo y.hi with
  | none => false
  | some C0 =>
  -- the blocks of 7 times the total
  if ¬ (0 < y.lo ∧ y.lo ≤ y.hi ∧ 3 ≤ E ∧ E ≤ C0.P ∧ C0.P ≤ q ∧ (y.us.all fun u => let s := shiftOf C0.P q l2 (y.e2 + u); farOk C0 E s.1 s.2) = true) then false else
  match pgo 8 (vfast y.m) ⟨y.m, y.x, [y.b6, y.b7, y.f], [], y.e2 + y.e, y.lo, y.hi, (1 + y.x + pv y.m + pv (y.m+1)) % 2⟩ with
  | none => false
  | some t =>
    let ss := t.segs.reverse
    let pre := ss.take 8
    match ss.drop 8 with
    | .climb e k 0 :: .one f1 e1 q1 :: .one f2 e2 q2 :: .one f3 e3 q3 :: .one fF eF qF :: rest =>
      let sb : List Seg := [.one f1 e1 q1, .one f2 e2 q2, .one f3 e3 q3]
      let k2 := KP - 1
      let k1 := k - KP - 1
      let E0 := e + 3*(k1+1)
      match mkCon P t.lo t.hi with
      | none => false
      | some C =>
        let s := shiftOf C.P q l2 E0
        let z := s.1
        let d := s.2
        let κ := (t.m + 3 + pv (t.m+1) + t.ps + qF + spar rest) % 2
        let lo1 := 999 * y.lo / 1000 - 1
        let hi1 := 1001 * y.hi / 1000 + 1
        let g1 := max (t.m + 3) (hBd C q l2 (y.e2 + 10)) + 3 * (2 + 2*y.k + y.n)
        decide (t.L = [y.f + 1] ∧ t.j = 3 ∧ 46 ≤ t.m ∧ 0 < t.lo ∧ t.lo ≤ t.hi ∧ E ≤ C.P ∧ C.P ≤ q ∧ k = k1+1+(k2+1) ∧
          (E0 ≤ eF ∧ (fF = 1 ∨ fF = 3 ∨ fF = 7)) ∧ 1 ≤ y.f ∧ 100 * y.f ≤ 797 * (vfast t.m).1 ∧
          0 < lo1 ∧ lo1 ≤ t.lo ∧ t.hi ≤ hi1 ∧ 1 ≤ y.e2 + y.e ∧ 1000 * lo1 ≤ 999 * y.lo ∧ 1001 * y.hi ≤ 1000 * hi1 ∧ 100 * hi1 ≤ 101 * lo1 ∧
          y.hi ≤ t.hi ∧ y.T ≤ 2^y.e2 * y.hi ∧ 1 ≤ y.T ∧
          chk 0 1 (y.e2 + y.e - 1) (pre ++ .climb e k 0 :: sb) = true) &&
        (match gsegs (hBd C q l2) g1 pre with
        | none => false
        | some g => match ksOf C d E0 (.climb E0 (k2+1) 0 :: sb) with
          | none => false
          | some ks => winOk C E (winA C E d) z d κ g (k1+1) ks (sint C d fF (eF-E0)))
    | _ => false

variable {Dead : Nums → Prop}

theorem stage2_sound (H : Rules Dead) (HP : PstepSound) {y : Mid1} {P E KP q l2 : ℕ} (h : stage2 y P E KP q l2 = true)
    (h1 : (l2:ℝ) ≤ L 2 * 2^q) (h2 : L 2 * 2^q ≤ l2 + 1) {s0 : Nums} {w : List ℕ} {N : ℕ} (hy : y.Ok s0 w N) : Dead s0 := by
  unfold stage2 at h
  split at h
  · cases h
  rename_i C0 hC0
  split at h
  · cases h
  rename_i hh
  rw [not_not] at hh
  obtain ⟨a1, a2, hE, a4, a5, hfar⟩ := hh
  obtain ⟨hC0, -⟩ := mkCon_ok a1 a2 hC0
  split at h
  · cases h
  rename_i t ht
  simp only at h
  split at h
  swap
  · cases h
  rename_i _ e k f1 e1 q1 f2 e2 q2 f3 e3 q3 fF eF qF rest hss
  split at h
  · cases h
  rename_i C hCon
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22⟩, hw⟩ := h
  split at hw
  · cases hw
  rename_i g hg
  split at hw
  · cases hw
  rename_i ks hks
  obtain ⟨hC, -⟩ := mkCon_ok b4 b5 hCon
  -- the moves
  have hU : y.r w = [y.b6, y.b7, y.f] ++ (y.b9 :: (climb y.M y.k y.S y.j ++ w)) := rfl
  obtain ⟨U, hUd⟩ : ∃ U, U = y.b9 :: (climb y.M y.k y.S y.j ++ w) := ⟨_, rfl⟩
  have hlen : (y.f :: U).length = 2 + 2 * y.k + y.n := by
    rw [hUd]; simp only [List.length_cons, List.length_append, climb_length, hy.len]; omega
  have hch := hy.chain
  have hgr := hy.grow
  rw [← hUd] at hU hch hgr
  rw [vfast_eq] at ht
  have hpar : (y.r w).sum % 2 = (1 + y.x + pv y.m + pv (y.m+1)) % 2 := by
    have := hy.tied.2; have := pv_eq y.m; have := pv_eq (y.m+1); omega
  have M0 : Match (PS.more ⟨y.m, y.x, [y.b6, y.b7, y.f], [], y.e2 + y.e, y.lo, y.hi, (1 + y.x + pv y.m + pv (y.m+1)) % 2⟩ U) ⟨y.m, y.x, y.r w, N⟩ :=
    ⟨rfl, rfl, hy.tied.1, hy.size, hpar, [], by simp [PS.more, hU], by simp [PS.more, Qs]⟩
  obtain ⟨s', R, M⟩ := pgo_sound HP U ht M0
  refine H.back (hy.rounds.trans R) ?_
  obtain ⟨m', j', r', N'⟩ := s'
  obtain ⟨M1, M2, M3, -, M5, D, M6, M7⟩ := M
  simp only [PS.more] at M1 M2 M3 M5 M6 M7
  subst M1 M2
  rw [b1] at M6
  rw [b2]
  rw [← List.take_append_drop 8 t.segs.reverse, hss] at M7
  generalize t.segs.reverse.take 8 = pre at *
  obtain ⟨D1, D2, rfl, Q1, Q2⟩ := qs_split M7
  obtain ⟨qa, D3, rfl, Qa, Q3⟩ := Q2
  obtain ⟨qb, D4, rfl, Qb, Q4⟩ := qs_split (ss := [.one f1 e1 q1, .one f2 e2 q2, .one f3 e3 q3]) Q3
  obtain ⟨F, l, rfl, QF, pF, Ql⟩ := Q4
  subst M6
  have hf0 : ∀ c, Ev y.lo y.hi y.e2 y.us c → Far c := by
    rintro c ⟨u, hu, hc⟩
    exact farOk_sound hC0 hE a4 (shiftOf_ok a5 h1 h2) (List.all_eq_true.mp hfar u hu) hc
  have tn : Tn 1 y.f (U ++ (D1 ++ (qa ++ qb))) := by
    refine hch.tn_app hf0 fun d hd _ => ?_
    have hb : Bl (999 * y.lo / 1000 - 1) (1001 * y.hi / 1000 + 1) 1 (y.e2 + y.e - 1) d := by
      obtain ⟨p1, p2⟩ := hy.size
      obtain ⟨d1, d2⟩ := hd
      obtain ⟨u, hu⟩ : ∃ u, y.e2 + y.e = u + 1 := ⟨y.e2 + y.e - 1, by omega⟩
      rw [hu, Nat.pow_succ, Nat.one_mul] at p1 p2
      rw [hu, Nat.add_sub_cancel]
      generalize 999 * y.lo / 1000 - 1 = lo1 at *
      generalize 1001 * y.hi / 1000 + 1 = hi1 at *
      have r1 := Nat.mul_le_mul_left (2^u) b16
      have r2 := Nat.mul_le_mul_left (2^u) b17
      have c1 : 2^u * (1000 * lo1) = 1000 * (1 * 2^u * lo1) := by ring
      have c2 : 2^u * (999 * y.lo) = 999 * (2^u * y.lo) := by ring
      have c3 : 2^u * (1001 * y.hi) = 1001 * (2^u * y.hi) := by ring
      have c4 : 2^u * (1000 * hi1) = 1000 * (1 * 2^u * hi1) := by ring
      have c5 : 2^u * 2 * y.lo = 2 * (2^u * y.lo) := by ring
      have c6 : 2^u * 2 * y.hi = 2 * (2^u * y.hi) := by ring
      rw [c1, c2] at r1; rw [c3, c4] at r2; rw [c5] at p1; rw [c6] at p2
      constructor <;> omega
    refine chain_qs b18 hb b22 ?_
    have : Qs t.lo t.hi (pre ++ .climb e k 0 :: [.one f1 e1 q1, .one f2 e2 q2, .one f3 e3 q3]) (D1 ++ (qa ++ qb)) := by
      exact Qs.app (ss' := .climb e k 0 :: [.one f1 e1 q1, .one f2 e2 q2, .one f3 e3 q3]) (l' := qa ++ qb) ⟨qa, qb, rfl, Qa, Qb⟩ Q1
    exact this.wide b13 b14
  -- the level bound
  have hB := hBd_ok hC b7 h1 h2
  have gr1 : Grs ((max (t.m + 3) (hBd C q l2 (y.e2 + 10)) : ℕ):ℝ) (y.f :: U)
      ((max (t.m + 3) (hBd C q l2 (y.e2 + 10)) + 3 * (2 + 2 * y.k + y.n) : ℕ):ℝ) := by
    have pos : ∀ c ∈ y.f :: U, 1 ≤ c := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact b10
      · exact Tn.pos (Tn.app tn) b10 c hc
    refine (Gw.grs hgr pos ?_).right (le_of_eq (by rw [hlen]; push_cast; ring))
    have t1 : th (1024 * y.T) ≤ th t.hi + ((y.e2 + 10 : ℕ):ℝ) * L 2 := by
      have hT : 1024 * y.T ≤ 1 * 2^(y.e2+10) * t.hi := by
        rw [Nat.pow_add, Nat.one_mul]
        have := Nat.mul_le_mul_left (2^y.e2) b19
        have e : 2^y.e2 * 2^10 * t.hi = 1024 * (2^y.e2 * t.hi) := by ring
        omega
      have := th_mono (by omega) hT
      rwa [th_two one_pos (by omega), Nat.cast_one, L_one, add_zero] at this
    have := hB (y.e2 + 10)
    unfold Hh at this
    have m1 : ((hBd C q l2 (y.e2+10) : ℕ):ℝ) ≤ ((max (t.m + 3) (hBd C q l2 (y.e2 + 10)) : ℕ):ℝ) := by exact_mod_cast le_max_right _ _
    linarith
  have gr2 := gr1.trans (gsegs_sound b4 b5 hB hg Q1)
  have fin := finish_dead H hC hE b6 (shiftOf_ok (u := e + 3*(k - KP - 1 + 1)) b7 h1 h2) (k1 := k - KP - 1) (k2 := KP - 1) hks b9 hw rfl (m := t.m) (x := 3) (j := 1) (f := y.f) (F := F) (N := N')
    (q0 := U ++ D1) (qa := qa) (qb := qb) (l := l)
    (g0 := ((max (t.m + 3) (hBd C q l2 (y.e2 + 10)) : ℕ):ℝ)) (t := 1) ⟨b3, by omega, ?_, by omega, ?_⟩ (by simpa using gr2) b10 ?_ (by omega) (by simpa using tn) (b8 ▸ Qa) Qb QF ?_
  · simpa using fin
  · have := v_mono (show 2 ≤ t.m by omega); have : v 2 = 3 := rfl; omega
  · have p := ps_le t.m 3
    have : t.m + ps t.m 3 + 2 ≤ max (t.m + 3) (hBd C q l2 (y.e2 + 10)) := le_trans (by omega) (le_max_left _ _)
    rw [ite_eq_right one_ne_zero]
    exact_mod_cast this
  · rw [vfast_eq, vp_eq] at b11; exact b11
  · have c1 := qs_par Ql
    have c2 := pv_eq (t.m + 1)
    simp only [List.sum_append, List.sum_cons, List.sum_nil] at M5 ⊢
    omega

#print axioms stage2_sound

end H97509
