import Arith.Events

/-! # The third machine: up to block 272,334,775 -/

namespace H97509
open Real

/-- everything about the state after reading `l`, with `R` behind it -/
theorem mid_core {s0 : Nums} {m0 j0 m x e S n lo hi e2 V : ℕ} {l R us : List ℕ} (r0 : Rounds s0 ⟨m0, j0, l ++ R, S + j0 - 1⟩)
    (hS : S = (l ++ R).sum) (j1 : 1 ≤ j0) (h : EvOk 0 [] m0 j0 l m x e us) (par : (S + j0 + v m0 + v (m0+1)) % 2 = 1)
    (hn : n = x + v (m+1) - (j0 + v (m0+1) + l.sum + l.length)) (big : 10000000 * (j0 + v (m0+1) + l.sum + l.length + 1) ≤ S)
    (hV : V = 1000 * (x + v (m+1) + 1)) (h1 : 2^e2 * lo + V ≤ S) (h2 : S + V ≤ 2^e2 * hi) :
    ∃ w N, Rounds s0 ⟨m, x, R ++ w, N⟩ ∧ Tied m x (R ++ w).sum N ∧ w.length = n ∧ Bl lo hi 1 (e2 + e) (R ++ w).sum ∧
      (∀ b, Half b S → Ch (Ev lo hi e2 us) 0 b w (R ++ w).sum) ∧ Gw (1024 * S) w := by
  obtain ⟨d, ds, ⟨n', ⟨a1, a2, a3⟩, g⟩, rfl, u1, -, x1, x2⟩ := h
  obtain ⟨w, N', c1, r1, t⟩ := g R (S + j0 - 1)
  obtain ⟨t1, t2⟩ := t ⟨by rw [← hS]; omega, by rw [← hS]; omega⟩
  rw [← hS] at t2
  simp only [List.nil_append] at r1 t1 t2
  simp only [List.sum_nil, List.length_nil, Nat.add_zero] at a1 a2 a3
  have hW : Wt m0 j0 l = j0 + v (m0+1) + l.sum + l.length + 1 := rfl
  have hW' : Wt m x [] = x + v (m+1) + 1 := by simp [Wt]
  rw [← hW] at big
  have w1 : 1 ≤ Wt m0 j0 l := by rw [hW]; omega
  have hV' : 1000 * Wt m x [] ≤ V := by rw [hW', hV]
  have z0 : Sz V lo hi e2 S := ⟨h1, h2⟩
  have sz := t2.size V lo hi e2 hV' z0
  obtain ⟨gr1, gr2⟩ := t2.grow w1 big
  refine ⟨w, N', r0.trans r1, t1, by omega, ⟨?_, ?_⟩, fun b hb => (t2.ch big V lo hi e2 hV' z0 b hb).mono ?_ _ _ _, gr2⟩
  · have := sz.1; rw [Nat.one_mul, Nat.zero_add]; omega
  · have := sz.2; rw [Nat.one_mul, Nat.zero_add]; omega
  · rintro c ⟨u, hu, h⟩
    exact ⟨u, by have := u1 u hu; rwa [Nat.zero_add] at this, h⟩

/-- what is known after it: level `m`, counter `x`, the next blocks `b6`, `b7`, `f`, `b9`, then a climb and `n` unknown blocks;
the total before the reading was `2^e2 * lo`, it has doubled `e` times, and blocks of 7 times the total came after `us` doublings -/
structure Mid1 where
  m : ℕ
  x : ℕ
  b6 : ℕ
  b7 : ℕ
  f : ℕ
  b9 : ℕ
  M : ℕ
  k : ℕ
  S : ℕ
  j : ℕ
  T : ℕ
  n : ℕ
  e2 : ℕ
  e : ℕ
  us : List ℕ
  lo : ℕ
  hi : ℕ

def Mid1.r (y : Mid1) (w : List ℕ) : List ℕ := y.b6 :: y.b7 :: y.f :: y.b9 :: (climb y.M y.k y.S y.j ++ w)

structure Mid1.Ok (y : Mid1) (s0 : Nums) (w : List ℕ) (N : ℕ) : Prop where
  rounds : Rounds s0 ⟨y.m, y.x, y.r w, N⟩
  tied : Tied y.m y.x (y.r w).sum N
  len : w.length = y.n
  size : Bl y.lo y.hi 1 (y.e2 + y.e) (y.r w).sum
  chain : Ch (Ev y.lo y.hi y.e2 y.us) 1 y.f (y.b9 :: (climb y.M y.k y.S y.j ++ w)) (y.r w).sum
  grow : Gw (1024 * y.T) (y.f :: y.b9 :: (climb y.M y.k y.S y.j ++ w))

def c1f (M S j : ℕ) : ℕ := 3*S + j + vf (M+2) - 2
def c2f (M S j : ℕ) : ℕ := 4*S + 2*j + vf (M+2) + vf (M+1) + 1
def climbF (M : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k+1, S, j => c1f M S j :: c2f M S j :: climbF M k (S + c1f M S j + c2f M S j) (j+2)
theorem c1f_eq (M S j : ℕ) : c1f M S j = cb1 M S j := by unfold c1f cb1; simp only [vf_eq]
theorem c2f_eq (M S j : ℕ) : c2f M S j = cb2 M S j := by unfold c2f cb2; simp only [vf_eq]
theorem climbF_eq (M : ℕ) : ∀ k S j, climbF M k S j = climb M k S j
  | 0, _, _ => rfl
  | k+1, S, j => by simp only [climbF, climb, c1f_eq, c2f_eq, climbF_eq M k]

/-- the place of block 605 among the pieces, and the number of pieces up to block 272,334,757 -/
def i1 : ℕ := 27
def i3 : ℕ := 97

def stage1 (s : XQ) (P E : ℕ) : Option Mid1 :=
  let ps := s.A ++ s.B.reverse
  match ps.drop i1 with
  | .cl M0 1 S0 j0 :: ps' => match ps'.drop i3 with
    | [.cl M 1 S j, .cl M' k' S' j', .cl M1 1 S1 j1, .cl M2 1 S2 j2, .cl M3 k3 S3 j3] =>
      let R := [.cl M1 1 S1 j1, .cl M2 1 S2 j2, .cl M3 k3 S3 j3]
      let lA := s.F ++ pcs (ps.take i1) ++ [c1f M0 S0 j0]
      let e0 := Nat.log2 S0 - 480
      let lo := (S0 >>> e0) - 1
      let hi := lo + 3
      match mkCon P lo hi with
      | none => none
      | some C =>
        if 0 < lo ∧ 3 ≤ E ∧ E ≤ C.P ∧ 1 ≤ s.j then
        match readC {C with up := false} lo hi E s.m s.j lA (c2f M0 S0 j0) (ps'.take i3) (c1f M S j) (c2f M S j) (climbF M' k' S' j') with
        | none => none
        | some (m, x, e, us) =>
          let v1 := (vfast m).2
          let a0 := s.j + vf (s.m+1) + (s.S - psum R) + (s.F.length + plen ps - plen R)
          let e2 := Nat.log2 s.S - 440
          let lo := (s.S >>> e2) - 1
          let hi := lo + 3
          let V := 1000 * (x + v1 + 1)
          let f := c1f M2 S2 j2
          let b9 := c2f M2 S2 j2
          let V3 := j3 + 2*k3 + vf (M3+2)
          if 1 ≤ j1 ∧ 1 ≤ j2 ∧ 1 ≤ j3 ∧ (s.S + s.j + vf s.m + vf (s.m+1)) % 2 = 1 ∧ 10000000 * (a0 + 1) ≤ s.S ∧
              (lo <<< e2) + V ≤ s.S ∧ s.S + V ≤ (hi <<< e2) ∧ ctot M3 k3 S3 j3 = s.S ∧
              (999 * S3 ≤ 2000 * b9 ∧ 2000 * b9 ≤ 1001 * S3) ∧ 40000 * V3 ≤ S3 ∧
              (99 * (4 * f) ≤ 100 * (3 * b9) ∧ 100 * (3 * b9) ≤ 101 * (4 * f)) then
            some ⟨m, x, c1f M1 S1 j1, c2f M1 S1 j1, f, b9, M3, k3, S3, j3, s.S, x + v1 - a0, e2, e, us, lo, hi⟩
          else none
        else none
    | _ => none
  | _ => none

theorem mem_le_sum : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → a ≤ l.sum
  | b :: l, a, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := mem_le_sum h; omega

theorem stage1_sound {s0 : Nums} {s : XQ} {P E : ℕ} {y : Mid1} (hs : XOk s0 s) (h : stage1 s P E = some y) : ∃ w N, y.Ok s0 w N := by
  unfold stage1 at h
  simp only [c1f_eq, c2f_eq, climbF_eq] at h
  split at h
  swap
  · cases h
  rename_i _ M0 S0 j0 ps' h1
  split at h
  swap
  · cases h
  rename_i _ M S j M' k' S' j' M1 S1 j1 M2 S2 j2 M3 k3 S3 j3 h2
  split at h
  · cases h
  rename_i C hCon
  split at h
  swap
  · cases h
  rename_i hT
  split at h
  · cases h
  rename_i m x e us hB
  split at h
  swap
  · cases h
  rename_i ck
  cases h
  obtain ⟨p1, t1, t2, t3⟩ := hT
  obtain ⟨hC, -⟩ := mkCon_ok p1 (Nat.le_add_right _ _) hCon
  have g := readC_sound (C := {C with up := false}) ⟨hC.pos, hC.le, hC.two, hC.three, hC.seven, hC.B⟩ rfl t1 t2 t3 hB
  clear hB hCon t1 t2 t3 p1 hC
  -- the queue
  obtain ⟨l, hl⟩ : ∃ l, l = (s.F ++ pcs ((s.A ++ s.B.reverse).take i1) ++ [cb1 M0 S0 j0]) ++
      (cb2 M0 S0 j0 :: (pcs (ps'.take i3) ++ [cb1 M S j, cb2 M S j]) ++ climb M' k' S' j') := ⟨_, rfl⟩
  rw [← hl] at g
  have hr : s.r = l ++ pcs [.cl M1 1 S1 j1, .cl M2 1 S2 j2, .cl M3 k3 S3 j3] := by
    have e1 : pcs (s.A ++ s.B.reverse) = pcs ((s.A ++ s.B.reverse).take i1) ++ pcs ((s.A ++ s.B.reverse).drop i1) := by
      rw [← pcs_append, List.take_append_drop]
    have e2 : pcs ps' = pcs (ps'.take i3) ++ pcs (ps'.drop i3) := by rw [← pcs_append, List.take_append_drop]
    unfold XQ.r
    rw [hl, ← pcs_append, e1, h1, pcs_cons, e2, h2]
    simp [pcs_cons, Pc.list, climb]
  clear hl
  have hlen : l.length + plen [.cl M1 1 S1 j1, .cl M2 1 S2 j2, .cl M3 k3 S3 j3] = s.F.length + plen (s.A ++ s.B.reverse) := by
    have := congrArg List.length hr
    unfold XQ.r at this
    rw [← pcs_append, List.length_append, List.length_append, plen_eq, plen_eq] at this
    exact this.symm
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q10, q11, q12⟩ := ck
  have hsum : l.sum + psum [.cl M1 1 S1 j1, .cl M2 1 S2 j2, .cl M3 k3 S3 j3] = s.S := by
    rw [← psum_eq (by simp [pok, q1, q2, q3]), ← List.sum_append, ← hr, ← hs.sum]
  have hR : pcs [.cl M1 1 S1 j1, .cl M2 1 S2 j2, .cl M3 k3 S3 j3] = cb1 M1 S1 j1 :: cb2 M1 S1 j1 :: cb1 M2 S2 j2 :: cb2 M2 S2 j2 :: climb M3 k3 S3 j3 := by
    simp [pcs, Pc.list, climb]
  have r0 := hs.rounds
  have s0' := hs.sum
  have j1' := hs.j1
  rw [hr, hR] at r0 s0'
  generalize psum [.cl M1 1 S1 j1, .cl M2 1 S2 j2, .cl M3 k3 S3 j3] = pR at *
  generalize plen [.cl M1 1 S1 j1, .cl M2 1 S2 j2, .cl M3 k3 S3 j3] = pL at *
  generalize s.F.length + plen (s.A ++ s.B.reverse) = pT at *
  generalize cb1 M1 S1 j1 = b6 at *
  generalize cb2 M1 S1 j1 = b7 at *
  generalize cb1 M2 S2 j2 = f at *
  generalize cb2 M2 S2 j2 = b9 at *
  simp only [vfast_eq, vp_eq, vf_eq, Nat.shiftLeft_eq] at *
  rw [ctot_eq q3] at q8
  have esum : s.S - pR = l.sum := by omega
  have elen : pT - pL = l.length := by omega
  rw [esum, elen] at q5 ⊢
  generalize s.S >>> (s.S.log2 - 440) - 1 = lo at *
  generalize s.S.log2 - 440 = e2 at *
  obtain ⟨w, N, h1, h2, h3, h4, h5, h6⟩ := mid_core r0 s0' j1' g q4 rfl q5 rfl (by rw [Nat.mul_comm (2^_)]; exact q6) (by rw [Nat.mul_comm (2^_)]; exact q7)
  have hw : ∀ w, (b6 :: b7 :: f :: b9 :: climb M3 k3 S3 j3) ++ w = b6 :: b7 :: f :: b9 :: (climb M3 k3 S3 j3 ++ w) := fun _ => rfl
  rw [hw] at h1 h2 h4 h5
  refine ⟨w, N, h1, h2, h3, h4, ?_, ?_⟩
  · have ch1 := climb_ch (P := Ev lo (lo+3) e2 us) (M := M3) (k := k3) (V := j3 + 2*k3 + v (M3+2)) q10 q3 (le_refl _) q11
    rw [q8] at ch1
    exact ⟨0, t43 q12, by omega, Ch.trans h5 _ _ _ ch1⟩
  · have key : ∀ d ∈ f :: b9 :: climb M3 k3 S3 j3, d ≤ s.S := fun d hd => by
      have h3 : d ≤ (b6 :: b7 :: f :: b9 :: climb M3 k3 S3 j3).sum := mem_le_sum (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))
      rw [List.sum_append] at s0'; omega
    generalize s.S = S at *
    have h6' : Gw (4^(f :: b9 :: climb M3 k3 S3 j3).length * (1024 * S)) w := h6.mono (Nat.le_mul_of_pos_left _ (by positivity))
    have : Gw (1024 * S) (f :: b9 :: climb M3 k3 S3 j3) := Gw.of_le fun d hd => (key d hd).trans (Nat.le_mul_of_pos_left _ (by norm_num))
    exact Gw.trans this h6'

#print axioms stage1_sound

end H97509
