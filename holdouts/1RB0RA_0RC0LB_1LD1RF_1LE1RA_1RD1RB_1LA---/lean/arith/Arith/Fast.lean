import Arith.Defs

/-! # The same computations without computing `v m` anew each time -/

namespace H97509

/-- `pstep` with `u = (v m, v (m+1))` given -/
def pstepU (u : Nat × Nat) (t : PS) : Option PS :=
  let m := t.m
  let j := t.j
  let e := t.e
  let s := t.ps
  let v0 := u.1
  let v1 := u.2
  if v0 + 2 ≤ j then
    some (t.push (m+1) (j - v0 - 1) t.L [.one 1 e ((s+j)%2)] 1 j j)
  else if j < v0 then
    let q := (v0 + (v1 - v0 - 2) + 1) % 2
    let k := (v0 + 1 - j) / 2
    if 1 ≤ j ∧ 2 ≤ m ∧ (s + j + v0) % 2 = q then some (t.push m (j+2*k) t.L [.climb e k q] (3*k) (v0+1) s) else none
  else if m = 0 then none else
  match t.L with
  | [] => none
  | a :: L =>
    let v2 := v1 + v0 + 2
    let v3 := v2 + v1 + 2
    if j = v0 then
      let y1 := s + v0 + v1 + 2
      let S1 := s + a + y1
      let j1 := a + v0 + 2
      some (t.push (m+1) (a+1) L [.one 1 (e+1) ((S1+j1)%2), .one 1 e (y1%2)] 2 (8*(a+v3)+100) j1)
    else
      let N := s + j + 1
      let R := s + a
      let y1 := N + 1
      if a + 2 ≤ v1 then
        let y2 := N + R + a + v1 + 1
        let S2 := s + 1 + y1 + y2
        some (t.push (m+1) 1 ((a+1) :: L) [.one 1 (e+3) ((S2+v0)%2), .one 3 (e+1) (y2%2), .one 1 e (y1%2)] 4 (8*(a+v3)+100) v0)
      else if v1 + 2 ≤ a ∧ a + 3 ≤ v3 then
        let y2 := N + s + 1
        let y3 := v0 + 5
        some (t.push (m+1) 1 ((a+1) :: L) [.one 3 (e+2) (y3%2), .one 1 (e+1) (y2%2), .one 1 e (y1%2)] 4 (8*(a+v3)+100)
          (s+1+y1+y2+y3))
      else if v3 + 1 ≤ a ∧ a + 2 ≤ 2*v3 ∧ 3 ≤ v1 then
        let y2 := N + s + 1
        let N3 := N + s + (a + v1 + 1) + R + y1
        let y3 := N3 + 1
        let r := s + 1 + y1 + y2 + y3
        let y4 := r + v1 + 1
        let S := r + y4
        some (t.push (m+1) 3 ((a+1) :: L)
          [.one 1 (e+6) ((S+v0)%2), .one 7 (e+3) (y4%2), .one 1 (e+2) (y3%2), .one 1 (e+1) (y2%2), .one 1 e (y1%2)] 7
          (100*(a+v3)+100) v0)
      else none


/-- `(v m', v (m'+1))` from `u = (v m, v (m+1))` -/
def adv (u : Nat × Nat) (m m' : Nat) : Nat × Nat :=
  if m' = m then u else if m' = m+1 then (u.2, u.2 + u.1 + 2) else vp m'

def prunU (n : Nat) : Nat → Nat × Nat → PS → Option PS
  | 0, _, _ => none
  | f+1, u, t => if t.L.length ≤ n then some t else match pstepU u t with
    | none => none
    | some t' => prunU n f (adv u t.m t'.m) t'

/-- the counter through exact blocks, down to `x ≤ v m` after the last one: level and counter -/
def rdExactU : Nat → Nat × Nat → Nat → Nat → List Nat → Option (Nat × Nat)
  | 0, _, _, _, _ => none
  | n+1, u, m, x, l =>
    let v0 := u.1
    let w := (u.2, u.2 + u.1 + 2)
    if v0 + 2 ≤ x then rdExactU n w (m+1) (x - v0 - 1) l
    else if x < v0 then
      if 1 ≤ x ∧ 2 ≤ m then match l with
        | [] => some (m, x)
        | _ => rdExactU n u m (x + 2*((v0 + 1 - x)/2)) l
      else none
    else match m, l with
      | _, [] => if x = v0 then some (m, x) else none
      | 0, _ => none
      | m+1, a :: l =>
        if x = v0 then rdExactU n w (m+2) (a+1) l
        else let v2 := w.1; let v4 := w.2 + w.1 + 2
          if a = v2 ∨ a = v2 + 1 ∨ a + 1 = v4 ∨ a = v4 ∨ 2 * v4 ≤ a + 1 then none
        else rdExactU n w (m+2) (if v2 < a then 3 else 1) ((a+1) :: l)


theorem pstepU_eq (t : PS) : pstepU (vp t.m) t = pstep t := by
  have h : (vp t.m).2 - (vp t.m).1 - 2 = vf (t.m-1) := by
    rw [vp_eq, vf_eq]
    cases h : t.m with
    | zero => decide
    | succ m =>
      show v (m+2) - v (m+1) - 2 = v m
      have : v (m+2) = v (m+1) + v m + 2 := rfl
      omega
  unfold pstepU pstep
  simp only [h]
  rfl

theorem adv_eq (m m' : Nat) : adv (vp m) m m' = vp m' := by
  unfold adv
  split
  · subst_vars; rfl
  split
  · subst_vars; rfl
  · rfl

theorem prunU_eq (n f : Nat) (t : PS) : prunU n f (vp t.m) t = prun n f t := by
  induction f generalizing t with
  | zero => rfl
  | succ f ih =>
    unfold prunU prun
    rw [pstepU_eq]
    split
    · rfl
    cases pstep t with
    | none => rfl
    | some t' => simp only [adv_eq, ih]

theorem rdExactU_eq (n m x : Nat) (l : List Nat) : rdExactU n (vp m) m x l = rdExact n m x l := by
  induction n generalizing m x l with
  | zero => rfl
  | succ n ih =>
    have e1 : ((vp m).2, (vp m).2 + (vp m).1 + 2) = vp (m+1) := rfl
    unfold rdExactU rdExact
    simp only [e1, ih]
    have e2 : (vp m).1 = v m := by rw [vp_eq]
    simp only [e2, vf_eq]
    split
    · rfl
    split
    · split
      · cases l with
        | nil => rfl
        | cons a l => rfl
      · rfl
    cases l with
    | nil => rfl
    | cons a l => cases m with
      | zero => rfl
      | succ m =>
        have e3 : (vp (m+1)).2 = v (m+2) := by rw [vp_eq]
        have e4 : v (m+2) + v (m+1) + 2 + v (m+2) + 2 = v (m+4) := rfl
        have e5 : ∀ x l, rdExactU n (vp (m+1+1)) (m+2) x l = rdExact n (m+2) x l := fun x l => ih (m+2) x l
        simp only [e3, e4, e5]

/-! ### Exact rounds from the start -/

/-- a round start with the blocks in two lists (the second one last block first), their sum, and `(v m, v (m+1))` -/
structure XS where
  m : Nat
  j : Nat
  F : List Nat
  B : List Nat
  N : Nat
  s : Nat
  u : Nat × Nat

def XS.nums (x : XS) : Nums := ⟨x.m, x.j, x.F ++ x.B.reverse, x.N⟩

def XS.of (t : Nums) : XS := ⟨t.m, t.j, t.r, [], t.N, t.r.sum, vp t.m⟩

/-- `(v (m-1), v m)` from `(v m, v (m+1))`, for `m ≥ 1` -/
def back (u : Nat × Nat) : Nat × Nat := (u.2 - u.1 - 2, u.1)
def forth (u : Nat × Nat) : Nat × Nat := (u.2, u.2 + u.1 + 2)

def xstep (x : XS) : Option XS :=
  let v0 := x.u.1
  let v1 := x.u.2
  if v0 + 2 ≤ x.j then
    some ⟨x.m+1, x.j - v0 - 1, x.F, (x.N+1) :: x.B, x.N + 1 + (x.j - v0 - 2) + x.s, x.s + (x.N+1), forth x.u⟩
  else match x.F with
  | [] => (nstep x.nums).map XS.of
  | a :: F => match x.m with
    | 0 => (nstep x.nums).map XS.of
    | m+1 =>
      if x.j = v0 + 1 ∧ a + 2 ≤ v1 then
        some ⟨m, v1 + 1, (a+1) :: F, (x.N+1) :: x.B, 3*x.N + 3*(x.s - a) + a + v1, x.s + 1 + (x.N+1), back x.u⟩
      else if x.j = v0 then some ⟨m, v1 + 1 + a, F, x.B, x.N + v1 + 2, x.s - a, back x.u⟩
      else if x.j + 1 < v0 then match m with
        | 0 => none
        | m+1 => some ⟨m, v0 + x.j + 2, a :: F, x.B, 2*x.N + x.s + (v0 - x.j - 2) + 1, x.s, back (back x.u)⟩
      else (nstep x.nums).map XS.of

def xiter : Nat → XS → Option XS
  | 0, x => some x
  | k+1, x => match xstep x with
    | none => none
    | some y => xiter k y

structure XS.Ok (x : XS) : Prop where
  s : x.s = (x.F ++ x.B.reverse).sum
  u : x.u = vp x.m

theorem XS.of_ok (t : Nums) : (XS.of t).Ok := ⟨by simp [XS.of], rfl⟩
theorem XS.of_nums (t : Nums) : (XS.of t).nums = t := by simp [XS.of, XS.nums]

theorem back_eq (m : Nat) : back (vp (m+1)) = vp m := by
  rw [vp_eq, vp_eq]; unfold back
  have : v (m+2) = v (m+1) + v m + 2 := rfl
  apply Prod.ext
  · show v (m+2) - v (m+1) - 2 = v m; omega
  · rfl

theorem xstep_eq {x y : XS} (g : x.Ok) (h : xstep x = some y) : nstep x.nums = some y.nums ∧ y.Ok := by
  have gen : ∀ {z}, (nstep x.nums).map XS.of = some z → nstep x.nums = some z.nums ∧ z.Ok := by
    intro z hz
    rw [Option.map_eq_some_iff] at hz
    obtain ⟨t, h1, rfl⟩ := hz
    rw [XS.of_nums]; exact ⟨h1, XS.of_ok t⟩
  obtain ⟨m, j, F, B, N, s, u⟩ := x
  obtain ⟨hs, hu⟩ := g
  simp only at hs hu
  subst hs hu
  unfold xstep at h
  simp only at h
  split at h
  · rename_i c
    cases h
    refine ⟨?_, ⟨by simp; omega, rfl⟩⟩
    unfold nstep XS.nums
    simp only [vf, c, ↓reduceIte]
    simp
  rename_i c1
  split at h
  · exact gen h
  rename_i a F'
  split at h
  · exact gen h
  rename_i m
  split at h
  · rename_i c2
    cases h
    refine ⟨?_, ⟨by simp; omega, back_eq m⟩⟩
    unfold nstep XS.nums
    simp only [vf, List.cons_append]
    have e1 : (vp (m+1+1)).1 = (vp (m+1)).2 := rfl
    simp only [c2.1, e1, c2.2, ↓reduceIte]
    simp <;> omega
  rename_i c2
  split at h
  · rename_i c3
    cases h
    refine ⟨?_, ⟨by simp, back_eq m⟩⟩
    unfold nstep XS.nums
    simp only [vf, List.cons_append]
    have c4 : ¬ (vp (m+1)).1 = (vp (m+1)).1 + 1 := by omega
    simp only [c3, c4, show ¬ (vp (m+1)).1 + 2 ≤ (vp (m+1)).1 by omega, ↓reduceIte]
    rfl
  rename_i c3
  split at h
  · rename_i c4
    split at h
    · cases h
    rename_i m
    cases h
    refine ⟨?_, ⟨rfl, by simp only; rw [back_eq, back_eq]⟩⟩
    unfold nstep XS.nums
    simp only [vf, List.cons_append]
    have e1 : (vp (m+2)).1 = (vp m.succ.succ).1 := rfl
    simp only [c1, c3, show ¬ j = (vp m.succ.succ).1 + 1 by omega, show ¬ (vp (m+2)).1 = j + 1 by omega, ↓reduceIte]
  · exact gen h

theorem xiter_eq (k : Nat) {x y : XS} (g : x.Ok) (h : xiter k x = some y) : iter k x.nums = some y.nums := by
  induction k generalizing x with
  | zero => cases h; rfl
  | succ k ih =>
    unfold xiter at h
    split at h
    · cases h
    rename_i z hz
    obtain ⟨h1, h2⟩ := xstep_eq g hz
    simp only [iter, h1, Option.bind_some]
    exact ih h2 h

/-! ### All together -/

/-- the whole computation: `k0` rounds, then the producer until `left` exact blocks are left, then the reader up to the
fatal block -/
def check (P E1 E2 k0 left : Nat) (s : Nums) : Bool :=
  match xiter k0 (XS.of s) with
  | none => false
  | some x =>
    let s0 := x.nums
    let sm := s0.r.sum
    match prunU left 1000000 (vp s0.m) ⟨s0.m, s0.j, s0.r, [], 0, sm, sm, sm % 2⟩ with
    | none => false
    | some t => match mkCon P t.lo t.hi with
      | none => false
      | some C =>
        let cs := cells C
        if s0.N + 1 = sm + s0.j ∧ 0 < t.lo ∧ t.lo ≤ t.hi ∧ 3 ≤ E1 ∧ E1 ≤ P ∧ 3 ≤ E2 ∧ E2 ≤ P ∧ tableOk C cs E2 ∧
          rangeOk C cs (cut0 C) then
          match rdExactU 1000000 (vp t.m) t.m t.j t.L, t.segs.reverse with
          | some (m, x), .one f e q :: ss =>
            if 1 ≤ x ∧ 2*E1 + 40 ≤ m ∧ (f = 1 ∨ f = 3 ∨ f = 7) then
              match zeros (C.K E1) 3 m (x%2) q (C.iv f e) with
              | none => false
              | some (m, p) => (rdSegs C (convs (2*P) (3*C.two.1) C.D 1 0 0 1) cs E1 E2 1000000 ⟨m, p, f, e⟩ ss).isSome
            else false
          | _, _ => false
        else false

end H97509
