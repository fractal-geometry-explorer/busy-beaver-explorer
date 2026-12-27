import Arith.Whole
import Arith.Exact

/-! # Reading all segments, and the last block with its exact counter -/

namespace H97509
open Real

variable {C : Con} {lo hi m0 x0 : ℕ}

/-- one climb, block by block and by far jumps -/
def rdFar (C : Con) (E : Nat) : Nat → RS → Nat → Nat → Nat → Option RS
  | 0, _, _, _, _ => none
  | n+1, s, e, q, k =>
    if k = 0 then some s else
    let J := if k < 12 then 0 else farMax C E s e q k
    match (if 1 ≤ J ∧ 6*J ≤ k then farJump C E s e q J else none) with
    | some s => rdFar C E n s (e+18*J) q (k-6*J)
    | none => match rdPair C E s e q with
      | none => none
      | some s => rdFar C E n s (e+3) q (k-1)

theorem rdFar_sound (hC : C.Ok lo hi) {E1 : ℕ} (hE1 : 3 ≤ E1) (hP1 : E1 ≤ C.P) (n : ℕ)
    {q k e : ℕ} {l r : List ℕ} {s s' : RS} (h : RSt C.up lo hi m0 x0 l s) (hm : 2*E1 + 40 ≤ s.m)
    (hj : rdFar C E1 n s e q k = some s') (hr : Cl lo hi q e k r) :
    RSt C.up lo hi m0 x0 (l ++ r) s' ∧ s.m ≤ s'.m := by
  induction n generalizing k e l r s with
  | zero => cases hj
  | succ n ih =>
    unfold rdFar at hj
    split at hj
    · rename_i hk; subst hk; cases hj; cases hr
      exact ⟨by simpa using h, le_refl _⟩
    rename_i hk
    simp only at hj
    generalize (if k < 12 then 0 else farMax C E1 s e q k) = J at *
    split at hj
    · rename_i s1 h1
      split at h1
      swap
      · cases h1
      rename_i c
      obtain ⟨k', hk'⟩ : ∃ k', k = 6*J + k' := ⟨k - 6*J, by omega⟩
      have hk2 : k - 6*J = k' := by omega
      rw [hk2] at hj
      have hr' : Cl lo hi q e (6*J + k') r := hk' ▸ hr
      clear hr hk' hk2 c hk
      obtain ⟨r1, r2, rfl, hr2, h2, m2⟩ := farJump_sound (J := J) (k := k') hC hE1 hP1 h hm h1 hr'
      obtain ⟨h3, m3⟩ := ih h2 (by omega) hj hr2
      exact ⟨by simpa using h3, by omega⟩
    · split at hj
      · cases hj
      rename_i s1 h1
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨a, b, r', rfl, ha, hb, qa, qb, hr⟩ := hr
      obtain ⟨h2, m2⟩ := rdPair_sound hC hE1 hP1 h hm h1 ha hb qa qb
      obtain ⟨h3, m3⟩ := ih h2 (by omega) hj hr
      exact ⟨by simpa using h3, by omega⟩

/-- read all segments -/
def rdAll (C : Con) (E n : Nat) : RS → List Seg → Option RS
  | s, [] => some s
  | s, .one f e q :: ss => match rdOne C E s f e q with
    | none => none
    | some s => rdAll C E n s ss
  | s, .climb e k q :: ss => match rdFar C E n s e q k with
    | none => none
    | some s => rdAll C E n s ss

theorem rdAll_sound (hC : C.Ok lo hi) {E1 : ℕ} (hE1 : 3 ≤ E1) (hP1 : E1 ≤ C.P) (n : ℕ)
    (ss : List Seg) {l r : List ℕ} {s s' : RS} (h : RSt C.up lo hi m0 x0 l s) (hm : 2*E1 + 40 ≤ s.m)
    (hj : rdAll C E1 n s ss = some s') (hr : Qs lo hi ss r) : RSt C.up lo hi m0 x0 (l ++ r) s' ∧ s.m ≤ s'.m := by
  induction ss generalizing l r s with
  | nil => cases hj; cases hr; exact ⟨by simpa using h, le_refl _⟩
  | cons g ss ih =>
    cases g with
    | one f e q =>
      obtain ⟨b, r', rfl, hb, hq, hr⟩ := hr
      unfold rdAll at hj
      split at hj
      · cases hj
      rename_i s1 h1
      obtain ⟨h2, m2⟩ := rdOne_sound hC hE1 hP1 h hm h1 hb hq
      obtain ⟨h3, m3⟩ := ih h2 (by omega) hj hr
      exact ⟨by simpa using h3, by omega⟩
    | climb e k q =>
      obtain ⟨r1, r2, rfl, h1, hr⟩ := hr
      unfold rdAll at hj
      split at hj
      · cases hj
      rename_i s1 h2
      obtain ⟨h3, m3⟩ := rdFar_sound hC hE1 hP1 n h hm h2 h1
      obtain ⟨h4, m4⟩ := ih h3 (by omega) hj hr
      exact ⟨by simpa using h4, by omega⟩

/-- one more block, with what is added to it: level and addition -/
def rdC (C : Con) (E : Nat) (s : RS) (f e q : Nat) : Option (Nat × Nat) :=
  if ¬ (f = 1 ∨ f = 3 ∨ f = 7) then none else
  match ups (C.K E) s.m s.p (C.iv s.f s.e) with
  | none => none
  | some (l, p) => match zeros (C.K E) 3 l p q (C.iv f e) with
    | none => none
    | some (m, _) => some (m, m - l)

theorem rdC_sound (hC : C.Ok lo hi) {E : ℕ} (hE : 3 ≤ E) (hP : E ≤ C.P) {l : List ℕ} {s : RS} {f e q b m c : ℕ}
    (h : RSt C.up lo hi m0 x0 l s) (hm : 2*E + 40 ≤ s.m) (hr : rdC C E s f e q = some (m, c)) (hb : Bl lo hi f e b) (hq : b % 2 = q) :
    Go C.up m0 x0 (l ++ [b]) m (b+c) [] ∧ 1 ≤ c ∧ c ≤ 3 ∧ s.m < m := by
  obtain ⟨a, d, g, h1, h3, hp, ha, hf⟩ := h
  unfold rdC at hr
  split at hr
  · cases hr
  rename_i hf'
  rw [not_not] at hf'
  split at hr
  · cases hr
  rename_i l' p h0
  split at hr
  · cases hr
  rename_i m' p' h2
  cases hr
  obtain ⟨x, g1, r1, r2, r3, r4⟩ := ups_sound (hC.K hE hP) (iv_In hC E hf ha) hm h1 (by omega) hp h0 [b]
  obtain ⟨c', g2, s1, s2, s3, s4, s5⟩ := zeros_sound (hC.K hE hP) (iv_In hC E hf' hb) 3 l' p q x 0 (by show 2*E+40 ≤ l'; omega) r1 r2 r3 (by simpa using hq) (by omega) h2 []
  obtain rfl : c' = m - l' := by omega
  exact ⟨((g.app [b]).trans g1).trans (by change Go C.up _ _ _ _ _ _ at g2; simpa using g2), by omega, by omega, by omega⟩

/-! ### Pieces as segments -/

/-- `(f, e)` with `a` about `f * 2^e * B` -/
def fexp (lo hi a : Nat) : Option (Nat × Nat) :=
  let ok := fun f e => decide ((f * lo) <<< e ≤ a ∧ a ≤ (f * hi) <<< e)
  let k := Nat.log2 a - Nat.log2 lo
  [(1, k), (1, k+1), (1, k-1), (3, k-1), (3, k-2), (3, k), (7, k-2), (7, k-3), (7, k-1)].find? fun u => ok u.1 u.2

theorem fexp_spec {lo hi a f e : Nat} (h : fexp lo hi a = some (f, e)) : Bl lo hi f e a := by
  have h1 := List.find?_some h
  simp only [Nat.shiftLeft_eq, decide_eq_true_eq] at h1
  constructor
  · rw [Nat.mul_right_comm]; exact h1.1
  · rw [Nat.mul_right_comm]; exact h1.2

/-- a piece as a segment -/
def Pc.seg (lo hi : Nat) : Pc → Option Seg
  | .one a => match fexp lo hi a with
    | some (f, e) => some (.one f e (a % 2))
    | none => none
  | .cl M k S j =>
    let V := vf (M+2) + 1
    let e := (Nat.log2 S - Nat.log2 lo)
    let ok := fun e => decide (lo <<< e ≤ S ∧ S + V ≤ hi <<< e)
    let q := (vf (M+2) + vf (M+1) + 1) % 2
    if 1 ≤ j ∧ j + 2*k ≤ V ∧ (S + j + vf (M+2)) % 2 = q then
      if ok e then some (.climb e k q) else if ok (e+1) then some (.climb (e+1) k q) else if ok (e-1) then some (.climb (e-1) k q) else none
    else none

theorem Pc.seg_spec {lo hi : Nat} {p : Pc} {g : Seg} (h : p.seg lo hi = some g) (ss : List Seg) (l : List Nat) (hl : Qs lo hi ss l) :
    Qs lo hi (g :: ss) (p.list ++ l) := by
  cases p with
  | one a =>
    unfold Pc.seg at h
    simp only at h
    split at h
    · rename_i f e h1
      cases h
      exact ⟨a, l, rfl, fexp_spec h1, rfl, hl⟩
    · cases h
  | cl M k S j =>
    unfold Pc.seg at h
    simp only [vf_eq, decide_eq_true_eq, Nat.shiftLeft_eq] at h
    split at h
    swap
    · cases h
    rename_i c
    have key : ∀ e, lo * 2^e ≤ S ∧ S + (v (M+2) + 1) ≤ hi * 2^e → Cl lo hi ((v (M+2) + v (M+1) + 1) % 2) e k (climb M k S j) := fun e he =>
      climb_cl M (v (M+2) + 1) lo hi _ (by omega) rfl k S j e c.1 c.2.1 c.2.2 (by rw [Nat.mul_comm]; exact he.1) (by rw [Nat.mul_comm (2^e)]; exact he.2)
    split at h
    · rename_i h1; cases h; exact ⟨_, l, rfl, key _ h1, hl⟩
    split at h
    · rename_i h1; cases h; exact ⟨_, l, rfl, key _ h1, hl⟩
    split at h
    · rename_i h1; cases h; exact ⟨_, l, rfl, key _ h1, hl⟩
    · cases h

def segsOf (lo hi : Nat) : List Pc → Option (List Seg)
  | [] => some []
  | p :: ps => match p.seg lo hi, segsOf lo hi ps with
    | some g, some gs => some (g :: gs)
    | _, _ => none

theorem segsOf_spec {lo hi : Nat} : ∀ {ps : List Pc} {ss : List Seg}, segsOf lo hi ps = some ss → Qs lo hi ss (pcs ps)
  | [], _, h => by cases h; rfl
  | p :: ps, ss, h => by
    unfold segsOf at h
    split at h
    · rename_i g gs h1 h2
      cases h
      rw [pcs_cons]
      exact p.seg_spec h1 _ _ (segsOf_spec h2)
    · cases h

end H97509
