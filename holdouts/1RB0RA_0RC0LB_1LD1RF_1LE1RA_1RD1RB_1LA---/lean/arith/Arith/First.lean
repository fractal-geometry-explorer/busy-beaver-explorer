import Arith.Reader2

/-! # The first blocks are read

`x` holds the queue in pieces.  `readB` reads the exact blocks of the first pieces, then the rest through their sizes, and gives level and
counter after the last one exactly. -/

namespace H97509
open Real

def Pc.len : Pc → Nat
  | .one _ => 1
  | .cl _ k _ _ => 2*k

def Pc.sum : Pc → Nat
  | .one a => a
  | .cl M k S j => ctot M k S j - S

def pok : Pc → Bool
  | .one _ => true
  | .cl _ _ _ j => 1 ≤ j

theorem climb_length (M : Nat) : ∀ k S j, (climb M k S j).length = 2*k
  | 0, _, _ => rfl
  | k+1, S, j => by simp [climb, climb_length M k]; omega

theorem Pc.len_eq (p : Pc) : p.list.length = p.len := by
  cases p <;> simp [Pc.list, Pc.len, climb_length]

theorem Pc.sum_eq {p : Pc} (h : pok p = true) : p.list.sum = p.sum := by
  cases p with
  | one a => simp [Pc.list, Pc.sum]
  | cl M k S j => simp only [Pc.list, Pc.sum]; rw [ctot_eq (by simpa [pok] using h)]; omega

def plen (l : List Pc) : Nat := (l.map Pc.len).sum
def psum (l : List Pc) : Nat := (l.map Pc.sum).sum

theorem plen_eq : ∀ l : List Pc, (pcs l).length = plen l
  | [] => rfl
  | p :: l => by rw [pcs_cons, List.length_append, p.len_eq, plen_eq l]; simp [plen]

theorem psum_eq : ∀ {l : List Pc}, l.all pok = true → (pcs l).sum = psum l
  | [], _ => rfl
  | p :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [pcs_cons, List.sum_append, Pc.sum_eq h.1, psum_eq h.2]; simp [psum]

/-! ### Exact blocks -/

/-- like `rdExact`, with `u = (v m, v (m+1))`, the doublings `e` so far and the doublings `us` before each block of 7 times the total -/
def rdEv : Nat → Nat × Nat → Nat → List Nat → Nat → Nat → List Nat → Option (Nat × Nat × Nat × List Nat)
  | 0, _, _, _, _, _, _ => none
  | n+1, u, e, us, m, x, l =>
    let v0 := u.1
    let w := (u.2, u.2 + u.1 + 2)
    if v0 + 2 ≤ x then rdEv n w (e+1) us (m+1) (x - v0 - 1) l
    else if x < v0 then
      if 1 ≤ x ∧ 2 ≤ m then match l with
        | [] => some (m, x, e, us)
        | _ => let k := (v0 + 1 - x)/2; rdEv n u (e+3*k) us m (x + 2*k) l
      else none
    else match m, l with
      | _, [] => if x = v0 then some (m, x, e, us) else none
      | 0, _ => none
      | m+1, a :: l =>
        let v2 := w.1
        let v3 := w.2
        let v4 := v3 + v2 + 2
        if x = v0 then rdEv n (v2, v3) (e+2) us (m+2) (a+1) l
        else if a = v2 ∨ a = v2 + 1 ∨ a + 1 = v4 ∨ a = v4 ∨ 2 * v4 ≤ a + 1 then none
        else rdEv n (v2, v3) (e + if v2 < a then 7 else 4) (if v4 < a then (e+3) :: us else us) (m+2) (if v2 < a then 3 else 1) ((a+1) :: l)

/-- what `rdEv` says -/
def EvOk (e : ℕ) (us : List ℕ) (m x : ℕ) (l : List ℕ) (m' x' e' : ℕ) (us' : List ℕ) : Prop :=
  ∃ d ds, GoU d ds m x l m' x' [] ∧ e' = e + d ∧ (∀ u ∈ ds, e + u ∈ us') ∧ (∀ u ∈ us, u ∈ us') ∧ 1 ≤ x' ∧ x' ≤ v m'

theorem EvOk.pre {e d : ℕ} {us ds : List ℕ} {m x m1 x1 m' x' e' : ℕ} {l l1 us1 us' : List ℕ} (g : GoU d ds m x l m1 x1 l1)
    (h : EvOk (e+d) us1 m1 x1 l1 m' x' e' us') (h1 : ∀ u ∈ us, u ∈ us1) (h2 : ∀ u ∈ ds, e + u ∈ us1) : EvOk e us m x l m' x' e' us' := by
  obtain ⟨d', ds', g', rfl, k1, k2, k3⟩ := h
  refine ⟨d + d', _, g.trans g', by omega, ?_, fun u hu => k2 u (h1 u hu), k3⟩
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact k2 _ (h2 u hu)
  · obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
    have := k1 u' hu'
    rwa [Nat.add_assoc] at this

theorem rdEv_sound (n : ℕ) {e m x m' x' e' : ℕ} {l us us' : List ℕ} (hx : 1 ≤ x) (h : rdEv n (vp m) e us m x l = some (m', x', e', us')) :
    EvOk e us m x l m' x' e' us' := by
  induction n generalizing e us m x l with
  | zero => cases h
  | succ n ih =>
    have p : ∀ m, vp m = (v m, v (m+1)) := vp_eq
    unfold rdEv at h
    simp only [p] at h ih
    split at h
    · rename_i c
      exact .pre (GoU.up l c) (ih (by omega) h) (fun _ h => h) (by simp)
    rename_i c1
    split at h
    · rename_i c2
      split at h
      swap
      · cases h
      rename_i c3
      split at h
      · cases h; exact ⟨0, [], .refl _ _ _, rfl, by simp, fun _ h => h, c3.1, c2.le⟩
      · obtain ⟨m, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        exact .pre (GoU.turns l _ c3.1 (by omega)) (ih (by omega) h) (fun _ h => h) (by simp)
    rename_i c2
    cases l with
    | nil =>
      simp only at h
      split at h
      · rename_i c3; cases h; exact ⟨0, [], .refl _ _ _, rfl, by simp, fun _ h => h, hx, c3.le⟩
      · cases h
    | cons a l' => cases m with
      | zero => cases h
      | succ m =>
        simp only at h
        split at h
        · rename_i c3
          refine .pre (d := 2) (by rw [c3]; exact GoU.eat m a l') (ih (by omega) h) (fun _ h => h) (by simp)
        · rename_i c3
          split at h
          · cases h
          rename_i c4
          rw [show x = v (m+1) + 1 by omega]
          refine .pre (GoU.zero m a l' c4) (ih (by split <;> omega) h) ?_ ?_
          · intro u hu; split
            · exact List.mem_cons_of_mem _ hu
            · exact hu
          · intro u hu
            have e4 : v (m+4) = v (m+3) + v (m+2) + 2 := rfl
            split at hu
            · rename_i c5
              have c6 : v (m+1+1) + v (m+1) + 2 + v (m+1+1) + 2 < a := by
                have e3 : v (m+3) = v (m+2) + v (m+1) + 2 := rfl
                have : v (m+1+1) = v (m+2) := rfl
                omega
              rw [if_pos c6]
              simp at hu; subst hu; simp
            · cases hu

/-! ### Blocks known by their sizes -/

/-- the block `b`, the pieces `pb`, and the blocks `y1`, `y` -/
def readB (C : Con) (lo hi E m x b : Nat) (pb : List Pc) (y1 y : Nat) : Option (Nat × Nat) :=
  match fexp lo hi b, segsOf lo hi (pb ++ [.one y1]), fexp lo hi y with
  | some (f, e), some ss, some (g, d) =>
    if 1 ≤ x ∧ 2*E + 40 ≤ m ∧ (f = 1 ∨ f = 3 ∨ f = 7) then
      match zeros (C.K E) 3 m (x%2) (b%2) (C.iv f e) with
      | none => none
      | some (m, p) =>
        if 2*E + 40 ≤ m then
        match rdAll C E 1000000 ⟨m, p, f, e⟩ ss with
        | none => none
        | some s => if 2*E + 40 ≤ s.m then rdC C E s g d (y%2) else none
        else none
    else none
  | _, _, _ => none

theorem readB_sound {C : Con} {lo hi E : ℕ} (hC : C.Ok lo hi) (hE : 3 ≤ E) (hP : E ≤ C.P) {m x b y1 y m' c : ℕ} {pb : List Pc} (hx : x ≤ v m)
    (h : readB C lo hi E m x b pb y1 y = some (m', c)) : Go C.up m x (b :: (pcs pb ++ [y1, y])) m' (y+c) [] := by
  unfold readB at h
  split at h
  swap
  · cases h
  rename_i f e ss g d hb hss hy
  split at h
  swap
  · cases h
  rename_i hh
  obtain ⟨x1', hm, hf⟩ := hh
  split at h
  · cases h
  rename_i m2 p hz
  split at h
  swap
  · cases h
  rename_i hm2
  split at h
  · cases h
  rename_i s hs
  split at h
  swap
  · cases h
  rename_i hsm
  obtain ⟨c', g2, c1, c3, cp, cm, _⟩ := zeros_sound (hC.K hE hP) (iv_In hC E hf (fexp_spec hb)) 3 m (x%2) (b%2) x 0 hm x1' hx rfl
    rfl (by omega) hz []
  have st : RSt C.up lo hi m x [b] ⟨m2, p, f, e⟩ :=
    ⟨b, c', (by change Go C.up _ _ _ _ _ _ at g2; simpa using g2), c1, c3, cp, fexp_spec hb, hf⟩
  obtain ⟨h3, m3⟩ := rdAll_sound hC hE hP _ ss st (by simpa using hm2) hs (segsOf_spec hss)
  obtain ⟨g4, _⟩ := rdC_sound hC hE hP h3 hsm h (fexp_spec hy) rfl
  simpa [pcs_append, pcs_cons, Pc.list, pcs] using g4

end H97509
