import Arith.Join
import Arith.Moves

/-! # The third machine: reading with events, and blocks away from the fifth size -/

namespace H97509
open Real

/-! ### All together: exact blocks, blocks known by their sizes, exact blocks -/

/-- level, counter, doublings, and the doublings before each block of 7 times the total -/
def readC (C : Con) (lo hi E m x : Nat) (lA : List Nat) (b : Nat) (pb : List Pc) (y1 y : Nat) (lC : List Nat) : Option (Nat × Nat × Nat × List Nat) :=
  match rdEv 100000 (vfast m) 0 [] m x lA with
  | none => none
  | some (m1, x1, e1, us1) =>
    match readB C lo hi E m1 x1 b pb y1 y with
    | none => none
    | some (m2, c) =>
      let u2 := vfast m2
      let len := plen pb + 3
      let n := y + c + u2.2 - (x1 + (vfast m1).2 + (b + psum pb + y1 + y) + len)
      if pb.all pok = true ∧ 1 ≤ y + c then
        rdEv 100000 u2 (e1 + (3*n + m1 - m2 - len)/2) us1 m2 (y + c) lC
      else none

theorem readC_sound {C : Con} {lo hi E : ℕ} (hC : C.Ok lo hi) (hu : C.up = false) (hE : 3 ≤ E) (hP : E ≤ C.P) {m x b y1 y m' x' e' : ℕ} {pb : List Pc}
    {lA lC us' : List ℕ} (hx : 1 ≤ x) (h : readC C lo hi E m x lA b pb y1 y lC = some (m', x', e', us')) :
    EvOk 0 [] m x (lA ++ (b :: (pcs pb ++ [y1, y]) ++ lC)) m' x' e' us' := by
  unfold readC at h
  split at h
  · cases h
  rename_i m1 x1 e1 us1 h1
  split at h
  · cases h
  rename_i m2 c h2
  simp only [vfast_eq] at h h1
  split at h
  swap
  · cases h
  rename_i hh
  obtain ⟨hp, hy⟩ := hh
  have k1 := rdEv_sound _ hx h1
  obtain ⟨d, ds, g1, rfl, a1, a2, a3, a4⟩ := k1
  have g2 := readB_sound hC hE hP a4 h2
  rw [hu] at g2
  obtain ⟨e2, us2, hus, g2⟩ := g2
  rw [hus rfl] at g2
  have k3 := rdEv_sound _ hy h
  have he : (3*(y + c + (vp m2).2 - (x1 + (vp m1).2 + (b + psum pb + y1 + y) + (plen pb + 3))) + m1 - m2 - (plen pb + 3))/2 = e2 := by
    obtain ⟨n, ⟨b1, -, b3⟩, -⟩ := g2
    have hs := psum_eq hp
    have hl := plen_eq pb
    simp only [List.sum_cons, List.sum_append, List.sum_nil, List.length_cons, List.length_append, List.length_nil] at b1 b3
    rw [vp_eq, vp_eq]
    simp only
    omega
  rw [he] at k3
  have g12 := (g1.app (b :: (pcs pb ++ [y1, y]) ++ lC)).trans (g2.app lC)
  simp only [List.nil_append, List.map_nil, List.append_nil] at g12
  exact .pre g12 (by simpa [Nat.add_assoc] using k3) (fun u hu => a2 u hu) a1

/-! ### Sizes that are not next to `2 v k` -/

/-- `u` times `log_φ 2`, given to `q` bits as `l2`, as `3 z + d` in units of `2^(-P)` -/
def shiftOf (P q l2 u : Nat) : Nat × (Int × Int) :=
  let p := u * l2
  let w := p >>> (q - P)
  let w' := (p + u) >>> (q - P)
  let z := (w / 2^P) / 3
  let r := w - ((3*z) <<< P)
  (z, ((r : Int), ((r + (w' - w) + 1 : Nat) : Int)))

theorem shiftOf_ok {C : Con} {q l2 u : ℕ} (hq : C.P ≤ q) (h1 : (l2:ℝ) ≤ L 2 * 2^q) (h2 : L 2 * 2^q ≤ l2 + 1) :
    Shift C u (shiftOf C.P q l2 u).1 (shiftOf C.P q l2 u).2 := by
  have hD : ((C.D : ℤ):ℝ) = 2^C.P := by unfold Con.D; push_cast; rfl
  unfold Shift
  rw [hD]
  unfold shiftOf
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, ← Nat.mul_succ]
  obtain ⟨k, rfl⟩ : ∃ k, q = C.P + k := ⟨q - C.P, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have p0 : (0:ℝ) < 2^C.P := by positivity
  have k0 : (0:ℝ) < 2^k := by positivity
  have hw := div_lo (a := u*l2) (b := 2^k)
  have hw' := div_hi (a := u*(l2+1)) (b := 2^k) (by positivity)
  have hm : u*l2/2^k ≤ u*(l2+1)/2^k := Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
  generalize u*l2/2^k = w at *
  generalize u*(l2+1)/2^k = w' at *
  have hz : 3 * (w / 2^C.P / 3) * 2^C.P ≤ w := by
    refine le_trans (Nat.mul_le_mul_right _ (by omega : 3 * (w / 2^C.P / 3) ≤ w / 2^C.P)) (Nat.div_mul_le_self _ _)
  generalize w / 2^C.P / 3 = z at *
  push_cast at hw hw'
  rw [le_div_iff₀ k0] at hw
  rw [div_le_iff₀ k0] at hw'
  have u0 : (0:ℝ) ≤ u := Nat.cast_nonneg u
  have t1 := mul_le_mul_of_nonneg_left h1 u0
  have t2 := mul_le_mul_of_nonneg_left h2 u0
  rw [pow_add] at t1 t2
  have q1 : (w:ℝ) ≤ u * L 2 * 2^C.P := le_of_mul_le_mul_right (by nlinarith) k0
  have q2 : (u:ℝ) * L 2 * 2^C.P ≤ w' + 1 := le_of_mul_le_mul_right (by nlinarith) k0
  constructor
  · push_cast [Nat.cast_sub hz]; nlinarith
  · push_cast [Nat.cast_sub hz, Nat.cast_sub hm]; nlinarith

def farOk (C : Con) (E : Nat) (z : Nat) (d : Int × Int) : Bool :=
  let i := sint C d 7 0
  let w := (i.1 - C.two.2 - (C.K E).e) / C.D
  decide (w * C.D + C.two.2 + (C.K E).e ≤ i.1 ∧ i.2 + (C.K E).e ≤ (w+1) * C.D + C.two.1 ∧ 2*E + 40 ≤ 3*z ∧ 0 ≤ w)

theorem farOk_sound {C : Con} {lo hi E : ℕ} (hC : C.Ok lo hi) (hE : 3 ≤ E) (hP : E ≤ C.P) {u z a : ℕ} {d : ℤ × ℤ} (hd : Shift C u z d)
    (h : farOk C E z d = true) (ha : Bl lo hi 7 u a) : Far a := by
  have hi := sint_In hC E hd (f := 7) (r := 0) (by simp) ha
  unfold farOk at h
  simp only [decide_eq_true_eq] at h
  generalize ((sint C d 7 0).1 - C.two.2 - (C.K E).e) / C.D = w at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le h4
  have g1 := above2 (hC.K hE hP) hi (l := w + 3*z) (by show 2*E+40 ≤ _; omega) (by
    unfold sh; rw [Con.KD]; change _ + C.two.2 + _ ≤ _; push_cast; push_cast at h1; linarith)
  have g2 := lt_level2 (hC.K hE hP) hi (l := w + 1 + 3*z) (by show 2*E+40 ≤ _; omega) (by
    unfold sh; rw [Con.KD]; change _ ≤ _ + C.two.1; push_cast; push_cast at h2; linarith)
  intro k i hi e
  rcases (by omega : k ≤ w + 3*z ∨ w + 1 + 3*z ≤ k) with c | c
  · have := v_mono c; omega
  · have := v_mono c; omega

#print axioms farOk_sound
#print axioms readC_sound
#print axioms shiftOf_ok

end H97509
