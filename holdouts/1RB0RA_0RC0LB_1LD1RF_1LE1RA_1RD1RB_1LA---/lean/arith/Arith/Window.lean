import Arith.Bound
import Arith.Stretch

/-! # The last blocks, from every possible state

`run`: from a list of states (level, parity of the counter) through blocks of known size and parity.  Where the machine halts the
state is dropped.  All levels may be shifted by a multiple of 3. -/

namespace H97509
open Real

section
variable (K : Prec)

/-- the block (parity `q`) at level `l` with parity `p`: halt, or level and parity after it -/
def wz : Nat → Nat → Nat → Nat → Int × Int → Option (Option (Nat × Nat))
  | 0, _, _, _, _ => none
  | n+1, l, p, q, i =>
    if p = pv l then some (some (l+1, (q+1) % 2))
    else if fine K l i then wz n (l+1) 1 ((q+1) % 2) i
    else if (l+3) * K.D + K.two.2 + K.e ≤ i.1 then some none else none

/-- one block, and up to the level that fits -/
def wstep (q : Nat) (i : Int × Int) (s : Nat × Nat) : Option (List (Nat × Nat)) :=
  match wz K 3 s.1 s.2 q i with
  | none => none
  | some none => some []
  | some (some (m, p)) => match ups K m p i with
    | none => none
    | some t => some [t]

/-- all states -/
def wsteps (q : Nat) (i : Int × Int) : List (Nat × Nat) → Option (List (Nat × Nat))
  | [] => some []
  | s :: S => match wstep K q i s, wsteps q i S with
    | some a, some b => some ((a ++ b).eraseDups)
    | _, _ => none

def wrun : List (Nat × (Int × Int)) → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], S => some S
  | (q, i) :: ks, S => match wsteps K q i S with
    | none => none
    | some S => wrun ks S
end

variable {K : Prec} {Dead : Nums → Prop}

theorem wz_sh (n l p q z : ℕ) (i : ℤ × ℤ) :
    wz K n (l+3*z) p q (sh K z i) = (wz K n l p q i).map (Option.map fun u => (u.1 + 3*z, u.2)) := by
  induction n generalizing l p q with
  | zero => rfl
  | succ n ih =>
    unfold wz
    have a1 : (((l+3*z : ℕ):ℤ) + 3) * K.D + K.two.2 + K.e ≤ (sh K z i).1 ↔ ((l:ℤ)+3) * K.D + K.two.2 + K.e ≤ i.1 := by
      unfold sh; push_cast; constructor <;> intro h <;> linarith
    rw [pv_add, fine_sh, show l + 3*z + 1 = l+1+3*z by omega, ih]
    simp only [a1]
    split_ifs <;> simp

theorem wstep_sh (q z : ℕ) (i : ℤ × ℤ) (s : ℕ × ℕ) :
    wstep K q (sh K z i) (s.1+3*z, s.2) = (wstep K q i s).map (List.map fun u => (u.1 + 3*z, u.2)) := by
  unfold wstep
  simp only [wz_sh]
  rcases wz K 3 s.1 s.2 q i with _ | _ | ⟨m, p⟩
  · rfl
  · rfl
  · simp only [Option.map_some, ups_sh]
    cases ups K m p i <;> rfl

/-- a state: the counter fits its level -/
def Fit (l x : ℕ) : Prop := 1 ≤ x ∧ x ≤ v l + 1

theorem wz_sound (H : Rules Dead) (hK : K.Ok) {k : ℤ × ℤ} {b : ℕ} (hb : In K k b) (y : List ℕ) (n : ℕ) (l p q x c : ℕ) (hl : 2*K.E + 40 ≤ l)
    (hx : Fit l x) (hp : x % 2 = p) (hq : (b+c) % 2 = q) (hc : c + n ≤ 6) {r : Option (ℕ × ℕ)} (h : wz K n l p q k = some r) :
    match r with
    | none => DeadAt Dead l x ((b+c) :: y)
    | some (m', p') => ∃ c', Mid l x ((b+c) :: y) m' (b+c') y ∧ 1 ≤ c' ∧ c' ≤ 6 ∧ (b+c') % 2 = p' ∧ l < m' := by
  induction n generalizing l p q x c with
  | zero => cases h
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
    unfold wz at h
    rcases Mid.climb (a := b+c) y hx.1 hx.2 with ⟨e, g⟩ | ⟨e, g⟩ <;> rw [hp] at e
    · rw [ite_eq_left e] at h
      cases h
      exact ⟨c+1, g, by omega, by omega, by omega, by omega⟩
    rw [ite_eq_right e] at h
    split at h
    · rename_i c2
      have g2 := g.trans (Go.zero (u := true) (m+1) (b+c) y (fine_sound hK hb hl (by omega) c2).1 (by simp)).mid
      have hv : 3 ≤ v (m+3) := v_mono (show 2 ≤ m+3 by omega)
      have hx1 : (if v (m+1+2) < b+c then 3 else 1) = 1 ∨ (if v (m+1+2) < b+c then 3 else 1) = 3 := by split <;> simp
      generalize (if v (m+1+2) < b+c then 3 else 1) = x1 at *
      have := ih (m+3) 1 ((q+1) % 2) x1 (c+1) (by omega) ⟨by omega, by omega⟩ (by omega) (by omega) (by omega) h
      rcases r with _ | ⟨m', p'⟩
      · exact g2.dead H this
      · obtain ⟨c', g', r1, r2, r3, r4⟩ := this
        exact ⟨c', g2.trans g', r1, r2, r3, by omega⟩
    · split at h
      · rename_i c3
        cases h
        have big := above2 hK hb (l := m+2+3) (by omega) (by push_cast at c3 ⊢; exact c3)
        refine g.dead H fun z N => H.fatal ⟨m+1, b+c, y ++ z, N, by simp, ?_⟩
        show 2 * v (m+2+3) ≤ b + c; omega
      · cases h

theorem wstep_sound (H : Rules Dead) (hK : K.Ok) {k : ℤ × ℤ} {b c l x q : ℕ} (hb : In K k b) (hc : c ≤ 3) (y : List ℕ) (hl : 2*K.E + 40 ≤ l)
    (hx : Fit l x) (hq : (b+c) % 2 = q) {S : List (ℕ × ℕ)} (h : wstep K q k (l, x%2) = some S) :
    DeadAt Dead l x ((b+c) :: y) ∨ ∃ s ∈ S, ∃ x', Mid l x ((b+c) :: y) s.1 x' y ∧ Fit s.1 x' ∧ x' % 2 = s.2 ∧ l ≤ s.1 := by
  unfold wstep at h
  split at h
  · cases h
  · rename_i h1
    exact .inl (wz_sound H hK hb y 3 l _ q x c hl hx rfl hq (by omega) h1)
  · rename_i m p h1
    obtain ⟨c', g, r1, r2, r3, r4⟩ := wz_sound H hK hb y 3 l _ q x c hl hx rfl hq (by omega) h1
    split at h
    · cases h
    · rename_i t h2
      cases h
      obtain ⟨x', g', s1, s2, s3, s4⟩ := ups_sound hK hb (by omega) r1 r2 r3 h2 y
      exact .inr ⟨t, by simp, x', g.trans g'.mid, ⟨s1, by omega⟩, s3, by omega⟩

theorem wsteps_mem {q : ℕ} {k : ℤ × ℤ} : ∀ {S S' : List (ℕ × ℕ)}, wsteps K q k S = some S' → ∀ s ∈ S, ∃ S1, wstep K q k s = some S1 ∧ ∀ t ∈ S1, t ∈ S'
  | [], _, _, s, hs => by simp at hs
  | s0 :: S, S', h, s, hs => by
    unfold wsteps at h
    split at h
    · rename_i a b h1 h2
      cases h
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨a, h1, fun t ht => List.mem_eraseDups.mpr (List.mem_append_left _ ht)⟩
      · obtain ⟨S1, e, h3⟩ := wsteps_mem h2 s hs
        exact ⟨S1, e, fun t ht => List.mem_eraseDups.mpr (List.mem_append_right _ (h3 t ht))⟩
    · cases h

/-- the blocks fit the list of parities and sizes, with the shift `z` -/
def Fits (K : Prec) (z : ℕ) : List (ℕ × (ℤ × ℤ)) → List ℕ → Prop
  | [], l => l = []
  | (q, i) :: ks, l => ∃ b l', l = b :: l' ∧ In K (sh K z i) b ∧ b % 2 = q ∧ Fits K z ks l'

/-- **Through all blocks**, from a state in the list `S` -/
theorem wrun_sound (H : Rules Dead) (hK : K.Ok) {z : ℕ} (y : List ℕ) : ∀ (ks : List (ℕ × (ℤ × ℤ))) (bs : List ℕ) (S S' : List (ℕ × ℕ)), Fits K z ks bs →
    wrun K ks S = some S' → ∀ l x, 2*K.E + 40 ≤ l + 3*z → Fit (l+3*z) x → (l, x%2) ∈ S →
    DeadAt Dead (l+3*z) x (bs ++ y) ∨ ∃ l' x', (l', x'%2) ∈ S' ∧ Mid (l+3*z) x (bs ++ y) (l'+3*z) x' y ∧ Fit (l'+3*z) x' ∧ l + 3*z ≤ l' + 3*z
  | [], bs, S, S', hf, h, l, x, hl, hx, hs => by
    cases hf; cases h
    exact .inr ⟨l, x, hs, (Go.refl true _ _ _).mid, hx, le_refl _⟩
  | (q, i) :: ks, bs, S, S', hf, h, l, x, hl, hx, hs => by
    obtain ⟨b, bs, rfl, hb, hq, hf⟩ := hf
    unfold wrun at h
    split at h
    · cases h
    rename_i S1 h1
    obtain ⟨S2, h2, h3⟩ := wsteps_mem h1 _ hs
    have h2' := wstep_sh (K := K) q z i (l, x%2)
    rw [h2] at h2'
    rcases wstep_sound H hK (c := 0) hb (by omega) (bs ++ y) hl hx hq h2' with d | ⟨s, hs', x', g, hx', e, le⟩
    · exact .inl d
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs'
      simp only at g hx' e le
      rcases wrun_sound H hK y ks bs S1 S' hf h t.1 x' (by omega) hx' (by rw [e]; exact h3 t ht) with d | ⟨l2, x2, m2, g2, f2, le2⟩
      · exact .inl (g.dead H d)
      · exact .inr ⟨l2, x2, m2, g.trans g2, f2, by omega⟩

end H97509
