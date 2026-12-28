import RowPoly

/-!
# The 64-bit part

`u64` does up to 64 letters with machine words and a table for 8 letters.  Its results are those of two joined blocks (`Sp.comb`) at every
level.  Then `read_ok`: `read` reads any number of letters as `RowLaw.rows` does.
-/

namespace RowFast

open RowLaw

/-- The numbers of a result in machine words. -/
def RU.val (r : RU) : R := ⟨r.out.toNat, r.A.toNat, r.B.toNat, r.E.toNat, r.Z.toNat⟩

/-- `f` does up to `2^k` letters. -/
def SpU (k : Nat) (f : UInt64 → UInt64 → UInt64 → UInt64 → RU) : Prop :=
  ∀ c Q v inp : UInt64, c.toNat ≤ 2 ^ k → Q.toNat < 2 ^ 2 ^ k → inp.toNat < 2 ^ c.toNat →
    Sp (2 ^ k) c.toNat Q.toNat v.toNat inp.toNat (f c Q v inp).val

/-! ### The table -/

theorem mkTab_get {n i : Nat} (h : i < n) : (mkTab n)[i]! =
    pack (big one 0 3 8 (i % 512).log2 (i / 4096) (i / 512 % 8) (i % 512 - 2 ^ (i % 512).log2)) := by
  have : i < (mkTab n).size := by rw [mkTab, Array.size_ofFn]; exact h
  rw [getElem!_pos _ i this]
  simp only [mkTab, Array.getElem_ofFn]

theorem u8_ok : SpU 3 u8 := by
  intro c Q v inp hc hQ hi
  have hc : c.toNat ≤ 8 := hc
  have hQ : Q.toNat < 256 := hQ
  have hp : 2 ^ c.toNat ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hc
  have e1 : (1 <<< c).toNat = 2 ^ c.toNat := by
    rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (a := c.toNat) (by omega), show (1 : UInt64).toNat = 1 from rfl, Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (by omega)
  have ei : (Q * 4096 + v % 8 * 512 + (((1 : UInt64) <<< c) + inp) : UInt64).toNat = Q.toNat * 4096 + v.toNat % 8 * 512 + (2 ^ c.toNat + inp.toNat) := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, e1, UInt64.reduceToNat]
    omega
  have lg : (2 ^ c.toNat + inp.toNat).log2 = c.toNat :=
    (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by rw [Nat.pow_succ]; omega⟩
  have hlt : 2 ^ c.toNat + inp.toNat < 512 := by omega
  have s := big_ok (base := one) (i := 0) (fun c Q v inp hc hQ _ => one_ok hc hQ) 3 c.toNat Q.toNat (v.toNat % 8) inp.toNat hc hQ hi
  have t := mkTab_get (n := 1048576) (i := Q.toNat * 4096 + v.toNat % 8 * 512 + (2 ^ c.toNat + inp.toNat)) (by omega)
  rw [show (Q.toNat * 4096 + v.toNat % 8 * 512 + (2 ^ c.toNat + inp.toNat)) % 512 = 2 ^ c.toNat + inp.toNat by omega,
    show (Q.toNat * 4096 + v.toNat % 8 * 512 + (2 ^ c.toNat + inp.toNat)) / 4096 = Q.toNat by omega,
    show (Q.toNat * 4096 + v.toNat % 8 * 512 + (2 ^ c.toNat + inp.toNat)) / 512 % 8 = v.toNat % 8 by omega, lg,
    Nat.add_sub_cancel_left] at t
  change Sp 8 c.toNat Q.toNat (v.toNat % 8) inp.toNat (big one 0 3 8 c.toNat Q.toNat (v.toNat % 8) inp.toNat) at s
  unfold u8
  simp only [ei, tab, t]
  generalize big one 0 3 8 c.toNat Q.toNat (v.toNat % 8) inp.toNat = r at s
  have ho := Nat.lt_of_lt_of_le s.out hp; have hA := Nat.lt_of_lt_of_le s.A hp; have hB := Nat.lt_of_lt_of_le s.B hp
  have hE := s.E; have hZ := s.Z
  have ev : (RU.val ⟨(pack r).toUInt64 % 256, (pack r).toUInt64 / 256 % 256, (pack r).toUInt64 / 65536 % 256,
      (pack r).toUInt64 / 16777216 % 16, (pack r).toUInt64 / 268435456⟩) = r := by
    obtain ⟨o, A, B, E, Z⟩ := r
    simp only [RU.val, pack, UInt64.toNat_mod, UInt64.toNat_div, UInt64.reduceToNat, Nat.toUInt64_eq, UInt64.toNat_ofNat'] at *
    simp only [R.mk.injEq]
    omega
  rw [ev]
  exact ⟨s.out, s.A, s.B, s.E, s.Z, fun xs cg ⟨a, b, sz⟩ => s.run xs cg ⟨a, b + v.toNat / 8, by
    have := Nat.div_add_mod v.toNat 8; omega⟩⟩

/-! ### 16, 32 and 64 letters -/

theorem subU {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by
  have := a.toNat_lt; rw [UInt64.toNat_sub]; omega

theorem shlU {x s : UInt64} {k : Nat} (hx : x.toNat < 2 ^ k) (h : k + s.toNat ≤ 64) (hs : s.toNat < 64) :
    (x <<< s).toNat = x.toNat <<< s.toNat := by
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (shl_lt hx h)]

theorem shrU {x s : UInt64} (hs : s.toNat < 64) : (x >>> s).toNat = x.toNat >>> s.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs]

theorem maskU {x h : UInt64} (hh : h.toNat < 64) : (x &&& (1 <<< h - 1)).toNat = low x.toNat h.toNat := by
  have hp : 2 ^ h.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hh
  have := Nat.two_pow_pos h.toNat
  have e : (1 <<< h : UInt64).toNat = 2 ^ h.toNat := by
    rw [shlU (k := 1) (by decide) (by omega) hh]; exact Nat.one_shiftLeft _
  have e' : (1 <<< h - 1 : UInt64).toNat = 2 ^ h.toNat - 1 := by
    rw [subU (by rw [e]; exact this), e]; rfl
  rw [UInt64.toNat_and, e', low, Nat.one_shiftLeft]

/-- Sizes only count modulo `2 h`; machine words wrap at `2^64`. -/
theorem wrapU {v E Z : UInt64} {m : Nat} (hm : m ∣ 2 ^ 64) :
    ∃ a b, (v + E - Z).toNat + Z.toNat + m * a = v.toNat + E.toNat + m * b := by
  obtain ⟨q, hq⟩ := hm
  have h1 := v.toNat_lt; have h2 := E.toNat_lt; have h3 := Z.toNat_lt
  have e : (v + E - Z).toNat = (2 ^ 64 - Z.toNat + (v.toNat + E.toNat) % 2 ^ 64) % 2 ^ 64 := by
    rw [UInt64.toNat_sub, UInt64.toNat_add]
  have k0 : m * 0 = 0 := rfl
  by_cases c1 : v.toNat + E.toNat < 2 ^ 64 <;> by_cases c2 : Z.toNat ≤ (v.toNat + E.toNat) % 2 ^ 64
  · exact ⟨0, 0, by omega⟩
  · exact ⟨0, q, by omega⟩
  · exact ⟨q, 0, by omega⟩
  · exact ⟨0, 0, by omega⟩

theorem step_ok {k : Nat} {h : UInt64} {f : UInt64 → UInt64 → UInt64 → UInt64 → RU} (hh : h.toNat = 2 ^ k) (h64 : 3 * 2 ^ k ≤ 63)
    (hd : 2 * 2 ^ k ∣ 2 ^ 64) (hf : SpU k f) : SpU (k + 1) (step h f) := by
  intro c Q v inp hc hQ hi
  have hp := Nat.two_pow_pos k
  rw [two_pow_succ'] at hc hQ ⊢
  have h1 : h.toNat < 64 := by omega
  have h2 : (2 * h).toNat = 2 * 2 ^ k := by rw [UInt64.toNat_mul, hh, show (2 : UInt64).toNat = 2 from rfl]; omega
  have eq : ((Q &&& (1 <<< h - 1)) ^^^ Q >>> h).toNat = fold Q.toNat (2 ^ k) := by
    rw [UInt64.toNat_xor, maskU h1, shrU h1, fold_eq, hh]
  have hq := fold_lt hQ
  unfold step
  simp only
  split
  · rename_i hle
    have hle : c.toNat ≤ 2 ^ k := by rw [← hh]; exact UInt64.le_iff_toNat_le.1 hle
    have := hf c _ v inp hle (by rw [eq]; exact hq) hi
    rw [eq] at this
    exact this.weak
  · rename_i hle
    have hle : 2 ^ k < c.toNat := by rw [← hh]; exact Nat.lt_of_not_le fun h => hle (UInt64.le_iff_toNat_le.2 h)
    have s1 := hf h _ v (inp &&& (1 <<< h - 1)) (by omega) (by rw [eq]; exact hq) (by rw [maskU h1]; exact low_lt _ _)
    rw [eq, maskU h1, hh] at s1
    generalize f h ((Q &&& (1 <<< h - 1)) ^^^ Q >>> h) v (inp &&& (1 <<< h - 1)) = r1 at s1
    have o1 := s1.out; have a1 := s1.A; have b1 := s1.B; have z1 := s1.Z; have E1 := s1.E
    simp only [RU.val] at o1 a1 b1 z1 E1
    have ew : ((v + r1.E - r1.Z) &&& (2 * h - 1)).toNat = (v + r1.E - r1.Z).toNat % (2 * 2 ^ k) := by
      rw [UInt64.toNat_and, subU (a := 2 * h) (b := 1) (by rw [h2]; exact (by omega : 1 ≤ 2 * 2 ^ k)), h2,
        show (1 : UInt64).toNat = 1 from rfl, ← two_pow_succ', Nat.and_two_pow_sub_one_eq_mod]
    generalize hw : v + r1.E - r1.Z = v1 at *
    have wl : v1.toNat % (2 * 2 ^ k) < 2 * 2 ^ k := Nat.mod_lt _ (by omega)
    have et : ((Q <<< r1.E) ^^^ r1.A ^^^ (r1.B <<< (v1 &&& (2 * h - 1)))).toNat =
        Q.toNat <<< r1.E.toNat ^^^ r1.A.toNat ^^^ r1.B.toNat <<< (v1.toNat % (2 * 2 ^ k)) := by
      rw [UInt64.toNat_xor, UInt64.toNat_xor, shlU hQ (by omega) (by omega), shlU b1 (by omega) (by omega), ew]
    generalize (Q <<< r1.E) ^^^ r1.A ^^^ (r1.B <<< (v1 &&& (2 * h - 1))) = t at *
    have ht : t.toNat < 2 ^ (2 * (2 * 2 ^ k)) := by
      rw [et]; exact xor_lt (xor_lt (shl_lt hQ (by omega)) (lt_le a1 (by omega))) (shl_lt b1 (by omega))
    have eN : ((t ^^^ (t >>> (2 * h))) &&& (1 <<< h - 1)).toNat = low (fold t.toNat (2 * 2 ^ k)) (2 ^ k) := by
      rw [maskU h1, UInt64.toNat_xor, shrU (by omega), hh, h2, fold_eq, low_xor, low_xor]
      congr 1
      apply Nat.eq_of_testBit_eq; intro j
      simp only [testBit_low]
      by_cases hj : j < 2 ^ k
      · have : j < 2 * 2 ^ k := by omega
        simp [hj, this]
      · simp [hj]
    have ec : (c - h).toNat = c.toNat - 2 ^ k := by rw [subU (by omega), hh]
    have ei : (inp >>> h).toNat = inp.toNat >>> 2 ^ k := by rw [shrU h1, hh]
    have s2 := hf (c - h) ((t ^^^ (t >>> (2 * h))) &&& (1 <<< h - 1)) v1 (inp >>> h) (by omega)
      (by rw [eN]; exact low_lt _ _) (by rw [ei, ec]; exact shr_lt hi (by omega))
    rw [eN, ei, ec] at s2
    generalize f (c - h) ((t ^^^ (t >>> (2 * h))) &&& (1 <<< h - 1)) v1 (inp >>> h) = r2 at s2
    have o2 := s2.out; have a2 := s2.A; have b2 := s2.B; have z2 := s2.Z; have E2 := s2.E
    simp only [RU.val] at o2 a2 b2 z2 E2
    refine Sp.comb (by omega) s1 (v1 := v1.toNat) (N := fold t.toNat (2 * 2 ^ k)) ?_ (fold_lt ht) ?_ s2 ?_ ?_ ?_ ?_ ?_
    · rw [← hw]; exact wrapU hd
    · refine Cg.trans ?_ (Cg.fold _ _)
      rw [et]
      refine (Cg.refl _ _).xor ?_
      have u := Cg.wraps (2 * 2 ^ k) (r1.B.toNat <<< (v1.toNat % (2 * 2 ^ k))) (v1.toNat / (2 * 2 ^ k))
      rwa [← Nat.shiftLeft_add, Nat.mod_add_div] at u
    · simp only [RU.val]
      rw [UInt64.toNat_xor, shlU o2 (by omega) (by omega), hh]
    · simp only [RU.val]
      rw [UInt64.toNat_xor, UInt64.toNat_xor, shlU a1 (by omega) (by omega), shlU a2 (by omega) (by omega), hh]
    · simp only [RU.val]
      rw [UInt64.toNat_xor, UInt64.toNat_xor, shlU b1 (by omega) (by omega), shlU b2 (by omega) (by omega), hh]
    · simp only [RU.val]; rw [UInt64.toNat_add]; omega
    · simp only [RU.val]; rw [UInt64.toNat_add]; omega

theorem u16_ok : SpU 4 u16 := step_ok (k := 3) rfl (by decide) (by decide) u8_ok
theorem u32_ok : SpU 5 u32 := step_ok (k := 4) rfl (by decide) (by decide) u16_ok

theorem rot_eq {x s : UInt64} (hs : s.toNat < 64) : (rot x s).toNat = fold (x.toNat <<< s.toNat) 64 := by
  have hx := x.toNat_lt
  unfold rot
  apply Nat.eq_of_testBit_eq; intro j
  rw [fold_eq, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, subU (by rw [show (64 : UInt64).toNat = 64 from rfl]; omega),
    show (64 : UInt64).toNat = 64 from rfl, Nat.mod_eq_of_lt hs]
  simp only [Nat.testBit_or, Nat.testBit_xor, testBit_low, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  have hb : ∀ i, 64 ≤ i → x.toNat.testBit i = false := fun i h => Nat.testBit_lt_two_pow (lt_le hx h)
  by_cases h0 : s.toNat = 0
  · rw [h0]
    by_cases hj : j < 64
    · simp [hj, hb (64 + j) (by omega)]
    · simp [hj, hb j (by omega), hb (64 + j) (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega : 64 - s.toNat < 64), show 64 + j - s.toNat = 64 - s.toNat + j by omega]
    by_cases hj : j < 64
    · by_cases h2 : j ≥ s.toNat
      · simp [hj, h2, hb (64 - s.toNat + j) (by omega)]
      · have : 64 + j ≥ s.toNat := by omega
        simp [hj, h2, this]
    · simp [hj, hb (64 - s.toNat + j) (by omega)]

theorem u64_ok : SpU 6 u64 := by
  intro c Q v inp hc hQ hi
  have hc : c.toNat ≤ 64 := hc
  have hQ : Q.toNat < 2 ^ (2 * 2 ^ 5) := hQ
  have m32 : ∀ x : UInt64, (x &&& (0xffffffff : UInt64)).toNat = low x.toNat 32 := fun x => maskU (h := 32) (by decide)
  have eq : ((Q &&& (0xffffffff : UInt64)) ^^^ Q >>> 32).toNat = fold Q.toNat (2 ^ 5) := by
    rw [UInt64.toNat_xor, m32, shrU (by decide), fold_eq]; rfl
  have hq := fold_lt hQ
  show Sp (2 * 2 ^ 5) _ _ _ _ _
  unfold u64
  simp only
  split
  · rename_i hle
    have hle : c.toNat ≤ 2 ^ 5 := UInt64.le_iff_toNat_le.1 hle
    have := u32_ok c _ v inp hle (by rw [eq]; exact hq) hi
    rw [eq] at this
    exact this.weak
  · rename_i hle
    have hle : 2 ^ 5 < c.toNat := Nat.lt_of_not_le fun h => hle (UInt64.le_iff_toNat_le.2 h)
    have s1 := u32_ok 32 _ v (inp &&& (0xffffffff : UInt64)) (by decide) (by rw [eq]; exact hq) (by rw [m32]; exact low_lt _ _)
    rw [eq, m32] at s1
    change Sp (2 ^ 5) (2 ^ 5) _ _ (low inp.toNat (2 ^ 5)) _ at s1
    generalize u32 32 ((Q &&& (0xffffffff : UInt64)) ^^^ Q >>> 32) v (inp &&& (0xffffffff : UInt64)) = r1 at s1
    have o1 := s1.out; have a1 := s1.A; have b1 := s1.B; have z1 := s1.Z; have E1 := s1.E
    simp only [RU.val] at o1 a1 b1 z1 E1
    have ew : ((v + r1.E - r1.Z) &&& 63).toNat = (v + r1.E - r1.Z).toNat % (2 * 2 ^ 5) := by
      rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
    generalize hw : v + r1.E - r1.Z = v1 at *
    have wl : v1.toNat % (2 * 2 ^ 5) < 2 * 2 ^ 5 := Nat.mod_lt _ (by omega)
    let N := fold (Q.toNat <<< r1.E.toNat) 64 ^^^ r1.A.toNat ^^^ fold (r1.B.toNat <<< (v1.toNat % (2 * 2 ^ 5))) 64
    have eN : ((rot Q r1.E ^^^ r1.A ^^^ rot r1.B (v1 &&& 63)) &&& (0xffffffff : UInt64)).toNat = low N (2 ^ 5) := by
      rw [m32, UInt64.toNat_xor, UInt64.toNat_xor, rot_eq (by omega), rot_eq (by omega), ew]
    have ec : (c - 32).toNat = c.toNat - 2 ^ 5 := subU (Nat.le_of_lt hle)
    have ei : (inp >>> 32).toNat = inp.toNat >>> 2 ^ 5 := shrU (by decide)
    have s2 := u32_ok (c - 32) ((rot Q r1.E ^^^ r1.A ^^^ rot r1.B (v1 &&& 63)) &&& (0xffffffff : UInt64)) v1 (inp >>> 32) (by omega)
      (by rw [eN]; exact low_lt _ _) (by rw [ei, ec]; exact shr_lt hi (by omega))
    rw [eN, ei, ec] at s2
    generalize u32 (c - 32) ((rot Q r1.E ^^^ r1.A ^^^ rot r1.B (v1 &&& 63)) &&& (0xffffffff : UInt64)) v1 (inp >>> 32) = r2 at s2
    have o2 := s2.out; have a2 := s2.A; have b2 := s2.B; have z2 := s2.Z; have E2 := s2.E
    simp only [RU.val] at o2 a2 b2 z2 E2
    have w : ∀ x s, x < 2 ^ 64 → s < 64 → fold (x <<< s) 64 < 2 ^ 64 := fun x s hx hs => fold_lt (shl_lt hx (by omega))
    have t32 : (32 : UInt64).toNat = 32 := rfl
    refine Sp.comb (by omega) s1 (v1 := v1.toNat) (N := N) ?_ ?_ ?_ s2 ?_ ?_ ?_ ?_ ?_
    · rw [← hw]; exact wrapU (by decide)
    · exact xor_lt (xor_lt (w _ _ hQ (by omega)) (lt_le a1 (by omega))) (w _ _ (lt_le b1 (by omega)) (by omega))
    · refine ((Cg.fold 64 _).xor (Cg.refl _ _)).xor (Cg.trans ?_ (Cg.fold 64 _))
      have u := Cg.wraps (2 * 2 ^ 5) (r1.B.toNat <<< (v1.toNat % (2 * 2 ^ 5))) (v1.toNat / (2 * 2 ^ 5))
      rwa [← Nat.shiftLeft_add, Nat.mod_add_div] at u
    · simp only [RU.val]
      rw [UInt64.toNat_xor, shlU o2 (by omega) (by omega)]; rfl
    · simp only [RU.val]
      rw [UInt64.toNat_xor, UInt64.toNat_xor, shlU a1 (by omega) (by omega), shlU a2 (by omega) (by omega)]; rfl
    · simp only [RU.val]
      rw [UInt64.toNat_xor, UInt64.toNat_xor, shlU b1 (by omega) (by omega), shlU b2 (by omega) (by omega)]; rfl
    · simp only [RU.val]; rw [UInt64.toNat_add]; omega
    · simp only [RU.val]; rw [UInt64.toNat_add]; omega

/-! ### Pairs of words -/

/-- The operations do what they say; `val` is the number of a word. -/
structure OpsOk {α : Type} (o : Ops α) (val : α → Nat) (k : Nat) : Prop where
  m : o.m.toNat = 2 ^ k
  lt : ∀ x, val x < 2 ^ 2 ^ k
  zero : val o.zero = 0
  xor : ∀ x y, val (o.xor x y) = val x ^^^ val y
  shl : ∀ x (s : UInt64), s.toNat ≤ 2 ^ k → val (o.shl x s) = low (val x <<< s.toNat) (2 ^ k)
  shr : ∀ x (s : UInt64), s.toNat ≤ 2 ^ k → val (o.shr x s) = val x >>> s.toNat

def RW.val {α : Type} (val : α → Nat) (r : RW α) : R := ⟨val r.out, val r.A, val r.B, r.E.toNat, r.Z.toNat⟩

/-- `f` does up to `2^k` letters. -/
def SpW {α : Type} (val : α → Nat) (k : Nat) (f : UInt64 → α → UInt64 → α → RW α) : Prop :=
  ∀ c Q v inp, c.toNat ≤ 2 ^ k → val inp < 2 ^ c.toNat → Sp (2 ^ k) c.toNat (val Q) v.toNat (val inp) ((f c Q v inp).val val)

/-- The number of a pair. -/
def val2 {α : Type} (val : α → Nat) (h : Nat) (x : α × α) : Nat := val x.1 ^^^ val x.2 <<< h

theorem xor_shl_shr {a b h : Nat} (ha : a < 2 ^ h) : (a ^^^ b <<< h) >>> h = b := by
  rw [shr_xor, Nat.shiftRight_eq_zero _ _ ha, Nat.shiftLeft_shiftRight, Nat.zero_xor]

theorem low_xor_shl {a b h : Nat} (ha : a < 2 ^ h) : low (a ^^^ b <<< h) h = a := by
  have : low (b <<< h) h = 0 := by rw [low_eq, Nat.shiftLeft_eq, Nat.mul_mod_left]
  rw [low_xor, this, Nat.xor_zero, low_eq, Nat.mod_eq_of_lt ha]

theorem fold_pair {a b h : Nat} (ha : a < 2 ^ h) : fold (a ^^^ b <<< h) h = a ^^^ b := by
  rw [fold_eq, xor_shl_shr ha, low_xor_shl ha]

theorem shl_split (x s h : Nat) (hs : s ≤ h) : x <<< s = low (x <<< s) h ^^^ (x >>> (h - s)) <<< h := by
  have : (x <<< s) >>> h = x >>> (h - s) := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    have h1 : h + j ≥ s := by omega
    rw [decide_eq_true h1, Bool.true_and]; congr 1; omega
  rw [← this, low_add]

/-- The low half of a word of `2 h` bits that is turned by `s`. -/
theorem turn_pair {a b h s : Nat} (ha : a < 2 ^ h) (hb : b < 2 ^ h) (hs : s ≤ h) :
    low (fold ((a ^^^ b <<< h) <<< s) (2 * h)) h = low (a <<< s) h ^^^ b >>> (h - s) := by
  have hb' : ∀ i, h ≤ i → b.testBit i = false := fun i k => Nat.testBit_lt_two_pow (lt_le hb k)
  have ha' : ∀ i, h ≤ i → a.testBit i = false := fun i k => Nat.testBit_lt_two_pow (lt_le ha k)
  apply Nat.eq_of_testBit_eq; intro j
  rw [fold_eq]
  simp only [testBit_low, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hj : j < h
  · have h1 : j < 2 * h := by omega
    have h2 : 2 * h + j ≥ s := by omega
    have h3 : 2 * h + j - s ≥ h := by omega
    have h4 : ¬ j - s ≥ h := by omega
    simp only [hj, h1, h2, h3, h4, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.xor_false,
      ha' _ h3, Bool.false_xor, show 2 * h + j - s - h = h - s + j by omega]
  · simp [hj]; exact hb' _ (by omega)

theorem turn_one {a h s : Nat} (ha : a < 2 ^ h) (hs : s < 2 * h) :
    low (fold (a <<< s) (2 * h)) h = if s ≤ h then low (a <<< s) h else a >>> (2 * h - s) := by
  have ha' : ∀ i, h ≤ i → a.testBit i = false := fun i k => Nat.testBit_lt_two_pow (lt_le ha k)
  apply Nat.eq_of_testBit_eq; intro j
  rw [fold_eq]
  split
  · simp only [testBit_low, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hj : j < h
    · have h1 : j < 2 * h := by omega
      simp [hj, h1, ha' (2 * h + j - s) (by omega)]
    · simp [hj]
  · simp only [testBit_low, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hj : j < h
    · have h1 : j < 2 * h := by omega
      have h2 : ¬ j ≥ s := by omega
      have h3 : 2 * h + j ≥ s := by omega
      simp [hj, h1, h2, h3, show 2 * h + j - s = 2 * h - s + j by omega]
    · simp [hj, ha' (2 * h - s + j) (by omega)]

theorem dbl_ok {α : Type} {o : Ops α} {val : α → Nat} {k : Nat} {f : UInt64 → α → UInt64 → α → RW α} (ho : OpsOk o val k)
    (hk : 2 * 2 ^ k < 2 ^ 64) (hd : 2 * 2 ^ k ∣ 2 ^ 64) (hf : SpW val k f) (c : UInt64) (Q0 Q1 : α) (v : UInt64) (i0 i1 : α)
    (hc : c.toNat ≤ 2 * 2 ^ k) (hi : val2 val (2 ^ k) (i0, i1) < 2 ^ c.toNat) :
    Sp (2 * 2 ^ k) c.toNat (val2 val (2 ^ k) (Q0, Q1)) v.toNat (val2 val (2 ^ k) (i0, i1))
      ((dbl o f c Q0 Q1 v i0 i1).val (val2 val (2 ^ k))) := by
  have hp := Nat.two_pow_pos k
  have hq : val (o.xor Q0 Q1) = fold (val2 val (2 ^ k) (Q0, Q1)) (2 ^ k) := by
    rw [ho.xor, val2, fold_pair (ho.lt _)]
  have e0 : low (val2 val (2 ^ k) (i0, i1)) (2 ^ k) = val i0 := low_xor_shl (ho.lt _)
  have e1 : (val2 val (2 ^ k) (i0, i1)) >>> 2 ^ k = val i1 := xor_shl_shr (ho.lt _)
  have hQ : val2 val (2 ^ k) (Q0, Q1) < 2 ^ (2 * 2 ^ k) :=
    xor_lt (lt_le (ho.lt _) (by omega)) (shl_lt (ho.lt _) (by omega))
  unfold dbl
  simp only
  split
  · rename_i hle
    have hle : c.toNat ≤ 2 ^ k := by rw [← ho.m]; exact UInt64.le_iff_toNat_le.1 hle
    have i1z : val i1 = 0 := by
      rw [← e1]; exact Nat.shiftRight_eq_zero _ _ (lt_le hi hle)
    have i0e : val i0 = val2 val (2 ^ k) (i0, i1) := by simp [val2, i1z]
    have s := hf c (o.xor Q0 Q1) v i0 hle (by rw [i0e]; exact hi)
    rw [hq, i0e] at s
    have := s.weak
    refine cast ?_ this
    congr 1
    simp [RW.val, val2, ho.zero]
  · rename_i hle
    have hle : 2 ^ k < c.toNat := by rw [← ho.m]; exact Nat.lt_of_not_le fun h => hle (UInt64.le_iff_toNat_le.2 h)
    have s1 := hf o.m (o.xor Q0 Q1) v i0 (by rw [ho.m]; exact Nat.le_refl _) (by rw [ho.m]; exact ho.lt _)
    rw [hq, ho.m, ← e0] at s1
    generalize f o.m (o.xor Q0 Q1) v i0 = r1 at s1 ⊢
    have a1 := s1.A; have b1 := s1.B; have z1 := s1.Z; have E1 := s1.E
    simp only [RW.val] at a1 b1 z1 E1
    have h2 : (2 * o.m).toNat = 2 * 2 ^ k := by rw [UInt64.toNat_mul, ho.m, show (2 : UInt64).toNat = 2 from rfl]; omega
    have ew : ((v + r1.E - r1.Z) &&& (2 * o.m - 1)).toNat = (v + r1.E - r1.Z).toNat % (2 * 2 ^ k) := by
      rw [UInt64.toNat_and, subU (a := 2 * o.m) (b := 1) (by rw [h2]; exact (by omega : 1 ≤ 2 * 2 ^ k)), h2,
        show (1 : UInt64).toNat = 1 from rfl, ← two_pow_succ', Nat.and_two_pow_sub_one_eq_mod]
    generalize hw : v + r1.E - r1.Z = v1 at *
    have wl : v1.toNat % (2 * 2 ^ k) < 2 * 2 ^ k := Nat.mod_lt _ (by omega)
    generalize hw2 : v1 &&& (2 * o.m - 1) = w at *
    let N := fold (val2 val (2 ^ k) (Q0, Q1) <<< r1.E.toNat) (2 * 2 ^ k) ^^^ val r1.A ^^^
      fold (val r1.B <<< (v1.toNat % (2 * 2 ^ k))) (2 * 2 ^ k)
    have eN : val (o.xor (o.xor (o.shl Q0 r1.E) (o.shr Q1 (o.m - r1.E)))
        (o.xor r1.A (if w ≤ o.m then o.shl r1.B w else o.shr r1.B (2 * o.m - w)))) = low N (2 ^ k) := by
      have t1 : (o.m - r1.E).toNat = 2 ^ k - r1.E.toNat := by rw [subU (by rw [ho.m]; exact E1), ho.m]
      have lA : low (val r1.A) (2 ^ k) = val r1.A := by rw [low_eq, Nat.mod_eq_of_lt a1]
      have tB : val (if w ≤ o.m then o.shl r1.B w else o.shr r1.B (2 * o.m - w)) =
          low (fold (val r1.B <<< (v1.toNat % (2 * 2 ^ k))) (2 * 2 ^ k)) (2 ^ k) := by
        rw [turn_one b1 wl, ← ew]
        by_cases hwm : w ≤ o.m
        · have hwm' : w.toNat ≤ 2 ^ k := by rw [← ho.m]; exact UInt64.le_iff_toNat_le.1 hwm
          rw [ite_eq_left hwm, ite_eq_left hwm', ho.shl _ _ hwm']
        · have hwm' : ¬ w.toNat ≤ 2 ^ k := fun h => hwm (UInt64.le_iff_toNat_le.2 (by rw [ho.m]; exact h))
          have t2 : (2 * o.m - w).toNat = 2 * 2 ^ k - w.toNat := by rw [subU (by omega), h2]
          rw [ite_eq_right hwm, ite_eq_right hwm', ho.shr _ _ (by omega), t2]
      rw [ho.xor, ho.xor, ho.xor, tB, ho.shl _ _ E1, ho.shr _ _ (by omega), t1, low_xor, low_xor, lA]
      rw [val2, turn_pair (ho.lt _) (ho.lt _) E1]
      ac_rfl
    have ec : (c - o.m).toNat = c.toNat - 2 ^ k := by rw [subU (by rw [ho.m]; omega), ho.m]
    generalize o.xor (o.xor (o.shl Q0 r1.E) (o.shr Q1 (o.m - r1.E)))
      (o.xor r1.A (if w ≤ o.m then o.shl r1.B w else o.shr r1.B (2 * o.m - w))) = N' at eN ⊢
    have s2 := hf (c - o.m) N' v1 i1 (by omega) (by rw [← e1, ec]; exact shr_lt hi (by omega))
    rw [eN, ec, ← e1] at s2
    generalize f (c - o.m) N' v1 i1 = r2 at s2 ⊢
    have o2 := s2.out; have a2 := s2.A; have b2 := s2.B; have z2 := s2.Z; have E2 := s2.E
    simp only [RW.val] at o2 a2 b2 z2 E2
    have lt2 : ∀ x s, x < 2 ^ (2 * 2 ^ k) → s ≤ 2 * 2 ^ k → fold (x <<< s) (2 * 2 ^ k) < 2 ^ (2 * 2 ^ k) :=
      fun x s hx hs => fold_lt (shl_lt hx (by omega))
    have comb : ∀ (x y : α) (s : UInt64), s.toNat ≤ 2 ^ k →
        val2 val (2 ^ k) (o.xor (o.shl x s) y, o.xor (o.shr x (o.m - s)) y) =
          val x <<< s.toNat ^^^ val y ^^^ val y <<< 2 ^ k := by
      intro x y s hs
      have t1 : (o.m - s).toNat = 2 ^ k - s.toNat := by rw [subU (by rw [ho.m]; exact hs), ho.m]
      rw [val2, ho.xor, ho.xor, ho.shl _ _ hs, ho.shr _ _ (by omega), t1, shl_xor]
      conv => rhs; rw [shl_split (val x) s.toNat (2 ^ k) hs]
      ac_rfl
    refine Sp.comb (by omega) s1 (v1 := v1.toNat) (N := N) ?_ ?_ ?_ s2 rfl ?_ ?_ ?_ ?_
    · rw [← hw]; exact wrapU hd
    · exact xor_lt (xor_lt (lt2 _ _ hQ (by omega)) (lt_le a1 (by omega))) (lt2 _ _ (lt_le b1 (by omega)) (by omega))
    · refine ((Cg.fold _ _).xor (Cg.refl _ _)).xor (Cg.trans ?_ (Cg.fold _ _))
      have u := Cg.wraps (2 * 2 ^ k) (val r1.B <<< (v1.toNat % (2 * 2 ^ k))) (v1.toNat / (2 * 2 ^ k))
      rwa [← Nat.shiftLeft_add, Nat.mod_add_div] at u
    · exact comb _ _ _ (by omega)
    · exact comb _ _ _ (by omega)
    · simp only [RW.val]; rw [UInt64.toNat_add]; omega
    · simp only [RW.val]; rw [UInt64.toNat_add]; omega

theorem op64_ok : OpsOk op64 UInt64.toNat 6 where
  m := rfl
  lt x := x.toNat_lt
  zero := rfl
  xor := UInt64.toNat_xor
  shl x s hs := by
    simp only [op64]
    split
    · rename_i h
      have h : s.toNat < 64 := UInt64.lt_iff_toNat_lt.1 h
      rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt h, low_eq]
    · rename_i h
      have h : ¬ s.toNat < 64 := fun k => h (UInt64.lt_iff_toNat_lt.2 k)
      have e : s.toNat = 2 ^ 6 := by omega
      rw [e, low_eq, Nat.shiftLeft_eq, Nat.mul_mod_left]; rfl
  shr x s hs := by
    simp only [op64]
    split
    · rename_i h; exact shrU (UInt64.lt_iff_toNat_lt.1 h)
    · rename_i h
      have h : ¬ s.toNat < 64 := fun k => h (UInt64.lt_iff_toNat_lt.2 k)
      have e : s.toNat = 64 := by omega
      rw [e, Nat.shiftRight_eq_zero _ _ x.toNat_lt]; rfl

def U2.val (x : U2) : Nat := x.a.toNat ^^^ x.b.toNat <<< 64

/-- Shifts of a pair, from those of its words. -/
theorem pair_shl {a b s : Nat} (ha : a < 2 ^ 64) :
    low ((a ^^^ b <<< 64) <<< s) 128 = if s < 64 then low (a <<< s) 64 ^^^ (low (b <<< s) 64 ^^^ a >>> (64 - s)) <<< 64
      else low (a <<< (s - 64)) 64 <<< 64 := by
  have ha' : ∀ i, 64 ≤ i → a.testBit i = false := fun i k => Nat.testBit_lt_two_pow (lt_le ha k)
  apply Nat.eq_of_testBit_eq; intro j
  split
  · simp only [testBit_low, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases h1 : j < 64
    · by_cases h2 : j ≥ s
      · have h3 : ¬ j - s ≥ 64 := by omega
        have h4 : ¬ j ≥ 64 := by omega
        have h5 : j < 128 := by omega
        simp [h1, h2, h3, h4, h5]
      · have h4 : ¬ j ≥ 64 := by omega
        simp [h2, h4]
    · by_cases h5 : j < 128
      · have h2 : j ≥ s := by omega
        have h4 : j ≥ 64 := by omega
        have h6 : j - 64 < 64 := by omega
        have h7 : j - s = 64 - s + (j - 64) := by omega
        by_cases h8 : j - 64 ≥ s
        · have h9 : j - s ≥ 64 := by omega
          simp [h1, h2, h4, h5, h6, h8, h9, ← h7, ha' (j - s) h9]; congr 1; omega
        · have h9 : ¬ j - s ≥ 64 := by omega
          simp [h1, h2, h4, h5, h6, h8, h9, ← h7]
      · have h6 : ¬ j - 64 < 64 := by omega
        simp [h1, h5, h6]; intro; exact ha' _ (by omega)
  · simp only [testBit_low, Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases h5 : j < 128
    · by_cases h2 : j ≥ s
      · have h3 : ¬ j - s ≥ 64 := by omega
        have h4 : j ≥ 64 := by omega
        have h6 : j - 64 < 64 := by omega
        have h7 : j - 64 ≥ s - 64 := by omega
        simp [h2, h3, h4, h5, h6, h7]; congr 1; omega
      · have h7 : ¬ (j ≥ 64 ∧ j - 64 ≥ s - 64) := by omega
        simp only [h2, decide_false, Bool.false_and, Bool.and_false]
        by_cases h8 : j ≥ 64
        · have : ¬ j - 64 ≥ s - 64 := fun h => h7 ⟨h8, h⟩
          simp [this]
        · simp [h8]
    · have h6 : ¬ j - 64 < 64 := by omega
      simp [h5, h6]

theorem pair_shr {a b s : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (a ^^^ b <<< 64) >>> s = if s < 64 then (a >>> s ^^^ low (b <<< (64 - s)) 64) ^^^ (b >>> s) <<< 64
      else b >>> (s - 64) := by
  have ha' : ∀ i, 64 ≤ i → a.testBit i = false := fun i k => Nat.testBit_lt_two_pow (lt_le ha k)
  have hb' : ∀ i, 64 ≤ i → b.testBit i = false := fun i k => Nat.testBit_lt_two_pow (lt_le hb k)
  apply Nat.eq_of_testBit_eq; intro j
  split
  · simp only [testBit_low, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases h1 : j < 64
    · have h4 : ¬ j ≥ 64 := by omega
      by_cases h2 : s + j ≥ 64
      · have h3 : j ≥ 64 - s := by omega
        simp [h1, h2, h3, h4]; congr 1; omega
      · have h3 : ¬ j ≥ 64 - s := by omega
        simp [h1, h2, h3, h4]
    · have h4 : j ≥ 64 := by omega
      have h2 : s + j ≥ 64 := by omega
      simp [h1, h2, h4]; congr 1; omega
  · simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    have h2 : s + j ≥ 64 := by omega
    simp [h2, ha' (s + j) h2]; congr 1; omega

theorem pair_xor (a b c d : UInt64) : (a ^^^ b).toNat ^^^ (c ^^^ d).toNat <<< 64 =
    (a.toNat ^^^ c.toNat <<< 64) ^^^ (b.toNat ^^^ d.toNat <<< 64) := by
  rw [UInt64.toNat_xor, UInt64.toNat_xor, shl_xor, xor_swap4]

theorem op128_ok : OpsOk op128 U2.val 7 where
  m := rfl
  lt x := xor_lt (lt_le x.a.toNat_lt (by decide)) (shl_lt x.b.toNat_lt (by decide))
  zero := rfl
  xor x y := pair_xor _ _ _ _
  shl x s hs := by
    have hs : s.toNat ≤ 128 := hs
    show _ = low (_ <<< _) 128
    rw [U2.val, U2.val, pair_shl x.a.toNat_lt]
    simp only [op128]
    by_cases h : s < 64
    · have h' : s.toNat < 64 := UInt64.lt_iff_toNat_lt.1 h
      have t : (64 - s).toNat = 64 - s.toNat := subU (Nat.le_of_lt h')
      rw [ite_eq_left h, ite_eq_left h']
      show (op64.shl x.a s).toNat ^^^ (op64.xor (op64.shl x.b s) (op64.shr x.a (64 - s))).toNat <<< 64 = _
      rw [op64_ok.shl _ _ (Nat.le_of_lt h'), op64_ok.xor, op64_ok.shl _ _ (Nat.le_of_lt h'),
        op64_ok.shr _ _ (by rw [t]; exact Nat.sub_le _ _), t]
    · have h' : ¬ s.toNat < 64 := fun k => h (UInt64.lt_iff_toNat_lt.2 k)
      have t : (s - 64).toNat = s.toNat - 64 := subU (Nat.le_of_not_lt h')
      rw [ite_eq_right h, ite_eq_right h', op64_ok.shl _ _ (by rw [t]; show _ ≤ 64; omega), t]
      exact Nat.zero_xor _
  shr x s hs := by
    have hs : s.toNat ≤ 128 := hs
    rw [U2.val, U2.val, pair_shr x.a.toNat_lt x.b.toNat_lt]
    simp only [op128]
    by_cases h : s < 64
    · have h' : s.toNat < 64 := UInt64.lt_iff_toNat_lt.1 h
      have t : (64 - s).toNat = 64 - s.toNat := subU (Nat.le_of_lt h')
      rw [ite_eq_left h, ite_eq_left h']
      show (op64.xor (op64.shr x.a s) (op64.shl x.b (64 - s))).toNat ^^^ (op64.shr x.b s).toNat <<< 64 = _
      rw [op64_ok.xor, op64_ok.shr _ _ (Nat.le_of_lt h'), op64_ok.shr _ _ (Nat.le_of_lt h'),
        op64_ok.shl _ _ (by rw [t]; exact Nat.sub_le _ _), t]
    · have h' : ¬ s.toNat < 64 := fun k => h (UInt64.lt_iff_toNat_lt.2 k)
      have t : (s - 64).toNat = s.toNat - 64 := subU (Nat.le_of_not_lt h')
      rw [ite_eq_right h, ite_eq_right h', op64_ok.shr _ _ (by rw [t]; show _ ≤ 64; omega), t]
      show _ ^^^ 0 <<< 64 = _
      simp

theorem u64'_ok : SpW UInt64.toNat 6 u64' := fun c Q v inp hc hi => u64_ok c Q v inp hc Q.toNat_lt hi

theorem u128_ok : SpW U2.val 7 u128 := fun c Q v inp hc hi =>
  dbl_ok op64_ok (by decide) (by decide) u64'_ok c Q.a Q.b v inp.a inp.b hc hi

def U4.val (x : U2 × U2) : Nat := x.1.val ^^^ x.2.val <<< 128

theorem u256_ok (c : UInt64) (Q0 Q1 : U2) (v : UInt64) (i0 i1 : U2) (hc : c.toNat ≤ 256) (hi : U4.val (i0, i1) < 2 ^ c.toNat) :
    Sp 256 c.toNat (U4.val (Q0, Q1)) v.toNat (U4.val (i0, i1)) ((u256 c Q0 Q1 v i0 i1).val U4.val) :=
  dbl_ok op128_ok (by decide) (by decide) u128_ok c Q0 Q1 v i0 i1 hc hi

/-! ### Reading -/

theorem base_ok (c Q v inp : Nat) (hc : c ≤ 2 ^ 6) (hQ : Q < 2 ^ 2 ^ 6) (hi : inp < 2 ^ c) : Sp (2 ^ 6) c Q v inp (base c Q v inp) := by
  have hi' : inp < 2 ^ 64 := lt_le hi hc
  have ec : c.toUInt64.toNat = c := by simp; omega
  have eQ : Q.toUInt64.toNat = Q := by simpa using hQ
  have ei : inp.toUInt64.toNat = inp := by simpa using hi'
  have ev : v.toUInt64.toNat = v % 2 ^ 64 := by simp
  have s := u64_ok c.toUInt64 Q.toUInt64 v.toUInt64 inp.toUInt64 (by rw [ec]; exact hc) (by rw [eQ]; exact hQ) (by rw [ei, ec]; exact hi)
  rw [ec, eQ, ei, ev] at s
  exact ⟨s.out, s.A, s.B, s.E, s.Z, fun xs cg ⟨a, b, sz⟩ => s.run xs cg ⟨a, b + v / 2 ^ 64 * 2 ^ 58, by
    have := Nat.div_add_mod v (2 ^ 64); omega⟩⟩

theorem toU2_val (x : Nat) : (toU2 x).val = low x 128 := by
  have e : low x 128 = low x 64 ^^^ (low (x >>> 64) 64) <<< 64 := by
    apply Nat.eq_of_testBit_eq; intro j
    simp only [testBit_low, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases h1 : j < 64
    · have h4 : ¬ j ≥ 64 := by omega
      have h5 : j < 128 := by omega
      simp [h1, h4, h5]
    · have h4 : j ≥ 64 := by omega
      by_cases h5 : j < 128
      · have h6 : j - 64 < 64 := by omega
        simp [h1, h4, h5, h6, show 64 + (j - 64) = j by omega]
      · have h6 : ¬ j - 64 < 64 := by omega
        simp [h1, h5, h6]
  rw [e, low_eq, low_eq]
  simp only [toU2, U2.val, Nat.toUInt64_eq, UInt64.toNat_ofNat']

theorem toU4_val {x : Nat} (h : x < 2 ^ 256) : U4.val (toU2 x, toU2 (x >>> 128)) = x := by
  have h2 : x >>> 128 < 2 ^ 128 := shr_lt h (by omega)
  rw [U4.val, toU2_val, toU2_val, low_eq (x >>> 128), Nat.mod_eq_of_lt h2, low_add]

theorem base4_ok (c Q v inp : Nat) (hc : c ≤ 2 ^ 8) (hQ : Q < 2 ^ 2 ^ 8) (hi : inp < 2 ^ c) : Sp (2 ^ 8) c Q v inp (base4 c Q v inp) := by
  have ec : c.toUInt64.toNat = c := by simp; omega
  have ei : U4.val (toU2 inp, toU2 (inp >>> 128)) = inp := toU4_val (lt_le hi hc)
  have ev : v.toUInt64.toNat = v % 2 ^ 64 := by simp
  have s := u256_ok c.toUInt64 (toU2 Q) (toU2 (Q >>> 128)) v.toUInt64 (toU2 inp) (toU2 (inp >>> 128))
    (by rw [ec]; exact hc) (by rw [ei, ec]; exact hi)
  rw [ec, toU4_val hQ, ei, ev] at s
  exact ⟨s.out, s.A, s.B, s.E, s.Z, fun xs cg ⟨a, b, sz⟩ => s.run xs cg ⟨a, b + v / 2 ^ 64 * 2 ^ 56, by
    have := Nat.div_add_mod v (2 ^ 64); omega⟩⟩

theorem rec_ok {i : Nat} (h6 : 6 ≤ i) (c Q v inp : Nat) (hc : c ≤ 2 ^ i) (hQ : Q < 2 ^ 2 ^ i) (hi : inp < 2 ^ c) :
    Sp (2 ^ i) c Q v inp (rec i c Q v inp) := by
  unfold rec
  rw [pw_eq]
  split
  · obtain ⟨k, rfl⟩ : ∃ k, i = 6 + k := ⟨i - 6, by omega⟩
    rw [Nat.add_sub_cancel_left]
    exact big_ok base_ok k c Q v inp hc hQ hi
  · obtain ⟨k, rfl⟩ : ∃ k, i = 8 + k := ⟨i - 8, by omega⟩
    rw [Nat.add_sub_cancel_left]
    exact big_ok base4_ok k c Q v inp hc hQ hi

theorem block_ok {i c inp : Nat} {r : Row} (h6 : 6 ≤ i) (hc : c ≤ 2 ^ i) (hi : inp < 2 ^ c) : Reads r c inp (block i c r inp) := by
  intro xs hx
  have hP : r.P < 2 ^ 2 ^ (i + lg r.n i) := by
    rw [← hx.2]; exact lt_le (pol_lt xs) (by rw [hx.1]; exact Nat.le_of_lt (lg_ok _ _))
  exact block_ok' (rec_ok h6 c _ r.n inp hc (folds_ok _ _ _ hP).2 hi) xs hx

theorem go_ok {j : Nat} (h6 : 6 ≤ j) (f : Nat) : ∀ (r : Row) (len inp : Nat), len < 2 ^ j * f → inp < 2 ^ len →
    Reads r len inp (read.go j (2 ^ j) f r len inp) := by
  induction f with
  | zero => intro r len inp h; omega
  | succ f ih =>
    intro r len inp h hi
    unfold read.go
    split
    · rename_i hl; exact block_ok h6 hl hi
    · rename_i hl
      obtain ⟨d, rfl⟩ : ∃ d, len = 2 ^ j + d := ⟨len - 2 ^ j, by omega⟩
      simp only [Nat.add_sub_cancel_left, and_msk]
      exact Reads.seq (block_ok h6 (Nat.le_refl _) (low_lt _ _)) (ih _ d _ (by rw [Nat.mul_succ] at h; omega) (shr_lt hi (by omega)))

theorem rows_nil (t : List Bool) : rows t [] = (t, []) := by
  induction t with
  | nil => rfl
  | cons l t ih => simp only [rows, row, ih]

/-- **A row reads any number of letters.** -/
theorem read_ok {r : Row} {len inp : Nat} (hi : inp < 2 ^ len) : Reads r len inp (read r len inp) := by
  unfold read
  simp only [pw_eq]
  split
  · rename_i h
    intro xs hx
    rcases (by simpa using h : r.n = 0 ∨ len = 0) with h | h
    · obtain rfl : xs = [] := by
        cases xs with
        | nil => rfl
        | cons a xs => have := hx.1; simp only [size] at this; omega
      rw [rows_nil]; exact ⟨hi, rfl, hx⟩
    · subst h; exact ⟨hi, rfl, hx⟩
  · split
    · have := lg_ok (len - 1) 6
      exact block_ok (Nat.le_add_right _ _) (by omega) hi
    · exact go_ok (Nat.le_add_right _ _) _ _ _ _ (Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)) hi

end RowFast
