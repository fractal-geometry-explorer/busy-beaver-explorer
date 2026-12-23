import Series

/-!
# The bulk as one big number

Third piece of the certificate (`CERT_PLAN.md`).  The odd letters `U` of the bulk are the bits of a `Nat`
(`bitsL m u`, far end first).  `bulk_block`: for `2^t` sweeps `cs`, a candidate `Y` that passes one shifted-XOR
check is the bulk after the sweeps, and the parity each sweep carries out of the bulk is read back from the bits of
`Y` above `m` (`backA`).
-/

namespace H58953

def ofL (l : List Bool) : Ser := fun i => l.getD i false
def ofN (n : Nat) : Ser := fun i => n.testBit i

/-- The low `m` bits of `u`, bit 0 first. -/
def bitsL : Nat → Nat → List Bool
  | 0, _ => []
  | m + 1, u => u.testBit 0 :: bitsL m (u / 2)

theorem length_bitsL (m : Nat) : ∀ u, (bitsL m u).length = m := by
  induction m with
  | zero => intro u; rfl
  | succ m ih => intro u; simp only [bitsL, List.length_cons, ih]

theorem getD_bitsL (m : Nat) : ∀ u i, i < m → (bitsL m u).getD i false = u.testBit i := by
  induction m with
  | zero => intro u i h; omega
  | succ m ih =>
    intro u i h
    cases i with
    | zero => rfl
    | succ i =>
      show (bitsL m (u / 2)).getD i false = u.testBit (i + 1)
      rw [ih _ _ (by omega), Nat.testBit_succ]

theorem ext_getD : ∀ (l1 l2 : List Bool), l1.length = l2.length →
    (∀ i, i < l1.length → l1.getD i false = l2.getD i false) → l1 = l2 := by
  intro l1
  induction l1 with
  | nil => intro l2 h _; cases l2 with
    | nil => rfl
    | cons b l2 => simp at h
  | cons a l1 ih =>
    intro l2 h H
    cases l2 with
    | nil => simp at h
    | cons b l2 =>
      have h0 : a = b := H 0 (by simp)
      have hl : l1.length = l2.length := by simpa using h
      rw [h0, ih l2 hl (fun i hi => H (i + 1) (by simp; omega))]

/-! ## Lists against streams -/

theorem Q_congr (c : Bool) (f g : Ser) : ∀ i, (∀ j, j < i → f j = g j) → Q c f i = Q c g i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro H
    show bne (Q c f i) (f i) = bne (Q c g i) (g i)
    rw [ih (fun j hj => H j (by omega)), H i (by omega)]

theorem length_qs (U : List Bool) : ∀ c, (qs c U).length = U.length := by
  induction U with
  | nil => intro c; rfl
  | cons x U ih => intro c; simp only [qs, List.length_cons, ih]

theorem Q_cons (c x : Bool) (z : List Bool) : ∀ i, Q c (ofL (x :: z)) (i + 1) = Q (bne c x) (ofL z) i := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    show bne (Q c (ofL (x :: z)) (i + 1)) (ofL z i) = bne (Q (bne c x) (ofL z) i) (ofL z i)
    rw [ih]

theorem qs_Q (U : List Bool) : ∀ c i, i < U.length → (qs c U).getD i false = Q c (ofL U) i := by
  induction U with
  | nil => intro c i h; simp at h
  | cons x U ih =>
    intro c i h
    cases i with
    | zero => rfl
    | succ i =>
      rw [Q_cons]
      exact ih _ _ (by simpa using h)

theorem par_Q (U : List Bool) : ∀ c, par c U = Q c (ofL U) U.length := by
  induction U with
  | nil => intro c; rfl
  | cons x U ih => intro c; rw [List.length_cons, Q_cons]; exact ih _

/-- The bulk after the sweeps `cs`. -/
def rnL : List Bool → List Bool → List Bool
  | [], U => U
  | c :: cs, U => rnL cs (qs c U)
/-- The parity each sweep carries out of the bulk. -/
def parsL : List Bool → List Bool → List Bool
  | [], _ => []
  | c :: cs, U => par c U :: parsL cs (qs c U)
def parsS (m : Nat) : List Bool → Ser → List Bool
  | [], _ => []
  | c :: cs, f => Q c f m :: parsS m cs (Q c f)

theorem rows_bridge (m : Nat) (cs : List Bool) : ∀ (U : List Bool) (f : Ser), U.length = m →
    (∀ i, i < m → U.getD i false = f i) →
    (rnL cs U).length = m ∧ (∀ i, i < m → (rnL cs U).getD i false = Rn cs f i) ∧ parsL cs U = parsS m cs f := by
  induction cs with
  | nil => intro U f hl H; exact ⟨hl, H, rfl⟩
  | cons c cs ih =>
    intro U f hl H
    have hq : ∀ i, i < m → (qs c U).getD i false = Q c f i := by
      intro i hi
      rw [qs_Q U c i (by omega)]
      exact Q_congr c _ _ i (fun j hj => H j (by omega))
    have hp : par c U = Q c f m := by
      rw [par_Q, hl]
      exact Q_congr c _ _ m H
    obtain ⟨h1, h2, h3⟩ := ih (qs c U) (Q c f) (by rw [length_qs, hl]) hq
    refine ⟨h1, h2, ?_⟩
    show par c U :: parsL cs (qs c U) = Q c f m :: parsS m cs (Q c f)
    rw [hp, h3]

/-! ## Reading the rows back -/

def un (h : Ser) : Ser := fun i => bne (h (i + 1)) (h i)
def unn : Nat → Ser → Ser
  | 0, h => h
  | n + 1, h => un (unn n h)
def shl (m : Nat) (h : Ser) : Ser := fun i => h (m + i)
/-- `[un^(n-1) h 0, …, un h 0, h 0]`. -/
def back : Nat → Ser → List Bool
  | 0, _ => []
  | n + 1, h => back n (un h) ++ [h 0]

theorem un_Q (c : Bool) (f : Ser) : un (Q c f) = f := by
  funext i; exact (Q_succ c f i).symm

theorem unn_un (n : Nat) : ∀ h, unn n (un h) = un (unn n h) := by
  induction n with
  | zero => intro h; rfl
  | succ n ih => intro h; show un (unn n (un h)) = un (un (unn n h)); rw [ih]

theorem unn_Rn (cs : List Bool) : ∀ f, unn cs.length (Rn cs f) = f := by
  induction cs with
  | nil => intro f; rfl
  | cons c cs ih =>
    intro f
    show un (unn cs.length (Rn cs (Q c f))) = f
    rw [ih, un_Q]

theorem back_succ (n : Nat) : ∀ h, back (n + 1) h = unn n h 0 :: back n h := by
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
    intro h
    show back (n + 1) (un h) ++ [h 0] = unn (n + 1) h 0 :: (back n (un h) ++ [h 0])
    rw [ih, unn_un]; rfl

theorem parsS_back (m : Nat) (cs : List Bool) : ∀ f, parsS m cs f = back cs.length (shl m (Rn cs f)) := by
  induction cs with
  | nil => intro f; rfl
  | cons c cs ih =>
    intro f
    show Q c f m :: parsS m cs (Q c f) = back (cs.length + 1) (shl m (Rn cs (Q c f)))
    rw [back_succ, ih]
    have e : unn cs.length (shl m (Rn cs (Q c f))) 0 = Q c f m := by
      have e2 : ∀ (n : Nat) (h : Ser), unn n (shl m h) = shl m (unn n h) := by
        intro n
        induction n with
        | zero => intro h; rfl
        | succ n ih2 => intro h; show un (unn n (shl m h)) = shl m (un (unn n h)); rw [ih2]; rfl
      rw [e2, unn_Rn]; rfl
    rw [e]

theorem back_congr (n : Nat) : ∀ h h' : Ser, (∀ i, i < n → h i = h' i) → back n h = back n h' := by
  induction n with
  | zero => intro h h' _; rfl
  | succ n ih =>
    intro h h' H
    show back n (un h) ++ [h 0] = back n (un h') ++ [h' 0]
    rw [H 0 (by omega), ih (un h) (un h') (fun i hi => by
      show bne (h (i + 1)) (h i) = bne (h' (i + 1)) (h' i)
      rw [H (i + 1) (by omega), H i (by omega)])]

/-! ## Numbers -/

theorem ofN_xor (a b : Nat) : ofN (a ^^^ b) = xr (ofN a) (ofN b) := by
  funext i; simp [ofN, xr, Nat.testBit_xor]

theorem ofN_shl (a k : Nat) : ofN (a <<< k) = shn k (ofN a) := by
  funext i
  simp only [ofN, shn, Nat.testBit_shiftLeft]
  by_cases h : i < k
  · have h' : ¬ (i ≥ k) := by omega
    simp [h, h']
  · have h' : i ≥ k := by omega
    simp [h, h']

theorem ofN_un (a : Nat) : ofN (a ^^^ (a >>> 1)) = un (ofN a) := by
  funext i
  simp only [ofN, un, Nat.testBit_xor, Nat.testBit_shiftRight]
  have e : 1 + i = i + 1 := by omega
  rw [e]
  cases a.testBit i <;> cases a.testBit (i + 1) <;> rfl

theorem ofN_shr (a m : Nat) : ofN (a >>> m) = shl m (ofN a) := by
  funext i; simp [ofN, shl, Nat.testBit_shiftRight]

/-- `Cs` as a number. -/
def CsN : List Bool → Nat
  | [] => 0
  | c :: cs => (c.toNat <<< cs.length) ^^^ (CsN cs ^^^ (CsN cs <<< 1))

theorem ofN_toNat (c : Bool) : ofN c.toNat = dl c := by
  funext i
  cases i with
  | zero => cases c <;> rfl
  | succ i => cases c <;> simp [ofN, dl, Nat.testBit_succ]

theorem ofN_CsN (cs : List Bool) : ofN (CsN cs) = Cs cs := by
  induction cs with
  | nil => funext i; simp [ofN, CsN, Cs, zs]
  | cons c cs ih =>
    show ofN ((c.toNat <<< cs.length) ^^^ (CsN cs ^^^ (CsN cs <<< 1))) = xr (shn cs.length (dl c)) (D (Cs cs))
    rw [ofN_xor, ofN_xor, ofN_shl, ofN_shl, ofN_toNat, ih, shn_succ, shn_zero]; rfl

/-- `back` on a number, newest first into `acc`. -/
def backA : Nat → Nat → List Bool → List Bool
  | 0, _, acc => acc
  | n + 1, W, acc => backA n (W ^^^ (W >>> 1)) (W.testBit 0 :: acc)

theorem backA_eq (n : Nat) : ∀ W acc, backA n W acc = back n (ofN W) ++ acc := by
  induction n with
  | zero => intro W acc; rfl
  | succ n ih =>
    intro W acc
    show backA n (W ^^^ (W >>> 1)) (W.testBit 0 :: acc) = (back n (un (ofN W)) ++ [ofN W 0]) ++ acc
    rw [ih, ofN_un]; simp [ofN]

/-- **`2^t` sweeps of the bulk by one check.** -/
theorem bulk_block (t m u Y : Nat) (cs : List Bool) (hJ : cs.length = 2 ^ t)
    (hchk : (Y ^^^ (Y <<< 2 ^ t)) % 2 ^ (m + 2 ^ t) = ((u <<< 2 ^ t) ^^^ CsN cs) % 2 ^ (m + 2 ^ t)) :
    rnL cs (bitsL m u) = bitsL m Y ∧ parsL cs (bitsL m u) = backA (2 ^ t) (Y >>> m) [] := by
  let f : Ser := ofL (bitsL m u)
  have hf : ∀ i, i < m → (bitsL m u).getD i false = f i := fun i _ => rfl
  obtain ⟨h1, h2, h3⟩ := rows_bridge m cs (bitsL m u) f (length_bitsL m u) hf
  -- the stream equation
  have hD := Dn_Rn cs f
  rw [hJ, Dn_pow2] at hD
  have hY : ∀ i, i < m + 2 ^ t → ofN Y i = Rn cs f i := by
    apply agree_of_Dk (2 ^ t) (m + 2 ^ t) (Nat.two_pow_pos t)
    intro i hi
    rw [hD, ← ofN_shl, ← ofN_xor, ← ofN_CsN]
    have e := congrArg (fun x => Nat.testBit x i) hchk
    simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] at e
    show (Y ^^^ (Y <<< 2 ^ t)).testBit i = bne (shn (2 ^ t) f i) ((CsN cs).testBit i)
    rw [e, Nat.testBit_xor, Nat.testBit_shiftLeft]
    simp only [shn]
    by_cases h : i < 2 ^ t
    · have h' : ¬ (i ≥ 2 ^ t) := by omega
      simp [h, h']
    · have h' : i ≥ 2 ^ t := by omega
      have e3 : f (i - 2 ^ t) = u.testBit (i - 2 ^ t) := getD_bitsL m u _ (by omega)
      simp [h, h', e3]
  constructor
  · apply ext_getD
    · rw [h1, length_bitsL]
    · intro i hi
      rw [h1] at hi
      rw [h2 i hi, getD_bitsL m Y i hi, ← hY i (by omega)]; rfl
  · rw [h3, parsS_back, hJ, backA_eq, ofN_shr, List.append_nil]
    apply back_congr
    intro i hi
    exact (hY (m + i) (by omega)).symm

/-! ## Any number of sweeps

`(1+y)^J` is the product of the factors `1 + y^(2^k)` over the binary digits of `J` (`DpN`), and `D^J` is injective
on prefixes (`agree_of_Dn`), so the check works for every `J`, at one shift and XOR per digit. -/

theorem agree_of_Dn (n M : Nat) : ∀ (g h : Ser), (∀ i, i < M → Dn n g i = Dn n h i) → ∀ i, i < M → g i = h i := by
  induction n with
  | zero => intro g h H; exact H
  | succ n ih =>
    intro g h H
    apply ih
    apply agree_of_Dk 1 M (by omega)
    intro i hi
    have e : ∀ G : Ser, xr G (shn 1 G) = D G := by
      intro G; rw [shn_succ, shn_zero]; rfl
    rw [e, e]
    exact H i hi

/-- Multiply by `(1+y)^(j * 2^k)`, digit by digit. -/
def DpA : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, Y => Y
  | f + 1, k, j, Y => if j = 0 then Y else DpA f (k + 1) (j / 2) (if j % 2 = 1 then Y ^^^ (Y <<< 2 ^ k) else Y)

theorem ofN_DpA : ∀ (f k j Y : Nat), j < 2 ^ f → ofN (DpA f k j Y) = Dn (j * 2 ^ k) (ofN Y) := by
  intro f
  induction f with
  | zero =>
    intro k j Y hj
    have : j = 0 := by simpa using hj
    subst this
    simp [DpA, Dn]
  | succ f ih =>
    intro k j Y hj
    simp only [DpA]
    split
    · rename_i h0; subst h0; simp [Dn]
    · have hj2 : j / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      rw [ih (k + 1) (j / 2) _ hj2]
      have earith : j * 2 ^ k = j / 2 * 2 ^ (k + 1) + j % 2 * 2 ^ k := by
        have h := (Nat.div_add_mod j 2).symm
        rw [Nat.pow_succ]
        generalize 2 ^ k = p
        generalize j / 2 = a at h ⊢
        generalize j % 2 = b at h ⊢
        subst h
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm 2 a p, Nat.mul_comm 2 p]
      rw [earith, Dn_add]
      congr 1
      split
      · rename_i h1
        rw [h1, Nat.one_mul, Dn_pow2, ofN_xor, ofN_shl]
      · rename_i h1
        have : j % 2 = 0 := by omega
        rw [this, Nat.zero_mul]; rfl

def DpN (J Y : Nat) : Nat := DpA 64 0 J Y

theorem ofN_DpN (J Y : Nat) (hJ : J < 2 ^ 64) : ofN (DpN J Y) = Dn J (ofN Y) := by
  have := ofN_DpA 64 0 J Y hJ
  rw [Nat.pow_zero, Nat.mul_one] at this
  exact this

/-- **Any number of sweeps of the bulk by one check.** -/
theorem bulk_blockG (m u Y : Nat) (cs : List Bool) (hJ : cs.length < 2 ^ 64)
    (hchk : (DpN cs.length Y) % 2 ^ (m + cs.length) = ((u <<< cs.length) ^^^ CsN cs) % 2 ^ (m + cs.length)) :
    rnL cs (bitsL m u) = bitsL m Y ∧ parsL cs (bitsL m u) = backA cs.length (Y >>> m) [] := by
  let f : Ser := ofL (bitsL m u)
  have hf : ∀ i, i < m → (bitsL m u).getD i false = f i := fun i _ => rfl
  obtain ⟨h1, h2, h3⟩ := rows_bridge m cs (bitsL m u) f (length_bitsL m u) hf
  have hD := Dn_Rn cs f
  have hY : ∀ i, i < m + cs.length → ofN Y i = Rn cs f i := by
    apply agree_of_Dn cs.length (m + cs.length)
    intro i hi
    rw [hD, ← ofN_DpN _ _ hJ, ← ofN_CsN]
    have e := congrArg (fun x => Nat.testBit x i) hchk
    simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] at e
    show (DpN cs.length Y).testBit i = bne (shn cs.length f i) ((CsN cs).testBit i)
    rw [e, Nat.testBit_xor, Nat.testBit_shiftLeft]
    simp only [shn]
    by_cases h : i < cs.length
    · have h' : ¬ (i ≥ cs.length) := by omega
      simp [h, h']
    · have h' : i ≥ cs.length := by omega
      have e3 : f (i - cs.length) = u.testBit (i - cs.length) := getD_bitsL m u _ (by omega)
      simp [h, h', e3]
  constructor
  · apply ext_getD
    · rw [h1, length_bitsL]
    · intro i hi
      rw [h1] at hi
      rw [h2 i hi, getD_bitsL m Y i hi, ← hY i (by omega)]; rfl
  · rw [h3, parsS_back, backA_eq, ofN_shr, List.append_nil]
    apply back_congr
    intro i hi
    exact (hY (m + i) (by omega)).symm

end H58953
