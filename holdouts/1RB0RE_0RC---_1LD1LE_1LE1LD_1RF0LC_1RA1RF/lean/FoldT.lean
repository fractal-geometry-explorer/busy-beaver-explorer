import JumpT

/-!
# The jump outside a crossing

`blkT` folds the far part of the zone to a short one, lets `run` do up to `2^k` bounces on the short zone, and puts the far
part back.  `runT` nests this.
-/

namespace H75625

open TM Shift

/-- The lowest `t` bits. -/
def low (t x : Nat) : Nat := x &&& ((1 <<< t) - 1)

theorem low_bit (t x i : Nat) : (low t x).testBit i = (decide (i < t) && x.testBit i) := by
  unfold low
  rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, Bool.and_comm]

theorem low_lt (t x : Nat) : low t x < 2 ^ t := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi; rw [low_bit]; simp [show ¬ i < t by omega]

/-- Folding: `x` modulo `1 + z^(2^K)`, by halves. -/
def fo (K : Nat) : Nat → Nat → Nat
  | 0, x => x
  | i + 1, x => fo K i ((x >>> 2 ^ (K + i)) ^^^ low (2 ^ (K + i)) x)

theorem fo_ok (k : Nat) : ∀ (i x : Nat), x < 2 ^ 2 ^ (k + 1 + i) →
    fo (k + 1) i x < 2 ^ 2 ^ (k + 1) ∧ Dv (2 ^ k) (x ^^^ fo (k + 1) i x) ∧
    ∀ c, (∀ j, x.testBit j = true → j % 2 = c) → ∀ j, (fo (k + 1) i x).testBit j = true → j % 2 = c := by
  intro i
  induction i with
  | zero => intro x h; exact ⟨h, ⟨0, by simp [fo, Si_zero]⟩, fun c hc => hc⟩
  | succ i ih =>
    intro x hx
    have ht : 2 ^ (k + 1 + (i + 1)) = 2 ^ (k + 1 + i) + 2 ^ (k + 1 + i) := by
      rw [show k + 1 + (i + 1) = (k + 1 + i) + 1 by omega, Nat.pow_succ]; omega
    generalize hT : 2 ^ (k + 1 + i) = T at ht
    have hTe : T % 2 = 0 := by rw [← hT, show k + 1 + i = (k + i) + 1 by omega, Nat.pow_succ]; omega
    rw [ht] at hx
    have hy : (x >>> T) ^^^ low T x < 2 ^ T := by
      apply Nat.xor_lt_two_pow _ (low_lt T x)
      rw [Nat.shiftRight_eq_div_pow]
      apply Nat.div_lt_of_lt_mul
      rwa [← Nat.pow_add]
    obtain ⟨h1, h2, h3⟩ := ih ((x >>> T) ^^^ low T x) (by rw [hT]; exact hy)
    simp only [fo, hT]
    refine ⟨h1, ?_, ?_⟩
    · have e : x ^^^ fo (k + 1) i ((x >>> T) ^^^ low T x) =
          U T (x >>> T) ^^^ (((x >>> T) ^^^ low T x) ^^^ fo (k + 1) i ((x >>> T) ^^^ low T x)) := by
        rw [← Nat.xor_assoc]
        congr 1
        apply ext; intro j
        simp only [U, Nat.testBit_xor, low_bit, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
        by_cases hj : j < T
        · simp [hj, show ¬ T ≤ j by omega]
        · simp [hj, show T ≤ j by omega, show T + (j - T) = j by omega]
          cases x.testBit j <;> cases x.testBit (T + j) <;> rfl
      rw [e]
      refine Dv.xor ?_ h2
      refine Dv.mono (j := 2 ^ (k + i)) ⟨x >>> T, ?_⟩ (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Si_pow, show k + i + 1 = k + 1 + i by omega, hT]
    · intro c hc
      apply h3 c
      intro j hj
      rw [Nat.testBit_xor, Nat.testBit_shiftRight, low_bit] at hj
      cases h4 : x.testBit (T + j) with
      | true => have := hc _ h4; omega
      | false => rw [h4] at hj; simp at hj; exact hc _ hj.2

/-- The mask of the odd places. -/
theorem mk_bit : ∀ (f i : Nat), (mk f).testBit i = (decide (i < 2 ^ (f + 1)) && decide (i % 2 = 1)) := by
  intro f
  induction f with
  | zero =>
    intro i
    match i with
    | 0 => rfl
    | 1 => rfl
    | i + 2 =>
      have h : (mk 0).testBit (i + 2) = false := by
        show (2 : Nat).testBit (i + 1 + 1) = false
        rw [Nat.testBit_succ, Nat.testBit_succ]; exact Nat.zero_testBit i
      rw [h]; simp; omega
  | succ f ih =>
    intro i
    have ht : 2 ^ (f + 1 + 1) = 2 ^ (f + 1) + 2 ^ (f + 1) := by rw [Nat.pow_succ 2 (f + 1)]; omega
    have he : 2 ^ (f + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
    rw [mk, Nat.testBit_xor, Nat.testBit_shiftLeft, ih, ih, ht]
    generalize 2 ^ (f + 1) = T at *
    by_cases h1 : i < T
    · simp [h1, show ¬ T ≤ i by omega, show i < T + T by omega]
    · simp [h1, show T ≤ i by omega, show (i - T < T) = (i < T + T) by apply propext; omega,
        show ((i - T) % 2 = 1) = (i % 2 = 1) by apply propext; omega]

/-- The odd places below `n` at least. -/
def odds (n : Nat) : Nat := bif Nat.ble n 4096 then combC else mk n.log2

theorem combC_bit (i : Nat) : combC.testBit i = (decide (i < 2 ^ (11 + 1)) && decide (i % 2 = 1)) := by
  unfold combC; exact mk_bit _ i

theorem odds_bit {n i : Nat} (hi : i < n) (h : i % 2 = 1) : (odds n).testBit i = true := by
  unfold odds
  cases h1 : Nat.ble n 4096 with
  | true =>
    have := Nat.le_of_ble_eq_true h1
    rw [Bool.cond_true, combC_bit, decide_eq_true h, decide_eq_true (show i < 2 ^ (11 + 1) by omega)]; rfl
  | false =>
    rw [Bool.cond_false, mk_bit, decide_eq_true h, decide_eq_true (Nat.lt_trans hi Nat.lt_log2_self)]; rfl

/-- Are all bits of `x < 2^n` at places of the class `c`? -/
def inCls (x n c : Nat) : Bool := Nat.beq (x &&& (bif Nat.beq (c % 2) 0 then odds n else odds (n + 1) >>> 1)) 0

theorem inCls_ok {x n c : Nat} (hx : x < 2 ^ n) (h : inCls x n c = true) (j : Nat) (hj : x.testBit j = true) : j % 2 = c % 2 := by
  have hjn : j < n := by
    apply Classical.byContradiction; intro hc
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))] at hj
    exact absurd hj (by decide)
  have h1 := congrArg (fun y => y.testBit j) (Nat.eq_of_beq_eq_true h)
  simp only [Nat.testBit_and, hj, Nat.zero_testBit, Bool.true_and] at h1
  cases h2 : Nat.beq (c % 2) 0 with
  | true =>
    rw [h2] at h1
    have h3 : c % 2 = 0 := Nat.eq_of_beq_eq_true h2
    apply Classical.byContradiction; intro hc
    simp only [Bool.cond_true] at h1
    rw [odds_bit hjn (by omega)] at h1; exact absurd h1 (by decide)
  | false =>
    rw [h2] at h1
    have h3 : c % 2 ≠ 0 := fun hh => by rw [hh] at h2; exact absurd h2 (by decide)
    apply Classical.byContradiction; intro hc
    simp only [Bool.cond_false] at h1
    rw [Nat.testBit_shiftRight, odds_bit (by omega) (by omega)] at h1; exact absurd h1 (by decide)

/-- Solving `y + z^P y = x`, from the top. -/
def uns (x P : Nat) : Nat := sf 64 P (x >>> P)

theorem DvU_mul (k c : Nat) : DvU (2 ^ k) (2 ^ (k + 1) * c) := by
  induction c with
  | zero => intro b; exact ⟨0, by simp [U, Si_zero]⟩
  | succ c ih =>
    intro b
    have e : U (2 ^ (k + 1) * (c + 1)) b = U (2 ^ (k + 1) * c) b ^^^ ((U (2 ^ (k + 1)) b) <<< (2 ^ (k + 1) * c)) := by
      unfold U
      rw [shl_xor, shl_shl, Nat.mul_succ, Nat.add_comm (2 ^ (k + 1))]
      apply ext; intro i; simp only [Nat.testBit_xor]
      cases b.testBit i <;> cases (b <<< (2 ^ (k + 1) * c)).testBit i <;>
        cases (b <<< (2 ^ (k + 1) * c + 2 ^ (k + 1))).testBit i <;> rfl
    rw [e, ← Si_pow]
    exact (ih b).xor (Dv.shl ⟨b, rfl⟩ _)

/-- The part of the zone near the head that is kept as it is. -/
def nearM : Nat := 64

/-- Up to `2^k` bounces at once. -/
def blkT (k : Nat) (run : Z → Jt) (z : Z) : Option Jt :=
  let J := 2 ^ k
  let P := 2 ^ (k + 1)
  bif Nat.ble (nearM + 3 * P) z.n && Nat.ble nearM z.M then
    let hi := z.w >>> nearM
    bif inCls hi (z.n - nearM) (z.n - nearM) && Nat.beq (z.w >>> z.n) 0 then
      let ns := nearM + P + (z.n - nearM) % P
      let d := z.n - ns
      let ws := low nearM z.w ^^^ (fo (k + 1) (z.n.log2 + 1 - (k + 1)) hi) <<< nearM
      let D := z.w ^^^ ws
      let cs := bif Nat.ble z.m (8 * J) then z.m else 8 * J
      let o := run ⟨ws, ns, low cs z.s, cs, nearM⟩
      bif Nat.ble 1 o.j && Nat.ble o.j J then
        let Y := Sk (J - o.j) (((D <<< o.L) ^^^ U d o.B) >>> o.R)
        let D' := uns Y P
        bif Nat.beq (U P D') Y && Nat.ble k 60 then
          some ⟨o.j, ⟨o.z.w ^^^ D', o.z.n + d, low o.z.m o.z.s ^^^ (z.s >>> cs) <<< o.z.m, o.z.m + (z.m - cs), o.z.M⟩,
            o.R, o.L, o.B <<< d, o.q, 4 * d * o.j + o.acc⟩
        else none
      else none
    else none
  else none

theorem up_split (s c m : Nat) (ext : List Bool) (h : c ≤ m) : up s m ++ ext = up (low c s) c ++ (up (s >>> c) (m - c) ++ ext) := by
  obtain ⟨b, hb⟩ : ∃ b, m = c + b := ⟨m - c, by omega⟩
  subst hb
  have e : up (low c s) c = up s c := up_congr c _ _ (fun k hk => by rw [low_bit]; simp [hk])
  rw [e, up_add, Nat.add_sub_cancel_left, List.append_assoc]

theorem up_join {s' m' : Nat} (h : s' < 2 ^ m') (t c : Nat) (ext : List Bool) :
    up s' m' ++ (up t c ++ ext) = up (s' ^^^ t <<< m') (m' + c) ++ ext := by
  have e := up_glue t m' s' c h
  rw [Nat.xor_comm s', e, List.append_assoc]

theorem up_low (s c : Nat) : up (low c s) c = up s c := up_congr c _ _ (fun k hk => by rw [low_bit]; simp [hk])

theorem DvU.add {j d e : Nat} (h : DvU j d) (h' : DvU j e) : DvU j (d + e) := by
  intro b
  have : U (d + e) b = U d b ^^^ ((U e b) <<< d) := by
    unfold U
    rw [shl_xor, shl_shl, Nat.add_comm e d]
    apply ext; intro i; simp only [Nat.testBit_xor]
    cases b.testBit i <;> cases (b <<< d).testBit i <;> cases (b <<< (d + e)).testBit i <;> rfl
  rw [this]; exact (h b).xor ((h' b).shl d)

theorem U_add (d e b : Nat) : U (d + e) b ^^^ U d b = U e (b <<< d) := by
  unfold U
  rw [shl_shl]
  apply ext; intro i; simp only [Nat.testBit_xor]
  cases b.testBit i <;> cases (b <<< d).testBit i <;> cases (b <<< (d + e)).testBit i <;> rfl

theorem Cl.cast {x n n' M M' : Nat} (h : Cl x n M) (hn : n % 2 = n' % 2) (hM : M' ≤ M) : Cl x n' M' := by
  intro k hk; have := h k hk; omega

/-- **The jump is right.** -/
theorem blkT_ok {k : Nat} {run : Z → Jt} {z : Z} {o : Jt} (hrun : ∀ z', OkT z' (run z')) (h : blkT k run z = some o) :
    OkT z o := by
  intro hg
  obtain ⟨hw, hn0, hMn, hK⟩ := hg
  simp only [blkT] at h
  cases c1 : (Nat.ble (nearM + 3 * 2 ^ (k + 1)) z.n && Nat.ble nearM z.M) with
  | false => rw [c1] at h; simp at h
  | true =>
  rw [c1, Bool.cond_true] at h
  cases c2 : (inCls (z.w >>> nearM) (z.n - nearM) (z.n - nearM) && Nat.beq (z.w >>> z.n) 0) with
  | false => rw [c2] at h; simp at h
  | true =>
  rw [c2, Bool.cond_true] at h
  simp only [Bool.and_eq_true] at c1 c2
  have hn3 := Nat.le_of_ble_eq_true c1.1
  have hM64 := Nat.le_of_ble_eq_true c1.2
  -- the sizes
  have hPpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
  have hPe : 2 ^ (k + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
  obtain ⟨c, hdc⟩ : ∃ c, z.n - (nearM + 2 ^ (k + 1) + (z.n - nearM) % 2 ^ (k + 1)) = 2 ^ (k + 1) * c := by
    have h1 := Nat.div_add_mod (z.n - nearM) (2 ^ (k + 1))
    refine ⟨(z.n - nearM) / 2 ^ (k + 1) - 1, ?_⟩
    rw [Nat.mul_sub]; omega
  have hns : (nearM + 2 ^ (k + 1) + (z.n - nearM) % 2 ^ (k + 1)) + z.n - (nearM + 2 ^ (k + 1) + (z.n - nearM) % 2 ^ (k + 1)) = z.n := by omega
  have hrl := Nat.mod_lt (z.n - nearM) hPpos
  have hsum : (nearM + 2 ^ (k + 1) + (z.n - nearM) % 2 ^ (k + 1)) + (z.n - (nearM + 2 ^ (k + 1) + (z.n - nearM) % 2 ^ (k + 1))) = z.n := by omega
  have hnsb : nearM + 2 ^ (k + 1) ≤ nearM + 2 ^ (k + 1) + (z.n - nearM) % 2 ^ (k + 1) := by omega
  have hdU := DvU_mul k c
  rw [← hdc] at hdU
  have hde : (z.n - (nearM + 2 ^ (k + 1) + (z.n - nearM) % 2 ^ (k + 1))) % 2 = 0 := by
    rw [hdc, Nat.mul_mod, hPe]; simp
  generalize nearM + 2 ^ (k + 1) + (z.n - nearM) % 2 ^ (k + 1) = ns at h hns hsum hnsb hdU hde
  generalize z.n - ns = d at h hsum hdU hde
  -- the folded zone
  have hhi : z.w >>> nearM < 2 ^ (z.n - nearM) := by
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    rwa [← Nat.pow_add, show nearM + (z.n - nearM) = z.n by omega]
  have hfo := fo_ok k (z.n.log2 + 1 - (k + 1)) (z.w >>> nearM) (Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by omega) (by
    have h1 : z.n < 2 ^ (z.n.log2 + 1) := Nat.lt_log2_self
    have h2 : 2 ^ (z.n.log2 + 1) ≤ 2 ^ (k + 1 + (z.n.log2 + 1 - (k + 1))) := Nat.pow_le_pow_right (by omega) (by omega)
    omega)))
  generalize fo (k + 1) (z.n.log2 + 1 - (k + 1)) (z.w >>> nearM) = f at h hfo
  obtain ⟨hf1, hf2, hf3⟩ := hfo
  have hf4 := hf3 ((z.n - nearM) % 2) (fun j hj => inCls_ok hhi c2.1 j hj)
  have hwsb : ∀ j, (low nearM z.w ^^^ f <<< nearM).testBit j = if j < nearM then z.w.testBit j else f.testBit (j - nearM) := by
    intro j
    rw [Nat.testBit_xor, low_bit, Nat.testBit_shiftLeft]
    by_cases hj : j < nearM
    · simp [hj, show ¬ nearM ≤ j by omega]
    · simp [hj, show nearM ≤ j by omega]
  have hDe : z.w ^^^ (low nearM z.w ^^^ f <<< nearM) = ((z.w >>> nearM) ^^^ f) <<< nearM := by
    apply ext; intro j
    rw [Nat.testBit_xor, hwsb, Nat.testBit_shiftLeft, Nat.testBit_xor, Nat.testBit_shiftRight]
    by_cases hj : j < nearM
    · simp [hj, show ¬ nearM ≤ j by omega]
    · simp [hj, show nearM ≤ j by omega, show nearM + (j - nearM) = j by omega]
  have hws : low nearM z.w ^^^ f <<< nearM < 2 ^ ns := by
    apply Nat.lt_pow_two_of_testBit
    intro j hj
    rw [hwsb, ite_eq_right (by omega)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hf1 (Nat.pow_le_pow_right (by omega) (by omega)))
  have hwsK : Kl (low nearM z.w ^^^ f <<< nearM) ns nearM := by
    intro j h1 h2
    rw [hwsb, ite_eq_right (by omega)] at h2
    have := hf4 _ h2; omega
  have hDv : Dv (2 ^ k) (z.w ^^^ (low nearM z.w ^^^ f <<< nearM)) := by rw [hDe]; exact hf2.shl _
  have hDc : Cl (z.w ^^^ (low nearM z.w ^^^ f <<< nearM)) ns nearM := by
    intro j hj
    rw [hDe, Nat.testBit_shiftLeft, Nat.testBit_xor] at hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    refine ⟨hj.1, ?_⟩
    have h3 : (j - nearM) % 2 = (z.n - nearM) % 2 := by
      cases h1 : (z.w >>> nearM).testBit (j - nearM) with
      | true => exact inCls_ok hhi c2.1 _ h1
      | false => rw [h1] at hj; exact hf4 _ (by simpa using hj.2)
    omega
  have hDl : z.w ^^^ (low nearM z.w ^^^ f <<< nearM) < 2 ^ (ns + d) := by
    rw [hsum]; exact Nat.xor_lt_two_pow hw (Nat.lt_of_lt_of_le hws (Nat.pow_le_pow_right (by omega) (by omega)))
  generalize low nearM z.w ^^^ f <<< nearM = ws at h hws hwsK hDv hDc hDl
  have hcs : (bif Nat.ble z.m (8 * 2 ^ k) then z.m else 8 * 2 ^ k) ≤ z.m := by
    cases hh : Nat.ble z.m (8 * 2 ^ k) with
    | true => exact Nat.le_refl _
    | false =>
      have : ¬ z.m ≤ 8 * 2 ^ k := fun h' => by rw [Nat.ble_eq_true_of_le h'] at hh; exact absurd hh (by decide)
      simp only [Bool.cond_false]; omega
  generalize (bif Nat.ble z.m (8 * 2 ^ k) then z.m else 8 * 2 ^ k) = cs at h hcs
  -- the run on the folded zone
  have hr := hrun ⟨ws, ns, low cs z.s, cs, nearM⟩ ⟨hws, by show 0 < ns; omega, by show nearM ≤ ns; omega, hwsK⟩
  generalize run ⟨ws, ns, low cs z.s, cs, nearM⟩ = o' at h hr
  obtain ⟨⟨gw, gn, gM, gK⟩, hr⟩ := hr
  cases c3 : (Nat.ble 1 o'.j && Nat.ble o'.j (2 ^ k)) with
  | false => rw [c3] at h; simp at h
  | true =>
  rw [c3, Bool.cond_true] at h
  simp only [Bool.and_eq_true] at c3
  have hj := Nat.le_of_ble_eq_true c3.2
  obtain ⟨D0, a1, a2, a3, _⟩ := hr d _ hde (hdU.mono hj) (hDv.mono hj) hDc hDl
  rw [← a3, shl_shr] at h
  generalize uns _ _ = D' at h
  revert h
  cases c4 : (Nat.beq (U (2 ^ (k + 1)) D') (Sk (2 ^ k - o'.j) (Si o'.j D0)) && Nat.ble k 60) with
  | false => intro h; simp at h
  | true =>
  simp only [Bool.cond_true, Option.some.injEq]
  intro h
  simp only [Bool.and_eq_true] at c4
  have hk60 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by have := Nat.le_of_ble_eq_true c4.2; omega)
  have hDD : D' = D0 := by
    apply U_inj hPpos
    rw [Nat.eq_of_beq_eq_true c4.1, Sk_eq (by omega), ← Si_add, show 2 ^ k - o'.j + o'.j = 2 ^ k by omega, Si_pow]
  subst hDD
  subst h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Nat.xor_lt_two_pow (Nat.lt_of_lt_of_le gw (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ d))) a2
  · show 0 < o'.z.n + d; omega
  · show o'.z.M ≤ o'.z.n + d; omega
  · intro j h1 h2
    change (o'.z.w ^^^ D').testBit j = true at h2
    show j % 2 = (o'.z.n + d) % 2
    rw [Nat.testBit_xor] at h2
    cases h3 : o'.z.w.testBit j with
    | true => have := gK j h1 h3; omega
    | false => rw [h3] at h2; have := a1 j (by simpa using h2); omega
  · intro d2 D2 e1 e2 e3 e4 e5
    have hC2 : Cl D2 ns nearM := e4.cast (by omega) hM64
    have hl2 : ∀ {x : Nat}, x < 2 ^ (ns + d) → x < 2 ^ (ns + (d + d2)) := fun h =>
      Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨E, b1, b2, b3, b4⟩ := hr (d + d2) ((z.w ^^^ ws) ^^^ D2) (by omega) ((hdU.mono hj).add e2) ((hDv.mono hj).xor e3)
      (hDc.xor hC2) (Nat.xor_lt_two_pow (hl2 hDl) (by rw [← Nat.add_assoc, hsum]; exact e5))
    refine ⟨E ^^^ D', ?_, ?_, ?_, ?_⟩
    · exact (b1.xor a1).cast (by show o'.z.n % 2 = (o'.z.n + d) % 2; omega) (Nat.le_refl _)
    · show E ^^^ D' < 2 ^ (o'.z.n + d + d2)
      rw [Nat.add_assoc]
      exact Nat.xor_lt_two_pow b2 (Nat.lt_of_lt_of_le a2 (Nat.pow_le_pow_right (by omega) (by omega)))
    · show (Si o'.j (E ^^^ D')) <<< o'.R = (D2 <<< o'.L) ^^^ U d2 (o'.B <<< d)
      rw [Si_xor, shl_xor, b3, a3, ← U_add d d2 o'.B, shl_xor]
      apply ext; intro i; simp only [Nat.testBit_xor]
      cases ((z.w ^^^ ws) <<< o'.L).testBit i <;> cases (D2 <<< o'.L).testBit i <;> cases (U (d + d2) o'.B).testBit i <;>
        cases (U d o'.B).testBit i <;> rfl
    · intro p ext r
      have := b4 p (up (z.s >>> cs) (z.m - cs) ++ ext) r
      have w1 : ws ^^^ ((z.w ^^^ ws) ^^^ D2) = z.w ^^^ D2 := by
        apply Shift.ext; intro i; simp only [Nat.testBit_xor]
        cases ws.testBit i <;> cases z.w.testBit i <;> cases D2.testBit i <;> rfl
      have w2 : o'.z.w ^^^ E = (o'.z.w ^^^ D') ^^^ (E ^^^ D') := by
        apply Shift.ext; intro i; simp only [Nat.testBit_xor]
        cases o'.z.w.testBit i <;> cases D'.testBit i <;> cases E.testBit i <;> rfl
      simp only [] at this
      rw [w1, w2, ← Nat.add_assoc, hsum, ← up_split _ _ _ _ hcs, ← up_low o'.z.s, up_join (low_lt _ _), ← Nat.add_assoc] at this
      obtain ⟨n, hn, hs⟩ := this
      refine ⟨n, ?_, hs⟩
      show 4 * d2 * o'.j + (4 * d * o'.j + o'.acc) ≤ n
      have : 4 * (d + d2) * o'.j = 4 * d2 * o'.j + 4 * d * o'.j := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_comm]
      omega

/-! ## Nesting -/

/-- Runs of `blk` one after the other, at most `rem` bounces. -/
def lpT (blk : Nat → Z → Option Jt) : Nat → Nat → Jt → Jt
  | 0, _, a => a
  | f + 1, rem, a =>
    match blk rem a.z with
    | some o => bif Nat.ble o.j rem && (Nat.ble 1 o.j && Nat.ble (a.j + o.j) (2 ^ 63)) then lpT blk f (rem - o.j) (comp a o) else a
    | none => a

theorem lpT_ok {blk : Nat → Z → Option Jt} (hb : ∀ rem z o, blk rem z = some o → OkT z o) (z : Z) :
    ∀ (f rem : Nat) (a : Jt), OkT z a → a.j ≤ 2 ^ 63 → OkT z (lpT blk f rem a) := by
  intro f
  induction f with
  | zero => intro rem a h _; exact h
  | succ f ih =>
    intro rem a h hj
    unfold lpT
    cases h1 : blk rem a.z with
    | none => exact h
    | some o =>
      simp only
      cases h2 : (Nat.ble o.j rem && (Nat.ble 1 o.j && Nat.ble (a.j + o.j) (2 ^ 63))) with
      | false => exact h
      | true =>
        simp only [Bool.and_eq_true] at h2
        exact ih _ _ (comp_ok h (hb _ _ _ h1) (by omega)) (Nat.le_of_ble_eq_true h2.2.2)

/-- One run: the largest jump of the list that fits and works, or one bounce. -/
def runT : List Nat → Nat → Z → Option Jt
  | [], rem, z => bif Nat.beq rem 0 then none else stepT z
  | k :: ks, rem, z =>
    bif Nat.ble (2 ^ k) rem && Nat.ble (nearM + 3 * 2 ^ (k + 1)) z.n then
      match blkT k (fun z' => lpT (runT ks) (2 ^ k) (2 ^ k) (idJ z')) z with
      | some o => some o
      | none => runT ks rem z
    else runT ks rem z

theorem runT_ok : ∀ (ks : List Nat) (rem : Nat) (z : Z) (o : Jt), runT ks rem z = some o → OkT z o := by
  intro ks
  induction ks with
  | nil =>
    intro rem z o h
    unfold runT at h
    cases h1 : Nat.beq rem 0 with
    | true => rw [h1] at h; simp at h
    | false => rw [h1] at h; exact stepT_ok h
  | cons k ks ih =>
    intro rem z o h
    unfold runT at h
    cases h1 : (Nat.ble (2 ^ k) rem && Nat.ble (nearM + 3 * 2 ^ (k + 1)) z.n) with
    | false => rw [h1] at h; exact ih _ _ _ h
    | true =>
      rw [h1, Bool.cond_true] at h
      cases h2 : blkT k (fun z' => lpT (runT ks) (2 ^ k) (2 ^ k) (idJ z')) z with
      | none => rw [h2] at h; exact ih _ _ _ h
      | some o' =>
        rw [h2] at h
        simp only [Option.some.injEq] at h
        subst h
        exact blkT_ok (fun z' => lpT_ok ih z' _ _ _ (idJ_ok z') (Nat.zero_le _)) h2

end H75625
