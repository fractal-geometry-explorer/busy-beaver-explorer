import CrossW

/-!
# The reading of an eat rebuild, as a walk over the digits of the old counter

The tape of the reading is a `K1`-configuration `tcfg H A v (cons true (encU T blank)) R`: the untouched top part
`T` of the old up-counter, the junction `1`, the new up-counter `A` aligned with the gap, the down-counter `v`; the
header is `hdr0` or `hdr2` (`hK f`).  A phase of ticks fills `A` with ones (Phase.lean); then the carry crosses the
junction (CrossW.lean), which depends on the parity of the width of `A` and on the low digits of `T`:

* odd width `2i+1`, `T = x 1^j 0 0^z 1 T2`: the junction `10` below `T2` (the end of the reading, JunctionPhase.lean);
* even width `2i`: `T = 0 1 T2` gives the K1-configuration with `A = []` on `T2`, `T = 0 0 0^z 1 T2` the one with
  `A = 1 0^z`, and `T = 1 y 1^j 0 0^z 1 T2` the junction `10` below `T2`.

Each crossing writes a few digits below `v` (or, in one case, also lowers it by one).  `rd` follows the walk and
returns where it ends and how `v` changed: `val v' + M = 2^P val v + C`.  `rd_reach` proves that the machine does so.
-/

namespace H14216

open TM

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

local notation "rf" => List.replicate

/-- The headers of the K1-configurations: flags `00` and `10`. -/
def hK : Bool → List Bool
  | false => hdr0
  | true => hdr2

/-- The three digits of `v` that a crossing writes for the header's flags. -/
def sK : Bool → List Bool
  | false => [false, true, false]
  | true => [false, false, false]

theorem hK_hdr (f : Bool) : IsHdr (hK f) := by
  cases f
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))

/-- `0^z 1 T2 ↦ (z, T2)`. -/
def pz : List Bool → Option (Nat × List Bool)
  | [] => none
  | true :: T => some (0, T)
  | false :: T => (pz T).map (fun p => (p.1 + 1, p.2))

/-- `1^j 0 0^z 1 T2 ↦ (j, z, T2)`. -/
def pj : List Bool → Option (Nat × Nat × List Bool)
  | [] => none
  | false :: T => (pz T).map (fun p => (0, p.1, p.2))
  | true :: T => (pj T).map (fun p => (p.1 + 1, p.2.1, p.2.2))

theorem pz_spec : ∀ (T : List Bool) (z : Nat) (T2 : List Bool), pz T = some (z, T2) → T = rf z false ++ true :: T2
  | [], z, T2, h => by simp [pz] at h
  | true :: T, z, T2, h => by
    simp only [pz, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | false :: T, z, T2, h => by
    cases h1 : pz T with
    | none => simp [pz, h1] at h
    | some p =>
      obtain ⟨z', T2'⟩ := p
      simp only [pz, h1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [pz_spec T z' T2' h1]
      rfl

theorem pj_spec : ∀ (T : List Bool) (j z : Nat) (T2 : List Bool), pj T = some (j, z, T2) →
    T = rf j true ++ false :: rf z false ++ true :: T2
  | [], j, z, T2, h => by simp [pj] at h
  | false :: T, j, z, T2, h => by
    cases h1 : pz T with
    | none => simp [pj, h1] at h
    | some p =>
      obtain ⟨z', T2'⟩ := p
      simp only [pj, h1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [pz_spec T z' T2' h1]
      rfl
  | true :: T, j, z, T2, h => by
    cases h1 : pj T with
    | none => simp [pj, h1] at h
    | some p =>
      obtain ⟨j', z', T2'⟩ := p
      simp only [pj, h1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [pj_spec T j' z' T2' h1]
      rfl

/-- Where a reading ends (the header, `A`, `T` of the junction-`10` configuration) and how the down-counter changed:
`v'.length = v.length + P` and `val v' + M = 2 ^ P * val v + C`. -/
structure RdRes where
  H : List Bool
  A : List Bool
  T : List Bool
  P : Nat
  M : Nat
  C : Nat

/-- A first stage (`P1 M1 C1`) followed by the rest `r`. -/
def RdRes.after (P1 M1 C1 : Nat) (r : RdRes) : RdRes :=
  { r with P := P1 + r.P, M := r.M + 2 ^ r.P * M1, C := 2 ^ r.P * C1 + r.C }

/-- The end of a crossing at the junction `10`. -/
def RdRes.fin (H : List Bool) (j z : Nat) (T2 : List Bool) (P M C : Nat) : RdRes :=
  ⟨H, rf j false ++ true :: rf z false, T2, P, M, C⟩

/-- The walk of the reading from the K1-configuration with flags `f`, up-counter `A` and top part `T` (fuel `n`). -/
def rd : Nat → Bool → List Bool → List Bool → Option RdRes
  | 0, _, _, _ => none
  | n + 1, f, A, T =>
    if A.length % 2 = 1 then
      match T with
      | x :: T1 => (pj T1).map fun p => RdRes.fin (if x then hdr1 else hdr0) p.1 p.2.1 p.2.2
          (3 * (A.length / 2) + 4) (2 ^ (3 * (A.length / 2) + 4) * (2 ^ A.length - 1 - val A))
          (val (x :: trp (A.length / 2) true ++ sK f))
      | [] => none
    else
      match T with
      | false :: true :: T2 => (rd n true [] T2).map (RdRes.after (3 * (A.length / 2) + 3)
          (2 ^ (3 * (A.length / 2) + 3) * (2 ^ A.length - 1 - val A)) (val (trp (A.length / 2) true ++ sK f)))
      | false :: false :: T1 =>
        match pz T1 with
        | some (z, T2) =>
          if A.length = 0 then
            (if f then (rd n true (true :: rf z false) T2).map (RdRes.after 3 8 7)
             else (rd n true (true :: rf z false) T2).map (RdRes.after 3 0 1))
          else (rd n true (true :: rf z false) T2).map (RdRes.after (3 * (A.length / 2) + 3)
            (2 ^ (3 * (A.length / 2) + 3) * (2 ^ A.length - 1 - val A))
            (val (false :: trp (A.length / 2 - 1) true ++ true :: true :: sK f)))
        | none => none
      | true :: y :: T1 => (pj T1).map fun p => RdRes.fin (if y then hdr2 else hdr3) p.1 p.2.1 p.2.2
          (3 * (A.length / 2) + 4) (2 ^ (3 * (A.length / 2) + 4) * (2 ^ A.length - 1 - val A))
          (val (false :: trp (A.length / 2) true ++ sK f))
      | _ => none

/-! The crossings with the flags as parameters. -/

theorem x_odd (f x : Bool) (i j z : Nat) (T2 v : List Bool) (R : Tape) :
    Reach (tcfg (hK f) (rf (2 * i + 1) true) v (cons true (encU (x :: rf j true ++ false :: rf z false ++ true :: T2) blank)) R)
      (tcfg (if x then hdr1 else hdr0) (rf j false ++ true :: rf z false) (x :: trp i true ++ sK f ++ v) (Jt T2) R) := by
  cases f <;> cases x
  · exact cr_odd_00_0_w i j z T2 v R
  · exact cr_odd_00_1_w i j z T2 v R
  · exact cr_odd_10_0_w i j z T2 v R
  · exact cr_odd_10_1_w i j z T2 v R

theorem x_a (f : Bool) (i : Nat) (T2 v : List Bool) (R : Tape) :
    Reach (tcfg (hK f) (rf (2 * i) true) v (cons true (encU (false :: true :: T2) blank)) R)
      (tcfg hdr2 [] (trp i true ++ sK f ++ v) (cons true (encU T2 blank)) R) := by
  cases f
  · exact cr_a_00_w i T2 v R
  · exact cr_a_10_w i T2 v R

theorem x_b (f : Bool) (i z : Nat) (T2 v : List Bool) (R : Tape) :
    Reach (tcfg (hK f) (rf (2 * i + 2) true) v (cons true (encU (false :: false :: rf z false ++ true :: T2) blank)) R)
      (tcfg hdr2 (true :: rf z false) (false :: trp i true ++ true :: true :: sK f ++ v) (cons true (encU T2 blank)) R) := by
  cases f
  · exact cr_b_00_w i z T2 v R
  · exact cr_b_10_w i z T2 v R

theorem x_cd (f y : Bool) (i j z : Nat) (T2 v : List Bool) (R : Tape) :
    Reach (tcfg (hK f) (rf (2 * i) true) v (cons true (encU (true :: y :: rf j true ++ false :: rf z false ++ true :: T2) blank)) R)
      (tcfg (if y then hdr2 else hdr3) (rf j false ++ true :: rf z false) (false :: trp i true ++ sK f ++ v) (Jt T2) R) := by
  cases f <;> cases y
  · exact cr_cd_00_0_w i j z T2 v R
  · exact cr_cd_00_1_w i j z T2 v R
  · exact cr_cd_10_0_w i j z T2 v R
  · exact cr_cd_10_1_w i j z T2 v R

theorem x_b0_10 (z : Nat) (T2 v : List Bool) (hv : true ∈ v) (R : Tape) :
    Reach (tcfg hdr2 [] v (cons true (encU (false :: false :: rf z false ++ true :: T2) blank)) R)
      (tcfg hdr2 (true :: rf z false) (true :: true :: true :: dec v) (cons true (encU T2 blank)) R) := by
  obtain ⟨m, v', rfl, hd⟩ := split_dec v hv
  rw [hd]
  rcases m with _ | m
  · exact cr_b0_10_odd_w z T2 v' R
  · exact cr_b0_10_even_w m z T2 v' R

theorem length_trp (i : Nat) (b : Bool) : (trp i b).length = 3 * i := by simp [trp]

theorem val_pre (a : List Bool) (v : List Bool) : val (a ++ v) = val a + 2 ^ a.length * val v := val_append a v

theorem compose_val (V V' V1 V'' k M' C' P Q C1 : Nat) (h1 : V1 + k = V) (h2 : V' = C1 + P * V1)
    (h3 : V'' + M' = Q * V' + C') : V'' + (M' + Q * (P * k)) = P * Q * V + (Q * C1 + C') := by
  subst h1 h2
  have e1 : Q * (C1 + P * V1) = Q * C1 + P * Q * V1 := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm Q P]
  have e2 : P * Q * (V1 + k) = P * Q * V1 + Q * (P * k) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm Q P]
  omega

theorem fin_val (V V1 k p C1 : Nat) (P : Nat) (h1 : V1 + k = V) : C1 + P * V1 + P * k = P * V + C1 := by
  subst h1
  rw [Nat.mul_add]
  omega

theorem pow_mono_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h

theorem grow (V V1 k W P C1 : Nat) (h1 : V1 + k = V) (hk : k + 1 ≤ W) (hb : 8 * W ≤ V) (hP : 8 ≤ P) :
    2 * V ≤ C1 + P * V1 := by
  have : 8 * V1 ≤ P * V1 := Nat.mul_le_mul_right V1 hP
  omega

theorem eight_le (a : Nat) : 8 ≤ 2 ^ (a + 3) := by
  have := pow_mono_le (show 3 ≤ a + 3 by omega)
  simpa using this

/-- The walk consumes at least two digits of the top part. -/
theorem rd_len : ∀ (n : Nat) (f : Bool) (A T : List Bool) (r : RdRes), rd n f A T = some r → r.T.length + 2 ≤ T.length := by
  intro n
  induction n with
  | zero => intro f A T r h; simp [rd] at h
  | succ n ih =>
    intro f A T r hr
    simp only [rd] at hr
    split at hr
    · split at hr
      · rename_i x T1
        cases hp : pj T1 with
        | none => simp [hp] at hr
        | some p =>
          obtain ⟨j, z, T2⟩ := p
          simp only [hp, Option.map_some, Option.some.injEq] at hr
          subst hr
          rw [pj_spec T1 j z T2 hp]
          simp [RdRes.fin]; omega
      · simp at hr
    · split at hr
      · rename_i T2
        cases h2 : rd n true [] T2 with
        | none => simp [h2] at hr
        | some r' =>
          simp only [h2, Option.map_some, Option.some.injEq] at hr
          subst hr
          have := ih _ _ _ _ h2
          simp [RdRes.after]; omega
      · rename_i T1
        split at hr
        · rename_i z T2 hp
          rw [pz_spec T1 z T2 hp]
          split at hr
          · cases f
            all_goals
              cases h2 : rd n true (true :: rf z false) T2 with
              | none => simp [h2] at hr
              | some r' =>
                simp only [h2, Option.map_some, Option.some.injEq, Bool.false_eq_true, ite_false, ite_true] at hr
                subst hr
                have := ih _ _ _ _ h2
                simp [RdRes.after]; omega
          · cases h2 : rd n true (true :: rf z false) T2 with
            | none => simp [h2] at hr
            | some r' =>
              simp only [h2, Option.map_some, Option.some.injEq] at hr
              subst hr
              have := ih _ _ _ _ h2
              simp [RdRes.after]; omega
        · simp at hr
      · rename_i y T1
        cases hp : pj T1 with
        | none => simp [hp] at hr
        | some p =>
          obtain ⟨j, z, T2⟩ := p
          simp only [hp, Option.map_some, Option.some.injEq] at hr
          subst hr
          rw [pj_spec T1 j z T2 hp]
          simp [RdRes.fin]; omega
      · simp at hr

/-- The end of the walk: a header, and the junction configuration fits in the old top part. -/
theorem rd_shape : ∀ (n : Nat) (f : Bool) (A T : List Bool) (r : RdRes), rd n f A T = some r →
    r.A.length + r.T.length + 2 ≤ T.length ∧ IsHdr r.H := by
  intro n
  induction n with
  | zero => intro f A T r h; simp [rd] at h
  | succ n ih =>
    intro f A T r hr
    simp only [rd] at hr
    split at hr
    · split at hr
      · rename_i x T1
        cases hp : pj T1 with
        | none => simp [hp] at hr
        | some p =>
          obtain ⟨j, z, T2⟩ := p
          simp only [hp, Option.map_some, Option.some.injEq] at hr
          subst hr
          rw [pj_spec T1 j z T2 hp]
          refine ⟨by simp [RdRes.fin]; omega, ?_⟩
          simp only [RdRes.fin]
          split <;> simp [IsHdr]
      · simp at hr
    · split at hr
      · rename_i T2
        cases h2 : rd n true [] T2 with
        | none => simp [h2] at hr
        | some r' =>
          simp only [h2, Option.map_some, Option.some.injEq] at hr
          subst hr
          have := ih _ _ _ _ h2
          exact ⟨by simp [RdRes.after]; omega, by simpa [RdRes.after] using this.2⟩
      · rename_i T1
        split at hr
        · rename_i z T2 hp
          rw [pz_spec T1 z T2 hp]
          split at hr
          · cases f
            all_goals
              cases h2 : rd n true (true :: rf z false) T2 with
              | none => simp [h2] at hr
              | some r' =>
                simp only [h2, Option.map_some, Option.some.injEq, Bool.false_eq_true, ite_false, ite_true] at hr
                subst hr
                have := ih _ _ _ _ h2
                exact ⟨by simp [RdRes.after]; omega, by simpa [RdRes.after] using this.2⟩
          · cases h2 : rd n true (true :: rf z false) T2 with
            | none => simp [h2] at hr
            | some r' =>
              simp only [h2, Option.map_some, Option.some.injEq] at hr
              subst hr
              have := ih _ _ _ _ h2
              exact ⟨by simp [RdRes.after]; omega, by simpa [RdRes.after] using this.2⟩
        · simp at hr
      · rename_i y T1
        cases hp : pj T1 with
        | none => simp [hp] at hr
        | some p =>
          obtain ⟨j, z, T2⟩ := p
          simp only [hp, Option.map_some, Option.some.injEq] at hr
          subst hr
          rw [pj_spec T1 j z T2 hp]
          refine ⟨by simp [RdRes.fin]; omega, ?_⟩
          simp only [RdRes.fin]
          split <;> simp [IsHdr]
      · simp at hr

/-- **The reading.** From a K1-configuration with `v` large enough, the machine follows the walk `rd` to the junction
`10` configuration it names, and the down-counter changes as `rd` says. -/
theorem rd_reach : ∀ (n : Nat) (f : Bool) (A T v : List Bool) (R : Tape) (r : RdRes),
    rd n f A T = some r → 2 ^ (A.length + (T.length - r.T.length) + 1) ≤ val v →
    ∃ v', Reach (tcfg (hK f) A v (cons true (encU T blank)) R) (tcfg r.H r.A v' (Jt r.T) R) ∧
      v'.length = v.length + r.P ∧ val v' + r.M = 2 ^ r.P * val v + r.C ∧ 2 * val v ≤ val v' := by
  intro n
  induction n with
  | zero => intro f A T v R r h; simp [rd] at h
  | succ n ih =>
    intro f A T v R r hr hv
    have hrl := rd_len _ _ _ _ _ hr
    have hA := val_lt A
    have hwT : 2 ^ A.length ≤ 2 ^ (A.length + (T.length - r.T.length)) := pow_mono_le (by omega)
    have hwT1 : 2 ^ (A.length + (T.length - r.T.length) + 1) = 2 * 2 ^ (A.length + (T.length - r.T.length)) := by
      rw [Nat.pow_succ]; omega
    obtain ⟨u', v1, s, hs, hl1, hl2, hu1, hv1⟩ := phase (hK f) (hK_hdr f) A v (cons true (encU T blank)) R
      (2 ^ A.length - 1 - val A) (by omega) (by omega)
    have hu' : u' = rf A.length true := ones_of_val u' A.length hl1 (by omega)
    subst hu'
    have e0 : Reach (tcfg (hK f) A v (cons true (encU T blank)) R)
        (tcfg (hK f) (rf A.length true) v1 (cons true (encU T blank)) R) := ⟨s, hs⟩
    have hv1' : 2 ^ (A.length + (T.length - r.T.length)) ≤ val v1 := by omega
    simp only [rd] at hr
    have h8 : 8 * 2 ^ A.length ≤ val v := by
      have := pow_mono_le (show A.length + 3 ≤ A.length + (T.length - r.T.length) + 1 by omega)
      rw [Nat.pow_add 2 A.length 3] at this
      omega
    have hk1 : 2 ^ A.length - 1 - val A + 1 ≤ 2 ^ A.length := by have := Nat.two_pow_pos A.length; omega
    generalize hk : 2 ^ A.length - 1 - val A = k at hv1 hr hk1
    split at hr
    · -- odd width
      rename_i hodd
      obtain ⟨i, hi⟩ : ∃ i, A.length = 2 * i + 1 := ⟨A.length / 2, by omega⟩
      have hi2 : A.length / 2 = i := by omega
      rw [hi2] at hr
      split at hr
      · rename_i x T1
        cases hp : pj T1 with
        | none => simp [hp] at hr
        | some p =>
          obtain ⟨j, z, T2⟩ := p
          simp only [hp, Option.map_some, Option.some.injEq] at hr
          subst hr
          try simp only [RdRes.after] at hv1'
          have hT1 := pj_spec T1 j z T2 hp
          subst hT1
          have hlen : (x :: trp i true ++ sK f).length = 3 * i + 4 := by cases f <;> simp [sK, length_trp] <;> omega
          simp only [RdRes.fin]
          refine ⟨x :: trp i true ++ sK f ++ v1, e0.trans ?_, ?_, ?_, ?_⟩
          · rw [hi]; exact x_odd f x i j z T2 v1 R
          · simp only [List.length_append, hlen, hl2]; omega
          · rw [val_append, hlen]
            exact fin_val _ _ _ 0 _ _ hv1
          · rw [val_append, hlen]
            exact grow _ _ _ _ _ _ hv1 hk1 h8 (eight_le (3 * i + 1))
      · simp at hr
    · -- even width
      rename_i hev
      obtain ⟨i, hi⟩ : ∃ i, A.length = 2 * i := ⟨A.length / 2, by omega⟩
      have hi2 : A.length / 2 = i := by omega
      rw [hi2] at hr
      split at hr
      · -- 0 1 T2: the K1-configuration with A = []
        rename_i T2
        cases h2 : rd n true [] T2 with
        | none => simp [h2] at hr
        | some r' =>
          simp only [h2, Option.map_some, Option.some.injEq] at hr
          subst hr
          try simp only [RdRes.after] at hv1'
          have hlen : (trp i true ++ sK f).length = 3 * i + 3 := by cases f <;> simp [sK, length_trp]
          have ec : Reach (tcfg (hK f) (rf A.length true) v1 (cons true (encU (false :: true :: T2) blank)) R)
              (tcfg hdr2 [] ((trp i true ++ sK f) ++ v1) (cons true (encU T2 blank)) R) := by
            rw [hi]; exact x_a f i T2 v1 R
          have hvv : val ((trp i true ++ sK f) ++ v1) = val (trp i true ++ sK f) + 2 ^ (3 * i + 3) * val v1 := by
            rw [val_append, hlen]
          have hl' := rd_len _ _ _ _ _ h2
          have hbig : 2 ^ (([] : List Bool).length + (T2.length - r'.T.length) + 1) ≤ val ((trp i true ++ sK f) ++ v1) := by
            have : 2 ^ (([] : List Bool).length + (T2.length - r'.T.length) + 1) ≤
                2 ^ (A.length + ((false :: true :: T2).length - r'.T.length)) :=
              pow_mono_le (by simp; omega)
            have : val v1 ≤ 2 ^ (3 * i + 3) * val v1 := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
            omega
          obtain ⟨v'', e2, hl'', hv'', hg''⟩ := ih true [] T2 _ R r' h2 hbig
          refine ⟨v'', e0.trans (ec.trans e2), ?_, ?_, ?_⟩
          · simp only [RdRes.after, hl'', List.length_append, hlen, hl2]; omega
          · simp only [RdRes.after]
            rw [Nat.pow_add 2 (3 * i + 3) r'.P]
            exact compose_val _ _ _ _ _ _ _ _ _ _ hv1 hvv hv''
          · have := grow _ _ _ _ _ (val (trp i true ++ sK f)) hv1 hk1 h8 (eight_le (3 * i))
            omega
      · -- 0 0 0^z 1 T2: the K1-configuration with A = 1 0^z
        rename_i T1
        split at hr
        · rename_i z T2 hp
          have hT1 := pz_spec T1 z T2 hp
          subst hT1
          split at hr
          · -- width 0
            rename_i h0
            have hA0 : A = [] := List.length_eq_zero_iff.mp h0
            subst hA0
            have hk0 : k = 0 := by simp [val] at hk; omega
            subst hk0
            cases f
            · -- flags 00: 100 ++ v
              cases h2 : rd n true (true :: rf z false) T2 with
              | none => simp [h2] at hr
              | some r' =>
                simp only [h2, Option.map_some, Option.some.injEq, Bool.false_eq_true, ite_false] at hr
                subst hr
                try simp only [RdRes.after] at hv1'
                have ec : Reach (tcfg (hK false) (rf ([] : List Bool).length true) v1
                    (cons true (encU (false :: false :: (rf z false ++ true :: T2)) blank)) R)
                    (tcfg hdr2 (true :: rf z false) ([true, false, false] ++ v1) (cons true (encU T2 blank)) R) := by
                  exact cr_b0_00_w z T2 v1 R
                have hvv : val ([true, false, false] ++ v1) = 1 + 2 ^ 3 * val v1 := by
                  rw [val_append]; simp [val]
                have hb1 : 2 ^ ((true :: rf z false).length + (T2.length - r'.T.length) + 1) ≤ val v1 :=
                  Nat.le_trans (pow_mono_le (by have := rd_len _ _ _ _ _ h2; simp [RdRes.after]; omega)) hv1'
                have hbig : 2 ^ ((true :: rf z false).length + (T2.length - r'.T.length) + 1) ≤ val ([true, false, false] ++ v1) := by
                  omega
                obtain ⟨v'', e2, hl'', hv'', hg''⟩ := ih true _ T2 _ R r' h2 hbig
                refine ⟨v'', e0.trans (ec.trans e2), ?_, ?_, ?_⟩
                · simp only [RdRes.after, hl'', List.length_append, hl2]; simp; omega
                · simp only [RdRes.after]
                  rw [Nat.pow_add 2 3 r'.P]
                  have := compose_val _ _ _ _ 0 _ _ _ _ _ (by simpa using hv1) hvv hv''
                  simpa using this
                · omega
            · -- flags 10: 111 ++ dec v
              cases h2 : rd n true (true :: rf z false) T2 with
              | none => simp [h2] at hr
              | some r' =>
                simp only [h2, Option.map_some, Option.some.injEq, ite_true] at hr
                subst hr
                try simp only [RdRes.after] at hv1'
                have hpos : true ∈ v1 := mem_true_of_pos _ (by simp at hv1'; omega)
                have hd := val_dec v1 hpos
                have ec : Reach (tcfg (hK true) (rf ([] : List Bool).length true) v1
                    (cons true (encU (false :: false :: (rf z false ++ true :: T2)) blank)) R)
                    (tcfg hdr2 (true :: rf z false) ([true, true, true] ++ dec v1) (cons true (encU T2 blank)) R) := by
                  exact x_b0_10 z T2 v1 hpos R
                have hvv : val ([true, true, true] ++ dec v1) = 7 + 2 ^ 3 * val (dec v1) := by
                  rw [val_append]; simp [val]
                have hb1 : 2 ^ ((true :: rf z false).length + (T2.length - r'.T.length) + 1) ≤ val v1 :=
                  Nat.le_trans (pow_mono_le (by have := rd_len _ _ _ _ _ h2; simp [RdRes.after]; omega)) hv1'
                have hbig : 2 ^ ((true :: rf z false).length + (T2.length - r'.T.length) + 1) ≤ val ([true, true, true] ++ dec v1) := by
                  omega
                obtain ⟨v'', e2, hl'', hv'', hg''⟩ := ih true _ T2 _ R r' h2 hbig
                refine ⟨v'', e0.trans (ec.trans e2), ?_, ?_, ?_⟩
                · simp only [RdRes.after, hl'', List.length_append, length_dec, hl2]; simp; omega
                · simp only [RdRes.after]
                  rw [Nat.pow_add 2 3 r'.P]
                  have := compose_val _ _ _ _ 1 _ _ _ _ _ (show val (dec v1) + 1 = val v by omega) hvv hv''
                  simpa using this
                · omega
          · -- width 2i, i ≥ 1
            rename_i h0
            obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            cases h2 : rd n true (true :: rf z false) T2 with
            | none => simp [h2] at hr
            | some r' =>
              simp only [h2, Option.map_some, Option.some.injEq] at hr
              subst hr
              try simp only [RdRes.after] at hv1'
              have hlen : (false :: trp i' true ++ true :: true :: sK f).length = 3 * (i' + 1) + 3 := by
                cases f <;> simp [sK, length_trp] <;> omega
              have ec : Reach (tcfg (hK f) (rf A.length true) v1
                  (cons true (encU (false :: false :: (rf z false ++ true :: T2)) blank)) R)
                  (tcfg hdr2 (true :: rf z false) ((false :: trp i' true ++ true :: true :: sK f) ++ v1)
                    (cons true (encU T2 blank)) R) := by
                rw [hi, show 2 * (i' + 1) = 2 * i' + 2 by omega]; exact x_b f i' z T2 v1 R
              have hvv : val ((false :: trp i' true ++ true :: true :: sK f) ++ v1) =
                  val (false :: trp i' true ++ true :: true :: sK f) + 2 ^ (3 * (i' + 1) + 3) * val v1 := by
                rw [val_append, hlen]
              have hbig : 2 ^ ((true :: rf z false).length + (T2.length - r'.T.length) + 1) ≤
                  val ((false :: trp i' true ++ true :: true :: sK f) ++ v1) := by
                have : val v1 ≤ 2 ^ (3 * (i' + 1) + 3) * val v1 := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
                have hb1 : 2 ^ ((true :: rf z false).length + (T2.length - r'.T.length) + 1) ≤ val v1 :=
                  Nat.le_trans (pow_mono_le (by have := rd_len _ _ _ _ _ h2; simp [RdRes.after]; omega)) hv1'
                omega
              obtain ⟨v'', e2, hl'', hv'', hg''⟩ := ih true _ T2 _ R r' h2 hbig
              refine ⟨v'', e0.trans (ec.trans e2), ?_, ?_, ?_⟩
              · simp only [RdRes.after, hl'', List.length_append, hlen, hl2]; omega
              · simp only [RdRes.after, show i' + 1 - 1 = i' by omega]
                rw [Nat.pow_add 2 (3 * (i' + 1) + 3) r'.P]
                exact compose_val _ _ _ _ _ _ _ _ _ _ hv1 hvv hv''
              · have := grow _ _ _ _ _ (val (false :: trp i' true ++ true :: true :: sK f)) hv1 hk1 h8
                  (eight_le (3 * (i' + 1)))
                omega
        · simp at hr
      · -- 1 y 1^j 0 0^z 1 T2: the junction 10
        rename_i y T1
        cases hp : pj T1 with
        | none => simp [hp] at hr
        | some p =>
          obtain ⟨j, z, T2⟩ := p
          simp only [hp, Option.map_some, Option.some.injEq] at hr
          subst hr
          try simp only [RdRes.after] at hv1'
          have hT1 := pj_spec T1 j z T2 hp
          subst hT1
          have hlen : (false :: trp i true ++ sK f).length = 3 * i + 4 := by cases f <;> simp [sK, length_trp] <;> omega
          simp only [RdRes.fin]
          refine ⟨false :: trp i true ++ sK f ++ v1, e0.trans ?_, ?_, ?_, ?_⟩
          · rw [hi]; exact x_cd f y i j z T2 v1 R
          · simp only [List.length_append, hlen, hl2]; omega
          · rw [val_append, hlen]
            exact fin_val _ _ _ 0 _ _ hv1
          · rw [val_append, hlen]
            exact grow _ _ _ _ _ _ hv1 hk1 h8 (eight_le (3 * i + 1))
      · simp at hr

end H14216
