import Overflow

/-!
# The overflow map, and exactly when the machine halts

`PS M Y C` is the head between a bit string of `M` bits with value `Y` and a counter with value `C`.  Every count adds 2
to `Y` and 1 to `C`, so `H = C + 2^(M-1) - Y / 2` does not change until the string overflows, and it is then the
counter's value.  `phase M Y C` computes the next such configuration behind the overflow, from `H` alone:

* `Js` is a state in which the head stands one (`k = true`) or two cells into the counter `H`;
* `tok` reads the lowest digits `0^z 1` of `H` (and one more digit when `k = false`) and moves them into the string;
* `run` repeats this until the head is in step with the counter again.

`phase_reach`: the machine follows `phase`.  `good_phase`: it can always go on, except when `Y = 2 C + 1`; then
(`halts_of_eq`) the machine halts.  So:

> **`halts_iff`: the machine halts from blank tape if and only if the orbit of `phase` from `(7, 103, 1)` meets
> `Y = 2 C + 1`.**
-/

namespace H132322

open TM

/-- The head between the string `bitsOf M Y` and the counter `C`. -/
def PS (M Y C : Nat) : Cfg St := ⟨enc (false :: bitsOf M Y) L0, cN C, .E⟩

/-- Out of step with the counter by one cell (`k`) or two. -/
structure Js where
  k : Bool
  w : Nat
  v : Nat
  H : Nat

def jT (k : Bool) (H : Nat) : Tape := if k then jK H else cons false (jK H)

def Js.cfg (s : Js) : Cfg St := X s.w s.v (jT s.k s.H)

inductive Out where
  | done (M Y C : Nat)
  | more (s : Js)

def Out.cfg : Out → Cfg St
  | .done M Y C => PS M Y C
  | .more s => s.cfg

/-- The number of trailing 0 digits (0 for 0). -/
def tz (H : Nat) : Nat := if H = 0 then 0 else if H % 2 = 1 then 0 else tz (H / 2) + 1
decreasing_by omega

theorem tz_spec (H : Nat) (h : H ≠ 0) : H = 2 ^ tz H * (2 * (H / 2 ^ (tz H + 1)) + 1) := by
  induction H using Nat.strongRecOn with
  | ind H ih =>
    rw [tz, ite_eq_right h]
    split
    · simp; omega
    · have := ih (H / 2) (by omega) (by omega)
      rw [pow_succ' (tz (H / 2) + 1), ← Nat.div_div_eq_div_mul, pow_succ' (tz (H / 2)), Nat.mul_assoc 2]
      rw [pow_succ'] at this
      omega

/-- The string after `l` digits were absorbed. -/
def absW (w l : Nat) : Nat := if l % 2 = 0 then w + 3 * (l / 2) + 1 else w + 3 * (l / 2) + 3
def absV (v l : Nat) : Nat :=
  if l % 2 = 0 then 2 ^ (3 * (l / 2)) * (1 + 2 * v) else 1 + 2 ^ (3 * (l / 2) + 2) * (1 + 2 * v)

/-- `l` ones, then `1`, then the counter `O`. -/
def nres (w v l O : Nat) : Out :=
  if O % 2 = 0 then
    if l % 2 = 0 then .done (absW w l + 1) (absV v l) (O / 2) else .more ⟨false, absW w l, absV v l, O / 2⟩
  else if l % 2 = 0 then .done (w + 3 * (l / 2) + 2) (2 ^ (3 * (l / 2)) - 1 + 2 ^ (3 * (l / 2) + 1) * v) (O / 2)
  else .more ⟨true, w + 3 * (l / 2) + 2, 2 ^ (3 * (l / 2) + 1) * (1 + 2 * v), 2 * (O / 2 + 1)⟩

/-- Read `0^z 1` from the counter. -/
def tok (s : Js) : Out :=
  let z := tz s.H
  let O := s.H / 2 ^ (z + 1)
  if s.k then .more ⟨decide (z % 2 = 1), absW s.w z, absV (s.v + 2 * (2 ^ z - 1)) z, O⟩
  else nres s.w (s.v + 6 * 2 ^ z - 2) (z + 1) O

def run : Nat → Js → Nat × Nat × Nat
  | 0, s => (s.w + 1, s.v, 0)
  | n + 1, s =>
    if s.H = 0 then (s.w + 1, s.v, 0)
    else match tok s with
      | .done M Y C => (M, Y, C)
      | .more s' => run n s'

def finish : Out → Nat × Nat × Nat
  | .done M Y C => (M, Y, C)
  | .more s => run s.H s

/-- One overflow, from one configuration `PS` to the next; `none` when `Y = 2 C + 1`. -/
def phase : Nat × Nat × Nat → Option (Nat × Nat × Nat)
  | (M, Y, C) =>
    if Y = 2 * C + 1 then none
    else if Y = 2 * C then some (finish (nres M (2 ^ (M + 1) - 2) M 1))
    else
      let H := C + 2 ^ (M - 1) - Y / 2
      some (finish (.more (if Y % 2 = 1 then ⟨true, M - 1, 0, 2 * H⟩ else ⟨false, M, 1, H⟩)))

/-! ## The machine follows the map -/

theorem absorb_reach (w v l : Nat) (R : Tape) :
    Reach (X w v (ctr (List.replicate l true) (cons true (cons false (cons false R)))))
      (X (absW w l) (absV v l) (if l % 2 = 0 then cons false R else R)) := by
  unfold absW absV
  split
  · obtain ⟨n, rfl⟩ : ∃ n, l = 2 * n := ⟨l / 2, by omega⟩
    rw [show 2 * n / 2 = n by omega]
    have e : bitsOf (w + 3 * n + 1 + 1) (2 ^ (3 * n) * (1 + 2 * v))
        = List.replicate (3 * n) false ++ true :: bitsOf (w + 1) v := by
      rw [show w + 3 * n + 1 + 1 = 3 * n + (w + 1 + 1) by omega,
        show 2 ^ (3 * n) * (1 + 2 * v) = 0 + 2 ^ (3 * n) * ((if true then 1 else 0) + 2 * v) by simp,
        bitsOf_append _ _ _ _ (pow_pos' _), bitsOf_zero, bitsOf_cons]
    unfold X; rw [e]
    exact absorb_even n _ L0 _
  · obtain ⟨n, rfl⟩ : ∃ n, l = 2 * n + 1 := ⟨l / 2, by omega⟩
    rw [show (2 * n + 1) / 2 = n by omega]
    have e : bitsOf (w + 3 * n + 3 + 1) (1 + 2 ^ (3 * n + 2) * (1 + 2 * v))
        = true :: List.replicate (3 * n + 1) false ++ true :: bitsOf (w + 1) v := by
      rw [show w + 3 * n + 3 + 1 = (3 * n + 2) + (w + 1 + 1) by omega,
        show 1 + 2 ^ (3 * n + 2) * (1 + 2 * v)
          = ((if true then 1 else 0) + 2 * 0) + 2 ^ (3 * n + 2) * ((if true then 1 else 0) + 2 * v) by simp,
        bitsOf_append _ _ _ _ (by have := pow_pos' (3 * n + 1); rw [pow_succ']; simp; omega),
        bitsOf_cons, bitsOf_cons, bitsOf_zero]
    unfold X; rw [e]
    exact absorb_odd n _ L0 _

theorem cN_finite (H : Nat) : ∃ ds, false ∈ ds ∧ cN H = ctr ds blank ∧ cN (H + 1) = ctr (inc ds) blank := by
  have h : H + 1 < 2 ^ (H + 1) := Nat.lt_two_pow_self
  refine ⟨bitsOf (H + 1) H, false_mem_bitsOf _ _ h, ?_, ?_⟩
  · rw [← cN_zero, ctr_cN _ _ _ (by omega)]; simp
  · rw [bitsOf_inc _ _ h, ← cN_zero, ctr_cN _ _ _ h]; simp

theorem nres_reach (w v l O : Nat) :
    Reach (X w v (ctr (List.replicate l true) (cons true (jK O)))) (nres w v l O).cfg := by
  have hO := Nat.div_add_mod O 2
  unfold nres
  split
  · rename_i h0
    have e : jK O = cons false (cons false (cons false (jK (O / 2)))) := by
      rw [← cN_eq, ← jK_even]; congr 1; omega
    rw [e]
    have h := absorb_reach w v l (cons false (jK (O / 2)))
    split
    · rename_i hl
      rw [ite_eq_left hl] at h
      show Reach _ (PS _ _ _)
      unfold PS; rw [cN_eq (O / 2)]; exact h
    · rename_i hl
      rw [ite_eq_right hl] at h; exact h
  · have e : jK O = cons true (cN (O / 2)) := by rw [← jK_odd]; congr 1; omega
    rw [e]
    split
    · obtain ⟨n, rfl⟩ : ∃ n, l = 2 * n := ⟨l / 2, by omega⟩
      rw [show 2 * n / 2 = n by omega]
      have hp := pow_pos' (3 * n)
      have e : bitsOf (w + 3 * n + 2) (2 ^ (3 * n) - 1 + 2 ^ (3 * n + 1) * v)
          = List.replicate (3 * n) true ++ false :: bitsOf (w + 1) v := by
        rw [show w + 3 * n + 2 = 3 * n + (w + 1 + 1) by omega,
          show 2 ^ (3 * n) - 1 + 2 ^ (3 * n + 1) * v
            = (2 ^ (3 * n) - 1) + 2 ^ (3 * n) * ((if false then 1 else 0) + 2 * v) by
              simp [Nat.pow_succ, Nat.mul_assoc],
          bitsOf_append _ _ _ _ (by omega), bitsOf_full, bitsOf_cons]
      show Reach _ (PS _ _ _)
      unfold PS X; rw [e]
      exact cross_even n _ L0 _
    · obtain ⟨n, rfl⟩ : ∃ n, l = 2 * n + 1 := ⟨l / 2, by omega⟩
      rw [show (2 * n + 1) / 2 = n by omega]
      have e : bitsOf (w + 3 * n + 2 + 1) (2 ^ (3 * n + 1) * (1 + 2 * v))
          = List.replicate (3 * n + 1) false ++ true :: bitsOf (w + 1) v := by
        rw [show w + 3 * n + 2 + 1 = 3 * n + 1 + (w + 1 + 1) by omega,
          show 2 ^ (3 * n + 1) * (1 + 2 * v) = 0 + 2 ^ (3 * n + 1) * ((if true then 1 else 0) + 2 * v) by simp,
          bitsOf_append _ _ _ _ (pow_pos' _), bitsOf_zero, bitsOf_cons]
      obtain ⟨ds, hd, e1, e2⟩ := cN_finite (O / 2)
      show Reach _ (X _ _ (jK _))
      rw [jK_even, e1, e2]
      unfold X; rw [e]
      exact cross_odd n _ ds hd L0 _

/-- What a token needs: room in the string for the counts it makes. -/
def Fits (s : Js) : Prop :=
  if s.k then s.v + 2 * (2 ^ tz s.H - 1) < 2 ^ (s.w + 1) else s.v + 6 * 2 ^ tz s.H - 2 < 2 ^ (s.w + 1)

theorem tok_reach (s : Js) (h0 : s.H ≠ 0) (hf : Fits s) : Reach s.cfg (tok s).cfg := by
  obtain ⟨k, w, v, H⟩ := s
  unfold Fits at hf
  unfold tok Js.cfg jT
  simp only at h0 hf ⊢
  have hz := tz_spec H h0
  generalize tz H = z at hz hf ⊢
  generalize H / 2 ^ (z + 1) = O at hz ⊢
  subst hz
  have hp := pow_pos' z
  cases k with
  | true =>
    simp only [↓reduceIte] at hf ⊢
    rw [jK_zeros, jK_odd]
    refine Reach.trans' (zeros w v z _ hf) ?_
    rw [cN_eq]
    have h := absorb_reach w (v + 2 * (2 ^ z - 1)) z (jK O)
    show Reach _ (X _ _ (jT _ _))
    unfold jT
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
    · simp only [hz] at h ⊢; exact h
    · simp only [hz] at h ⊢; exact h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hf ⊢
    rw [jJ_zeros, jK_odd]
    refine Reach.trans' (zeros w v z _ (by omega)) ?_
    rw [cN_eq]
    refine Reach.trans' (carry1 z w _ (by omega) _) ?_
    have hps := pow_succ' z
    refine Reach.trans' (zeros w _ (z + 1) _ (by omega)) ?_
    rw [show v + 2 * (2 ^ z - 1) + 2 + 2 * (2 ^ (z + 1) - 1) = v + 6 * 2 ^ z - 2 by omega]
    exact nres_reach _ _ _ _

/-! ## There is always room -/

/-- The room a state needs to go on to the end of the overflow. -/
def Room (s : Js) : Prop := s.v + 6 * s.H + 1 ≤ 2 ^ (s.w + 1)

/-- After a token: enough room, a longer string, a smaller counter. -/
def OutOk (w H : Nat) : Out → Prop
  | .done M Y C => w + 2 ≤ M ∧ Y < 2 ^ M ∧ C < 2 ^ (M - 1)
  | .more s => w + 1 ≤ s.w ∧ s.H < H ∧ Room s

theorem OutOk.mono {w w' H : Nat} {o : Out} (h : OutOk w H o) (hw : w' ≤ w) : OutOk w' H o := by
  cases o with
  | done M Y C => exact ⟨by have := h.1; omega, h.2⟩
  | more s => exact ⟨by have := h.1; omega, h.2⟩

theorem fits_of_room {s : Js} (h0 : s.H ≠ 0) (h : Room s) : Fits s := by
  unfold Room at h; unfold Fits
  have hz := tz_spec s.H h0
  have : 2 ^ tz s.H ≤ s.H := by
    conv => rhs; rw [hz]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hp := pow_pos' (tz s.H)
  split <;> omega

/-- Absorbing `l` digits multiplies the free room by `A >= 1` (`A >= 4` for `l >= 1`). -/
theorem abs_room (w v l x : Nat) (h : 2 * v + 3 + x ≤ 2 ^ (w + 2) ∨ (1 ≤ l ∧ 4 * (2 * v + 1) + x + 2 ≤ 4 * 2 ^ (w + 2))) :
    absV v l + x + 1 ≤ 2 ^ (absW w l + 1) ∧ w + 1 ≤ absW w l := by
  have key : ∀ A : Nat, 1 ≤ A → (1 ≤ l → 4 ≤ A) → A * (1 + 2 * v) + x + 2 ≤ A * 2 ^ (w + 2) := by
    intro A hA hA4
    have hmul : ∀ d : Nat, 2 ^ (w + 2) = 1 + 2 * v + d → A * 2 ^ (w + 2) = A * (1 + 2 * v) + A * d := by
      intro d hd; rw [hd, Nat.mul_add]
    rcases h with h | ⟨hl, h⟩
    · have e := hmul (2 ^ (w + 2) - (1 + 2 * v)) (by omega)
      have := Nat.le_mul_of_pos_left (2 ^ (w + 2) - (1 + 2 * v)) hA
      omega
    · have e := hmul (2 ^ (w + 2) - (1 + 2 * v)) (by omega)
      have := Nat.mul_le_mul_right (2 ^ (w + 2) - (1 + 2 * v)) (hA4 hl)
      omega
  unfold absV absW
  split
  · refine ⟨?_, by omega⟩
    have h8 : 1 ≤ l → 4 ≤ 2 ^ (3 * (l / 2)) := fun hl =>
      Nat.le_trans (by decide : 4 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
    have := key _ (pow_pos' (3 * (l / 2))) h8
    rw [show w + 3 * (l / 2) + 1 + 1 = 3 * (l / 2) + (w + 2) by omega, Nat.pow_add _ (3 * (l / 2))]
    omega
  · refine ⟨?_, by omega⟩
    have h4 : 4 ≤ 2 ^ (3 * (l / 2) + 2) :=
      Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have := key _ (by omega) (fun _ => h4)
    rw [show w + 3 * (l / 2) + 3 + 1 = 3 * (l / 2) + 2 + (w + 2) by omega, Nat.pow_add _ (3 * (l / 2) + 2)]
    omega

/-- The second half of a J token has room if the first has. -/
theorem nres_ok (w v l O H : Nat) (hl : 1 ≤ l) (hv : v < 2 ^ (w + 1)) (hO : O < 2 ^ w)
    (h : 4 * (2 * v + 1) + 3 * O + 2 ≤ 4 * 2 ^ (w + 2))
    (h2 : O % 2 = 1 → l % 2 = 1 →
      2 * (2 * v + 1) + 6 * O + 7 ≤ 2 * 2 ^ (w + 2) ∨ (3 ≤ l ∧ 16 * (2 * v + 1) + 6 * O + 7 ≤ 16 * 2 ^ (w + 2)))
    (hH0 : O % 2 = 0 → O / 2 < H) (hH1 : O % 2 = 1 → O + 1 < H) : OutOk w H (nres w v l O) := by
  have hpw := pow_succ' w
  unfold nres
  split
  · rename_i h0
    have a := abs_room w v l (6 * (O / 2)) (Or.inr ⟨hl, by omega⟩)
    split
    · refine ⟨by omega, by omega, ?_⟩
      rw [Nat.add_sub_cancel]
      have := pow_succ' (absW w l)
      omega
    · exact ⟨a.2, hH0 h0, a.1⟩
  · rename_i h1
    split
    · refine ⟨by omega, ?_, ?_⟩
      · rw [show w + 3 * (l / 2) + 2 = (3 * (l / 2) + 1) + (w + 1) by omega, Nat.pow_add _ (3 * (l / 2) + 1)]
        have := Nat.mul_le_mul_left (2 ^ (3 * (l / 2) + 1)) (show v + 1 ≤ 2 ^ (w + 1) from hv)
        rw [Nat.mul_add, Nat.mul_one] at this
        have := pow_succ' (3 * (l / 2))
        have := pow_pos' (3 * (l / 2))
        omega
      · have : 2 ^ w ≤ 2 ^ (w + 3 * (l / 2) + 2 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    · refine ⟨by show w + 1 ≤ w + 3 * (l / 2) + 2; omega, by have := hH1 (by omega); show 2 * (O / 2 + 1) < H; omega, ?_⟩
      show 2 ^ (3 * (l / 2) + 1) * (1 + 2 * v) + 6 * (2 * (O / 2 + 1)) + 1 ≤ 2 ^ (w + 3 * (l / 2) + 2 + 1)
      rw [show w + 3 * (l / 2) + 2 + 1 = (3 * (l / 2) + 1) + (w + 2) by omega, Nat.pow_add _ (3 * (l / 2) + 1)]
      have e : ∀ A : Nat, A * 2 ^ (w + 2) = A * (1 + 2 * v) + A * (2 ^ (w + 2) - (1 + 2 * v)) := by
        intro A; rw [← Nat.mul_add]; congr 1; have := pow_succ' (w + 1); omega
      rw [e]
      rcases h2 (by omega) (by omega) with h | ⟨hl3, h⟩
      · have hA : 2 ≤ 2 ^ (3 * (l / 2) + 1) := by have := pow_succ' (3 * (l / 2)); have := pow_pos' (3 * (l / 2)); omega
        have := Nat.mul_le_mul_right (2 ^ (w + 2) - (1 + 2 * v)) hA
        omega
      · have hA : 16 ≤ 2 ^ (3 * (l / 2) + 1) :=
          Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) (by omega))
        have := Nat.mul_le_mul_right (2 ^ (w + 2) - (1 + 2 * v)) hA
        omega

theorem tok_ok (s : Js) (h0 : s.H ≠ 0) (hr : Room s) : OutOk s.w s.H (tok s) := by
  obtain ⟨k, w, v, H⟩ := s
  unfold Room at hr
  unfold tok
  simp only at h0 hr ⊢
  have hz := tz_spec H h0
  generalize tz H = z at hz ⊢
  generalize H / 2 ^ (z + 1) = O at hz ⊢
  have hp := pow_pos' z
  have hpw := pow_succ' w
  have hpw2 : 2 ^ (w + 2) = 2 * 2 ^ (w + 1) := pow_succ' (w + 1)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm] at hz
  have hm := Nat.le_mul_of_pos_left O hp
  generalize 2 ^ z * O = TO at hz hm
  generalize hT : 2 ^ z = T at *
  cases k with
  | true =>
    simp only [↓reduceIte]
    have a := abs_room w (v + 2 * (T - 1)) z (6 * O) (Or.inl (by omega))
    exact ⟨a.2, by show O < H; omega, a.1⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact nres_ok w _ (z + 1) O H (by omega) (by omega) (by omega) (by omega) (fun _ _ => Or.inl (by omega))
      (by omega) (by omega)

theorem zero_ok (s : Js) (h0 : s.H = 0) (hr : Room s) :
    Reach s.cfg (PS (s.w + 1) s.v 0) ∧ s.v < 2 ^ (s.w + 1) := by
  unfold Room at hr
  refine ⟨?_, by omega⟩
  have e : jT s.k s.H = cN 0 := by
    rw [h0]; unfold jT
    have e0 : jK 0 = blank := by unfold jK; rw [cN_zero]; exact cons_false_blank
    rw [e0, cons_false_blank, cN_zero]; simp
  unfold Js.cfg; rw [e]; exact Reach.refl' _

/-- The result `p` of an overflow that starts from `c` with a string of `w + 1` bits or more. -/
def EndOk (c : Cfg St) (w : Nat) (p : Nat × Nat × Nat) : Prop :=
  Reach c (PS p.1 p.2.1 p.2.2) ∧ w + 1 ≤ p.1 ∧ p.2.1 < 2 ^ p.1 ∧ p.2.2 < 2 ^ (p.1 - 1)

/-- `run` follows the machine to the end of the overflow. -/
theorem run_ok : ∀ (n : Nat) (s : Js), s.H ≤ n → Room s → EndOk s.cfg s.w (run n s)
  | 0, s, hn, hr => by
    have z := zero_ok s (by omega) hr
    exact ⟨z.1, Nat.le_refl _, z.2, pow_pos' _⟩
  | n + 1, s, hn, hr => by
    unfold run
    split
    · rename_i h0
      have z := zero_ok s h0 hr
      exact ⟨z.1, Nat.le_refl _, z.2, pow_pos' _⟩
    · rename_i h0
      have ho := tok_ok s h0 hr
      have hs := tok_reach s h0 (fits_of_room h0 hr)
      generalize tok s = o at ho hs
      cases o with
      | done M Y C => exact ⟨hs, by have := ho.1; show s.w + 1 ≤ M; omega, ho.2⟩
      | more s' =>
        have ih := run_ok n s' (by have := ho.2.1; omega) ho.2.2
        exact ⟨Reach.trans' hs ih.1, by have := ho.1; have := ih.2.1; show s.w + 1 ≤ (run n s').1; omega, ih.2.2⟩

theorem finish_ok {c : Cfg St} {w H : Nat} {o : Out} (h : Reach c o.cfg) (ho : OutOk w H o) :
    EndOk c (w + 1) (finish o) := by
  cases o with
  | done M Y C => exact ⟨h, ho⟩
  | more s =>
    have ih := run_ok s.H s (Nat.le_refl _) ho.2.2
    exact ⟨Reach.trans' h ih.1, by have := ho.1; have := ih.2.1; show w + 1 + 1 ≤ (run s.H s).1; omega, ih.2.2⟩

theorem first_ok {c : Cfg St} {s : Js} {w : Nat} (h : Reach c s.cfg) (h0 : s.H ≠ 0) (hf : Fits s)
    (ho : OutOk w s.H (tok s)) : EndOk c (w + 1) (finish (.more s)) := by
  have hs := Reach.trans' h (tok_reach s h0 hf)
  show EndOk c (w + 1) (run s.H s)
  obtain ⟨m, hm⟩ : ∃ m, s.H = m + 1 := ⟨s.H - 1, by omega⟩
  rw [hm] at ho ⊢
  unfold run
  rw [ite_eq_right h0]
  generalize tok s = o at ho hs
  cases o with
  | done M Y C => exact ⟨hs, ho⟩
  | more s' =>
    have ih := run_ok m s' (by have := ho.2.1; omega) ho.2.2
    exact ⟨Reach.trans' hs ih.1, by have := ho.1; have := ih.2.1; show w + 1 + 1 ≤ (run m s').1; omega, ih.2.2⟩

/-! ## One whole overflow -/

theorem PS_bits (M Y l C : Nat) (h : C < 2 ^ l) :
    PS M Y C = ⟨enc (false :: bitsOf M Y) L0, ctr (bitsOf l C) (cN 0), .E⟩ := by
  unfold PS; rw [ctr_cN _ _ _ h]; simp

/-- The counts up to the full string and the overflowing one.  Behind them the counter holds
`C + 2^(M-1) - Y / 2`. -/
theorem overflow_reach (M Y C : Nat) (hM : 1 ≤ M) (hY : Y < 2 ^ M) :
    Reach (PS M Y C) (Js.cfg (if Y % 2 = 1 then ⟨true, M - 1, 0, 2 * (C + 2 ^ (M - 1) - Y / 2)⟩
      else ⟨false, M, 1, C + 2 ^ (M - 1) - Y / 2⟩)) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hp := pow_succ' m
  generalize hH : C + 2 ^ m - Y / 2 = H
  have hb : H + 1 < 2 ^ (H + 1) := Nat.lt_two_pow_self
  have hH1 : 1 ≤ H := by omega
  obtain ⟨n, hn⟩ : ∃ n, n = 2 ^ m - 1 - Y / 2 := ⟨_, rfl⟩
  have hCn : C + n + 1 = H := by omega
  have hc := count_many m Y (H + 1) C L0 (cN 0) n (by omega) (by omega)
  rw [← PS_bits _ _ _ _ (by omega)] at hc
  refine Reach.trans' hc ?_
  have hf := false_mem_bitsOf (H + 1) (C + n) (by omega)
  have hi : ctr (inc (bitsOf (H + 1) (C + n))) (cN 0) = cN H := by
    rw [bitsOf_inc _ _ (by omega), hCn, ctr_cN _ _ _ (by omega)]; simp
  split
  · rename_i h1
    have e : Y + 2 * n = 2 ^ (m + 1) - 2 + (if true then 1 else 0) := by simp; omega
    rw [e, bitsOf_top]
    have h := overflow_true m _ hf (cN 0)
    rw [hi, ← bitsOf_zero, ← jK_even] at h
    exact h
  · have e : Y + 2 * n = 2 ^ (m + 1) - 2 + (if false then 1 else 0) := by simp; omega
    rw [e, bitsOf_top]
    have h := overflow_false m _ hf (cN 0) _ (by rw [hi, cN_eq])
    have e2 : bitsOf (m + 1 + 1) 1 = true :: List.replicate (m + 1) false := by
      rw [bitsOf_succ, show (1 : Nat) / 2 = 0 from rfl, bitsOf_zero]; rfl
    rw [← e2] at h
    exact h

theorem halts_of_reach {a b : Cfg St} (h : Reach a b) (hb : Halts trans b) : Halts trans a := by
  obtain ⟨t, h⟩ := h
  obtain ⟨n, c, h1, h2⟩ := hb
  exact ⟨t + n, c, TM.steps_seq trans h h1, h2⟩

theorem ctr_pow (m : Nat) (T : Tape) : ctr (List.replicate m false ++ [true]) T
    = cons false (ctr (List.replicate m false) (cons false (cons true T))) := by
  rw [ctr_zeros, rep_three, ctr_zeros_nil, ← rep_one_comm]; rfl

/-- **`Y = 2 C + 1`: the machine halts.**  The first 1 of the counter is so high that the string overflows a second time on
the way to it; the head then finds `0 1 1`. -/
theorem halts_of_eq (M C : Nat) (hM : 1 ≤ M) (hC : 2 * C + 1 < 2 ^ M) : Halts trans (PS M (2 * C + 1) C) := by
  have h := overflow_reach M (2 * C + 1) C hM hC
  rw [ite_eq_left (by omega), show C + 2 ^ (M - 1) - (2 * C + 1) / 2 = 2 ^ (M - 1) by have := pow_pos' (M - 1); omega] at h
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  have hp := pow_succ' m
  have hp0 := pow_pos' m
  have hp2 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := pow_succ' (m + 1)
  refine halts_of_reach h ?_
  show Halts trans (X m 0 (jK (2 * 2 ^ m)))
  rw [← hp, show 2 ^ (m + 1) = 2 ^ (m + 1) * (2 * 0 + 1) by omega, jK_zeros, jK_odd]
  generalize hT : cons true (cN 0) = T
  have h1 := count_many m 0 (m + 1) 0 L0 T (2 ^ m - 1) (by omega) (by omega)
  rw [bitsOf_zero (m + 1), Nat.zero_add, Nat.zero_add,
    show 2 * (2 ^ m - 1) = 2 ^ (m + 1) - 2 + (if false then 1 else 0) by simp; omega, bitsOf_top] at h1
  unfold X
  rw [bitsOf_zero]
  refine halts_of_reach h1 ?_
  have h2 := overflow_false m _ (false_mem_bitsOf (m + 1) (2 ^ m - 1) (by omega)) T
    (ctr (List.replicate m false) (cons false (cons true T)))
    (by rw [bitsOf_inc _ _ (by omega), show 2 ^ m - 1 + 1 = 2 ^ m by omega, bitsOf_pow]; exact ctr_pow m T)
  refine halts_of_reach h2 ?_
  have e2 : true :: List.replicate (m + 1) false = bitsOf (m + 1 + 1) 1 := by
    rw [bitsOf_succ, show (1 : Nat) / 2 = 0 from rfl, bitsOf_zero]; rfl
  rw [e2]
  refine halts_of_reach (zeros (m + 1) 1 m (cons false (cons true T)) (by omega)) ?_
  refine halts_of_reach (brun m _ _) ?_
  rw [← hT]
  exact halts_011 _ _

/-- **`Y = 2 C`**: here too the string overflows twice, and the head then finds `1 1`. -/
theorem even_reach (M C : Nat) (hM : 1 ≤ M) (hC : 2 * C < 2 ^ M) :
    Reach (PS M (2 * C) C) (nres M (2 ^ (M + 1) - 2) M 1).cfg := by
  have h := overflow_reach M (2 * C) C hM hC
  rw [ite_eq_right (by omega), show C + 2 ^ (M - 1) - 2 * C / 2 = 2 ^ (M - 1) by have := pow_pos' (M - 1); omega] at h
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  have hp := pow_succ' m
  have hp0 := pow_pos' m
  have hp2 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := pow_succ' (m + 1)
  refine Reach.trans' h ?_
  show Reach (X (m + 1) 1 (cons false (jK (2 ^ m)))) _
  have e0 : jK 0 = blank := by unfold jK; rw [cN_zero]; exact cons_false_blank
  rw [show 2 ^ m = 2 ^ m * (2 * 0 + 1) by omega, jJ_zeros, jK_odd, cN_eq, e0]
  refine Reach.trans' (zeros (m + 1) 1 m _ (by omega)) ?_
  refine Reach.trans' (carry1 m (m + 1) _ (by omega) blank) ?_
  have h1 := count_many (m + 1) (1 + 2 * (2 ^ m - 1) + 2) (m + 1) 0 L0 (cons true blank) (2 ^ m - 1) (by omega) (by omega)
  rw [bitsOf_zero (m + 1), Nat.zero_add,
    show 1 + 2 * (2 ^ m - 1) + 2 + 2 * (2 ^ m - 1) = 2 ^ (m + 1 + 1) - 2 + (if true then 1 else 0) by simp; omega,
    bitsOf_top] at h1
  refine Reach.trans' h1 ?_
  have h2 := overflow_true (m + 1) _ (false_mem_bitsOf (m + 1) (2 ^ m - 1) (by omega)) (cons true blank)
  rw [bitsOf_inc _ _ (by omega), show 2 ^ m - 1 + 1 = 2 ^ m by omega, bitsOf_pow, ctr_pow, ← bitsOf_zero (m + 1 + 1)] at h2
  refine Reach.trans' h2 ?_
  have e3 : cons false (cons false (ctr (List.replicate m false) (cons false (cons true (cons true blank)))))
      = ctr (List.replicate (m + 1) false) (cons true (jK 1)) := by
    rw [ctr_zeros_nil, ctr_zeros_nil, show jK 1 = cons true blank by rw [show 1 = 2 * 0 + 1 from rfl, jK_odd, cN_zero],
      rep_one_comm, show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by omega, rep1, rep1, rep1]
  rw [e3]
  refine Reach.trans' (zeros (m + 1) 0 (m + 1) _ (by omega)) ?_
  rw [show 0 + 2 * (2 ^ (m + 1) - 1) = 2 ^ (m + 1 + 1) - 2 by omega]
  exact nres_reach _ _ _ _

/-- The first token of an overflow has room as well: only `H = 2^(M-1)`, that is `Y / 2 = C`, is too much. -/
theorem start_ok (M H : Nat) (b : Bool) (hM : 3 ≤ M) (h0 : 1 ≤ H) (hH : H < 2 ^ M) (hne : H ≠ 2 ^ (M - 1)) :
    let s : Js := if b then ⟨true, M - 1, 0, 2 * H⟩ else ⟨false, M, 1, H⟩
    s.H ≠ 0 ∧ Fits s ∧ OutOk (M - 1) s.H (tok s) := by
  have hz := tz_spec H (by omega)
  have htz : tz (2 * H) = tz H + 1 := by
    rw [tz, ite_eq_right (by omega), ite_eq_right (by omega), show 2 * H / 2 = H by omega]
  have hdiv : 2 * H / 2 ^ (tz H + 1 + 1) = H / 2 ^ (tz H + 1) := by
    rw [pow_succ' (tz H + 1), ← Nat.div_div_eq_div_mul, show 2 * H / 2 = H by omega]
  generalize hzz : tz H = z at *
  generalize hOO : H / 2 ^ (z + 1) = O at *
  have hOH : 2 * O + 1 ≤ H := by rw [hz]; exact Nat.le_mul_of_pos_left _ (pow_pos' z)
  have hzM : z + 2 ≤ M := by
    refine Nat.le_of_not_lt fun hlt => hne ?_
    have h1 : 2 ^ (M - 1) ≤ 2 ^ z := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ M = 2 * 2 ^ (M - 1) := by rw [← pow_succ']; congr 1; omega
    have h3 := pow_pos' z
    cases O with
    | zero =>
      have : z < M := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (show 2 ^ z < 2 ^ M by omega)
      rw [hz, show z = M - 1 by omega]; omega
    | succ O =>
      have := Nat.mul_le_mul_left (2 ^ z) (show 3 ≤ 2 * (O + 1) + 1 by omega)
      omega
  obtain ⟨d, rfl⟩ : ∃ d, M = z + 2 + d := ⟨M - (z + 2), by omega⟩
  have hT := pow_pos' z
  have hQ := pow_pos' d
  have e0 : 2 ^ (z + 2 + d) = 4 * (2 ^ z * 2 ^ d) := by rw [Nat.pow_add, Nat.pow_add, Nat.mul_right_comm]; omega
  have e8 : 2 ^ 3 ≤ 2 ^ (z + 2 + d) := Nat.pow_le_pow_right (by omega) hM
  have e1 : 2 ^ (z + 2 + d + 1) = 8 * (2 ^ z * 2 ^ d) := by rw [pow_succ', e0]; omega
  have e2 : 2 ^ (z + 2 + d + 2) = 16 * (2 ^ z * 2 ^ d) := by rw [pow_succ' (z + 2 + d + 1), e1]; omega
  have e3 : 2 ^ (z + 1) = 2 * 2 ^ z := pow_succ' z
  have hO : 2 * O + 1 < 4 * 2 ^ d := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ z) ?_
    rw [Nat.mul_left_comm]; omega
  have hTQ : 2 ^ z + 2 ^ d ≤ 2 ^ z * 2 ^ d + 1 := by
    obtain ⟨a, ha⟩ : ∃ a, 2 ^ z = a + 1 := ⟨2 ^ z - 1, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c, 2 ^ d = c + 1 := ⟨2 ^ d - 1, by omega⟩
    rw [ha, hc, Nat.mul_add, Nat.add_mul]; omega
  have hT2 : 2 ≤ 2 ^ z ∨ 2 ≤ 2 ^ d := by
    refine Classical.byContradiction fun h => ?_
    have a1 : 2 ^ z = 1 := by omega
    have a2 : 2 ^ d = 1 := by omega
    rw [a1, a2] at e0; omega
  generalize 2 ^ z * 2 ^ d = TQ at *
  cases b with
  | true =>
    simp only [↓reduceIte]
    refine ⟨by omega, ?_, ?_⟩
    · unfold Fits; simp only [↓reduceIte]
      rw [htz, show z + 2 + d - 1 + 1 = z + 2 + d by omega]; omega
    · unfold tok; simp only [↓reduceIte]
      rw [htz, hdiv]
      have a := abs_room (z + 2 + d - 1) (0 + 2 * (2 ^ (z + 1) - 1)) (z + 1) (6 * O) (Or.inr ⟨by omega, by
        rw [show z + 2 + d - 1 + 2 = z + 2 + d + 1 by omega]; omega⟩)
      exact ⟨a.2, by show O < 2 * H; omega, a.1⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨by omega, ?_, ?_⟩
    · unfold Fits; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hzz]; omega
    · unfold tok; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hzz]
      have a := nres_ok (z + 2 + d) (1 + 6 * 2 ^ z - 2) (z + 1) O H (by omega) (by omega) (by omega) (by omega)
        (fun _ _ => Or.inl (by omega)) (by omega) (by omega)
      have a' := a.mono (w' := z + 2 + d - 1) (by omega)
      have eO : H / 2 ^ (z + 1) = O := by assumption
      rw [eO]; exact a'

/-- The configurations of the orbit. -/
def Good (p : Nat × Nat × Nat) : Prop := 3 ≤ p.1 ∧ p.2.1 < 2 ^ p.1 ∧ p.2.2 < 2 ^ (p.1 - 1)

/-- **The machine follows `phase`, and `phase` is defined unless `Y = 2 C + 1`.** -/
theorem phase_ok (M Y C : Nat) (hg : Good (M, Y, C)) (hne : Y ≠ 2 * C + 1) :
    ∃ p, phase (M, Y, C) = some p ∧ Reach (PS M Y C) (PS p.1 p.2.1 p.2.2) ∧ Good p ∧ M < p.1 := by
  obtain ⟨hM, hY, hC⟩ := hg
  simp only at hM hY hC
  suffices h : ∃ p, phase (M, Y, C) = some p ∧ EndOk (PS M Y C) M p by
    obtain ⟨p, e, h1, h2, h3⟩ := h
    exact ⟨p, e, h1, ⟨by omega, h3⟩, by omega⟩
  unfold phase
  simp only
  rw [ite_eq_right hne]
  split
  · -- Y = 2 C
    rename_i h2
    subst h2
    refine ⟨_, rfl, ?_⟩
    have hp := pow_succ' M
    have hp2 : 2 ^ (M + 2) = 2 * 2 ^ (M + 1) := pow_succ' (M + 1)
    have h8 : 2 ^ 3 ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hM
    have ho : OutOk M 3 (nres M (2 ^ (M + 1) - 2) M 1) :=
      nres_ok M _ M 1 3 (by omega) (by omega) (by omega) (by omega) (fun _ _ => Or.inr ⟨hM, by omega⟩)
        (by omega) (by omega)
    have := finish_ok (even_reach M C (by omega) hY) ho
    exact ⟨this.1, by have := this.2.1; omega, this.2.2⟩
  · rename_i h2
    refine ⟨_, rfl, ?_⟩
    have hr := overflow_reach M Y C (by omega) hY
    have hp : 2 ^ M = 2 * 2 ^ (M - 1) := by rw [← pow_succ']; congr 1; omega
    obtain ⟨h0, hf, ho⟩ := start_ok M (C + 2 ^ (M - 1) - Y / 2) (decide (Y % 2 = 1)) hM (by omega) (by omega) (by omega)
    simp only [decide_eq_true_eq] at h0 hf ho
    have := first_ok hr h0 hf ho
    rwa [Nat.sub_add_cancel (by omega)] at this

/-! ## Halting -/

/-- `phase` iterated from the first configuration, which the machine reaches at step 311. -/
def orbit : Nat → Option (Nat × Nat × Nat)
  | 0 => some (7, 103, 1)
  | n + 1 => (orbit n).bind phase

theorem start_reach : steps 311 init = some (PS 7 103 1) := by
  rw [blank_to_P]
  have e : cN 1 = ctr (List.replicate 0 false ++ [true]) blank := by
    rw [← cN_zero]; exact (ctr_cN 1 1 0 (by omega)).symm
  unfold PS P; rw [e]; rfl

theorem PS_left (M Y C j : Nat) : (PS M Y C).l (2 * M + 3 + j) = decide (j = 0) := by
  have h : ∀ (l : List Bool) (T : Tape) (i : Nat), enc l T (2 * l.length + i) = T i := by
    intro l
    induction l with
    | nil => intro T i; simp [enc]
    | cons b l ih =>
      intro T i
      show cons true (cons b (enc l T)) (2 * (l.length + 1) + i) = _
      rw [show 2 * (l.length + 1) + i = (2 * l.length + i) + 1 + 1 by omega]
      exact ih T i
  have := h (false :: bitsOf M Y) L0 (1 + j)
  rw [List.length_cons, length_bitsOf, show 2 * (M + 1) + (1 + j) = 2 * M + 3 + j by omega] at this
  show enc (false :: bitsOf M Y) L0 (2 * M + 3 + j) = _
  rw [this]
  cases j with
  | zero => rfl
  | succ j => rw [show 1 + (j + 1) = j + 2 by omega]; show blank j = _; simp [blank]

theorem PS_ne {M Y C M' Y' C' : Nat} (h : M < M') : PS M Y C ≠ PS M' Y' C' := by
  intro e
  have e := congrFun (congrArg Cfg.l e) (2 * M' + 3 + 0)
  rw [PS_left M' Y' C' 0, show 2 * M' + 3 + 0 = 2 * M + 3 + 2 * (M' - M) by omega, PS_left] at e
  simp at e; omega

/-- The machine reaches every configuration of the orbit, the `n`th at step `n` or later. -/
theorem orbit_reach : ∀ (n : Nat) (p : Nat × Nat × Nat), orbit n = some p →
    Good p ∧ ∃ t, n ≤ t ∧ steps t init = some (PS p.1 p.2.1 p.2.2)
  | 0, p, h => by
    cases h
    exact ⟨by unfold Good; decide, 311, by omega, start_reach⟩
  | n + 1, p, h => by
    unfold orbit at h
    obtain ⟨⟨M, Y, C⟩, ho, hp⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hg, t, ht, hs⟩ := orbit_reach n _ ho
    have hne : Y ≠ 2 * C + 1 := by
      intro e; subst e; unfold phase at hp; simp at hp
    obtain ⟨p', hp', ⟨u, hu⟩, hg', hlt⟩ := phase_ok M Y C hg hne
    rw [hp] at hp'
    cases hp'
    refine ⟨hg', t + u, ?_, TM.steps_seq trans hs hu⟩
    have : u ≠ 0 := by
      intro e; subst e
      exact PS_ne hlt (Option.some.inj hu)
    omega

/-- The orbit goes on as long as `Y = 2 C + 1` has not come up. -/
theorem orbit_some (hne : ∀ n M C, orbit n ≠ some (M, 2 * C + 1, C)) : ∀ n : Nat, ∃ p, orbit n = some p
  | 0 => ⟨_, rfl⟩
  | n + 1 => by
    obtain ⟨⟨M, Y, C⟩, ho⟩ := orbit_some hne n
    obtain ⟨p, hp, -⟩ := phase_ok M Y C (orbit_reach n _ ho).1 (fun e => hne n M C (by rw [ho, e]))
    exact ⟨p, by unfold orbit; rw [ho]; exact hp⟩

/-- **The machine halts from blank tape if and only if the orbit of `phase` meets `Y = 2 C + 1`.** -/
theorem halts_iff : HaltsFromBlank ↔ ∃ n M C, orbit n = some (M, 2 * C + 1, C) := by
  constructor
  · intro hh
    refine Classical.byContradiction fun hno => ?_
    refine TM.not_halts_of_forall trans (TM.forall_of_unbounded trans (fun t => ∃ c, steps t init = some c)
      (fun n => ?_) (fun _ h => h)) hh
    obtain ⟨p, hp⟩ := orbit_some (fun n M C e => hno ⟨n, M, C, e⟩) n
    obtain ⟨-, t, ht, hs⟩ := orbit_reach n p hp
    exact ⟨t, ht, _, hs⟩
  · intro ⟨n, M, C, hn⟩
    obtain ⟨⟨h3, hY, -⟩, t, -, hs⟩ := orbit_reach n _ hn
    exact halts_of_reach ⟨t, hs⟩ (halts_of_eq M C (by simp only at h3; omega) hY)

end H132322
