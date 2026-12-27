import Rebuild

/-!
# 1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---: the rebuild map on a queue of gaps

A rebuild (`next` of `Rebuild.lean`) reads a few low bits of `Z`, drops them, subtracts a small number and puts one new 1 on
top.  So `Z` is kept as `x + 2^o V` with a small `x < 2^o` and `V` given by the gaps between its 1s (`val`); the gaps are
a queue.  A rebuild then costs a few operations on small numbers, whatever the size of `Z`.

* `eatQ_ok`: the bits that are read all lie in `x`.
* `stepQ_ok`: a step of the queue is the map `next`.
* `far_queue`: if `n + 1` steps of the queue lead to a state with `L` bits, the machine makes `2^(L-1)` steps from blank tape
  without halting.
-/

namespace H95121

open TM

/-- The number whose 1s have `h` zeros below them, for the `h` of the list, lowest first. -/
def val : List Nat → Nat
  | [] => 0
  | h :: q => 2 ^ h * (1 + 2 * val q)

/-- How many bits `val` uses. -/
def bits : List Nat → Nat
  | [] => 0
  | h :: q => h + 1 + bits q

theorem val_append (h : Nat) : ∀ q, val (q ++ [h]) = val q + 2 ^ (bits q + h)
  | [] => by simp [val, bits]
  | g :: q => by
    simp only [List.cons_append, val, bits, val_append h q]
    rw [show g + 1 + bits q + h = g + (bits q + h) + 1 by omega, Nat.pow_succ, Nat.pow_add 2 g]
    simp only [Nat.mul_add, Nat.mul_one]
    have : 2 ^ g * (2 * 2 ^ (bits q + h)) = 2 ^ g * 2 ^ (bits q + h) * 2 := by ac_rfl
    omega

theorem bits_append (h : Nat) : ∀ q, bits (q ++ [h]) = bits q + (h + 1)
  | [] => by simp [bits]
  | g :: q => by simp only [List.cons_append, bits, bits_append h q]; omega

theorem val_big : ∀ q, q ≠ [] → 2 ^ bits q ≤ 2 * val q
  | [], h => absurd rfl h
  | h :: q, _ => by
    simp only [bits, val]
    have : 2 ^ bits q ≤ 1 + 2 * val q := by
      cases q with
      | nil => simp [bits]
      | cons a q => have := val_big (a :: q) (by simp); omega
    have := Nat.mul_le_mul_left (2 ^ h) this
    rw [show h + 1 + bits q = h + bits q + 1 by omega, Nat.pow_succ, Nat.pow_add]
    omega

/-! ## Reading -/

/-- `eat` on the low bits `y` (below bit `o`) of the number; `none` if they are not enough. -/
def eatQ : Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat)
  | 0, _, _, _, _ => none
  | f + 1, L, v, y, o =>
    if y = 0 then none else
    let k := tz y y
    let m := k / 2
    let t := y >>> (k + 1)
    let w := 2 * (v + ((1 <<< (k + 1)) - 1)) + 1
    if k % 2 = 0 then some (L + 1 + (5 * m + 1), w <<< (5 * m + 1), 2 * t + 1, o - k)
    else if t = 0 then none
    else eatQ f (L + 1 + (5 * m + 4)) (w <<< (5 * m + 4)) t (o - (k + 1))

theorem val2_unique {a b t u : Nat} (h : 2 ^ a * (2 * t + 1) = 2 ^ b * (2 * u + 1)) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => rw [Nat.pow_zero, Nat.pow_succ, Nat.mul_right_comm] at h; omega
  | succ a ih =>
    cases b with
    | zero => rw [Nat.pow_zero, Nat.pow_succ, Nat.mul_right_comm] at h; omega
    | succ b =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_right_comm (2 ^ b)] at h
      rw [ih (Nat.eq_of_mul_eq_mul_right (by omega) h)]

theorem tz_split {y o : Nat} (V : Nat) (h0 : y ≠ 0) (hy : y < 2 ^ o) :
    tz y y < o ∧ tz (y + 2 ^ o * V) (y + 2 ^ o * V) = tz y y ∧
      (y + 2 ^ o * V) / 2 ^ (tz y y + 1) = y / 2 ^ (tz y y + 1) + 2 ^ (o - (tz y y + 1)) * V ∧
      y / 2 ^ (tz y y + 1) < 2 ^ (o - (tz y y + 1)) := by
  obtain ⟨t, ht⟩ := tz_spec y y (by omega) (Nat.le_refl _)
  generalize tz y y = k at ht
  have hk : k < o := by
    apply Classical.byContradiction
    intro hc
    have h1 : 2 ^ o ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ k * 1 ≤ 2 ^ k * (2 * t + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨d, rfl⟩ : ∃ d, o = k + 1 + d := ⟨o - (k + 1), by omega⟩
  have hs : y + 2 ^ (k + 1 + d) * V = 2 ^ k * (2 * (t + 2 ^ d * V) + 1) := by
    rw [ht, Nat.pow_add, Nat.pow_succ]
    simp only [Nat.mul_add, Nat.mul_one]
    have : 2 ^ k * 2 * 2 ^ d * V = 2 ^ k * (2 * (2 ^ d * V)) := by ac_rfl
    omega
  obtain ⟨u, hu⟩ := tz_spec (y + 2 ^ (k + 1 + d) * V) _ (by omega) (Nat.le_refl _)
  refine ⟨hk, (val2_unique (hs.symm.trans hu)).symm, ?_, ?_⟩
  · rw [show k + 1 + d - (k + 1) = d by omega, Nat.pow_add, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  · rw [show k + 1 + d - (k + 1) = d by omega, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← Nat.pow_add]
    exact hy

theorem eatQ_ok : ∀ (f L v y o : Nat) {L' v' z o' : Nat}, y < 2 ^ o → eatQ f L v y o = some (L', v', z, o') →
    z < 2 ^ o' ∧ ∀ V, eat f L v (y + 2 ^ o * V) = some (L', v', z + 2 ^ o' * V)
  | 0, L, v, y, o, _, _, _, _, _, h => by cases h
  | f + 1, L, v, y, o, L', v', z, o', hy, h => by
    unfold eatQ at h
    split at h
    · cases h
    · next h0 =>
      have hs := fun V => tz_split V h0 hy
      simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul] at h
      have hk := (hs 0).1
      have ht := (hs 0).2.2.2
      split at h
      · next hk2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        have e : ∀ V, 2 ^ (o - tz y y) * V = 2 * (2 ^ (o - (tz y y + 1)) * V) := fun V => by
          rw [show o - tz y y = o - (tz y y + 1) + 1 by omega, Nat.pow_succ]; ac_rfl
        refine ⟨?_, fun V => ?_⟩
        · have := e 1; omega
        · unfold eat
          simp only [(hs V).2.1, (hs V).2.2.1, hk2, ite_true, e, Nat.mul_comm (2 ^ _) (2 * _ + 1)]
          have h3 : ∀ a b : Nat, 2 * (a + b) + 1 = 2 * a + 1 + 2 * b := fun a b => by omega
          exact congrArg (fun n => some (_, _, n)) (h3 _ _)
      · next hk2 =>
        split at h
        · cases h
        · next ht0 =>
          obtain ⟨h1, h2⟩ := eatQ_ok f _ _ _ _ ht h
          refine ⟨h1, fun V => ?_⟩
          unfold eat
          simp only [(hs V).2.1, (hs V).2.2.1, hk2, ite_false]
          have h3 : ∀ a b : Nat, ¬ a = 0 → ¬ a + b = 0 := fun a b => by omega
          rw [ite_eq_right (h3 _ _ ht0), ← h2 V, Nat.mul_comm (2 ^ _) (2 * _ + 1)]

theorem eat_mono : ∀ (f g L v s : Nat) {r}, f ≤ g → eat f L v s = some r → eat g L v s = some r
  | 0, _, _, _, _, _, _, h => by cases h
  | f + 1, 0, _, _, _, _, hg, _ => by omega
  | f + 1, g + 1, L, v, s, r, hg, h => by
    unfold eat at h ⊢
    simp only at h ⊢
    split at h
    · next h1 => rw [ite_eq_left h1]; exact h
    · next h1 =>
      rw [ite_eq_right h1]
      split at h
      · cases h
      · next h2 => rw [ite_eq_right h2]; exact eat_mono f g _ _ _ (by omega) h

/-- The fuel does not matter as long as there is a result. -/
theorem eat_any {f L Z : Nat} {r} (hg : Good (L, Z)) (h : eat f (L + 1) 0 (Z / 2) = some r) :
    eat (Z / 2) (L + 1) 0 (Z / 2) = some r := by
  obtain ⟨h₁, h₂, h₃⟩ := hg
  simp only at h₁ h₂ h₃
  have a := eat_sound (Z / 2) (L + 1) 0 (Z / 2) (by omega) (Nat.le_refl _) (by omega)
  have b := eat_sound (max f (Z / 2)) (L + 1) 0 (Z / 2) (by omega) (Nat.le_max_right _ _) (by omega)
  have c := eat_mono f _ _ _ _ (Nat.le_max_left f (Z / 2)) h
  rw [c] at b
  cases e : eat (Z / 2) (L + 1) 0 (Z / 2) with
  | none => rw [e] at a; exact absurd a b.1
  | some r' =>
    have d := eat_mono _ _ _ _ _ (Nat.le_max_right f (Z / 2)) e
    rw [c] at d
    exact d.symm

/-! ## The queue -/

/-- `Z = x + 2^o val (F ++ B.reverse)`. -/
structure Q where
  L : Nat
  x : Nat
  o : Nat
  F : List Nat
  B : List Nat

def Q.q (s : Q) : List Nat := s.F ++ s.B.reverse
def Q.Z (s : Q) : Nat := s.x + 2 ^ s.o * val s.q

/-- The low part is small, and the highest 1 is at bit `L`. -/
def Q.Ok (s : Q) : Prop := s.x < 2 ^ s.o ∧ s.o + bits s.q = s.L + 1

/-- The next 1 goes to the low part. -/
def absorb (s : Q) : Option Q :=
  match s.F with
  | h :: F => some { s with x := s.x + 1 <<< (s.o + h), o := s.o + h + 1, F := F }
  | [] => match s.B.reverse with
    | h :: F => some { s with x := s.x + 1 <<< (s.o + h), o := s.o + h + 1, F := F, B := [] }
    | [] => none

theorem absorb_aux (x o h : Nat) (q : List Nat) :
    x + 2 ^ (o + h) + 2 ^ (o + h + 1) * val q = x + 2 ^ o * val (h :: q) := by
  simp only [val, Nat.pow_succ, Nat.pow_add, Nat.mul_add, Nat.mul_one]
  have : 2 ^ o * 2 ^ h * 2 * val q = 2 ^ o * (2 ^ h * (2 * val q)) := by ac_rfl
  omega

theorem lt_aux {x o : Nat} (h : Nat) (hx : x < 2 ^ o) : x + 2 ^ (o + h) < 2 ^ (o + h + 1) := by
  have := Nat.pow_le_pow_right (n := 2) (by omega) (show o ≤ o + h by omega)
  rw [Nat.pow_succ]; omega

theorem absorb_ok {s s' : Q} (h : absorb s = some s') (hs : s.Ok) : s'.Z = s.Z ∧ s'.Ok ∧ s'.L = s.L := by
  obtain ⟨L, x, o, F, B⟩ := s
  obtain ⟨h1, h2⟩ := hs
  unfold absorb at h
  simp only at h
  split at h
  · cases h
    simp only [Q.Z, Q.q, Q.Ok, List.cons_append, bits, Nat.shiftLeft_eq, Nat.one_mul] at *
    exact ⟨absorb_aux _ _ _ _, ⟨lt_aux _ h1, by omega⟩, trivial⟩
  · split at h
    · next e =>
      cases h
      simp only [Q.Z, Q.q, Q.Ok, e, List.nil_append, List.reverse_nil, List.append_nil, bits, Nat.shiftLeft_eq, Nat.one_mul] at *
      exact ⟨absorb_aux _ _ _ _, ⟨lt_aux _ h1, by omega⟩, trivial⟩
    · cases h

/-- Read, taking more 1s to the low part when it is too short. -/
def readQ : Nat → Q → Option (Q × Nat × Nat × Nat × Nat)
  | 0, _ => none
  | f + 1, s => match eatQ 100000 (s.L + 1) 0 (s.x >>> 1) (s.o - 1) with
    | some r => if 1 ≤ s.o then some (s, r) else none
    | none => match absorb s with
      | none => none
      | some s' => readQ f s'

theorem readQ_ok : ∀ (f : Nat) {s s' : Q} {r}, s.Ok → readQ f s = some (s', r) →
    s'.Z = s.Z ∧ s'.Ok ∧ s'.L = s.L ∧ 1 ≤ s'.o ∧ eatQ 100000 (s'.L + 1) 0 (s'.x >>> 1) (s'.o - 1) = some r
  | 0, _, _, _, _, h => by cases h
  | f + 1, s, s', r, hs, h => by
    unfold readQ at h
    split at h
    · next e =>
      split at h
      · next h1 => cases h; exact ⟨rfl, hs, rfl, h1, e⟩
      · cases h
    · split at h
      · cases h
      · next e =>
        obtain ⟨a, b, c⟩ := absorb_ok e hs
        obtain ⟨a', b', c', d⟩ := readQ_ok f b h
        exact ⟨a'.trans a, b', c'.trans c, d⟩

/-- Subtract `v`, taking more 1s to the low part when it is too small. -/
def subQ (v : Nat) : Nat → Q → Option Q
  | 0, _ => none
  | f + 1, s => if v ≤ s.x then some { s with x := s.x - v } else match absorb s with
    | none => none
    | some s' => subQ v f s'

theorem subQ_ok (v : Nat) : ∀ (f : Nat) {s s' : Q}, s.Ok → subQ v f s = some s' →
    s'.Z + v = s.Z ∧ s'.Ok ∧ s'.L = s.L
  | 0, _, _, _, h => by cases h
  | f + 1, s, s', hs, h => by
    unfold subQ at h
    split at h
    · next h1 =>
      cases h
      refine ⟨?_, ⟨?_, hs.2⟩, rfl⟩
      · simp only [Q.Z, Q.q]; omega
      · have := hs.1; simp only; omega
    · split at h
      · cases h
      · next e =>
        obtain ⟨a, b, c⟩ := absorb_ok e hs
        obtain ⟨a', b', c'⟩ := subQ_ok v f b h
        exact ⟨a'.trans a, b', c'.trans c⟩

/-- One rebuild. -/
def stepQ (s : Q) : Option Q :=
  match readQ 1000000 s with
  | none => none
  | some (s, L', v, z, o') =>
    if o' ≤ s.o ∧ s.L + 1 - (s.o - o') ≤ L' then
      subQ v 1000000 ⟨L', z, o', s.F, (L' - (s.L + 1 - (s.o - o'))) :: s.B⟩
    else none

theorem stepQ_ok {s s' : Q} (hs : s.Ok) (hg : Good (s.L, s.Z)) (h : stepQ s = some s') :
    s'.Ok ∧ next (s.L, s.Z) = some (s'.L, s'.Z) := by
  unfold stepQ at h
  split at h
  · cases h
  · next s1 L' v z o' e =>
    obtain ⟨a, ⟨b1, b2⟩, c, d, e⟩ := readQ_ok _ hs e
    split at h
    · next hc =>
      obtain ⟨hc1, hc2⟩ := hc
      rw [Nat.shiftRight_eq_div_pow] at e
      have hp : 2 ^ s1.o = 2 * 2 ^ (s1.o - 1) := by
        rw [show s1.o = s1.o - 1 + 1 by omega, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; omega
      obtain ⟨g1, g2⟩ := eatQ_ok _ _ _ _ _ (by omega) e
      have hZ : s.Z / 2 = s1.x / 2 ^ 1 + 2 ^ (s1.o - 1) * val s1.q := by
        rw [← a, Q.Z, hp, Nat.mul_assoc]; omega
      have g3 := g2 (val s1.q)
      rw [← hZ, c] at g3
      have g4 := eat_any hg g3
      obtain ⟨i1, i2, i3⟩ := hg
      simp only at i1 i2 i3
      have hb := eat_sound (s.Z / 2) (s.L + 1) 0 (s.Z / 2) (by omega) (Nat.le_refl _) (by omega)
      rw [g4] at hb
      obtain ⟨_, _, _, hb, _⟩ := hb
      have hq : bits s1.q + (L' - (s1.L + 1 - (s1.o - o'))) + o' = L' := by omega
      have hZ2 : (⟨L', z, o', s1.F, (L' - (s1.L + 1 - (s1.o - o'))) :: s1.B⟩ : Q).Z = z + 2 ^ o' * val s1.q + 2 ^ L' := by
        simp only [Q.Z, Q.q, List.reverse_cons, ← List.append_assoc]
        rw [val_append, Nat.mul_add, ← Nat.pow_add, show o' + (bits (s1.F ++ s1.B.reverse) + (L' - (s1.L + 1 - (s1.o - o')))) = L' by
          rw [← Q.q]; omega]
        omega
      obtain ⟨k1, k2, k3⟩ := subQ_ok v _ (by
        refine ⟨g1, ?_⟩
        simp only [Q.q, List.reverse_cons, ← List.append_assoc, bits_append]
        rw [← Q.q]; omega) h
      refine ⟨k2, ?_⟩
      unfold next
      simp only
      rw [g4]
      simp only [Option.some.injEq, Prod.mk.injEq]
      refine ⟨k3.symm, ?_⟩
      rw [hZ2] at k1
      omega
    · cases h

/-- `n` rebuilds. -/
def runQ : Nat → Q → Option Q
  | 0, s => some s
  | n + 1, s => match stepQ s with
    | none => none
    | some s' => runQ n s'

theorem runQ_ok : ∀ (n : Nat) {s s' : Q}, s.Ok → Good (s.L, s.Z) → runQ n s = some s' →
    s'.Ok ∧ rebuilds n (s.L, s.Z) = some (s'.L, s'.Z)
  | 0, _, _, hs, _, h => by cases h; exact ⟨hs, rfl⟩
  | n + 1, s, s', hs, hg, h => by
    unfold runQ at h
    split at h
    · cases h
    · next e =>
      obtain ⟨a, b⟩ := stepQ_ok hs hg e
      have g := epoch (s.L, s.Z) hg
      rw [b] at g
      unfold rebuilds
      rw [b]
      exact runQ_ok n a g.2.1 h

/-- The start: `Z = 61`, `L = 6`. -/
def startQ : Q := ⟨6, 61, 7, [], []⟩

/-- `n + 1` rebuilds lead to at least `N + 1` bits. -/
def farQ (n N : Nat) : Bool :=
  match runQ (n + 1) startQ with
  | none => false
  | some s => decide (N + 2 ≤ s.L) && !(s.F.isEmpty && s.B.isEmpty)

theorem far_queue {n N : Nat} (h : farQ n N = true) : ∃ c, steps (2 ^ N) init = some c := by
  unfold farQ at h
  split at h
  · cases h
  · next s e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, List.isEmpty_eq_false_iff] at h
    obtain ⟨h, hq⟩ := h
    have z : startQ.Z = 61 := rfl
    have ok : startQ.Ok := ⟨by decide, by decide⟩
    have g : Good (startQ.L, startQ.Z) := start_good
    obtain ⟨⟨_, a⟩, b⟩ := runQ_ok _ ok g e
    have hq : s.q ≠ [] := by
      unfold Q.q
      rcases hq with hq | hq <;> simp [hq]
    have big := Nat.mul_le_mul_left (2 ^ s.o) (val_big s.q hq)
    rw [← Nat.pow_add, a] at big
    have hZ : 2 ^ (N + 2) ≤ s.Z := by
      have := Nat.pow_le_pow_right (n := 2) (by omega) h
      rw [Nat.pow_succ, Nat.mul_left_comm] at big
      unfold Q.Z
      omega
    apply far_run (n := n)
    unfold farOK
    rw [show ((6, 61) : Nat × Nat) = (startQ.L, startQ.Z) from rfl, b]
    simp only [decide_eq_true_eq]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hZ

end H95121
#print axioms H95121.stepQ_ok
#print axioms H95121.far_queue
