import Behind

/-!
# The numbers of the passage through the filling

* `wc m v`: how many looks wipe a block of `m` digits showing `v`, and how many visits in `E` come out of its top; `wc_ok` proves it.
  In the widths of the filling these numbers depend on all 4·10^10 digits of the block, and Lean does not compute them (`Pass.lean`).
* `sched_eval`: the visits of a width from the remainder of `2^k` modulo 2187.
* `pm`: remainders of large powers; `enc_ok`: bounds for `3^n` by numbers of 64 bits and a power of 2. With these the kernel gets the
  leading digits and the lowest 60 digits, without writing the numbers out.
-/

namespace Trio

open TM

/-! ## How many looks wipe a block -/

/-- The looks that wipe `m` digits showing `v`, and the visits in `E` that leave the top. -/
def wc : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | m + 1, v =>
    if v % 3 = 0 then wc m (v / 3)
    else if v % 3 = 1 then ((wc m (v / 3)).1 + 2, (wc m (v / 3)).2)
    else ((wc m ((v / 3 + 4) % 3 ^ m)).1 + 1, (v / 3 + 4) / 3 ^ m + (wc m ((v / 3 + 4) % 3 ^ m)).2)

theorem wc_ok (m : Nat) : ∀ v, v < 3 ^ m → Wipes m v (wc m v).1 (wc m v).2 := by
  induction m with
  | zero => intro v hv; have : v = 0 := by simpa using hv
            subst this; exact wipes_zero 0
  | succ m ih =>
    intro v hv
    have hp := pow3_succ m
    unfold wc
    split
    · exact wipes_0 ‹_› rfl (ih _ (by omega))
    · split
      · exact wipes_1 ‹_› rfl (ih _ (by omega))
      · exact wipes_2 (by omega) rfl (by omega) rfl rfl (ih _ (Nat.mod_lt _ (pow3_pos m)))

/-- `wipes_low` with a sharper count: digits 0 at the top cost at most one look each. -/
theorem wipes_low' (r j : Nat) : ∀ v, v ≤ 3 ^ j + 5 →
    ∃ c e, c ≤ 2 * j + r + 8 ∧ (e = 0 ∨ e = 5) ∧ Wipes (j + (r + 4)) v c e := by
  induction j with
  | zero =>
    intro v hv
    rw [(Nat.zero_add _ : 0 + (r + 4) = r + 4)]
    by_cases h5 : v = 5
    · subst h5
      have h := wipes_glider (r + 2)
      rw [(by omega : r + 2 + 2 = r + 4)] at h
      exact ⟨r + 4, 5, by omega, .inr rfl, h⟩
    · obtain ⟨c, hc, hw⟩ := wipes_small v (by simpa using hv) h5
      have hv6 : v ≤ 6 := by simpa using hv
      refine ⟨c, 0, by omega, .inl rfl, ?_⟩
      rw [Nat.add_comm r 4]
      exact wipes_extend r (by omega) hw
  | succ j ih =>
    intro v hv
    have hp := pow3_succ j
    have h0 := pow3_pos j
    have hle : 3 ^ j * 9 ≤ 3 ^ (j + (r + 4)) := by
      rw [Nat.pow_add]; apply Nat.mul_le_mul_left
      have : (3:Nat) ^ (r + 4) = 3 ^ r * 81 := by rw [Nat.pow_add]
      have := pow3_pos r; omega
    rw [Nat.succ_add]
    show ∃ c e, _ ∧ _ ∧ Wipes (j + (r + 4) + 1) v c e
    rcases (by omega : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2) with h | h | h
    · obtain ⟨c, e, hc, he, hw⟩ := ih (v / 3) (by omega)
      exact ⟨c, e, by omega, he, wipes_0 h rfl hw⟩
    · obtain ⟨c, e, hc, he, hw⟩ := ih (v / 3) (by omega)
      exact ⟨c + 2, e, by omega, he, wipes_1 h rfl hw⟩
    · obtain ⟨c, e, hc, he, hw⟩ := ih (v / 3 + 4) (by omega)
      have hlt : v / 3 + 4 < 3 ^ (j + (r + 4)) := by omega
      have := wipes_2 (q := 0) h rfl (by omega) (Nat.div_eq_of_lt hlt) (Nat.mod_eq_of_lt hlt) hw
      rw [Nat.zero_add] at this
      exact ⟨c + 1, e, by omega, he, this⟩

/-- The looks that turn a small number into the glider `5`, and how many digits higher it then stands. -/
def gl : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | f + 1, v =>
    if v = 5 then some (0, 0)
    else if v % 3 = 0 then (gl f (v / 3)).map fun p => (p.1, p.2 + 1)
    else if v % 3 = 1 then (gl f (v / 3)).map fun p => (p.1 + 2, p.2 + 1)
    else (gl f (v / 3 + 4)).map fun p => (p.1 + 1, p.2 + 1)

theorem gl_ok (f : Nat) : ∀ {v a d : Nat}, gl f v = some (a, d) → ∀ m, v < 3 ^ (m + 2) →
    Wipes (m + 2 + d) v (m + 2 + a) 5 := by
  induction f with
  | zero => intro v a d h; cases h
  | succ f ih =>
    intro v a d h m hm
    unfold gl at h
    have h9 : 3 ^ 2 ≤ 3 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    split at h
    · cases h; subst v; exact wipes_glider m
    · split at h
      · cases hg : gl f (v / 3) with
        | none => simp [hg] at h
        | some p =>
          simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact wipes_0 ‹_› rfl (ih hg m (by omega))
      · split at h
        · cases hg : gl f (v / 3) with
          | none => simp [hg] at h
          | some p =>
            simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact wipes_1 ‹_› rfl (ih hg m (by omega))
        · cases hg : gl f (v / 3 + 4) with
          | none => simp [hg] at h
          | some p =>
            simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hlt : v / 3 + 4 < 3 ^ (m + 2 + p.2) :=
              Nat.lt_of_lt_of_le (by omega : v / 3 + 4 < 3 ^ (m + 2)) (Nat.pow_le_pow_right (by decide) (by omega))
            have := wipes_2 (q := 0) (by omega : v % 3 = 2) rfl (by omega) (Nat.div_eq_of_lt hlt) (Nat.mod_eq_of_lt hlt)
              (ih hg m (by omega))
            rwa [Nat.zero_add] at this

/-! ## The visits of a width -/

/-- From `ρ`, the remainder of `2^k` modulo 2187: the visits in `E` at the start of width `k + 1`, and what is added to `324 u` and `216 u` in
the numbers of looks (8 too many) and of visits in `E` after them, where `2^k = 2187 u + ρ`. -/
def ev (ρ : Nat) : Nat × Nat × Nat :=
  let v := (4 * ρ - 2 * f (2 * ρ % 27)) % 81
  ((W3 v).length, 4 * ρ / 27 + 8 - f3 v + (W (4 * ρ % 27)).length, (8 * ρ - 2 * f (4 * ρ % 27)) / 81)

theorem f_small : ∀ r, r < 27 → f r ≤ 8 := by decide

theorem sched_eval {k u ρ l b c : Nat} (h : 2 ^ k = 2187 * u + ρ) (hu : 1 ≤ u) (hρ : 8 ≤ ρ) (he : ev ρ = (l, b, c)) :
    (W3 (vst (2 ^ (k + 1)))).length = l ∧
    2 * 2 ^ (k + 1) / 27 - f3 (vst (2 ^ (k + 1))) + (W (2 * 2 ^ (k + 1) % 27)).length + 8 = 324 * u + b ∧
    bE (2 ^ (k + 1)) / 81 = 216 * u + c := by
  have hr1 : 2 * 2 ^ k % 27 = 2 * ρ % 27 := by omega
  have hr2 : 2 * 2 ^ (k + 1) % 27 = 4 * ρ % 27 := by rw [Nat.pow_succ]; omega
  have hf1 := f_small (2 * ρ % 27) (Nat.mod_lt _ (by decide))
  have hf2 := f_small (4 * ρ % 27) (Nat.mod_lt _ (by decide))
  have hv : vst (2 ^ (k + 1)) = (4 * ρ - 2 * f (2 * ρ % 27)) % 81 := by
    have e : vst (2 ^ (k + 1)) = bE (2 ^ k) % 81 := (vst_next' k 0).symm
    rw [e]; unfold bE; rw [hr1, h]
    generalize f (2 * ρ % 27) = a at hf1
    omega
  have hf3 := f3_le _ (hv ▸ Nat.mod_lt _ (by decide) : vst (2 ^ (k + 1)) < 81)
  simp only [ev, ← hv, Prod.mk.injEq] at he
  obtain ⟨h1, h2, h3⟩ := he
  refine ⟨h1, ?_, ?_⟩
  · rw [hr2, ← h2]
    generalize (W (4 * ρ % 27)).length = a
    generalize f3 (vst (2 ^ (k + 1))) = a' at hf3
    rw [Nat.pow_succ, h]
    omega
  · unfold bE; rw [hr2, ← h3, Nat.pow_succ, h]
    generalize f (4 * ρ % 27) = a at hf2
    omega

/-! ## Remainders and leading digits of large powers -/

/-- `b^n % m` by squaring. -/
def pm : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | f + 1, b, n, m => if n = 0 then 1 % m else
    if n % 2 = 0 then pm f (b * b % m) (n / 2) m else b * pm f (b * b % m) (n / 2) m % m

theorem pm_ok (f : Nat) : ∀ {b n m : Nat}, n < 2 ^ f → pm f b n m = b ^ n % m := by
  induction f with
  | zero => intro b n m h; have : n = 0 := by simpa using h
            subst this; rfl
  | succ f ih =>
    intro b n m h
    rw [Nat.pow_succ] at h
    unfold pm
    split
    · subst n; rfl
    · have h1 : (b * b % m) ^ (n / 2) % m = b ^ (2 * (n / 2)) % m := by
        rw [← Nat.pow_mod, Nat.pow_mul, Nat.pow_two]
      split
      · rw [ih (by omega), h1, (by omega : 2 * (n / 2) = n)]
      · rw [ih (by omega), h1, Nat.mul_mod_mod, Nat.mul_comm]
        show b ^ (2 * (n / 2) + 1) % m = _
        rw [(by omega : 2 * (n / 2) + 1 = n)]

/-- `a · 2^s ≤ 3^n ≤ b · 2^s`. -/
def Enc (n a b s : Nat) : Prop := a * 2 ^ s ≤ 3 ^ n ∧ 3 ^ n ≤ b * 2 ^ s

/-- Bounds with numbers of about 100 bits. -/
def enc : Nat → Nat → Nat × Nat × Nat
  | 0, _ => (1, 1, 0)
  | f + 1, n => if n = 0 then (1, 1, 0) else
    let p := enc f (n / 2)
    let a := if n % 2 = 0 then p.1 * p.1 else 3 * (p.1 * p.1)
    let b := if n % 2 = 0 then p.2.1 * p.2.1 else 3 * (p.2.1 * p.2.1)
    if a < 2 ^ 100 then (a, b, 2 * p.2.2) else (a / 2 ^ (a.log2 - 99), b / 2 ^ (a.log2 - 99) + 1, 2 * p.2.2 + (a.log2 - 99))

theorem enc_ok (f : Nat) : ∀ {n : Nat}, n < 2 ^ f → Enc n (enc f n).1 (enc f n).2.1 (enc f n).2.2 := by
  induction f with
  | zero => intro n h; have : n = 0 := by simpa using h
            subst this; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ f ih =>
    intro n h
    rw [Nat.pow_succ] at h
    unfold enc
    split
    · subst n; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · have h1 := ih (n := n / 2) (by omega)
      generalize enc f (n / 2) = p at h1
      obtain ⟨a, b, s⟩ := p
      obtain ⟨h2, h3⟩ := h1
      have key : Enc n (if n % 2 = 0 then a * a else 3 * (a * a)) (if n % 2 = 0 then b * b else 3 * (b * b)) (2 * s) := by
        have e1 : ∀ x : Nat, x * 2 ^ s * (x * 2 ^ s) = x * x * 2 ^ (2 * s) := fun x => by
          rw [Nat.two_mul, Nat.pow_add]; ac_rfl
        have h4 := Nat.mul_le_mul h2 h2
        have h5 := Nat.mul_le_mul h3 h3
        rw [e1, ← Nat.pow_add, ← Nat.two_mul] at h4
        rw [e1, ← Nat.pow_add, ← Nat.two_mul] at h5
        split
        · rw [(by omega : 2 * (n / 2) = n)] at h4 h5; exact ⟨h4, h5⟩
        · have e : 3 ^ n = 3 * 3 ^ (2 * (n / 2)) := by rw [← pow3_succ]; congr 1; omega
          unfold Enc; rw [e, Nat.mul_assoc, Nat.mul_assoc 3 (b * b)]
          exact ⟨Nat.mul_le_mul_left 3 h4, Nat.mul_le_mul_left 3 h5⟩
      show Enc n _ _ _
      dsimp only
      generalize (if n % 2 = 0 then a * a else 3 * (a * a)) = a2 at key ⊢
      generalize (if n % 2 = 0 then b * b else 3 * (b * b)) = b2 at key ⊢
      split
      · exact key
      · generalize a2.log2 - 99 = t
        obtain ⟨k1, k2⟩ := key
        refine ⟨Nat.le_trans ?_ k1, Nat.le_trans k2 ?_⟩
        · show a2 / 2 ^ t * 2 ^ (2 * s + t) ≤ _
          rw [Nat.add_comm, Nat.pow_add, ← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        · show _ ≤ (b2 / 2 ^ t + 1) * 2 ^ (2 * s + t)
          rw [Nat.add_comm (2 * s) t, Nat.pow_add, ← Nat.mul_assoc]
          refine Nat.mul_le_mul_right _ ?_
          rw [Nat.succ_mul]
          have h6 := Nat.div_add_mod b2 (2 ^ t)
          have h7 := Nat.mod_lt b2 (Nat.pow_pos (n := t) (by decide : 0 < 2))
          rw [Nat.mul_comm] at h6
          omega

theorem zblk_add (a b : Nat) : ∀ (r t : Nat) (X : Tape), r < 3 ^ a → zblk (a + b) (r + 3 ^ a * t) X = zblk a r (zblk b t X) := by
  induction a with
  | zero => intro r t X hr; have : r = 0 := by simpa using hr
            subst this; rw [Nat.zero_add, Nat.zero_add, Nat.pow_zero, Nat.one_mul]; rfl
  | succ a ih =>
    intro r t X hr
    have hp := pow3_succ a
    rw [Nat.succ_add, hp, Nat.mul_assoc]
    show app (zd ((r + 3 * (3 ^ a * t)) % 3)) (zblk (a + b) ((r + 3 * (3 ^ a * t)) / 3) X) = app (zd (r % 3)) (zblk a (r / 3) _)
    rw [(by omega : (r + 3 * (3 ^ a * t)) % 3 = r % 3), (by omega : (r + 3 * (3 ^ a * t)) / 3 = r / 3 + 3 ^ a * t), ih _ _ _ (by omega)]

end Trio
