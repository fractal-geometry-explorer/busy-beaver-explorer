/-!
# Walks on one number that read its digits in any base, many passes at once

The walks of `TM/FallWalk.lean` for maps that look at a number modulo 6, 3 or 10 instead of a power of 2.  In state `s` a pass splits
the number as `p^d q + r`, with `d = digs s` digits, and goes on with `m q + a`.  The passes that read the last `K` digits only do the
same whatever the rest is; they are found by halving `K`.  Every pass finds a number of at least `need s`, because `gap` more digits are
left unread.
-/

namespace TM.RadixWalk

variable {σ : Type}

structure Walk (σ : Type) where
  /-- The base, and how many bits a digit has at most. -/
  p : Nat
  lp : Nat
  gap : Nat
  digs : σ → Nat
  mul : σ → Nat
  nxt : σ → Nat → Option (σ × Int)
  need : σ → Nat
  /-- How far a number may fall below 0 when its last digits are looked at alone, in units of the digits read. -/
  low : Nat := 1

/-- The passes of `W` hand on `P`. -/
def Rule (W : Walk σ) (P : σ → Nat → Prop) : Prop :=
  ∀ s q r s' a, r < W.p ^ W.digs s → W.need s ≤ W.p ^ W.digs s * q + r → W.nxt s r = some (s', a) → P s (W.p ^ W.digs s * q + r) →
    ∃ n' : Nat, P s' n' ∧ (n' : Int) = W.mul s * q + a

/-- The outcome of passes that read `K` digits only: from `v + p^K h` to `v' + M p^e h`, for `h ≥ p^gap + g`. -/
structure Out (σ : Type) where
  s : σ
  v : Int
  M : Nat
  e : Nat

def Good (W : Walk σ) (P : σ → Nat → Prop) (g K : Nat) (s : σ) (v : Int) (o : Out σ) : Prop :=
  0 < o.M ∧ ∀ n h : Nat, W.p ^ W.gap + g ≤ h → (n : Int) = v + (W.p ^ K : Nat) * h → P s n →
    ∃ n' : Nat, P o.s n' ∧ (n' : Int) = o.v + o.M * ((W.p ^ o.e : Nat) * h)

/-- One pass after the other, while there are digits; `G = p^gap`. -/
@[specialize W] def base (W : Walk σ) (G : Nat) : Nat → Out σ → Option (Out σ)
  | 0, o => some o
  | f + 1, o =>
    let d := W.digs o.s
    if d ≤ o.e then
      if (W.need o.s : Int) ≤ o.v + G then
        let D := W.p ^ d
        let m := W.mul o.s
        match W.nxt o.s (o.v % D).toNat with
        | none => none
        | some (s, a) => base W G f ⟨s, m * (o.v / D) + a, m * o.M, o.e - d⟩
      else none
    else some o

/-- `p^(12 · 2^(t-1)), …, p^24, p^12`, and `p^(12 · 2^t)`. -/
def pows (p : Nat) : Nat → List Nat × Nat
  | 0 => ([], p ^ 12)
  | t + 1 => let (l, P) := pows p t; (P :: l, P * P)

/-- The passes on the last `12 · 2^t` digits, from `v ≥ 0`; `ps = (pows p t).1`. -/
@[specialize W] def jump (W : Walk σ) (G : Nat) : List Nat → σ → Int → Option (Out σ)
  | [], s, v => base W G 1000 ⟨s, v, 1, 12⟩
  | D :: ps, s, v =>
    match jump W G ps s (v % D) with
    | none => none
    | some o =>
      let v := o.v + (o.M * W.p ^ o.e : Nat) * (v / D)
      let q := v / D
      if -(W.low : Int) ≤ q then
        match jump W G ps o.s (v % D) with
        | none => none
        | some o' => some ⟨o'.s, o'.v + (o'.M * W.p ^ o'.e : Nat) * q, o.M * o'.M, o.e + o'.e⟩
      else none

/-- The largest jump that leaves more than `gap + 1` digits unread. -/
def size (W : Walk σ) (n : Nat) : Nat := ((n.log2 / W.lp - W.gap - 1) / 12).log2

/-- Jumps on whole numbers, as large as the number allows, until it is at least `2^B`; at most `f` jumps. -/
@[specialize W] def run (W : Walk σ) (B : Nat) : Nat → σ → Nat → Option (σ × Nat)
  | 0, _, _ => none
  | f + 1, s, n =>
    if B ≤ n.log2 then some (s, n) else
    let t := size W n
    let G := W.p ^ W.gap
    let (ps, D) := pows W.p t
    let q := n / D
    if q < G + t * W.low then none else
    match jump W G ps s (n % D : Nat) with
    | none => none
    | some o => run W B f o.s (o.v + (o.M * W.p ^ o.e * q : Nat)).toNat

/-! ## Proofs -/

variable {W : Walk σ} {P : σ → Nat → Prop}

theorem base_sound (hW : 0 < W.p) (hm : ∀ s, 0 < W.mul s) (hP : Rule W P) (g K : Nat) (s₀ : σ) (v₀ : Int) :
    ∀ (f : Nat) (o o' : Out σ), Good W P g K s₀ v₀ o → base W (W.p ^ W.gap) f o = some o' → Good W P g K s₀ v₀ o' := by
  intro f
  induction f with
  | zero => intro o o' h e; cases e; exact h
  | succ f ih =>
    intro o o' h e
    unfold base at e
    simp only at e
    split at e
    case isFalse => cases e; exact h
    rename_i hb
    split at e
    case isFalse => cases e
    rename_i hd
    split at e
    · cases e
    next s a hn =>
    refine ih _ _ ⟨Nat.mul_pos (hm _) h.1, ?_⟩ e
    intro n k h0 hk hp
    obtain ⟨n₁, p₁, e₁⟩ := h.2 n k h0 hk hp
    have tD : 0 < W.p ^ W.digs o.s := Nat.pow_pos hW
    have he : W.p ^ o.e = W.p ^ W.digs o.s * W.p ^ (o.e - W.digs o.s) := by rw [← Nat.pow_add]; congr 1; omega
    have tE : 0 < W.p ^ (o.e - W.digs o.s) := Nat.pow_pos hW
    rw [he] at e₁
    have hge : k ≤ o.M * (W.p ^ W.digs o.s * W.p ^ (o.e - W.digs o.s) * k) :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos tD tE)) (Nat.le_mul_of_pos_left _ h.1)
    have hneed : W.need o.s ≤ n₁ := by
      have h2 : (k : Int) ≤ ((o.M * (W.p ^ W.digs o.s * W.p ^ (o.e - W.digs o.s) * k) : Nat) : Int) := by exact_mod_cast hge
      push_cast at h2 e₁ hd h0
      have h0' : ((W.p ^ W.gap : Nat) : Int) + g ≤ k := by exact_mod_cast h0
      push_cast at h0'
      omega
    have hR := hP o.s
    generalize W.p ^ W.digs o.s = D at *
    generalize W.p ^ (o.e - W.digs o.s) = E at *
    have tD' : (0 : Int) < D := by exact_mod_cast tD
    have hr0 := Int.emod_nonneg o.v (Int.ne_of_gt tD')
    have hr1 := Int.emod_lt_of_pos o.v tD'
    have hd' := Int.mul_ediv_add_emod o.v D
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hr0
    rw [hr] at hr1 hd' hn
    have hr2 : r < D := by exact_mod_cast hr1
    have e₂ : (n₁ : Int) = D * (o.v / D + o.M * (E * k)) + r := by rw [e₁]; push_cast; grind
    have hq : 0 ≤ o.v / D + o.M * (E * k) := by
      rcases Int.lt_or_le (o.v / D + o.M * (E * k)) 0 with hc | hc
      · have := Int.mul_le_mul_of_nonneg_left (show o.v / D + o.M * (E * k) ≤ -1 by omega) (Int.le_of_lt tD')
        omega
      · exact hc
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le hq
    rw [hq] at e₂
    have e₃ : n₁ = D * q + r := by exact_mod_cast e₂
    rw [Int.toNat_natCast] at hn
    subst e₃
    obtain ⟨n', p', e'⟩ := hR q r s a hr2 hneed hn p₁
    refine ⟨n', p', ?_⟩
    simp only
    rw [e', ← hq]
    push_cast
    grind

theorem pows_eq (p : Nat) : ∀ t, (pows p t).2 = p ^ (12 * 2 ^ t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => simp only [pows, ih]; rw [← Nat.pow_add]; congr 1; omega

theorem jump_sound (hW : 0 < W.p) (hm : ∀ s, 0 < W.mul s) (hP : Rule W P) :
    ∀ (t : Nat) (s : σ) (v : Int) (o : Out σ), 0 ≤ v → jump W (W.p ^ W.gap) (pows W.p t).1 s v = some o →
      Good W P (t * W.low) (12 * 2 ^ t) s v o := by
  intro t
  induction t with
  | zero =>
    intro s v o _ h
    rw [Nat.zero_mul]
    refine base_sound hW hm hP 0 _ s v 1000 ⟨s, v, 1, 12⟩ o ⟨Nat.one_pos, ?_⟩ h
    intro n k _ hk hp
    exact ⟨n, hp, by rw [hk]; simp⟩
  | succ t ih =>
    intro s v o hv h
    have hD := pows_eq W.p t
    simp only [pows] at h
    unfold jump at h
    rw [hD] at h
    have tD : (0 : Int) < (W.p ^ (12 * 2 ^ t) : Nat) := by exact_mod_cast Nat.pow_pos hW
    simp only at h
    split at h
    · cases h
    next o₁ h₁ =>
    split at h
    case isFalse => cases h
    rename_i hV
    split at h
    · cases h
    next o₂ h₂ =>
    cases h
    have g₁ := ih _ _ _ (Int.emod_nonneg _ (Int.ne_of_gt tD)) h₁
    have g₂ := ih _ _ _ (Int.emod_nonneg _ (Int.ne_of_gt tD)) h₂
    refine ⟨Nat.mul_pos g₁.1 g₂.1, ?_⟩
    intro n k h0 hk hp
    rw [Nat.succ_mul] at h0
    rw [show 12 * 2 ^ (t + 1) = 12 * 2 ^ t + 12 * 2 ^ t by omega, Nat.pow_add] at hk
    have h1 : 0 < W.p ^ W.gap := Nat.pow_pos hW
    have tN : 0 < W.p ^ (12 * 2 ^ t) := Nat.pow_pos hW
    have tE : 0 < W.p ^ o₁.e := Nat.pow_pos hW
    have g₁2 := g₁.2
    have g₂2 := g₂.2
    generalize hD' : W.p ^ (12 * 2 ^ t) = D at *
    have d1 := Int.mul_ediv_add_emod v D
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (Int.ediv_nonneg hv (Int.le_of_lt tD))
    obtain ⟨n₁, p₁, e₁⟩ := g₁2 n (q + D * k) (Nat.le_trans (show W.p ^ W.gap + t * W.low ≤ k by omega) (Nat.le_trans (Nat.le_mul_of_pos_left _ tN) (Nat.le_add_left _ _)))
      (by push_cast at hk ⊢; rw [← hq]; grind) hp
    generalize hV' : o₁.v + (o₁.M * W.p ^ o₁.e : Nat) * (v / D) = V at *
    have d2 := Int.mul_ediv_add_emod V D
    have hb : k ≤ o₁.M * (W.p ^ o₁.e * k) := Nat.le_trans (Nat.le_mul_of_pos_left _ tE) (Nat.le_mul_of_pos_left _ g₁.1)
    obtain ⟨q', hq'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ V / D + ((o₁.M * (W.p ^ o₁.e * k) : Nat) : Int) by omega)
    have e₂ : (n₁ : Int) = V + D * ((o₁.M * (W.p ^ o₁.e * k) : Nat) : Int) := by rw [e₁, ← hV', hq]; push_cast; grind
    obtain ⟨n₂, p₂, e₃⟩ := g₂2 n₁ q' (by omega) (by rw [← hq', e₂]; grind) p₁
    refine ⟨n₂, p₂, ?_⟩
    simp only
    rw [e₃, ← hq', Nat.pow_add]
    push_cast
    grind

theorem run_sound (hW : 0 < W.p) (hm : ∀ s, 0 < W.mul s) (hP : Rule W P) (B : Nat) :
    ∀ (f : Nat) (s : σ) (n : Nat) (s' : σ) (n' : Nat), run W B f s n = some (s', n') → P s n → P s' n' ∧ B ≤ n'.log2 := by
  intro f
  induction f with
  | zero => intro s n s' n' h _; cases h
  | succ f ih =>
    intro s n s' n' h hp
    simp only [run] at h
    split at h
    · next hB => cases h; exact ⟨hp, hB⟩
    split at h
    · cases h
    next hq0 =>
    split at h
    · cases h
    next o ho =>
    have hD := pows_eq W.p (size W n)
    have g := jump_sound hW hm hP _ _ _ _ (Int.natCast_nonneg _) ho
    rw [hD] at h hq0 g
    obtain ⟨n₁, p₁, e₁⟩ := g.2 n (n / W.p ^ (12 * 2 ^ size W n)) (Nat.le_of_not_lt hq0) (by
      exact_mod_cast (Nat.mod_add_div n (W.p ^ (12 * 2 ^ size W n))).symm) hp
    have e₂ : (o.v + ((o.M * W.p ^ o.e * (n / W.p ^ (12 * 2 ^ size W n)) : Nat) : Int)).toNat = n₁ := by
      rw [show o.v + ((o.M * W.p ^ o.e * (n / W.p ^ (12 * 2 ^ size W n)) : Nat) : Int) = n₁ by rw [e₁]; push_cast; grind]
      exact Int.toNat_natCast _
    rw [e₂] at h
    exact ih _ _ _ _ h p₁

end TM.RadixWalk

#print axioms TM.RadixWalk.run_sound
