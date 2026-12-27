import TM.MixedWalk

/-!
# Walks on a number that can also fall, many passes at once

The walks of `TM/MixedWalk.lean`, for passes that may make the number smaller, such as `k ↦ k/2`.  There one comparison with the start
is enough to see that every pass of a jump finds a number as large as it needs; here the comparison is made at every pass, on the digits
at hand: a pass comes to `v + M 2^e h` with `h ≥ 2^gap` the unread high part, which is at least `v` and at least `v + M 2^(e + gap)`.
-/

namespace TM.FallWalk

open TM.MixedWalk (Walk shr shl low two_pos)

variable {σ : Type}

/-- The high part of a number that a jump leaves unread has more than this many digits. -/
abbrev gap : Nat := 39

/-- The passes of `W` hand on `P`. -/
def Rule (W : Walk σ) (P : σ → Nat → Prop) : Prop :=
  ∀ s q r s' a, r < 2 ^ W.bits s → W.need s ≤ 2 ^ W.bits s * q + r → W.nxt s r = some (s', a) → P s (2 ^ W.bits s * q + r) →
    ∃ n' : Nat, P s' n' ∧ (n' : Int) = W.mul s * q + a

/-- The outcome of passes that read digits below `2^K` only: from `v + 2^K h` to `v' + M 2^e h`, for `h ≥ 2^gap + g`. -/
structure Out (σ : Type) where
  s : σ
  v : Int
  M : Nat
  e : Nat

def Good (P : σ → Nat → Prop) (g K : Nat) (s : σ) (v : Int) (o : Out σ) : Prop :=
  0 < o.M ∧ ∀ n h : Nat, 2 ^ gap + g ≤ h → (n : Int) = v + 2 ^ K * h → P s n → ∃ n' : Nat, P o.s n' ∧ (n' : Int) = o.v + o.M * (2 ^ o.e * h)

/-- One pass after the other, while there are digits. -/
@[specialize W] def base (W : Walk σ) : Nat → Out σ → Option (Out σ)
  | 0, o => some o
  | f + 1, o =>
    if W.bits o.s ≤ o.e then
      if (W.need o.s : Int) ≤ o.v ∨ (W.need o.s : Int) ≤ o.v + ((o.M <<< (o.e + gap) : Nat) : Int) then
        let q := o.v >>> W.bits o.s
        let m := W.mul o.s
        let e := o.e - W.bits o.s
        match W.nxt o.s (o.v - q <<< W.bits o.s).toNat with
        | none => none
        | some (s, a) => base W f ⟨s, m * q + a, m * o.M, e⟩
      else none
    else some o

/-- The passes on the last `12 · 2^t` digits, from `v ≥ 0`. -/
@[specialize W] def jump (W : Walk σ) : Nat → σ → Int → Option (Out σ)
  | 0, s, v => base W 12 ⟨s, v, 1, 12⟩
  | t + 1, s, v =>
    let K := 12 * 2 ^ t
    let q := v >>> K
    match jump W t s (v - q <<< K) with
    | none => none
    | some o =>
      let v := o.v + (o.M * q) <<< o.e
      let q := v >>> K
      if -1 ≤ q then
        match jump W t o.s (v - q <<< K) with
        | none => none
        | some o' => some ⟨o'.s, o'.v + (o'.M * q) <<< o'.e, o.M * o'.M, o.e + o'.e⟩
      else none

/-- The largest jump that leaves more than `gap + 1` digits unread. -/
def size (n : Nat) : Nat := ((n.log2 - gap - 1) / 12).log2

/-- Jumps on whole numbers, as large as the number allows, until it is at least `2^B`; at most `f` jumps. -/
@[specialize W] def run (W : Walk σ) (B : Nat) : Nat → σ → Nat → Option (σ × Nat)
  | 0, _, _ => none
  | f + 1, s, n =>
    if B ≤ n.log2 then some (s, n) else
    let t := size n
    let K := 12 * 2 ^ t
    let q := n >>> K
    if q < 2 ^ gap + t then none else
    match jump W t s (n - q <<< K : Nat) with
    | none => none
    | some o => run W B f o.s (o.v + ((o.M * q) <<< o.e : Nat)).toNat

/-! ## Proofs -/

variable {W : Walk σ} {P : σ → Nat → Prop}

theorem base_sound (hm : ∀ s, 0 < W.mul s) (hP : Rule W P) (g K : Nat) (s₀ : σ) (v₀ : Int) :
    ∀ (f : Nat) (o o' : Out σ), Good P g K s₀ v₀ o → base W f o = some o' → Good P g K s₀ v₀ o' := by
  intro f
  induction f with
  | zero => intro o o' h e; cases e; exact h
  | succ f ih =>
    intro o o' h e
    unfold base at e
    split at e
    case isFalse => cases e; exact h
    rename_i hb
    split at e
    case isFalse => cases e
    rename_i hd
    simp only [low] at e
    split at e
    · cases e
    next s a hn =>
    refine ih _ _ ⟨Nat.mul_pos (hm _) h.1, ?_⟩ e
    intro n k h0 hk hp
    obtain ⟨n₁, p₁, e₁⟩ := h.2 n k h0 hk hp
    have hr0 := Int.emod_nonneg o.v (Int.ne_of_gt (two_pos (W.bits o.s)))
    have hr1 := Int.emod_lt_of_pos o.v (two_pos (W.bits o.s))
    have hd' := Int.mul_ediv_add_emod o.v (2 ^ W.bits o.s)
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hr0
    rw [hr] at hr1 hd' hn
    have hneed : W.need o.s ≤ n₁ := by
      have hh : (0 : Int) ≤ ((o.M * 2 ^ o.e * (k - 2 ^ gap) : Nat) : Int) := Int.natCast_nonneg _
      have h2 : (n₁ : Int) = o.v + ((o.M <<< (o.e + gap) : Nat) : Int) + ((o.M * 2 ^ o.e * (k - 2 ^ gap) : Nat) : Int) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 ^ gap := ⟨k - 2 ^ gap, by omega⟩
        rw [e₁, Nat.shiftLeft_eq, Nat.add_sub_cancel, Nat.pow_add]
        generalize 2 ^ gap = G
        push_cast; grind
      have h3 : (0 : Int) ≤ ((o.M <<< (o.e + gap) : Nat) : Int) := Int.natCast_nonneg _
      omega
    have he : (2 : Int) ^ o.e = 2 ^ W.bits o.s * 2 ^ (o.e - W.bits o.s) := by rw [← Int.pow_add]; congr 1; omega
    have hr2 : r < 2 ^ W.bits o.s := by exact_mod_cast hr1
    have e₂ : (n₁ : Int) = 2 ^ W.bits o.s * (o.v / 2 ^ W.bits o.s + o.M * (2 ^ (o.e - W.bits o.s) * k)) + r := by
      rw [e₁, he]; grind
    have hq : 0 ≤ o.v / 2 ^ W.bits o.s + o.M * (2 ^ (o.e - W.bits o.s) * k) := by
      rcases Int.lt_or_le (o.v / 2 ^ W.bits o.s + o.M * (2 ^ (o.e - W.bits o.s) * k)) 0 with hc | hc
      · have := Int.mul_le_mul_of_nonneg_left (show o.v / 2 ^ W.bits o.s + o.M * (2 ^ (o.e - W.bits o.s) * k) ≤ -1 by omega)
          (Int.le_of_lt (two_pos (W.bits o.s)))
        omega
      · exact hc
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le hq
    rw [hq] at e₂
    have e₃ : n₁ = 2 ^ W.bits o.s * q + r := by exact_mod_cast e₂
    rw [Int.toNat_natCast] at hn
    subst e₃
    obtain ⟨n', p', e'⟩ := hP o.s q r s a hr2 hneed hn p₁
    refine ⟨n', p', ?_⟩
    simp only [shr]
    rw [e', ← hq]
    push_cast
    grind

theorem Good.comp {g K : Nat} {s : σ} {v : Int} {o o' : Out σ} (hv : 0 ≤ v) (h : Good P g K s (v % 2 ^ K) o)
    (hV : -1 ≤ (o.v + o.M * (v / 2 ^ K) * 2 ^ o.e) / 2 ^ K) (h' : Good P g K o.s ((o.v + o.M * (v / 2 ^ K) * 2 ^ o.e) % 2 ^ K) o') :
    Good P (g + 1) (K + K) s v ⟨o'.s, o'.v + o'.M * ((o.v + o.M * (v / 2 ^ K) * 2 ^ o.e) / 2 ^ K) * 2 ^ o'.e, o.M * o'.M, o.e + o'.e⟩ := by
  refine ⟨Nat.mul_pos h.1 h'.1, ?_⟩
  intro n k h0 hk hp
  have tp := two_pos K
  have d1 := Int.mul_ediv_add_emod v (2 ^ K)
  rw [Int.pow_add] at hk
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (Int.ediv_nonneg hv (Int.le_of_lt tp))
  obtain ⟨n₁, p₁, e₁⟩ := h.2 n (q + 2 ^ K * k) (Nat.le_trans (Nat.le_of_succ_le h0) (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos K)) (Nat.le_add_left _ _)))
    (by push_cast; rw [← hq]; grind) hp
  generalize hV' : o.v + o.M * (v / 2 ^ K) * 2 ^ o.e = V at *
  have d2 := Int.mul_ediv_add_emod V (2 ^ K)
  have h1 : 0 < 2 ^ gap := Nat.two_pow_pos _
  have hb : k ≤ o.M * (2 ^ o.e * k) := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) (Nat.le_mul_of_pos_left _ h.1)
  obtain ⟨q', hq'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ V / 2 ^ K + ((o.M * (2 ^ o.e * k) : Nat) : Int) by omega)
  have e₂ : (n₁ : Int) = V + 2 ^ K * ((o.M * (2 ^ o.e * k) : Nat) : Int) := by rw [e₁, ← hV', hq]; push_cast; grind
  obtain ⟨n₂, p₂, e₃⟩ := h'.2 n₁ q' (by omega) (by rw [← hq', e₂]; grind) p₁
  refine ⟨n₂, p₂, ?_⟩
  rw [e₃, ← hq']
  simp only [Int.pow_add]
  push_cast
  grind

theorem jump_sound (hm : ∀ s, 0 < W.mul s) (hP : Rule W P) :
    ∀ (t : Nat) (s : σ) (v : Int) (o : Out σ), 0 ≤ v → jump W t s v = some o → Good P t (12 * 2 ^ t) s v o := by
  intro t
  induction t with
  | zero =>
    intro s v o _ h
    refine base_sound hm hP 0 _ s v 12 ⟨s, v, 1, 12⟩ o ⟨Nat.one_pos, ?_⟩ h
    intro n k _ hk hp
    exact ⟨n, hp, by rw [hk]; simp only [Nat.pow_zero, Nat.mul_one]; push_cast; grind⟩
  | succ t ih =>
    intro s v o hv h
    simp only [jump, low] at h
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
    simp only [shr, shl] at h₂ hV ⊢
    rw [show 12 * 2 ^ (t + 1) = 12 * 2 ^ t + 12 * 2 ^ t by omega]
    exact Good.comp hv (ih _ _ _ (Int.emod_nonneg _ (Int.ne_of_gt (two_pos _))) h₁) hV
      (ih _ _ _ (Int.emod_nonneg _ (Int.ne_of_gt (two_pos _))) h₂)

theorem run_sound (hm : ∀ s, 0 < W.mul s) (hP : Rule W P) (B : Nat) :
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
    generalize hK : 12 * 2 ^ size n = K at *
    have g := jump_sound hm hP _ _ _ _ (Int.natCast_nonneg _) ho
    rw [hK] at g
    have hl : (n >>> K) <<< K ≤ n := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; exact Nat.div_mul_le_self _ _
    obtain ⟨n₁, p₁, e₁⟩ := g.2 n (n >>> K) (Nat.le_of_not_lt hq0) (by
      rw [Int.ofNat_sub hl, Nat.shiftLeft_eq]; push_cast; grind) hp
    have e₂ : (o.v + ((((o.M * (n >>> K)) <<< o.e : Nat)) : Int)).toNat = n₁ := by
      rw [Nat.shiftLeft_eq, show o.v + ((o.M * (n >>> K) * 2 ^ o.e : Nat) : Int) = n₁ by rw [e₁]; push_cast; grind]
      exact Int.toNat_natCast _
    rw [e₂] at h
    exact ih _ _ _ _ h p₁

end TM.FallWalk

#print axioms TM.FallWalk.run_sound
