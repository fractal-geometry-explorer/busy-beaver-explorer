/-!
# Walks on a growing number with several kinds of passes, many passes at once

Some machines run in passes on a number `n` and a small state `s` (a kind of tail word, with a small counter in it).  In state `s` a pass
reads the last `b` binary digits of `n`, where `b` and the multiplier `p` depend on the state:

    (s, 2^b q + r)  ↦  (s', p q + a),      with s' and a looked up by s and r,

for instance `n ↦ 3n/2` in one state and `n ↦ 9n/8` in the others (`Walk`).  The numbers `a` may be negative.  The pass may need `n` to be
at least `need s`; below that the machine can do something else.

`jump` makes the passes that read at most `2^t` blocks of 48 digits, by halving, on numbers reduced to the digits that matter
(`jump_sound`), and `run` puts such jumps one after the other (`run_sound`).  A number of `L` digits needs about `log L` products of that
length for passes that use up all its digits.  `P s n` is any property that a pass hands on, e.g. "the machine comes to the tape given by
`s` and `n`".  Since a pass never makes `n` smaller, one comparison with the largest `need` of a jump is enough (`Rule`).

`TM.ResidueWalk` is the case of one kind of pass, for any base.
-/

namespace TM.MixedWalk

structure Walk (σ : Type) where
  /-- binary digits read by a pass -/
  bits : σ → Nat
  /-- the multiplier -/
  mul : σ → Nat
  /-- the next state and what is added, by the state and the digits read -/
  nxt : σ → Nat → Option (σ × Int)
  /-- the smallest number for which the rule holds -/
  need : σ → Nat

variable {σ : Type}

/-- The passes of `W` hand on `P`, and never make the number smaller. -/
def Rule (W : Walk σ) (P : σ → Nat → Prop) : Prop :=
  ∀ s q r s' a, r < 2 ^ W.bits s → W.need s ≤ 2 ^ W.bits s * q + r → W.nxt s r = some (s', a) → P s (2 ^ W.bits s * q + r) →
    ∃ n' : Nat, P s' n' ∧ (n' : Int) = W.mul s * q + a ∧ 2 ^ W.bits s * q + r ≤ n'

/-- The outcome of passes that read digits below `2^K` only: from `v + 2^K h` to `v' + M 2^e h`, if the number is at least `N`. -/
structure Out (σ : Type) where
  s : σ
  v : Int
  M : Nat
  e : Nat
  N : Nat

def Good (P : σ → Nat → Prop) (K : Nat) (s : σ) (v : Int) (o : Out σ) : Prop :=
  ∀ n h : Nat, (n : Int) = v + 2 ^ K * h → o.N ≤ n → P s n →
    ∃ n' : Nat, P o.s n' ∧ (n' : Int) = o.v + o.M * (2 ^ o.e * h) ∧ n ≤ n'

/-- One pass after the other, while there are digits. -/
@[specialize W] def base (W : Walk σ) : Nat → Out σ → Option (Out σ)
  | 0, o => some o
  | f + 1, o =>
    if W.bits o.s ≤ o.e then
      let q := o.v >>> W.bits o.s
      match W.nxt o.s (o.v - q <<< W.bits o.s).toNat with
      | none => none
      | some (s, a) => base W f ⟨s, W.mul o.s * q + a, W.mul o.s * o.M, o.e - W.bits o.s, max o.N (W.need o.s)⟩
    else some o

/-- The passes on the last `48 · 2^t` digits. -/
@[specialize W] def jump (W : Walk σ) : Nat → σ → Int → Option (Out σ)
  | 0, s, v => base W 48 ⟨s, v, 1, 48, 0⟩
  | t + 1, s, v =>
    let K := 48 * 2 ^ t
    let q := v >>> K
    match jump W t s (v - q <<< K) with
    | none => none
    | some o =>
      let v := o.v + (o.M * q) <<< o.e
      let q := v >>> K
      match jump W t o.s (v - q <<< K) with
      | none => none
      | some o' => some ⟨o'.s, o'.v + (o'.M * q) <<< o'.e, o.M * o'.M, o.e + o'.e, max o.N o'.N⟩

/-- Jumps of the sizes `ts`, on whole numbers. -/
@[specialize W] def run (W : Walk σ) : List Nat → σ → Nat → Option (σ × Nat)
  | [], s, n => some (s, n)
  | t :: ts, s, n =>
    let K := 48 * 2 ^ t
    let q := n >>> K
    match jump W t s (n - q <<< K : Nat) with
    | none => none
    | some o => if o.N ≤ n then run W ts o.s (o.v + ((o.M * q) <<< o.e : Nat)).toNat else none

/-! ## Proofs -/

theorem shr (v : Int) (K : Nat) : v >>> K = v / 2 ^ K := by
  rw [Int.shiftRight_eq_div_pow]; norm_cast

theorem shl (v : Int) (K : Nat) : v <<< K = v * 2 ^ K := by
  rw [Int.shiftLeft_eq]

theorem low (v : Int) (K : Nat) : v - (v >>> K) <<< K = v % 2 ^ K := by
  rw [shr, shl]
  have := Int.mul_ediv_add_emod v (2 ^ K)
  rw [Int.mul_comm] at this
  omega

theorem two_pos (K : Nat) : (0 : Int) < 2 ^ K := Int.pow_pos (by decide)

variable {W : Walk σ} {P : σ → Nat → Prop}

theorem base_sound (hP : Rule W P) (K : Nat) (s₀ : σ) (v₀ : Int) : ∀ (f : Nat) (o o' : Out σ), Good P K s₀ v₀ o → base W f o = some o' →
    Good P K s₀ v₀ o' := by
  intro f
  induction f with
  | zero => intro o o' h e; cases e; exact h
  | succ f ih =>
    intro o o' h e
    unfold base at e
    split at e
    · next hb =>
      simp only [low] at e
      split at e
      · cases e
      · next s a hn =>
        refine ih _ _ ?_ e
        intro n k hk hN hp
        obtain ⟨n₁, p₁, e₁, l₁⟩ := h n k hk (by simp only at hN; omega) hp
        have hr0 := Int.emod_nonneg o.v (Int.ne_of_gt (two_pos (W.bits o.s)))
        have hr1 := Int.emod_lt_of_pos o.v (two_pos (W.bits o.s))
        have hd := Int.mul_ediv_add_emod o.v (2 ^ W.bits o.s)
        obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hr0
        rw [hr] at hr1 hd hn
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
        obtain ⟨n', p', e', l'⟩ := hP o.s q r s a hr2 (by simp only at hN; omega) hn p₁
        refine ⟨n', p', ?_, by omega⟩
        simp only [shr]
        rw [e', ← hq]
        push_cast
        grind
    · cases e; exact h

theorem Good.comp {K : Nat} {s : σ} {v : Int} {o o' : Out σ} (h : Good P K s (v % 2 ^ K) o)
    (h' : Good P K o.s ((o.v + o.M * (v / 2 ^ K) * 2 ^ o.e) % 2 ^ K) o') :
    Good P (K + K) s v ⟨o'.s, o'.v + o'.M * ((o.v + o.M * (v / 2 ^ K) * 2 ^ o.e) / 2 ^ K) * 2 ^ o'.e, o.M * o'.M, o.e + o'.e, max o.N o'.N⟩ := by
  intro n k hk hN hp
  simp only at hN
  have tp := two_pos K
  have d1 := Int.mul_ediv_add_emod v (2 ^ K)
  have r1 := Int.emod_lt_of_pos v tp
  rw [Int.pow_add] at hk
  -- the high part of the start
  have hq : 0 ≤ v / 2 ^ K + 2 ^ K * k := by
    rcases Int.lt_or_le (v / 2 ^ K + 2 ^ K * k) 0 with hc | hc
    · have := Int.mul_le_mul_of_nonneg_left (show v / 2 ^ K + 2 ^ K * (k : Int) ≤ -1 by omega) (Int.le_of_lt tp)
      grind
    · exact hc
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le hq
  obtain ⟨n₁, p₁, e₁, l₁⟩ := h n q (by rw [← hq]; grind) (by omega) hp
  generalize hV : o.v + o.M * (v / 2 ^ K) * 2 ^ o.e = V at *
  have d2 := Int.mul_ediv_add_emod V (2 ^ K)
  have r2 := Int.emod_lt_of_pos V tp
  have e₂ : (n₁ : Int) = V + 2 ^ K * (o.M * (2 ^ o.e * k)) := by rw [e₁, ← hq, ← hV]; grind
  have hq' : 0 ≤ V / 2 ^ K + o.M * (2 ^ o.e * k) := by
    rcases Int.lt_or_le (V / 2 ^ K + o.M * (2 ^ o.e * k)) 0 with hc | hc
    · have := Int.mul_le_mul_of_nonneg_left (show V / 2 ^ K + o.M * (2 ^ o.e * (k : Int)) ≤ -1 by omega) (Int.le_of_lt tp)
      grind
    · exact hc
  obtain ⟨q', hq'⟩ := Int.eq_ofNat_of_zero_le hq'
  obtain ⟨n₂, p₂, e₃, l₂⟩ := h' n₁ q' (by rw [← hq']; grind) (by omega) p₁
  refine ⟨n₂, p₂, ?_, by omega⟩
  rw [e₃, ← hq']
  simp only [Int.pow_add]
  push_cast
  grind

theorem jump_sound (hP : Rule W P) : ∀ (t : Nat) (s : σ) (v : Int) (o : Out σ), jump W t s v = some o → Good P (48 * 2 ^ t) s v o := by
  intro t
  induction t with
  | zero =>
    intro s v o h
    refine base_sound hP _ s v 48 ⟨s, v, 1, 48, 0⟩ o ?_ h
    intro n k hk _ hp
    exact ⟨n, hp, by rw [hk]; simp only [Nat.pow_zero, Nat.mul_one]; push_cast; grind, Nat.le_refl _⟩
  | succ t ih =>
    intro s v o h
    simp only [jump, low] at h
    split at h
    · cases h
    · next o₁ h₁ =>
      split at h
      · cases h
      · next o₂ h₂ =>
        cases h
        simp only [shr, shl] at h₂ ⊢
        rw [show 48 * 2 ^ (t + 1) = 48 * 2 ^ t + 48 * 2 ^ t by omega]
        exact (ih _ _ _ h₁).comp (ih _ _ _ h₂)

theorem run_sound (hP : Rule W P) : ∀ (ts : List Nat) (s : σ) (n : Nat) (s' : σ) (n' : Nat), run W ts s n = some (s', n') → P s n →
    P s' n' ∧ n ≤ n' := by
  intro ts
  induction ts with
  | nil => intro s n s' n' h hp; cases h; exact ⟨hp, Nat.le_refl _⟩
  | cons t ts ih =>
    intro s n s' n' h hp
    simp only [run] at h
    split at h
    · cases h
    · next o ho =>
      split at h
      · next hN =>
        generalize hK : 48 * 2 ^ t = K at *
        have g := jump_sound hP _ _ _ _ ho
        rw [hK] at g
        have hl : (n >>> K) <<< K ≤ n := by
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; exact Nat.div_mul_le_self _ _
        obtain ⟨n₁, p₁, e₁, l₁⟩ := g n (n >>> K) (by
          rw [Int.ofNat_sub hl, Nat.shiftLeft_eq]; push_cast; grind) hN hp
        have e₂ : (o.v + ((((o.M * (n >>> K)) <<< o.e : Nat)) : Int)).toNat = n₁ := by
          rw [Nat.shiftLeft_eq, show o.v + ((o.M * (n >>> K) * 2 ^ o.e : Nat) : Int) = n₁ by rw [e₁]; push_cast; grind]
          exact Int.toNat_natCast _
        rw [e₂] at h
        obtain ⟨p₂, l₂⟩ := ih _ _ _ _ h p₁
        exact ⟨p₂, by omega⟩
      · cases h

end TM.MixedWalk
