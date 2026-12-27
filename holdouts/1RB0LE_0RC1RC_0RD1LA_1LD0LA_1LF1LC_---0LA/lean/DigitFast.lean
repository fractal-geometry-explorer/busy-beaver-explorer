import DMMap

/-!
# Many digit passes at once

The run comes back to the states `B a 0 b d`, written `F a b d` here.  Two things happen between them.

* **Digits** (`mic`).  While b > 0, the machine reads b in base 3 from the lowest digit.  One micro step reads one digit:
  from `F a b d`, or from the middle of a pass, `A_pos a k 0 m`.  It takes x (b or k) to about x/3, a to a ± 1, and adds a
  multiple of x to d.  So s micro steps depend only on `x mod 3^s`, once a ≥ s (`Blk`): if x goes to x', then x + 3^s c
  goes to x' + c, and d gains E c more.  `blk` makes 32 * 2^t micro steps by halving.
* **Turns** (`turn`).  When b = 0 the machine compares a with d and starts again with a new b, or halts.

`far n` makes n turns.  `far_sound`: they are steps of the machine.  `time_floor`: from `F a b d` the machine runs for at
least b² more steps.  The long evaluation is in `DigitLong.lean`.
-/

set_option autoImplicit false

namespace H133227

open TM DM

/-- The machine goes from one state of the map to another. -/
def To (s s' : State) : Prop := ∃ n, steps n (enc s) = some (enc s')

theorem To.refl (s : State) : To s s := ⟨0, rfl⟩

theorem To.trans {s t u : State} : To s t → To t u → To s u
  | ⟨_, h⟩, ⟨_, h'⟩ => ⟨_, steps_seq _ h h'⟩

theorem To.next {s t : State} (h : next s = some t) : To s t := by
  have hs := step_enc s
  rw [h] at hs
  obtain ⟨c, ⟨n, hn⟩, rfl⟩ := hs
  exact ⟨n + 1, hn⟩

theorem To.cons {s t u : State} (h : DM.next s = some t) (h' : To t u) : To s u := (To.next h).trans h'

theorem To.cast {s t t' : State} (h : To s t) (e : t = t') : To s t' := e ▸ h

/-! ## Digits -/

/-- The state before a micro step: the start of a pass (`true`) or inside one. -/
def St3 (f : Bool) (x a d : Nat) : State := if f then .B a 0 x d else .A_pos a x 0 d

theorem drain_to (a : Nat) : ∀ b k d : Nat, To (.B a k b d) (.B a (k + b) 0 (d + 2 * b))
  | 0, k, d => To.refl _
  | b + 1, k, d => (To.cons (by rfl) (drain_to a b (k + 1) (d + 2))).cast (by congr 1 <;> omega)

theorem count3 (a : Nat) : ∀ j k q m : Nat, To (.A_pos a (k + 3 * j) q m) (.A_pos a k (q + j) m)
  | 0, k, q, m => To.refl _
  | j + 1, k, q, m => by
    have h : DM.next (.A_pos a (k + 3 * j + 3) q m) = some (.A_pos a (k + 3 * j) (q + 1) m) := by rfl
    exact (To.cons h (count3 a j k (q + 1) m)).cast (by congr 1; omega)

/-- A digit 2. -/
theorem digit2 (a j m : Nat) : To (.A_pos a (2 + 3 * j) 0 m) (St3 true j (a + 1) m) :=
  (count3 a j 2 0 m).trans (To.cons (by rfl) (To.cons (by rfl)
    ((To.next (s := .D1 (a + 2) (0 + j) m) (by rfl)).cast (by simp only [St3, ite_true]; congr 1; omega))))

/-- A digit 0 (a > 0). -/
theorem digit0 (a j m : Nat) : To (.A_pos (a + 1) (0 + 3 * j) 0 m) (St3 true j a (m + 2)) := by
  refine (count3 (a + 1) j 0 0 m).trans ?_
  rcases a with _ | a
  · refine To.cons (t := .D1 1 (0 + j) (m + 2)) ?_ ((To.next (by rfl)).cast ?_)
    · cases h : 0 + j <;> rfl
    · simp only [St3, ite_true]; congr 1; omega
  · refine To.cons (t := .D1 (a + 2) (0 + j) (m + 2)) ?_ ((To.next (by rfl)).cast ?_)
    · cases h : 0 + j <;> rfl
    · simp only [St3, ite_true]; congr 1; omega

/-- A digit 1 (a > 0). -/
theorem digit1 (a j m : Nat) : To (.A_pos (a + 1) (1 + 3 * j) 0 m) (St3 false j a (m + 2 * j + 3)) :=
  (count3 (a + 1) j 1 0 m).trans
    ((To.next (by rfl)).cast (by simp only [St3, Bool.false_eq_true, ite_false]; congr 1 <;> omega))

/-- A digit 1 with a = 0. -/
theorem digit1z (j m : Nat) : To (.A_pos 0 (1 + 3 * j) 0 m) (St3 true j 0 m) :=
  (count3 0 j 1 0 m).trans (To.cons (t := .D1 1 (0 + j) m) (by rfl)
    ((To.next (by rfl)).cast (by simp only [St3, ite_true]; congr 1; omega)))

/-- The start of a pass. -/
theorem fresh (a b d : Nat) : To (St3 true (b + 1) a d) (St3 false b a (d + 2 * b + 5)) := by
  simp only [St3, Bool.false_eq_true, ite_true, ite_false]
  refine (drain_to a (b + 1) 0 d).trans ((To.next (s := .B a (0 + (b + 1)) 0 _) (t := .A_pos a b 0 _) ?_).cast (by congr 1))
  rw [Nat.zero_add]; rfl

/-- `n` micro steps on small numbers.  `A` is twice the number of times a went up, `D` what d gained, `E` what d gains
for each unit that x has more, in units of 3^(micro steps to go). -/
def mic : Nat → Bool → Nat → Nat → Nat → Nat → Option (Bool × Nat × Nat × Nat × Nat)
  | 0, f, x, A, D, E => some (f, x, A, D, E)
  | n + 1, true, x, A, D, E =>
    if x = 0 then none
    else
      let q := x / 3
      let r := x % 3
      if r = 0 then mic n true (q - 1) (A + 2) (D + 2 * x + 3) (3 * E + 6)
      else if r = 1 then mic n true q A (D + 2 * x + 5) (3 * E + 6)
      else mic n false q A (D + 2 * x + 2 * q + 6) (3 * E + 8)
  | n + 1, false, x, A, D, E =>
    let q := x / 3
    let r := x % 3
    if r = 0 then mic n true q A (D + 2) (3 * E)
    else if r = 1 then mic n false q A (D + 2 * q + 3) (3 * E + 2)
    else mic n true q (A + 2) D (3 * E)

/-- What a block of `s` micro steps does, whatever the higher digits, a and d are. -/
def Blk (s : Nat) (f : Bool) (x : Nat) (r : Bool × Nat × Nat × Nat × Nat) : Prop :=
  ∀ c a d, To (St3 f (x + 3 ^ s * c) (a + s) d) (St3 r.1 (r.2.1 + c) (a + r.2.2.1) (d + r.2.2.2.1 + r.2.2.2.2 * c))

theorem St3_congr {f : Bool} {x x' a a' d d' : Nat} (hx : x = x') (ha : a = a') (hd : d = d') :
    St3 f x a d = St3 f x' a' d' := by rw [hx, ha, hd]

theorem mic_sound : ∀ (n : Nat) (f : Bool) (x A D E : Nat) {r : Bool × Nat × Nat × Nat × Nat},
    mic n f x A D E = some r → ∀ c a d,
      To (St3 f (x + 3 ^ n * c) (a + n + A) (d + D + E * (3 ^ n * c)))
        (St3 r.1 (r.2.1 + c) (a + r.2.2.1) (d + r.2.2.2.1 + r.2.2.2.2 * c))
  | 0, f, x, A, D, E, r, h, c, a, d => by
    simp only [mic, Option.some.injEq] at h
    subst h
    exact (To.refl _).cast (by simp only [Nat.pow_zero, Nat.one_mul, Nat.add_zero])
  | n + 1, true, x, A, D, E, r, h, c, a, d => by
    have e3 : 3 ^ (n + 1) * c = 3 * (3 ^ n * c) := by rw [Nat.pow_succ, Nat.mul_comm (3 ^ n) 3, Nat.mul_assoc]
    rw [e3]
    generalize hC : 3 ^ n * c = C
    have eE : E * (3 * C) = 3 * (E * C) := Nat.mul_left_comm _ _ _
    simp only [mic] at h
    split at h
    · cases h
    · next h0 =>
      obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      have hf := fresh (a + (n + 1) + A) (y + 3 * C) (d + D + E * (3 * C))
      split at h
      · next h1 =>
        have ih := mic_sound n _ _ _ _ _ h c a d
        rw [hC] at ih
        have hd := digit2 (a + (n + 1) + A) ((y + 1) / 3 - 1 + C) (d + D + E * (3 * C) + 2 * (y + 3 * C) + 5)
        refine ((To.refl _).cast (St3_congr (by omega) rfl rfl)).trans (hf.trans (((To.refl _).cast ?_).trans (hd.trans
          (((To.refl _).cast (St3_congr rfl (by omega) ?_)).trans ih))))
        · simp only [St3, Bool.false_eq_true, ite_false]; congr 1; omega
        · rw [Nat.add_mul, eE, Nat.mul_assoc]; omega
      · split at h
        · next h1 h2 =>
          have ih := mic_sound n _ _ _ _ _ h c a d
          rw [hC] at ih
          have hd := digit0 (a + n + A) ((y + 1) / 3 + C) (d + D + E * (3 * C) + 2 * (y + 3 * C) + 5)
          refine ((To.refl _).cast (St3_congr (by omega) rfl rfl)).trans (hf.trans (((To.refl _).cast ?_).trans (hd.trans
            (((To.refl _).cast (St3_congr rfl (by omega) ?_)).trans ih))))
          · simp only [St3, Bool.false_eq_true, ite_false]; congr 1 <;> omega
          · rw [Nat.add_mul, eE, Nat.mul_assoc]; omega
        · next h1 h2 =>
          have ih := mic_sound n _ _ _ _ _ h c a d
          rw [hC] at ih
          have hd := digit1 (a + n + A) ((y + 1) / 3 + C) (d + D + E * (3 * C) + 2 * (y + 3 * C) + 5)
          refine ((To.refl _).cast (St3_congr (by omega) rfl rfl)).trans (hf.trans (((To.refl _).cast ?_).trans (hd.trans
            (((To.refl _).cast (St3_congr rfl (by omega) ?_)).trans ih))))
          · simp only [St3, Bool.false_eq_true, ite_false]; congr 1 <;> omega
          · rw [Nat.add_mul, eE, Nat.mul_assoc]; omega
  | n + 1, false, x, A, D, E, r, h, c, a, d => by
    have e3 : 3 ^ (n + 1) * c = 3 * (3 ^ n * c) := by rw [Nat.pow_succ, Nat.mul_comm (3 ^ n) 3, Nat.mul_assoc]
    rw [e3]
    generalize hC : 3 ^ n * c = C
    have eE : E * (3 * C) = 3 * (E * C) := Nat.mul_left_comm _ _ _
    simp only [mic] at h
    split at h
    · next h1 =>
      have ih := mic_sound n _ _ _ _ _ h c a d
      rw [hC] at ih
      have hd := digit0 (a + n + A) (x / 3 + C) (d + D + E * (3 * C))
      refine ((To.refl _).cast ?_).trans (hd.trans (((To.refl _).cast (St3_congr rfl (by omega) ?_)).trans ih))
      · simp only [St3, Bool.false_eq_true, ite_false]; congr 1 <;> omega
      · rw [eE, Nat.mul_assoc]; omega
    · split at h
      · next h1 h2 =>
        have ih := mic_sound n _ _ _ _ _ h c a d
        rw [hC] at ih
        have hd := digit1 (a + n + A) (x / 3 + C) (d + D + E * (3 * C))
        refine ((To.refl _).cast ?_).trans (hd.trans (((To.refl _).cast (St3_congr rfl (by omega) ?_)).trans ih))
        · simp only [St3, Bool.false_eq_true, ite_false]; congr 1 <;> omega
        · rw [Nat.add_mul, eE, Nat.mul_assoc]; omega
      · next h1 h2 =>
        have ih := mic_sound n _ _ _ _ _ h c a d
        rw [hC] at ih
        have hd := digit2 (a + (n + 1) + A) (x / 3 + C) (d + D + E * (3 * C))
        refine ((To.refl _).cast ?_).trans (hd.trans (((To.refl _).cast (St3_congr rfl (by omega) ?_)).trans ih))
        · simp only [St3, Bool.false_eq_true, ite_false]; congr 1; omega
        · rw [eE, Nat.mul_assoc]

/-! ## Halving -/

/-- The number of micro steps of a block, from the powers of 3 it uses. -/
def size : List Nat → Nat
  | [] => 32
  | _ :: ps => 2 * size ps

def Good : List Nat → Prop
  | [] => True
  | p :: ps => p = 3 ^ size ps ∧ Good ps

/-- Two blocks after each other.  Each works on its low digits, with a 2 put in front of them. -/
def blk : List Nat → Bool → Nat → Option (Bool × Nat × Nat × Nat × Nat)
  | [], f, x => mic 32 f x 0 0 0
  | p :: ps, f, x =>
    let q := x / p
    if q < 2 then none
    else
      match blk ps f (x % p + 2 * p) with
      | none => none
      | some (f₁, x₁, A₁, D₁, E₁) =>
        let y := x₁ + (q - 2)
        let q' := y / p
        if q' < 2 then none
        else
          match blk ps f₁ (y % p + 2 * p) with
          | none => none
          | some (f₂, x₂, A₂, D₂, E₂) =>
            some (f₂, x₂ + (q' - 2), A₁ + A₂, D₁ + E₁ * (q - 2) + D₂ + E₂ * (q' - 2), E₁ * p + E₂)

theorem cut {x p : Nat} (h : ¬ x / p < 2) : x = x % p + 2 * p + p * (x / p - 2) := by
  have h₁ := Nat.mod_add_div x p
  obtain ⟨k, hk⟩ : ∃ k, x / p = k + 2 := ⟨x / p - 2, by omega⟩
  rw [hk] at h₁ ⊢
  rw [Nat.mul_add] at h₁
  rw [Nat.add_sub_cancel]
  omega

theorem blk_sound : ∀ (ps : List Nat), Good ps → ∀ (f : Bool) (x : Nat) {r : Bool × Nat × Nat × Nat × Nat},
    blk ps f x = some r → Blk (size ps) f x r
  | [], _, f, x, r, h => by
    intro c a d
    have := mic_sound 32 f x 0 0 0 h c a d
    simpa only [size, Nat.add_zero, Nat.zero_mul] using this
  | p :: ps, ⟨hp, hps⟩, f, x, r, h => by
    intro C a d
    simp only [blk] at h
    split at h
    · cases h
    next hq =>
    split at h
    · cases h
    next f₁ x₁ A₁ D₁ E₁ h₁ =>
    split at h
    · cases h
    next hq' =>
    split at h
    · cases h
    next f₂ x₂ A₂ D₂ E₂ h₂ =>
    cases h
    have B₁ := blk_sound ps hps _ _ h₁ (x / p - 2 + p * C) (a + size ps) d
    have B₂ := blk_sound ps hps _ _ h₂ ((x₁ + (x / p - 2)) / p - 2 + C) (a + A₁) (d + D₁ + E₁ * (x / p - 2 + p * C))
    simp only [← hp] at B₁ B₂
    simp only [size]
    have ex := cut hq
    have ey := cut hq'
    have ep : 3 ^ (2 * size ps) * C = p * (p * C) := by
      rw [Nat.two_mul, Nat.pow_add, ← hp, Nat.mul_assoc]
    refine ((To.refl _).cast (St3_congr ?_ (by omega) rfl)).trans (B₁.trans
      (((To.refl _).cast (St3_congr ?_ (by omega) rfl)).trans (B₂.trans ((To.refl _).cast (St3_congr ?_ (by omega) ?_)))))
    · rw [ep, Nat.mul_add]; omega
    · rw [Nat.mul_add]; omega
    · omega
    · have : E₁ * p * C = E₁ * (p * C) := Nat.mul_assoc _ _ _
      rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, this]; omega

/-- One micro step at a time, any a, until b = 0; at most `n` steps.  The answer is (a, d). -/
def slow : Nat → Bool → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _, _ => none
  | n + 1, true, x, a, d => if x = 0 then some (a, d) else slow n false (x - 1) a (d + 2 * x + 3)
  | n + 1, false, x, a, d =>
    let q := x / 3
    let r := x % 3
    if r = 2 then slow n true q (a + 1) d
    else if a = 0 then if r = 0 then none else slow n true q 0 d
    else if r = 0 then slow n true q (a - 1) (d + 2)
    else slow n false q (a - 1) (d + 2 * q + 3)

theorem slow_sound : ∀ (n : Nat) (f : Bool) (x a d : Nat) {a' d' : Nat}, slow n f x a d = some (a', d') →
    To (St3 f x a d) (.B a' 0 0 d')
  | n + 1, true, x, a, d, a', d', h => by
    simp only [slow] at h
    split at h
    · next h0 => cases h; subst h0; exact To.refl _
    · next h0 =>
      obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      exact (fresh a y d).trans (((To.refl _).cast (St3_congr (by omega) rfl (by omega))).trans (slow_sound n _ _ _ _ h))
  | n + 1, false, x, a, d, a', d', h => by
    have hx := Nat.mod_add_div x 3
    have hs : ∀ a, St3 false x a d = .A_pos a (x % 3 + 3 * (x / 3)) 0 d := by
      intro a; rw [hx]; rfl
    rw [hs]
    simp only [slow] at h
    split at h
    · next h2 => rw [h2]; exact (digit2 a _ d).trans (slow_sound n _ _ _ _ h)
    · split at h
      · next h2 h3 =>
        subst h3
        split at h
        · cases h
        · next h4 => rw [show x % 3 = 1 by omega]; exact (digit1z _ d).trans (slow_sound n _ _ _ _ h)
      · next h2 h3 =>
        obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
        split at h
        · next h4 => rw [h4]; exact (digit0 b _ d).trans (slow_sound n _ _ _ _ h)
        · next h4 => rw [show x % 3 = 1 by omega]; exact (digit1 b _ d).trans (slow_sound n _ _ _ _ h)

/-- Read all of b: the largest block that fits first, then smaller ones, then single steps. -/
def drainAll : List Nat → Bool → Nat → Nat → Nat → Option (Nat × Nat)
  | [], f, x, a, d => slow 100000 f x a d
  | p :: ps, f, x, a, d =>
    let q := x / p
    if q < 2 ∨ a < size ps then drainAll ps f x a d
    else
      match blk ps f (x % p + 2 * p) with
      | none => drainAll ps f x a d
      | some (f', x', A, D, E) => drainAll ps f' (x' + (q - 2)) (a - size ps + A) (d + D + E * (q - 2))

theorem drainAll_sound : ∀ (ps : List Nat), Good ps → ∀ (f : Bool) (x a d : Nat) {a' d' : Nat},
    drainAll ps f x a d = some (a', d') → To (St3 f x a d) (.B a' 0 0 d')
  | [], _, f, x, a, d, a', d', h => slow_sound 100000 f x a d h
  | p :: ps, ⟨hp, hps⟩, f, x, a, d, a', d', h => by
    simp only [drainAll] at h
    split at h
    · exact drainAll_sound ps hps _ _ _ _ h
    next hq =>
    split at h
    · exact drainAll_sound ps hps _ _ _ _ h
    next f₁ x₁ A D E h₁ =>
    have B₁ := blk_sound ps hps _ _ h₁ (x / p - 2) (a - size ps) d
    rw [← hp] at B₁
    exact ((To.refl _).cast (St3_congr (cut (by omega)) (by omega) rfl)).trans (B₁.trans (drainAll_sound ps hps _ _ _ _ h))

/-! ## Turns -/

theorem B_congr {a a' b b' d : Nat} (ha : a = a') (hb : b = b') : State.B a 0 b d = State.B a' 0 b' d := by rw [ha, hb]

/-- The next `F a b d` after `F a 0 d`; `none` where the machine halts. -/
def turn (a d : Nat) : Option (Nat × Nat × Nat) :=
  if a = 0 then if d % 2 = 1 then some (d + 1, 2, 2) else some (d + 1, 1, 0)
  else if d % 2 = 1 ∧ d + 5 ≤ a then some (a - d - 5, d + 3, 5)
  else if d % 2 = 0 ∧ d + 3 ≤ a then some (a - d - 2, d + 2, 2)
  else if a % 2 = 1 then none
  else if a = d + 2 then some (0, a, 2)
  else if d % 2 = 1 then some (d + 4 - a, a - 1, 3)
  else some (d + 1 - a, a + 1, 0)

theorem d0_loop (b : Nat) : ∀ j a d : Nat, To (.D0 a b (d + 1 + 2 * j)) (.D0 (a + 2 * j) b (d + 1))
  | 0, _, _ => To.refl _
  | j + 1, a, d => by
    have h : DM.next (.D0 a b (d + 2 * j + 3)) = some (.D0 (a + 2) b (d + 2 * j + 1)) := by rfl
    exact ((To.refl _).cast (by congr 1; omega)).trans ((To.next h).trans
      (((To.refl _).cast (by congr 1; omega)).trans ((d0_loop b j (a + 2) d).cast (by congr 1; omega))))

theorem h_loop : ∀ j a b m : Nat, To (.H (a + 2 * j) b (m + 2 * j)) (.H a (b + 2 * j) m)
  | 0, a, b, m => To.refl _
  | j + 1, a, b, m => by
    have h : DM.next (.H (a + 2 * j + 2) b (m + 2 * j + 2)) = some (.H (a + 2 * j) (b + 2) (m + 2 * j)) := by rfl
    exact (To.next h).trans ((h_loop j a (b + 2) m).cast (by congr 1; omega))

theorem d0_end (b d : Nat) (hb : 0 < b) : To (.D0 2 b (d + 1)) (if d % 2 = 0 then .B (d + 3) 0 (b - 1) 3 else .B d 0 (b + 1) 0) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  split
  · next h =>
    have h₁ := d0_loop (c + 1) (d / 2) 2 0
    exact ((To.refl _).cast (by congr 1; omega)).trans (h₁.trans (To.cons (t := .D1 (2 + 2 * (d / 2) + 2) c 3) (by rfl)
      ((To.next (s := .D1 (2 + 2 * (d / 2) + 2) c 3) (by rfl)).cast (by congr 1; omega))))
  · next h =>
    have h₁ := d0_loop (c + 1) (d / 2) 2 1
    exact ((To.refl _).cast (by congr 1; omega)).trans (h₁.trans
      ((To.next (s := .D0 (2 + 2 * (d / 2)) (c + 1) 2) (t := .B (1 + 2 * (d / 2)) 0 (c + 2) 0)
        (by rw [show 2 + 2 * (d / 2) = 1 + 2 * (d / 2) + 1 by omega]; rfl)).cast (by congr 1; omega)))

theorem turn_sound {a d a' b' d' : Nat} (h : turn a d = some (a', b', d')) : To (.B a 0 0 d) (.B a' 0 b' d') := by
  unfold turn at h
  split at h
  · next h0 =>
    subst h0
    refine To.cons (t := .D0 0 0 (d + 4)) (by rfl) ?_
    split at h
    · next h1 =>
      cases h
      have h₁ := d0_loop 0 ((d + 3) / 2) 0 0
      refine ((To.refl _).cast (by congr 1; omega)).trans (h₁.trans (((To.refl _).cast
        (t' := .D0 (d + 2 + 1) 0 1) (by congr 1; omega)).trans (To.cons (t := .B (d + 3) 0 0 0) (by rfl)
        (To.cons (t := .H d 1 1) (by rfl) (To.cons (t := .D1 (d + 2) 2 2) (by rfl) (To.next (by rfl)))))))
    · next h1 =>
      cases h
      have h₁ := d0_loop 0 ((d + 2) / 2) 0 1
      exact ((To.refl _).cast (by congr 1; omega)).trans (h₁.trans (((To.refl _).cast
        (t' := .D0 (d + 1 + 1) 0 2) (by congr 1; omega)).trans (To.next (by rfl))))
  next h0 =>
  split at h
  · next h1 =>
    cases h
    obtain ⟨e, rfl⟩ : ∃ e, a = e + d + 5 := ⟨a - d - 5, by omega⟩
    refine To.cons (t := .H (e + d + 2) 1 (d + 1)) (by rfl) ?_
    have h₁ := h_loop ((d + 1) / 2) (e + 1) 1 0
    refine ((To.refl _).cast (by congr 1 <;> omega)).trans (h₁.trans ?_)
    rcases e with _ | e
    · exact To.cons (t := .D1 1 (1 + 2 * ((d + 1) / 2) + 1) 5) (by rfl)
        ((To.next (t := .B 0 0 (1 + 2 * ((d + 1) / 2) + 1) 5) (by rfl)).cast (B_congr (by omega) (by omega)))
    · exact To.cons (t := .D1 (e + 2) (1 + 2 * ((d + 1) / 2) + 1) 5) (by rfl)
        ((To.next (by rfl)).cast (by congr 1 <;> omega))
  split at h
  · next h1 =>
    cases h
    obtain ⟨e, rfl⟩ : ∃ e, a = e + d + 3 := ⟨a - d - 3, by omega⟩
    refine To.cons (t := .H (e + d) 1 (d + 1)) (by rfl) ?_
    have h₁ := h_loop (d / 2) e 1 1
    exact ((To.refl _).cast (by congr 1 <;> omega)).trans (h₁.trans
      (To.cons (t := .D1 (e + 2) (1 + 2 * (d / 2) + 1) 2) (by rfl) ((To.next (by rfl)).cast (by congr 1 <;> omega))))
  split at h
  · cases h
  next h1 h2 h3 =>
  -- a is even, 2 ≤ a ≤ d + 3
  have key : a = d + 3 ∧ To (.B a 0 0 d) (.D1 2 (a - 1) 3) ∨ a = d + 2 ∧ To (.B a 0 0 d) (.D1 1 a 2) ∨
      a ≤ d + 1 ∧ To (.B a 0 0 d) (.D0 2 a (d + 1 - a + 1)) := by
    by_cases ha : a = 2
    · subst ha
      rcases d with _ | d
      · exact .inr (.inl ⟨rfl, To.next (by rfl)⟩)
      · exact .inr (.inr ⟨by omega, (To.next (by rfl)).cast (by congr 1)⟩)
    · obtain ⟨j, rfl⟩ : ∃ j, a = 1 + 2 * j + 3 := ⟨(a - 4) / 2, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 * j + 1 := ⟨d - 2 * j - 1, by omega⟩
      have h₁ : To (.B (1 + 2 * j + 3) 0 0 (m + 2 * j + 1)) (.H 1 (1 + 2 * j) (m + 2)) :=
        To.cons (t := .H (1 + 2 * j) 1 (m + 2 * j + 1 + 1)) (by rfl)
          (((To.refl _).cast (by congr 1; omega)).trans (h_loop j 1 1 (m + 2)))
      rcases m with _ | _ | m
      · exact .inl ⟨by omega, h₁.trans ((To.next (by rfl)).cast (by congr 1))⟩
      · exact .inr (.inl ⟨by omega, h₁.trans ((To.next (by rfl)).cast (by congr 1))⟩)
      · exact .inr (.inr ⟨by omega, h₁.trans ((To.next (by rfl)).cast (by congr 1 <;> omega))⟩)
  rcases key with ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, k⟩
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h
    cases h
    exact k.trans ((To.next (t := .B 1 0 (a - 1) 3) (by rfl)).cast (B_congr (by omega) rfl))
  · rw [ite_eq_left e] at h
    cases h
    exact k.trans (To.next (by rfl))
  · rw [ite_eq_right (by omega)] at h
    have k₂ := k.trans (d0_end a (d + 1 - a) (by omega))
    split at h
    · cases h
      rw [ite_eq_left (by omega)] at k₂
      exact k₂.cast (by congr 1; omega)
    · cases h
      rw [ite_eq_right (by omega)] at k₂
      exact k₂

/-! ## The run -/

/-- `n` turns from `F a b d`, each after reading all of b. -/
def far (ps : List Nat) : Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, a, b, d => some (a, b, d)
  | n + 1, a, b, d =>
    match drainAll ps true b a d with
    | none => none
    | some (a₁, d₁) =>
      match turn a₁ d₁ with
      | none => none
      | some (a₂, b₂, d₂) => far ps n a₂ b₂ d₂

theorem far_sound {ps : List Nat} (hps : Good ps) : ∀ (n a b d : Nat) {a' b' d' : Nat},
    far ps n a b d = some (a', b', d') → To (.B a 0 b d) (.B a' 0 b' d')
  | 0, a, b, d, a', b', d', h => by simp only [far] at h; cases h; exact To.refl _
  | n + 1, a, b, d, a', b', d', h => by
    simp only [far] at h
    split at h
    · cases h
    next a₁ d₁ h₁ =>
    split at h
    · cases h
    next a₂ b₂ d₂ h₂ =>
    exact (drainAll_sound ps hps true b a d h₁).trans ((turn_sound h₂).trans (far_sound hps n _ _ _ h))

/-- Powers of 3 for blocks of up to `32 * 2^t` micro steps, and the next one. -/
def powers : Nat → List Nat × Nat
  | 0 => ([], 3 ^ 32)
  | t + 1 => let r := powers t; (r.2 :: r.1, r.2 * r.2)

theorem powers_good : ∀ t, Good (powers t).1 ∧ (powers t).2 = 3 ^ size (powers t).1
  | 0 => ⟨trivial, rfl⟩
  | t + 1 => by
    obtain ⟨h₁, h₂⟩ := powers_good t
    exact ⟨⟨h₂, h₁⟩, by simp only [powers, size]; rw [h₂, ← Nat.pow_add, Nat.two_mul]⟩

/-- **Reading b takes at least b² steps** (the first pass alone). -/
theorem time_floor (a : Nat) : ∀ b k d : Nat, ∃ t c, b * b ≤ t ∧ steps t (enc (.B a k b d)) = some c
  | 0, k, d => ⟨0, _, Nat.le_refl _, rfl⟩
  | b + 1, k, d => by
    obtain ⟨t, c, ht, h⟩ := time_floor a b (k + 1) (d + 2)
    have h₁ := r21_B a b d k
    refine ⟨10 * b + 17 + t, c, ?_, steps_seq _ h₁ h⟩
    rw [Nat.add_mul, Nat.mul_add]; omega

/-- `n` turns from `F 1 1 0` pass, with blocks of up to `32 * 2^t` micro steps, and the next one takes at least `N` steps. -/
def passes (t n N : Nat) : Bool :=
  match far (powers t).1 n 1 1 0 with
  | some (_, b, _) => decide (N ≤ b * b)
  | none => false

/-- Blank tape reaches `F 1 1 0`. -/
theorem start_to : ∃ n, steps n init = some (enc (.B 1 0 1 0)) := by
  obtain ⟨n, h⟩ := To.cons (s := .D0 0 0 4) (t := .D0 2 0 2) (by rfl) (To.next (t := .B 1 0 1 0) (by rfl))
  exact ⟨_, steps_seq _ blank_start h⟩

theorem no_halt_of_far {t n N : Nat} (h : passes t n N = true) : ∃ c, steps N init = some c := by
  unfold passes at h
  split at h
  · next a b d hf =>
    obtain ⟨n₀, h₀⟩ := start_to
    obtain ⟨n₁, h₁⟩ := far_sound (powers_good t).1 _ _ _ _ hf
    obtain ⟨u, c, hu, h₂⟩ := time_floor a b 0 d
    have h₃ := steps_seq _ (steps_seq _ h₀ h₁) h₂
    have := of_decide_eq_true h
    obtain ⟨r, hr⟩ : ∃ r, n₀ + n₁ + u = N + r := ⟨n₀ + n₁ + u - N, by omega⟩
    rw [hr] at h₃
    exact TM.steps_le trans h₃
  · cases h

/-- 500 turns by the kernel: no halt in the first `10^85` steps. -/
theorem no_halt_kernel : ∃ c, steps (10 ^ 85) init = some c :=
  no_halt_of_far (t := 1) (n := 500) (by decide +kernel)

end H133227
