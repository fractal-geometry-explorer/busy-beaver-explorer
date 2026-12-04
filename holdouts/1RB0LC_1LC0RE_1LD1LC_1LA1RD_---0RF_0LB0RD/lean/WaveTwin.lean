import Wave

/-!
# The carry wave here is the carry wave of 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF, shifted by one

`H141118.waveL` and `H141118.wave` below are the wave maps of 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF, restated
word for word from its `lean/Wave.lean` (the two folders' modules cannot be imported together).  There a wave of
value `b` runs left through the digits `rs`: an odd `b` leaves `b / 2 + 1` and goes on with `y + b / 2`, an even `b`
stops, and `b = 1` past the last digit halts.  Here (`H100296.wave`, `lean/Wave.lean`) a wave entering a digit with
`n` ones has the value `a = n + 2`.

`wave_conj`: with `b = a + 1 = n + 3`, the two maps give the same digits (the slots `s` left behind here are the
digits `s + 1` written there), and one halts exactly when the other does.  So the two machines run the same carry
wave; what differs is the cycle around it (here two waves per cycle, of values `x + 4` and the new first digit;
there one wave of value `x + 61`, behind four fixed digits) and the starting digits, so this does not make their
halting problems equivalent.  Written by hand; kernel only.
-/

namespace H141118

/-- The wave of 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF at the left end of its tape, as in its `lean/Wave.lean`. -/
def waveL (a : Nat) (ps : List Nat) : Option (List Nat) :=
  if _h1 : a = 1 then none
  else if h2 : a % 2 = 1 then waveL (a / 2) ((a / 2 + 1) :: ps)
  else some (ps.reverse ++ [a / 2 + 3, a / 2])
termination_by a
decreasing_by omega

/-- The wave of 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF, as in its `lean/Wave.lean`. -/
def wave : Nat → List Nat → List Nat → Option (List Nat)
  | a, [], ps => waveL a ps
  | a, y :: rs, ps =>
    if a % 2 = 1 then wave (y + a / 2) rs ((a / 2 + 1) :: ps)
    else some (ps.reverse ++ (a / 2 + 3) :: (y + a / 2) :: rs)

end H141118

namespace H100296

/-- The digits when the head is back at the base: the last slot's value `m` is the digit `m + 2`. -/
def digits (p : Nat × List Nat) : List Nat := (p.1 + 2) :: p.2

theorem ret_conj : ∀ (ss : List Nat) (m : Nat) (R : List Nat), (∀ s ∈ ss, 1 ≤ s) →
    digits (ret ss m R) = (ss.map (· + 1)).reverse ++ (m + 2) :: R := by
  intro ss
  induction ss with
  | nil => intro m R _; rfl
  | cons s ss ih =>
    intro m R hs
    have hs1 : 1 ≤ s := hs s (by simp)
    simp only [ret]
    rw [ih (s - 1) ((m + 2) :: R) (fun t ht => hs t (by simp [ht]))]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [show s - 1 + 2 = s + 1 by omega]

theorem waveL_conj (n : Nat) : ∀ (ss : List Nat), (∀ s ∈ ss, 1 ≤ s) →
    (waveL n ss).map digits = H141118.waveL (n + 3) (ss.map (· + 1)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro ss hs
  by_cases h1 : n % 2 = 1
  · rw [waveL, H141118.waveL]
    simp only [h1, ite_true, Option.map_some]
    rw [dif_neg (by omega), dif_neg (by omega), ret_conj ss _ _ hs]
    congr 1
    rw [show (n + 3) / 2 = n / 2 + 2 by omega]
  by_cases h0 : n = 0
  · subst h0
    rw [waveL, H141118.waveL, H141118.waveL]
    simp
  by_cases h2 : n = 2
  · subst h2
    rw [waveL, H141118.waveL, H141118.waveL]
    simp only [show (2 : Nat) % 2 = 1 ↔ False by decide, ite_false, ite_true,
      show ¬ ((2 + 3 : Nat) = 1) by decide, show (2 + 3 : Nat) % 2 = 1 from rfl, dite_false, dite_true,
      show (2 + 3 : Nat) / 2 = 2 from rfl, show ¬ ((2 : Nat) = 1) by decide, show ¬ ((2 : Nat) % 2 = 1) by decide,
      show ¬ ((2 : Nat) = 0) by decide, Option.map_some]
    rw [ret_conj (2 :: ss) 2 [1] (slots_cons hs (by omega))]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 4 := ⟨n / 2 - 2, by omega⟩
    rw [waveL, H141118.waveL]
    simp only [h1, h0, h2, ite_false]
    rw [dif_neg (by omega), dif_pos (by omega)]
    rw [show (2 * k + 4) / 2 - 2 = k by omega, show (2 * k + 4) / 2 + 1 = k + 3 by omega,
      show (2 * k + 4 + 3) / 2 = k + 3 by omega]
    rw [ih k (by omega) ((k + 3) :: ss) (slots_cons hs (by omega))]
    rfl

/-- **The two carry waves are the same map, with the value shifted by one** (`b = n + 3 = a + 1`). -/
theorem wave_conj (ds : List Nat) : ∀ (n : Nat) (ss : List Nat), Good ds → (∀ s ∈ ss, 1 ≤ s) →
    (wave n ds ss).map digits = H141118.wave (n + 3) ds (ss.map (· + 1)) := by
  induction ds with
  | nil => intro n ss _ hs; exact waveL_conj n ss hs
  | cons r ds ih =>
    intro n ss hg hs
    simp only [wave, H141118.wave]
    by_cases h1 : n % 2 = 1
    · rw [if_pos h1, if_neg (show ¬ (n + 3) % 2 = 1 by omega), Option.map_some, ret_conj ss _ _ hs]
      rw [show (n + 3) / 2 = n / 2 + 2 by omega, show r + n / 2 + 2 = r + (n / 2 + 2) by omega]
    · rw [if_neg h1, if_pos (show (n + 3) % 2 = 1 by omega)]
      by_cases h2 : 2 ≤ r + n / 2
      · rw [if_pos h2, ih _ _ (good_tail hg) (slots_cons hs (by omega))]
        rw [show r + n / 2 - 2 + 3 = r + (n + 3) / 2 by omega, List.map_cons,
          show n / 2 + 1 + 1 = (n + 3) / 2 + 1 by omega]
      · rw [if_neg h2, Option.map_some]
        obtain ⟨hr, hds⟩ : r = 1 ∧ ds = [] := by
          cases ds with
          | nil => simp only [Good] at hg; exact ⟨by omega, rfl⟩
          | cons e ds => have := hg.1; omega
        have hn : n = 0 := by omega
        subst hr hds hn
        rw [ret_conj (1 :: ss) 2 [1] (slots_cons hs (by omega))]
        simp only [H141118.wave]
        rw [H141118.waveL]
        simp

end H100296
