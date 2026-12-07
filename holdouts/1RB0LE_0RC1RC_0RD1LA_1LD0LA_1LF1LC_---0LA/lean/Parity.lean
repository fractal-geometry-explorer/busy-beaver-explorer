import DeepMindMap

/-!
# A parity invariant of DeepMind's map for 1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA

`Inv` fixes the parity of the first counters of every state of `DM.next` (and keeps the last counter of `D0`
nonzero).  It holds at `DM.start` and `DM.next` keeps it (`inv_next`).  Of the states where `DM.next` stops, the only
ones that satisfy `Inv` are `A_pos 0 0 q m` (`stop_of_inv`).  So the run halts exactly when the base-3 digit phase
(`A_pos a k q m`: `k` is read in base 3, each digit 1 costs one unit of `a`) runs out of `a` on a digit 0
(`halts_iff_digit_phase`, relative to the cited axiom `deepmind_halts_iff`).  The other two ways to stop,
`H 0 b m` and `B 1 0 0 d`, are excluded by parity.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace H133227

open DM

def Inv : DM.State → Prop
  | .D1 a b _ => (a + b) % 2 = 1
  | .B a k b _ => (a + k + b) % 2 = 0
  | .A_pos a k q _ => (a + k + q) % 2 = 1
  | .A_zero a q _ => (a + q) % 2 = 1
  | .D0 a b d => a % 2 = 0 ∧ b % 2 = 0 ∧ d ≠ 0
  | .H a b _ => a % 2 = 1 ∧ b % 2 = 1

theorem inv_start : Inv DM.start := by simp [Inv, DM.start]

theorem inv_next (s t : DM.State) (h : Inv s) (hn : DM.next s = some t) : Inv t := by
  cases s with
  | D1 a b d =>
    rcases a with _ | a <;> rcases b with _ | b <;>
      obtain rfl := Option.some.inj hn <;> simp [Inv] at h ⊢ <;> omega
  | D0 a b d =>
    rcases d with _ | _ | _ | d
    · simp [Inv] at h
    · rcases a with _ | a <;> rcases b with _ | b <;>
        obtain rfl := Option.some.inj hn <;> simp [Inv] at h ⊢ <;> omega
    · rcases a with _ | a <;>
        obtain rfl := Option.some.inj hn <;> simp [Inv] at h ⊢ <;> omega
    · obtain rfl := Option.some.inj hn; simp [Inv] at h ⊢ <;> omega
  | H a b m =>
    rcases m with _ | _ | m
    · rcases a with _ | a
      · simp [DM.next] at hn
      · obtain rfl := Option.some.inj hn; simp [Inv] at h ⊢ <;> split <;> omega
    · obtain rfl := Option.some.inj hn; simp [Inv] at h ⊢ <;> omega
    · rcases a with _ | _ | a
      · simp [DM.next] at hn
      · rcases m with _ | _ | m <;>
          obtain rfl := Option.some.inj hn <;> simp [Inv] at h ⊢ <;> omega
      · obtain rfl := Option.some.inj hn; simp [Inv] at h ⊢ <;> omega
  | B a k b d =>
    rcases b with _ | b
    · rcases k with _ | k
      · rcases a with _ | _ | _ | a
        · obtain rfl := Option.some.inj hn; simp [Inv]
        · simp [Inv] at h
        · rcases d with _ | d <;>
            obtain rfl := Option.some.inj hn <;> simp [Inv] at h ⊢ <;> omega
        · obtain rfl := Option.some.inj hn; simp [Inv] at h ⊢ <;> omega
      · obtain rfl := Option.some.inj hn; simp [Inv] at h ⊢ <;> omega
    · obtain rfl := Option.some.inj hn; simp [Inv] at h ⊢ <;> omega
  | A_zero a q m =>
    obtain rfl := Option.some.inj hn; simp [Inv] at h ⊢ <;> omega
  | A_pos a k q m =>
    rcases k with _ | _ | _ | k
    · rcases a with _ | a
      · simp [DM.next] at hn
      · rcases q with _ | q <;>
          obtain rfl := Option.some.inj hn <;> simp [Inv] at h ⊢ <;> split <;> omega
    · rcases a with _ | a <;>
        obtain rfl := Option.some.inj hn <;> simp [Inv] at h ⊢ <;> omega
    · obtain rfl := Option.some.inj hn; simp [Inv] at h ⊢ <;> omega
    · obtain rfl := Option.some.inj hn; simp [Inv] at h ⊢ <;> omega

/-- Under `Inv`, the map stops only at the end of a digit phase that has run out of `a`. -/
theorem stop_of_inv (s : DM.State) (h : Inv s) (hn : DM.next s = none) :
    ∃ q m, s = .A_pos 0 0 q m := by
  cases s with
  | D1 a b d =>
    rcases a with _ | a <;> rcases b with _ | b <;> simp [DM.next] at hn
  | D0 a b d =>
    rcases d with _ | _ | _ | d
    · simp [Inv] at h
    · rcases a with _ | a <;> rcases b with _ | b <;> simp [DM.next] at hn
    · rcases a with _ | a <;> simp [DM.next] at hn
    · simp [DM.next] at hn
  | H a b m =>
    rcases m with _ | _ | m
    · rcases a with _ | a
      · simp [Inv] at h
      · simp [DM.next] at hn
    · simp [DM.next] at hn
    · rcases a with _ | _ | a
      · simp [Inv] at h
      · rcases m with _ | _ | m <;> simp [DM.next] at hn
      · simp [DM.next] at hn
  | B a k b d =>
    rcases b with _ | b
    · rcases k with _ | k
      · rcases a with _ | _ | _ | a
        · simp [DM.next] at hn
        · simp [Inv] at h
        · rcases d with _ | d <;> simp [DM.next] at hn
        · simp [DM.next] at hn
      · simp [DM.next] at hn
    · simp [DM.next] at hn
  | A_zero a q m => simp [DM.next] at hn
  | A_pos a k q m =>
    rcases k with _ | _ | _ | k
    · rcases a with _ | a
      · exact ⟨q, m, rfl⟩
      · rcases q with _ | q <;> simp [DM.next] at hn
    · rcases a with _ | a <;> simp [DM.next] at hn
    · simp [DM.next] at hn
    · simp [DM.next] at hn

theorem inv_orbit : ∀ n s, DM.orbit n = some s → Inv s
  | 0, s, h => by simp only [DM.orbit, Option.some.injEq] at h; subst h; exact inv_start
  | n + 1, s, h => by
    simp only [DM.orbit] at h
    cases hp : DM.orbit n with
    | none => simp [hp] at h
    | some p =>
      simp only [hp, Option.bind_some] at h
      exact inv_next p s (inv_orbit n p hp) h

/-- The orbit of `DM.next` stops if and only if it reaches the end of a digit phase with `a = 0`. -/
theorem orbit_stops_iff : (∃ n, (DM.orbit n).isNone = true) ↔ ∃ n q m, DM.orbit n = some (.A_pos 0 0 q m) := by
  constructor
  · rintro ⟨n, hn⟩
    -- the first `n` with `orbit n = none` has a predecessor state that stops
    induction n with
    | zero => simp [DM.orbit] at hn
    | succ n ih =>
      cases hp : DM.orbit n with
      | none => exact ih (by simp [hp])
      | some p =>
        have hs : DM.next p = none := by
          simp only [DM.orbit, hp, Option.bind_some] at hn; simpa using hn
        obtain ⟨q, m, rfl⟩ := stop_of_inv p (inv_orbit n p hp) hs
        exact ⟨n, q, m, hp⟩
  · rintro ⟨n, q, m, h⟩
    exact ⟨n + 1, by simp only [DM.orbit, h, Option.bind_some]; rfl⟩

/-- **Relative to the cited axiom** `deepmind_halts_iff`: the machine halts from blank tape if and only if the
orbit reaches `A_pos 0 0 q m`. -/
theorem halts_iff_digit_phase : HaltsFromBlank ↔ ∃ n q m, DM.orbit n = some (.A_pos 0 0 q m) :=
  deepmind_halts_iff.trans orbit_stops_iff

end H133227
