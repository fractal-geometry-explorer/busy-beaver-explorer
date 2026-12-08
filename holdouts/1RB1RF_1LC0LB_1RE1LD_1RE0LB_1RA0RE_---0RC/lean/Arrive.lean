import ArrivePart1

/-! The last part of `Arrive.lean`; earlier parts are `ArrivePart1.lean` ... (split by `py/lean_split.py`). -/

set_option maxRecDepth 100000

namespace H154101

open TM

theorem a4_12_22 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 107043) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 107443) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 107043) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 107443) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_23 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 107443) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 107451) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 107443) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 107451) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_24 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 107451) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 113443) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 107451) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 113443) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_25 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 113443) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 113203) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 113443) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 113203) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_26 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 113203) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 113211) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 113203) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 113211) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_27 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 113211) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 113571) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 113211) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 113571) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_28 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 113571) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1684275) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 55 (⟨L, app (bin 24 113571) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1684275) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_29 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1684275) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1684283) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1684275) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1684283) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_30 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1684283) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1684003) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1684283) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1684003) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_31 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1684003) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1684403) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1684003) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1684403) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_32 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1684403) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1684411) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1684403) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1684411) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_33 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1684411) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1680163) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 1684411) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1680163) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_34 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1680163) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1679923) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1680163) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1679923) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_35 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1679923) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1679931) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1679923) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1679931) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_36 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1679931) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1680291) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1679931) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1680291) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_37 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1680291) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1686323) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 1680291) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1686323) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_38 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1686323) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1686331) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1686323) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1686331) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_39 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1686331) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1686051) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1686331) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1686051) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_40 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1686051) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1686451) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1686051) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1686451) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_41 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1686451) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1686459) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1686451) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1686459) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_42 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1686459) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135901987) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 63 (⟨L, app (bin 24 1686459) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135901987) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_43 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135901987) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135901747) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135901987) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135901747) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_44 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135901747) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135901755) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 135901747) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135901755) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_45 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135901755) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135902115) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135901755) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135902115) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_46 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135902115) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135897907) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 135902115) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135897907) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_47 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135897907) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135897915) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 135897907) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135897915) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_48 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135897915) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135897635) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135897915) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135897635) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_49 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135897635) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135898035) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135897635) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135898035) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_50 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135898035) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135898043) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 135898035) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135898043) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_51 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135898043) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135904035) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 135898043) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135904035) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_52 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135904035) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135903795) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135904035) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135903795) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_53 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135903795) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135903803) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 135903795) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135903803) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_54 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135903803) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135904163) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135903803) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135904163) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_12_55 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135904163) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (pk 4 13) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 63 (⟨L, app (bin 28 135904163) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 16 45875) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

/-- A `2 1` arriving at phase 12 of the 4-word counter: 56 E-sends, then phase 13 of the 4-word counter. -/
theorem arr4_12 (a n : Nat) : Sends (List.replicate 56 .E) (P a 0 (app (pk 4 12) (Rt (n + 1))))
    (rep (a + 2) zw (app (pk 4 13) (Rt (n + 3)))) := by
  refine .cons (lift (a4_12_0 n) a) ?_
  refine .cons (lift (a4_12_1 n) (a + 1)) ?_
  refine .cons (lift (a4_12_2 n) ((a + 1) + 1)) ?_
  refine .cons (lift (a4_12_3 n) (((a + 1) + 1) + 0)) ?_
  refine .cons (lift (a4_12_4 n) ((((a + 1) + 1) + 0) + 0)) ?_
  refine .cons (lift (a4_12_5 n) (((((a + 1) + 1) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_6 n) ((((((a + 1) + 1) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_7 n) (((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_8 n) ((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_9 n) (((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_10 n) ((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_11 n) (((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_12 n) ((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_13 n) (((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_14 n) ((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_15 n) (((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_16 n) ((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_17 n) (((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_18 n) ((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_19 n) (((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_20 n) ((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_21 n) (((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_22 n) ((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_23 n) (((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_24 n) ((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_25 n) (((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_26 n) ((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_27 n) (((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_28 n) ((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_29 n) (((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_30 n) ((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_31 n) (((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_32 n) ((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_33 n) (((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_34 n) ((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_35 n) (((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_36 n) ((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_37 n) (((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_38 n) ((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_39 n) (((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_40 n) ((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_41 n) (((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_42 n) ((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_43 n) (((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_44 n) ((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_45 n) (((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_46 n) ((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_47 n) (((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_48 n) ((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_49 n) (((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_50 n) ((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_51 n) (((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_52 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_53 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_54 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_12_55 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  rw [show ((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) = a + 2 by omega]; exact .nil _

theorem a4_13_0 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 8 71 ++ pk 4 13) (Rt (n + 4)), .E⟩ = some (onL L (rep 1 zw (app (bin 24 14365495) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 91 (⟨L, app (bin 24 11744071) (Rt (n + 4)), .E⟩) = some (onL L (rep 1 zw (app (bin 24 14365495) (Rt (n + 3)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, h0⟩

theorem a4_13_1 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14365495) (Rt (n + 3)), .E⟩ = some (onL L (rep 1 zw (app (bin 28 26325811) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 253 (⟨L, app (bin 24 14365495) (Rt (n + 3)), .E⟩) = some (onL L (rep 1 zw (app (bin 28 26325811) (Rt (n + 1)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, h0⟩

theorem a4_13_2 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26325811) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26325819) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26325811) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26325819) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_3 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26325819) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26325539) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26325819) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26325539) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_4 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26325539) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26325939) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26325539) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26325939) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_5 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26325939) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26325947) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26325939) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26325947) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_6 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26325947) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26321699) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 26325947) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26321699) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_7 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26321699) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26321459) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26321699) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26321459) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_8 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26321459) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26321467) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26321459) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26321467) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_9 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26321467) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26321827) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26321467) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26321827) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_10 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26321827) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26327859) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 26321827) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26327859) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_11 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26327859) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26327867) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26327859) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26327867) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_12 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26327867) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26327587) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26327867) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26327587) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_13 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26327587) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26327987) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26327587) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26327987) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_14 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26327987) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26327995) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26327987) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26327995) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_15 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26327995) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 25277219) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 55 (⟨L, app (bin 28 26327995) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 25277219) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_16 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 25277219) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 25276979) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 25277219) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 25276979) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_17 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 25276979) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 25276987) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 25276979) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 25276987) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_18 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 25276987) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 25277347) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 25276987) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 25277347) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_19 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 25277347) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 25273139) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 25277347) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 25273139) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_20 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 25273139) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 25273147) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 25273139) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 25273147) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_21 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 25273147) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 25272867) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 25273147) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 25272867) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_22 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 25272867) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 25273267) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 25272867) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 25273267) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_23 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 25273267) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 25273275) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 25273267) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 25273275) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_24 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 25273275) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 25279267) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 25273275) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 25279267) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_25 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 25279267) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 25279027) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 25279267) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 25279027) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_26 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 25279027) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 25279035) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 25279027) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 25279035) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_27 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 25279035) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 25279395) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 25279035) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 25279395) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_28 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 25279395) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26850099) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 55 (⟨L, app (bin 28 25279395) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26850099) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_29 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26850099) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26850107) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26850099) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26850107) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_30 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26850107) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26849827) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26850107) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26849827) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_31 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26849827) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26850227) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26849827) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26850227) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_32 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26850227) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26850235) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26850227) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26850235) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_33 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26850235) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26845987) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 26850235) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26845987) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_34 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26845987) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26845747) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26845987) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26845747) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_35 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26845747) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26845755) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26845747) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26845755) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_36 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26845755) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26846115) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26845755) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26846115) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_37 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26846115) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26852147) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 26846115) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26852147) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_38 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26852147) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26852155) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26852147) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26852155) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_39 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26852155) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26851875) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26852155) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26851875) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_40 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26851875) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26852275) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26851875) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26852275) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_41 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26852275) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26852283) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26852275) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26852283) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_42 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26852283) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333731) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 71 (⟨L, app (bin 28 26852283) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333731) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_43 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333731) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333491) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174333731) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333491) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_44 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333491) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333499) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174333491) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333499) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_45 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333499) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333859) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174333499) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333859) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_46 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333859) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329651) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 2174333859) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329651) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_47 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329651) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329659) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174329651) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329659) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_48 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329659) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329379) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174329659) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329379) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_49 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329379) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329779) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174329379) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329779) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_50 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329779) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329787) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174329779) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329787) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_51 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329787) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335779) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 2174329787) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335779) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_52 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335779) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335539) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174335779) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335539) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_53 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335539) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335547) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174335539) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335547) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_54 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335547) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335907) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174335547) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335907) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_13_55 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335907) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (pk 4 13) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 71 (⟨L, app (bin 32 2174335907) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 16 45875) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

/-- A `2 1` arriving at phase 13 of the 4-word counter: 56 E-sends, then phase 13 of the 4-word counter. -/
theorem arr4_13 (a n : Nat) : Sends (List.replicate 56 .E) (P a 0 (app (pk 4 13) (Rt (n + 4))))
    (rep (a + 2) zw (app (pk 4 13) (Rt (n + 4)))) := by
  refine .cons (lift (a4_13_0 n) a) ?_
  refine .cons (lift (a4_13_1 n) (a + 1)) ?_
  refine .cons (lift (a4_13_2 n) ((a + 1) + 1)) ?_
  refine .cons (lift (a4_13_3 n) (((a + 1) + 1) + 0)) ?_
  refine .cons (lift (a4_13_4 n) ((((a + 1) + 1) + 0) + 0)) ?_
  refine .cons (lift (a4_13_5 n) (((((a + 1) + 1) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_6 n) ((((((a + 1) + 1) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_7 n) (((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_8 n) ((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_9 n) (((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_10 n) ((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_11 n) (((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_12 n) ((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_13 n) (((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_14 n) ((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_15 n) (((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_16 n) ((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_17 n) (((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_18 n) ((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_19 n) (((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_20 n) ((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_21 n) (((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_22 n) ((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_23 n) (((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_24 n) ((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_25 n) (((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_26 n) ((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_27 n) (((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_28 n) ((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_29 n) (((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_30 n) ((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_31 n) (((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_32 n) ((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_33 n) (((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_34 n) ((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_35 n) (((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_36 n) ((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_37 n) (((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_38 n) ((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_39 n) (((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_40 n) ((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_41 n) (((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_42 n) ((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_43 n) (((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_44 n) ((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_45 n) (((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_46 n) ((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_47 n) (((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_48 n) ((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_49 n) (((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_50 n) ((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_51 n) (((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_52 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_53 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_54 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_13_55 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  rw [show ((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) = a + 2 by omega]; exact .nil _

theorem a4_14_0 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 8 71 ++ pk 4 14) (Rt (n + 0)), .E⟩ = some (onL L (rep 1 zw (app (bin 20 664375) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 97 (⟨L, app (bin 24 11746119) (Rt (n + 0)), .E⟩) = some (onL L (rep 1 zw (app (bin 20 664375) (Rt (n + 0)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, h0⟩

theorem a4_14_1 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 664375) (Rt (n + 0)), .E⟩ = some (onL L (rep 1 zw (app (pk 4 13) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 117 (⟨L, app (bin 20 664375) (Rt (n + 0)), .E⟩) = some (onL L (rep 1 zw (app (bin 16 45875) (Rt (n + 0)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, h0⟩

/-- A `2 1` arriving at phase 14 of the 4-word counter: 2 E-sends, then phase 13 of the 4-word counter. -/
theorem arr4_14 (a n : Nat) : Sends (List.replicate 2 .E) (P a 0 (app (pk 4 14) (Rt (n + 0))))
    (rep (a + 2) zw (app (pk 4 13) (Rt (n + 0)))) := by
  refine .cons (lift (a4_14_0 n) a) ?_
  refine .cons (lift (a4_14_1 n) (a + 1)) ?_
  rw [show ((a + 1) + 1) = a + 2 by omega]; exact .nil _

theorem a4_15_0 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 8 71 ++ pk 4 15) (Rt (n + 4)), .E⟩ = some (onL L (rep 1 zw (app (bin 20 729143) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 55 (⟨L, app (bin 24 11674439) (Rt (n + 4)), .E⟩) = some (onL L (rep 1 zw (app (bin 20 729143) (Rt (n + 4)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, h0⟩

theorem a4_15_1 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 729143) (Rt (n + 4)), .E⟩ = some (onL L (rep 1 zw (app (bin 20 897843) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 121 (⟨L, app (bin 20 729143) (Rt (n + 4)), .E⟩) = some (onL L (rep 1 zw (app (bin 20 897843) (Rt (n + 3)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, h0⟩

theorem a4_15_2 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 897843) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 897851) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 20 897843) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 897851) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_3 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 897851) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 897571) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 897851) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 897571) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_4 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 897571) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 897971) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 897571) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 897971) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_5 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 897971) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 897979) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 20 897971) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 897979) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_6 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 897979) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 893731) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 20 897979) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 893731) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_7 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 893731) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 893491) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 893731) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 893491) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_8 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 893491) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 893499) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 20 893491) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 893499) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_9 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 893499) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 893859) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 893499) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 893859) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_10 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 893859) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 899891) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 20 893859) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 899891) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_11 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 899891) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 899899) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 20 899891) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 899899) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_12 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 899899) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 899619) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 899899) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 899619) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_13 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 899619) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 900019) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 899619) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 900019) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_14 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 900019) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 900027) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 20 900019) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 900027) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_15 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 900027) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18461475) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 97 (⟨L, app (bin 20 900027) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18461475) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_16 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18461475) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18461235) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18461475) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18461235) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_17 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18461235) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18461243) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 18461235) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18461243) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_18 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18461243) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18461603) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18461243) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18461603) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_19 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18461603) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18457395) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 18461603) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18457395) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_20 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18457395) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18457403) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 18457395) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18457403) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_21 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18457403) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18457123) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18457403) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18457123) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_22 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18457123) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18457523) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18457123) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18457523) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_23 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18457523) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18457531) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 18457523) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18457531) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_24 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18457531) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18463523) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 18457531) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18463523) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_25 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18463523) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18463283) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18463523) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18463283) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_26 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18463283) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18463291) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 18463283) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18463291) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_27 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18463291) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18463651) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18463291) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18463651) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_28 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18463651) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1684275) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 63 (⟨L, app (bin 28 18463651) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1684275) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_29 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1684275) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1684283) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 1684275) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1684283) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_30 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1684283) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1684003) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1684283) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1684003) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_31 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1684003) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1684403) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1684003) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1684403) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_32 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1684403) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1684411) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 1684403) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1684411) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_33 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1684411) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1680163) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 1684411) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1680163) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_34 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1680163) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1679923) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1680163) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1679923) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_35 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1679923) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1679931) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 1679923) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1679931) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_36 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1679931) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1680291) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1679931) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1680291) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_37 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1680291) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1686323) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 1680291) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1686323) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_38 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1686323) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1686331) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 1686323) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1686331) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_39 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1686331) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1686051) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1686331) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1686051) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_40 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1686051) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1686451) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1686051) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1686451) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_41 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1686451) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1686459) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 1686451) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1686459) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_42 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1686459) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26850083) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 63 (⟨L, app (bin 28 1686459) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26850083) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_43 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26850083) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26849843) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26850083) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26849843) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_44 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26849843) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26849851) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26849843) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26849851) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_45 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26849851) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26850211) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26849851) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26850211) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_46 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26850211) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26846003) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 26850211) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26846003) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_47 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26846003) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26846011) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26846003) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26846011) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_48 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26846011) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26845731) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26846011) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26845731) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_49 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26845731) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26846131) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26845731) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26846131) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_50 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26846131) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26846139) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26846131) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26846139) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_51 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26846139) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26852131) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 26846139) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26852131) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_52 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26852131) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26851891) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26852131) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26851891) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_53 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26851891) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26851899) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26851891) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26851899) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_54 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26851899) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26852259) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26851899) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26852259) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_55 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26852259) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333747) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 71 (⟨L, app (bin 28 26852259) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333747) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_56 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333747) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333755) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174333747) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333755) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_57 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333755) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333475) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174333755) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333475) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_58 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333475) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333875) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174333475) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333875) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_59 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333875) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333883) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174333875) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333883) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_60 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333883) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329635) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 2174333883) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329635) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_61 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329635) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329395) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174329635) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329395) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_62 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329395) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329403) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174329395) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329403) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_63 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329403) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329763) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174329403) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329763) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_64 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329763) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335795) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 2174329763) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335795) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_65 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335795) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335803) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174335795) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335803) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_66 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335803) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335523) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174335803) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335523) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_67 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335523) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335923) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174335523) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335923) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_68 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335923) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335931) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174335923) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335931) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_15_69 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335931) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (pk 4 0) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 71 (⟨L, app (bin 32 2174335931) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 16 45859) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

/-- A `2 1` arriving at phase 15 of the 4-word counter: 70 E-sends, then phase 0 of the 4-word counter. -/
theorem arr4_15 (a n : Nat) : Sends (List.replicate 70 .E) (P a 0 (app (pk 4 15) (Rt (n + 4))))
    (rep (a + 2) zw (app (pk 4 0) (Rt (n + 4)))) := by
  refine .cons (lift (a4_15_0 n) a) ?_
  refine .cons (lift (a4_15_1 n) (a + 1)) ?_
  refine .cons (lift (a4_15_2 n) ((a + 1) + 1)) ?_
  refine .cons (lift (a4_15_3 n) (((a + 1) + 1) + 0)) ?_
  refine .cons (lift (a4_15_4 n) ((((a + 1) + 1) + 0) + 0)) ?_
  refine .cons (lift (a4_15_5 n) (((((a + 1) + 1) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_6 n) ((((((a + 1) + 1) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_7 n) (((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_8 n) ((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_9 n) (((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_10 n) ((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_11 n) (((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_12 n) ((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_13 n) (((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_14 n) ((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_15 n) (((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_16 n) ((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_17 n) (((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_18 n) ((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_19 n) (((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_20 n) ((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_21 n) (((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_22 n) ((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_23 n) (((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_24 n) ((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_25 n) (((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_26 n) ((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_27 n) (((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_28 n) ((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_29 n) (((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_30 n) ((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_31 n) (((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_32 n) ((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_33 n) (((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_34 n) ((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_35 n) (((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_36 n) ((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_37 n) (((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_38 n) ((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_39 n) (((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_40 n) ((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_41 n) (((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_42 n) ((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_43 n) (((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_44 n) ((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_45 n) (((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_46 n) ((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_47 n) (((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_48 n) ((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_49 n) (((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_50 n) ((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_51 n) (((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_52 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_53 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_54 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_55 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_56 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_57 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_58 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_59 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_60 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_61 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_62 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_63 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_64 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_65 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_66 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_67 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_68 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_15_69 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  rw [show ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) = a + 2 by omega]; exact .nil _

theorem a4_16_0 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 8 71 ++ pk 4 16) (Rt (n + 2)), .E⟩ = some (onL L (rep 1 zw (app (bin 20 668471) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 54 (⟨L, app (bin 24 11776839) (Rt (n + 2)), .E⟩) = some (⟨app (bin 24 6142779) L, Rt (n + 2), .F⟩) := rfl
  obtain ⟨t0, g0⟩ := trip (n + 2) (app (bin 24 6142779) L)
  have h1 : steps 50 (onL (app (bin 24 6142779) L) (Rt (n + 2 + 1)) .C) = some (onL L (rep 1 zw (app (bin 20 668471) (Rt (n + 3)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, steps_seq trans h0 (steps_seq trans g0 (h1))⟩

theorem a4_16_1 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 668471) (Rt (n + 3)), .E⟩ = some (onL L (rep 1 zw (app (bin 24 1159987) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 183 (⟨L, app (bin 20 668471) (Rt (n + 3)), .E⟩) = some (onL L (rep 1 zw (app (bin 24 1159987) (Rt (n + 1)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, h0⟩

theorem a4_16_2 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1159987) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1159995) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1159987) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1159995) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_3 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1159995) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1159715) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1159995) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1159715) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_4 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1159715) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1160115) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1159715) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1160115) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_5 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1160115) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1160123) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1160115) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1160123) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_6 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1160123) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1155875) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 1160123) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1155875) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_7 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1155875) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1155635) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1155875) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1155635) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_8 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1155635) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1155643) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1155635) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1155643) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_9 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1155643) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1156003) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1155643) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1156003) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_10 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1156003) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1162035) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 1156003) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1162035) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_11 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1162035) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1162043) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1162035) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1162043) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_12 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1162043) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1161763) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1162043) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1161763) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_13 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1161763) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1162163) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1161763) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1162163) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_14 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1162163) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1162171) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1162163) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1162171) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_15 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1162171) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 111395) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 55 (⟨L, app (bin 24 1162171) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 111395) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_16 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 111395) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 111155) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 111395) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 111155) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_17 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 111155) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 111163) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 111155) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 111163) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_18 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 111163) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 111523) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 111163) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 111523) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_19 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 111523) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 107315) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 111523) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 107315) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_20 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 107315) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 107323) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 107315) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 107323) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_21 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 107323) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 107043) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 107323) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 107043) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_22 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 107043) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 107443) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 107043) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 107443) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_23 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 107443) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 107451) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 107443) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 107451) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_24 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 107451) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 113443) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 107451) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 113443) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_25 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 113443) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 113203) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 113443) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 113203) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_26 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 113203) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 113211) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 113203) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 113211) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_27 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 113211) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 113571) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 113211) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 113571) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_28 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 113571) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1684275) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 55 (⟨L, app (bin 24 113571) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1684275) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_29 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1684275) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1684283) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1684275) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1684283) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_30 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1684283) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1684003) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1684283) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1684003) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_31 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1684003) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1684403) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1684003) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1684403) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_32 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1684403) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1684411) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1684403) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1684411) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_33 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1684411) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1680163) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 1684411) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1680163) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_34 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1680163) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1679923) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1680163) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1679923) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_35 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1679923) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1679931) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1679923) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1679931) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_36 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1679931) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1680291) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1679931) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1680291) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_37 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1680291) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1686323) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 1680291) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1686323) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_38 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1686323) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1686331) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1686323) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1686331) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_39 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1686331) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1686051) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1686331) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1686051) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_40 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1686051) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1686451) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1686051) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1686451) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_41 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1686451) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1686459) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1686451) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1686459) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_42 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1686459) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135901987) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 63 (⟨L, app (bin 24 1686459) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135901987) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_43 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135901987) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135901747) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135901987) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135901747) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_44 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135901747) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135901755) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 135901747) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135901755) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_45 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135901755) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135902115) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135901755) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135902115) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_46 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135902115) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135897907) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 135902115) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135897907) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_47 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135897907) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135897915) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 135897907) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135897915) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_48 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135897915) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135897635) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135897915) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135897635) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_49 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135897635) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135898035) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135897635) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135898035) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_50 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135898035) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135898043) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 135898035) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135898043) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_51 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135898043) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135904035) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 135898043) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135904035) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_52 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135904035) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135903795) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135904035) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135903795) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_53 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135903795) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135903803) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 135903795) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135903803) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_54 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135903803) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135904163) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135903803) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135904163) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_16_55 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135904163) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (pk 4 13) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 63 (⟨L, app (bin 28 135904163) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 16 45875) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

/-- A `2 1` arriving at phase 16 of the 4-word counter: 56 E-sends, then phase 13 of the 4-word counter. -/
theorem arr4_16 (a n : Nat) : Sends (List.replicate 56 .E) (P a 0 (app (pk 4 16) (Rt (n + 2))))
    (rep (a + 2) zw (app (pk 4 13) (Rt (n + 3)))) := by
  refine .cons (lift (a4_16_0 n) a) ?_
  refine .cons (lift (a4_16_1 n) (a + 1)) ?_
  refine .cons (lift (a4_16_2 n) ((a + 1) + 1)) ?_
  refine .cons (lift (a4_16_3 n) (((a + 1) + 1) + 0)) ?_
  refine .cons (lift (a4_16_4 n) ((((a + 1) + 1) + 0) + 0)) ?_
  refine .cons (lift (a4_16_5 n) (((((a + 1) + 1) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_6 n) ((((((a + 1) + 1) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_7 n) (((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_8 n) ((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_9 n) (((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_10 n) ((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_11 n) (((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_12 n) ((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_13 n) (((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_14 n) ((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_15 n) (((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_16 n) ((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_17 n) (((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_18 n) ((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_19 n) (((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_20 n) ((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_21 n) (((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_22 n) ((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_23 n) (((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_24 n) ((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_25 n) (((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_26 n) ((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_27 n) (((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_28 n) ((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_29 n) (((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_30 n) ((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_31 n) (((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_32 n) ((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_33 n) (((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_34 n) ((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_35 n) (((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_36 n) ((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_37 n) (((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_38 n) ((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_39 n) (((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_40 n) ((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_41 n) (((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_42 n) ((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_43 n) (((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_44 n) ((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_45 n) (((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_46 n) ((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_47 n) (((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_48 n) ((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_49 n) (((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_50 n) ((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_51 n) (((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_52 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_53 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_54 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_16_55 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  rw [show ((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) = a + 2 by omega]; exact .nil _

theorem a4_17_0 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 8 71 ++ pk 4 17) (Rt (n + 1)), .E⟩ = some (onL L (rep 1 zw (app (bin 20 766775) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 107 (⟨L, app (bin 24 11778887) (Rt (n + 1)), .E⟩) = some (onL L (rep 1 zw (app (bin 20 766775) (Rt (n + 1)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, h0⟩

theorem a4_17_1 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 766775) (Rt (n + 1)), .E⟩ = some (onL L (rep 1 zw (app (bin 24 14267187) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 20 (⟨L, app (bin 20 766775) (Rt (n + 1)), .E⟩) = some (⟨app (bin 20 113571) L, Rt (n + 1), .F⟩) := rfl
  obtain ⟨t0, g0⟩ := trip (n + 1) (app (bin 20 113571) L)
  have h1 : steps 7 (onL (app (bin 20 113571) L) (Rt (n + 1 + 1)) .C) = some (⟨app (bin 20 113579) L, Rt (n + 2), .F⟩) := rfl
  obtain ⟨t1, g1⟩ := trip (n + 2) (app (bin 20 113579) L)
  have h2 : steps 9 (onL (app (bin 20 113579) L) (Rt (n + 2 + 1)) .C) = some (⟨app (bin 20 113587) L, Rt (n + 3), .F⟩) := rfl
  obtain ⟨t2, g2⟩ := trip (n + 3) (app (bin 20 113587) L)
  have h3 : steps 7 (onL (app (bin 20 113587) L) (Rt (n + 3 + 1)) .C) = some (⟨app (bin 20 113595) L, Rt (n + 4), .F⟩) := rfl
  obtain ⟨t3, g3⟩ := trip (n + 4) (app (bin 20 113595) L)
  have h4 : steps 198 (onL (app (bin 20 113595) L) (Rt (n + 4 + 1)) .C) = some (onL L (rep 1 zw (app (bin 24 14267187) (Rt (n + 3)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, steps_seq trans h0 (steps_seq trans g0 (steps_seq trans h1 (steps_seq trans g1 (steps_seq trans h2 (steps_seq trans g2 (steps_seq trans h3 (steps_seq trans g3 (h4))))))))⟩

theorem a4_17_2 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14267187) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14267195) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 14267187) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14267195) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_3 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14267195) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14266915) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14267195) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14266915) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_4 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14266915) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14267315) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14266915) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14267315) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_5 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14267315) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14267323) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 14267315) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14267323) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_6 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14267323) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14263075) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 14267323) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14263075) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_7 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14263075) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14262835) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14263075) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14262835) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_8 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14262835) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14262843) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 14262835) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14262843) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_9 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14262843) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14263203) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14262843) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14263203) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_10 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14263203) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14269235) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 14263203) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14269235) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_11 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14269235) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14269243) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 14269235) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14269243) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_12 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14269243) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14268963) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14269243) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14268963) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_13 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14268963) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14269363) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14268963) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14269363) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_14 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14269363) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14269371) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 14269363) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14269371) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_15 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14269371) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295285539) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 105 (⟨L, app (bin 24 14269371) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295285539) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_16 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295285539) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295285299) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 295285539) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295285299) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_17 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295285299) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295285307) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 295285299) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295285307) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_18 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295285307) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295285667) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 295285307) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295285667) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_19 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295285667) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295281459) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 295285667) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295281459) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_20 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295281459) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295281467) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 295281459) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295281467) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_21 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295281467) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295281187) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 295281467) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295281187) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_22 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295281187) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295281587) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 295281187) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295281587) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_23 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295281587) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295281595) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 295281587) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295281595) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_24 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295281595) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295287587) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 295281595) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295287587) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_25 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295287587) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295287347) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 295287587) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295287347) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_26 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295287347) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295287355) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 295287347) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295287355) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_27 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295287355) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295287715) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 295287355) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295287715) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_28 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295287715) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26850099) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 71 (⟨L, app (bin 32 295287715) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26850099) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_29 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26850099) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26850107) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 26850099) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26850107) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_30 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26850107) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26849827) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 26850107) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26849827) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_31 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26849827) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26850227) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 26849827) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26850227) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_32 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26850227) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26850235) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 26850227) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26850235) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_33 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26850235) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26845987) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 26850235) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26845987) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_34 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26845987) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26845747) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 26845987) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26845747) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_35 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26845747) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26845755) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 26845747) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26845755) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_36 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26845755) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26846115) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 26845755) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26846115) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_37 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26846115) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26852147) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 26846115) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26852147) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_38 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26852147) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26852155) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 26852147) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26852155) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_39 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26852155) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26851875) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 26852155) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26851875) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_40 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26851875) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26852275) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 26851875) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26852275) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_41 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26852275) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26852283) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 26852275) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26852283) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_42 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26852283) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429503267) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 71 (⟨L, app (bin 32 26852283) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429503267) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_43 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429503267) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429503027) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 429503267) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429503027) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_44 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429503027) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429503035) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 429503027) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429503035) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_45 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429503035) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429503395) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 429503035) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429503395) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_46 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429503395) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429499187) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 429503395) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429499187) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_47 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429499187) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429499195) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 429499187) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429499195) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_48 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429499195) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429498915) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 429499195) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429498915) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_49 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429498915) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429499315) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 429498915) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429499315) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_50 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429499315) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429499323) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 429499315) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429499323) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_51 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429499323) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429505315) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 429499323) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429505315) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_52 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429505315) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429505075) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 429505315) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429505075) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_53 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429505075) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429505083) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 429505075) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429505083) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_54 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429505083) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429505443) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 429505083) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429505443) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_55 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429505443) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789241651) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 79 (⟨L, app (bin 32 429505443) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789241651) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_56 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789241651) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789241659) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 34789241651) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789241659) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_57 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789241659) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789241379) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 34789241659) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789241379) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_58 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789241379) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789241779) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 34789241379) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789241779) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_59 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789241779) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789241787) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 34789241779) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789241787) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_60 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789241787) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789237539) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 36 34789241787) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789237539) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_61 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789237539) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789237299) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 34789237539) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789237299) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_62 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789237299) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789237307) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 34789237299) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789237307) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_63 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789237307) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789237667) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 34789237307) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789237667) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_64 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789237667) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789243699) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 36 34789237667) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789243699) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_65 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789243699) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789243707) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 34789243699) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789243707) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_66 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789243707) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789243427) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 34789243707) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789243427) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_67 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789243427) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789243827) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 34789243427) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789243827) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_68 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789243827) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789243835) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 34789243827) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789243835) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_17_69 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789243835) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (pk 4 0) (Rt (n + 5)))) q) := by
  intro L
  have h0 : steps 79 (⟨L, app (bin 36 34789243835) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 16 45859) (Rt (n + 5)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

/-- A `2 1` arriving at phase 17 of the 4-word counter: 70 E-sends, then phase 0 of the 4-word counter. -/
theorem arr4_17 (a n : Nat) : Sends (List.replicate 70 .E) (P a 0 (app (pk 4 17) (Rt (n + 1))))
    (rep (a + 2) zw (app (pk 4 0) (Rt (n + 5)))) := by
  refine .cons (lift (a4_17_0 n) a) ?_
  refine .cons (lift (a4_17_1 n) (a + 1)) ?_
  refine .cons (lift (a4_17_2 n) ((a + 1) + 1)) ?_
  refine .cons (lift (a4_17_3 n) (((a + 1) + 1) + 0)) ?_
  refine .cons (lift (a4_17_4 n) ((((a + 1) + 1) + 0) + 0)) ?_
  refine .cons (lift (a4_17_5 n) (((((a + 1) + 1) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_6 n) ((((((a + 1) + 1) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_7 n) (((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_8 n) ((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_9 n) (((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_10 n) ((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_11 n) (((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_12 n) ((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_13 n) (((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_14 n) ((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_15 n) (((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_16 n) ((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_17 n) (((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_18 n) ((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_19 n) (((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_20 n) ((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_21 n) (((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_22 n) ((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_23 n) (((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_24 n) ((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_25 n) (((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_26 n) ((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_27 n) (((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_28 n) ((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_29 n) (((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_30 n) ((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_31 n) (((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_32 n) ((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_33 n) (((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_34 n) ((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_35 n) (((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_36 n) ((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_37 n) (((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_38 n) ((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_39 n) (((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_40 n) ((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_41 n) (((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_42 n) ((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_43 n) (((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_44 n) ((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_45 n) (((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_46 n) ((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_47 n) (((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_48 n) ((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_49 n) (((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_50 n) ((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_51 n) (((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_52 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_53 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_54 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_55 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_56 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_57 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_58 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_59 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_60 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_61 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_62 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_63 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_64 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_65 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_66 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_67 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_68 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_17_69 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  rw [show ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) = a + 2 by omega]; exact .nil _

theorem a4_18_0 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 8 71 ++ pk 4 18) (Rt (n + 4)), .E⟩ = some (onL L (rep 1 zw (app (bin 20 667703) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 55 (⟨L, app (bin 24 10691399) (Rt (n + 4)), .E⟩) = some (onL L (rep 1 zw (app (bin 20 667703) (Rt (n + 4)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, h0⟩

theorem a4_18_1 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 667703) (Rt (n + 4)), .E⟩ = some (onL L (rep 1 zw (app (bin 20 897843) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 137 (⟨L, app (bin 20 667703) (Rt (n + 4)), .E⟩) = some (onL L (rep 1 zw (app (bin 20 897843) (Rt (n + 3)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, h0⟩

theorem a4_18_2 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 897843) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 897851) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 20 897843) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 897851) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_3 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 897851) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 897571) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 897851) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 897571) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_4 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 897571) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 897971) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 897571) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 897971) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_5 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 897971) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 897979) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 20 897971) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 897979) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_6 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 897979) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 893731) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 20 897979) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 893731) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_7 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 893731) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 893491) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 893731) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 893491) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_8 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 893491) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 893499) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 20 893491) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 893499) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_9 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 893499) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 893859) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 893499) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 893859) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_10 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 893859) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 899891) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 20 893859) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 899891) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_11 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 899891) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 899899) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 20 899891) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 899899) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_12 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 899899) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 899619) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 899899) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 899619) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_13 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 899619) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 900019) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 899619) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 900019) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_14 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 900019) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 900027) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 20 900019) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 900027) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_15 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 900027) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18461475) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 97 (⟨L, app (bin 20 900027) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18461475) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_16 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18461475) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18461235) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18461475) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18461235) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_17 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18461235) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18461243) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 18461235) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18461243) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_18 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18461243) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18461603) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18461243) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18461603) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_19 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18461603) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18457395) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 18461603) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18457395) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_20 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18457395) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18457403) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 18457395) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18457403) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_21 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18457403) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18457123) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18457403) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18457123) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_22 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18457123) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18457523) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18457123) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18457523) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_23 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18457523) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18457531) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 18457523) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18457531) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_24 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18457531) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18463523) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 18457531) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18463523) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_25 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18463523) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18463283) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18463523) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18463283) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_26 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18463283) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18463291) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 18463283) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18463291) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_27 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18463291) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18463651) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18463291) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18463651) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_28 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18463651) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1684275) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 63 (⟨L, app (bin 28 18463651) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1684275) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_29 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1684275) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1684283) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 1684275) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1684283) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_30 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1684283) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1684003) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1684283) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1684003) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_31 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1684003) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1684403) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1684003) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1684403) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_32 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1684403) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1684411) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 1684403) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1684411) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_33 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1684411) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1680163) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 1684411) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1680163) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_34 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1680163) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1679923) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1680163) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1679923) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_35 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1679923) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1679931) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 1679923) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1679931) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_36 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1679931) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1680291) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1679931) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1680291) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_37 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1680291) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1686323) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 1680291) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1686323) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_38 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1686323) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1686331) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 1686323) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1686331) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_39 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1686331) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1686051) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1686331) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1686051) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_40 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1686051) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1686451) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1686051) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1686451) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_41 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1686451) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1686459) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 1686451) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1686459) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_42 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1686459) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26850083) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 63 (⟨L, app (bin 28 1686459) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26850083) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_43 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26850083) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26849843) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26850083) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26849843) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_44 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26849843) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26849851) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26849843) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26849851) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_45 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26849851) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26850211) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26849851) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26850211) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_46 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26850211) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26846003) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 26850211) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26846003) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_47 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26846003) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26846011) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26846003) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26846011) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_48 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26846011) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26845731) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26846011) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26845731) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_49 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26845731) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26846131) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26845731) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26846131) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_50 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26846131) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26846139) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26846131) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26846139) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_51 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26846139) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26852131) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 26846139) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26852131) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_52 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26852131) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26851891) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26852131) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26851891) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_53 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26851891) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26851899) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26851891) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26851899) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_54 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26851899) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26852259) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26851899) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26852259) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_55 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26852259) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333747) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 71 (⟨L, app (bin 28 26852259) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333747) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_56 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333747) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333755) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174333747) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333755) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_57 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333755) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333475) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174333755) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333475) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_58 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333475) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333875) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174333475) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333875) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_59 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333875) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333883) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174333875) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333883) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_60 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333883) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329635) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 2174333883) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329635) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_61 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329635) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329395) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174329635) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329395) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_62 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329395) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329403) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174329395) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329403) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_63 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329403) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329763) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174329403) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329763) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_64 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329763) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335795) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 2174329763) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335795) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_65 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335795) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335803) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174335795) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335803) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_66 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335803) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335523) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174335803) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335523) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_67 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335523) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335923) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174335523) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335923) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_68 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335923) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335931) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174335923) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335931) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_18_69 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335931) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (pk 4 0) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 71 (⟨L, app (bin 32 2174335931) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 16 45859) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

/-- A `2 1` arriving at phase 18 of the 4-word counter: 70 E-sends, then phase 0 of the 4-word counter. -/
theorem arr4_18 (a n : Nat) : Sends (List.replicate 70 .E) (P a 0 (app (pk 4 18) (Rt (n + 4))))
    (rep (a + 2) zw (app (pk 4 0) (Rt (n + 4)))) := by
  refine .cons (lift (a4_18_0 n) a) ?_
  refine .cons (lift (a4_18_1 n) (a + 1)) ?_
  refine .cons (lift (a4_18_2 n) ((a + 1) + 1)) ?_
  refine .cons (lift (a4_18_3 n) (((a + 1) + 1) + 0)) ?_
  refine .cons (lift (a4_18_4 n) ((((a + 1) + 1) + 0) + 0)) ?_
  refine .cons (lift (a4_18_5 n) (((((a + 1) + 1) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_6 n) ((((((a + 1) + 1) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_7 n) (((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_8 n) ((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_9 n) (((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_10 n) ((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_11 n) (((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_12 n) ((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_13 n) (((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_14 n) ((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_15 n) (((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_16 n) ((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_17 n) (((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_18 n) ((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_19 n) (((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_20 n) ((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_21 n) (((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_22 n) ((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_23 n) (((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_24 n) ((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_25 n) (((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_26 n) ((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_27 n) (((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_28 n) ((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_29 n) (((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_30 n) ((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_31 n) (((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_32 n) ((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_33 n) (((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_34 n) ((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_35 n) (((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_36 n) ((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_37 n) (((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_38 n) ((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_39 n) (((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_40 n) ((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_41 n) (((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_42 n) ((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_43 n) (((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_44 n) ((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_45 n) (((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_46 n) ((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_47 n) (((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_48 n) ((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_49 n) (((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_50 n) ((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_51 n) (((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_52 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_53 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_54 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_55 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_56 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_57 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_58 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_59 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_60 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_61 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_62 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_63 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_64 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_65 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_66 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_67 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_68 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_18_69 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  rw [show ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) = a + 2 by omega]; exact .nil _

theorem a4_19_0 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 8 71 ++ pk 4 19) (Rt (n + 4)), .E⟩ = some (onL L (rep 1 zw (app (bin 20 656183) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 63 (⟨L, app (bin 24 10629959) (Rt (n + 4)), .E⟩) = some (onL L (rep 1 zw (app (bin 20 656183) (Rt (n + 4)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, h0⟩

theorem a4_19_1 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 656183) (Rt (n + 4)), .E⟩ = some (onL L (rep 1 zw (app (bin 20 897843) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 145 (⟨L, app (bin 20 656183) (Rt (n + 4)), .E⟩) = some (onL L (rep 1 zw (app (bin 20 897843) (Rt (n + 3)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, h0⟩

theorem a4_19_2 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 897843) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 897851) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 20 897843) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 897851) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_3 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 897851) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 897571) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 897851) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 897571) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_4 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 897571) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 897971) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 897571) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 897971) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_5 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 897971) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 897979) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 20 897971) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 897979) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_6 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 897979) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 893731) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 20 897979) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 893731) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_7 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 893731) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 893491) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 893731) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 893491) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_8 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 893491) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 893499) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 20 893491) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 893499) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_9 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 893499) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 893859) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 893499) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 893859) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_10 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 893859) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 899891) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 20 893859) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 899891) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_11 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 899891) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 899899) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 20 899891) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 899899) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_12 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 899899) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 899619) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 899899) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 899619) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_13 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 899619) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 900019) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 899619) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 900019) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_14 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 900019) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 900027) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 20 900019) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 900027) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_15 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 900027) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18461475) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 97 (⟨L, app (bin 20 900027) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18461475) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_16 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18461475) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18461235) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18461475) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18461235) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_17 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18461235) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18461243) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 18461235) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18461243) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_18 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18461243) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18461603) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18461243) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18461603) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_19 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18461603) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18457395) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 18461603) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18457395) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_20 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18457395) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18457403) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 18457395) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18457403) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_21 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18457403) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18457123) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18457403) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18457123) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_22 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18457123) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18457523) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18457123) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18457523) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_23 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18457523) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18457531) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 18457523) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18457531) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_24 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18457531) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18463523) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 18457531) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18463523) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_25 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18463523) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18463283) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18463523) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18463283) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_26 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18463283) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18463291) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 18463283) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18463291) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_27 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18463291) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18463651) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18463291) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18463651) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_28 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18463651) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1684275) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 63 (⟨L, app (bin 28 18463651) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1684275) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_29 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1684275) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1684283) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 1684275) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1684283) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_30 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1684283) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1684003) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1684283) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1684003) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_31 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1684003) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1684403) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1684003) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1684403) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_32 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1684403) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1684411) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 1684403) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1684411) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_33 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1684411) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1680163) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 1684411) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1680163) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_34 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1680163) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1679923) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1680163) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1679923) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_35 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1679923) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1679931) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 1679923) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1679931) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_36 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1679931) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1680291) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1679931) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1680291) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_37 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1680291) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1686323) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 1680291) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1686323) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_38 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1686323) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1686331) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 1686323) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1686331) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_39 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1686331) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1686051) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1686331) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1686051) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_40 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1686051) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1686451) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1686051) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1686451) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_41 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1686451) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1686459) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 1686451) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1686459) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_42 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1686459) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26850083) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 63 (⟨L, app (bin 28 1686459) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26850083) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_43 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26850083) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26849843) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26850083) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26849843) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_44 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26849843) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26849851) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26849843) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26849851) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_45 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26849851) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26850211) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26849851) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26850211) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_46 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26850211) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26846003) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 26850211) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26846003) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_47 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26846003) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26846011) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26846003) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26846011) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_48 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26846011) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26845731) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26846011) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26845731) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_49 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26845731) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26846131) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26845731) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26846131) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_50 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26846131) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26846139) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26846131) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26846139) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_51 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26846139) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26852131) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 26846139) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26852131) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_52 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26852131) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26851891) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26852131) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26851891) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_53 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26851891) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26851899) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26851891) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26851899) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_54 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26851899) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26852259) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26851899) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26852259) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_55 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26852259) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333747) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 71 (⟨L, app (bin 28 26852259) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333747) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_56 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333747) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333755) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174333747) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333755) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_57 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333755) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333475) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174333755) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333475) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_58 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333475) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333875) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174333475) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333875) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_59 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333875) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333883) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174333875) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333883) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_60 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333883) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329635) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 2174333883) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329635) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_61 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329635) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329395) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174329635) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329395) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_62 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329395) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329403) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174329395) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329403) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_63 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329403) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329763) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174329403) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329763) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_64 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329763) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335795) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 2174329763) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335795) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_65 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335795) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335803) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174335795) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335803) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_66 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335803) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335523) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174335803) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335523) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_67 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335523) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335923) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174335523) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335923) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_68 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335923) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335931) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174335923) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335931) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_19_69 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335931) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (pk 4 0) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 71 (⟨L, app (bin 32 2174335931) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 16 45859) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

/-- A `2 1` arriving at phase 19 of the 4-word counter: 70 E-sends, then phase 0 of the 4-word counter. -/
theorem arr4_19 (a n : Nat) : Sends (List.replicate 70 .E) (P a 0 (app (pk 4 19) (Rt (n + 4))))
    (rep (a + 2) zw (app (pk 4 0) (Rt (n + 4)))) := by
  refine .cons (lift (a4_19_0 n) a) ?_
  refine .cons (lift (a4_19_1 n) (a + 1)) ?_
  refine .cons (lift (a4_19_2 n) ((a + 1) + 1)) ?_
  refine .cons (lift (a4_19_3 n) (((a + 1) + 1) + 0)) ?_
  refine .cons (lift (a4_19_4 n) ((((a + 1) + 1) + 0) + 0)) ?_
  refine .cons (lift (a4_19_5 n) (((((a + 1) + 1) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_6 n) ((((((a + 1) + 1) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_7 n) (((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_8 n) ((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_9 n) (((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_10 n) ((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_11 n) (((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_12 n) ((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_13 n) (((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_14 n) ((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_15 n) (((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_16 n) ((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_17 n) (((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_18 n) ((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_19 n) (((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_20 n) ((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_21 n) (((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_22 n) ((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_23 n) (((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_24 n) ((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_25 n) (((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_26 n) ((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_27 n) (((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_28 n) ((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_29 n) (((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_30 n) ((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_31 n) (((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_32 n) ((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_33 n) (((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_34 n) ((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_35 n) (((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_36 n) ((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_37 n) (((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_38 n) ((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_39 n) (((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_40 n) ((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_41 n) (((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_42 n) ((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_43 n) (((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_44 n) ((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_45 n) (((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_46 n) ((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_47 n) (((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_48 n) ((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_49 n) (((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_50 n) ((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_51 n) (((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_52 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_53 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_54 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_55 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_56 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_57 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_58 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_59 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_60 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_61 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_62 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_63 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_64 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_65 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_66 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_67 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_68 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_19_69 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  rw [show ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) = a + 2 by omega]; exact .nil _

theorem a4_20_0 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 8 71 ++ pk 4 20) (Rt (n + 3)), .E⟩ = some (onL L (rep 1 zw (app (bin 20 768823) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 97 (⟨L, app (bin 24 10632007) (Rt (n + 3)), .E⟩) = some (onL L (rep 1 zw (app (bin 20 768823) (Rt (n + 3)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, h0⟩

theorem a4_20_1 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 768823) (Rt (n + 3)), .E⟩ = some (onL L (rep 1 zw (app (bin 24 14267187) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 22 (⟨L, app (bin 20 768823) (Rt (n + 3)), .E⟩) = some (⟨app (bin 20 113211) L, Rt (n + 3), .F⟩) := rfl
  obtain ⟨t0, g0⟩ := trip (n + 3) (app (bin 20 113211) L)
  have h1 : steps 35 (onL (app (bin 20 113211) L) (Rt (n + 3 + 1)) .C) = some (⟨app (bin 20 113595) L, Rt (n + 4), .F⟩) := rfl
  obtain ⟨t1, g1⟩ := trip (n + 4) (app (bin 20 113595) L)
  have h2 : steps 198 (onL (app (bin 20 113595) L) (Rt (n + 4 + 1)) .C) = some (onL L (rep 1 zw (app (bin 24 14267187) (Rt (n + 3)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, steps_seq trans h0 (steps_seq trans g0 (steps_seq trans h1 (steps_seq trans g1 (h2))))⟩

theorem a4_20_2 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14267187) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14267195) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 14267187) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14267195) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_3 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14267195) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14266915) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14267195) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14266915) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_4 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14266915) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14267315) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14266915) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14267315) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_5 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14267315) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14267323) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 14267315) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14267323) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_6 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14267323) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14263075) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 14267323) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14263075) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_7 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14263075) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14262835) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14263075) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14262835) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_8 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14262835) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14262843) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 14262835) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14262843) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_9 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14262843) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14263203) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14262843) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14263203) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_10 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14263203) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14269235) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 14263203) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14269235) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_11 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14269235) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14269243) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 14269235) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14269243) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_12 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14269243) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14268963) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14269243) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14268963) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_13 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14268963) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14269363) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14268963) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14269363) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_14 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14269363) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14269371) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 14269363) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14269371) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_15 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14269371) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295285539) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 105 (⟨L, app (bin 24 14269371) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295285539) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_16 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295285539) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295285299) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 295285539) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295285299) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_17 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295285299) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295285307) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 295285299) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295285307) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_18 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295285307) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295285667) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 295285307) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295285667) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_19 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295285667) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295281459) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 295285667) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295281459) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_20 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295281459) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295281467) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 295281459) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295281467) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_21 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295281467) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295281187) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 295281467) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295281187) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_22 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295281187) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295281587) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 295281187) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295281587) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_23 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295281587) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295281595) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 295281587) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295281595) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_24 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295281595) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295287587) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 295281595) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295287587) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_25 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295287587) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295287347) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 295287587) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295287347) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_26 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295287347) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295287355) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 295287347) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295287355) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_27 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295287355) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 295287715) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 295287355) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 295287715) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_28 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 295287715) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26850099) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 71 (⟨L, app (bin 32 295287715) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26850099) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_29 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26850099) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26850107) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 26850099) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26850107) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_30 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26850107) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26849827) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 26850107) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26849827) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_31 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26849827) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26850227) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 26849827) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26850227) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_32 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26850227) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26850235) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 26850227) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26850235) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_33 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26850235) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26845987) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 26850235) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26845987) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_34 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26845987) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26845747) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 26845987) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26845747) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_35 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26845747) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26845755) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 26845747) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26845755) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_36 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26845755) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26846115) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 26845755) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26846115) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_37 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26846115) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26852147) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 26846115) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26852147) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_38 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26852147) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26852155) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 26852147) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26852155) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_39 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26852155) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26851875) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 26852155) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26851875) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_40 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26851875) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26852275) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 26851875) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26852275) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_41 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26852275) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 26852283) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 26852275) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 26852283) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_42 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 26852283) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429503267) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 71 (⟨L, app (bin 32 26852283) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429503267) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_43 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429503267) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429503027) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 429503267) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429503027) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_44 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429503027) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429503035) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 429503027) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429503035) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_45 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429503035) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429503395) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 429503035) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429503395) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_46 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429503395) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429499187) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 429503395) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429499187) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_47 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429499187) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429499195) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 429499187) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429499195) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_48 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429499195) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429498915) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 429499195) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429498915) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_49 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429498915) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429499315) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 429498915) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429499315) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_50 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429499315) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429499323) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 429499315) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429499323) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_51 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429499323) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429505315) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 429499323) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429505315) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_52 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429505315) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429505075) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 429505315) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429505075) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_53 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429505075) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429505083) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 429505075) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429505083) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_54 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429505083) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 429505443) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 429505083) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 429505443) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_55 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 429505443) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789241651) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 79 (⟨L, app (bin 32 429505443) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789241651) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_56 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789241651) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789241659) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 34789241651) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789241659) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_57 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789241659) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789241379) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 34789241659) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789241379) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_58 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789241379) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789241779) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 34789241379) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789241779) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_59 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789241779) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789241787) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 34789241779) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789241787) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_60 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789241787) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789237539) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 36 34789241787) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789237539) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_61 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789237539) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789237299) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 34789237539) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789237299) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_62 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789237299) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789237307) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 34789237299) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789237307) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_63 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789237307) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789237667) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 34789237307) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789237667) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_64 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789237667) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789243699) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 36 34789237667) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789243699) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_65 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789243699) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789243707) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 34789243699) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789243707) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_66 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789243707) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789243427) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 34789243707) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789243427) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_67 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789243427) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789243827) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 34789243427) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789243827) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_68 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789243827) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 34789243835) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 34789243827) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 34789243835) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_20_69 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 34789243835) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (pk 4 0) (Rt (n + 5)))) q) := by
  intro L
  have h0 : steps 79 (⟨L, app (bin 36 34789243835) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 16 45859) (Rt (n + 5)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

/-- A `2 1` arriving at phase 20 of the 4-word counter: 70 E-sends, then phase 0 of the 4-word counter. -/
theorem arr4_20 (a n : Nat) : Sends (List.replicate 70 .E) (P a 0 (app (pk 4 20) (Rt (n + 3))))
    (rep (a + 2) zw (app (pk 4 0) (Rt (n + 5)))) := by
  refine .cons (lift (a4_20_0 n) a) ?_
  refine .cons (lift (a4_20_1 n) (a + 1)) ?_
  refine .cons (lift (a4_20_2 n) ((a + 1) + 1)) ?_
  refine .cons (lift (a4_20_3 n) (((a + 1) + 1) + 0)) ?_
  refine .cons (lift (a4_20_4 n) ((((a + 1) + 1) + 0) + 0)) ?_
  refine .cons (lift (a4_20_5 n) (((((a + 1) + 1) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_6 n) ((((((a + 1) + 1) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_7 n) (((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_8 n) ((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_9 n) (((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_10 n) ((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_11 n) (((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_12 n) ((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_13 n) (((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_14 n) ((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_15 n) (((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_16 n) ((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_17 n) (((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_18 n) ((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_19 n) (((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_20 n) ((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_21 n) (((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_22 n) ((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_23 n) (((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_24 n) ((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_25 n) (((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_26 n) ((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_27 n) (((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_28 n) ((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_29 n) (((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_30 n) ((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_31 n) (((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_32 n) ((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_33 n) (((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_34 n) ((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_35 n) (((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_36 n) ((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_37 n) (((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_38 n) ((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_39 n) (((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_40 n) ((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_41 n) (((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_42 n) ((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_43 n) (((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_44 n) ((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_45 n) (((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_46 n) ((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_47 n) (((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_48 n) ((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_49 n) (((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_50 n) ((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_51 n) (((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_52 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_53 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_54 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_55 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_56 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_57 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_58 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_59 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_60 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_61 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_62 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_63 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_64 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_65 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_66 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_67 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_68 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_20_69 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  rw [show ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) = a + 2 by omega]; exact .nil _

theorem a4_21_0 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 8 71 ++ pk 4 21) (Rt (n + 0)), .E⟩ = some (onL L (rep 1 zw (app (bin 20 669751) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 55 (⟨L, app (bin 24 10724167) (Rt (n + 0)), .E⟩) = some (onL L (rep 1 zw (app (bin 20 669751) (Rt (n + 0)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, h0⟩

theorem a4_21_1 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 669751) (Rt (n + 0)), .E⟩ = some (onL L (rep 1 zw (app (bin 20 897843) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 46 (⟨L, app (bin 20 669751) (Rt (n + 0)), .E⟩) = some (⟨app (bin 20 375483) L, Rt (n + 0), .F⟩) := rfl
  obtain ⟨t0, g0⟩ := trip (n + 0) (app (bin 20 375483) L)
  have h1 : steps 57 (onL (app (bin 20 375483) L) (Rt (n + 0 + 1)) .C) = some (⟨app (bin 20 637859) L, Rt (n + 1), .F⟩) := rfl
  obtain ⟨t1, g1⟩ := trip (n + 1) (app (bin 20 637859) L)
  have h2 : steps 7 (onL (app (bin 20 637859) L) (Rt (n + 1 + 1)) .C) = some (⟨app (bin 20 637867) L, Rt (n + 2), .F⟩) := rfl
  obtain ⟨t2, g2⟩ := trip (n + 2) (app (bin 20 637867) L)
  have h3 : steps 9 (onL (app (bin 20 637867) L) (Rt (n + 2 + 1)) .C) = some (⟨app (bin 20 637875) L, Rt (n + 3), .F⟩) := rfl
  obtain ⟨t3, g3⟩ := trip (n + 3) (app (bin 20 637875) L)
  have h4 : steps 7 (onL (app (bin 20 637875) L) (Rt (n + 3 + 1)) .C) = some (⟨app (bin 20 637883) L, Rt (n + 4), .F⟩) := rfl
  obtain ⟨t4, g4⟩ := trip (n + 4) (app (bin 20 637883) L)
  have h5 : steps 72 (onL (app (bin 20 637883) L) (Rt (n + 4 + 1)) .C) = some (onL L (rep 1 zw (app (bin 20 897843) (Rt (n + 4)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, steps_seq trans h0 (steps_seq trans g0 (steps_seq trans h1 (steps_seq trans g1 (steps_seq trans h2 (steps_seq trans g2 (steps_seq trans h3 (steps_seq trans g3 (steps_seq trans h4 (steps_seq trans g4 (h5))))))))))⟩

theorem a4_21_2 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 897843) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 897851) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 20 897843) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 897851) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_3 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 897851) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 897571) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 897851) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 897571) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_4 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 897571) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 897971) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 897571) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 897971) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_5 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 897971) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 897979) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 20 897971) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 897979) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_6 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 897979) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 893731) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 20 897979) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 893731) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_7 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 893731) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 893491) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 893731) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 893491) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_8 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 893491) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 893499) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 20 893491) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 893499) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_9 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 893499) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 893859) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 893499) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 893859) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_10 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 893859) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 899891) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 20 893859) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 899891) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_11 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 899891) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 899899) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 20 899891) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 899899) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_12 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 899899) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 899619) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 899899) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 899619) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_13 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 899619) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 900019) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 20 899619) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 900019) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_14 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 900019) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 20 900027) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 20 900019) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 20 900027) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_15 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 900027) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18461475) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 97 (⟨L, app (bin 20 900027) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18461475) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_16 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18461475) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18461235) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18461475) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18461235) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_17 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18461235) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18461243) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 18461235) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18461243) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_18 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18461243) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18461603) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18461243) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18461603) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_19 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18461603) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18457395) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 18461603) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18457395) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_20 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18457395) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18457403) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 18457395) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18457403) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_21 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18457403) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18457123) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18457403) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18457123) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_22 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18457123) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18457523) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18457123) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18457523) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_23 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18457523) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18457531) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 18457523) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18457531) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_24 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18457531) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18463523) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 18457531) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18463523) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_25 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18463523) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18463283) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18463523) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18463283) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_26 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18463283) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18463291) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 18463283) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18463291) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_27 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18463291) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 18463651) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 18463291) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 18463651) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_28 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 18463651) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1684275) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 63 (⟨L, app (bin 28 18463651) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1684275) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_29 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1684275) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1684283) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 1684275) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1684283) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_30 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1684283) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1684003) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1684283) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1684003) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_31 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1684003) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1684403) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1684003) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1684403) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_32 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1684403) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1684411) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 1684403) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1684411) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_33 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1684411) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1680163) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 1684411) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1680163) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_34 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1680163) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1679923) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1680163) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1679923) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_35 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1679923) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1679931) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 1679923) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1679931) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_36 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1679931) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1680291) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1679931) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1680291) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_37 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1680291) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1686323) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 1680291) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1686323) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_38 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1686323) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1686331) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 1686323) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1686331) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_39 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1686331) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1686051) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1686331) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1686051) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_40 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1686051) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1686451) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 1686051) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1686451) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_41 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1686451) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 1686459) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 1686451) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 1686459) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_42 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 1686459) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26850083) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 63 (⟨L, app (bin 28 1686459) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26850083) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_43 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26850083) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26849843) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26850083) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26849843) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_44 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26849843) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26849851) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26849843) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26849851) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_45 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26849851) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26850211) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26849851) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26850211) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_46 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26850211) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26846003) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 26850211) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26846003) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_47 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26846003) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26846011) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26846003) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26846011) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_48 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26846011) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26845731) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26846011) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26845731) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_49 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26845731) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26846131) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26845731) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26846131) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_50 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26846131) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26846139) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26846131) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26846139) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_51 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26846139) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26852131) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 26846139) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26852131) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_52 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26852131) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26851891) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26852131) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26851891) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_53 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26851891) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26851899) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 26851891) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26851899) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_54 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26851899) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 26852259) (Rt (n + 2)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 26851899) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 26852259) (Rt (n + 2)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_55 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 26852259) (Rt (n + 2)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333747) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 71 (⟨L, app (bin 28 26852259) (Rt (n + 2)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333747) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_56 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333747) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333755) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174333747) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333755) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_57 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333755) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333475) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174333755) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333475) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_58 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333475) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333875) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174333475) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333875) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_59 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333875) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174333883) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174333875) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174333883) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_60 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174333883) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329635) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 2174333883) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329635) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_61 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329635) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329395) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174329635) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329395) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_62 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329395) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329403) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174329395) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329403) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_63 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329403) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174329763) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174329403) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174329763) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_64 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174329763) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335795) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 32 2174329763) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335795) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_65 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335795) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335803) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174335795) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335803) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_66 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335803) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335523) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174335803) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335523) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_67 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335523) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335923) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 32 2174335523) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335923) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_68 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335923) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 32 2174335931) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 32 2174335923) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 32 2174335931) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_21_69 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 32 2174335931) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (pk 4 0) (Rt (n + 5)))) q) := by
  intro L
  have h0 : steps 71 (⟨L, app (bin 32 2174335931) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 16 45859) (Rt (n + 5)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

/-- A `2 1` arriving at phase 21 of the 4-word counter: 70 E-sends, then phase 0 of the 4-word counter. -/
theorem arr4_21 (a n : Nat) : Sends (List.replicate 70 .E) (P a 0 (app (pk 4 21) (Rt (n + 0))))
    (rep (a + 2) zw (app (pk 4 0) (Rt (n + 5)))) := by
  refine .cons (lift (a4_21_0 n) a) ?_
  refine .cons (lift (a4_21_1 n) (a + 1)) ?_
  refine .cons (lift (a4_21_2 n) ((a + 1) + 1)) ?_
  refine .cons (lift (a4_21_3 n) (((a + 1) + 1) + 0)) ?_
  refine .cons (lift (a4_21_4 n) ((((a + 1) + 1) + 0) + 0)) ?_
  refine .cons (lift (a4_21_5 n) (((((a + 1) + 1) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_6 n) ((((((a + 1) + 1) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_7 n) (((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_8 n) ((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_9 n) (((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_10 n) ((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_11 n) (((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_12 n) ((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_13 n) (((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_14 n) ((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_15 n) (((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_16 n) ((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_17 n) (((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_18 n) ((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_19 n) (((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_20 n) ((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_21 n) (((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_22 n) ((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_23 n) (((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_24 n) ((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_25 n) (((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_26 n) ((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_27 n) (((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_28 n) ((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_29 n) (((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_30 n) ((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_31 n) (((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_32 n) ((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_33 n) (((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_34 n) ((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_35 n) (((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_36 n) ((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_37 n) (((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_38 n) ((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_39 n) (((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_40 n) ((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_41 n) (((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_42 n) ((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_43 n) (((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_44 n) ((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_45 n) (((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_46 n) ((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_47 n) (((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_48 n) ((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_49 n) (((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_50 n) ((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_51 n) (((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_52 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_53 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_54 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_55 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_56 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_57 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_58 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_59 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_60 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_61 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_62 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_63 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_64 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_65 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_66 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_67 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_68 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_21_69 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  rw [show ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) = a + 2 by omega]; exact .nil _

theorem a4_22_0 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 8 71 ++ pk 4 22) (Rt (n + 2)), .E⟩ = some (onL L (rep 1 zw (app (bin 20 734007) (Rt (n + 6)))) q) := by
  intro L
  have h0 : steps 34 (⟨L, app (bin 24 12268359) (Rt (n + 2)), .E⟩) = some (⟨app (bin 24 6142883) L, Rt (n + 2), .F⟩) := rfl
  obtain ⟨t0, g0⟩ := trip (n + 2) (app (bin 24 6142883) L)
  have h1 : steps 7 (onL (app (bin 24 6142883) L) (Rt (n + 2 + 1)) .C) = some (⟨app (bin 24 6142891) L, Rt (n + 3), .F⟩) := rfl
  obtain ⟨t1, g1⟩ := trip (n + 3) (app (bin 24 6142891) L)
  have h2 : steps 9 (onL (app (bin 24 6142891) L) (Rt (n + 3 + 1)) .C) = some (⟨app (bin 24 6142899) L, Rt (n + 4), .F⟩) := rfl
  obtain ⟨t2, g2⟩ := trip (n + 4) (app (bin 24 6142899) L)
  have h3 : steps 7 (onL (app (bin 24 6142899) L) (Rt (n + 4 + 1)) .C) = some (⟨app (bin 24 6142907) L, Rt (n + 5), .F⟩) := rfl
  obtain ⟨t3, g3⟩ := trip (n + 5) (app (bin 24 6142907) L)
  have h4 : steps 42 (onL (app (bin 24 6142907) L) (Rt (n + 5 + 1)) .C) = some (onL L (rep 1 zw (app (bin 20 734007) (Rt (n + 6)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, steps_seq trans h0 (steps_seq trans g0 (steps_seq trans h1 (steps_seq trans g1 (steps_seq trans h2 (steps_seq trans g2 (steps_seq trans h3 (steps_seq trans g3 (h4))))))))⟩

theorem a4_22_1 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 734007) (Rt (n + 6)), .E⟩ = some (onL L (rep 1 zw (app (bin 24 14529331) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 233 (⟨L, app (bin 20 734007) (Rt (n + 6)), .E⟩) = some (onL L (rep 1 zw (app (bin 24 14529331) (Rt (n + 4)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, h0⟩

theorem a4_22_2 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14529331) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14529339) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 14529331) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14529339) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_3 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14529339) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14529059) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14529339) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14529059) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_4 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14529059) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14529459) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14529059) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14529459) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_5 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14529459) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14529467) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 14529459) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14529467) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_6 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14529467) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14525219) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 14529467) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14525219) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_7 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14525219) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14524979) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14525219) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14524979) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_8 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14524979) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14524987) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 14524979) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14524987) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_9 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14524987) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14525347) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14524987) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14525347) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_10 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14525347) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14531379) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 14525347) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14531379) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_11 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14531379) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14531387) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 14531379) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14531387) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_12 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14531387) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14531107) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14531387) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14531107) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_13 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14531107) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14531507) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14531107) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14531507) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_14 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14531507) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14531515) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 14531507) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14531515) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_15 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14531515) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228176675) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 107 (⟨L, app (bin 24 14531515) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228176675) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_16 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228176675) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228176435) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 228176675) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228176435) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_17 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228176435) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228176443) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 228176435) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228176443) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_18 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228176443) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228176803) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 228176443) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228176803) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_19 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228176803) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228172595) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 228176803) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228172595) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_20 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228172595) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228172603) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 228172595) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228172603) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_21 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228172603) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228172323) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 228172603) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228172323) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_22 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228172323) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228172723) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 228172323) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228172723) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_23 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228172723) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228172731) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 228172723) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228172731) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_24 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228172731) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228178723) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 228172731) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228178723) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_25 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228178723) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228178483) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 228178723) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228178483) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_26 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228178483) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228178491) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 228178483) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228178491) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_27 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228178491) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228178851) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 228178491) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228178851) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_28 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228178851) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724470579) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 113 (⟨L, app (bin 28 228178851) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724470579) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_29 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724470579) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724470587) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 4724470579) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724470587) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_30 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724470587) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724470307) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 4724470587) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724470307) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_31 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724470307) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724470707) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 4724470307) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724470707) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_32 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724470707) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724470715) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 4724470707) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724470715) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_33 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724470715) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724466467) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 36 4724470715) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724466467) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_34 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724466467) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724466227) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 4724466467) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724466227) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_35 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724466227) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724466235) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 4724466227) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724466235) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_36 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724466235) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724466595) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 4724466235) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724466595) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_37 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724466595) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724472627) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 36 4724466595) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724472627) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_38 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724472627) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724472635) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 4724472627) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724472635) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_39 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724472635) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724472355) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 4724472635) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724472355) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_40 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724472355) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724472755) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 4724472355) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724472755) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_41 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724472755) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724472763) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 4724472755) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724472763) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_42 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724472763) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429503267) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 79 (⟨L, app (bin 36 4724472763) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429503267) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_43 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429503267) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429503027) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 429503267) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429503027) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_44 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429503027) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429503035) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 429503027) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429503035) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_45 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429503035) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429503395) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 429503035) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429503395) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_46 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429503395) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429499187) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 36 429503395) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429499187) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_47 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429499187) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429499195) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 429499187) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429499195) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_48 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429499195) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429498915) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 429499195) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429498915) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_49 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429498915) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429499315) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 429498915) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429499315) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_50 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429499315) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429499323) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 429499315) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429499323) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_51 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429499323) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429505315) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 36 429499323) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429505315) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_52 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429505315) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429505075) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 429505315) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429505075) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_53 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429505075) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429505083) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 429505075) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429505083) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_54 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429505083) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429505443) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 429505083) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429505443) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_55 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429505443) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871954227) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 79 (⟨L, app (bin 36 429505443) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871954227) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_56 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871954227) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871954235) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 6871954227) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871954235) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_57 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871954235) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871953955) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 6871954235) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871953955) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_58 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871953955) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871954355) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 6871953955) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871954355) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_59 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871954355) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871954363) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 6871954355) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871954363) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_60 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871954363) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871950115) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 36 6871954363) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871950115) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_61 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871950115) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871949875) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 6871950115) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871949875) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_62 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871949875) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871949883) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 6871949875) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871949883) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_63 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871949883) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871950243) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 6871949883) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871950243) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_64 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871950243) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871956275) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 36 6871950243) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871956275) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_65 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871956275) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871956283) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 6871956275) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871956283) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_66 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871956283) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871956003) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 6871956283) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871956003) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_67 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871956003) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871956403) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 6871956003) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871956403) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_68 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871956403) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871956411) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 6871956403) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871956411) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_69 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871956411) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627768099) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 87 (⟨L, app (bin 36 6871956411) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627768099) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_70 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627768099) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627767859) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 40 556627768099) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627767859) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_71 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627767859) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627767867) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 40 556627767859) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627767867) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_72 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627767867) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627768227) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 40 556627767867) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627768227) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_73 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627768227) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627764019) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 40 556627768227) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627764019) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_74 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627764019) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627764027) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 40 556627764019) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627764027) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_75 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627764027) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627763747) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 40 556627764027) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627763747) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_76 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627763747) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627764147) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 40 556627763747) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627764147) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_77 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627764147) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627764155) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 40 556627764147) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627764155) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_78 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627764155) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627770147) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 40 556627764155) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627770147) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_79 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627770147) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627769907) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 40 556627770147) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627769907) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_80 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627769907) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627769915) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 40 556627769907) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627769915) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_81 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627769915) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627770275) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 40 556627769915) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627770275) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_22_82 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627770275) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (pk 4 13) (Rt (n + 6)))) q) := by
  intro L
  have h0 : steps 87 (⟨L, app (bin 40 556627770275) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 16 45875) (Rt (n + 6)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

/-- A `2 1` arriving at phase 22 of the 4-word counter: 83 E-sends, then phase 13 of the 4-word counter. -/
theorem arr4_22 (a n : Nat) : Sends (List.replicate 83 .E) (P a 0 (app (pk 4 22) (Rt (n + 2))))
    (rep (a + 2) zw (app (pk 4 13) (Rt (n + 6)))) := by
  refine .cons (lift (a4_22_0 n) a) ?_
  refine .cons (lift (a4_22_1 n) (a + 1)) ?_
  refine .cons (lift (a4_22_2 n) ((a + 1) + 1)) ?_
  refine .cons (lift (a4_22_3 n) (((a + 1) + 1) + 0)) ?_
  refine .cons (lift (a4_22_4 n) ((((a + 1) + 1) + 0) + 0)) ?_
  refine .cons (lift (a4_22_5 n) (((((a + 1) + 1) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_6 n) ((((((a + 1) + 1) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_7 n) (((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_8 n) ((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_9 n) (((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_10 n) ((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_11 n) (((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_12 n) ((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_13 n) (((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_14 n) ((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_15 n) (((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_16 n) ((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_17 n) (((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_18 n) ((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_19 n) (((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_20 n) ((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_21 n) (((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_22 n) ((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_23 n) (((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_24 n) ((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_25 n) (((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_26 n) ((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_27 n) (((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_28 n) ((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_29 n) (((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_30 n) ((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_31 n) (((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_32 n) ((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_33 n) (((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_34 n) ((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_35 n) (((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_36 n) ((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_37 n) (((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_38 n) ((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_39 n) (((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_40 n) ((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_41 n) (((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_42 n) ((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_43 n) (((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_44 n) ((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_45 n) (((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_46 n) ((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_47 n) (((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_48 n) ((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_49 n) (((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_50 n) ((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_51 n) (((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_52 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_53 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_54 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_55 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_56 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_57 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_58 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_59 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_60 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_61 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_62 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_63 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_64 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_65 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_66 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_67 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_68 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_69 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_70 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_71 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_72 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_73 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_74 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_75 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_76 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_77 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_78 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_79 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_80 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_81 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_22_82 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  rw [show (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) = a + 2 by omega]; exact .nil _

theorem a4_23_0 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 8 71 ++ pk 4 23) (Rt (n + 2)), .E⟩ = some (onL L (rep 1 zw (app (bin 20 729911) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 56 (⟨L, app (bin 24 12270407) (Rt (n + 2)), .E⟩) = some (⟨app (bin 24 6140859) L, Rt (n + 2), .F⟩) := rfl
  obtain ⟨t0, g0⟩ := trip (n + 2) (app (bin 24 6140859) L)
  have h1 : steps 50 (onL (app (bin 24 6140859) L) (Rt (n + 2 + 1)) .C) = some (onL L (rep 1 zw (app (bin 20 729911) (Rt (n + 3)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, steps_seq trans h0 (steps_seq trans g0 (h1))⟩

theorem a4_23_1 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 729911) (Rt (n + 3)), .E⟩ = some (onL L (rep 1 zw (app (bin 24 1159987) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 167 (⟨L, app (bin 20 729911) (Rt (n + 3)), .E⟩) = some (onL L (rep 1 zw (app (bin 24 1159987) (Rt (n + 1)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, h0⟩

theorem a4_23_2 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1159987) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1159995) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1159987) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1159995) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_3 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1159995) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1159715) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1159995) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1159715) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_4 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1159715) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1160115) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1159715) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1160115) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_5 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1160115) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1160123) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1160115) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1160123) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_6 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1160123) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1155875) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 1160123) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1155875) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_7 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1155875) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1155635) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1155875) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1155635) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_8 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1155635) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1155643) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1155635) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1155643) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_9 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1155643) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1156003) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1155643) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1156003) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_10 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1156003) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1162035) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 1156003) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1162035) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_11 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1162035) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1162043) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1162035) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1162043) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_12 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1162043) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1161763) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1162043) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1161763) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_13 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1161763) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1162163) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1161763) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1162163) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_14 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1162163) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1162171) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1162163) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1162171) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_15 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1162171) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 111395) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 55 (⟨L, app (bin 24 1162171) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 111395) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_16 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 111395) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 111155) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 111395) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 111155) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_17 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 111155) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 111163) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 111155) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 111163) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_18 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 111163) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 111523) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 111163) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 111523) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_19 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 111523) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 107315) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 111523) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 107315) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_20 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 107315) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 107323) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 107315) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 107323) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_21 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 107323) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 107043) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 107323) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 107043) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_22 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 107043) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 107443) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 107043) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 107443) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_23 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 107443) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 107451) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 107443) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 107451) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_24 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 107451) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 113443) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 107451) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 113443) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_25 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 113443) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 113203) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 113443) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 113203) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_26 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 113203) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 113211) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 113203) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 113211) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_27 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 113211) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 113571) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 113211) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 113571) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_28 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 113571) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1684275) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 55 (⟨L, app (bin 24 113571) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1684275) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_29 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1684275) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1684283) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1684275) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1684283) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_30 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1684283) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1684003) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1684283) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1684003) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_31 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1684003) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1684403) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1684003) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1684403) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_32 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1684403) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1684411) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1684403) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1684411) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_33 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1684411) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1680163) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 1684411) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1680163) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_34 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1680163) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1679923) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1680163) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1679923) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_35 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1679923) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1679931) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1679923) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1679931) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_36 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1679931) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1680291) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1679931) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1680291) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_37 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1680291) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1686323) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 1680291) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1686323) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_38 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1686323) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1686331) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1686323) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1686331) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_39 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1686331) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1686051) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1686331) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1686051) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_40 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1686051) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1686451) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1686051) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1686451) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_41 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1686451) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1686459) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1686451) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1686459) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_42 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1686459) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135901987) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 63 (⟨L, app (bin 24 1686459) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135901987) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_43 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135901987) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135901747) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135901987) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135901747) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_44 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135901747) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135901755) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 135901747) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135901755) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_45 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135901755) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135902115) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135901755) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135902115) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_46 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135902115) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135897907) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 135902115) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135897907) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_47 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135897907) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135897915) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 135897907) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135897915) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_48 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135897915) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135897635) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135897915) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135897635) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_49 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135897635) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135898035) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135897635) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135898035) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_50 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135898035) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135898043) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 135898035) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135898043) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_51 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135898043) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135904035) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 135898043) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135904035) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_52 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135904035) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135903795) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135904035) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135903795) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_53 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135903795) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135903803) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 135903795) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135903803) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_54 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135903803) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135904163) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135903803) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135904163) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_23_55 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135904163) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (pk 4 13) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 63 (⟨L, app (bin 28 135904163) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 16 45875) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

/-- A `2 1` arriving at phase 23 of the 4-word counter: 56 E-sends, then phase 13 of the 4-word counter. -/
theorem arr4_23 (a n : Nat) : Sends (List.replicate 56 .E) (P a 0 (app (pk 4 23) (Rt (n + 2))))
    (rep (a + 2) zw (app (pk 4 13) (Rt (n + 3)))) := by
  refine .cons (lift (a4_23_0 n) a) ?_
  refine .cons (lift (a4_23_1 n) (a + 1)) ?_
  refine .cons (lift (a4_23_2 n) ((a + 1) + 1)) ?_
  refine .cons (lift (a4_23_3 n) (((a + 1) + 1) + 0)) ?_
  refine .cons (lift (a4_23_4 n) ((((a + 1) + 1) + 0) + 0)) ?_
  refine .cons (lift (a4_23_5 n) (((((a + 1) + 1) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_6 n) ((((((a + 1) + 1) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_7 n) (((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_8 n) ((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_9 n) (((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_10 n) ((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_11 n) (((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_12 n) ((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_13 n) (((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_14 n) ((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_15 n) (((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_16 n) ((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_17 n) (((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_18 n) ((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_19 n) (((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_20 n) ((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_21 n) (((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_22 n) ((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_23 n) (((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_24 n) ((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_25 n) (((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_26 n) ((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_27 n) (((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_28 n) ((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_29 n) (((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_30 n) ((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_31 n) (((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_32 n) ((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_33 n) (((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_34 n) ((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_35 n) (((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_36 n) ((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_37 n) (((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_38 n) ((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_39 n) (((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_40 n) ((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_41 n) (((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_42 n) ((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_43 n) (((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_44 n) ((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_45 n) (((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_46 n) ((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_47 n) (((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_48 n) ((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_49 n) (((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_50 n) ((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_51 n) (((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_52 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_53 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_54 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_23_55 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  rw [show ((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) = a + 2 by omega]; exact .nil _

theorem a4_24_0 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 8 71 ++ pk 4 24) (Rt (n + 0)), .E⟩ = some (onL L (rep 1 zw (app (bin 20 761911) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 55 (⟨L, app (bin 24 12198727) (Rt (n + 0)), .E⟩) = some (onL L (rep 1 zw (app (bin 20 761911) (Rt (n + 0)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, h0⟩

theorem a4_24_1 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 761911) (Rt (n + 0)), .E⟩ = some (onL L (rep 1 zw (app (pk 4 13) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 86 (⟨L, app (bin 20 761911) (Rt (n + 0)), .E⟩) = some (⟨app (bin 20 900003) L, Rt (n + 0), .F⟩) := rfl
  obtain ⟨t0, g0⟩ := trip (n + 0) (app (bin 20 900003) L)
  have h1 : steps 7 (onL (app (bin 20 900003) L) (Rt (n + 0 + 1)) .C) = some (⟨app (bin 20 900011) L, Rt (n + 1), .F⟩) := rfl
  obtain ⟨t1, g1⟩ := trip (n + 1) (app (bin 20 900011) L)
  have h2 : steps 9 (onL (app (bin 20 900011) L) (Rt (n + 1 + 1)) .C) = some (⟨app (bin 20 900019) L, Rt (n + 2), .F⟩) := rfl
  obtain ⟨t2, g2⟩ := trip (n + 2) (app (bin 20 900019) L)
  have h3 : steps 7 (onL (app (bin 20 900019) L) (Rt (n + 2 + 1)) .C) = some (⟨app (bin 20 900027) L, Rt (n + 3), .F⟩) := rfl
  obtain ⟨t3, g3⟩ := trip (n + 3) (app (bin 20 900027) L)
  have h4 : steps 20 (onL (app (bin 20 900027) L) (Rt (n + 3 + 1)) .C) = some (onL L (rep 1 zw (app (bin 16 45875) (Rt (n + 4)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, steps_seq trans h0 (steps_seq trans g0 (steps_seq trans h1 (steps_seq trans g1 (steps_seq trans h2 (steps_seq trans g2 (steps_seq trans h3 (steps_seq trans g3 (h4))))))))⟩

/-- A `2 1` arriving at phase 24 of the 4-word counter: 2 E-sends, then phase 13 of the 4-word counter. -/
theorem arr4_24 (a n : Nat) : Sends (List.replicate 2 .E) (P a 0 (app (pk 4 24) (Rt (n + 0))))
    (rep (a + 2) zw (app (pk 4 13) (Rt (n + 4)))) := by
  refine .cons (lift (a4_24_0 n) a) ?_
  refine .cons (lift (a4_24_1 n) (a + 1)) ?_
  rw [show ((a + 1) + 1) = a + 2 by omega]; exact .nil _

theorem a4_25_0 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 8 71 ++ pk 4 25) (Rt (n + 4)), .E⟩ = some (onL L (rep 1 zw (app (bin 20 734007) (Rt (n + 6)))) q) := by
  intro L
  have h0 : steps 36 (⟨L, app (bin 24 12301127) (Rt (n + 4)), .E⟩) = some (⟨app (bin 24 6142523) L, Rt (n + 4), .F⟩) := rfl
  obtain ⟨t0, g0⟩ := trip (n + 4) (app (bin 24 6142523) L)
  have h1 : steps 35 (onL (app (bin 24 6142523) L) (Rt (n + 4 + 1)) .C) = some (⟨app (bin 24 6142907) L, Rt (n + 5), .F⟩) := rfl
  obtain ⟨t1, g1⟩ := trip (n + 5) (app (bin 24 6142907) L)
  have h2 : steps 42 (onL (app (bin 24 6142907) L) (Rt (n + 5 + 1)) .C) = some (onL L (rep 1 zw (app (bin 20 734007) (Rt (n + 6)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, steps_seq trans h0 (steps_seq trans g0 (steps_seq trans h1 (steps_seq trans g1 (h2))))⟩

theorem a4_25_1 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 734007) (Rt (n + 6)), .E⟩ = some (onL L (rep 1 zw (app (bin 24 14529331) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 233 (⟨L, app (bin 20 734007) (Rt (n + 6)), .E⟩) = some (onL L (rep 1 zw (app (bin 24 14529331) (Rt (n + 4)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, h0⟩

theorem a4_25_2 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14529331) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14529339) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 14529331) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14529339) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_3 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14529339) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14529059) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14529339) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14529059) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_4 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14529059) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14529459) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14529059) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14529459) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_5 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14529459) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14529467) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 14529459) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14529467) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_6 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14529467) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14525219) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 14529467) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14525219) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_7 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14525219) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14524979) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14525219) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14524979) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_8 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14524979) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14524987) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 14524979) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14524987) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_9 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14524987) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14525347) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14524987) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14525347) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_10 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14525347) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14531379) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 14525347) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14531379) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_11 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14531379) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14531387) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 14531379) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14531387) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_12 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14531387) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14531107) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14531387) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14531107) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_13 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14531107) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14531507) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 14531107) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14531507) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_14 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14531507) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 14531515) (Rt (n + 4)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 14531507) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 14531515) (Rt (n + 4)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_15 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 14531515) (Rt (n + 4)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228176675) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 107 (⟨L, app (bin 24 14531515) (Rt (n + 4)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228176675) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_16 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228176675) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228176435) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 228176675) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228176435) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_17 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228176435) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228176443) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 228176435) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228176443) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_18 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228176443) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228176803) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 228176443) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228176803) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_19 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228176803) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228172595) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 228176803) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228172595) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_20 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228172595) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228172603) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 228172595) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228172603) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_21 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228172603) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228172323) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 228172603) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228172323) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_22 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228172323) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228172723) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 228172323) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228172723) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_23 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228172723) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228172731) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 228172723) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228172731) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_24 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228172731) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228178723) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 228172731) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228178723) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_25 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228178723) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228178483) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 228178723) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228178483) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_26 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228178483) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228178491) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 228178483) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228178491) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_27 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228178491) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 228178851) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 228178491) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 228178851) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_28 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 228178851) (Rt (n + 3)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724470579) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 113 (⟨L, app (bin 28 228178851) (Rt (n + 3)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724470579) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_29 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724470579) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724470587) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 4724470579) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724470587) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_30 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724470587) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724470307) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 4724470587) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724470307) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_31 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724470307) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724470707) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 4724470307) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724470707) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_32 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724470707) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724470715) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 4724470707) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724470715) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_33 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724470715) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724466467) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 36 4724470715) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724466467) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_34 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724466467) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724466227) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 4724466467) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724466227) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_35 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724466227) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724466235) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 4724466227) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724466235) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_36 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724466235) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724466595) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 4724466235) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724466595) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_37 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724466595) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724472627) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 36 4724466595) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724472627) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_38 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724472627) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724472635) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 4724472627) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724472635) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_39 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724472635) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724472355) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 4724472635) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724472355) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_40 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724472355) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724472755) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 4724472355) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724472755) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_41 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724472755) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 4724472763) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 4724472755) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 4724472763) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_42 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 4724472763) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429503267) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 79 (⟨L, app (bin 36 4724472763) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429503267) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_43 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429503267) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429503027) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 429503267) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429503027) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_44 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429503027) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429503035) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 429503027) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429503035) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_45 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429503035) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429503395) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 429503035) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429503395) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_46 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429503395) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429499187) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 36 429503395) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429499187) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_47 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429499187) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429499195) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 429499187) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429499195) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_48 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429499195) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429498915) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 429499195) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429498915) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_49 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429498915) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429499315) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 429498915) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429499315) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_50 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429499315) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429499323) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 429499315) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429499323) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_51 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429499323) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429505315) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 36 429499323) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429505315) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_52 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429505315) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429505075) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 429505315) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429505075) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_53 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429505075) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429505083) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 429505075) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429505083) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_54 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429505083) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 429505443) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 429505083) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 429505443) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_55 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 429505443) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871954227) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 79 (⟨L, app (bin 36 429505443) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871954227) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_56 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871954227) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871954235) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 6871954227) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871954235) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_57 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871954235) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871953955) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 6871954235) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871953955) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_58 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871953955) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871954355) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 6871953955) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871954355) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_59 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871954355) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871954363) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 6871954355) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871954363) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_60 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871954363) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871950115) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 36 6871954363) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871950115) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_61 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871950115) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871949875) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 6871950115) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871949875) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_62 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871949875) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871949883) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 6871949875) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871949883) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_63 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871949883) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871950243) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 6871949883) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871950243) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_64 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871950243) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871956275) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 36 6871950243) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871956275) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_65 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871956275) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871956283) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 6871956275) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871956283) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_66 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871956283) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871956003) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 6871956283) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871956003) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_67 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871956003) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871956403) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 36 6871956003) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871956403) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_68 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871956403) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 36 6871956411) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 36 6871956403) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 36 6871956411) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_69 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 36 6871956411) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627768099) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 87 (⟨L, app (bin 36 6871956411) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627768099) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_70 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627768099) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627767859) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 40 556627768099) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627767859) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_71 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627767859) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627767867) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 40 556627767859) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627767867) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_72 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627767867) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627768227) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 40 556627767867) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627768227) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_73 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627768227) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627764019) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 40 556627768227) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627764019) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_74 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627764019) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627764027) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 40 556627764019) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627764027) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_75 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627764027) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627763747) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 40 556627764027) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627763747) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_76 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627763747) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627764147) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 40 556627763747) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627764147) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_77 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627764147) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627764155) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 40 556627764147) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627764155) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_78 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627764155) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627770147) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 40 556627764155) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627770147) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_79 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627770147) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627769907) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 40 556627770147) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627769907) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_80 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627769907) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627769915) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 40 556627769907) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627769915) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_81 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627769915) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 40 556627770275) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 40 556627769915) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 40 556627770275) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_25_82 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 40 556627770275) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (pk 4 13) (Rt (n + 6)))) q) := by
  intro L
  have h0 : steps 87 (⟨L, app (bin 40 556627770275) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 16 45875) (Rt (n + 6)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

/-- A `2 1` arriving at phase 25 of the 4-word counter: 83 E-sends, then phase 13 of the 4-word counter. -/
theorem arr4_25 (a n : Nat) : Sends (List.replicate 83 .E) (P a 0 (app (pk 4 25) (Rt (n + 4))))
    (rep (a + 2) zw (app (pk 4 13) (Rt (n + 6)))) := by
  refine .cons (lift (a4_25_0 n) a) ?_
  refine .cons (lift (a4_25_1 n) (a + 1)) ?_
  refine .cons (lift (a4_25_2 n) ((a + 1) + 1)) ?_
  refine .cons (lift (a4_25_3 n) (((a + 1) + 1) + 0)) ?_
  refine .cons (lift (a4_25_4 n) ((((a + 1) + 1) + 0) + 0)) ?_
  refine .cons (lift (a4_25_5 n) (((((a + 1) + 1) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_6 n) ((((((a + 1) + 1) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_7 n) (((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_8 n) ((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_9 n) (((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_10 n) ((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_11 n) (((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_12 n) ((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_13 n) (((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_14 n) ((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_15 n) (((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_16 n) ((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_17 n) (((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_18 n) ((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_19 n) (((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_20 n) ((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_21 n) (((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_22 n) ((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_23 n) (((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_24 n) ((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_25 n) (((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_26 n) ((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_27 n) (((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_28 n) ((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_29 n) (((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_30 n) ((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_31 n) (((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_32 n) ((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_33 n) (((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_34 n) ((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_35 n) (((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_36 n) ((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_37 n) (((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_38 n) ((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_39 n) (((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_40 n) ((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_41 n) (((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_42 n) ((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_43 n) (((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_44 n) ((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_45 n) (((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_46 n) ((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_47 n) (((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_48 n) ((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_49 n) (((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_50 n) ((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_51 n) (((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_52 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_53 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_54 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_55 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_56 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_57 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_58 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_59 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_60 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_61 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_62 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_63 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_64 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_65 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_66 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_67 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_68 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_69 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_70 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_71 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_72 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_73 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_74 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_75 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_76 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_77 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_78 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_79 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_80 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_81 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_25_82 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  rw [show (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) = a + 2 by omega]; exact .nil _

theorem a4_26_0 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 8 71 ++ pk 4 26) (Rt (n + 2)), .E⟩ = some (onL L (rep 1 zw (app (bin 20 668471) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 38 (⟨L, app (bin 24 12303175) (Rt (n + 2)), .E⟩) = some (⟨app (bin 24 6136763) L, Rt (n + 2), .F⟩) := rfl
  obtain ⟨t0, g0⟩ := trip (n + 2) (app (bin 24 6136763) L)
  have h1 : steps 78 (onL (app (bin 24 6136763) L) (Rt (n + 2 + 1)) .C) = some (onL L (rep 1 zw (app (bin 20 668471) (Rt (n + 3)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, steps_seq trans h0 (steps_seq trans g0 (h1))⟩

theorem a4_26_1 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 20 668471) (Rt (n + 3)), .E⟩ = some (onL L (rep 1 zw (app (bin 24 1159987) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 183 (⟨L, app (bin 20 668471) (Rt (n + 3)), .E⟩) = some (onL L (rep 1 zw (app (bin 24 1159987) (Rt (n + 1)))) .B) := rfl
  exact ⟨_, .B, Or.inl rfl, h0⟩

theorem a4_26_2 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1159987) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1159995) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1159987) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1159995) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_3 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1159995) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1159715) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1159995) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1159715) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_4 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1159715) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1160115) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1159715) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1160115) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_5 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1160115) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1160123) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1160115) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1160123) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_6 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1160123) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1155875) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 1160123) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1155875) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_7 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1155875) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1155635) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1155875) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1155635) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_8 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1155635) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1155643) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1155635) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1155643) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_9 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1155643) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1156003) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1155643) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1156003) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_10 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1156003) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1162035) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 1156003) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1162035) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_11 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1162035) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1162043) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1162035) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1162043) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_12 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1162043) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1161763) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1162043) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1161763) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_13 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1161763) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1162163) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1161763) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1162163) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_14 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1162163) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1162171) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1162163) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1162171) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_15 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1162171) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 111395) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 55 (⟨L, app (bin 24 1162171) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 111395) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_16 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 111395) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 111155) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 111395) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 111155) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_17 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 111155) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 111163) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 111155) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 111163) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_18 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 111163) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 111523) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 111163) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 111523) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_19 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 111523) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 107315) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 111523) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 107315) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_20 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 107315) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 107323) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 107315) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 107323) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_21 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 107323) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 107043) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 107323) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 107043) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_22 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 107043) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 107443) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 107043) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 107443) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_23 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 107443) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 107451) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 107443) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 107451) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_24 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 107451) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 113443) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 107451) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 113443) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_25 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 113443) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 113203) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 113443) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 113203) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_26 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 113203) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 113211) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 113203) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 113211) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_27 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 113211) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 113571) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 113211) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 113571) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_28 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 113571) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1684275) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 55 (⟨L, app (bin 24 113571) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1684275) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_29 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1684275) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1684283) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1684275) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1684283) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_30 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1684283) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1684003) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1684283) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1684003) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_31 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1684003) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1684403) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1684003) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1684403) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_32 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1684403) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1684411) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1684403) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1684411) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_33 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1684411) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1680163) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 1684411) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1680163) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_34 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1680163) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1679923) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1680163) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1679923) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_35 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1679923) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1679931) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1679923) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1679931) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_36 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1679931) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1680291) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1679931) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1680291) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_37 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1680291) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1686323) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 24 1680291) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1686323) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_38 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1686323) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1686331) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1686323) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1686331) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_39 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1686331) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1686051) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1686331) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1686051) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_40 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1686051) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1686451) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 24 1686051) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1686451) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_41 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1686451) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 24 1686459) (Rt (n + 1)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 24 1686451) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 24 1686459) (Rt (n + 1)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_42 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 24 1686459) (Rt (n + 1)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135901987) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 63 (⟨L, app (bin 24 1686459) (Rt (n + 1)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135901987) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_43 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135901987) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135901747) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135901987) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135901747) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_44 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135901747) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135901755) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 135901747) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135901755) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_45 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135901755) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135902115) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135901755) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135902115) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_46 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135902115) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135897907) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 135902115) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135897907) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_47 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135897907) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135897915) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 135897907) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135897915) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_48 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135897915) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135897635) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135897915) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135897635) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_49 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135897635) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135898035) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135897635) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135898035) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_50 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135898035) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135898043) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 135898035) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135898043) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_51 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135898043) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135904035) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 37 (⟨L, app (bin 28 135898043) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135904035) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_52 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135904035) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135903795) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135904035) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135903795) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_53 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135903795) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135903803) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 17 (⟨L, app (bin 28 135903795) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135903803) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_54 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135903803) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (bin 28 135904163) (Rt (n + 0)))) q) := by
  intro L
  have h0 : steps 27 (⟨L, app (bin 28 135903803) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 28 135904163) (Rt (n + 0)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

theorem a4_26_55 (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧
    steps k ⟨L, app (bin 28 135904163) (Rt (n + 0)), .E⟩ = some (onL L (rep 0 zw (app (pk 4 13) (Rt (n + 3)))) q) := by
  intro L
  have h0 : steps 63 (⟨L, app (bin 28 135904163) (Rt (n + 0)), .E⟩) = some (onL L (rep 0 zw (app (bin 16 45875) (Rt (n + 3)))) .D) := rfl
  exact ⟨_, .D, Or.inr rfl, h0⟩

/-- A `2 1` arriving at phase 26 of the 4-word counter: 56 E-sends, then phase 13 of the 4-word counter. -/
theorem arr4_26 (a n : Nat) : Sends (List.replicate 56 .E) (P a 0 (app (pk 4 26) (Rt (n + 2))))
    (rep (a + 2) zw (app (pk 4 13) (Rt (n + 3)))) := by
  refine .cons (lift (a4_26_0 n) a) ?_
  refine .cons (lift (a4_26_1 n) (a + 1)) ?_
  refine .cons (lift (a4_26_2 n) ((a + 1) + 1)) ?_
  refine .cons (lift (a4_26_3 n) (((a + 1) + 1) + 0)) ?_
  refine .cons (lift (a4_26_4 n) ((((a + 1) + 1) + 0) + 0)) ?_
  refine .cons (lift (a4_26_5 n) (((((a + 1) + 1) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_6 n) ((((((a + 1) + 1) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_7 n) (((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_8 n) ((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_9 n) (((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_10 n) ((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_11 n) (((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_12 n) ((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_13 n) (((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_14 n) ((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_15 n) (((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_16 n) ((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_17 n) (((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_18 n) ((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_19 n) (((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_20 n) ((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_21 n) (((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_22 n) ((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_23 n) (((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_24 n) ((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_25 n) (((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_26 n) ((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_27 n) (((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_28 n) ((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_29 n) (((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_30 n) ((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_31 n) (((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_32 n) ((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_33 n) (((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_34 n) ((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_35 n) (((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_36 n) ((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_37 n) (((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_38 n) ((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_39 n) (((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_40 n) ((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_41 n) (((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_42 n) ((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_43 n) (((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_44 n) ((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_45 n) (((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_46 n) ((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_47 n) (((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_48 n) ((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_49 n) (((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_50 n) ((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_51 n) (((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_52 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_53 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_54 n) ((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift (a4_26_55 n) (((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  rw [show ((((((((((((((((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) = a + 2 by omega]; exact .nil _

/-- The arrivals proved here: (E-sends, row words needed, counter size and phase after, row words after). -/
def arrD : Nat → Nat → Option (Nat × Nat × Nat × Nat × Nat)
  | 3, 0 => some (25, 4, 3, 3, 4)
  | 3, 1 => some (29, 2, 3, 7, 6)
  | 3, 2 => some (29, 4, 3, 7, 6)
  | 3, 3 => some (25, 5, 3, 3, 5)
  | 3, 4 => some (25, 5, 3, 3, 5)
  | 3, 5 => some (25, 0, 3, 3, 5)
  | 3, 6 => some (20, 0, 3, 7, 4)
  | 3, 7 => some (20, 4, 3, 7, 4)
  | 3, 8 => some (20, 2, 3, 7, 3)
  | 5, 0 => some (16, 0, 4, 0, 3)
  | 5, 9 => some (2, 0, 5, 19, 0)
  | 5, 15 => some (2, 0, 5, 46, 1)
  | 5, 30 => some (2, 0, 5, 73, 1)
  | 5, 36 => some (2, 0, 5, 46, 1)
  | 5, 42 => some (164, 1, 5, 46, 3)
  | 5, 43 => some (164, 1, 5, 46, 3)
  | 4, 0 => some (70, 5, 4, 0, 5)
  | 4, 1 => some (70, 5, 4, 0, 5)
  | 4, 2 => some (56, 0, 4, 13, 5)
  | 4, 3 => some (2, 0, 4, 13, 1)
  | 4, 4 => some (70, 5, 4, 0, 5)
  | 4, 5 => some (70, 0, 4, 0, 4)
  | 4, 6 => some (7, 0, 3, 3, 1)
  | 4, 7 => some (70, 0, 4, 0, 5)
  | 4, 8 => some (83, 5, 4, 13, 6)
  | 4, 9 => some (56, 0, 4, 13, 4)
  | 4, 10 => some (56, 0, 4, 13, 4)
  | 4, 11 => some (70, 2, 4, 0, 4)
  | 4, 12 => some (56, 1, 4, 13, 3)
  | 4, 13 => some (56, 4, 4, 13, 4)
  | 4, 14 => some (2, 0, 4, 13, 0)
  | 4, 15 => some (70, 4, 4, 0, 4)
  | 4, 16 => some (56, 2, 4, 13, 3)
  | 4, 17 => some (70, 1, 4, 0, 5)
  | 4, 18 => some (70, 4, 4, 0, 4)
  | 4, 19 => some (70, 4, 4, 0, 4)
  | 4, 20 => some (70, 3, 4, 0, 5)
  | 4, 21 => some (70, 0, 4, 0, 5)
  | 4, 22 => some (83, 2, 4, 13, 6)
  | 4, 23 => some (56, 2, 4, 13, 3)
  | 4, 24 => some (2, 0, 4, 13, 4)
  | 4, 25 => some (83, 4, 4, 13, 6)
  | 4, 26 => some (56, 2, 4, 13, 3)
  | _, _ => none

/-- Every arrival in the table. -/
theorem arr_ok (k i S c0 k' i' cf : Nat) (h : arrD k i = some (S, c0, k', i', cf)) (a n : Nat) :
    Sends (List.replicate S .E) (P a 0 (app (pk k i) (Rt (n + c0)))) (rep (a + 2) zw (app (pk k' i') (Rt (n + cf)))) := by
  unfold arrD at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr3_0 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr3_1 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr3_2 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr3_3 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr3_4 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr3_5 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr3_6 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr3_7 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr3_8 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr5_0 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr5_9 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr5_15 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr5_30 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr5_36 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr5_42 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr5_43 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_0 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_1 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_2 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_3 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_4 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_5 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_6 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_7 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_8 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_9 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_10 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_11 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_12 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_13 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_14 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_15 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_16 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_17 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_18 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_19 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_20 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_21 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_22 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_23 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_24 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_25 a n
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact arr4_26 a n
  · exact absurd h (by simp)

theorem app_zeros (X : List Bool) : ∀ k, app (X ++ List.replicate k false) blank = app X blank
  | 0 => by simp
  | k + 1 => by
    rw [List.replicate_succ', ← List.append_assoc]
    have : ∀ Y : List Bool, app (Y ++ [false]) blank = app Y blank := by
      intro Y; induction Y with
      | nil => exact cons_false_blank
      | cons b Y ih => simp only [List.cons_append, app_cons, ih]
    rw [this]; exact app_zeros X k

/-- A visit to the plain end appends a zero digit. -/
theorem visit_plain (a : Nat) : RB .E (rep a zw blank) (rep (a + 1) zw blank) := by
  have h : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app [] blank, .E⟩ = some (onL L (rep 1 zw blank) q) := by
    intro L
    have h0 : steps 5 ⟨L, app [] blank, .E⟩ = some (onL L (app [false, true, true] blank) .B) := rfl
    have e : app [false, true, true] blank = rep 1 zw blank := by
      rw [show [false, true, true] = [false, true, true] ++ List.replicate 0 false from rfl]
      rw [show rep 1 zw blank = app ([false, true, true] ++ List.replicate 1 false) blank from rfl, app_zeros, app_zeros]
    rw [e] at h0; exact ⟨5, .B, Or.inl rfl, h0⟩
  exact lift h a

theorem visits_plain (a : Nat) : ∀ n, Sends (List.replicate n .E) (rep a zw blank) (rep (a + n) zw blank)
  | 0 => .nil _
  | n + 1 => by
    have h := visits_plain (a + 1) n
    rw [show a + 1 + n = a + (n + 1) by omega] at h
    exact .cons (visit_plain a) h

theorem p_0 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 8 71) blank, .E⟩ = some (onL L (rep 1 zw (app (bin 6 55) blank)) q) :=
  fun _ => ⟨47, .B, Or.inl rfl, rfl⟩

theorem p_1 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 6 55) blank, .E⟩ = some (onL L (rep 1 zw (app (bin 18 209715) blank)) q) :=
  fun _ => ⟨117, .B, Or.inl rfl, rfl⟩

theorem p_2 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 209715) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 209723) blank)) q) :=
  fun _ => ⟨17, .D, Or.inr rfl, rfl⟩

theorem p_3 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 209723) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 209443) blank)) q) :=
  fun _ => ⟨27, .D, Or.inr rfl, rfl⟩

theorem p_4 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 209443) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 209843) blank)) q) :=
  fun _ => ⟨27, .D, Or.inr rfl, rfl⟩

theorem p_5 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 209843) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 209851) blank)) q) :=
  fun _ => ⟨17, .D, Or.inr rfl, rfl⟩

theorem p_6 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 209851) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 205603) blank)) q) :=
  fun _ => ⟨37, .D, Or.inr rfl, rfl⟩

theorem p_7 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 205603) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 205363) blank)) q) :=
  fun _ => ⟨27, .D, Or.inr rfl, rfl⟩

theorem p_8 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 205363) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 205371) blank)) q) :=
  fun _ => ⟨17, .D, Or.inr rfl, rfl⟩

theorem p_9 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 205371) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 205731) blank)) q) :=
  fun _ => ⟨27, .D, Or.inr rfl, rfl⟩

theorem p_10 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 205731) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 211763) blank)) q) :=
  fun _ => ⟨37, .D, Or.inr rfl, rfl⟩

theorem p_11 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 211763) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 211771) blank)) q) :=
  fun _ => ⟨17, .D, Or.inr rfl, rfl⟩

theorem p_12 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 211771) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 211491) blank)) q) :=
  fun _ => ⟨27, .D, Or.inr rfl, rfl⟩

theorem p_13 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 211491) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 211891) blank)) q) :=
  fun _ => ⟨27, .D, Or.inr rfl, rfl⟩

theorem p_14 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 211891) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 211899) blank)) q) :=
  fun _ => ⟨17, .D, Or.inr rfl, rfl⟩

theorem p_15 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 211899) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 144163) blank)) q) :=
  fun _ => ⟨47, .D, Or.inr rfl, rfl⟩

theorem p_16 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 144163) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 143923) blank)) q) :=
  fun _ => ⟨27, .D, Or.inr rfl, rfl⟩

theorem p_17 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 143923) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 143931) blank)) q) :=
  fun _ => ⟨17, .D, Or.inr rfl, rfl⟩

theorem p_18 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 143931) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 144291) blank)) q) :=
  fun _ => ⟨27, .D, Or.inr rfl, rfl⟩

theorem p_19 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 144291) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 140083) blank)) q) :=
  fun _ => ⟨37, .D, Or.inr rfl, rfl⟩

theorem p_20 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 140083) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 140091) blank)) q) :=
  fun _ => ⟨17, .D, Or.inr rfl, rfl⟩

theorem p_21 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 140091) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 139811) blank)) q) :=
  fun _ => ⟨27, .D, Or.inr rfl, rfl⟩

theorem p_22 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 139811) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 140211) blank)) q) :=
  fun _ => ⟨27, .D, Or.inr rfl, rfl⟩

theorem p_23 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 140211) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 140219) blank)) q) :=
  fun _ => ⟨17, .D, Or.inr rfl, rfl⟩

theorem p_24 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 140219) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 146211) blank)) q) :=
  fun _ => ⟨37, .D, Or.inr rfl, rfl⟩

theorem p_25 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 146211) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 145971) blank)) q) :=
  fun _ => ⟨27, .D, Or.inr rfl, rfl⟩

theorem p_26 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 145971) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 145979) blank)) q) :=
  fun _ => ⟨17, .D, Or.inr rfl, rfl⟩

theorem p_27 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 145979) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 146339) blank)) q) :=
  fun _ => ⟨27, .D, Or.inr rfl, rfl⟩

theorem p_28 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 146339) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 242483) blank)) q) :=
  fun _ => ⟨47, .D, Or.inr rfl, rfl⟩

theorem p_29 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 242483) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 242491) blank)) q) :=
  fun _ => ⟨17, .D, Or.inr rfl, rfl⟩

theorem p_30 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 242491) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 242211) blank)) q) :=
  fun _ => ⟨27, .D, Or.inr rfl, rfl⟩

theorem p_31 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 242211) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 242611) blank)) q) :=
  fun _ => ⟨27, .D, Or.inr rfl, rfl⟩

theorem p_32 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 242611) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 242619) blank)) q) :=
  fun _ => ⟨17, .D, Or.inr rfl, rfl⟩

theorem p_33 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 242619) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 238371) blank)) q) :=
  fun _ => ⟨37, .D, Or.inr rfl, rfl⟩

theorem p_34 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 238371) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 238131) blank)) q) :=
  fun _ => ⟨27, .D, Or.inr rfl, rfl⟩

theorem p_35 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 238131) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 238139) blank)) q) :=
  fun _ => ⟨17, .D, Or.inr rfl, rfl⟩

theorem p_36 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 238139) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 238499) blank)) q) :=
  fun _ => ⟨27, .D, Or.inr rfl, rfl⟩

theorem p_37 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 238499) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 244531) blank)) q) :=
  fun _ => ⟨37, .D, Or.inr rfl, rfl⟩

theorem p_38 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 244531) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 244539) blank)) q) :=
  fun _ => ⟨17, .D, Or.inr rfl, rfl⟩

theorem p_39 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 244539) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 244259) blank)) q) :=
  fun _ => ⟨27, .D, Or.inr rfl, rfl⟩

theorem p_40 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 244259) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 244659) blank)) q) :=
  fun _ => ⟨27, .D, Or.inr rfl, rfl⟩

theorem p_41 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 244659) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 18 244667) blank)) q) :=
  fun _ => ⟨17, .D, Or.inr rfl, rfl⟩

theorem p_42 : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app (bin 18 244667) blank, .E⟩ = some (onL L (rep 0 zw (app (bin 21 1782563) blank)) q) :=
  fun _ => ⟨57, .D, Or.inr rfl, rfl⟩

/-- The first `2 1` on the plain end (width 36): 43 E-sends build the 5-word counter at phase 6 with 0 row words. -/
theorem arr_plain (a : Nat) : Sends (List.replicate 43 .E) (P a 0 blank) (rep (a + 2) zw (app (pk 5 6) (Rt 0))) := by
  refine .cons (lift p_0 a) ?_
  refine .cons (lift p_1 (a + 1)) ?_
  refine .cons (lift p_2 ((a + 1) + 1)) ?_
  refine .cons (lift p_3 (((a + 1) + 1) + 0)) ?_
  refine .cons (lift p_4 ((((a + 1) + 1) + 0) + 0)) ?_
  refine .cons (lift p_5 (((((a + 1) + 1) + 0) + 0) + 0)) ?_
  refine .cons (lift p_6 ((((((a + 1) + 1) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_7 (((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_8 ((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_9 (((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_10 ((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_11 (((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_12 ((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_13 (((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_14 ((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_15 (((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_16 ((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_17 (((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_18 ((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_19 (((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_20 ((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_21 (((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_22 ((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_23 (((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_24 ((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_25 (((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_26 ((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_27 (((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_28 ((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_29 (((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_30 ((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_31 (((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_32 ((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_33 (((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_34 ((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_35 (((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_36 ((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_37 (((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_38 ((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_39 (((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_40 ((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_41 (((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  refine .cons (lift p_42 ((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0)) ?_
  have e : app (bin 21 1782563) blank = app (pk 5 6) (Rt 0) := by
    rw [show bin 21 1782563 = bin 21 1782563 ++ List.replicate 0 false by decide, app_zeros]; rfl
  rw [e, show (((((((((((((((((((((((((((((((((((((((((((a + 1) + 1) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) + 0) = a + 2 by omega]; exact .nil _


end H154101
