import Machine

/-!
# 1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE: the rounds of an epoch, in the form `EpochMap.lean` uses

The same rounds as `sweep` in `Phase.lean`, written with blocks of `11`; taken over from `Rules.lean` and `Phase.lean`
of the twin machine 1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD with the states renamed.
-/

namespace H38519

open TM


/-- A phase starts at the left end of the tape, with a single 1 before a gap of n+24 zeros: the first round leaves `1^6 000 1111` and n+17 zeros. -/
theorem start (n : Nat) (R : Tape) :
    steps (58) ⟨blank, cons false (cons true (rep (n + 24) [false] (R))), .A⟩ = some ⟨cons true (blank), cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons true (cons true (cons true (cons true (rep (n + 17) [false] (R)))))))))))))), .B⟩ := by
  have hn : 16 + (16 + (16 + (10))) = 58 := by omega
  have h0 : steps 16 ⟨blank, cons false (cons true (rep (n + 24) [false] (R))), .A⟩ = some ⟨cons true (cons true (cons true (cons true (blank)))), cons true (cons true (cons true (rep (n + 21) [false] (R)))), .D⟩ := rfl
  have h1 : steps 16 ⟨cons true (cons true (cons true (cons true (blank)))), cons true (cons true (cons true (rep (n + 21) [false] (R)))), .D⟩ = some ⟨cons true (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons true (cons true (cons true (rep (n + 17) [false] (R)))))))), .A⟩ := rfl
  have h2 : steps 16 ⟨cons true (cons true (cons true (cons true (blank)))), cons true (cons true (cons false (cons true (cons true (cons true (cons true (rep (n + 17) [false] (R)))))))), .A⟩ = some ⟨cons true (blank), cons true (cons false (cons false (cons false (cons false (cons false (cons false (cons true (cons true (cons true (cons true (rep (n + 17) [false] (R)))))))))))), .B⟩ := rfl
  have h3 : steps 10 ⟨cons true (blank), cons true (cons false (cons false (cons false (cons false (cons false (cons false (cons true (cons true (cons true (cons true (rep (n + 17) [false] (R)))))))))))), .B⟩ = some ⟨cons true (blank), cons true (cons true (cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons true (cons true (cons true (cons true (rep (n + 17) [false] (R)))))))))))))), .B⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (h3))))

/-- One round: the head runs right over the block, the marker `000 1111` moves four cells into the gap, the block grows by six (two new cells at the left end of the tape) and the head comes back to the left end. -/
theorem round (n : Nat) (R : Tape) :
    steps (6 * n + 50) ⟨cons true (blank), rep (n + 1) [true, true] (cons false (cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons false (R)))))))))))), .B⟩ = some ⟨cons true (blank), cons true (cons true (cons true (cons true (cons true (rep (n) [true, true] (cons true (cons true (cons true (cons false (cons false (cons false (cons true (cons true (cons true (cons true (R)))))))))))))))), .B⟩ := by
  have hn : 1 + (0 + ((n) * 4 + (16 + (27 + (0 + ((n) * 2 + (6))))))) = 6 * n + 50 := by omega
  have h0 : steps 1 ⟨cons true (blank), rep (n + 1) [true, true] (cons false (cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons false (R)))))))))))), .B⟩ = some ⟨cons true (cons true (blank)), cons true (rep (n) [true, true] (cons false (cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons false (R))))))))))))), .D⟩ := rfl
  have h1 : steps 0 ⟨cons true (cons true (blank)), cons true (rep (n) [true, true] (cons false (cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons false (R))))))))))))), .D⟩ = some ⟨cons true (cons true (blank)), rep (n) [true, true] (cons true (cons false (cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons false (R))))))))))))), .D⟩ := by
    simp only [steps_zero, show cons true (rep (n) [true, true] (cons false (cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons false (R))))))))))))) = rep (n) [true, true] (cons true (cons false (cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons false (R))))))))))))) from
      rep_rotate (n) [true] [true, true] [true, true] rfl (cons false (cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons false (R))))))))))))]
  have c2 : ∀ L R : Tape, steps 4 ⟨app [] L, app [true, true] R, .D⟩ = some ⟨app [] (app [true, true] L), R, .D⟩ := fun _ _ => rfl
  have h2 : steps ((n) * 4) ⟨cons true (cons true (blank)), rep (n) [true, true] (cons true (cons false (cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons false (R))))))))))))), .D⟩ = some ⟨rep (n) [true, true] (cons true (cons true (blank))), cons true (cons false (cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons false (R)))))))))))), .D⟩ :=
    cross_r trans c2 (n) (cons true (cons true (blank))) (cons true (cons false (cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons false (R)))))))))))))
  have h3 : steps 16 ⟨rep (n) [true, true] (cons true (cons true (blank))), cons true (cons false (cons false (cons false (cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons false (R)))))))))))), .D⟩ = some ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons false (rep (n) [true, true] (cons true (cons true (blank))))))))))), cons true (cons true (cons true (cons true (R)))), .C⟩ := rfl
  have h4 : steps 27 ⟨cons false (cons true (cons true (cons true (cons true (cons true (cons true (cons false (rep (n) [true, true] (cons true (cons true (blank))))))))))), cons true (cons true (cons true (cons true (R)))), .C⟩ = some ⟨cons true (rep (n) [true, true] (cons true (cons true (blank)))), cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons true (cons true (cons true (cons true (R))))))))))), .C⟩ := rfl
  have h6 : steps 0 ⟨cons true (rep (n) [true, true] (cons true (cons true (blank)))), cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons true (cons true (cons true (cons true (R))))))))))), .C⟩ = some ⟨rep (n) [true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons true (cons true (cons true (cons true (R))))))))))), .C⟩ := by
    simp only [steps_zero, show cons true (rep (n) [true, true] (cons true (cons true (blank)))) = rep (n) [true, true] (cons true (cons true (cons true (blank)))) from
      rep_rotate (n) [true] [true, true] [true, true] rfl (cons true (cons true (blank)))]
  have c7 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .C⟩ = some ⟨L, app [true] (app [true, true] R), .C⟩ := fun _ _ => rfl
  have h7 : steps ((n) * 2) ⟨rep (n) [true, true] (cons true (cons true (cons true (blank)))), cons true (cons true (cons true (cons true (cons false (cons false (cons false (cons true (cons true (cons true (cons true (R))))))))))), .C⟩ = some ⟨cons true (cons true (cons true (blank))), cons true (rep (n) [true, true] (cons true (cons true (cons true (cons false (cons false (cons false (cons true (cons true (cons true (cons true (R)))))))))))), .C⟩ :=
    cross_l trans c7 (n) (cons true (cons true (cons true (blank)))) (cons true (cons true (cons true (cons false (cons false (cons false (cons true (cons true (cons true (cons true (R)))))))))))
  have h8 : steps 6 ⟨cons true (cons true (cons true (blank))), cons true (rep (n) [true, true] (cons true (cons true (cons true (cons false (cons false (cons false (cons true (cons true (cons true (cons true (R)))))))))))), .C⟩ = some ⟨cons true (blank), cons true (cons true (cons true (cons true (cons true (rep (n) [true, true] (cons true (cons true (cons true (cons false (cons false (cons false (cons true (cons true (cons true (cons true (R)))))))))))))))), .B⟩ := rfl
  exact steps_congr trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 (steps_seq trans h6 (steps_seq trans h7 (h8))))))))



/-- `c` reaches `c'` in some number of steps. -/
def Reaches (c c' : Config) : Prop := ∃ n, steps n c = some c'

theorem Reaches.trans {a b c : Config} (h₁ : Reaches a b) (h₂ : Reaches b c) : Reaches a c := by
  obtain ⟨n, hn⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ⟨n + m, steps_seq H38519.trans hn hm⟩

/-- `0^inf 1 B> (11)^m 000 1111 R`: the head at the left end, the block of ones, the marker, then `R`. -/
def W (m : Nat) (R : Tape) : Config :=
  ⟨cons true blank, rep m [true, true] (app [false, false, false, true, true, true, true] R), .B⟩

theorem one_rot (m : Nat) (s : Tape) : cons true (rep m [true, true] s) = rep m [true, true] (cons true s) :=
  rep_rotate m [true] [true, true] [true, true] rfl s

/-- One round, with its step count. -/
theorem round_steps (n : Nat) (R : Tape) : steps (6 * n + 50) (W (n + 1) (rep 4 [false] R)) = some (W (n + 4) R) := by
  have h := round n R
  have e : W (n + 4) R = ⟨cons true blank, cons true (cons true (cons true (cons true (cons true (rep n [true, true]
      (cons true (cons true (cons true (app [false, false, false, true, true, true, true] R))))))))), .B⟩ := by
    have e2 : ∀ s : Tape, cons true (cons true (cons true (cons true (cons true (rep n [true, true]
        (cons true (cons true (cons true s)))))))) = rep (n + 4) [true, true] s := by
      intro s
      have : rep n [true, true] (cons true (cons true (cons true s))) = rep (n + 1) [true, true] (cons true s) :=
        rep_app_comm n [true, true] (cons true s)
      rw [this]
      simp only [one_rot]
      show rep (n + 1) [true, true] (app [true, true] (app [true, true] (app [true, true] s))) = _
      rw [rep_app_comm, rep_app_comm, rep_app_comm]
    simp only [W]
    rw [e2]
  rw [e]
  exact h

theorem round' (n : Nat) (R : Tape) : Reaches (W (n + 1) (rep 4 [false] R)) (W (n + 4) R) := ⟨_, round_steps n R⟩

theorem rounds (k : Nat) : ∀ n R, Reaches (W (n + 1) (rep (4 * k) [false] R)) (W (n + 1 + 3 * k) R) := by
  induction k with
  | zero => intro n R; exact ⟨0, rfl⟩
  | succ k ih =>
    intro n R
    have e : rep (4 * (k + 1)) [false] R = rep 4 [false] (rep (4 * k) [false] R) := by
      rw [show 4 * (k + 1) = 4 + 4 * k by omega, rep_add]
    rw [e]
    have h2 := ih (n + 3) R
    rw [show n + 3 + 1 + 3 * k = n + 1 + 3 * (k + 1) by omega] at h2
    exact (round' n _).trans h2

/-- The rounds of a phase: from `0^inf A> 0 1 0^(4k+r+7) R` (gap at least 24) to the end of the gap. -/
theorem phase (k r : Nat) (R : Tape) (h : 17 ≤ 4 * k + r) :
    Reaches ⟨blank, cons false (cons true (rep (4 * k + r + 7) [false] R)), .A⟩ (W (3 * k + 3) (rep r [false] R)) := by
  have hn : 4 * k + r + 7 = (4 * k + r - 17) + 24 := by omega
  have hn' : (4 * k + r - 17) + 17 = 4 * k + r := by omega
  generalize 4 * k + r - 17 = n at hn hn'
  have h1 : Reaches ⟨blank, cons false (cons true (rep (4 * k + r + 7) [false] R)), .A⟩
      (W 3 (rep (n + 17) [false] R)) := ⟨_, by rw [hn]; exact start n R⟩
  have e : rep (n + 17) [false] R = rep (4 * k) [false] (rep r [false] R) := by
    rw [← rep_add, hn']
  rw [e] at h1
  have h2 := rounds k 2 (rep r [false] R)
  rw [show 2 + 1 + 3 * k = 3 * k + 3 by omega] at h2
  exact h1.trans h2

end H38519
