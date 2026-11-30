import Phase

/-!
# 1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF: the hydra-point bit decides a halt

An independent check, in this repository's Lean model, of the top step of the external result
(github.com/Yeyito777/bbchallenge-discoveries, folder `bb6-hydra-point`, November 2026): if `H^m(10)` is odd,
with `H n = floor(3n/2)` and `m = 114817814715809`, then the machine halts from blank tape.

The bridge: along the phases, `S (u, x) = x + u + 14` follows `H` exactly (`S_ph`). Epoch 3 starts at
`P 459271258863231 3 5` and makes `459271258863231 / 4 = 114817814715807` phases from `(3, 5)`, whose `S` is
`22 = H (H 10)`. So `S` at the end of epoch 3 is `H^m(10)`. Epoch 3 ends with `r = 3`, giving epoch 4 at
`c4 = 2x + 4 + 2u`; if `x + u` is odd then `c4 % 4 = 2`, and an epoch with `r = 2` always ends in a halt.

The external computation of the bit (`H^m(10) mod 2^64 = 0x09fe79b53711fae7`) is not checked here.
-/

namespace H116538

open TM

/-- The Hydra map `n ↦ floor(3n/2)`. -/
def H (n : Nat) : Nat := 3 * n / 2

/-- `Hn k n = H^k(n)`. -/
def Hn : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => Hn k (H n)

/-- The quantity that follows `H` along phases. -/
def S (p : Nat × Nat) : Nat := p.1 + p.2 + 14

theorem S_ph (p : Nat × Nat) : S (ph p) = H (S p) := by
  obtain ⟨u, x⟩ := p
  simp only [S, ph, H]
  omega

theorem S_phN (k : Nat) (p : Nat × Nat) : S (phN k p) = Hn k (S p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    show S (phN k (ph p)) = Hn k (H (S p))
    rw [ih, S_ph]

theorem Hn_add_two (k n : Nat) : Hn (k + 2) n = Hn k (H (H n)) := rfl

/-- **If `H^114817814715809(10)` is odd, the machine halts from blank tape.** -/
theorem hydra_point_halts (h : Hn 114817814715809 10 % 2 = 1) : HaltsFromBlank := by
  rw [halts_iff]
  refine ⟨5, ?_⟩
  have h4 : epochs 4 = ends 459271258863231 := by
    show (epochs 3).bind ends = _
    rw [epochs_first.2.2]; rfl
  have hS : S (phN 114817814715807 (3, 5)) = Hn (114817814715807 + 2) 10 := by
    rw [S_phN, Hn_add_two 114817814715807 10]
    exact congrArg (Hn 114817814715807) rfl
  have he : ends 459271258863231 =
      endv 3 (phN 114817814715807 (3, 5)).1 (phN 114817814715807 (3, 5)).2 := by
    unfold ends
    rw [show (459271258863231 : Nat) / 4 = 114817814715807 from rfl,
      show (459271258863231 : Nat) % 4 = 3 from rfl]
  rw [show (114817814715809 : Nat) = 114817814715807 + 2 from rfl] at h
  rw [← hS] at h
  generalize phN 114817814715807 (3, 5) = p at h he
  obtain ⟨u, x⟩ := p
  simp only [S] at h
  simp only [endv, ite_true] at he
  show (epochs 4).bind ends = none
  rw [h4, he]
  show ends (2 * x + 4 + 2 * u) = none
  unfold ends
  rw [show (2 * x + 4 + 2 * u) % 4 = 2 by omega]
  simp [endv]

end H116538
