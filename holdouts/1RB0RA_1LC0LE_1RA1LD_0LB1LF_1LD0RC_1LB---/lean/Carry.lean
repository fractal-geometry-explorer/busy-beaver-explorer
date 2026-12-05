import Machine
import CarryRules
import Macro
import Reset

/-!
# The carry counter behind the first level, for any number of levels

Write a level as `enc a b = (110)^a 11 (100)^b` and a list of levels as `encs`.  A *carry* enters a level list from
the left with the head in state `A`.  Every level with `b = 0` or `b = 1` (and `a ≥ 6`) is crossed and left in a
"Z form" (`rp0`, `rp1` of `CarryRules.lean`); the first level with `b ≥ 2` ticks (`tG`; `tO` for `a = 0`; `tQ` for the
word `11 11 11 11 (100)^m`, which is `(6, m − 4)` after the tick), and the head turns back in state `C`.

On the way back each crossed level is restored, right to left.  The head arrives from the level to its right with
one of three *signals* (`Sig`): `C` (that level absorbed the carry), `Bv n` = `B> 1 0 (100)^n`, `Bz n` =
`B> 0 0 (100)^n` (it did not; the `100`s are that level's unfinished image).  Each of the six left steps finishes the
level to the right and leaves the current one as a signal (`lstep`):

| signal from the right | level here `(c + 6, 0)` | level here `(c + 6, 1)` |
|---|---|---|
| `C`      | `Bz (c + 6)`                         | `Bv (c + 7)` |
| `Bv n`   | `Bv (c + 5)`, finishes `(2, n − 1)`  | `C`, finishes `(c + 6, 0)` and `(0, n + 1)` |
| `Bz n`   | `Bv (c + 5)`, finishes `(6, n − 5)`  | `C`, finishes `(c + 6, 0)` and `11 11 11 11 (100)^(n − 1)` |

These are exactly the cases of the carry rule of `py/carry.py` (tick; reset to `(6, a − 5)` or `(2, a − 2)`; reset to
`(2, a)`; borrow to `(a, 0)` with `(0, c + d)`, `(0, c + 2)` or the Q word): `C` means "absorbs".  `carry_run` puts
them together by induction over the crossed levels.
-/

namespace H112769
set_option linter.unusedSimpArgs false
open TM

/-- A level `(110)^a 11 (100)^b` in front of `R`. -/
def enc (a b : Nat) (R : Tape) : Tape := rep a W (cons true (cons true (rep b V R)))

/-- A list of levels in front of `R`. -/
def encs : List (Nat × Nat) → Tape → Tape
  | [], R => R
  | (a, b) :: L, R => enc a b (encs L R)

/-- A crossed level: `(false, c)` is `(c + 6, 0)`, `(true, c)` is `(c + 6, 1)`. -/
def zlev : Bool × Nat → Nat × Nat
  | (false, c) => (c + 6, 0)
  | (true, c) => (c + 6, 1)

/-- The Z form a crossed level is left in (left tape, nearest cell first). -/
def Zl : Bool × Nat → Tape → Tape
  | (false, c), X => cons false (cons true (cons false (cons false (rep (c + 5) [true, false, false] (cons false X)))))
  | (true, c), X => cons false (cons true (cons false (cons false (cons true (cons false
      (rep (c + 5) [false, true, false] (cons false (cons true X))))))))

/-- The signal the head brings back from the right. -/
inductive Sig where
  | C
  | Bv (n : Nat)
  | Bz (n : Nat)

/-- The tape right of the head for a signal, in front of the finished levels `F`. -/
def Sig.tape : Sig → Tape → Tape
  | .C, F => F
  | .Bv n, F => cons true (cons false (rep n V F))
  | .Bz n, F => cons false (cons false (rep n V F))

/-- The head's state for a signal. -/
def Sig.st : Sig → St
  | .C => .C
  | _ => .B

/-- One left step: the signal and finished levels before and after crossing the level `z` back. -/
def lstep : Bool × Nat → Sig × List (Nat × Nat) → Sig × List (Nat × Nat)
  | (false, c), (.C, Fs) => (.Bz (c + 6), Fs)
  | (true, c), (.C, Fs) => (.Bv (c + 7), Fs)
  | (false, c), (.Bv (n + 1), Fs) => (.Bv (c + 5), (2, n) :: Fs)
  | (true, c), (.Bv n, Fs) => (.C, (c + 6, 0) :: (0, n + 1) :: Fs)
  | (false, c), (.Bz (n + 6), Fs) => (.Bv (c + 5), (6, n + 1) :: Fs)
  | (true, c), (.Bz (n + 1), Fs) => (.C, (c + 6, 0) :: (0, 0) :: (0, 0) :: (0, 0) :: (0, n) :: Fs)
  | _, s => s

theorem enc_head (a b : Nat) (R : Tape) : ∃ T, enc a b R = cons true T := by
  cases a with
  | zero => exact ⟨_, rfl⟩
  | succ a => exact ⟨_, rfl⟩

theorem encs_head (f : Nat × Nat) (Fs : List (Nat × Nat)) (R : Tape) : ∃ T, encs (f :: Fs) R = cons true T := by
  obtain ⟨a, b⟩ := f
  exact enc_head a b _

/-- The signals that occur: `C` comes with a tape that starts with `1` (at least one finished level, or a tape end
that starts with `1`), `Bv n` has `n ≥ 1`, `Bz n` has `n ≥ 6`. -/
def Good : Sig × List (Nat × Nat) → Tape → Prop
  | (.C, Fs), R => ∃ T, encs Fs R = cons true T
  | (.Bv n, _), _ => 1 ≤ n
  | (.Bz n, _), _ => 6 ≤ n

theorem good_lstep (z : Bool × Nat) (s : Sig × List (Nat × Nat)) (R : Tape) (h : Good s R) :
    Good (lstep z s) R := by
  obtain ⟨b, c⟩ := z
  obtain ⟨σ, Fs⟩ := s
  cases b <;> cases σ with
  | C => simp only [lstep, Good]; omega
  | Bv n =>
    simp only [Good] at h
    first
    | (obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simp only [lstep, Good]; omega)
    | (simp only [lstep, Good]; exact encs_head _ _ _)
  | Bz n =>
    simp only [Good] at h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    first
    | (simp only [lstep, Good]; omega)
    | (show Good (lstep _ (Sig.Bz (m + 5 + 1), Fs)) R; simp only [lstep, Good]; exact encs_head _ _ _)

/-! The pieces in these words. -/

theorem rpass (z : Bool × Nat) (X R : Tape) :
    ∃ k, steps k ⟨X, enc (zlev z).1 (zlev z).2 R, .A⟩ = some ⟨Zl z X, R, .A⟩ := by
  obtain ⟨b, c⟩ := z
  cases b
  · exact ⟨_, by simpa [enc, zlev, Zl] using rp0 c X R⟩
  · exact ⟨_, by simpa [enc, zlev, Zl, V] using rp1 c X R⟩

theorem tickG (a b : Nat) (X R : Tape) :
    steps (16 * a + 40) ⟨X, enc (a + 1) (b + 2) R, .A⟩ = some ⟨X, enc (a + 3) b R, .C⟩ := by
  have h := tG a b X R
  rw [rot a] at h
  simp only [enc, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V] at h ⊢
  exact h

theorem tickO (b : Nat) (X R : Tape) :
    steps 24 ⟨X, enc 0 (b + 2) R, .A⟩ = some ⟨X, enc 2 b R, .C⟩ := by
  have h := tO b X R
  simp only [enc, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V] at h ⊢
  exact h

theorem tickQ (b : Nat) (X R : Tape) :
    steps 116 ⟨X, encs [(0, 0), (0, 0), (0, 0), (0, b + 4)] R, .A⟩ = some ⟨X, enc 6 b R, .C⟩ := by
  have h := tQ b X R
  simp only [encs, enc, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V] at h ⊢
  exact h

theorem lpass (z : Bool × Nat) (s : Sig × List (Nat × Nat)) (X R : Tape) (h : Good s R) :
    ∃ k, steps k ⟨Zl z X, s.1.tape (encs s.2 R), s.1.st⟩ =
      some ⟨X, (lstep z s).1.tape (encs (lstep z s).2 R), (lstep z s).1.st⟩ := by
  obtain ⟨b, c⟩ := z
  obtain ⟨σ, Fs⟩ := s
  cases σ with
  | C =>
    obtain ⟨T, hT⟩ := h
    cases b
    · have e := lC0 c X T
      rw [rotV (c + 5)] at e
      simp only [Zl, lstep, Sig.tape, Sig.st, hT] at e ⊢
      exact ⟨_, e⟩
    · have e := lC1 c X T
      simp only [Zl, lstep, Sig.tape, Sig.st, hT, V, nf_succ, nf_app3, nf_zero, nf_V] at e ⊢
      exact ⟨_, e⟩
  | Bv n =>
    simp only [Good] at h
    cases b
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have e := lV0 c m X (encs Fs R)
      simp only [Zl, lstep, Sig.tape, Sig.st, encs, enc, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V] at e ⊢
      exact ⟨_, e⟩
    · have e := lV1 c n X (encs Fs R)
      rw [rot (c + 5)] at e
      simp only [Zl, lstep, Sig.tape, Sig.st, encs, enc, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V] at e ⊢
      exact ⟨_, e⟩
  | Bz n =>
    simp only [Good] at h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    cases b
    · have e := lZ0 c m X (encs Fs R)
      simp only [Zl, lstep, Sig.tape, Sig.st, encs, enc, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V] at e ⊢
      exact ⟨_, e⟩
    · have e := lZ1 c (m + 5) X (encs Fs R)
      rw [rot (c + 5)] at e
      simp only [Zl, lstep, Sig.tape, Sig.st, encs, enc, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V] at e ⊢
      exact ⟨_, e⟩

/-- The carry: the crossed levels `Zs`, then a part `T` that the carry turns back from with the signal and finished
levels `s0` (a tick, or anything proved like one), whatever is left of the head. -/
theorem carry_run (Zs : List (Bool × Nat)) (s0 : Sig × List (Nat × Nat)) (T R : Tape) (hs0 : Good s0 R)
    (hT : ∀ X, ∃ k, steps k ⟨X, T, .A⟩ = some ⟨X, s0.1.tape (encs s0.2 R), s0.1.st⟩) (X : Tape) :
    Good (Zs.foldr lstep s0) R ∧
    ∃ k, steps k ⟨X, encs (Zs.map zlev) T, .A⟩ =
      some ⟨X, (Zs.foldr lstep s0).1.tape (encs (Zs.foldr lstep s0).2 R), (Zs.foldr lstep s0).1.st⟩ := by
  induction Zs generalizing X with
  | nil => exact ⟨hs0, hT X⟩
  | cons z Zs ih =>
    obtain ⟨hg, k₂, h₂⟩ := ih (Zl z X)
    obtain ⟨k₁, h₁⟩ := rpass z X (encs (Zs.map zlev) T)
    obtain ⟨k₃, h₃⟩ := lpass z _ X R hg
    refine ⟨good_lstep z _ R hg, k₁ + (k₂ + k₃), ?_⟩
    have e : encs ((z :: Zs).map zlev) T = enc (zlev z).1 (zlev z).2 (encs (Zs.map zlev) T) := by
      simp [encs]
    rw [e]
    exact steps_seq trans h₁ (steps_seq trans h₂ h₃)

end H112769
