import BlockMap

/-!
# The block map with exact step counts

`BlockMap.lean` proves that every move of `next` is a run of the machine, without counting its steps.  The pieces
have exact counts: moving two 1s of a left block of `a + 3` ones takes `2a + 11` steps (`twoC`), so halving a block
`2q + e + 1` takes `2q² + (2e + 9)q` (`halveC`), and pouring a right half `R` back to the left takes `pcost R`
(`pourC`).  `mcost` is the count of a move (`cost_rel`).

`go` runs the orbit from `([2], [])` and adds up the counts; `runs_of_go` turns the total into a run of the machine
from blank tape (3 steps to `([2], [])`).  Kernel only; the long run is in `Long.lean`.
-/

set_option autoImplicit false

namespace H118184

open TM

theorem eqc {n : Nat} {c c' d d' : Config} (h : steps n c = some d) (e₁ : c' = c) (e₂ : d = d') :
    steps n c' = some d' := by rw [e₁, h, e₂]

theorem twoC (a : Nat) (X Y : Tape) :
    steps (2 * a + 11) ⟨rep (a + 3) [true] (cons false X), cons false Y, .D⟩
      = some ⟨rep (a + 1) [true] (cons false (cons true X)), cons false (cons true Y), .D⟩ := by
  have h₁ : steps 2 ⟨rep (a + 3) [true] (cons false X), cons false Y, .D⟩
      = some ⟨rep (a + 1) [true] (cons false X), cons true (cons false (cons false Y)), .A⟩ := rfl
  have h₂ := walkA (a + 1) (cons false X) (cons false (cons false Y))
  have h₃ : steps 3 ⟨cons false X, cons true (rep (a + 1) [true] (cons false (cons false Y))), .A⟩
      = some ⟨cons false (cons true X), rep (a + 1) [true] (cons false (cons false Y)), .F⟩ := rfl
  have h₄ := walkF (a + 1) (cons false (cons true X)) (cons false (cons false Y))
  have h₅ : steps 4 ⟨rep (a + 1) [true] (cons false (cons true X)), cons false (cons false Y), .F⟩
      = some ⟨rep (a + 1) [true] (cons false (cons true X)), cons false (cons true Y), .D⟩ := rfl
  exact steps_congr trans (by omega) (steps_seq trans h₁ (steps_seq trans h₂ (steps_seq trans h₃ (steps_seq trans h₄ h₅))))

theorem halveC (e q : Nat) : ∀ X Y : Tape,
    steps (2 * q * q + (2 * e + 9) * q) ⟨rep (2 * q + e + 1) [true] (cons false X), cons false Y, .D⟩
      = some ⟨rep (e + 1) [true] (cons false (rep q [true] X)), cons false (rep q [true] Y), .D⟩ := by
  induction q with
  | zero => intro X Y; rw [show 2 * 0 + e + 1 = e + 1 by omega]; rfl
  | succ q ih =>
    intro X Y
    have h := twoC (2 * q + e) X Y
    rw [show 2 * q + e + 3 = 2 * (q + 1) + e + 1 by omega] at h
    have h' := steps_seq trans h (ih (cons true X) (cons true Y))
    rw [ones_snoc, ones_snoc] at h'
    refine steps_congr trans ?_ h'
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    omega

/-- The count of pouring a right half to the left. -/
def pcost : List Nat → Nat
  | [] => 1
  | e :: R => e + 4 + pcost R

theorem pourC (R : List Nat) : ∀ (k : Nat) (L : List Nat),
    steps (pcost R) ⟨cons false (enc (k :: L)), enc R, .F⟩ = some ⟨enc (pour R (k :: L)), cons false (enc [0]), .D⟩ := by
  induction R with
  | nil =>
    intro k L
    exact eqc (n := 1) (d := ⟨enc (k :: L), cons false (cons true (tail blank)), .D⟩) rfl rfl
      (by simp only [enc, pour, tail_blank, cons_false_blank]; rfl)
  | cons e R ih =>
    intro k L
    have h₁ := walkF (e + 1) (cons false (enc (k :: L))) (cons false (enc R))
    have h₂ : steps 3 ⟨rep (e + 1) [true] (cons false (enc (k :: L))), cons false (enc R), .F⟩
        = some ⟨cons false (enc (e :: k :: L)), enc R, .F⟩ := rfl
    exact steps_congr trans (by simp only [pcost]; omega) (steps_seq trans h₁ (steps_seq trans h₂ (ih e (k :: L))))

/-- The count of a move (meaningless where `next` stops). -/
def mcost : S → Nat
  | ([], _) => 0
  | (a :: _, R) =>
    if a % 2 = 1 then 2 * (a / 2) * (a / 2) + 11 * (a / 2) + 6
    else match add (a / 2) R with
      | [] => 2 * (a / 2) * (a / 2) + 9 * (a / 2) + 5
      | [0] => 2 * (a / 2) * (a / 2) + 9 * (a / 2) + 8
      | 0 :: _ :: _ => 0
      | 1 :: _ => 2 * (a / 2) * (a / 2) + 9 * (a / 2) + 8
      | (d + 2) :: R' => 2 * (a / 2) * (a / 2) + 9 * (a / 2) + 5 + (d + 6 + pcost R')

theorem cost_rel : ∀ s s', next s = some s' → steps (mcost s) (conf s) = some (conf s') := by
  rintro ⟨L, R⟩ s' hs
  rcases L with _ | ⟨a, L⟩
  · simp [next] at hs
  · have ha : a = 2 * (a / 2) + a % 2 := by omega
    have h := halveC (a % 2) (a / 2) (enc L) (enc R)
    rw [← ha, ← enc_add, ← enc_add] at h
    rcases Nat.mod_two_eq_zero_or_one a with e | e
    · -- even
      rw [e, show (2 * 0 + 9) * (a / 2) = 9 * (a / 2) by omega] at h
      have h₀ : steps (2 * (a / 2) * (a / 2) + 9 * (a / 2) + 5) (conf (a :: L, R))
          = some ⟨rep 3 [true] (enc (add (a / 2) L)), enc (add (a / 2) R), .D⟩ :=
        steps_congr trans (by omega) (steps_seq trans h (last_one _ _))
      have ea : ∀ j, enc (add (a / 2 + j) L) = rep j [true] (enc (add (a / 2) L)) := by
        intro j; rw [enc_add, enc_add, ones_ones]; exact ones_eq (by omega) _
      simp only [next, e, show ¬ (0 = 1) by omega, ite_false] at hs
      simp only [mcost, e, show ¬ (0 = 1) by omega, ite_false]
      generalize add (a / 2) R = R₁ at h₀ hs ⊢
      match R₁, h₀, hs with
      | [], h₀, hs =>
        cases hs
        dsimp only
        exact h₀.trans (by simp only [conf, ea, enc, cons_false_blank])
      | [0], h₀, hs =>
        cases hs
        dsimp only
        refine steps_congr trans (by omega) (steps_seq trans h₀ (eqc (n := 3) rfl rfl ?_))
        simp only [conf, ea, enc, cons_false_blank]; rfl
      | 0 :: e' :: R', _, hs => cases hs
      | 1 :: R', h₀, hs =>
        cases hs
        dsimp only
        refine steps_congr trans (by omega) (steps_seq trans h₀ (eqc (n := 3) rfl rfl ?_))
        simp only [conf, ea, enc_add]; rfl
      | (d + 2) :: R', h₀, hs =>
        cases hs
        dsimp only
        have h₁ : steps 2 ⟨rep 3 [true] (enc (add (a / 2) L)), enc ((d + 2) :: R'), .D⟩
            = some ⟨cons false (rep 4 [true] (enc (add (a / 2) L))), rep (d + 1) [true] (cons false (enc R')), .F⟩ := rfl
        have h₂ := walkF (d + 1) (cons false (rep 4 [true] (enc (add (a / 2) L)))) (cons false (enc R'))
        have h₃ : steps 3 ⟨rep (d + 1) [true] (cons false (rep 4 [true] (enc (add (a / 2) L)))), cons false (enc R'), .F⟩
            = some ⟨cons false (enc (d :: add (a / 2 + 4) L)), enc R', .F⟩ := by
          simp only [enc, ea]; rfl
        exact steps_congr trans (by omega)
          (steps_seq trans h₀ (steps_seq trans h₁ (steps_seq trans h₂ (steps_seq trans h₃ (pourC R' _ _)))))
    · -- odd
      rw [e, show (2 * 1 + 9) * (a / 2) = 11 * (a / 2) by omega] at h
      simp only [next, e, ite_true] at hs
      cases hs
      simp only [mcost, e, ite_true]
      have ea : enc (add (a / 2 + 1) L) = cons true (enc (add (a / 2) L)) := by
        rw [enc_add, enc_add, ones_cons]
      exact steps_congr trans (by omega) (steps_seq trans h (eqc (n := 6) rfl rfl (by simp only [conf, ea, enc]; rfl)))

/-! ## Adding up the counts -/

/-- `k` moves from `s`, adding the counts to `T`; `0` if the map stops. -/
def go : Nat → S → Nat → Nat
  | 0, _, T => T
  | k + 1, s, T => match next s with
    | some s' => go k s' (T + mcost s)
    | none => 0

theorem go_sound : ∀ k s T, 0 < go k s T → ∃ n d, go k s T = T + n ∧ steps n (conf s) = some d := by
  intro k
  induction k with
  | zero => intro s T _; exact ⟨0, _, rfl, rfl⟩
  | succ k ih =>
    intro s T h
    simp only [go] at h ⊢
    cases e : next s with
    | none => rw [e] at h; simp only at h; omega
    | some s' =>
      rw [e] at h
      simp only at h ⊢
      obtain ⟨n, d, hn, hr⟩ := ih s' _ h
      exact ⟨mcost s + n, d, by rw [hn]; omega, steps_seq trans (cost_rel s s' e) hr⟩

theorem init_conf : steps 3 init = some (conf ([2], [])) := by
  simp only [conf, enc, cons_false_blank]; rfl

/-- If `k` moves from blank tape add up to at least `B` steps, the machine runs `B` steps without halting. -/
theorem runs_of_go {k B : Nat} (h : decide (B ≤ go k ([2], []) 3) = true) : ∃ d, steps B init = some d := by
  simp only [decide_eq_true_eq] at h
  rcases Nat.eq_zero_or_pos (go k ([2], []) 3) with h0 | hp
  · exact ⟨init, by rw [show B = 0 by omega]; rfl⟩
  obtain ⟨n, d, hn, hs⟩ := go_sound k ([2], []) 3 hp
  have h2 := steps_seq trans init_conf hs
  obtain ⟨e, he⟩ : ∃ e, 3 + n = B + e := ⟨3 + n - B, by omega⟩
  rw [he] at h2
  exact steps_le trans h2

set_option maxRecDepth 100000 in
/-- Check: 1000 moves pass 10^7 steps (kernel). -/
theorem no_halt_kernel : ∃ d, steps (10 ^ 7) init = some d := runs_of_go (k := 1000) (by decide)

end H118184
