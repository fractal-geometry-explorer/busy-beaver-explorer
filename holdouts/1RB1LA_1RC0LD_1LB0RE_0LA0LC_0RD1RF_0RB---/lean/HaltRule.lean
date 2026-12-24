import ManyRules

/-! # 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---: a fast marker at odd distance from a frozen wall 1 1 halts

The snapshot is `L 1 0 1 1 t^(2k+1) 1 0 t^b D t^(w₁+2) D … D t^(c+2) E> 0^∞`, for every tape `L`, every list of active
defects and all k, b, c with c ≥ k.  The fast marker eats two t per round (`fast_many`), so after k rounds one t is
left between it and the wall; the next left sweep then runs into the wall and F reads a 1.  The odd case of the rule
measured by `py/levels/halt_rule.py`; that the even case passes is not proved here.  The
cells `1 0` left of the wall are what a run of t leaves there; with one more 0 (`t^m 0 1 1`) the last sweep goes on to
the left and its end depends on what stands there, so that case is not covered.  Kernel only. -/

namespace H162730

open TM

/-- The fast marker eats 2k t in k rounds, whatever is left of the run it eats. -/
theorem fast_iter : ∀ (k a b c : Nat) (ws : List Nat) (L : Tape), ∃ n,
    steps n ⟨rep (c + k + 2) tL (Mid ws (rep b [false, true, true] (cons false (cons true
        (rep (a + 2 * k) [false, true, true] L))))), blank, .E⟩ =
      some ⟨rep (c + 2) tL (Mid ws (rep (b + 4 * k) [false, true, true] (cons false (cons true
        (rep a [false, true, true] L))))), blank, .E⟩
  | 0, _, _, _, _, _ => ⟨0, rfl⟩
  | k + 1, a, b, c, ws, L => by
    obtain ⟨n, hn⟩ := fast_iter k a (b + 4) c ws L
    have h := fast_many (a + 2 * k) b (c + k + 1) ws L
    have e1 : c + (k + 1) + 2 = c + k + 1 + 2 := by omega
    have e2 : a + 2 * (k + 1) = a + 2 * k + 2 := by omega
    have e3 : b + 4 * (k + 1) = b + 4 + 4 * k := by omega
    have e4 : c + k + 1 + 1 = c + k + 2 := by omega
    rw [e4] at h
    rw [e1, e2, e3]
    exact ⟨_, steps_seq trans h hn⟩

/-- The last sweep: with one t left between the fast marker and the wall, F reads a 1. -/
theorem halt_gadget (L R : Tape) :
    steps 18 ⟨cons false (cons true (rep 1 [false, true, true] (cons true (cons true (cons false (cons true L)))))),
        cons true R, .D⟩ = some ⟨cons true (cons false (cons true (cons true (cons false L)))), cons true (cons false (cons false (cons true (cons false R)))), .F⟩ := rfl

/-- **A fast marker at an odd distance from a frozen wall 1 1 halts.** -/
theorem wall_halts (k b c : Nat) (ws : List Nat) (L : Tape) : ∃ n s,
    steps n ⟨rep (c + k + 2) tL (Mid ws (rep b [false, true, true] (cons false (cons true
        (rep (2 * k + 1) [false, true, true] (cons true (cons true (cons false (cons true L))))))))), blank, .E⟩ = some s ∧
      step s = none := by
  obtain ⟨n, hn⟩ := fast_iter k 1 b c ws (cons true (cons true (cons false (cons true L))))
  rw [show 1 + 2 * k = 2 * k + 1 by omega] at hn
  let W := cons false (cons true (rep 1 [false, true, true] (cons true (cons true (cons false (cons true L))))))
  let G := rep (b + 4 * k) [false, true, true] W
  let R0 := app [false, true] blank
  have h0 : steps 6 ⟨rep (c + 2) tL (Mid ws G), blank, .E⟩ =
      some ⟨rep (c + 2) tL (Mid ws G), app [true] R0, .D⟩ := rfl
  have h1 := cross_l trans t_left (c + 2) (Mid ws G) R0
  have h2 := left_mid ws G (rep (c + 2) tI R0)
  have h3 := cross_l trans t_left (b + 4 * k) W (MidI ws (rep (c + 2) tI R0))
  have h4 := halt_gadget L (rep (b + 4 * k) tI (MidI ws (rep (c + 2) tI R0)))
  exact ⟨_, _, steps_seq trans hn (steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2
    (steps_seq trans h3 h4)))), rfl⟩

end H162730
