import Machine
import TM.MacroRules

namespace H138104
open TM

/-- `n` alternating cells, the first one `b`, in front of `T`. -/
def alt : Bool → Nat → Tape → Tape
  | _, 0, T => T
  | b, n + 1, T => cons b (alt (!b) n T)

/-- Is `n` odd? -/
def odd (n : Nat) : Bool := n % 2 == 1

theorem odd_succ (n : Nat) : odd (n + 1) = !odd n := by
  unfold odd; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]

theorem odd_add (m n : Nat) : odd (m + n) = (odd m ^^ odd n) := by
  induction n with
  | zero => simp [odd]
  | succ n ih => rw [← Nat.add_assoc, odd_succ, ih, odd_succ]; cases odd m <;> cases odd n <;> rfl

theorem odd_four (n : Nat) : odd (4 * n) = false := by unfold odd; simp; omega

theorem alt_add (b : Bool) (m n : Nat) (T : Tape) : alt b (m + n) T = alt b m (alt (b ^^ odd m) n T) := by
  induction m generalizing b with
  | zero => simp [alt, odd]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [alt]; rw [ih, odd_succ]; cases b <;> cases odd m <;> rfl

/-- The word `a`, `4 m` cells, the word `c`, all alternating: one alternating stretch. -/
theorem alt_mid (b : Bool) (i m j : Nat) (T : Tape) :
    alt b (i + 4 * m + j) T = alt b i (alt (b ^^ odd i) (4 * m) (alt (b ^^ odd i) j T)) := by
  rw [alt_add, alt_add, odd_add, odd_four, Bool.xor_false]

/-- The state in which the head, travelling right in phase `p`, reads the next cell; that cell is `bit p`. -/
def st (p : Nat) : St := match p % 4 with
  | 0 => .A
  | 1 => .A
  | 2 => .B
  | _ => .D

def bit (p : Nat) : Bool := !odd p

/-- The state in which the head, travelling left, reads the cell `b`. -/
def lst (b : Bool) : St := if b then .C else .B

theorem bit_succ (p : Nat) : bit (p + 1) = !bit p := by simp [bit, odd_succ]

theorem trans_right (p : Nat) : trans (st p) (bit p) = some (!bit p, .R, st (p + 1)) := by
  have h : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
  have e : p % 2 = p % 4 % 2 := by omega
  rcases h with h | h | h | h <;> simp [st, bit, odd, e, Nat.add_mod p 1 4, h, trans]

/-- **Travelling right** over `n` alternating cells: every cell is flipped, the phase goes on by `n`. -/
theorem travel_right (n p : Nat) (L R : Tape) :
    steps n ⟨L, alt (bit p) n R, st p⟩ = some ⟨alt (bit (p + n)) n L, R, st (p + n)⟩ := by
  induction n generalizing p L with
  | zero => rfl
  | succ n ih =>
    have h : step ⟨L, alt (bit p) (n + 1) R, st p⟩ = some ⟨cons (!bit p) L, alt (!bit p) n R, st (p + 1)⟩ := by
      show TM.step trans _ = _
      simp only [TM.step, alt, cons_zero, trans_right, tail_cons]
    show TM.steps trans (n + 1) _ = _
    rw [steps_succ_of_step trans n h, ← bit_succ]
    have := ih (p + 1) (cons (bit (p + 1)) L)
    rw [show TM.steps trans n _ = _ from this, show p + 1 + n = p + (n + 1) by omega, alt_add _ n 1]
    congr 3
    simp only [alt]
    rw [show p + (n + 1) = (p + 1) + n by omega]
    simp only [bit, odd_add]; congr 1
    cases odd p <;> cases odd n <;> rfl

theorem lcfg_cons (a : Bool) (l r : Tape) (q : St) : lcfg (cons a l) r q = ⟨l, cons a r, q⟩ := rfl

/-- **Travelling left** over `n` alternating cells: every cell is flipped. -/
theorem travel_left (n : Nat) (b : Bool) (L R : Tape) :
    steps n (lcfg (alt b n L) R (lst b)) = some (lcfg L (alt (b ^^ odd n) n R) (lst (b ^^ odd n))) := by
  induction n generalizing b R with
  | zero => simp [alt, odd]
  | succ n ih =>
    have h : step (lcfg (alt b (n + 1) L) R (lst b)) = some (lcfg (alt (!b) n L) (cons (!b) R) (lst (!b))) := by
      cases b <;> rfl
    show TM.steps trans (n + 1) _ = _
    rw [steps_succ_of_step trans n h, show TM.steps trans n _ = _ from ih (!b) (cons (!b) R), odd_succ]
    have e : (!b ^^ odd n) = (b ^^ !odd n) := by cases b <;> cases odd n <;> rfl
    rw [e, alt_add _ n 1]
    congr 3
    simp only [alt]; congr 1
    cases b <;> cases odd n <;> rfl

theorem cross_right (p m : Nat) (L R : Tape) :
    steps (4 * m) ⟨L, alt (bit p) (4 * m) R, st p⟩ = some ⟨alt (bit p) (4 * m) L, R, st p⟩ := by
  rw [travel_right]
  have h1 : bit (p + 4 * m) = bit p := by simp [bit, odd_add, odd_four]
  have h2 : st (p + 4 * m) = st p := by simp [st, Nat.add_mul_mod_self_left]
  rw [h1, h2]

theorem cross_left (b : Bool) (m : Nat) (L R : Tape) :
    steps (4 * m) (lcfg (alt b (4 * m) L) R (lst b)) = some (lcfg L (alt b (4 * m) R) (lst b)) := by
  rw [travel_left, odd_four, Bool.xor_false]

/-- `n` alternating cells after which the cell `f` goes on alternating, in front of `T`. -/
def pre (f : Bool) (n : Nat) (T : Tape) : Tape := alt (f ^^ odd n) n T

end H138104
