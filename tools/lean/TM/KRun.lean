import Lean

/-!
# Long runs of a map on numbers in Lean's kernel

`by decide +kernel` can run a map for 10^5 steps and more on numbers of 10^5 digits if the map is written for it.  The
kernel computes `+ - * / %`, powers and comparisons of two numerals fast, and these are the tools for the rest:

* `force x f = f x`, but the kernel turns `x` into a numeral first.
* `lg x = Nat.log2 x`: the kernel's own `Nat.log2` goes bit by bit.
* `dbl f j` makes `2^j` steps of `f` by doubling, so that the kernel does not nest `2^j` calls.  `dbl_eq` ties it to
  any function `it` that iterates `f`.
* `after% o`: the value of `o : Option α` as a literal, found by compiled code; a statement that uses it is still checked by
  the kernel.  A long run is cut in theorems of some thousand steps with it, and the kernel drops its memory in between.

One thing to avoid: the kernel finds a stored numeral by its lowest 64 bits, so many big numerals that agree there
(2^n for many n, say) make it slow.
-/

namespace TM.KRun

/-- `force x f = f x`; the kernel evaluates `x` to a numeral before it goes on. -/
def force {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | n + 1 => f (Nat.succ n)

@[simp] theorem force_eq {α : Type} (x : Nat) (f : Nat → α) : force x f = f x := by cases x <;> rfl

/-- `i` plus the binary logarithm of `x`, for `0 < x < 2^(2^j)`. -/
def lgAux : Nat → Nat → Nat → Nat
  | 0, i, _ => i
  | j + 1, i, x =>
    bif Nat.ble (2 ^ 2 ^ j) x then force (i + 2 ^ j) fun i => force (x / 2 ^ 2 ^ j) fun x => lgAux j i x
    else lgAux j i x

theorem lgAux_eq : ∀ j i x : Nat, 0 < x → x < 2 ^ 2 ^ j → lgAux j i x = i + x.log2
  | 0, i, x, h0, h => by
    obtain rfl : x = 1 := by rw [Nat.pow_zero, Nat.pow_one] at h; omega
    rfl
  | j + 1, i, x, h0, h => by
    have hp := Nat.two_pow_pos (2 ^ j)
    unfold lgAux
    cases hb : Nat.ble (2 ^ 2 ^ j) x with
    | false =>
      have : ¬ 2 ^ 2 ^ j ≤ x := fun h' => by rw [Nat.ble_eq.mpr h'] at hb; cases hb
      exact lgAux_eq j i x h0 (by omega)
    | true =>
      have hle := Nat.ble_eq.mp hb
      have e : 2 ^ 2 ^ (j + 1) = 2 ^ 2 ^ j * 2 ^ 2 ^ j := by rw [← Nat.pow_add, Nat.pow_succ, Nat.mul_two]
      rw [e] at h
      have h1 : 0 < x / 2 ^ 2 ^ j := Nat.div_pos hle hp
      simp only [Bool.cond_true, force_eq]
      rw [lgAux_eq j _ _ h1 (Nat.div_lt_of_lt_mul h)]
      have hl : x.log2 = 2 ^ j + (x / 2 ^ 2 ^ j).log2 := by
        have hx : x ≠ 0 := by omega
        have h2 := Nat.log2_self_le (n := x / 2 ^ 2 ^ j) (by omega)
        have h3 := Nat.lt_log2_self (n := x / 2 ^ 2 ^ j)
        have h4 : 2 ^ (2 ^ j + (x / 2 ^ 2 ^ j).log2) ≤ x := by
          rw [Nat.pow_add]
          exact Nat.le_trans (Nat.mul_le_mul_left _ h2) (Nat.mul_div_le _ _)
        have h5 : x < 2 ^ (2 ^ j + ((x / 2 ^ 2 ^ j).log2 + 1)) := by
          rw [Nat.pow_add]
          exact Nat.lt_of_lt_of_le (Nat.lt_mul_div_succ x hp) (Nat.mul_le_mul_left _ h3)
        have h6 := (Nat.le_log2 hx).mpr h4
        have h7 := (Nat.log2_lt hx).mpr h5
        omega
      omega

/-- The binary logarithm, quick in the kernel for `x < 2^(2^20)`. -/
def lg (x : Nat) : Nat :=
  bif x == 0 then 0
  else bif Nat.blt x (2 ^ 2 ^ 6) then lgAux 6 0 x
  else bif Nat.blt x (2 ^ 2 ^ 20) then lgAux 20 0 x
  else x.log2

theorem blt_lt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

theorem lg_eq (x : Nat) : lg x = x.log2 := by
  unfold lg
  cases h0 : x == 0 with
  | true => rw [eq_of_beq h0]; rfl
  | false =>
    have hx : 0 < x := Nat.pos_of_ne_zero fun h => by rw [h] at h0; cases h0
    rw [Bool.cond_false]
    cases h1 : Nat.blt x (2 ^ 2 ^ 6) with
    | true => rw [Bool.cond_true, lgAux_eq 6 0 x hx (blt_lt h1), Nat.zero_add]
    | false =>
      rw [Bool.cond_false]
      generalize he : 20 = e
      cases h2 : Nat.blt x (2 ^ 2 ^ e) with
      | true => rw [Bool.cond_true, lgAux_eq e 0 x hx (blt_lt h2), Nat.zero_add]
      | false => rfl

section
variable {α : Type}

/-- `2^j` steps of `f`. -/
def dbl (f : α → Option α) : Nat → α → Option α
  | 0, s => f s
  | j + 1, s =>
    match dbl f j s with
    | none => none
    | some s' => dbl f j s'

theorem dbl_eq {f : α → Option α} {it : Nat → α → Option α} (h1 : ∀ s t, f s = some t → it 1 s = some t)
    (ha : ∀ m n s t, it m s = some t → it (m + n) s = it n t) :
    ∀ j {s t : α}, dbl f j s = some t → it (2 ^ j) s = some t
  | 0, s, t, h => h1 s t h
  | j + 1, s, t, h => by
    unfold dbl at h
    split at h
    · cases h
    · rename_i s' hs
      rw [Nat.pow_succ, Nat.mul_two, ha _ _ _ _ (dbl_eq h1 ha j hs)]
      exact dbl_eq h1 ha j h

/-- `n` steps of `f`. -/
def iter (f : α → Option α) : Nat → α → Option α
  | 0, s => some s
  | n + 1, s => (f s).bind (iter f n)

theorem iter_one {f : α → Option α} (s t : α) (h : f s = some t) : iter f 1 s = some t := by
  simp only [iter, h, Option.bind]

theorem iter_add {f : α → Option α} : ∀ (m n : Nat) (s t : α), iter f m s = some t → iter f (m + n) s = iter f n t
  | 0, n, s, t, h => by cases h; rw [Nat.zero_add]
  | m + 1, n, s, t, h => by
    rw [show m + 1 + n = m + n + 1 by omega]
    cases hs : f s with
    | none => simp only [iter, hs, Option.bind] at h; cases h
    | some r =>
      simp only [iter, hs, Option.bind] at h ⊢
      exact iter_add m n r t h

/-- If the steps of `f` are steps of a sequence `o`, then so are the runs of `f`. -/
theorem iter_orbit {β : Type} {f : α → Option α} {o : Nat → Option β} {g : α → β}
    (hf : ∀ k s t, o k = some (g s) → f s = some t → o (k + 1) = some (g t)) :
    ∀ n k s t, o k = some (g s) → iter f n s = some t → o (k + n) = some (g t)
  | 0, k, s, t, ho, h => by cases h; exact ho
  | n + 1, k, s, t, ho, h => by
    cases hs : f s with
    | none => simp only [iter, hs, Option.bind] at h; cases h
    | some r =>
      simp only [iter, hs, Option.bind] at h
      rw [show k + (n + 1) = k + 1 + n by omega]
      exact iter_orbit hf n (k + 1) r t (hf k s r ho hs) h

/-- A stage of a long run: `n` steps so far, `2^j` more, `m` together. -/
theorem stage {f : α → Option α} {it : Nat → α → Option α} (h1 : ∀ s t, f s = some t → it 1 s = some t)
    (ha : ∀ m n s t, it m s = some t → it (m + n) s = it n t) {s₀ s t : α} {n j m : Nat} (h : it n s₀ = some s)
    (e : dbl f j s = some t) (hm : (n + 2 ^ j == m) = true) : it m s₀ = some t := by
  rw [← eq_of_beq hm, ha _ _ _ _ h]
  exact dbl_eq h1 ha j e

end

open Lean Elab Term Meta in
/-- `after% o`: the value of `o : Option α` as a literal (`default` for `none`), found by compiled code. -/
elab "after% " o:term : term <= ty => do
  let e ← elabTermEnsuringType (← `(Lean.toExpr (Option.getD (α := $(← exprToSyntax ty)) $o default))) (mkConst ``Expr)
  synthesizeSyntheticMVarsNoPostponing
  unsafe evalExpr Expr (mkConst ``Expr) (← instantiateMVars e)

end TM.KRun
