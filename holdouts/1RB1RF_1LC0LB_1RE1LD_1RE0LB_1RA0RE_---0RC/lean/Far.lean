import Tail

/-!
# The far counter: a trip adds 2 (1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC)

The far end after the collision: the word `1011`, then k block words (`bw`: digit 0 = `0011`, 1 = `0001`,
2 = `0111`, lowest first; `bwl`), then Z zero words `0110` (`zw6`), then blank tape (`farT ds Z`). A trip entering
the `1011` in F adds 1 to the block twice and comes back in C:

* `incr`: the head enters the block in E; a digit 2 becomes `1110` and the head goes on, a 0 or 1 is raised and the
  head turns back in B, restoring each `1110` to `0011`; past the last digit, `zwalk`: E turns each `0110` into
  `1101`, the blank gets one more `0110`, and B restores them (Z + 1);
* **`far_trip`**: `Trip (farT ds Z) (farT (incL (incL ds)) (Z + ovf ds + ovf (incL ds)))`, for every digit list and
  every Z; **`incL_val`**: in numbers, N' + 3^k·(Z' - Z) = N + 2 with N' < 3^k (`val_lt`), the length kept: N + 2
  if it is below 3^k, else N + 2 - 3^k and one more zero word (k = 0: two more).

Kernel only.
-/

namespace H154101

open TM

def bw : Nat → List Bool
  | 0 => [false, false, true, true]
  | 1 => [false, false, false, true]
  | _ => [false, true, true, true]

def bwl : List Nat → Tape → Tape
  | [], R => R
  | d :: ds, R => app (bw d) (bwl ds R)

/-- A zero word of the far end. -/
def zw6 : List Bool := [false, true, true, false]
def W1011 : List Bool := [true, false, true, true]

/-- The far end. -/
def farT (ds : List Nat) (Z : Nat) : Tape := app W1011 (bwl ds (rep Z zw6 blank))

/-- Add 1 to the block (digits lowest first; a digit above 1 counts as 2). -/
def incL : List Nat → List Nat
  | [] => []
  | 0 :: ds => 1 :: ds
  | 1 :: ds => 2 :: ds
  | _ :: ds => 0 :: incL ds

/-- The overflow of `incL`. -/
def ovf : List Nat → Nat
  | [] => 1
  | 0 :: _ => 0
  | 1 :: _ => 0
  | _ :: ds => ovf ds

theorem fe0 (L R : Tape) : steps 5 ⟨L, app (bw 0) R, .E⟩ = some (onL L (app (bw 1) R) .B) := rfl
theorem fe1 (L R : Tape) : steps 5 ⟨L, app (bw 1) R, .E⟩ = some (onL L (app (bw 2) R) .B) := rfl
theorem fe2 (d : Nat) (L R : Tape) :
    steps 6 ⟨L, app (bw (d + 2)) R, .E⟩ = some ⟨app [false, true, true, true] L, R, .E⟩ := rfl
theorem fb2 (L R : Tape) :
    steps 4 (onL (app [false, true, true, true] L) R .B) = some (onL L (app (bw 0) R) .B) := rfl
theorem fez (L R : Tape) : steps 4 ⟨L, app zw6 R, .E⟩ = some ⟨app [true, false, true, true] L, R, .E⟩ := rfl
theorem fbz (L R : Tape) :
    steps 4 (onL (app [true, false, true, true] L) R .B) = some (onL L (app zw6 R) .B) := rfl
theorem blank4 : app [false, false, false, false] blank = blank :=
  funext fun n => by rcases n with _ | _ | _ | _ | n <;> rfl
theorem feb (L : Tape) : steps 5 ⟨L, blank, .E⟩ = some (onL L (app zw6 blank) .B) := by
  have h : steps 5 ⟨L, app [false, false, false, false] blank, .E⟩ = some (onL L (app zw6 blank) .B) := rfl
  rwa [blank4] at h
theorem ff0 (L R : Tape) : steps 4 ⟨L, app W1011 R, .F⟩ = some ⟨app [false, false, true, false] L, R, .E⟩ := rfl
theorem ff1 (L R : Tape) :
    steps 3 (onL (app [false, false, true, false] L) R .B) = some ⟨app [false, true, true, false] L, R, .E⟩ := rfl
theorem ff2 (L R : Tape) :
    steps 4 (onL (app [false, true, true, false] L) R .B) = some (onL L (app W1011 R) .C) := rfl

/-- **The zero words**: E walks to the blank, which gets one more zero word; back in B. -/
theorem zwalk : ∀ (Z : Nat) (L : Tape), Reaches ⟨L, rep Z zw6 blank, .E⟩ (onL L (rep (Z + 1) zw6 blank) .B)
  | 0, L => R_of (feb L) (Reaches.refl _)
  | Z + 1, L => R_of (fez L _) ((zwalk Z _).trans (R_of (fbz _ _) (Reaches.refl _)))

/-- **One increment** of the block, for every digit list and Z. -/
theorem incr : ∀ (ds : List Nat) (Z : Nat) (L : Tape),
    Reaches ⟨L, bwl ds (rep Z zw6 blank), .E⟩ (onL L (bwl (incL ds) (rep (Z + ovf ds) zw6 blank)) .B)
  | [], Z, L => zwalk Z L
  | 0 :: _, _, L => R_of (fe0 L _) (Reaches.refl _)
  | 1 :: _, _, L => R_of (fe1 L _) (Reaches.refl _)
  | (d + 2) :: ds, Z, L => R_of (fe2 d L _) ((incr ds Z _).trans (R_of (fb2 _ _) (Reaches.refl _)))

/-- **The far-end trip**: the block goes up by 2, overflows add zero words. -/
theorem far_trip (ds : List Nat) (Z : Nat) :
    Trip (farT ds Z) (farT (incL (incL ds)) (Z + ovf ds + ovf (incL ds))) := fun L =>
  R_of (ff0 L _) ((incr ds Z _).trans (R_of (ff1 _ _) ((incr (incL ds) (Z + ovf ds) _).trans
    (R_of (ff2 _ _) (Reaches.refl _)))))

/-! ## In numbers -/

def dval : Nat → Nat
  | 0 => 0
  | 1 => 1
  | _ => 2

/-- The block's value, lowest digit first. -/
def val : List Nat → Nat
  | [] => 0
  | d :: ds => dval d + 3 * val ds

theorem incL_length : ∀ ds : List Nat, (incL ds).length = ds.length
  | [] => rfl
  | 0 :: _ => rfl
  | 1 :: _ => rfl
  | (_ + 2) :: ds => by simp only [incL, List.length_cons, incL_length ds]

theorem incL_val : ∀ ds : List Nat, val (incL ds) + 3 ^ ds.length * ovf ds = val ds + 1
  | [] => rfl
  | 0 :: ds => by simp only [incL, ovf, val, dval, Nat.mul_zero]; omega
  | 1 :: ds => by simp only [incL, ovf, val, dval, Nat.mul_zero]; omega
  | (d + 2) :: ds => by
    have ih := incL_val ds
    simp only [incL, ovf, val, dval, List.length_cons]
    rw [Nat.pow_succ, Nat.mul_comm (3 ^ ds.length) 3, Nat.mul_assoc]
    omega

theorem val_lt : ∀ ds : List Nat, val ds < 3 ^ ds.length
  | [] => by decide
  | d :: ds => by
    have ih := val_lt ds
    have hd : dval d ≤ 2 := by unfold dval; split <;> omega
    simp only [val, List.length_cons, Nat.pow_succ]
    omega

/-- **A trip in numbers**: with N = `val ds` and k digits, N' + 3^k·ΔZ = N + 2, N' < 3^k, k kept. -/
theorem far_trip_val (ds : List Nat) :
    val (incL (incL ds)) + 3 ^ ds.length * (ovf ds + ovf (incL ds)) = val ds + 2 ∧
    val (incL (incL ds)) < 3 ^ ds.length ∧ (incL (incL ds)).length = ds.length := by
  have h1 := incL_val ds
  have h2 := incL_val (incL ds)
  rw [incL_length] at h2
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_add]; omega
  · have := val_lt (incL (incL ds)); rwa [incL_length, incL_length] at this
  · rw [incL_length, incL_length]

example : incL (incL [2, 2]) = [1, 0] ∧ ovf [2, 2] + ovf (incL [2, 2]) = 1 := by decide

end H154101
