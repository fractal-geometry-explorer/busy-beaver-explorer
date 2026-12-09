import Machine
import Row

/-!
# A frozen `2 0` halts at every scale: the 3/2 relation in exact form

README.md, "Why the 3/2 map is Collatz-hard".  For every `m`, the sweep-start tape

```
4 D^(2m) 1 D^(3m+2) 1 D 2 D^(4m+2) 2 0 | 1 R          (blocks; D = 1110, R any tape)
```

halts (`family_halts`); the run takes 1090 m² + 2192 m + 1103 steps (computed for m ≤ 40, not used here).  The
gaps are tied by the refreeze map's 3/2 law: the second wall sits at 3/2 of the first one's distance
(`2 (3m+2) = 3 (2m) + 3 + 1`), and the frozen `2 0` at twice the first wall's distance, so that two emissions in a
row fall one cycle after a contact at the `2 0`.  Since `m` is free, no bound on gaps can exclude a halt, and the
condition is an exact linear relation between gaps, which is what a non-halting proof has to rule out along the run.

Proof, phase by phase, on `Row.lean` (every cycle is one `row_rule` with the same 8-step turn `turn8`):

* two walls drift while the runner runs (2m double cycles, `phaseA`);
* the first wall is absorbed (`4 1` → `6` → `2` → `3`) while the runner merges into the `2 0`: `1 0` frozen, emission;
* the new runner crosses the 5-wall (3m cycles, `phaseF`, then `5` → `4` → `1 2`);
* that wall drifts back (3m+1 double cycles, `phaseD`) and is absorbed while the runner fuses with the `1 0`: `0 0`,
  emission;
* the last runner runs to the `0 0` (9m+7 cycles) and F reads `0 0 0 1`.

Kernel only.
-/

namespace H135173

open TM

/-- `a` reaches `b`. -/
def Reach (a b : Config) : Prop := ∃ n, steps n a = some b

theorem reach_refl (a : Config) : Reach a a := ⟨0, rfl⟩

theorem reach_tr {a b c : Config} (h₁ : Reach a b) (h₂ : Reach b c) : Reach a c := by
  obtain ⟨n₁, h₁⟩ := h₁
  obtain ⟨n₂, h₂⟩ := h₂
  exact ⟨n₁ + n₂, steps_seq trans h₁ h₂⟩

/-- The turn at the first runner `110` when a `1` follows (the next block, whatever it is): 8 steps, only these
four cells are read. -/
theorem turn8 (L Y : Tape) :
    steps 8 ⟨L, app [true, true, false, true] Y, .F⟩ = some ⟨L, cons false (app [true, true, false] Y), .D⟩ := rfl

/-! ## One cycle in each of the forms used -/

/-- The runner (followed by a `1`) with any active row. -/
theorem cyc (W : List (Nat × Bool)) (c : Nat) (Y : Tape) (hW : okW 0 W) :
    Reach ⟨G0, rowT W (rep c Dw (app [true, true, false, true] Y)), .F⟩
      ⟨G0, rowT (stepW 0 W) (rep (carry 0 W + c + 1) Dw Y), .F⟩ := by
  have h := row_rule W c hW (fun L => turn8 L Y)
  have e : cons true (app [true, true, false] Y) = app Dw Y := rfl
  rw [e, rep_app_comm] at h
  exact ⟨_, h⟩

/-- A 1-wall touching the gadget is absorbed (`4 1` → `6`). -/
theorem cyc_absorb (W : List (Nat × Bool)) (c : Nat) (Y : Tape) (hW : okW 0 W) :
    Reach ⟨G0, rowT ((0, false) :: W) (rep c Dw (app [true, true, false, true] Y)), .F⟩
      ⟨G0, app (wc true) (rowT (stepW 0 W) (rep (carry 0 W + c + 1) Dw Y)), .F⟩ := by
  have h := row_absorb W c hW (fun L => turn8 L Y)
  have e : cons true (app [true, true, false] Y) = app Dw Y := rfl
  rw [e, rep_app_comm] at h
  exact ⟨_, h⟩

/-- Gadget `6` → `2`. -/
theorem cyc_g6 (W : List (Nat × Bool)) (c : Nat) (Y : Tape) (hW : okW 1 W) :
    Reach ⟨G0, app (wc true) (rowT W (rep c Dw (app [true, true, false, true] Y))), .F⟩
      ⟨G0, app [true, false] (rowT (stepW 1 W) (rep (carry 1 W + c + 1) Dw Y)), .F⟩ := by
  have h := row_gadget_6 W c hW (fun L => turn8 L Y)
  have e : cons true (app [true, true, false] Y) = app Dw Y := rfl
  rw [e, rep_app_comm] at h
  exact ⟨_, h⟩

/-- Gadget `2` → `3` (the tape grows by one cell on the left). -/
theorem cyc_g2 (W : List (Nat × Bool)) (c : Nat) (Y : Tape) (hW : okW 0 W) :
    Reach ⟨G0, app (wc false) (rowT W (rep c Dw (app [true, true, false, true] Y))), .F⟩
      ⟨G0, app [true, true, false] (rowT (stepW 0 W) (rep (carry 0 W + c + 1) Dw Y)), .F⟩ := by
  have h := row_gadget_2 W c hW (fun L => turn8 L Y)
  have e : cons true (app [true, true, false] Y) = app Dw Y := rfl
  rw [e, rep_app_comm] at h
  exact ⟨_, h⟩

/-- Gadget `3` emits a runner. -/
theorem cyc_emit (Z : Tape) :
    Reach ⟨G0, app [true, true, false] (app Dw Z), .F⟩ ⟨G0, app Dw (app [true, true, false] Z), .F⟩ :=
  ⟨_, gadget_emit_any Z⟩

/-! ## The three uniform phases -/

/-- Two 1-walls, the runner, `n` background blocks, then `Z`. -/
def cfgA (a b c n : Nat) (Z : Tape) : Config :=
  ⟨G0, rowT [(a, false), (b + 1, false)] (rep (c + 1) Dw (app [true, true, false] (rep n Dw Z))), .F⟩

theorem stepA (a b c n : Nat) (Z : Tape) : Reach (cfgA (a + 1) b c (n + 2) Z) (cfgA a b (c + 3) n Z) := by
  have h1 := cyc [(a + 1, false), (b + 1, false)] (c + 1) (app [true, true, false] (rep (n + 1) Dw Z))
    ⟨by omega, by omega, trivial⟩
  have e1 : stepW 0 [(a + 1, false), (b + 1, false)] = [(a, true), (b, true)] := by simp [stepW]
  have e2 : carry 0 [(a + 1, false), (b + 1, false)] = 0 := rfl
  rw [e1, e2] at h1
  have h2 := cyc [(a, true), (b, true)] (0 + (c + 1) + 1) (app [true, true, false] (rep n Dw Z)) trivial
  have e3 : stepW 0 [(a, true), (b, true)] = [(a, false), (b + 1, false)] := by simp [stepW]
  have e4 : carry 0 [(a, true), (b, true)] = 1 := rfl
  rw [e3, e4] at h2
  have e5 : 1 + (0 + (c + 1) + 1) + 1 = c + 3 + 1 := by omega
  rw [e5] at h2
  exact reach_tr h1 h2

theorem phaseA (a b n : Nat) (Z : Tape) : ∀ k c : Nat, Reach (cfgA (a + k) b c (n + 2 * k) Z) (cfgA a b (c + 3 * k) n Z) := by
  intro k
  induction k with
  | zero => intro c; exact reach_refl _
  | succ k ih =>
    intro c
    have e1 : a + (k + 1) = (a + k) + 1 := by omega
    have e2 : n + 2 * (k + 1) = (n + 2 * k) + 2 := by omega
    have e3 : c + 3 * (k + 1) = (c + 3) + 3 * k := by omega
    rw [e1, e2, e3]
    exact reach_tr (stepA (a + k) b c (n + 2 * k) Z) (ih (c + 3))

/-- One 1-wall, the runner, `n` background blocks, then `Z`. -/
def cfgD (a c n : Nat) (Z : Tape) : Config :=
  ⟨G0, rowT [(a, false)] (rep (c + 1) Dw (app [true, true, false] (rep n Dw Z))), .F⟩

theorem stepD (a c n : Nat) (Z : Tape) : Reach (cfgD (a + 1) c (n + 2) Z) (cfgD a (c + 3) n Z) := by
  have h1 := cyc [(a + 1, false)] (c + 1) (app [true, true, false] (rep (n + 1) Dw Z)) ⟨by omega, trivial⟩
  have e1 : stepW 0 [(a + 1, false)] = [(a, true)] := by simp [stepW]
  have e2 : carry 0 [(a + 1, false)] = 0 := rfl
  rw [e1, e2] at h1
  have h2 := cyc [(a, true)] (0 + (c + 1) + 1) (app [true, true, false] (rep n Dw Z)) trivial
  have e3 : stepW 0 [(a, true)] = [(a, false)] := by simp [stepW]
  have e4 : carry 0 [(a, true)] = 1 := rfl
  rw [e3, e4] at h2
  have e5 : 1 + (0 + (c + 1) + 1) + 1 = c + 3 + 1 := by omega
  rw [e5] at h2
  exact reach_tr h1 h2

theorem phaseD (a n : Nat) (Z : Tape) : ∀ k c : Nat, Reach (cfgD (a + k) c (n + 2 * k) Z) (cfgD a (c + 3 * k) n Z) := by
  intro k
  induction k with
  | zero => intro c; exact reach_refl _
  | succ k ih =>
    intro c
    have e1 : a + (k + 1) = (a + k) + 1 := by omega
    have e2 : n + 2 * (k + 1) = (n + 2 * k) + 2 := by omega
    have e3 : c + 3 * (k + 1) = (c + 3) + 3 * k := by omega
    rw [e1, e2, e3]
    exact reach_tr (stepD (a + k) c (n + 2 * k) Z) (ih (c + 3))

/-- The runner alone: `4 D^c 2 D^n Z`. -/
def cfgF (c n : Nat) (Z : Tape) : Config :=
  ⟨G0, rep (c + 1) Dw (app [true, true, false] (rep n Dw Z)), .F⟩

theorem stepF (c n : Nat) (Z : Tape) : Reach (cfgF c (n + 1) Z) (cfgF (c + 1) n Z) := by
  have h := cyc [] (c + 1) (app [true, true, false] (rep n Dw Z)) trivial
  have e : carry 0 [] + (c + 1) + 1 = c + 1 + 1 := by simp [carry]
  rw [e] at h
  exact h

theorem phaseF (n : Nat) (Z : Tape) : ∀ k c : Nat, Reach (cfgF c (n + k) Z) (cfgF (c + k) n Z) := by
  intro k
  induction k with
  | zero => intro c; exact reach_refl _
  | succ k ih =>
    intro c
    have e1 : n + (k + 1) = (n + k) + 1 := by omega
    have e2 : c + (k + 1) = (c + 1) + k := by omega
    rw [e1, e2]
    exact reach_tr (stepF c (n + k) Z) (ih (c + 1))

/-- F reads `0 0 0 1` after the last runner: B reads a 1. -/
theorem fin7 (L R : Tape) :
    steps 7 ⟨L, app [true, true, false, false, false] (cons true R), .F⟩
      = some ⟨app [true, false, true, true, false] L, cons true R, .B⟩ := rfl

/-! ## The transitions, for any gaps -/

section
variable (R : Tape)

/-- `2 0 | 1 R`: a frozen runner touching a runner fused with a 1-wall. -/
abbrev Z0 : Tape := app [true, true, false, false] (cons true R)
/-- `1 0 | 1 R` (the cells left when the `2` of `2 0` has merged): a 1-wall and a fused runner. -/
abbrev Y0 : Tape := app [true, false, false] (cons true R)

/-- The first wall is absorbed while the runner comes to touch the `2 0`. -/
theorem tA (b c : Nat) : Reach (cfgA 0 b c 2 (Z0 R))
    ⟨G0, app (wc true) (rowT [(b, true)] (rep (c + 2) Dw (app [true, true, false] (rep 1 Dw (Z0 R))))), .F⟩ := by
  have h := cyc_absorb [(b + 1, false)] (c + 1) (app [true, true, false] (rep 1 Dw (Z0 R))) ⟨by omega, trivial⟩
  have e1 : stepW 0 [(b + 1, false)] = [(b, true)] := by simp [stepW]
  have e2 : carry 0 [(b + 1, false)] + (c + 1) + 1 = c + 2 := by simp [carry]
  rw [e1, e2] at h
  exact h

/-- Gadget `6` → `2`; the runner touches the resting runner (`2 2 0`). -/
theorem tB (b c : Nat) :
    Reach ⟨G0, app (wc true) (rowT [(b, true)] (rep (c + 2) Dw (app [true, true, false] (rep 1 Dw (Z0 R))))), .F⟩
      ⟨G0, app (wc false) (rowT [(b + 1, false)] (rep (c + 4) Dw (app [true, true, false] (Z0 R)))), .F⟩ := by
  have h := cyc_g6 [(b, true)] (c + 2) (app [true, true, false] (Z0 R)) trivial
  have e1 : stepW 1 [(b, true)] = [(b + 1, false)] := by simp [stepW]
  have e2 : carry 1 [(b, true)] + (c + 2) + 1 = c + 4 := by simp [carry]; omega
  rw [e1, e2] at h
  exact h

/-- Gadget `2` → `3`; the two runners merge into a 1-wall: `1 0`. -/
theorem tC (b c : Nat) :
    Reach ⟨G0, app (wc false) (rowT [(b + 1, false)] (rep (c + 4) Dw (app [true, true, false] (Z0 R)))), .F⟩
      ⟨G0, app [true, true, false] (rowT [(b, true)] (rep (c + 5) Dw (Y0 R))), .F⟩ := by
  have h := cyc_g2 [(b + 1, false)] (c + 4) (Y0 R) ⟨by omega, trivial⟩
  have e1 : stepW 0 [(b + 1, false)] = [(b, true)] := by simp [stepW]
  have e2 : carry 0 [(b + 1, false)] + (c + 4) + 1 = c + 5 := by simp [carry]
  rw [e1, e2] at h
  exact h

/-- Emission; the new runner runs to the 5-wall, hits it and leaves it (the wall is active again). -/
theorem tD (b c : Nat) :
    Reach ⟨G0, app [true, true, false] (rowT [(b, true)] (rep (c + 5) Dw (Y0 R))), .F⟩ (cfgD (b + 1) 0 (c + 4) (Y0 R)) := by
  have h1 := cyc_emit (rep b Dw (app (wc true) (rep (c + 5) Dw (Y0 R))))
  have h2 := phaseF 0 (app (wc true) (rep (c + 5) Dw (Y0 R))) b 0
  simp only [Nat.zero_add] at h2
  have h3 := cyc [] (b + 1) (app [true, true, true, true, false] (rep (c + 5) Dw (Y0 R))) trivial
  have e3 : carry 0 [] + (b + 1) + 1 = b + 2 := by simp [carry]
  rw [e3] at h3
  have h4 := row_runner_leaves_5 [] (b + 2) (rep (c + 3) Dw (Y0 R)) trivial
  have e4 : carry 0 [] + (b + 2) = b + 2 := by simp [carry]
  rw [e4] at h4
  exact reach_tr h1 (reach_tr h2 (reach_tr h3 ⟨_, h4⟩))

/-- The wall is absorbed while the runner reaches the `1 0` and fuses with its wall: `0 0`, then emission. -/
theorem tE (d : Nat) : Reach (cfgD 0 d 2 (Y0 R)) (cfgF 0 (d + 4) (app [false, false] (cons true R))) := by
  have h1 := cyc_absorb [] (d + 1) (app [true, true, false] (rep 1 Dw (Y0 R))) trivial
  have e1 : carry 0 [] + (d + 1) + 1 = d + 2 := by simp [carry]
  rw [e1] at h1
  have h2 := cyc_g6 [] (d + 2) (app [true, true, false] (Y0 R)) trivial
  have e2 : carry 1 [] + (d + 2) + 1 = d + 4 := by simp [carry]; omega
  rw [e2] at h2
  have h3 := cyc_g2 [] (d + 4) (app [false, false] (cons true R)) trivial
  have e3 : carry 0 [] + (d + 4) + 1 = d + 5 := by simp [carry]
  rw [e3] at h3
  have h4 := cyc_emit (rep (d + 4) Dw (app [false, false] (cons true R)))
  exact reach_tr h1 (reach_tr h2 (reach_tr h3 h4))

/-- The last runner runs to the `0 0` and F reads `0 0 0 1`. -/
theorem tF (d : Nat) : TM.Halts trans (cfgF 0 d (app [false, false] (cons true R))) := by
  have h := phaseF 0 (app [false, false] (cons true R)) d 0
  simp only [Nat.zero_add] at h
  obtain ⟨n, hn⟩ := h
  have hX := cross_r trans (u := []) r_D (d + 1) G0 (app [true, true, false, false, false] (cons true R))
  simp only [app_nil] at hX
  exact ⟨n + _, _, steps_seq trans hn (steps_seq trans hX (fin7 _ R)), rfl⟩

/-- **The family, for any gaps in the 3/2 relation** `3k = 2b`: `4 D^k 1 D^(b+2) 1 D 2 D^(2k+2) 2 0 | 1 R` halts. -/
theorem relation_halts (k b : Nat) (hkb : 3 * k = 2 * b) : TM.Halts trans (cfgA k b 0 (2 + 2 * k) (Z0 R)) := by
  have hA := phaseA 0 b 2 (Z0 R) k 0
  simp only [Nat.zero_add] at hA
  have hD := phaseD 0 2 (Y0 R) (b + 1) 0
  have e : 2 + 2 * (b + 1) = 3 * k + 4 := by omega
  rw [Nat.zero_add, Nat.zero_add, e] at hD
  obtain ⟨n, hn⟩ := reach_tr hA (reach_tr (tA R b (3 * k)) (reach_tr (tB R b (3 * k)) (reach_tr (tC R b (3 * k))
    (reach_tr (tD R b (3 * k)) (reach_tr hD (tE R (3 * (b + 1))))))))
  obtain ⟨n', c', h', hs⟩ := tF R (3 * (b + 1) + 4)
  exact ⟨n + n', c', steps_seq trans hn h', hs⟩

end

/-! ## The family -/

/-- `4 D^(2m) 1 D^(3m+2) 1 D 2 D^(4m+2) 2 0 | 1 R` at a sweep start. -/
def famStart (m : Nat) (R : Tape) : Config :=
  ⟨G0, rowT [(2 * m, false), (3 * m + 1, false)]
    (rep 1 Dw (app [true, true, false] (rep (4 * m + 2) Dw (app [true, true, false, false] (cons true R))))), .F⟩

/-- **For every m the tape `4 D^(2m) 1 D^(3m+2) 1 D 2 D^(4m+2) 2 0 | 1 R` halts.** -/
theorem family_halts (m : Nat) (R : Tape) : TM.Halts trans (famStart m R) := by
  have h := relation_halts R (2 * m) (3 * m) (by omega)
  have e2 : 2 + 2 * (2 * m) = 4 * m + 2 := by omega
  rw [e2] at h
  exact h

end H135173
