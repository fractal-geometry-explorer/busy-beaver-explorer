import Local

/-!
# The dangerous shape: `0000 101 00000`

`Law.lean` gives a rule that the row keeps as long as no defects touch.  This file shows how touching defects get round it.  Let the head come
from the right to a `00000` that stands 3 cells (mod 4) to the right of a `0000`, as the rule wants it.  It turns back there and leaves `000`.  If
it then turns at the next `11`, and this makes a pair `00 1 00`, **three of the four heads of a halt follow at once** (`three_of_four`),
for gaps of any length and whatever stands further left and behind the pair:

* the first one turned at the `000`, which vanishes,
* the second at the `0000`, which becomes `00`,
* the third at this `00`, which becomes `11`.

Only the fourth head has to come from further left.  If the next defect there is a `00`, 1 cell mod 4 from the `0000`, it does, and
the machine halts (`halts_from_shape`, for each of the nine in `nine_halt_from_shape`).  This row keeps the rule of `Law.lean`.
-/

namespace Core

open TM Ground Nine

/-- The head has come to the `00000` from the right: `i`, `j` make the gaps longer, `g` is the ground left of the `0000`, `h` that behind the pair. -/
def shape (i j g h : Nat) (A B : List (Nat × Nat)) : Gas :=
  ⟨false, false, false, 0, (3, 3 + 4 * i) :: (2, g + 1) :: A, 1 + 4 * j, (0, 2) :: (0, h + 1) :: B⟩

/-- The same row when the third head has turned: `000` is left of the pair, and the head goes left. -/
def third (i j g h : Nat) (A B : List (Nat × Nat)) : Gas :=
  ⟨false, false, true, 14 + 4 * (i + j), (0, g) :: A, 1, (1, h + 1) :: B⟩

def shape1 (b : Nat) (L : List (Nat × Gap)) : Sym :=
  ⟨false, false, false, ⟨0, []⟩, (3, ⟨3, [0]⟩) :: L, ⟨1, [1]⟩, [(0, ⟨2, []⟩), (0, ⟨b + 1, [3]⟩)]⟩
/-- The pair is made, and the head has come back to the `000`. -/
def shape2 (b : Nat) (L : List (Nat × Gap)) : Sym :=
  ⟨false, false, false, ⟨0, []⟩, (1, ⟨3, [0]⟩) :: L, ⟨4, [1]⟩, [(0, ⟨1, []⟩), (0, ⟨b + 1, [3]⟩)]⟩
/-- The `000` has vanished. -/
def shape3 (b : Nat) (L : List (Nat × Gap)) : Sym :=
  ⟨true, false, false, ⟨6, [0]⟩, L, ⟨4, [1]⟩, [(0, ⟨1, []⟩), (0, ⟨b + 1, [3]⟩)]⟩
def shape4 (a b : Nat) (L : List (Nat × Gap)) : Sym :=
  ⟨false, false, true, ⟨14, [0, 1]⟩, (0, ⟨a, [2]⟩) :: L, ⟨1, []⟩, (1, ⟨b + 1, [3]⟩) :: []⟩

theorem goes1 (b : Nat) (L : List (Nat × Gap)) : syms 8 (shape1 b L) = some (shape2 b L) := rfl

theorem goes3 (a b : Nat) (L : List (Nat × Gap)) : syms 56 (shape3 b ((2, ⟨a + 1, [2]⟩) :: L)) = some (shape4 a b L) := rfl

theorem goes2 (ρ : Nat → Nat) (A B : List (Nat × Nat)) (b : Nat) (L : List (Nat × Gap)) :
    run 3 ((shape2 b L).gas ρ A B).cfg = some ((shape3 b L).gas ρ A B).cfg := by
  have h := back_000 (((⟨4, [1]⟩ : Gap)).val ρ) (((⟨3, [0]⟩ : Gap)).val ρ) (vals ρ A L) (vals ρ B [(0, ⟨1, []⟩), (0, ⟨b + 1, [3]⟩)])
  have e : (⟨3, [0]⟩ : Gap).val ρ + 3 = (⟨6, [0]⟩ : Gap).val ρ := by simp only [Gap.val, total]; omega
  rw [e] at h
  exact h

theorem goes (ρ : Nat → Nat) (A B : List (Nat × Nat)) (a b : Nat) (L : List (Nat × Gap)) :
    ∃ k, run k ((shape1 b ((2, ⟨a + 1, [2]⟩) :: L)).gas ρ A B).cfg = some ((shape4 a b L).gas ρ A B).cfg := by
  obtain ⟨k, hk⟩ := syms_sound ρ A B 8 (goes1 b ((2, ⟨a + 1, [2]⟩) :: L))
  obtain ⟨l, hl⟩ := syms_sound ρ A B 56 (goes3 a b L)
  exact ⟨k + 3 + l, run_seq (run_seq hk (goes2 ρ A B b _)) hl⟩

/-- **Three of the four heads come by themselves.** -/
theorem three_of_four (i j g h : Nat) (A B : List (Nat × Nat)) :
    ∃ k, run k (shape i j g h A B).cfg = some (third i j g h A B).cfg := by
  let ρ : Nat → Nat := fun n => match n with
    | 0 => i | 1 => j | _ => 0
  obtain ⟨k, hk⟩ := goes ρ A B g h []
  have e1 : (shape1 h [(2, ⟨g + 1, [2]⟩)]).gas ρ A B = shape i j g h A B := by
    simp only [Sym.gas, shape1, shape, vals, Gap.val, total, ρ, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
  have e2 : (shape4 g h []).gas ρ A B = third i j g h A B := by
    simp only [Sym.gas, shape4, third, vals, Gap.val, total, ρ, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
    rw [show 14 + 4 * (j + i) = 14 + 4 * (i + j) by omega]
  rw [e1, e2] at hk
  exact ⟨k, hk⟩

/-- **After that, the next head that comes to the pair in the turning phase is the last.** -/
theorem fourth_stops (m h : Nat) (ls B : List (Nat × Nat)) : Hits (Gas.mk true false false m ls 0 ((1, h + 1) :: B)).cfg := by
  obtain ⟨z, h1, h2, h3⟩ := twin4 m h ls B
  exact ⟨1, z, h1, h2, h3⟩

/-! ## A row that keeps the rule and halts -/

/-- When the fourth head comes. -/
def shape5 (b : Nat) : Sym :=
  ⟨true, false, false, ⟨16, [0, 1]⟩, [(0, ⟨4, [2]⟩), (0, ⟨0, [4]⟩)], ⟨0, []⟩, [(1, ⟨b + 1, [3]⟩)]⟩

theorem goes4 (b : Nat) : syms 43 (shape4 4 b [(0, ⟨1, [4]⟩)]) = some (shape5 b) := rfl

/-- **With a `00` left of the `0000`, 1 cell mod 4 away, the core halts**, whatever stands further left. -/
theorem shape_hits (i j k l h : Nat) (A B : List (Nat × Nat)) : Hits (shape i j (4 + 4 * k) h ((0, 1 + 4 * l) :: A) B).cfg := by
  let ρ : Nat → Nat := fun n => match n with
    | 0 => i | 1 => j | 2 => k | 3 => 0 | _ => l
  obtain ⟨n, hn⟩ := goes ρ A B 4 h [(0, ⟨1, [4]⟩)]
  obtain ⟨m, hm⟩ := syms_sound ρ A B 43 (goes4 h)
  have e1 : (shape1 h [(2, ⟨4 + 1, [2]⟩), (0, ⟨1, [4]⟩)]).gas ρ A B = shape i j (4 + 4 * k) h ((0, 1 + 4 * l) :: A) B := by
    simp only [Sym.gas, shape1, shape, vals, Gap.val, total, ρ, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
    rw [show 4 + 1 + 4 * k = 4 + 4 * k + 1 by omega]
  have e2 : (shape5 h).gas ρ A B = Gas.mk true false false (16 + 4 * (j + i)) ((0, 4 + 4 * k) :: (0, 4 * l) :: A) 0 ((1, h + 1) :: B) := by
    simp only [Sym.gas, shape5, vals, Gap.val, total, ρ, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
  rw [e1] at hn
  rw [e2] at hm
  obtain ⟨n2, z, h1, h2, h3⟩ := fourth_stops (16 + 4 * (j + i)) h ((0, 4 + 4 * k) :: (0, 4 * l) :: A) B
  exact ⟨n + m + n2, z, run_seq (run_seq hn hm) h1, h2, h3⟩

/-- **Every machine with the core halts from there.** -/
theorem halts_from_shape {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {e : Role → Q} {f2 : Q}
    (H : IsCore δ e f2) (i j k l h : Nat) (A B : List (Nat × Nat)) :
    let x := (shape i j (4 + 4 * k) h ((0, 1 + 4 * l) :: A) B).cfg
    Halts δ ⟨x.l, x.r, e .f⟩ :=
  halts_of_hits δ H ⟨rfl, rfl, Or.inl rfl⟩ (shape_hits i j k l h A B)

/-! ## The nine machines (`mir`: left and right exchanged) -/

theorem nine_halt_from_shape (i j k l h : Nat) (A B : List (Nat × Nat)) :
    let x := (shape i j (4 + 4 * k) h ((0, 1 + 4 * l) :: A) B).cfg
    Halts H5380 ⟨x.l, x.r, .D⟩ ∧
    Halts (mir H144929) ⟨x.l, x.r, .B⟩ ∧
    Halts H78071 ⟨x.l, x.r, .C⟩ ∧
    Halts (mir H25733) ⟨x.l, x.r, .A⟩ ∧
    Halts H173888 ⟨x.l, x.r, .E⟩ ∧
    Halts H129932 ⟨x.l, x.r, .F⟩ ∧
    Halts H51276 ⟨x.l, x.r, .F⟩ ∧
    Halts H111043 ⟨x.l, x.r, .E⟩ ∧
    Halts H28668 ⟨x.l, x.r, .E⟩ :=
  ⟨halts_from_shape H5380_core i j k l h A B,
   halts_from_shape H144929_core i j k l h A B,
   halts_from_shape H78071_core i j k l h A B,
   halts_from_shape H25733_core i j k l h A B,
   halts_from_shape H173888_core i j k l h A B,
   halts_from_shape H129932_core i j k l h A B,
   halts_from_shape H51276_core i j k l h A B,
   halts_from_shape H111043_core i j k l h A B,
   halts_from_shape H28668_core i j k l h A B⟩

#print axioms nine_halt_from_shape
#print axioms three_of_four

end Core
