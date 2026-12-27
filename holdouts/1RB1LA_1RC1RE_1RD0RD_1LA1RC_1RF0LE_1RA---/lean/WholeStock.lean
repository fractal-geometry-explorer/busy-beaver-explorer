import EndOfStock
import Checkpoint

/-!
# The whole life of a stock: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  `whole_stock` joins the rounds of Deep.lean to the end of a stock (EndOfStock.lean): from a checkpoint with a stock
of 11 r + 9 words to the checkpoint where the next stock starts.  `next_stock_of` says this for the run from blank tape.
-/

namespace H60438
open TM TM.MR

/-! ## The whole life of a stock -/

def markK (k : Nat) : Mark := ⟨MK k 0, MK k 1, MK k 2, MK k 3⟩

theorem markK_ok (k : Nat) (hk : k < 9) : (markK k).ok = true := by
  have h : (List.range 9).all (fun k => (markK k).ok) = true := by decide +kernel
  exact List.all_eq_true.mp h k (List.mem_range.mpr hk)

theorem rowT_row : ∀ (l : List (Nat × Nat)), Kinds l → Row l.length (rowT l)
  | [], _ => .nil
  | (k, n) :: l, h => .lev (markK k) (markK_ok k (h (k, n) List.mem_cons_self)) n
      (rowT_row l (fun p hp => h p (List.mem_cons_of_mem _ hp)))

/-- **A stock from a checkpoint to its end and on to the next stock.**  With the levels l, one more level, and 11 r + 9 words, over a
counter that takes r packets and then gives a block: 2 r + 3 new levels, at least 4^(levels + 2 r + 1) steps, and a new stock of m words. -/
theorem whole_stock (l : List (Nat × Nat × Nat)) (hl : ∀ p ∈ l, p.1 < 9 ∧ p.2.1 < 4) (n r m : Nat) (as : List Nat) (b : Nat)
    (c c1 c2 : List It) (e : List Bool) (h1 : itN r c = some c1) (h2 : endN m as b c1 = some (e, c2)) (L : Tape) :
    ∃ s f, 4 ^ (l.length + 2 * r + 1) ≤ s ∧ Row (l.length + 1 + 2 * r + 3) f ∧
      steps s (ckpt (rowD l (Lv 0 3 (n + 1) (app (BL 17) (stk (11 * r + 9) (encN c L)))))) =
        some (ckpt (f (app (BL 0) (rep m wL (app e (encN c2 L)))))) := by
  have h0 : W (Lv 0 3 (n + 1) (app (BL 17) (stk (11 * r + 9) (encN c L)))) (Lv 0 0 (n + 2) (app (BL 0) (stk (11 * r + 9) (encN c L)))) :=
    ⟨_, rfl, fun R => zmove_step 17 (11 * r + 5) 0 n _ rfl (encN c L) R⟩
  obtain ⟨t0, l0, k0, e0, a1⟩ := row_from h0 l hl
  obtain ⟨t1, l1, n1, k1, e1, a2⟩ := rounds r (n + 1) (itN_trips r c c1 h1 L)
  obtain ⟨t2, f2, g2, k2, a3⟩ := stock_end_counter h2 L
  have k5 : Row (l1.length + 1) (fun X => rowT l1 (Lv 0 0 (n1 + 1) X)) := (rowT_row l1 k1).comp (.lev (markK 0) (markK_ok 0 (by omega)) n1 .nil)
  obtain ⟨f3, k3, a4⟩ := k5.trips a3
  obtain ⟨f4, k4, a5⟩ := (rowT_row l0 k0).trips (Trips.add a2 a4)
  obtain ⟨s, hs, a6⟩ := Trips.steps (Trips.add a1 a5)
  clear a1 a2 a3 a4 a5 h0 h1 h2
  have p1 := Nat.mul_le_mul_left (4 ^ (l1.length + 1)) g2
  rw [Nat.mul_one] at p1
  have p2 := Nat.mul_le_mul_left (4 ^ l0.length) (Nat.le_add_left (4 ^ (l1.length + 1) * t2) t1)
  refine ⟨s, fun X => f4 (f3 (f2 X)), ?_, ?_, a6⟩
  · have p3 : 4 ^ (l.length + 2 * r + 1) = 4 ^ l0.length * 4 ^ (l1.length + 1) := by rw [← Nat.pow_add, e0, e1]; rfl
    have p4 := Nat.mul_le_mul_left (4 ^ l0.length) p1
    omega
  · have := k4.comp (k3.comp k2)
    rw [e0, e1] at this
    exact (show l.length + (2 * r + 1 + 3) = l.length + 1 + 2 * r + 3 by omega) ▸ this

/-! ## From blank tape -/

/-- **The next stock, from blank tape.**  The checkpoint of `reach`, then the whole life of its stock. -/
theorem next_stock_of (fuel : Nat) (l : List (Nat × Nat × Nat)) (n r m : Nat) (as : List Nat) (b : Nat) (c : List It)
    (e : List Bool) (c2 : List It) (h : reach fuel l n r c = true) (h2 : (itN r c).bind (endN m as b) = some (e, c2)) :
    ∃ s f L, 4 ^ (l.length + 2 * r + 1) ≤ s ∧ Row (l.length + 1 + 2 * r + 3) f ∧
      steps s init = some (ckpt (f (app (BL 0) (rep m wL (app e (encN c2 L)))))) := by
  unfold reach at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hl, -⟩, h⟩ := h
  obtain ⟨c1, ho, h2⟩ := Option.bind_eq_some_iff.mp h2
  split at h
  · rename_i L e
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨s1, h1⟩ := frun_reach _ _ _ _ _ _ _ e
    have h3 : dn L = mD (model l n (11 * r + 9) c) (app p.1 (dn p.2)) := eat_sound _ _ _ _ _ _ _ _ hp
    obtain ⟨s2, f, hs, hf, h4⟩ := whole_stock l (fun p hp => of_decide_eq_true (hl p hp)) n r m as b c c1 c2 _ ho h2 (app p.1 (dn p.2))
    refine ⟨s1 + s2, f, app p.1 (dn p.2), Nat.le_trans hs (Nat.le_add_left _ _), hf, steps_seq trans h1 ?_⟩
    show steps s2 ⟨dn L, blank, .D⟩ = _
    rw [h3, mD_model]; exact h4
  · cases h

end H60438

#print axioms H60438.whole_stock
#print axioms H60438.conv_count
#print axioms H60438.next_stock_of
