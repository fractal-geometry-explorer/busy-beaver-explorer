import Chain
import Checkpoint
import Collapses

/-!
# The collapse at the left edge is survived: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  The run through all stocks (WholeRun.lean) ends at a row of 2,386,495 digits right at the left edge.  A packet that finds every digit at 3
passes the whole row (`RowS.arrive`).  It uses up the last cells and goes left of all cells visited so far, three times within 16 steps.
Three is odd, so every zero of the old row that was at an odd height, with a zero right of it, is at an even height now, and
the machine cannot halt before the head goes left of the new edge (`survive`).

`Dn X r q X' r' q'`: the head enters X from the right, in state q with r behind it, and comes to X' in state q' with r' behind it, without having
read a cell of X'.  This is kept as `Above` (Parity.lean), so that heights can be compared.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 20000

/-! ## Runs that stay above a height -/

theorem above_trans {m1 m2 m3 : Nat} {a b c : Config} (h1 : Above m1 a m2 b) (h2 : Above m2 b m3 c) : Above m1 a m3 c := by
  induction h2 with
  | refl => exact h1
  | right _ ht ih => exact .right (ih h1) ht
  | left _ ht ih => exact .left (ih h1) ht

theorem above_steps {m m' : Nat} {c c' : Config} (h : Above m c m' c') : ∃ s, steps s c = some c' := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | right _ ht ih => obtain ⟨s, h⟩ := ih; exact ⟨s + 1, steps_seq trans h (by simp [TM.steps, TM.step, ht])⟩
  | left _ ht ih => obtain ⟨s, h⟩ := ih; exact ⟨s + 1, steps_seq trans h (by simp [TM.steps, TM.step, ht])⟩

/-- The cells below height 0 stay as they are. -/
theorem above_low {m m' : Nat} {c c' : Config} (h : Above m c m' c') : ∀ i, c.l (m + i) = c'.l (m' + i) := by
  induction h with
  | refl => exact fun _ => rfl
  | right _ _ ih => intro i; rw [ih i, Nat.succ_add]; rfl
  | left _ _ ih => intro i; rw [ih i, Nat.succ_add]; rfl

/-- A window run that leaves on the left stays above the first cell outside until its last step. -/
theorem lrun_above : ∀ (fuel acc : Nat) (l r : List Bool) (q : St) {n : Nat} {r' : List Bool} {q' : St},
    lrun trans fuel acc l r q = some (.exL n r' q') → ∀ (h : Nat) (L R : Tape),
    Above (h + l.length + 1) ⟨app l L, app r R, q⟩ h (lcfg L (app r' R) q')
  | _, acc, l, [], q, _, _, _, e => by simp [lrun] at e
  | 0, acc, l, a :: r, q, _, _, _, e => by simp [lrun] at e
  | fuel + 1, acc, l, a :: r, q, n, r', q', e => by
    intro h L R
    simp only [lrun] at e
    cases ht : trans q a with
    | none => rw [ht] at e; simp at e
    | some t =>
      obtain ⟨w, d, s⟩ := t
      rw [ht] at e
      cases d with
      | R =>
        have ih := lrun_above fuel (acc + 1) (w :: l) r s e h L R
        exact above_trans (.right (.refl _ ⟨app l L, app (a :: r) R, q⟩) ht) ih
      | L =>
        cases l with
        | nil =>
          simp only [Option.some.injEq, LR.exL.injEq] at e
          obtain ⟨-, rfl, rfl⟩ := e
          exact .left (.refl _ ⟨L, app (a :: r) R, q⟩) ht
        | cons b l =>
          have ih := lrun_above fuel (acc + 1) l (b :: w :: r) s e h L R
          exact above_trans (.left (.refl _ ⟨app (b :: l) L, app (a :: r) R, q⟩) ht) ih

def Dn (X : Tape) (r : List Bool) (q : St) (X' : Tape) (r' : List Bool) (q' : St) : Prop :=
  ∃ N, ∀ R, ∃ R', ∀ h, Above (h + N) (lcfg X (app r R) q) h (lcfg X' (app r' R') q')

theorem Dn.comp {X Y Z : Tape} {r s t : List Bool} {p q u : St} (h1 : Dn X r p Y s q) (h2 : Dn Y s q Z t u) : Dn X r p Z t u := by
  obtain ⟨N1, h1⟩ := h1
  obtain ⟨N2, h2⟩ := h2
  refine ⟨N2 + N1, fun R => ?_⟩
  obtain ⟨R1, h1⟩ := h1 R
  obtain ⟨R2, h2⟩ := h2 R1
  exact ⟨R2, fun h => above_trans (Nat.add_assoc h N2 N1 ▸ h1 (h + N2)) (h2 h)⟩

/-- A window run through the string b :: l, from its second step on. -/
theorem Dn.of {b a w : Bool} {l r0 r1 r2 : List Bool} {q q' : St} {n f : Nat} (ha : trans q a = some (w, .L, q))
    (h : lrun trans (f + 1) 0 (b :: l) (a :: r0) q = some (.exL n (r1 ++ r2) q')) (X : Tape) :
    Dn (app (b :: l) X) (w :: r0) q X r1 q' := by
  refine ⟨l.length + 1, fun R => ⟨app r2 R, fun k => ?_⟩⟩
  simp only [lrun, ha] at h
  have h2 := lrun_above _ _ _ _ _ h k X R
  rw [app_app]; exact h2

/-! ## A packet that passes the whole row -/

theorem Dn.word (X : Tape) : Dn (app uL X) pk1 .E X pk1 .E :=
  Dn.of (a := true) (r2 := vR) (f := 19999) (n := 21) rfl (by decide +kernel) X

theorem Dn.block (n : Nat) (X : Tape) : Dn (rep n uL X) pk1 .E X pk1 .E := by
  induction n with
  | zero => exact ⟨0, fun R => ⟨R, fun h => .refl _ _⟩⟩
  | succ n ih => exact (Dn.word _).comp ih

theorem Dn.stock (n : Nat) (X : Tape) : Dn (rep n wL X) cA .A X cA .A := by
  induction n with
  | zero => exact ⟨0, fun R => ⟨R, fun h => .refl _ _⟩⟩
  | succ n ih => exact (Dn.of (a := true) (r2 := cwA) (f := 19999) (n := 71) rfl (by decide +kernel) _).comp ih

/-- A string that hands the packet on, met in state E. -/
theorem Dn.pass {c : List Bool} {S : List Bool} (h : runS 0 [1] S pk .E = some c) (X : Tape) :
    Dn (app S (app uL X)) pk1 .E X pk1 .E := by
  unfold runS at h
  split at h
  · rename_i n r' e
    obtain ⟨r1, h1, -⟩ := Option.bind_eq_some_iff.mp h
    rw [splitPre_sound _ _ _ h1] at e
    have e2 : S ++ U 1 = (S ++ U 1).head (by simp [U, uL]) :: (S ++ U 1).tail := (List.cons_head_tail _).symm
    rw [e2] at e
    have := Dn.of (a := true) (f := 19999) (w := false) rfl e X
    rwa [← e2, ← app_app] at this
  · cases h

/-- The same for a packet that has crossed a stock. -/
theorem Dn.passA {c : List Bool} {S : List Bool} (h : runG .C 0 [1] S cA .A = some c) (X : Tape) :
    Dn (app S (app uL X)) cA .A X pk1 .E := by
  unfold runG at h
  split at h
  · rename_i n r' e
    obtain ⟨r1, h1, -⟩ := Option.bind_eq_some_iff.mp h
    rw [splitPre_sound _ _ _ h1] at e
    have e2 : S ++ U 1 = (S ++ U 1).head (by simp [U, uL]) :: (S ++ U 1).tail := (List.cons_head_tail _).symm
    rw [e2] at e
    have := Dn.of (a := true) (f := 19999) (w := true) rfl e X
    rwa [← e2, ← app_app] at this
  · cases h

theorem Dn.enter (X : Tape) : Dn (app inW1 X) pk1 .E X cA .A := by
  have h := in1.1
  unfold isA at h
  split at h
  · rename_i n r' e
    rw [eq_of_beq h] at e
    exact Dn.of (a := true) (f := 19999) (w := false) (l := inW1.tail) (b := true) rfl e X
  · cases h

/-- **Some packet passes the whole row**: after k packets the next one comes to the tape X behind the row, whatever X is. -/
theorem RowS.arrive {l : Nat} {f : Tape → Tape} (h : RowS l f) (X : Tape) :
    ∃ k T, Trips k (f (app uL X)) (app uL T) ∧ Dn T pk1 .E X pk1 .E := by
  induction h with
  | nil => exact ⟨0, X, rfl, 0, fun R => ⟨R, fun h => .refl _ _⟩⟩
  | lev M hM n _ ih =>
    obtain ⟨k, T, h1, h2⟩ := ih
    have h3 := M.levelN hM n h1
    have hM' := hM
    simp only [Mark.ok, Bool.and_eq_true] at hM'
    obtain ⟨⟨⟨a0, a1⟩, a3⟩, a4⟩ := hM'
    refine ⟨4 * k + 3, rep (n + 2 * k + 1) uL (app M.m3 (app uL T)), Trips.add h3 ?_,
      (Dn.block _ _).comp ((Dn.pass (eq_of_beq a4) T).comp h2)⟩
    rw [show n + 1 + 2 * k = n + 2 * k + 1 by omega]
    exact ⟨_, ⟨_, rfl, turn_V a0 _ _⟩, _, ⟨_, rfl, turn_V a1 _ _⟩, _, ⟨_, rfl, turn_V a3 (n + 2 * k + 1) _⟩, rfl⟩
  | ink I hI n _ ih =>
    obtain ⟨k, T, h1, h2⟩ := ih
    exact ⟨k, rep n uL (app I (app uL T)), Trips.ink hI n h1, (Dn.block _ _).comp ((Dn.pass (eq_of_beq hI) T).comp h2)⟩
  | inn X0 hX n j _ ih =>
    obtain ⟨k, T, h1, h2⟩ := ih
    obtain ⟨n', h3⟩ := inn_level hX j n h1
    have k0 := W.blk (carry in0 (Y := rep (j + 1) wL (app X0 (app uL T))) rfl) n'
    exact ⟨4 * k + 1, rep n' uL (app inW1 (rep (j + 1) wL (app X0 (app uL T)))), Trips.add h3 ⟨_, k0, rfl⟩,
      (Dn.block _ _).comp ((Dn.enter _).comp ((Dn.stock _ _).comp ((Dn.passA hX T).comp h2)))⟩

/-! ## The left edge -/

/-- The last cells of the tape left of the row, nearest first. -/
def lastS : List Bool := [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, false, false, false, false]

def pairs01 : List Bool → Bool
  | a :: b :: t => (a || !b) && pairs01 t
  | [] => true
  | [_] => false

theorem no01_pairs : ∀ (P : List Bool) {R : Tape}, pairs01 P = true → No01 R → No01 (app P R)
  | [], _, _, h => h
  | [_], _, h, _ => by simp [pairs01] at h
  | a :: b :: t, R, h, hR => by
    simp only [pairs01, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    intro k
    match k with
    | 0 => intro (h0 : a = false); rcases h.1 with h1 | h1
           · rw [h0] at h1; cases h1
           · exact h1
    | k + 1 => exact no01_pairs t h.2 hR k

theorem app_drop : ∀ (P : List Bool) (R : Tape) (k : Nat), (app P R) (P.length + k) = R k
  | [], R, k => by simp [app]
  | a :: P, R, k => by
    rw [List.length_cons, Nat.succ_add]
    exact app_drop P R k

/-- The first cells of the tape left of the row, without the first one, and three blank cells. -/
def edgeL : List Bool := (lastS.drop 1).take 122

/-- What stands right of the head at the third visit. -/
def edgeR : List Bool := match lrun trans 20000 0 edgeL (true :: pk1) .E with
  | some (.exL _ r .E) => r
  | _ => []

theorem edge_ok : (match lrun trans 20000 0 edgeL (true :: pk1) .E with
    | some (.exL _ r .E) => r == edgeR && r.length == 133 && pairs01 (false :: r)
    | _ => false) = true := by decide +kernel

theorem last_one : (tail (app lastS blank)) 119 = true := by decide

/-- The height of the head when the packet arrives at the last cells: 120 cells of the old tape are left of it. -/
theorem edge_height {h : Nat} {r : Tape} {q : St} (hr : EdgeRow h ⟨tail (app lastS blank), r, q⟩) : h = 120 := by
  have hb : 119 < h := by
    apply Classical.byContradiction
    intro hn
    have : (tail (app lastS blank)) 119 = false := hr.blank 119 (by omega)
    rw [last_one] at this; cases this
  have h1 := hr.inv.zeros 7
  have h2 := hr.inv.zeros 120
  have h3 := hr.inv.zeros 121
  have z1 : (tail (app lastS blank)) 7 = false := by decide
  have z2 : (tail (app lastS blank)) 120 = false := by decide
  have z3 : (tail (app lastS blank)) 121 = false := by decide
  have h1 := h1 (by omega) z1
  by_cases h120 : 120 < h
  · have h2 := h2 h120 z2
    by_cases h121 : 121 < h
    · have h3 := h3 h121 z3
      omega
    · omega
  · omega

/-- **The collapse at the left edge is survived.**  From a row of digits in front of the last cells the machine comes to a new leftmost cell, and
from there it cannot halt before it goes left of that cell. -/
theorem survive {M l s : Nat} {f : Tape → Tape} (hs : M ≤ s) (hf : RowS l f)
    (h0 : steps s init = some (ckpt (f (rep 1 uL (app lastS blank))))) :
    ∃ n c, M ≤ n ∧ steps n init = some c ∧ c.l = TM.blank ∧ ∀ k e, steps k c = some e → step e = none → ∃ j, j < k ∧ Visit 0 c j := by
  obtain ⟨k, T, h1, N, h2⟩ := hf.arrive (app lastS blank)
  obtain ⟨s1, -, h1⟩ := Trips.steps h1
  have h3 := steps_seq trans h0 h1
  obtain ⟨m, hm⟩ := run_row _ _ h3
  -- the packet, from the checkpoint to the last cells
  have e1 : (match lrun trans 20000 0 (tailD ++ uL) [false, false, false, false, false, false, false, false] .D with
    | some (.exL _ r .E) => (splitPre pk1 r).isSome | _ => false) = true := by decide +kernel
  split at e1
  · rename_i n1 r1 e2
    obtain ⟨r2, e3⟩ := Option.isSome_iff_exists.mp e1
    rw [splitPre_sound _ _ _ e3] at e2
    obtain ⟨R, h2⟩ := h2 (app r2 blank)
    have ha : ∀ h, Above (h + (N + 17)) (ckpt (app uL T)) h (lcfg (app lastS blank) (app pk1 R) .E) := by
      intro h
      have a1 := lrun_above _ _ _ _ _ e2 (h + N) T blank
      rw [← app_app, ← app_app, show app [false, false, false, false, false, false, false, false] blank = blank from
        MR.app_replicate_false_blank 8] at a1
      exact above_trans (show Above (h + (N + 17)) _ (h + N) _ from a1) (h2 h)
    have hlow : 119 + (N + 17) < m := by
      apply Classical.byContradiction
      intro hn
      have b1 := hm.blank (0 + (N + 17) + 119) (by omega)
      rw [above_low (ha 0) 119] at b1
      have b1 : (tail (app lastS blank)) (0 + 119) = false := b1
      rw [Nat.zero_add, last_one] at b1; cases b1
    obtain ⟨h, rfl⟩ : ∃ h, m = h + (N + 17) := ⟨m - (N + 17), by omega⟩
    have ha := ha h
    have hr : EdgeRow h (lcfg (app lastS blank) (app pk1 R) .E) := by
      refine ⟨inv_above ha hm.inv, fun i hi => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, i = h + j := ⟨i - h, by omega⟩
      rw [← above_low ha j]
      exact hm.blank _ (by omega)
    have ho : OddOK h (lcfg (app lastS blank) (app pk1 R) .E) := by
      refine odd_above ha hm.inv ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    obtain rfl := edge_height hr
    have hR : No01 R := by
      intro k hk
      have := ho.zeros (11 + 2 * k) (by omega) (by omega)
      have e : ∀ i, (lcfg (app lastS blank) (app pk1 R) St.E).r (11 + i) = R i := fun i => by
        rw [show 11 + i = (10 + i) + 1 by omega]
        exact app_drop pk1 R i
      rw [e, show 11 + 2 * k + 1 = 11 + (2 * k + 1) by omega, e] at this
      exact this hk
    -- three visits
    have ek := edge_ok
    split at ek
    · rename_i n2 r3 e4
      simp only [Bool.and_eq_true] at ek
      have s3 := lrun_sound trans 20000 0 _ _ _ _ e4 blank R
      obtain ⟨s2, hs2⟩ := above_steps ha
      have e5 : (⟨app edgeL blank, app (true :: pk1) R, .E⟩ : Config) = lcfg (app lastS blank) (app pk1 R) .E := by
        have : app [false, false, false] blank = blank := MR.app_replicate_false_blank 3
        show (⟨app edgeL blank, _, _⟩ : Config) = ⟨app edgeL (app [false, false, false] blank), _, _⟩
        rw [this]; rfl
      rw [e5] at s3
      have hall := steps_seq trans (steps_seq trans h3 hs2) s3
      refine ⟨_, _, by omega, hall, rfl, fun k e h5 hh => halt_after_visit (m := 0) ⟨2, .floor 2 _ (by omega), fun n => ?_⟩ h5 hh⟩
      refine no01_safe n _ ?_ _ (by simp [lcfg, evens, num])
      exact no01_pairs (false :: r3) ek.2 hR
    · cases ek
  · cases e1

end H60438

#print axioms H60438.survive
