import Pack

/-!
# Moving letters between the lists and the numbers

Seventh piece of the certificate (`CERT_PLAN.md`).  Each operation leaves `absP` unchanged, whatever its arguments.
-/

namespace H58953

theorem bitsL_congr (m x y : Nat) (h : ∀ i, i < m → x.testBit i = y.testBit i) : bitsL m x = bitsL m y := by
  apply ext_getD
  · rw [length_bitsL, length_bitsL]
  · intro i hi
    rw [length_bitsL] at hi
    rw [getD_bitsL _ _ _ hi, getD_bitsL _ _ _ hi, h i hi]

theorem bitsL_mod (j x : Nat) : bitsL j (x % 2 ^ j) = bitsL j x := by
  apply bitsL_congr
  intro i hi
  simp [Nat.testBit_mod_two_pow, hi]

theorem bitsL_add (a : Nat) : ∀ (u b : Nat), bitsL (a + b) u = bitsL a u ++ bitsL b (u >>> a) := by
  induction a with
  | zero => intro u b; simp [bitsL]
  | succ a ih =>
    intro u b
    have e : a + 1 + b = (a + b) + 1 := by omega
    have e2 : u >>> (a + 1) = (u / 2) >>> a := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [e, e2]
    show u.testBit 0 :: bitsL (a + b) (u / 2) = u.testBit 0 :: (bitsL a (u / 2) ++ bitsL b ((u / 2) >>> a))
    rw [ih]

theorem bitsL_or (m j u v : Nat) : bitsL (m + j) ((u % 2 ^ m) ||| (v <<< m)) = bitsL m u ++ bitsL j v := by
  rw [bitsL_add]
  have h1 : bitsL m ((u % 2 ^ m) ||| (v <<< m)) = bitsL m u := by
    apply bitsL_congr
    intro i hi
    have h' : ¬ (m ≤ i) := by omega
    simp [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hi, h']
  have h2 : bitsL j (((u % 2 ^ m) ||| (v <<< m)) >>> m) = bitsL j v := by
    apply bitsL_congr
    intro i _
    have h' : ¬ (m + i < m) := by omega
    simp [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, h']
  rw [h1, h2]

/-- The number with bits `l`, bit 0 first. -/
def ofBits : List Bool → Nat
  | [] => 0
  | b :: l => b.toNat + 2 * ofBits l

theorem bitsL_ofBits (l : List Bool) : bitsL l.length (ofBits l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show (b.toNat + 2 * ofBits l).testBit 0 :: bitsL l.length ((b.toNat + 2 * ofBits l) / 2) = b :: l
    have e1 : (b.toNat + 2 * ofBits l) / 2 = ofBits l := by cases b <;> simp [Bool.toNat] <;> omega
    have e2 : (b.toNat + 2 * ofBits l).testBit 0 = b := by
      cases b <;> simp [Bool.toNat, Nat.testBit_zero] <;> omega
    rw [e1, e2, ih]

theorem il_append (a : List Bool) : ∀ b, il (a ++ b) = il a ++ il b := by
  induction a with
  | nil => intro b; rfl
  | cons x a ih => intro b; simp only [List.cons_append, il, ih]

/-- The odd-position letters of a list. -/
def odds : List Bool → List Bool
  | _ :: u :: l => u :: odds l
  | _ => []

def setFar (K : List Bool) : AS → AS
  | .T _ p s r => .T K p s r
  | .T2 N _ p s r => .T2 N K p s r
  | .EO _ none p => .EO K none p
  | .EO N (some _) p => .EO N (some K) p
def setS (s' : List Bool) : AS → AS
  | .T w p _ r => .T w p s' r
  | .T2 N O p _ r => .T2 N O p s' r
  | .EO W Z p => .EO W Z p
def appS (A : List Bool) : AS → AS
  | .T w p s r => .T w p (s ++ A) r
  | .T2 N O p s r => .T2 N O p (s ++ A) r
  | .EO W Z p => .EO W Z p

theorem addB_setFar (K Tl B0 : List Bool) (st : AS) :
    addB (Tl ++ B0) (setFar K st) = addB B0 (setFar (K ++ Tl) st) := by
  cases st with
  | EO W Z p => cases Z <;> simp [addB, setFar, List.append_assoc]
  | _ => simp [addB, setFar, List.append_assoc]
theorem setFar_far (st : AS) : setFar (far st) st = st := by
  cases st with
  | EO W Z p => cases Z <;> rfl
  | _ => rfl
theorem addS_app (A S : List Bool) (st : AS) : addS (A ++ S) st = addS S (appS A st) := by
  cases st <;> simp [addS, appS, List.append_assoc]
theorem appS_setS (A s1 : List Bool) (st : AS) : appS A (setS s1 st) = setS (s1 ++ A) st := by
  cases st <;> rfl
theorem setS_sOf (st : AS) : setS (sOf st) st = st := by
  cases st <;> rfl
theorem addS_addB (S B : List Bool) (st : AS) : addS S (addB B st) = addB B (addS S st) := by
  cases st with
  | EO W Z p => cases Z <;> rfl
  | _ => rfl

/-- Move the `2 j` farthest letters of the window into the bulk (they must have `a` at every even place). -/
def toBulk (j : Nat) (ps : PS) : PS :=
  if (far ps.st).drop ((far ps.st).length - 2 * j) =
      (il (odds ((far ps.st).drop ((far ps.st).length - 2 * j)).reverse)).reverse then
    { ps with st := setFar ((far ps.st).take ((far ps.st).length - 2 * j)) ps.st,
              m := ps.m + (odds ((far ps.st).drop ((far ps.st).length - 2 * j)).reverse).length,
              u := (ps.u % 2 ^ ps.m) |||
                (ofBits (odds ((far ps.st).drop ((far ps.st).length - 2 * j)).reverse) <<< ps.m) }
  else ps

theorem toBulk_abs (j : Nat) (ps : PS) : absP (toBulk j ps) = absP ps := by
  unfold toBulk
  split
  · rename_i h
    show addS _ (addB _ _) = addS _ (addB _ _)
    congr 1
    show addB (il (bitsL (ps.m + _) _)).reverse _ = _
    rw [bitsL_or, bitsL_ofBits, il_append, List.reverse_append, ← h, addB_setFar, List.take_append_drop, setFar_far]
  · rfl

/-- Move the `j` nearest bulk letters back into the window. -/
def fromBulk (j : Nat) (ps : PS) : PS :=
  if j ≤ ps.m then
    { ps with st := setFar (far ps.st ++ (il (bitsL j ((ps.u >>> (ps.m - j)) % 2 ^ j))).reverse) ps.st, m := ps.m - j }
  else ps

theorem fromBulk_abs (j : Nat) (ps : PS) : absP (fromBulk j ps) = absP ps := by
  unfold fromBulk
  split
  · rename_i h
    show addS _ (addB _ _) = addS _ (addB _ _)
    congr 1
    have e : ps.m = (ps.m - j) + j := by omega
    have e2 : bitsL ps.m ps.u = bitsL (ps.m - j) ps.u ++ bitsL j (ps.u >>> (ps.m - j)) := by
      rw [← bitsL_add, ← e]
    show addB (il (bitsL (ps.m - j) ps.u)).reverse _ = _
    rw [e2, il_append, List.reverse_append, bitsL_mod, ← addB_setFar, setFar_far]
  · rfl

/-- Unpack `j` more letters of the frozen word. -/
def refillS (j : Nat) (ps : PS) : PS :=
  if j ≤ ps.k then
    { ps with st := appS (bitsL j (ps.sN % 2 ^ j)) ps.st, k := ps.k - j, sN := ps.sN >>> j }
  else ps

theorem refillS_abs (j : Nat) (ps : PS) : absP (refillS j ps) = absP ps := by
  unfold refillS
  split
  · rename_i h
    have e : ps.k = j + (ps.k - j) := by omega
    have e2 : bitsL ps.k ps.sN = bitsL j ps.sN ++ bitsL (ps.k - j) (ps.sN >>> j) := by
      rw [← bitsL_add, ← e]
    show addS (bitsL (ps.k - j) (ps.sN >>> j)) (addB _ (appS _ ps.st)) = addS (bitsL ps.k ps.sN) (addB _ ps.st)
    rw [e2, addS_addB, addS_addB, addS_app, bitsL_mod]
  · rfl

/-- Pack the `j` farthest unpacked letters of the frozen word. -/
def stashS (j : Nat) (ps : PS) : PS :=
  if hasS ps.st then
    { ps with st := setS ((sOf ps.st).take ((sOf ps.st).length - j)) ps.st,
              k := ((sOf ps.st).drop ((sOf ps.st).length - j)).length + ps.k,
              sN := (ofBits ((sOf ps.st).drop ((sOf ps.st).length - j)) %
                  2 ^ ((sOf ps.st).drop ((sOf ps.st).length - j)).length) |||
                (ps.sN <<< ((sOf ps.st).drop ((sOf ps.st).length - j)).length) }
  else ps

theorem stashS_abs (j : Nat) (ps : PS) : absP (stashS j ps) = absP ps := by
  unfold stashS
  split
  · show addS (bitsL (_ + ps.k) _) (addB _ (setS _ ps.st)) = addS (bitsL ps.k ps.sN) (addB _ ps.st)
    rw [bitsL_or, bitsL_ofBits, addS_addB, addS_addB, addS_app, appS_setS, List.take_append_drop, setS_sOf]
  · rfl

/-! ## The same on a two-level state, and moves between the far and the middle part -/

def low (ps : PS3) : PS := ⟨ps.st, ps.m1, ps.u1, ps.k, ps.sN⟩
def setLow (ps : PS3) (q : PS) : PS3 := { ps with st := q.st, m1 := q.m, u1 := q.u, k := q.k, sN := q.sN }

theorem addB_app (X Y : List Bool) (st : AS) : addB (X ++ Y) st = addB Y (addB X st) := by
  cases st with
  | EO W Z p => cases Z <;> simp [addB, List.append_assoc]
  | _ => simp [addB, List.append_assoc]

theorem abs3_low (ps : PS3) : abs3 ps = addB (il (far0 ps)).reverse (absP (low ps)) := by
  show addS _ (addB (il (far0 ps ++ bitsL ps.m1 ps.u1)).reverse ps.st) =
    addB (il (far0 ps)).reverse (addS _ (addB (il (bitsL ps.m1 ps.u1)).reverse ps.st))
  rw [il_append, List.reverse_append, addB_app, addS_addB]
  rfl

theorem lift_abs (ps : PS3) (q : PS) (h : absP q = absP (low ps)) : abs3 (setLow ps q) = abs3 ps := by
  rw [abs3_low, abs3_low]
  show addB (il (far0 ps)).reverse (absP q) = _
  rw [h]

/-- Move the `j` nearest far letters to the middle part (when no sweep is put off). -/
def farToMid (j : Nat) (ps : PS3) : PS3 :=
  if j ≤ ps.m0 ∧ ps.pc = [] then
    { ps with m0 := ps.m0 - j, m1 := j + ps.m1, u1 := ((ps.u0 >>> (ps.m0 - j)) % 2 ^ j) ||| (ps.u1 <<< j) }
  else ps

theorem farToMid_abs (j : Nat) (ps : PS3) : abs3 (farToMid j ps) = abs3 ps := by
  unfold farToMid
  split
  · rename_i h
    obtain ⟨hj, hpc⟩ := h
    have e : ps.m0 = (ps.m0 - j) + j := by omega
    have e2 : bitsL ps.m0 ps.u0 = bitsL (ps.m0 - j) ps.u0 ++ bitsL j (ps.u0 >>> (ps.m0 - j)) := by
      rw [← bitsL_add, ← e]
    show addS _ (addB (il (rnL ps.pc (bitsL (ps.m0 - j) ps.u0) ++ bitsL (j + ps.m1) _)).reverse _) =
      addS _ (addB (il (rnL ps.pc (bitsL ps.m0 ps.u0) ++ bitsL ps.m1 ps.u1)).reverse _)
    rw [hpc, bitsL_or]
    show addS _ (addB (il (bitsL (ps.m0 - j) ps.u0 ++ (bitsL j (ps.u0 >>> (ps.m0 - j)) ++ bitsL ps.m1 ps.u1))).reverse _) =
      addS _ (addB (il (bitsL ps.m0 ps.u0 ++ bitsL ps.m1 ps.u1)).reverse _)
    rw [e2, List.append_assoc]
  · rfl

theorem farToMid_pc (j : Nat) (ps : PS3) : (farToMid j ps).pc = ps.pc ∧ (farToMid j ps).pp = ps.pp := by
  unfold farToMid; split <;> exact ⟨rfl, rfl⟩

/-- Move the `j` farthest middle letters to the far part (when no sweep is put off). -/
def midToFar (j : Nat) (ps : PS3) : PS3 :=
  if j ≤ ps.m1 ∧ ps.pc = [] then
    { ps with m0 := ps.m0 + j, u0 := (ps.u0 % 2 ^ ps.m0) ||| ((ps.u1 % 2 ^ j) <<< ps.m0),
              m1 := ps.m1 - j, u1 := ps.u1 >>> j }
  else ps

theorem midToFar_abs (j : Nat) (ps : PS3) : abs3 (midToFar j ps) = abs3 ps := by
  unfold midToFar
  split
  · rename_i h
    obtain ⟨hj, hpc⟩ := h
    have e : ps.m1 = j + (ps.m1 - j) := by omega
    have e2 : bitsL ps.m1 ps.u1 = bitsL j ps.u1 ++ bitsL (ps.m1 - j) (ps.u1 >>> j) := by
      rw [← bitsL_add, ← e]
    show addS _ (addB (il (rnL ps.pc (bitsL (ps.m0 + j) _) ++ bitsL (ps.m1 - j) (ps.u1 >>> j))).reverse _) =
      addS _ (addB (il (rnL ps.pc (bitsL ps.m0 ps.u0) ++ bitsL ps.m1 ps.u1)).reverse _)
    rw [hpc, bitsL_or, bitsL_mod]
    show addS _ (addB (il ((bitsL ps.m0 ps.u0 ++ bitsL j ps.u1) ++ bitsL (ps.m1 - j) (ps.u1 >>> j))).reverse _) =
      addS _ (addB (il (bitsL ps.m0 ps.u0 ++ bitsL ps.m1 ps.u1)).reverse _)
    rw [e2, List.append_assoc]
  · rfl

theorem midToFar_pc (j : Nat) (ps : PS3) : (midToFar j ps).pc = ps.pc ∧ (midToFar j ps).pp = ps.pp := by
  unfold midToFar; split <;> exact ⟨rfl, rfl⟩

end H58953
