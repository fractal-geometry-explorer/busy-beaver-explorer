import FastSound

/-! # Fusions: when a timer runs out, in closed form

Machine: 1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---.  A block runs out when digit `p` goes from 2 to 3 with timer 2 while the
digits below it are all 3.  What happens next depends on the digit above.  Each case is a fixed sequence of sweeps at digit
`p`, with the `p` digits below counting from all 0 to all 3 (`fill`) in between. -/

namespace Q175626
open H175626 TM

/-- The timers after the lowest `n` digits count from all 0 to all 3: digit `i` wraps `4^(n-1-i) - 1` times. -/
def fillN : List Nat → List Nat
  | [] => []
  | N :: Ms => (N - (4 ^ Ms.length - 1)) :: fillN Ms

/-- Every timer outlasts that, with one to spare. -/
def FillOk : List Nat → Prop
  | [] => True
  | N :: Ms => 4 ^ Ms.length + 1 ≤ N ∧ FillOk Ms

theorem fillN_length : ∀ Ns : List Nat, (fillN Ns).length = Ns.length
  | [] => rfl
  | _ :: Ms => by simp [fillN, fillN_length Ms]

theorem fill : ∀ Ns : List Nat, FillOk Ns →
    Incs (4 ^ Ns.length - 1) (Ns.map (dg 0)) ((fillN Ns).map (dg 3))
  | [], _ => by simpa [fillN] using Incs.zero []
  | N :: Ms, ⟨hN, hM⟩ => by
    have ih := fill Ms hM
    have hp : 1 ≤ 4 ^ Ms.length := Nat.one_le_pow _ _ (by omega)
    have h := count (d := 0) (t := 4 ^ (Ms.length + 1) - 1) (w := 4 ^ Ms.length - 1) (N := N) (by omega) ih
      (by rw [Nat.pow_succ]; omega) (by omega)
    have e : (0 + (4 ^ (Ms.length + 1) - 1)) % 4 = 3 := by rw [Nat.pow_succ]; omega
    rw [e] at h
    simpa [fillN] using h


/-- Digit `i` (counted from the bottom, `k` digits above it in the list) has lost `j * 4^k`. -/
def sub (j : Nat) : List Nat → List Nat
  | [] => []
  | N :: Ms => (N - j * 4 ^ Ms.length) :: sub j Ms

/-- Every timer outlasts `j` rounds with two to spare. -/
def Big (j : Nat) : List Nat → Prop
  | [] => True
  | N :: Ms => j * 4 ^ Ms.length + 2 ≤ N ∧ Big j Ms

theorem sub_length (j : Nat) : ∀ Ns : List Nat, (sub j Ns).length = Ns.length
  | [] => rfl
  | _ :: Ms => by simp [sub, sub_length j Ms]

theorem sub_zero : ∀ Ns : List Nat, sub 0 Ns = Ns
  | [] => rfl
  | N :: Ms => by simp [sub, sub_zero Ms]

theorem fillOk_sub {j : Nat} (hj : j < 5) : ∀ Ns : List Nat, Big 5 Ns → FillOk (sub j Ns)
  | [], _ => trivial
  | N :: Ms, ⟨h, hM⟩ => by
    refine ⟨?_, fillOk_sub hj Ms hM⟩
    rw [sub_length]
    have : j * 4 ^ Ms.length + 4 ^ Ms.length ≤ 5 * 4 ^ Ms.length := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega

/-- The digits 3 with these timers, as the carried digits of the sweep rules. -/
def car (Ns : List Nat) : List (Nat × Nat) := Ns.map (fun N => (0, N - 3))

theorem car_eq : ∀ Ns : List Nat, (∀ N ∈ Ns, 3 ≤ N) → Ns.map (dg 3) = carryA (car Ns)
  | [], _ => rfl
  | N :: Ms, h => by
    have h1 := h N (by simp)
    have := car_eq Ms (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, car, carryA, List.flatMap_cons] at this ⊢
    rw [this]
    simp only [dg, sep, off, wA, List.singleton_append]
    congr 2; omega

theorem out_eq : ∀ Ns : List Nat, (∀ N ∈ Ns, 3 ≤ N) → outA (car Ns) = (Ns.map (· - 1)).map (dg 0)
  | [], _ => rfl
  | N :: Ms, h => by
    have h1 := h N (by simp)
    have := out_eq Ms (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, car, outA, List.flatMap_cons] at this ⊢
    rw [this]
    simp only [outA1, dg, sep, off, List.singleton_append]
    congr 2; omega


theorem fill_ge {j : Nat} (hj : j < 5) : ∀ Ns : List Nat, Big 5 Ns → ∀ N ∈ fillN (sub j Ns), 3 ≤ N
  | [], _ => by simp [sub, fillN]
  | N :: Ms, ⟨h, hM⟩ => by
    intro x hx
    simp only [sub, fillN, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [sub_length]
      have : j * 4 ^ Ms.length + 4 ^ Ms.length ≤ 5 * 4 ^ Ms.length := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have : 1 ≤ 4 ^ Ms.length := Nat.one_le_pow _ _ (by omega)
      omega
    · exact fill_ge hj Ms hM x hx

theorem fill_sub {j : Nat} (hj : j < 5) : ∀ Ns : List Nat, Big 5 Ns →
    (fillN (sub j Ns)).map (· - 1) = sub (j + 1) Ns
  | [], _ => rfl
  | N :: Ms, ⟨h, hM⟩ => by
    simp only [sub, fillN, List.map_cons, fill_sub hj Ms hM, sub_length]
    congr 1
    have : j * 4 ^ Ms.length + 4 ^ Ms.length ≤ 5 * 4 ^ Ms.length := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have : 1 ≤ 4 ^ Ms.length := Nat.one_le_pow _ _ (by omega)
    rw [Nat.succ_mul]; omega

theorem run1 {x y : List Chunk} (h : ∃ n, 0 < n ∧ steps n (tape x) = some (tape y)) : Run 1 x y := by
  obtain ⟨n, hn, h⟩ := h; exact ⟨n, hn, h⟩

/-- A sweep rule at a turn chunk `W` with the carried digits in front: it leaves `W'`. -/
def Rule (W : Chunk) (W' : List Chunk) : Prop :=
  ∀ (p : Nat) (ts : List (Nat × Nat)) (rest : List Chunk),
    ∃ n, 0 < n ∧ steps n (tape (([], p + 2) :: carryA ts ++ W :: rest)) = some (tape (stdL p ts ++ W' ++ rest))

/-- One visit: the digits below count from all 0 to all 3, then a sweep carries over them into `W`. -/
theorem visit {W : Chunk} {W' : List Chunk} (hW : Rule W W') {j : Nat} (hj : j < 5) {Ms : List Nat}
    (hB : Big 5 Ms) (a : Nat) (rest : List Chunk) :
    Run 1 (([], a + 2) :: (sub j Ms).map (dg 0) ++ W :: rest)
      (([], a + 2 + 4 ^ Ms.length) :: (sub (j + 1) Ms).map (dg 0) ++ W' ++ rest) := by
  have f := fill (sub j Ms) (fillOk_sub hj Ms hB)
  rw [sub_length] at f
  have r1 := (f.run a (W :: rest)).le (Nat.zero_le _)
  have hge := fill_ge hj Ms hB
  rw [car_eq _ hge] at r1
  have hp : 1 ≤ 4 ^ Ms.length := Nat.one_le_pow _ _ (by omega)
  obtain ⟨n, hn, g⟩ := hW (a + (4 ^ Ms.length - 1)) (car (fillN (sub j Ms))) rest
  rw [show a + (4 ^ Ms.length - 1) + 2 = a + 2 + (4 ^ Ms.length - 1) by omega] at g
  have r2 : Run 1 _ _ := ⟨n, hn, g⟩
  have r := r1.trans r2
  simp only [stdL, out_eq _ hge, fill_sub hj Ms hB] at r
  rw [show a + (4 ^ Ms.length - 1) + 3 = a + 2 + 4 ^ Ms.length by omega] at r
  simpa using r


theorem merge0 (w1 w2 : List Bool) (n : Nat) (r : List Chunk) :
    Eqv ((w1, 0) :: (w2, n) :: r) ((w1 ++ w2, n) :: r) := fun R => by
  simp only [blk, rep_zero, app_app]

theorem Run.tr {c d x y y' z} (h : Run c x y) (g : Run d y' z) (e : y = y') : Run (c + d) x z := by
  subst e; exact h.trans g

theorem Run.merge {c a w1 w2 n} {x : List Chunk} {r : List Chunk}
    (h : Run c x (a ++ (w1, 0) :: (w2, n) :: r)) : Run c x (a ++ (w1 ++ w2, n) :: r) :=
  h.to (Eqv.app Eqv.rfl (merge0 w1 w2 n r))

theorem rule_0 (q : Nat) : Rule ([false], q + 1) [([false, true, true], q)] := fun p ts rest => by
  simpa using g_T_0 p q ts rest
theorem rule_010100 (q : Nat) :
    Rule ([false, true, false, true, false, false], q + 1) [([false], 1), ([false, true, false, true], q)] :=
  fun p ts rest => by simpa using g_T_010100 p q ts rest
theorem rule_0110101 (q : Nat) :
    Rule ([false, true, true, false, true, false, true], q) [([false], 1), ([false, true], q)] :=
  fun p ts rest => by simpa using g_T_0110101 p q ts rest
theorem rule_01101 (q : Nat) : Rule ([false, true, true, false, true], q) [([false], q + 1)] :=
  fun p ts rest => by simpa using g_T_01101 p q ts rest

/-- **Fusion T2.** Digit `p` (2, timer 2) runs out under a digit 2 with timer `m + 2`: after `5·4^p + 1` sweeps the two are
one digit 0 with timer `m + 1`, the digits below are 0 and have lost `5·4^(p-1-i) + 1` each. -/
theorem fuse2 (p0 m : Nat) (Ns : List Nat) (hN : ∀ N ∈ Ns, 3 ≤ N) (hB : Big 5 (Ns.map (· - 1))) (rest : List Chunk) :
    Run 1 (([], p0 + 2) :: Ns.map (dg 3) ++ dg 2 2 :: dg 2 (m + 2) :: rest)
      (([], p0 + 3 + 5 * 4 ^ Ns.length) :: (sub 5 (Ns.map (· - 1))).map (dg 0) ++ dg 0 (m + 1) :: rest) := by
  have L : (Ns.map (· - 1)).length = Ns.length := by simp
  -- the sweep that makes the block run out
  have s0 : Run 1 (([], p0 + 2) :: Ns.map (dg 3) ++ dg 2 2 :: dg 2 (m + 2) :: rest)
      (([], p0 + 1 + 2) :: (sub 0 (Ns.map (· - 1))).map (dg 0) ++
        ([false, true, false, true, false, false], m + 1) :: rest) := by
    rw [car_eq _ hN, sub_zero]
    have g := g_T_00 p0 0 (car Ns) (dg 2 (m + 2) :: rest)
    simp only [stdL, out_eq _ hN] at g
    have r : Run 1 _ _ := run1 g
    have r' := Run.merge (a := ([], p0 + 3) :: (Ns.map (· - 1)).map (dg 0)) (by simpa [dg, sep, off] using r)
    simpa [dg, sep, off] using r'
  have v0 := visit (rule_010100 m) (j := 0) (by omega) hB (p0 + 1) rest
  have v1 := visit (rule_0 0) (j := 1) (by omega) hB (p0 + 1 + 4 ^ Ns.length)
    (([false, true, false, true], m) :: rest)
  have v1' := Run.merge (a := ([], p0 + 1 + 4 ^ Ns.length + 2 + 4 ^ (Ns.map (· - 1)).length) ::
    (sub 2 (Ns.map (· - 1))).map (dg 0)) (by simpa using v1)
  have v2 := visit (rule_0110101 m) (j := 2) (by omega) hB (p0 + 1 + 2 * 4 ^ Ns.length) rest
  have v3 := visit (rule_0 0) (j := 3) (by omega) hB (p0 + 1 + 3 * 4 ^ Ns.length) (([false, true], m) :: rest)
  have v3' := Run.merge (a := ([], p0 + 1 + 3 * 4 ^ Ns.length + 2 + 4 ^ (Ns.map (· - 1)).length) ::
    (sub 4 (Ns.map (· - 1))).map (dg 0)) (by simpa using v3)
  have v4 := visit (rule_01101 m) (j := 4) (by omega) hB (p0 + 1 + 4 * 4 ^ Ns.length) rest
  rw [L] at v0 v1' v2 v3' v4
  have t := ((((s0.tr v0 (by simp)).tr v1' (by simp; omega)).tr v2 (by simp; omega)).tr v3' (by simp; omega)).tr v4
    (by simp; omega)
  refine (t.le (by omega)).to ?_
  have e : p0 + 1 + 4 * 4 ^ Ns.length + 2 + 4 ^ Ns.length = p0 + 3 + 5 * 4 ^ Ns.length := by omega
  rw [e]
  simpa [dg, sep, off] using Eqv.rfl

/-- A sweep rule that ends in a carry into an end (the lead becomes `1010`). -/
def RuleR (W : Chunk) (W' : List Chunk) : Prop :=
  ∀ (p : Nat) (ts : List (Nat × Nat)) (rest : List Chunk),
    ∃ n, 0 < n ∧ steps n (tape (([], p + 2) :: carryA ts ++ W :: rest)) = some (tape (rotL p ts ++ W' ++ rest))

theorem visitR {W : Chunk} {W' : List Chunk} (hW : RuleR W W') {j : Nat} (hj : j < 5) {Ms : List Nat}
    (hB : Big 5 Ms) (a : Nat) (rest : List Chunk) :
    Run 1 (([], a + 2) :: (sub j Ms).map (dg 0) ++ W :: rest)
      (([true, false, true, false], a + 1 + 4 ^ Ms.length) :: (sub (j + 1) Ms).map (dg 0) ++ W' ++ rest) := by
  have f := fill (sub j Ms) (fillOk_sub hj Ms hB)
  rw [sub_length] at f
  have r1 := (f.run a (W :: rest)).le (Nat.zero_le _)
  have hge := fill_ge hj Ms hB
  rw [car_eq _ hge] at r1
  have hp : 1 ≤ 4 ^ Ms.length := Nat.one_le_pow _ _ (by omega)
  obtain ⟨n, hn, g⟩ := hW (a + (4 ^ Ms.length - 1)) (car (fillN (sub j Ms))) rest
  rw [show a + (4 ^ Ms.length - 1) + 2 = a + 2 + (4 ^ Ms.length - 1) by omega] at g
  have r2 : Run 1 _ _ := ⟨n, hn, g⟩
  have r := r1.trans r2
  simp only [H175626.rotL, out_eq _ hge, fill_sub hj Ms hB] at r
  rw [show a + (4 ^ Ms.length - 1) + 2 = a + 1 + 4 ^ Ms.length by omega] at r
  simpa using r

theorem rule_0101011 (q : Nat) :
    Rule ([false, true, false, true, false, true, true], q) [([false], 1), ([false, false], q)] :=
  fun p ts rest => by simpa using g_T_0101011 p q ts rest
theorem rule_01100 (q : Nat) : Rule ([false, true, true, false, false], q) [([false, false, false, false], q)] :=
  fun p ts rest => by simpa using g_T_01100 p q ts rest
theorem rule_0000 (q : Nat) : Rule ([false, false, false, false], q) [([false, true, false], q)] :=
  fun p ts rest => by simpa using g_T_0000 p q ts rest
theorem rule_010 (q : Nat) : RuleR ([false, true, false], q + 1) [([false, true, true], q)] :=
  fun p ts rest => by simpa using g_T_010 p q ts rest
theorem rule_01010 (q : Nat) : Rule ([false, true, false, true, false], q + 1) [([false], 1), ([false, true, true], q)] :=
  fun p ts rest => by simpa using g_T_01010 p q ts rest
theorem rule_011011 (q : Nat) : Rule ([false, true, true, false, true, true], q) [([false], 1), ([true], q)] :=
  fun p ts rest => by simpa using g_T_011011 p q ts rest
theorem rule_0111 (q : Nat) : Rule ([false, true, true, true], q) [([], q + 1)] :=
  fun p ts rest => by simpa using g_T_0111 p q ts rest

/-- The first sweep: digit `p` goes from 2 to 3 with timer 2, its block runs out and its separator joins the next one. -/
theorem start2 (p0 : Nat) (Ns : List Nat) (hN : ∀ N ∈ Ns, 3 ≤ N) (w : List Bool) (n : Nat) (rest : List Chunk) :
    Run 1 (([], p0 + 2) :: Ns.map (dg 3) ++ dg 2 2 :: (w, n) :: rest)
      (([], p0 + 1 + 2) :: (sub 0 (Ns.map (· - 1))).map (dg 0) ++ ([false, true, false, true] ++ w, n) :: rest) := by
  rw [car_eq _ hN, sub_zero]
  have g := g_T_00 p0 0 (car Ns) ((w, n) :: rest)
  simp only [stdL, out_eq _ hN] at g
  have r : Run 1 _ _ := run1 g
  have r' := Run.merge (a := ([], p0 + 3) :: (Ns.map (· - 1)).map (dg 0)) (by simpa [dg, sep, off] using r)
  simpa [dg, sep, off] using r'

/-- **Fusion T1.** Digit `p` runs out under a digit 1 with timer `m + 2`: after `5·4^p + 2` sweeps that digit is 1 with timer
`m + 1`, the digits below are 0, a new lowest digit 1 has the timer `p0 + 2 + 5·4^p`, and the lead block is 2. -/
theorem fuse1 (p0 m : Nat) (Ns : List Nat) (hN : ∀ N ∈ Ns, 3 ≤ N) (hB : Big 5 (Ns.map (· - 1))) (rest : List Chunk) :
    Run 1 (([], p0 + 2) :: Ns.map (dg 3) ++ dg 2 2 :: dg 1 (m + 2) :: rest)
      (([], 2) :: dg 1 (p0 + 2 + 5 * 4 ^ Ns.length) :: (sub 5 (Ns.map (· - 1))).map (dg 0) ++ dg 1 (m + 1) :: rest) := by
  have L : (Ns.map (· - 1)).length = Ns.length := by simp
  have s0 := start2 p0 Ns hN [false, true, true] (m + 1) rest
  have v0 := visit (rule_0101011 (m + 1)) (j := 0) (by omega) hB (p0 + 1) rest
  have v1 := visit (rule_0 0) (j := 1) (by omega) hB (p0 + 1 + 4 ^ Ns.length) (([false, false], m + 1) :: rest)
  have v1' := Run.merge (a := ([], p0 + 1 + 4 ^ Ns.length + 2 + 4 ^ (Ns.map (· - 1)).length) ::
    (sub 2 (Ns.map (· - 1))).map (dg 0)) (by simpa using v1)
  have v2 := visit (rule_01100 (m + 1)) (j := 2) (by omega) hB (p0 + 1 + 2 * 4 ^ Ns.length) rest
  have v3 := visit (rule_0000 (m + 1)) (j := 3) (by omega) hB (p0 + 1 + 3 * 4 ^ Ns.length) rest
  have v4 := visitR (rule_010 m) (j := 4) (by omega) hB (p0 + 1 + 4 * 4 ^ Ns.length) rest
  rw [L] at v0 v1' v2 v3 v4
  have gl := run1 (g_L (p0 + 4 * 4 ^ Ns.length + 4 ^ Ns.length)
    ((sub 5 (Ns.map (· - 1))).map (dg 0) ++ ([false, true, true], m) :: rest))
  have t := (((((s0.tr v0 (by simp)).tr v1' (by simp; omega)).tr v2 (by simp; omega)).tr v3 (by simp; omega)).tr v4
    (by simp; omega)).tr gl (by simp; omega)
  refine (t.le (by omega)).to ?_
  simp only [dg, sep, off]
  have e : p0 + 4 * 4 ^ Ns.length + 4 ^ Ns.length + 1 = p0 + 2 + 5 * 4 ^ Ns.length - 1 := by omega
  rw [e]
  simpa using Eqv.rfl

/-- **Fusion T0.** Digit `p` runs out under a digit 0 with timer `m + 1`: after `5·4^p + 1` sweeps both are gone, and their
`m + 1` copies of `001` join the block of digit `p - 1` (the chunk `([], m + 1)`), or the lead block if `p = 0`. -/
theorem fuse0 (p0 m : Nat) (Ns : List Nat) (hN : ∀ N ∈ Ns, 3 ≤ N) (hB : Big 5 (Ns.map (· - 1))) (rest : List Chunk) :
    Run 1 (([], p0 + 2) :: Ns.map (dg 3) ++ dg 2 2 :: dg 0 (m + 1) :: rest)
      (([], p0 + 3 + 5 * 4 ^ Ns.length) :: (sub 5 (Ns.map (· - 1))).map (dg 0) ++ ([], m + 1) :: rest) := by
  have L : (Ns.map (· - 1)).length = Ns.length := by simp
  have s0 := start2 p0 Ns hN [false] (m + 1) rest
  have v0 := visit (rule_01010 m) (j := 0) (by omega) hB (p0 + 1) rest
  have v1 := visit (rule_0 0) (j := 1) (by omega) hB (p0 + 1 + 4 ^ Ns.length) (([false, true, true], m) :: rest)
  have v1' := Run.merge (a := ([], p0 + 1 + 4 ^ Ns.length + 2 + 4 ^ (Ns.map (· - 1)).length) ::
    (sub 2 (Ns.map (· - 1))).map (dg 0)) (by simpa using v1)
  have v2 := visit (rule_011011 m) (j := 2) (by omega) hB (p0 + 1 + 2 * 4 ^ Ns.length) rest
  have v3 := visit (rule_0 0) (j := 3) (by omega) hB (p0 + 1 + 3 * 4 ^ Ns.length) (([true], m) :: rest)
  have v3' := Run.merge (a := ([], p0 + 1 + 3 * 4 ^ Ns.length + 2 + 4 ^ (Ns.map (· - 1)).length) ::
    (sub 4 (Ns.map (· - 1))).map (dg 0)) (by simpa using v3)
  have v4 := visit (rule_0111 m) (j := 4) (by omega) hB (p0 + 1 + 4 * 4 ^ Ns.length) rest
  rw [L] at v0 v1' v2 v3' v4
  have t := ((((s0.tr v0 (by simp)).tr v1' (by simp; omega)).tr v2 (by simp; omega)).tr v3' (by simp; omega)).tr v4
    (by simp; omega)
  refine (t.le (by omega)).to ?_
  have e : p0 + 1 + 4 * 4 ^ Ns.length + 2 + 4 ^ Ns.length = p0 + 3 + 5 * 4 ^ Ns.length := by omega
  rw [e]
  simpa using Eqv.rfl

/-- A visit whose sweep may carry on past the turn chunk: from `X` (after the carried digits) to `Y`. -/
theorem visitX {X Y : List Chunk} (b : Bool)
    (hW : ∀ (p : Nat) (ts : List (Nat × Nat)),
      ∃ n, 0 < n ∧ steps n (tape (([], p + 2) :: carryA ts ++ X)) = some (tape (leadOf b p ts ++ Y)))
    {j : Nat} (hj : j < 5) {Ms : List Nat} (hB : Big 5 Ms) (a : Nat) :
    Run 1 (([], a + 2) :: (sub j Ms).map (dg 0) ++ X)
      ((if b then ([true, false, true, false], a + 1 + 4 ^ Ms.length) else ([], a + 2 + 4 ^ Ms.length)) ::
        (sub (j + 1) Ms).map (dg 0) ++ Y) := by
  have f := fill (sub j Ms) (fillOk_sub hj Ms hB)
  rw [sub_length] at f
  have r1 := (f.run a X).le (Nat.zero_le _)
  have hge := fill_ge hj Ms hB
  rw [car_eq _ hge] at r1
  have hp : 1 ≤ 4 ^ Ms.length := Nat.one_le_pow _ _ (by omega)
  obtain ⟨n, hn, g⟩ := hW (a + (4 ^ Ms.length - 1)) (car (fillN (sub j Ms)))
  rw [show a + (4 ^ Ms.length - 1) + 2 = a + 2 + (4 ^ Ms.length - 1) by omega] at g
  have r2 : Run 1 _ _ := ⟨n, hn, g⟩
  have r := r1.trans r2
  cases b
  · simp only [leadOf, stdL, out_eq _ hge, fill_sub hj Ms hB] at r
    rw [show a + (4 ^ Ms.length - 1) + 3 = a + 2 + 4 ^ Ms.length by omega] at r
    simpa using r
  · simp only [leadOf, H175626.rotL, out_eq _ hge, fill_sub hj Ms hB] at r
    rw [show a + (4 ^ Ms.length - 1) + 2 = a + 1 + 4 ^ Ms.length by omega] at r
    simpa using r

/-- A carry that stops at a digit `d < 3` raises it by one. -/
theorem inc_rule {d : Nat} (hd : d < 3) (K : Nat) (hK : 2 ≤ K) (p : Nat) (ts : List (Nat × Nat)) (rest : List Chunk) :
    ∃ n, 0 < n ∧ steps n (tape (([], p + 2) :: carryA ts ++ dg d K :: rest)) =
      some (tape (stdL p ts ++ dg (d + 1) K :: rest)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hK
  obtain rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  · simpa [dg, sep, off, Nat.add_comm, Nat.add_left_comm] using g_T_0 p (k + 1) ts rest
  · simpa [dg, sep, off, Nat.add_comm, Nat.add_left_comm] using g_T_011 p (k + 1) ts rest
  · simpa [dg, sep, off, Nat.add_comm, Nat.add_left_comm] using g_T_00 p k ts rest

theorem rule_0110 (q : Nat) : Rule ([false, true, true, false], q) [([false, false, false], q)] :=
  fun p ts rest => by simpa using g_T_0110 p q ts rest
theorem rule_000 (q : Nat) : Rule ([false, false, false], q) [([false, true], q)] :=
  fun p ts rest => by simpa using g_T_000 p q ts rest

theorem mem3 {Ns : List Nat} (h : ∀ N ∈ Ns, 3 ≤ N) : ∀ N ∈ Ns, 3 ≤ N := h

/-- **Fusion T3, case a.** Digit `p` runs out under a digit 3 with timer `m + 3`, and above that come `k ≥ 1` digits 3 (timers
`U :: Us`) and then a digit `d < 3` with timer `K`.  After `5·4^p + 2` sweeps: a new lowest digit 1, the digits below `p` are 0,
the two digits `p, p+1` are gone and their `m + 2` copies join the block below (the chunk `([], m + 2)`), the digit with timer
`U` is 1, the others 0, and the digit `d` is `d + 1`: the counter above has gained 2 at digit `p + 2`. -/
theorem fuse3a (p0 m U K : Nat) (d : Nat) (hd : d < 3) (hK : 2 ≤ K) (Ns Us : List Nat) (hN : ∀ N ∈ Ns, 3 ≤ N)
    (hB : Big 5 (Ns.map (· - 1))) (hU : 3 ≤ U) (hUs : ∀ N ∈ Us, 3 ≤ N) (rest : List Chunk) :
    Run 1 (([], p0 + 2) :: Ns.map (dg 3) ++ dg 2 2 :: dg 3 (m + 3) :: (U :: Us).map (dg 3) ++ dg d K :: rest)
      (([], 2) :: dg 1 (p0 + 2 + 5 * 4 ^ Ns.length) :: (sub 5 (Ns.map (· - 1))).map (dg 0) ++
        ([], m + 2) :: dg 1 (U - 1) :: (Us.map (· - 1)).map (dg 0) ++ dg (d + 1) K :: rest) := by
  have L : (Ns.map (· - 1)).length = Ns.length := by simp
  have e3 : dg 3 (m + 3) = ([false, true, false, true], m + 1) := by simp [dg, sep, off]
  rw [e3]
  have hUU : ∀ N ∈ U :: Us, 3 ≤ N := by
    intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact hU; exact hUs x hx
  have s0 := start2 p0 Ns hN [false, true, false, true] (m + 1) ((U :: Us).map (dg 3) ++ dg d K :: rest)
  have v0 := visitX false (X := ([false, true, false, true, false, true, false, true], m + 1) ::
      (U :: Us).map (dg 3) ++ dg d K :: rest)
    (Y := ([false], 1) :: ([false], m + 2) :: ((U :: Us).map (· - 1)).map (dg 0) ++ dg (d + 1) K :: rest)
    (fun p ts => by
      have g := inc_rule hd K hK p (ts ++ (1, m) :: car (U :: Us)) rest
      have o := out_eq _ hUU
      rw [car_eq _ hUU]
      simp only [outA] at o
      simp only [leadOf, stdL, carryA, outA, List.flatMap_append, List.flatMap_cons] at g ⊢
      rw [o] at g
      simpa [wA, outA1] using g)
    (j := 0) (by omega) hB (p0 + 1)
  have v1 := visit (rule_0 0) (j := 1) (by omega) hB (p0 + 1 + 4 ^ Ns.length)
    (([false], m + 2) :: dg 0 (U - 1) :: (Us.map (· - 1)).map (dg 0) ++ dg (d + 1) K :: rest)
  have v1' := Run.merge (a := ([], p0 + 1 + 4 ^ Ns.length + 2 + 4 ^ (Ns.map (· - 1)).length) ::
    (sub 2 (Ns.map (· - 1))).map (dg 0)) (by simpa using v1)
  have v2 := visit (rule_0110 (m + 2)) (j := 2) (by omega) hB (p0 + 1 + 2 * 4 ^ Ns.length)
    (dg 0 (U - 1) :: (Us.map (· - 1)).map (dg 0) ++ dg (d + 1) K :: rest)
  have v3 := visit (rule_000 (m + 2)) (j := 3) (by omega) hB (p0 + 1 + 3 * 4 ^ Ns.length)
    (dg 0 (U - 1) :: (Us.map (· - 1)).map (dg 0) ++ dg (d + 1) K :: rest)
  have v4 := visitX true (X := ([false, true], m + 2) :: dg 0 (U - 1) :: (Us.map (· - 1)).map (dg 0) ++ dg (d + 1) K :: rest)
    (Y := ([], m + 2) :: dg 1 (U - 1) :: (Us.map (· - 1)).map (dg 0) ++ dg (d + 1) K :: rest)
    (fun p ts => by
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hU
      have g := g_I_0 p (u + 1) (m + 1) ts [] ((Us.map (· - 1)).map (dg 0) ++ dg (d + 1) K :: rest)
      simpa [leadOf, dg, sep, off, carryB, outB, Nat.add_comm, Nat.add_left_comm] using g)
    (j := 4) (by omega) hB (p0 + 1 + 4 * 4 ^ Ns.length)
  rw [L] at v0 v1' v2 v3 v4
  simp only [ite_true, Bool.false_eq_true, ite_false] at v0 v4
  have gl := run1 (g_L (p0 + 4 * 4 ^ Ns.length + 4 ^ Ns.length)
    ((sub 5 (Ns.map (· - 1))).map (dg 0) ++ ([], m + 2) :: dg 1 (U - 1) :: (Us.map (· - 1)).map (dg 0) ++
      dg (d + 1) K :: rest))
  have t := (((((s0.tr v0 (by simp)).tr v1' (by simp; omega)).tr v2 (by simp; omega)).tr v3 (by simp; omega)).tr v4
    (by simp; omega)).tr gl (by simp; omega)
  simp only [List.cons_append, List.append_assoc] at t ⊢
  refine (t.le (d := 1) (by omega)).to ?_
  simp only [dg, sep, off]
  have e : p0 + 4 * 4 ^ Ns.length + 4 ^ Ns.length + 1 = p0 + 2 + 5 * 4 ^ Ns.length - 1 := by omega
  rw [e]
  simpa using Eqv.rfl

/-- The digits 3 after an internal end, as the list `us` of the rules `I`. -/
def carB (Ns : List Nat) : List Nat := Ns.map (· - 3)

theorem carB_eq : ∀ Ns : List Nat, (∀ N ∈ Ns, 3 ≤ N) → Ns.map (dg 3) = carryB (carB Ns)
  | [], _ => rfl
  | N :: Ms, h => by
    have h1 := h N (by simp)
    have := carB_eq Ms (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, carB, carryB, List.flatMap_cons] at this ⊢
    rw [this]
    simp only [dg, sep, off, List.singleton_append]
    congr 2; omega

theorem outB_eq : ∀ Ns : List Nat, (∀ N ∈ Ns, 3 ≤ N) → outB (carB Ns) = (Ns.map (· - 1)).map (dg 0)
  | [], _ => rfl
  | N :: Ms, h => by
    have h1 := h N (by simp)
    have := outB_eq Ms (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, carB, outB, List.flatMap_cons] at this ⊢
    rw [this]
    simp only [dg, sep, off, List.singleton_append]
    congr 2; omega

/-- A carry over an internal end `01` and digits 3 that stops at a digit `e < 3` (rules `I`): the lead becomes `1010`, the
copies after the end join the block before it, the digits 3 become 0 and `e` goes up by one. -/
theorem i_rule {e : Nat} (he : e < 3) (J : Nat) (hJ : 2 ≤ J) (y : Nat) (Us : List Nat) (hU : ∀ N ∈ Us, 3 ≤ N)
    (rest : List Chunk) (p : Nat) (ts : List (Nat × Nat)) :
    ∃ n, 0 < n ∧ steps n (tape (([], p + 2) :: carryA ts ++ ([false, true], y + 1) :: Us.map (dg 3) ++ dg e J :: rest)) =
      some (tape (rotL p ts ++ ([], y + 1) :: (Us.map (· - 1)).map (dg 0) ++ dg (e + 1) J :: rest)) := by
  rw [carB_eq _ hU, ← outB_eq _ hU]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hJ
  obtain rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  · simpa [dg, sep, off, Nat.add_comm, Nat.add_left_comm] using g_I_0 p (k + 1) y ts (carB Us) rest
  · simpa [dg, sep, off, Nat.add_comm, Nat.add_left_comm] using g_I_011 p (k + 1) y ts (carB Us) rest
  · simpa [dg, sep, off, Nat.add_comm, Nat.add_left_comm] using g_I_00 p k y ts (carB Us) rest

/-- **Fusion T3, cases b and c.** As `fuse3a`, but the digit right above is `d < 3` with timer `K`; after the first carry it is
`d + 1`.  The second carry starts over the internal end at the same place: it crosses the digits 3 `Us` (these are `[K]`
followed by more 3s when `d = 2`, and empty otherwise) and stops at the digit `e < 3` with timer `J`. -/
theorem fuse3bc (p0 m d K e J : Nat) (hd : d < 3) (hK : 2 ≤ K) (he : e < 3) (hJ : 2 ≤ J) (Ns Vs : List Nat)
    (hN : ∀ N ∈ Ns, 3 ≤ N) (hB : Big 5 (Ns.map (· - 1))) (hV : ∀ N ∈ Vs, 3 ≤ N) (rest rest' : List Chunk)
    (hshape : dg (d + 1) K :: rest = Vs.map (dg 3) ++ dg e J :: rest') :
    Run 1 (([], p0 + 2) :: Ns.map (dg 3) ++ dg 2 2 :: dg 3 (m + 3) :: dg d K :: rest)
      (([], 2) :: dg 1 (p0 + 2 + 5 * 4 ^ Ns.length) :: (sub 5 (Ns.map (· - 1))).map (dg 0) ++
        ([], m + 2) :: (Vs.map (· - 1)).map (dg 0) ++ dg (e + 1) J :: rest') := by
  have L : (Ns.map (· - 1)).length = Ns.length := by simp
  have e3 : dg 3 (m + 3) = ([false, true, false, true], m + 1) := by simp [dg, sep, off]
  rw [e3]
  have s0 := start2 p0 Ns hN [false, true, false, true] (m + 1) (dg d K :: rest)
  have v0 := visitX false (X := ([false, true, false, true, false, true, false, true], m + 1) :: dg d K :: rest)
    (Y := ([false], 1) :: ([false], m + 2) :: dg (d + 1) K :: rest)
    (fun p ts => by
      have g := inc_rule hd K hK p (ts ++ [(1, m)]) rest
      simp only [leadOf, stdL, carryA, outA, List.flatMap_append, List.flatMap_cons, List.flatMap_nil] at g ⊢
      simpa [wA, outA1] using g)
    (j := 0) (by omega) hB (p0 + 1)
  rw [hshape] at v0
  have v1 := visit (rule_0 0) (j := 1) (by omega) hB (p0 + 1 + 4 ^ Ns.length)
    (([false], m + 2) :: Vs.map (dg 3) ++ dg e J :: rest')
  have v1' := Run.merge (a := ([], p0 + 1 + 4 ^ Ns.length + 2 + 4 ^ (Ns.map (· - 1)).length) ::
    (sub 2 (Ns.map (· - 1))).map (dg 0)) (by simpa using v1)
  have v2 := visit (rule_0110 (m + 2)) (j := 2) (by omega) hB (p0 + 1 + 2 * 4 ^ Ns.length) (Vs.map (dg 3) ++ dg e J :: rest')
  have v3 := visit (rule_000 (m + 2)) (j := 3) (by omega) hB (p0 + 1 + 3 * 4 ^ Ns.length) (Vs.map (dg 3) ++ dg e J :: rest')
  have v4 := visitX true (X := ([false, true], m + 2) :: Vs.map (dg 3) ++ dg e J :: rest')
    (Y := ([], m + 2) :: (Vs.map (· - 1)).map (dg 0) ++ dg (e + 1) J :: rest')
    (fun p ts => by simpa [leadOf] using i_rule he J hJ (m + 1) Vs hV rest' p ts)
    (j := 4) (by omega) hB (p0 + 1 + 4 * 4 ^ Ns.length)
  rw [L] at v0 v1' v2 v3 v4
  simp only [ite_true, Bool.false_eq_true, ite_false] at v0 v4
  have gl := run1 (g_L (p0 + 4 * 4 ^ Ns.length + 4 ^ Ns.length)
    ((sub 5 (Ns.map (· - 1))).map (dg 0) ++ ([], m + 2) :: (Vs.map (· - 1)).map (dg 0) ++ dg (e + 1) J :: rest'))
  have t := (((((s0.tr v0 (by simp)).tr v1' (by simp; omega)).tr v2 (by simp; omega)).tr v3 (by simp; omega)).tr v4
    (by simp; omega)).tr gl (by simp; omega)
  simp only [List.cons_append, List.append_assoc] at t ⊢
  refine (t.le (d := 1) (by omega)).to ?_
  simp only [dg, sep, off]
  have e : p0 + 4 * 4 ^ Ns.length + 4 ^ Ns.length + 1 = p0 + 2 + 5 * 4 ^ Ns.length - 1 := by omega
  rw [e]
  simpa using Eqv.rfl

/-- A visit with one more digit at the bottom (digit `d0 ≤ 1`, timer `B`): it counts `4^(n+1) - 1 - d0` times. -/
theorem visitB {X Y : List Chunk} (b : Bool)
    (hW : ∀ (p : Nat) (ts : List (Nat × Nat)),
      ∃ n, 0 < n ∧ steps n (tape (([], p + 2) :: carryA ts ++ X)) = some (tape (leadOf b p ts ++ Y)))
    {d0 : Nat} (hd0 : d0 ≤ 1) {j : Nat} (hj : j < 5) {Ms : List Nat} (hB : Big 5 Ms) {B : Nat}
    (hBB : 4 ^ Ms.length + 2 ≤ B) (a : Nat) :
    Run 1 (([], a + 2) :: dg d0 B :: (sub j Ms).map (dg 0) ++ X)
      ((if b then ([true, false, true, false], a + 1 + (4 ^ (Ms.length + 1) - d0))
        else ([], a + 2 + (4 ^ (Ms.length + 1) - d0))) ::
        dg 0 (B - 4 ^ Ms.length) :: (sub (j + 1) Ms).map (dg 0) ++ Y) := by
  have f := fill (sub j Ms) (fillOk_sub hj Ms hB)
  rw [sub_length] at f
  have hp : 1 ≤ 4 ^ Ms.length := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ^ (Ms.length + 1) = 4 * 4 ^ Ms.length := by rw [Nat.pow_succ]; omega
  have c := count (d := d0) (t := 4 ^ (Ms.length + 1) - 1 - d0) (w := 4 ^ Ms.length - 1) (N := B) (by omega) f
    (by rw [h4]; omega) (by omega)
  rw [show (d0 + (4 ^ (Ms.length + 1) - 1 - d0)) % 4 = 3 by rw [h4]; omega] at c
  have r1 := (c.run a X).le (Nat.zero_le _)
  have hge0 := fill_ge hj Ms hB
  have hge : ∀ N ∈ (B - (4 ^ Ms.length - 1)) :: fillN (sub j Ms), 3 ≤ N := by
    intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx; omega; exact hge0 x hx
  have e1 : dg 3 (B - (4 ^ Ms.length - 1)) :: (fillN (sub j Ms)).map (dg 3) =
      ((B - (4 ^ Ms.length - 1)) :: fillN (sub j Ms)).map (dg 3) := rfl
  rw [e1, car_eq _ hge] at r1
  obtain ⟨n, hn, g⟩ := hW (a + (4 ^ (Ms.length + 1) - 1 - d0)) (car ((B - (4 ^ Ms.length - 1)) :: fillN (sub j Ms)))
  rw [show a + (4 ^ (Ms.length + 1) - 1 - d0) + 2 = a + 2 + (4 ^ (Ms.length + 1) - 1 - d0) by omega] at g
  have r2 : Run 1 _ _ := ⟨n, hn, g⟩
  have r := r1.trans r2
  have o := out_eq _ hge
  simp only [List.map_cons] at o
  cases b
  · simp only [leadOf, stdL, o, fill_sub hj Ms hB] at r
    rw [show a + (4 ^ (Ms.length + 1) - 1 - d0) + 3 = a + 2 + (4 ^ (Ms.length + 1) - d0) by omega,
      show B - (4 ^ Ms.length - 1) - 1 = B - 4 ^ Ms.length by omega] at r
    simpa using r
  · simp only [leadOf, H175626.rotL, o, fill_sub hj Ms hB] at r
    rw [show a + (4 ^ (Ms.length + 1) - 1 - d0) + 2 = a + 1 + (4 ^ (Ms.length + 1) - d0) by omega,
      show B - (4 ^ Ms.length - 1) - 1 = B - 4 ^ Ms.length by omega] at r
    simpa using r

/-- **Fusion T3 at the top (first near 10^5142 steps).** As T3, but the digit 3 above `p` is the top digit and the end word
is `01`: the first carry runs into the end (an overflow inside the fusion) and makes a new lowest digit; the fused pair
becomes the internal end `01`, which the last carry turns into one digit 0 with timer `m + 3` (rule `I_end`). -/
theorem fuseTop0 (p0 m : Nat) (Ns : List Nat) (hN : ∀ N ∈ Ns, 3 ≤ N) (hB : Big 5 (Ns.map (· - 1)))
    (hp : 3 * 4 ^ Ns.length ≤ p0) :
    Run 1 (([], p0 + 2) :: Ns.map (dg 3) ++ dg 2 2 :: dg 3 (m + 3) :: [([false, true], 0)])
      (([], 16 * 4 ^ Ns.length + 1) :: dg 0 (p0 + 2 - 3 * 4 ^ Ns.length) :: (sub 5 (Ns.map (· - 1))).map (dg 0) ++
        dg 0 (m + 3) :: [([false, true], 0)]) := by
  have L : (Ns.map (· - 1)).length = Ns.length := by simp
  have e3 : dg 3 (m + 3) = ([false, true, false, true], m + 1) := by simp [dg, sep, off]
  rw [e3]
  have X1 : 1 ≤ 4 ^ Ns.length := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ^ (Ns.length + 1) = 4 * 4 ^ Ns.length := by rw [Nat.pow_succ]; omega
  have s0 := start2 p0 Ns hN [false, true, false, true] (m + 1) [([false, true], 0)]
  have v0 := visitX true (X := ([false, true, false, true, false, true, false, true], m + 1) :: [([false, true], 0)])
    (Y := ([false], 1) :: ([false], m + 2) :: [([false, true], 0)])
    (fun p ts => by
      have g := g_E_01 p (ts ++ [(1, m)])
      simp only [leadOf, H175626.rotL, carryA, outA, List.flatMap_append, List.flatMap_cons, List.flatMap_nil] at g ⊢
      simpa [wA, outA1] using g)
    (j := 0) (by omega) hB (p0 + 1)
  simp only [ite_true] at v0
  rw [L] at v0
  have gl := run1 (g_L (p0 + 4 ^ Ns.length)
    ((sub 1 (Ns.map (· - 1))).map (dg 0) ++ ([false], 1) :: ([false], m + 2) :: [([false, true], 0)]))
  have eB : ([false, true, true], p0 + 4 ^ Ns.length + 1) = dg 1 (p0 + 2 + 4 ^ Ns.length) := by
    simp [dg, sep, off]; omega
  rw [eB] at gl
  have vA := visitB false (X := ([false], 1) :: ([false], m + 2) :: [([false, true], 0)])
    (Y := [([false, true, true], 0)] ++ ([false], m + 2) :: [([false, true], 0)])
    (fun p ts => by simpa [leadOf] using g_T_0 p 0 ts (([false], m + 2) :: [([false, true], 0)]))
    (d0 := 1) (by omega) (j := 1) (by omega) hB (B := p0 + 2 + 4 ^ Ns.length) (by rw [L]; omega) 0
  simp only [Bool.false_eq_true, ite_false, L] at vA
  have vA' := Run.merge (a := ([], 0 + 2 + (4 ^ (Ns.length + 1) - 1)) :: dg 0 (p0 + 2 + 4 ^ Ns.length - 4 ^ Ns.length) ::
    (sub 2 (Ns.map (· - 1))).map (dg 0)) (by simpa using vA)
  have vB := visitB false (X := ([false, true, true, false], m + 2) :: [([false, true], 0)])
    (Y := [([false, false, false], m + 2)] ++ [([false, true], 0)])
    (fun p ts => by simpa [leadOf] using g_T_0110 p (m + 2) ts [([false, true], 0)])
    (d0 := 0) (by omega) (j := 2) (by omega) hB (B := p0 + 2) (by rw [L]; omega) (4 * 4 ^ Ns.length - 1)
  have vC := visitB false (X := ([false, false, false], m + 2) :: [([false, true], 0)])
    (Y := [([false, true], m + 2)] ++ [([false, true], 0)])
    (fun p ts => by simpa [leadOf] using g_T_000 p (m + 2) ts [([false, true], 0)])
    (d0 := 0) (by omega) (j := 3) (by omega) hB (B := p0 + 2 - 4 ^ Ns.length) (by rw [L]; omega)
    (8 * 4 ^ Ns.length - 1)
  have vD := visitB false (X := ([false, true], m + 2) :: [([false, true], 0)])
    (Y := [([false], m + 3)] ++ [([false, true], 0)])
    (fun p ts => by simpa [leadOf, carryB, outB] using g_I_end p (m + 1) ts [])
    (d0 := 0) (by omega) (j := 4) (by omega) hB (B := p0 + 2 - 2 * 4 ^ Ns.length) (by rw [L]; omega)
    (12 * 4 ^ Ns.length - 1)
  simp only [Bool.false_eq_true, ite_false, L] at vB vC vD
  have t := (((((s0.tr v0 (by simp)).tr gl (by simp; omega)).tr vA' (by simp)).tr vB (by simp [h4]; omega)).tr vC
    (by simp [h4]; omega)).tr vD (by simp [h4]; refine ⟨by omega, ?_⟩; congr 1; omega)
  simp only [List.cons_append, List.append_assoc] at t ⊢
  refine (t.le (d := 1) (by omega)).to ?_
  rw [show 12 * 4 ^ Ns.length - 1 + 2 + (4 ^ (Ns.length + 1) - 0) = 16 * 4 ^ Ns.length + 1 by rw [h4]; omega,
    show p0 + 2 - 2 * 4 ^ Ns.length - 4 ^ Ns.length = p0 + 2 - 3 * 4 ^ Ns.length by omega]
  simpa [dg, sep, off] using Eqv.rfl

/-- **Fusion T3 at the top, with `k ≥ 1` digits 3 above.** The first carry runs through them into the end `01` (an
overflow inside the fusion); the last carry turns at the lowest of them (rule `I_0`). -/
theorem fuseTop1 (p0 m U : Nat) (Ns Us : List Nat) (hN : ∀ N ∈ Ns, 3 ≤ N) (hB : Big 5 (Ns.map (· - 1)))
    (hp : 3 * 4 ^ Ns.length ≤ p0) (hU : 3 ≤ U) (hUs : ∀ N ∈ Us, 3 ≤ N) :
    Run 1 (([], p0 + 2) :: Ns.map (dg 3) ++ dg 2 2 :: dg 3 (m + 3) :: (U :: Us).map (dg 3) ++ [([false, true], 0)])
      (([], 2) :: dg 1 (16 * 4 ^ Ns.length) :: dg 0 (p0 + 2 - 3 * 4 ^ Ns.length) ::
        (sub 5 (Ns.map (· - 1))).map (dg 0) ++
        ([], m + 2) :: dg 1 (U - 1) :: (Us.map (· - 1)).map (dg 0) ++ [([false, true], 0)]) := by
  have L : (Ns.map (· - 1)).length = Ns.length := by simp
  have e3 : dg 3 (m + 3) = ([false, true, false, true], m + 1) := by simp [dg, sep, off]
  rw [e3]
  have hUU : ∀ N ∈ U :: Us, 3 ≤ N := by
    intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact hU; exact hUs x hx
  have X1 : 1 ≤ 4 ^ Ns.length := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ^ (Ns.length + 1) = 4 * 4 ^ Ns.length := by rw [Nat.pow_succ]; omega
  have s0 := start2 p0 Ns hN [false, true, false, true] (m + 1) ((U :: Us).map (dg 3) ++ [([false, true], 0)])
  have v0 := visitX true (X := ([false, true, false, true, false, true, false, true], m + 1) ::
      (U :: Us).map (dg 3) ++ [([false, true], 0)])
    (Y := ([false], 1) :: ([false], m + 2) :: dg 0 (U - 1) :: ((Us.map (· - 1)).map (dg 0) ++ [([false, true], 0)]))
    (fun p ts => by
      have g := g_E_01 p (ts ++ (1, m) :: car (U :: Us))
      have o := out_eq _ hUU
      rw [car_eq _ hUU]
      simp only [outA, List.map_cons] at o
      simp only [leadOf, H175626.rotL, carryA, outA, List.flatMap_append, List.flatMap_cons] at g ⊢
      rw [o] at g
      simpa [wA, outA1] using g)
    (j := 0) (by omega) hB (p0 + 1)
  simp only [ite_true] at v0
  rw [L] at v0
  have gl := run1 (g_L (p0 + 4 ^ Ns.length)
    ((sub 1 (Ns.map (· - 1))).map (dg 0) ++ ([false], 1) :: ([false], m + 2) :: dg 0 (U - 1) :: ((Us.map (· - 1)).map (dg 0) ++ [([false, true], 0)])))
  have eB : ([false, true, true], p0 + 4 ^ Ns.length + 1) = dg 1 (p0 + 2 + 4 ^ Ns.length) := by
    simp [dg, sep, off]; omega
  rw [eB] at gl
  have vA := visitB false (X := ([false], 1) :: ([false], m + 2) :: dg 0 (U - 1) :: ((Us.map (· - 1)).map (dg 0) ++ [([false, true], 0)]))
    (Y := [([false, true, true], 0)] ++ ([false], m + 2) :: dg 0 (U - 1) :: ((Us.map (· - 1)).map (dg 0) ++ [([false, true], 0)]))
    (fun p ts => by simpa [leadOf] using g_T_0 p 0 ts (([false], m + 2) :: dg 0 (U - 1) :: ((Us.map (· - 1)).map (dg 0) ++ [([false, true], 0)])))
    (d0 := 1) (by omega) (j := 1) (by omega) hB (B := p0 + 2 + 4 ^ Ns.length) (by rw [L]; omega) 0
  simp only [Bool.false_eq_true, ite_false, L] at vA
  have vA' := Run.merge (a := ([], 0 + 2 + (4 ^ (Ns.length + 1) - 1)) :: dg 0 (p0 + 2 + 4 ^ Ns.length - 4 ^ Ns.length) ::
    (sub 2 (Ns.map (· - 1))).map (dg 0)) (by simpa using vA)
  have vB := visitB false (X := ([false, true, true, false], m + 2) :: dg 0 (U - 1) :: ((Us.map (· - 1)).map (dg 0) ++ [([false, true], 0)]))
    (Y := [([false, false, false], m + 2)] ++ dg 0 (U - 1) :: ((Us.map (· - 1)).map (dg 0) ++ [([false, true], 0)]))
    (fun p ts => by simpa [leadOf] using g_T_0110 p (m + 2) ts (dg 0 (U - 1) :: ((Us.map (· - 1)).map (dg 0) ++ [([false, true], 0)])))
    (d0 := 0) (by omega) (j := 2) (by omega) hB (B := p0 + 2) (by rw [L]; omega) (4 * 4 ^ Ns.length - 1)
  have vC := visitB false (X := ([false, false, false], m + 2) :: dg 0 (U - 1) :: ((Us.map (· - 1)).map (dg 0) ++ [([false, true], 0)]))
    (Y := [([false, true], m + 2)] ++ dg 0 (U - 1) :: ((Us.map (· - 1)).map (dg 0) ++ [([false, true], 0)]))
    (fun p ts => by simpa [leadOf] using g_T_000 p (m + 2) ts (dg 0 (U - 1) :: ((Us.map (· - 1)).map (dg 0) ++ [([false, true], 0)])))
    (d0 := 0) (by omega) (j := 3) (by omega) hB (B := p0 + 2 - 4 ^ Ns.length) (by rw [L]; omega)
    (8 * 4 ^ Ns.length - 1)
  have vD := visitB true (X := ([false, true], m + 2) :: dg 0 (U - 1) :: ((Us.map (· - 1)).map (dg 0) ++ [([false, true], 0)]))
    (Y := ([], m + 2) :: dg 1 (U - 1) :: ((Us.map (· - 1)).map (dg 0) ++ [([false, true], 0)]))
    (fun p ts => by
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hU
      have g := g_I_0 p (u + 1) (m + 1) ts [] ((Us.map (· - 1)).map (dg 0) ++ [([false, true], 0)])
      simpa [leadOf, dg, sep, off, carryB, outB, Nat.add_comm, Nat.add_left_comm] using g)
    (d0 := 0) (by omega) (j := 4) (by omega) hB (B := p0 + 2 - 2 * 4 ^ Ns.length) (by rw [L]; omega)
    (12 * 4 ^ Ns.length - 1)
  simp only [Bool.false_eq_true, ite_false, ite_true, L] at vB vC vD
  have gl2 := run1 (g_L (16 * 4 ^ Ns.length - 2)
    (dg 0 (p0 + 2 - 2 * 4 ^ Ns.length - 4 ^ Ns.length) :: (sub (4 + 1) (Ns.map (· - 1))).map (dg 0) ++
      ([], m + 2) :: dg 1 (U - 1) :: ((Us.map (· - 1)).map (dg 0) ++ [([false, true], 0)])))
  have t := ((((((s0.tr v0 (by simp)).tr gl (by simp; omega)).tr vA' (by simp)).tr vB (by simp [h4]; omega)).tr vC
    (by simp [h4]; omega)).tr vD (by simp [h4]; refine ⟨by omega, ?_⟩; congr 1; omega)).tr gl2
    (by simp [h4]; omega)
  simp only [List.cons_append, List.append_assoc] at t ⊢
  refine (t.le (d := 1) (by omega)).to ?_
  rw [show p0 + 2 - 2 * 4 ^ Ns.length - 4 ^ Ns.length = p0 + 2 - 3 * 4 ^ Ns.length by omega,
    show 16 * 4 ^ Ns.length - 2 + 1 = 16 * 4 ^ Ns.length - 1 by omega]
  simpa [dg, sep, off] using Eqv.rfl

end Q175626
