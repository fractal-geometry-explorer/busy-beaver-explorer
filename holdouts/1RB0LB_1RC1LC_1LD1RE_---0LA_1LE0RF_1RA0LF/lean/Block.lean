import Safe

/-!
# 1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF: a halt needs two arrivals at the right end while the block is broken

`Safe.lean`: a halt needs an arrival at the blank right end on a left list that is not of class `z`. Here is what has to come before it.

The **block** is there if the left list begins at the far left end with the runs 1, 2, 1, 2 (`Block`). From a configuration with the block, with
**anything** nearer to the head, any state and any letters on the right, the map runs on until the head comes to the right end, and then the list is of class
`z` (`next_ok`, `ok_of_block`, `z_of_ok`). This holds although the block may be used up and built again on the way. So:

`halts_needs_two`: **if the machine halts from blank tape, then after every moment with the block there is an arrival at the right end without the block,
and later another one on a list not of class `z`.** An arrival with the block still there does no harm.

`block_keeps`: **the block breaks only if a trip to the left comes to it in state A**. Coming in B, D or D3, with any letters on the right, the head cannot break it before it has
been at the right end.

Each proof is a closed set of configurations. It looks at the class of the left list (49 classes in the first, 22 in the second), the state, the number of ones behind the head (up to 5, then only its
parity) and the next four letters. The tables were computed as the greatest such sets; Lean checks that no rule leaves them (`closed`, `keep_closed`).
-/

namespace H111009

open TM

set_option linter.unusedSimpArgs false

/-! ## The tables -/

/-- Run lengths less one: up to 4, then only the parity. -/
def f (n : Nat) : Nat := if n ≤ 4 then n else 3 + (n + 1) % 2
/-- Ones behind the head: up to 5, then only the parity. -/
def g (m : Nat) : Nat := if m ≤ 5 then m else 4 + m % 2

/-- The tables of a closed set with `N` classes of left lists. -/
structure Tab where
  N : Nat
  /-- Class of the list with one more run. Class 0 is the empty list. -/
  cls : Array (Array Nat)
  /-- Bit `32 s + w`: state and letters allowed for a trip to the left. -/
  left : Array Nat
  /-- Bit `32 (7 m + s) + w`: the same for a trip to the right. -/
  right : Array Nat

def Tab.T (tb : Tab) (q n : Nat) : Nat := (tb.cls.getD q #[]).getD (f n) 4

def Tab.cl (tb : Tab) : List Nat → Nat
  | [] => 0
  | n :: L => tb.T (tb.cl L) n

/-- The first `k` letters as a number. -/
def code : Nat → List Lt → Nat
  | 0, _ => 1
  | _ + 1, [] => 1
  | k + 1, .a :: R => 2 * code k R
  | k + 1, .b :: R => 2 * code k R + 1

def ixL : LS → Nat | .A => 0 | .B => 1 | .D => 2 | .D3 => 3
def ixR : RS → Nat | .A => 0 | .B => 1 | .C => 2 | .E => 3 | .F4 => 4 | .F5 => 5 | .F6 => 6

def Tab.okL (tb : Tab) (q : Nat) (s : LS) (R : List Lt) : Bool := (tb.left.getD q 0).testBit (32 * ixL s + code 4 R)
def Tab.okR (tb : Tab) (q : Nat) (s : RS) (m : Nat) (R : List Lt) : Bool := (tb.right.getD q 0).testBit (32 * (7 * g m + ixR s) + code 4 R)

/-- The closed set. -/
def Tab.Ok (tb : Tab) : Two → Prop
  | .l s L R => tb.okL (tb.cl L) s R = true
  | .r s m L R => tb.okR (tb.cl L) s m R = true

/-! ## The finite check -/

def imp (a b : Bool) : Bool := !a || b
theorem imp_iff {a b : Bool} : imp a b = true ↔ (a = true → b = true) := by cases a <;> simp [imp]

/-- One letter of a trip to the right (where it turns, only the turn). -/
def Tab.ruleR (tb : Tab) (q m : Nat) (R : List Lt) : Bool :=
  imp (tb.okR q .A m (.a :: R)) (tb.okR q .F6 m R) && imp (tb.okR q .A m (.b :: R)) (tb.okR q .F4 m R) &&
  (imp (tb.okR q .B m (.a :: R)) (tb.okR q .E m R) && imp (tb.okR q .B m (.b :: R)) (tb.okR q .A m R)) &&
  (imp (tb.okR q .C m (.a :: R)) (tb.okR (tb.T q (m + 1)) .B 0 R) && imp (tb.okR q .C m (.b :: R)) (tb.okR q .B (m + 3) R)) &&
  imp (tb.okR q .E m (.a :: R)) (tb.okR q .F5 (m + 3) R) && imp (tb.okR q .E m (.b :: R)) (tb.okR q .A (m + 2) R) &&
  imp (tb.okR q .F4 m (.a :: R)) (tb.okL (tb.T q m) .D (.b :: R)) && imp (tb.okR q .F4 m (.b :: R)) (tb.okR (tb.T (tb.T q m) 1) .C 0 R) &&
  imp (tb.okR q .F5 m (.a :: R)) (tb.okR (tb.T q m) .C 0 R) && imp (tb.okR q .F5 m (.b :: R)) (tb.okR q .C (m + 2) R) &&
  imp (tb.okR q .F6 m (.a :: R)) (tb.okL (tb.T q m) .B R) && imp (tb.okR q .F6 m (.b :: R)) (tb.okR (tb.T q (m + 3)) .C 0 R)

/-- One run of a trip to the left; `k` stands for the length, or for half of it. -/
def Tab.ruleL (tb : Tab) (q k : Nat) (R : List Lt) : Bool :=
  imp (tb.okL (tb.T q (2 * k)) .A R) (tb.okL q .A (.a :: bs k R)) && imp (tb.okL (tb.T q (2 * k + 1)) .A R) (tb.okL q .D (bs k R)) &&
  imp (tb.okL (tb.T q 0) .B R) (tb.okL q .D (.b :: .b :: R)) &&
  imp (tb.okL (tb.T q (2 * k + 1)) .B R) (tb.okL q .A (.a :: bs k (.b :: .b :: .b :: R))) &&
  imp (tb.okL (tb.T q (2 * k + 2)) .B R) (tb.okL q .D (bs k (.b :: .b :: .b :: R))) &&
  imp (tb.okL (tb.T q 0) .D R) (tb.okL q .B R) && imp (tb.okL (tb.T q 1) .D R) (tb.okL q .A (.b :: .a :: .a :: R)) &&
  imp (tb.okL (tb.T q 2) .D R) (tb.okL q .D3 (.a :: R)) && imp (tb.okL (tb.T q (k + 3)) .D R) (tb.okR (tb.T (tb.T q k) 1) .E 0 R) &&
  imp (tb.okL (tb.T (tb.T q k) 0) .D3 R) (tb.okR (tb.T (tb.T q (k + 3)) 1) .B 0 R) && imp (tb.okL (tb.T q 1) .D3 R) (tb.okL q .A (.b :: .a :: .b :: .a :: R)) &&
  imp (tb.okL (tb.T q 2) .D3 R) (tb.okL q .D3 (.b :: .a :: R)) && imp (tb.okL (tb.T q (k + 3)) .D3 R) (tb.okR (tb.T (tb.T q k) 1) .F6 0 R)

/-- The rules on the empty list, for the letters `R`. -/
def Tab.rule0 (tb : Tab) (R : List Lt) : Bool :=
  !tb.okL 0 .D R && !tb.okL 0 .D3 R && imp (tb.okL 0 .A R) (tb.okR 0 .F5 0 R) && imp (tb.okL 0 .B R) (tb.okR (tb.T 0 0) .A 3 R) &&
  imp (tb.okL (tb.T 0 0) .D3 R) (tb.okR (tb.T (tb.T 0 2) 1) .B 0 R)

def words : Nat → List (List Lt)
  | 0 => [[]]
  | k + 1 => [] :: ((words k).map (Lt.a :: ·) ++ (words k).map (Lt.b :: ·))

theorem mem_words : ∀ (k : Nat) (R : List Lt), R.take k ∈ words k
  | 0, _ => by simp [words]
  | k + 1, [] => by simp [words]
  | k + 1, .a :: R => by simp [words, mem_words k R]
  | k + 1, .b :: R => by simp [words, mem_words k R]

/-- What Lean checks of a table. -/
structure Tab.Closed (tb : Tab) : Prop where
  right : ((List.range tb.N).all fun q => (List.range 6).all fun m => (words 4).all fun R => tb.ruleR q m R) = true
  left : ((List.range tb.N).all fun q => (List.range 5).all fun k => (words 4).all fun R => tb.ruleL q k R) = true
  empty : ((words 4).all tb.rule0) = true
  bound : (decide (0 < tb.N) && (List.range tb.N).all fun q => (List.range 5).all fun n => decide (tb.T q n < tb.N)) = true

/-! ## From the finite check to all lists -/

variable {tb : Tab}

theorem code_take : ∀ (k j : Nat) (R : List Lt), k ≤ j → code k (R.take j) = code k R
  | 0, _, _, _ => rfl
  | k + 1, 0, _, h => absurd h (by omega)
  | k + 1, j + 1, [], _ => rfl
  | k + 1, j + 1, .a :: R, h => by simp [code, code_take k j R (by omega)]
  | k + 1, j + 1, .b :: R, h => by simp [code, code_take k j R (by omega)]

theorem f_lt (n : Nat) : f n < 5 := by unfold f; split <;> omega
theorem g_lt (n : Nat) : g n < 6 := by unfold g; split <;> omega
theorem f_f (n c : Nat) : f (f n + c) = f (n + c) := by unfold f; repeat' split <;> try omega
theorem f_g (n c : Nat) : f (g n + c) = f (n + c) := by unfold f g; repeat' split <;> try omega
theorem g_g (n c : Nat) : g (g n + c) = g (n + c) := by unfold g; repeat' split <;> try omega

theorem T_f (q n c : Nat) : tb.T q (f n + c) = tb.T q (n + c) := by unfold Tab.T; rw [f_f]
theorem T_g (q n c : Nat) : tb.T q (g n + c) = tb.T q (n + c) := by unfold Tab.T; rw [f_g]
theorem okR_g (q n c : Nat) (s : RS) (R : List Lt) : tb.okR q s (g n + c) R = tb.okR q s (n + c) R := by unfold Tab.okR; rw [g_g]

theorem code_bs : ∀ (k j : Nat) (R : List Lt), code k (bs (min j k) R) = code k (bs j R)
  | 0, _, _ => rfl
  | k + 1, 0, R => by simp
  | k + 1, j + 1, R => by
    rw [Nat.succ_min_succ]
    show 2 * code k (bs (min j k) R) + 1 = 2 * code k (bs j R) + 1
    rw [code_bs k j R]

theorem code_bs_congr {R S : List Lt} : ∀ (k j : Nat), (∀ i ≤ k, code i R = code i S) → code k (bs j R) = code k (bs j S)
  | k, 0, h => h k (Nat.le_refl k)
  | 0, _ + 1, _ => rfl
  | k + 1, j + 1, h => by
    show 2 * code k (bs j R) + 1 = 2 * code k (bs j S) + 1
    rw [code_bs_congr k j fun i hi => h i (by omega)]

theorem T_lt (hc : tb.Closed) {q : Nat} (h : q < tb.N) (n : Nat) : tb.T q n < tb.N := by
  have := (Bool.and_eq_true _ _ ▸ hc.bound).2
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at this
  have := this q h (f n) (f_lt n)
  rwa [show tb.T q (f n) = tb.T q n from T_f q n 0] at this

theorem cl_lt (hc : tb.Closed) : ∀ L, tb.cl L < tb.N
  | [] => by have := (Bool.and_eq_true _ _ ▸ hc.bound).1; simpa [Tab.cl] using this
  | n :: L => T_lt hc (cl_lt hc L) n

theorem ruleR_all (hc : tb.Closed) {q : Nat} (h : q < tb.N) (m : Nat) (R : List Lt) : tb.ruleR q m R = true := by
  have := hc.right
  simp only [List.all_eq_true, List.mem_range] at this
  have := this q h (g m) (g_lt m) _ (mem_words 4 R)
  have t0 : ∀ q, tb.T q (g m) = tb.T q m := fun q => T_g q m 0
  have o0 : ∀ q s R, tb.okR q s (g m) R = tb.okR q s m R := fun q s R => okR_g q m 0 s R
  have c : ∀ k ≤ 4, code k (R.take 4) = code k R := fun k hk => code_take k 4 R hk
  simp only [Tab.ruleR, T_g, okR_g, t0, o0] at this ⊢
  simpa only [Tab.okR, Tab.okL, code, c 4 (by decide), c 3 (by decide)] using this

theorem ruleL_all (hc : tb.Closed) {q : Nat} (h : q < tb.N) (k : Nat) (R : List Lt) : tb.ruleL q k R = true := by
  have := hc.left
  simp only [List.all_eq_true, List.mem_range] at this
  have c : ∀ k ≤ 4, code k (R.take 4) = code k R := fun k hk => code_take k 4 R hk
  have h₁ := this q h (f k) (f_lt k) _ (mem_words 4 R)
  have h₂ := this q h (min k 4) (by omega) _ (mem_words 4 R)
  have t0 : ∀ q, tb.T q (f k) = tb.T q k := fun q => T_f q k 0
  have t2 : ∀ c, tb.T q (2 * min k 4 + c) = tb.T q (2 * k + c) := fun c => by
    unfold Tab.T; congr 1; unfold f; repeat' split <;> try omega
  have t2' : tb.T q (2 * min k 4) = tb.T q (2 * k) := t2 0
  have b₁ : ∀ i ≤ 4, code i (bs (min k 4) (R.take 4)) = code i (bs k R) := fun i hi => by
    rw [code_bs_congr i _ fun i' _ => c i' (by omega), ← code_bs i, ← code_bs i k R]; congr 2; omega
  have b₂ : ∀ i ≤ 4, code i (bs (min k 4) (.b :: .b :: .b :: R.take 4)) = code i (bs k (.b :: .b :: .b :: R)) := fun i hi => by
    rw [code_bs_congr (S := .b :: .b :: .b :: R) i _ fun i' _ => ?_, ← code_bs i, ← code_bs i k]
    · congr 2; omega
    · rcases i' with _ | _ | _ | i' <;> simp only [code]
      rw [c i' (by omega)]
  simp only [Tab.ruleL, Bool.and_eq_true, T_f, t0] at h₁
  simp only [Tab.ruleL, Bool.and_eq_true, t2, t2'] at h₂
  simp only [Tab.ruleL, Bool.and_eq_true]
  simp only [Tab.okR, Tab.okL, code, b₁ 4 (by decide), b₁ 3 (by decide), b₂ 4 (by decide), b₂ 3 (by decide), c 0 (by decide), c 1 (by decide), c 2 (by decide), c 4 (by decide),
    c 3 (by decide)] at h₁ h₂ ⊢
  grind

theorem rule0_all (hc : tb.Closed) (R : List Lt) : tb.rule0 R = true := by
  have := hc.empty
  simp only [List.all_eq_true] at this
  have := this _ (mem_words 4 R)
  simpa only [Tab.rule0, Tab.okR, Tab.okL, code_take 4 4 R (by decide)] using this

theorem nextL_ok (hc : tb.Closed) {s : LS} {L : List Nat} {R : List Lt} (h : tb.okL (tb.cl L) s R = true) : ∃ t, nextL s L R = some t ∧ tb.Ok t := by
  rcases L with _ | ⟨n, L⟩
  · have := rule0_all hc R
    simp only [Tab.rule0, Bool.and_eq_true, Bool.not_eq_true', imp_iff] at this
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := this
    cases s
    · exact ⟨_, rfl, h3 h⟩
    · exact ⟨_, rfl, h4 h⟩
    · exact absurd (h1.symm.trans h) (by decide)
    · exact absurd (h2.symm.trans h) (by decide)
  · have key := fun k => ruleL_all hc (cl_lt hc L) k R
    simp only [Tab.ruleL, Bool.and_eq_true, imp_iff] at key
    have h : tb.okL (tb.T (tb.cl L) n) s R = true := h
    cases s
    · obtain ⟨j, rfl | rfl⟩ := two_mul_or n
      · refine ⟨.l .A L (.a :: bs j R), ?_, ?_⟩
        · simp only [nextL, Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left j (by decide : 0 < 2)]
        · have := key j; simp only [Tab.Ok]; grind
      · refine ⟨.l .D L (bs j R), ?_, ?_⟩
        · simp only [nextL]; rw [ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]
        · have := key j; simp only [Tab.Ok]; grind
    · rcases n with _ | n
      · exact ⟨_, rfl, by have := key 0; simp only [Tab.Ok, Tab.cl]; grind⟩
      obtain ⟨j, rfl | rfl⟩ := two_mul_or n
      · refine ⟨.l .A L (.a :: bs j (.b :: .b :: .b :: R)), ?_, ?_⟩
        · simp only [nextL, Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left j (by decide : 0 < 2)]
        · have := key j; simp only [Tab.Ok]; grind
      · refine ⟨.l .D L (bs j (.b :: .b :: .b :: R)), ?_, ?_⟩
        · simp only [nextL]; rw [ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]
        · have := key j; simp only [Tab.Ok]; grind
    · rcases n with _ | _ | _ | n
      · exact ⟨_, rfl, by have := key 0; simp only [Tab.Ok, Tab.cl]; grind⟩
      · exact ⟨_, rfl, by have := key 0; simp only [Tab.Ok, Tab.cl]; grind⟩
      · exact ⟨_, rfl, by have := key 0; simp only [Tab.Ok, Tab.cl]; grind⟩
      · exact ⟨_, rfl, by have := key n; simp only [Tab.Ok, Tab.cl]; grind⟩
    · rcases n with _ | _ | _ | n
      · refine ⟨_, rfl, ?_⟩
        rcases L with _ | ⟨n, L⟩
        · have := rule0_all hc R
          simp only [Tab.rule0, Bool.and_eq_true, imp_iff] at this
          exact this.2 h
        · have := ruleL_all hc (cl_lt hc L) n R
          simp only [Tab.ruleL, Bool.and_eq_true, imp_iff] at this
          simp only [Tab.Ok, Tab.cl, glue] at h ⊢; grind
      · exact ⟨_, rfl, by have := key 0; simp only [Tab.Ok, Tab.cl]; grind⟩
      · exact ⟨_, rfl, by have := key 0; simp only [Tab.Ok, Tab.cl]; grind⟩
      · exact ⟨_, rfl, by have := key n; simp only [Tab.Ok, Tab.cl]; grind⟩

/-- **No rule leaves the set**, and none of its configurations is a halt, until the head stands at the right end. -/
theorem next_ok (hc : tb.Closed) {t : Two} (h : tb.Ok t) (hr : ∀ s m L, t ≠ .r s m L []) : ∃ t', next t = some t' ∧ tb.Ok t' := by
  rcases t with ⟨s, m, L, _ | ⟨x, R⟩⟩ | ⟨s, L, R⟩
  · exact absurd rfl (hr s m L)
  · have key := ruleR_all hc (cl_lt hc L) m R
    simp only [Tab.ruleR, Bool.and_eq_true, imp_iff] at key
    have h : tb.okR (tb.cl L) s m (x :: R) = true := h
    cases s <;> cases x <;> first
      | exact ⟨_, rfl, by simp only [Tab.Ok, Tab.cl]; grind⟩
      | exact nextL_ok hc (L := m :: L) (by simp only [Tab.cl]; grind)
  · exact nextL_ok hc h

/-! ## The first set: the way to the right end is safe -/

/-- Classes 0 to 3: that many single 1s and nothing else; 4: never allowed; 29: the block is there. -/
def tab : Tab where
  N := 49
  cls := #[
  #[1, 4, 4, 4, 4], #[2, 5, 6, 7, 8], #[3, 4, 4, 4, 4], #[4, 9, 10, 11, 12], #[4, 4, 4, 4, 4], #[13, 7, 14, 15, 8], #[16, 17, 11, 12, 12], #[17, 11, 11, 12, 12],
  #[18, 19, 20, 15, 8], #[21, 11, 11, 12, 12], #[22, 23, 11, 12, 12], #[24, 11, 11, 12, 12], #[25, 26, 27, 12, 12], #[28, 29, 29, 29, 29], #[30, 15, 14, 15, 8], #[15, 14, 15, 8, 15],
  #[24, 31, 10, 12, 12], #[32, 14, 15, 8, 15], #[33, 15, 34, 15, 8], #[35, 14, 36, 8, 15], #[37, 15, 38, 15, 8], #[24, 11, 10, 12, 12], #[16, 11, 10, 12, 12], #[39, 11, 31, 12, 12],
  #[24, 11, 10, 12, 12], #[40, 11, 10, 12, 12], #[41, 11, 9, 12, 12], #[16, 11, 42, 12, 12], #[43, 15, 34, 15, 8], #[29, 29, 29, 29, 29], #[30, 15, 34, 15, 8], #[24, 11, 11, 12, 12],
  #[17, 11, 10, 12, 12], #[30, 44, 34, 15, 8], #[45, 35, 14, 15, 8], #[36, 14, 46, 8, 15], #[46, 14, 15, 8, 15], #[30, 46, 34, 15, 8], #[30, 46, 14, 15, 8], #[21, 11, 10, 12, 12],
  #[24, 47, 10, 12, 12], #[39, 11, 48, 12, 12], #[24, 31, 11, 12, 12], #[28, 29, 29, 29, 29], #[15, 14, 15, 8, 15], #[37, 15, 34, 15, 8], #[15, 14, 15, 8, 15], #[24, 11, 11, 12, 12],
  #[22, 23, 11, 12, 12]]
  left := #[
  0x5555ddd010001110, 0x5555ddd00000000040404054, 0xe8888888e, 0xf5fe0000000e0000000000000002,
  0x0, 0xfffffffe5555ddd0, 0x2aaaaaaaa, 0xfffffffe00000000,
  0xaaaa0000f5fe00000000fffffffe, 0xe, 0xa000000fe0000000000000000, 0x0,
  0xaaaa0000f5fe0000000000000000, 0xfffffffefffffffe00000000fffffffc, 0xfffffffe, 0xfffffffefffffffefffffffe00000000,
  0xf5fe000000020000000000000000, 0xfffffffefffffffe0000000000000000, 0xf5fe000000000000000afffffffe, 0xfffffffefffffffefffffffe0000f5fe,
  0xe0000000000000002fffffffe, 0xf5fe000000000000000000000002, 0xf5fe000000000000000200000000, 0xfe,
  0xf5fe000000000000000000000000, 0xf5fe000000000000000a00000000, 0xf5fe, 0xe000000000000000200000000,
  0xf5fe00000000fffffffefffffffe, 0xfffffffefffffffefffffffefffffffe, 0xf5fe0000000000000000fffffffe, 0x2,
  0xf5fe00000000fffffffe00000000, 0xf5fe0000000a00000000fffffffe, 0xa000000fe00000000fffffffe, 0xfffffffefffffffefffffffe000000fe,
  0xfffffffefffffffefffffffe0000000e, 0xf5fe0000000200000000fffffffe, 0x200000000fffffffe, 0xf5fe00000000000000000000000e,
  0xf5fe0000000a0000000000000000, 0xf5fe0000000000000000000000fe, 0x20000000000000000, 0xfffffffefffffffe00000000fffffffe,
  0xfffffffefffffffefffffffe0000000a, 0xf5fe0000000000000002fffffffe, 0xfffffffefffffffefffffffe00000002, 0xa,
  0xa000000fe0000000000000002]
  right := #[
  0x10001110a888eee80000000000000000800080008080a880,
  0xfffffffc000077740000aaa83333b710000055542727a3005555ddd00000aaa8755577740000fafc0000bd10484a55540000a9000000eee0fffffffc000077740000aaa83333b710000055542727a3005555ddd00000aaac211177740000aaa80000bd10484a55540000a3000000ccd0fffffffc544477740000aaa83333b710000055542727a3005555ddd00000aafc20002220000000000000b710484a55540000230000005550,
  0x11100000aaac000000000000000000008800000088a0,
  0xaaa8000077740000aaa80000b510000055540000a1000000ccc00000aaa8000077740000fafc0000bd10000055540000a9000000eee00000aaa8000077740000aaa80000b510000055540000a1000000ccc00000aaa8000077740000aafc0000bd10000055540000a9000000eee00000aaa8000077740000aaa80000b510000055540000a1000000ccc00000aaa800002220000000000000bd10000055540000210000004440,
  0x0,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffe0000aaaafffffffe0000fffe7777f7fe5555ddde0000aaaafffffffefffffffe0000f5feeaeafffe8888fdfeaaaaeeee,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffefffffffe0000fdfe0000fffe8888fdfeaaaaeeee0000aaaa0000fffe0000aaaa0000f5fe1515fffe0000f5fe0000ccce,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffefffffffe0000f5fe0000fffe8888fdfeaaaaeeee,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaefffffffe0000aaaa0000fdfefffffffe0000f7fe0000ccdefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaeefffffffe0000aaaa0000f7fefffffffe0000f7fe0000dcde,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000f5fe0000fffe0000f5fe0000ccce,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaae0000fffe0000aaaa0000f5fe0000fffe0000f7fe0000ccde,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000f5fe0000fffe0000f5fe0000ccce,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaae0000fffe0000aaaa0000fdfe0000fffe0000f7fe0000ccde0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaee0000fffe0000aaaa0000f7fe0000fffe0000f7fe0000dcde,
  0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffe0000aaaafffffffefffffffe7777f7fe5555ddde,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000f5fefffffffe0000f5fe0000ccce,
  0xaaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce,
  0xaaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffe0000aaaafffffffe0000fffe7777f7fe5555ddde,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaae0000fdfefffffffe0000fdfe0000ccee,
  0xaaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000f5fefffffffe0000f5fe0000ccce,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000f5fe0000fffe0000f5fe0000ccce,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaae0000fdfe0000fffe0000fdfe0000ccee,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000f5fe0000fffe0000f5fe0000ccce,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000f5fe0000fffe0000f5fe0000ccce,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffefffffffe0000fdfefffffffe8888fdfeaaaaeeee,
  0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffe,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000ccce,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000f5fe0000fffe0000f5fe0000ccce,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffefffffffe0000fdfe0000fffe8888fdfeaaaaeeee,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000ccce,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaefffffffe0000aaaa0000f5fefffffffe0000f7fe0000ccde,
  0xaaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe,
  0xaaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000ccce,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000f5fefffffffe0000f5fe0000ccce,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000f5fe0000fffe0000f5fe0000ccce,
  0xfffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffe0000aaaafffffffefffffffe7777f7fe5555ddde,
  0xaaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000ccce,
  0xaaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000f5fe0000fffe0000f5fe0000ccce,
  0xaaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000fafe0000fdfe0000fffe0000fdfe0000eeee0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaaa0000fffe0000aaaa0000fdfe0000fffe0000f5fe0000ccce0000aaae0000fffe0000aaaa0000f5fe0000fffe0000f7fe0000ccde]

theorem closed : tab.Closed := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## The block -/

/-- The list begins at the far left end with the runs 1, 2, 1, 2 (lengths less one, nearest first). -/
def Block (L : List Nat) : Prop := ∃ K, L = K ++ [1, 0, 1, 0]

def Two.left : Two → List Nat
  | .l _ L _ => L
  | .r _ _ L _ => L

theorem table_full : ((List.range 5).all fun n => decide (tab.T 29 n = 29)) && ((words 4).all fun R =>
    ([LS.A, .B, .D, .D3].all fun s => tab.okL 29 s R) && [RS.A, .B, .C, .E, .F4, .F5, .F6].all fun s => (List.range 6).all fun m => tab.okR 29 s m R) = true := by
  decide +kernel

theorem cl_block {L : List Nat} (h : Block L) : tab.cl L = 29 := by
  obtain ⟨K, rfl⟩ := h
  have := table_full
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at this
  induction K with
  | nil => decide
  | cons n K ih => show tab.T (tab.cl (K ++ [1, 0, 1, 0])) n = _; rw [ih]; exact (T_f _ n 0).symm.trans (this.1 (f n) (f_lt n))

/-- **With the block, everything is in the set**: any state, anything between the block and the head, any letters. -/
theorem ok_of_block {t : Two} (h : Block t.left) : tab.Ok t := by
  have := table_full
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at this
  rcases t with ⟨s, m, L, R⟩ | ⟨s, L, R⟩ <;> replace h : Block L := h
  · show tab.okR (tab.cl L) s m R = true
    rw [cl_block h, ← show tab.okR 29 s (g m) (R.take 4) = tab.okR 29 s m R by
      rw [show tab.okR _ s (g m) _ = tab.okR _ s m _ from okR_g _ m 0 s _]; simp only [Tab.okR, code_take 4 4 R (by decide)]]
    exact (this.2 _ (mem_words 4 R)).2 s (by cases s <;> simp) _ (g_lt m)
  · show tab.okL (tab.cl L) s R = true
    rw [cl_block h, ← show tab.okL 29 s (R.take 4) = tab.okL 29 s R by simp only [Tab.okL, code_take 4 4 R (by decide)]]
    exact (this.2 _ (mem_words 4 R)).1 s (by cases s <;> simp)

theorem table_z : ((List.range 49).all fun q => (List.range 5).all fun n => decide (4 < q → 4 < tab.T q n)) &&
    (decide (tab.T 0 0 = 1 ∧ tab.T 1 0 = 2 ∧ tab.T 2 0 = 3 ∧ tab.T 3 0 = 4) && ((List.range 5).all fun n => decide (tab.T 4 n = 4) && decide (0 < n → tab.T 0 n = 4 ∧ tab.T 2 n = 4 ∧ 4 < tab.T 1 n ∧ 4 < tab.T 3 n))) &&
    ((List.range 5).all fun q => [RS.A, .B, .C, .E, .F4, .F5, .F6].all fun s => (List.range 6).all fun m => !tab.okR q s m []) = true := by
  decide +kernel

theorem cls_cl : ∀ L, (tab.cl L = 0 → L = []) ∧ (tab.cl L = 1 → cls L = .b) ∧ (tab.cl L = 2 → cls L = .d) ∧ (tab.cl L = 3 → cls L = .b) ∧ (4 < tab.cl L → cls L = .z)
  | [] => by decide
  | n :: L => by
    have ih := cls_cl L
    have := table_z
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at this
    obtain ⟨⟨h1, ⟨⟨a0, a1, a2, a3⟩, h2⟩⟩, -⟩ := this
    have up := h1 _ (cl_lt closed L) (f n) (f_lt n)
    have h2 := h2 (f n) (f_lt n)
    have e : ∀ q, tab.T q (f n) = tab.T q n := fun q => T_f q n 0
    have p : 0 < f n ↔ 0 < n := by unfold f; split <;> omega
    simp only [e, p] at up h2
    show (tab.T (tab.cl L) n = 0 → _) ∧ (tab.T (tab.cl L) n = 1 → (cls L).add n = _) ∧ (tab.T (tab.cl L) n = 2 → (cls L).add n = _) ∧ (tab.T (tab.cl L) n = 3 → (cls L).add n = _) ∧ (4 < tab.T (tab.cl L) n → (cls L).add n = _)
    have : tab.cl L = 0 ∨ tab.cl L = 1 ∨ tab.cl L = 2 ∨ tab.cl L = 3 ∨ tab.cl L = 4 ∨ 4 < tab.cl L := by omega
    rcases this with h | h | h | h | h | h
    · have hL := ih.1 h; subst hL
      rw [h]; rcases n with _ | n
      · rw [a0]; decide
      · have := h2.2 (by omega); omega
    · rw [h, ih.2.1 h]; rcases n with _ | n
      · rw [a1]; simp [Cls.add]
      · have := h2.2 (by omega); simp [Cls.add]; omega
    · rw [h, ih.2.2.1 h]; rcases n with _ | n
      · rw [a2]; simp [Cls.add]
      · have := h2.2 (by omega); omega
    · rw [h, ih.2.2.2.1 h]; rcases n with _ | n
      · rw [a3]; simp
      · have := h2.2 (by omega); simp [Cls.add]; omega
    · rw [h]; omega
    · rw [ih.2.2.2.2 h]; have := up h; simp [Cls.add]; omega

/-- In the set, the head comes to the right end only on a list of class `z`. -/
theorem z_of_ok {s : RS} {m : Nat} {L : List Nat} (h : tab.Ok (.r s m L [])) : cls L = .z := by
  refine (cls_cl L).2.2.2.2 (Decidable.byContradiction fun hq => ?_)
  have := table_z
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_true_eq] at this
  have := this.2 (tab.cl L) (by omega) s (by cases s <;> simp) _ (g_lt m)
  rw [show tab.okR _ s (g m) _ = tab.okR _ s m _ from okR_g _ m 0 s _] at this
  exact absurd (this.symm.trans h) (by decide)

/-- At the right end the block stays. -/
theorem block_right_end {s : RS} {m : Nat} {L : List Nat} (h : Block L) : ∃ t, next (.r s m L []) = some t ∧ Block t.left := by
  obtain ⟨K, rfl⟩ := h
  cases s <;> exact ⟨_, rfl, by simp only [Two.left, ← List.cons_append]; exact ⟨_, rfl⟩⟩

/-- **A halt needs two bad arrivals at the right end.** The last one, at rule `n`, is on a list not of class `z`. After every earlier moment `k` with the
block there is another one before it, at rule `j`, without the block. -/
theorem halts_needs_two (h : HaltsFromBlank) : ∃ n s m L, orbit next start n = some (.r s m L []) ∧ cls L ≠ .z ∧
    ∀ k t, k ≤ n → orbit next start k = some t → Block t.left →
      ∃ j s m L, k ≤ j ∧ j < n ∧ orbit next start j = some (.r s m L []) ∧ ¬Block L := by
  obtain ⟨n, s, m, L, hn, hz⟩ := halts_needs h
  refine ⟨n, s, m, L, hn, hz, fun k t hk ht hb => Classical.byContradiction fun hno => hz ?_⟩
  have all : ∀ i, k + i ≤ n → ∃ t, orbit next start (k + i) = some t ∧ tab.Ok t := fun i => by
    induction i with
    | zero => exact fun _ => ⟨t, ht, ok_of_block hb⟩
    | succ i ih =>
      intro hi
      obtain ⟨u, hu, ok⟩ := ih (by omega)
      have go : ∃ t', next u = some t' ∧ tab.Ok t' := by
        by_cases hr : ∀ s m L, u ≠ .r s m L []
        · exact next_ok closed ok hr
        · simp only [Classical.not_forall, Decidable.not_not] at hr
          obtain ⟨s, m, L, rfl⟩ := hr
          have hB : Block L := Classical.byContradiction fun hB => hno ⟨k + i, s, m, L, by omega, by omega, hu, hB⟩
          obtain ⟨t', e, b⟩ := block_right_end (s := s) (m := m) hB
          exact ⟨t', e, ok_of_block b⟩
      obtain ⟨t', e, ok'⟩ := go
      exact ⟨t', by show (orbit next start (k + i)).bind next = _; rw [hu]; exact e, ok'⟩
  obtain ⟨u, hu, ok⟩ := all (n - k) (by omega)
  rw [show k + (n - k) = n by omega, hn] at hu
  cases hu
  exact z_of_ok ok

/-! ## The second set: what can break the block -/

/-- Class 0 to 3: that many runs, as in the block; 4: never allowed; 5 and more: the block is there. -/
def keep : Tab where
  N := 22
  cls := #[
  #[1, 4, 4, 4, 4], #[4, 2, 4, 4, 4], #[3, 4, 4, 4, 4], #[4, 5, 4, 4, 4], #[4, 4, 4, 4, 4], #[6, 7, 6, 7, 8], #[9, 7, 6, 7, 8], #[7, 6, 7, 8, 7],
  #[10, 11, 12, 7, 8], #[9, 7, 13, 7, 8], #[14, 7, 13, 7, 8], #[15, 6, 16, 8, 7], #[17, 7, 18, 7, 8], #[19, 15, 6, 7, 8], #[9, 20, 13, 7, 8], #[16, 6, 21, 8, 7],
  #[21, 6, 7, 8, 7], #[9, 21, 13, 7, 8], #[9, 21, 6, 7, 8], #[17, 7, 13, 7, 8], #[7, 6, 7, 8, 7], #[7, 6, 7, 8, 7]]
  left := #[
  0xe1000ddde, 0xe00000000404040fe, 0xfffffffe0000000e, 0xfffffffe0000000000000002,
  0x0, 0xfffffffe, 0xfffffffe, 0xfffffffefffffffefffffffe00000000,
  0xaaaa0000f5fe00000000fffffffe, 0xf5fe0000000000000000fffffffe, 0xf5fe000000000000000afffffffe, 0xfffffffefffffffefffffffe0000f5fe,
  0xe0000000000000002fffffffe, 0xa000000fe00000000fffffffe, 0xf5fe0000000a00000000fffffffe, 0xfffffffefffffffefffffffe000000fe,
  0xfffffffefffffffefffffffe0000000e, 0xf5fe0000000200000000fffffffe, 0x200000000fffffffe, 0xf5fe0000000000000002fffffffe,
  0xfffffffefffffffefffffffe0000000a, 0xfffffffefffffffefffffffe00000002]
  right := #[
  0x20000888a00000002000040ee0000aaaa000054fe0000000e000000020000888a00000002000040ee0000aaaa000054fe0000000e000000020000888a00000002000040ee0000aaaa000054fe0000000e000000020000888a00000002000040ee0000aaaa000054fe0000000e000000020000888a00000002000040ee0000aaaa000054fe0000000e000000021000ddde0000888e000040ee0000aaaa0000dcfe000080ae,
  0x20000888a00000002000040ee0000aaaa000054fe0000000e000000020000888a00000002000040ee0000aaaa000054fe0000000e000000020000888a00000002000040ee0000aaaa000054fe0000000e000000020000888a00000002000040ee0000aaaa000054fe0000000e555555560000ccce00000002000040ee0000aaaa020256fe1111111e000000020000888a00000002000040ee4040fffe000054fe0000000e,
  0x20000888a00000002000040ee0000aaaa000054fe0000000e000000020000888a00000002000040ee0000aaaa000054fe0000000e000000020000888a00000002000040ee0000aaaa000054fe0000000e000000020000888a00000002000040ee0000aaaa000054fe0000000e000000020000888a00000002000040ee0000aaaa000054fe0000000e000000020000dddefffffffe000040ee0000aaaa8888dcfeaaaaaaae,
  0x20000888a00000002000040ee0000aaaa000054fe0000000e000000020000888a00000002000040ee0000aaaa000054fe0000000e000000020000888a00000002000040ee0000aaaa000054fe0000000e000000020000888a00000002000040ee0000aaaa000054fe0000000e000000025555ddde0000aaaa000040ee0000aaaa0000d4fe0000888e000000020000888a00000002000040ee0000fffe000054fe0000000e,
  0x0,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000f5fefffffffe0000f5fe0000ccce,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000f5fefffffffe0000f5fe0000ccce,
  0xaaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaefffffffe0000aaaa0000fdfefffffffe0000f7fe0000ccdefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaeefffffffe0000aaaa0000f7fefffffffe0000f7fe0000dcde,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000ccce,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaae0000fdfefffffffe0000fdfe0000ccee,
  0xaaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000f5fefffffffe0000f5fe0000ccce,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaefffffffe0000aaaa0000f5fefffffffe0000f7fe0000ccde,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000ccce,
  0xaaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe,
  0xaaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000ccce,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000f5fefffffffe0000f5fe0000ccce,
  0xfffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000ccce,
  0xaaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe,
  0xaaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000fafe0000fdfefffffffe0000fdfe0000eeeefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe0000aaaafffffffe0000aaaa0000fdfefffffffe0000f5fe0000cccefffffffe0000fffefffffffefffffffe0000fffefffffffefffffffe]

theorem keep_closed : keep.Closed := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A list that is a part of the block or begins with it. -/
def Unbroken (L : List Nat) : Prop := L.length < 4 ∨ Block L

theorem keep_table : ((List.range 5).all fun n => ((List.range 22).all fun q => decide (4 < q → 4 < keep.T q n)) &&
    decide (keep.T 4 n = 4 ∧ (keep.T 0 n = if n = 0 then 1 else 4) ∧ (keep.T 1 n = if n = 1 then 2 else 4) ∧ (keep.T 2 n = if n = 0 then 3 else 4) ∧ (keep.T 3 n = if n = 1 then 5 else 4))) = true := by
  decide +kernel

theorem keep_cl : ∀ L, (keep.cl L = 0 → L = []) ∧ (keep.cl L = 1 → L = [0]) ∧ (keep.cl L = 2 → L = [1, 0]) ∧ (keep.cl L = 3 → L = [0, 1, 0]) ∧
    (4 < keep.cl L → Block L)
  | [] => by simp [Tab.cl]
  | n :: L => by
    have ih := keep_cl L
    have := keep_table
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at this
    obtain ⟨up, h4, h0, h1, h2, h3⟩ := this (f n) (f_lt n)
    have up := up _ (cl_lt keep_closed L)
    have e : ∀ q, keep.T q (f n) = keep.T q n := fun q => T_f q n 0
    have p0 : f n = 0 ↔ n = 0 := by unfold f; split <;> omega
    have p1 : f n = 1 ↔ n = 1 := by unfold f; split <;> omega
    simp only [e, p0, p1] at up h0 h1 h2 h3 h4
    show (keep.T (keep.cl L) n = 0 → _) ∧ (keep.T (keep.cl L) n = 1 → _) ∧ (keep.T (keep.cl L) n = 2 → _) ∧ (keep.T (keep.cl L) n = 3 → _) ∧ (4 < keep.T (keep.cl L) n → _)
    have : keep.cl L = 0 ∨ keep.cl L = 1 ∨ keep.cl L = 2 ∨ keep.cl L = 3 ∨ keep.cl L = 4 ∨ 4 < keep.cl L := by omega
    rcases this with h | h | h | h | h | h
    · rw [h, h0, ih.1 h]; by_cases hn : n = 0 <;> simp [hn]
    · rw [h, h1, ih.2.1 h]; by_cases hn : n = 1 <;> simp [hn]
    · rw [h, h2, ih.2.2.1 h]; by_cases hn : n = 0 <;> simp [hn]
    · rw [h, h3, ih.2.2.2.1 h]; by_cases hn : n = 1 <;> simp [hn]
      exact ⟨[], rfl⟩
    · rw [h, h4]; simp
    · have := up h
      obtain ⟨K, hK⟩ := ih.2.2.2.2 h
      exact ⟨by omega, by omega, by omega, by omega, fun _ => ⟨n :: K, by rw [hK]; rfl⟩⟩

theorem keep_dead : keep.left.getD 4 0 = 0 ∧ keep.right.getD 4 0 = 0 := by decide

/-- In the second set the block is not broken. -/
theorem unbroken_of_ok {t : Two} (h : keep.Ok t) : Unbroken t.left := by
  have key : ∀ L, keep.cl L ≠ 4 → Unbroken L := fun L hL => by
    have := keep_cl L
    have h' : keep.cl L = 0 ∨ keep.cl L = 1 ∨ keep.cl L = 2 ∨ keep.cl L = 3 ∨ 4 < keep.cl L := by omega
    rcases h' with h | h | h | h | h
    · rw [this.1 h]; exact .inl (by decide)
    · rw [this.2.1 h]; exact .inl (by decide)
    · rw [this.2.2.1 h]; exact .inl (by decide)
    · rw [this.2.2.2.1 h]; exact .inl (by decide)
    · exact .inr (this.2.2.2.2 h)
  rcases t with ⟨s, m, L, R⟩ | ⟨s, L, R⟩ <;> refine key L fun e => ?_
  · have h : keep.okR (keep.cl L) s m R = true := h
    simp [Tab.okR, e, keep_dead.2] at h
  · have h : keep.okL (keep.cl L) s R = true := h
    simp [Tab.okL, e, keep_dead.1] at h

/-- `n + 1` words `2, 2, 1` on the runs `1, 2, 1` (lengths less one, nearest first): the block of `n + 1` words `10110101` at the left end of the tape. -/
def blockRuns : Nat → List Nat
  | 0 => [0, 1, 1, 0, 1, 0]
  | n + 1 => 0 :: 1 :: 1 :: blockRuns n

theorem keep_enter : keep.T (keep.T (keep.T 7 1) 1) 0 = 7 ∧ ((words 4).all fun R => [LS.B, .D, .D3].all fun s => keep.okL 7 s R) = true := by
  constructor <;> decide +kernel

theorem cl_blockRuns : ∀ n, keep.cl (blockRuns n) = 7
  | 0 => by decide
  | n + 1 => by show keep.T (keep.T (keep.T (keep.cl (blockRuns n)) 1) 1) 0 = _; rw [cl_blockRuns n]; exact keep_enter.1

/-- **Only a trip from the right end can break the block.** Let a trip to the left come to a block of any length in state B, D or D3, with any letters on the right.
As long as the head does not come to the right end, the map does not halt and the block 1, 2, 1, 2 is there whenever the list has four runs or more. In the run the
block broke only on the first visit to the left end after an arrival at the right end. -/
theorem block_keeps {s : LS} (hs : s ≠ .A) (n : Nat) (R : List Lt) : ∀ i,
    (∀ k < i, ∀ s' m L, orbit next (.l s (blockRuns n) R) k ≠ some (.r s' m L [])) →
    ∃ t, orbit next (.l s (blockRuns n) R) i = some t ∧ keep.Ok t ∧ Unbroken t.left
  | 0, _ => by
    have ok : keep.Ok (.l s (blockRuns n) R) := by
      have := keep_enter.2
      simp only [List.all_eq_true] at this
      have := this _ (mem_words 4 R) s (by cases s <;> simp at hs ⊢)
      show keep.okL (keep.cl (blockRuns n)) s R = true
      rw [cl_blockRuns]; simpa only [Tab.okL, code_take 4 4 R (by decide)] using this
    exact ⟨_, rfl, ok, unbroken_of_ok ok⟩
  | i + 1, h => by
    obtain ⟨t, ht, ok, -⟩ := block_keeps hs n R i fun k hk => h k (by omega)
    obtain ⟨t', e, ok'⟩ := next_ok keep_closed ok fun s m L ht' => h i (by omega) s m L (ht' ▸ ht)
    exact ⟨t', by show (orbit next _ i).bind next = _; rw [ht]; exact e, ok', unbroken_of_ok ok'⟩

end H111009
