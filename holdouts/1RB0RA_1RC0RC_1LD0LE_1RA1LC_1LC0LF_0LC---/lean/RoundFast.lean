import Round

/-!
# The round map in one pass over the word, the counts handled in blocks

`Round.lean` proves the round `u ↦ next u` and that it takes more than `costW u 0 2` steps.  Here is a fast proved
program for it.  A round of a word of n tokens moves two counts (D-units `x`, C-calls `n`) of up to about n/3 binary
digits through all the tokens, and every token multiplies or divides them by 2.  So a token looks only at the low
digits: `run_split` says that a block of at most `b` tokens treats `n + 2^e * y` as `n`, and the high part `y` only
moves (`ups`).  `go k` uses this for blocks of 28 * 2^k tokens, cut in halves down to 28 tokens, where the low part is
a machine word.

* pass 1 (`DX`): the D-units, giving each token's kind after them;
* pass 2 (`modes`): the answers A or B, from the far end;
* pass 3 (`DN`): the C-calls, giving the new cells;
* `dec`: the new cells cut into tokens.

`far_sound`: if `far k r u` returns `some M`, the run from `rcfg (cellsW u)` does `r` rounds and at least `2^M - 1`
steps without halting.
-/

namespace H130046

open TM

/-! Counts that go through a word. -/

/-- One symbol `s` turns a count `n` into `g s n` and gives the output `o s n`; `up s e` is where the digit `e` of
the count goes. -/
class Dig (S : Type) (O : outParam Type) where
  g : S → Nat → Nat
  o : S → Nat → O
  up : S → Nat → Nat
  up_ge : ∀ s e, e ≤ up s e + 1
  up_add : ∀ s e a, 1 ≤ e → up s (e + a) = up s e + a
  big : ∀ s b n, 2 ^ (b + 1) ≤ n → 2 ^ b ≤ g s n
  split : ∀ s e n y, 1 ≤ e → 2 ≤ n → g s (n + 2 ^ e * y) = g s n + 2 ^ up s e * y ∧ o s (n + 2 ^ e * y) = o s n

section
variable {S O : Type} [Dig S O]

def last : List S → Nat → Nat
  | [], n => n
  | s :: l, n => last l (Dig.g s n)

def outs : List S → Nat → List O
  | [], _ => []
  | s :: l, n => Dig.o s n :: outs l (Dig.g s n)

def ups : List S → Nat → Nat
  | [], e => e
  | s :: l, e => ups l (Dig.up s e)

theorem last_append (l₁ l₂ : List S) (n : Nat) : last (l₁ ++ l₂) n = last l₂ (last l₁ n) := by
  induction l₁ generalizing n with
  | nil => rfl
  | cons s l ih => exact ih _

theorem outs_append (l₁ l₂ : List S) (n : Nat) : outs (l₁ ++ l₂) n = outs l₁ n ++ outs l₂ (last l₁ n) := by
  induction l₁ generalizing n with
  | nil => rfl
  | cons s l ih => simp only [List.cons_append, outs, last, ih]

theorem ups_append (l₁ l₂ : List S) (e : Nat) : ups (l₁ ++ l₂) e = ups l₂ (ups l₁ e) := by
  induction l₁ generalizing e with
  | nil => rfl
  | cons s l ih => exact ih _

theorem ups_add (l : List S) (e a : Nat) (h : l.length ≤ e) : ups l (e + a) = ups l e + a := by
  induction l generalizing e with
  | nil => rfl
  | cons s l ih =>
    simp only [List.length_cons] at h
    have := Dig.up_ge s e
    rw [ups, Dig.up_add s e a (by omega), ih _ (by omega), ups]

/-- A word of at most `b` symbols does not see the digits from `e ≥ b` on. -/
theorem run_split (l : List S) (b e n y : Nat) (hl : l.length ≤ b) (hb : b ≤ e) (hn : 2 ^ b ≤ n) :
    last l (n + 2 ^ e * y) = last l n + 2 ^ ups l e * y ∧ outs l (n + 2 ^ e * y) = outs l n := by
  induction l generalizing b e n with
  | nil => exact ⟨rfl, rfl⟩
  | cons s l ih =>
    simp only [List.length_cons] at hl
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have hp := Nat.two_pow_pos c
    obtain ⟨h1, h2⟩ := Dig.split s e n y (by omega) (by rw [Nat.pow_succ] at hn; omega)
    have := Dig.up_ge s e
    obtain ⟨h3, h4⟩ := ih c (Dig.up s e) (Dig.g s n) (by omega) (by omega) (Dig.big s c n hn)
    simp only [last, outs, ups, h1, h2, h3, h4, and_self]

/-- What a pass over some symbols leaves: the rest of the word, the count, the outputs so far (last first), and where
the digit at the block length went. -/
structure Res (S O : Type) where
  rest : List S
  n : Nat
  acc : List O
  e : Nat

@[specialize] def base : Nat → List S → Nat → List O → Nat → Res S O
  | 0, l, n, acc, e => ⟨l, n, acc, e⟩
  | _ + 1, [], n, acc, e => ⟨[], n, acc, e⟩
  | f + 1, s :: l, n, acc, e => base f l (Dig.g s n) (Dig.o s n :: acc) (Dig.up s e)

/-- `r` is the pass over the first at most `z` symbols of `l`. -/
def Good (z : Nat) (l : List S) (n : Nat) (acc : List O) (r : Res S O) : Prop :=
  ∃ l₁, l = l₁ ++ r.rest ∧ l₁.length ≤ z ∧ r.n = last l₁ n ∧ r.acc = (outs l₁ n).reverse ++ acc ∧ r.e = ups l₁ z

theorem base_good (f : Nat) (l : List S) (n : Nat) (acc : List O) (e : Nat) :
    ∃ l₁, l = l₁ ++ (base f l n acc e).rest ∧ l₁.length ≤ f ∧ (base f l n acc e).n = last l₁ n ∧
      (base f l n acc e).acc = (outs l₁ n).reverse ++ acc ∧ (base f l n acc e).e = ups l₁ e := by
  induction f generalizing l n acc e with
  | zero => exact ⟨[], rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  | succ f ih =>
    cases l with
    | nil => exact ⟨[], rfl, Nat.zero_le _, rfl, rfl, rfl⟩
    | cons s l =>
      obtain ⟨l₁, h1, h2, h3, h4, h5⟩ := ih l (Dig.g s n) (Dig.o s n :: acc) (Dig.up s e)
      refine ⟨s :: l₁, ?_, by simp only [List.length_cons]; omega, h3, ?_, h5⟩
      · rw [base, List.cons_append, ← h1]
      · rw [base, h4]; simp [outs]

/-- Block length at level `k`. -/
def sz (k : Nat) : Nat := 28 <<< k

theorem sz_succ (k : Nat) : sz (k + 1) = sz k + sz k := by
  simp only [sz, Nat.shiftLeft_eq, Nat.pow_succ]; omega

/-- Use the pass `f` over a block of `z` symbols on the low digits only. -/
@[specialize] def low (z : Nat) (f : List S → Nat → List O → Res S O) (l : List S) (n : Nat) (acc : List O) : Res S O :=
  let h := n >>> z
  if h ≤ 1 then f l n acc
  else
    let r := f l (n - (h - 1) <<< z) acc
    ⟨r.rest, r.n + (h - 1) <<< r.e, r.acc, r.e⟩

@[specialize] def go : Nat → List S → Nat → List O → Res S O
  | 0, l, n, acc => base 28 l n acc 28
  | k + 1, l, n, acc =>
    let a := low (sz k) (go k) l n acc
    let b := low (sz k) (go k) a.rest a.n a.acc
    ⟨b.rest, b.n, b.acc, a.e + b.e⟩

theorem low_good (z : Nat) (f : List S → Nat → List O → Res S O) (hf : ∀ l n acc, Good z l n acc (f l n acc))
    (l : List S) (n : Nat) (acc : List O) : Good z l n acc (low z f l n acc) := by
  unfold low
  by_cases h : n >>> z ≤ 1
  · simp only [h, ite_true]; exact hf _ _ _
  · simp only [h, ite_false]
    generalize hy : n >>> z - 1 = y
    have hle : 2 ^ z * (y + 1) ≤ n := by
      have : n >>> z = y + 1 := by omega
      rw [Nat.shiftRight_eq_div_pow] at this
      rw [← this]; exact Nat.mul_div_le _ _
    rw [Nat.mul_add, Nat.mul_one] at hle
    have hs : ∀ a, y <<< a = 2 ^ a * y := fun a => by rw [Nat.shiftLeft_eq, Nat.mul_comm]
    have hp : 2 ^ z ≤ n - y <<< z := by rw [hs]; exact Nat.le_sub_of_add_le (by rwa [Nat.add_comm])
    have hn : n = (n - y <<< z) + 2 ^ z * y := by
      rw [hs]; exact (Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right _ _) hle)).symm
    obtain ⟨l₁, h1, h2, h3, h4, h5⟩ := hf l (n - y <<< z) acc
    have hr := run_split l₁ z z (n - y <<< z) y h2 (Nat.le_refl _) hp
    rw [← hn] at hr
    refine ⟨l₁, h1, h2, ?_, ?_, h5⟩
    · show _ + y <<< _ = _
      rw [hr.1, ← h3, ← h5, hs (Res.e _)]
    · show Res.acc _ = _
      rw [hr.2, ← h4]

theorem go_good : ∀ (k : Nat) (l : List S) (n : Nat) (acc : List O), Good (sz k) l n acc (go k l n acc)
  | 0, l, n, acc => base_good 28 l n acc 28
  | k + 1, l, n, acc => by
    have ih := low_good (sz k) (go k) (go_good k)
    obtain ⟨l₁, h1, h2, h3, h4, h5⟩ := ih l n acc
    generalize ha : low (sz k) (go k) l n acc = a at *
    obtain ⟨l₂, g1, g2, g3, g4, g5⟩ := ih a.rest a.n a.acc
    have hgo : go (k + 1) l n acc = ⟨(low (sz k) (go k) a.rest a.n a.acc).rest, (low (sz k) (go k) a.rest a.n a.acc).n,
        (low (sz k) (go k) a.rest a.n a.acc).acc, a.e + (low (sz k) (go k) a.rest a.n a.acc).e⟩ := by
      rw [go, ha]
    rw [hgo]
    refine ⟨l₁ ++ l₂, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.append_assoc, ← g1, ← h1]
    · rw [List.length_append, sz_succ]; omega
    · rw [last_append, ← h3]; exact g3
    · show Res.acc _ = _
      rw [g4, h4, h3, outs_append, List.reverse_append, List.append_assoc]
    · show a.e + Res.e _ = _
      rw [ups_append, sz_succ, ups_add l₁ _ _ h2, Nat.add_comm (ups l₁ (sz k)), ups_add l₂ _ _ g2, ← h5, ← g5,
        Nat.add_comm]

/-- The whole word, block by block; `M` is the size of the largest count seen between two blocks. -/
@[specialize] def pass (k : Nat) : Nat → List S → Nat → List O → Nat → Option (Nat × List O × Nat)
  | _, [], n, acc, M => some (n, acc, M)
  | 0, _ :: _, _, _, _ => none
  | f + 1, s :: l, n, acc, M =>
    let r := low (sz k) (go k) (s :: l) n acc
    pass k f r.rest r.n r.acc (max M r.n.log2)

theorem pass_ok (k f : Nat) (l : List S) (n : Nat) (acc : List O) (M : Nat) (n' : Nat) (acc' : List O) (M' : Nat)
    (h : pass k f l n acc M = some (n', acc', M')) (C : Nat) (hM : 2 ^ M ≤ C + 1)
    (hC : ∀ l₁ l₂, l = l₁ ++ l₂ → l₂ ≠ [] → last l₁ n ≤ C) (hend : last l n ≤ C) :
    n' = last l n ∧ acc' = (outs l n).reverse ++ acc ∧ 2 ^ M' ≤ C + 1 := by
  induction f generalizing l n acc M with
  | zero =>
    cases l with
    | nil => simp only [pass, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, hM⟩
    | cons s l => simp [pass] at h
  | succ f ih =>
    cases l with
    | nil => simp only [pass, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, hM⟩
    | cons s l =>
      rw [pass] at h
      obtain ⟨l₁, h1, _, h3, h4, _⟩ := low_good (sz k) (go k) (go_good k) (s :: l) n acc
      generalize low (sz k) (go k) (s :: l) n acc = r at *
      have hrn : r.n ≤ C := by
        rw [h3]
        by_cases hr : r.rest = []
        · rw [hr, List.append_nil] at h1; rw [← h1]; exact hend
        · exact hC _ _ h1 hr
      have hM2 : 2 ^ max M r.n.log2 ≤ C + 1 := by
        rcases Nat.le_total M r.n.log2 with h | h
        · rw [Nat.max_eq_right h]
          by_cases h0 : r.n = 0
          · rw [h0]; simp
          · exact Nat.le_succ_of_le (Nat.le_trans (Nat.log2_self_le h0) hrn)
        · rw [Nat.max_eq_left h]; exact hM
      obtain ⟨e1, e2, e3⟩ := ih r.rest r.n r.acc _ h hM2
        (fun a b hab hb => by
          have := hC (l₁ ++ a) b (by rw [h1, hab, List.append_assoc]) hb
          rwa [last_append, ← h3] at this)
        (by rw [h1, last_append, ← h3] at hend; exact hend)
      refine ⟨?_, ?_, e3⟩
      · rw [e1, h1, last_append, ← h3]
      · rw [e2, h4, h1, outs_append, List.reverse_append, List.append_assoc, ← h3]
end

/-! Pass 1: the D-units. -/

/-- A token after the D-units: V, K-like or Q-like. -/
inductive P where
  | v | k | q
  deriving DecidableEq

theorem pow_split (e y : Nat) (h : 1 ≤ e) : ∃ z, 2 ^ e * y = 2 * z ∧ 2 ^ (e - 1) * y = z ∧ 2 ^ (e + 1) * y = 4 * z := by
  obtain ⟨c, rfl⟩ : ∃ c, e = c + 1 := ⟨e - 1, by omega⟩
  refine ⟨2 ^ c * y, ?_, rfl, ?_⟩
  · rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm]
  · rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc _ 2 2, Nat.mul_right_comm, Nat.mul_comm]

instance DX : Dig Tok P where
  g
    | .V, x => 2 * x + 1
    | .K, x => x / 2
    | .Q, x => (x + 1) / 2
  o
    | .V, _ => .v
    | .K, x => if x % 2 = 1 then .q else .k
    | .Q, x => if x % 2 = 0 then .q else .k
  up
    | .V, e => e + 1
    | .K, e => e - 1
    | .Q, e => e - 1
  up_ge s e := by cases s <;> simp only <;> omega
  up_add s e a h := by cases s <;> simp only <;> omega
  big s b n h := by rw [Nat.pow_succ] at h; cases s <;> simp only <;> omega
  split s e n y h hn := by
    obtain ⟨z, h1, h2, h3⟩ := pow_split e y h
    have hm : (n + 2 * z) % 2 = n % 2 := by omega
    have hd : (n + 2 * z) / 2 = n / 2 + z := by omega
    have hd' : (n + 2 * z + 1) / 2 = (n + 1) / 2 + z := by omega
    cases s <;> simp only [h1, h2, h3, hm, hd, hd', and_self, and_true]
    omega

/-! Pass 3: the C-calls. -/

/-- A token before the C-calls, with the answer of its left neighbour. -/
inductive Kd where
  | vA | vB | kA | kB | qA | qB
  deriving DecidableEq

/-- The new cells of a token (two or four), or `bad` for a V without a C-call. -/
inductive Cl where
  | c0110 | c0001 | c0101 | c01 | c00 | c10 | bad
  deriving DecidableEq

instance DN : Dig Kd Cl where
  g
    | .vA, n => 2 * n
    | .vB, n => if n % 2 = 1 then n else n - 1
    | .kA, n => n / 2
    | .kB, n => 2 * n - 2
    | .qA, n => n
    | .qB, n => 2 * n - 1
  o
    | .vA, n => if n = 0 then .bad else .c0110
    | .vB, n => if n = 0 then .bad else if n % 2 = 1 then .c0001 else .c0101
    | .kA, n => if n % 2 = 1 then .c01 else .c00
    | .kB, n => if n = 0 then .c00 else .c01
    | .qA, _ => .c10
    | .qB, n => if n = 0 then .c10 else .c01
  up
    | .vA, e => e + 1
    | .vB, e => e
    | .kA, e => e - 1
    | .kB, e => e + 1
    | .qA, e => e
    | .qB, e => e + 1
  up_ge s e := by cases s <;> simp only <;> omega
  up_add s e a h := by cases s <;> simp only <;> omega
  big s b n h := by
    have := Nat.two_pow_pos b
    rw [Nat.pow_succ] at h; cases s <;> simp only <;> (try split) <;> omega
  split s e n y h hn := by
    obtain ⟨z, h1, h2, h3⟩ := pow_split e y h
    have hm : (n + 2 * z) % 2 = n % 2 := by omega
    have hd : (n + 2 * z) / 2 = n / 2 + z := by omega
    have h0 : n + 2 * z ≠ 0 := by omega
    have h0' : n ≠ 0 := by omega
    cases s <;> simp only [h1, h2, h3, hm, hd, h0, h0', ite_false, and_true, and_self] <;> (try split) <;> omega

/-! Pass 2: the answers, from the far end. -/

def kd : P → Md → Kd
  | .v, .A => .vA | .v, .B => .vB
  | .k, .A => .kA | .k, .B => .kB
  | .q, .A => .qA | .q, .B => .qB

def md : P → Md → Md
  | .q, .A => .B
  | _, _ => .A

def modeP : List P → Md
  | [] => .A
  | p :: l => md p (modeP l)

def kinds : List P → List Kd
  | [] => []
  | p :: l => kd p (modeP l) :: kinds l

/-- From the kinds, last token first. -/
def modes : List P → Md → List Kd → Md × List Kd
  | [], m, acc => (m, acc)
  | p :: r, m, acc => modes r (md p m) (kd p m :: acc)

theorem modes_eq (a b : List P) : modes a.reverse (modeP b) (kinds b) = (modeP (a ++ b), kinds (a ++ b)) := by
  generalize hr : a.reverse = r
  induction r generalizing a b with
  | nil => have : a = [] := by simpa using hr
           subst this; rfl
  | cons p r ih =>
    have ha : a = r.reverse ++ [p] := by rw [← List.reverse_reverse a, hr, List.reverse_cons]
    have := ih r.reverse (p :: b) (List.reverse_reverse r)
    rw [ha, List.append_assoc]
    exact this

/-! The three passes are the round of `Round.lean`. -/

def Cl.cells : Cl → List Bool
  | .c0110 => [false, true, true, false]
  | .c0001 => [false, false, false, true]
  | .c0101 => [false, true, false, true]
  | .c01 => [false, true]
  | .c00 => [false, false]
  | .c10 => [true, false]
  | .bad => []

def flat : List Cl → List Bool
  | [] => []
  | c :: l => c.cells ++ flat l

def kindsW (u : List Tok) (x : Nat) : List Kd := kinds (outs u x)

theorem o_isQ (t : Tok) (x : Nat) : DX.o t x = match t with | .V => .v | _ => if isQ t x then .q else .k := by
  cases t <;> simp only [Dig.o, isQ, beq_iff_eq]

theorem g_x (t : Tok) (x : Nat) : DX.g t x = xnext t x := by cases t <;> rfl

theorem mode_eq (u : List Tok) (x : Nat) : modeP (outs u x) = modeW u x := by
  induction u generalizing x with
  | nil => rfl
  | cons t u ih =>
    show md (DX.o t x) (modeP (outs u (DX.g t x))) = _
    rw [g_x, ih, modeW_cons, o_isQ]
    cases modeW u (xnext t x) <;> cases t <;> cases h : isQ _ x <;> simp_all [md, ownMode, isQ]

theorem last_x (u : List Tok) (x : Nat) : last u x = xOut u x := by
  induction u generalizing x with
  | nil => rfl
  | cons t u ih => show last u (DX.g t x) = _; rw [g_x, ih]; rfl

theorem kindsW_cons (t : Tok) (u : List Tok) (x : Nat) :
    kindsW (t :: u) x = kd (DX.o t x) (modeW u (xnext t x)) :: kindsW u (xnext t x) := by
  show kd (DX.o t x) (modeP (outs u (DX.g t x))) :: kinds (outs u (DX.g t x)) = _
  rw [g_x, mode_eq]; rfl

theorem g_n (t : Tok) (x n : Nat) (m : Md) : DN.g (kd (DX.o t x) m) n = nnext t (isQ t x) m n := by
  rw [o_isQ]
  cases t <;> cases m <;> cases h : isQ _ x <;> simp_all [Dig.g, kd, nnext, isQ]

theorem o_n (t : Tok) (x n : Nat) (m : Md) (h : DN.o (kd (DX.o t x) m) n ≠ .bad) :
    (t != .V || 0 < n) = true ∧ (DN.o (kd (DX.o t x) m) n).cells = finT t (isQ t x) m n := by
  rw [o_isQ] at h ⊢
  cases t
  · cases m <;> simp only [Dig.o, kd] at h ⊢ <;> by_cases h0 : n = 0 <;> simp_all [finT, Cl.cells]
    · omega
    · refine ⟨by omega, ?_⟩
      by_cases h1 : n % 2 = 1 <;> simp only [h1, ite_true, ite_false]
  all_goals
    refine ⟨rfl, ?_⟩
    cases m <;> cases hq : isQ _ x <;> simp only [Dig.o, kd, finT, ite_true, Bool.false_eq_true, ite_false] <;>
      (try split) <;> rfl

theorem last_n (u : List Tok) (x n : Nat) : last (kindsW u x) n = nOut u x n := by
  induction u generalizing x n with
  | nil => rfl
  | cons t u ih =>
    rw [kindsW_cons]
    show last (kindsW u (xnext t x)) (DN.g _ n) = _
    rw [g_n, ih]; rfl

theorem outs_n (u : List Tok) (x n : Nat) (h : .bad ∉ outs (kindsW u x) n) :
    okW u x n = true ∧ flat (outs (kindsW u x) n) = finW u x n := by
  induction u generalizing x n with
  | nil => exact ⟨rfl, rfl⟩
  | cons t u ih =>
    rw [kindsW_cons] at h ⊢
    change .bad ∉ DN.o _ n :: outs (kindsW u (xnext t x)) (DN.g _ n) at h
    change _ ∧ Cl.cells (DN.o _ n) ++ flat (outs (kindsW u (xnext t x)) (DN.g _ n)) = _
    rw [g_n] at h ⊢
    simp only [List.mem_cons, not_or] at h
    obtain ⟨h1, h2⟩ := o_n t x n _ (fun e => h.1 e.symm)
    obtain ⟨h3, h4⟩ := ih _ _ h.2
    rw [okW, finW, h1, h2, h3, h4]
    exact ⟨rfl, rfl⟩

/-- Every count inside the word is at most the number of steps. -/
theorem x_le_cost (u : List Tok) (x n : Nat) (l₁ l₂ : List Tok) (h : u = l₁ ++ l₂) (h2 : l₂ ≠ []) :
    last l₁ x ≤ costW u x n := by
  induction l₁ generalizing u x n with
  | nil =>
    cases l₂ with
    | nil => exact absurd rfl h2
    | cons t l₂ => subst h; show x ≤ x + n + _; omega
  | cons t l₁ ih =>
    subst h
    show last l₁ (DX.g t x) ≤ x + n + costW (l₁ ++ l₂) (xnext t x) _
    rw [g_x]
    exact Nat.le_trans (ih _ _ _ rfl) (Nat.le_add_left _ _)

theorem n_le_cost (u : List Tok) (x n : Nat) (l₁ l₂ : List Kd) (h : kindsW u x = l₁ ++ l₂) (h2 : l₂ ≠ []) :
    last l₁ n ≤ costW u x n := by
  induction u generalizing x n l₁ with
  | nil =>
    have := congrArg List.length h
    cases l₂ with
    | nil => exact absurd rfl h2
    | cons a l₂ => simp [kindsW, outs, kinds] at this
  | cons t u ih =>
    cases l₁ with
    | nil => show n ≤ x + n + _; omega
    | cons a l₁ =>
      rw [kindsW_cons] at h
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      show last l₁ (DN.g _ n) ≤ x + n + costW u _ _
      rw [g_n]
      exact Nat.le_trans (ih _ _ _ h) (Nat.le_add_left _ _)

/-! The new word. -/

/-- The cells of the outputs (last first). -/
def spread : List Cl → List Bool → Option (List Bool)
  | [], w => some w
  | .c0110 :: r, w => spread r (false :: true :: true :: false :: w)
  | .c0001 :: r, w => spread r (false :: false :: false :: true :: w)
  | .c0101 :: r, w => spread r (false :: true :: false :: true :: w)
  | .c01 :: r, w => spread r (false :: true :: w)
  | .c00 :: r, w => spread r (false :: false :: w)
  | .c10 :: r, w => spread r (true :: false :: w)
  | .bad :: _, _ => none

theorem flat_append (a b : List Cl) : flat (a ++ b) = flat a ++ flat b := by
  induction a with
  | nil => rfl
  | cons c a ih => simp only [List.cons_append, flat, ih, List.append_assoc]

theorem spread_ok (l : List Cl) (w w' : List Bool) (h : spread l w = some w') :
    .bad ∉ l ∧ w' = flat l.reverse ++ w := by
  induction l generalizing w with
  | nil => simp only [spread, Option.some.injEq] at h; subst h; exact ⟨by simp, rfl⟩
  | cons c l ih =>
    cases c
    case bad => simp [spread] at h
    all_goals
      obtain ⟨h1, h2⟩ := ih _ h
      refine ⟨by simp [h1], ?_⟩
      rw [h2, List.reverse_cons, flat_append, List.append_assoc]
      rfl

/-- `decodeB`, last token first. -/
def dec : List Bool → List Tok → Option (List Tok)
  | [], acc => some acc
  | [true], acc => some (.Q :: acc)
  | [false], acc => some (.K :: acc)
  | [true, true], acc => some (.V :: acc)
  | [true, true, false], acc => some (.V :: acc)
  | true :: true :: false :: false :: r, acc => dec r (.V :: acc)
  | true :: true :: _, _ => none
  | true :: false :: r, acc => dec r (.Q :: acc)
  | false :: false :: r, acc => dec r (.K :: acc)
  | false :: true :: _, _ => none

theorem dec_eq (w : List Bool) (acc : List Tok) : dec w acc = (decodeB w).map (fun u => u.reverse ++ acc) := by
  fun_induction dec w acc <;> simp_all [decodeB, Function.comp_def]

/-- The word from its tokens, last first, without the blank Ks at the end. -/
def trim : List Tok → List Tok
  | .K :: r => trim r
  | r => r.reverse

theorem trim_ok (r : List Tok) : app (cellsW (trim r)) blank = app (cellsW r.reverse) blank := by
  fun_induction trim r with
  | case1 r ih =>
    rw [ih, List.reverse_cons, cellsW_append, ← app_app]
    show _ = app _ (cons false (cons false blank))
    simp only [cons_false_blank]
  | case2 r => rfl

/-- One round of the word `u` with `p` blank tokens behind it: the new word and the size of the largest count seen. -/
def round (k p : Nat) (u : List Tok) : Option (List Tok × Nat) :=
  let v := u ++ List.replicate p .K
  match pass k v.length v 0 [] 0 with
  | some (0, ps, M) =>
    match modes ps .A [] with
    | (.A, ks) =>
      match pass k v.length ks 2 [] M with
      | some (0, cs, M') =>
        match spread cs [] with
        | some w =>
          match dec (true :: true :: false :: w) [] with
          | some r => some (trim r, M')
          | none => none
        | none => none
      | _ => none
    | _ => none
  | _ => none

theorem round_sound (k p : Nat) (u u' : List Tok) (M : Nat) (h : round k p u = some (u', M)) :
    ∃ n, 2 ^ M ≤ n ∧ steps n (rcfg (cellsW u)) = some (rcfg (cellsW u')) := by
  unfold round at h
  simp only at h
  generalize hv : u ++ List.replicate p .K = v at h
  split at h
  next ps M1 h1 =>
    split at h
    next ks h2 =>
      split at h
      next cs M2 h3 =>
        split at h
        next w h4 =>
          split at h
          next r h5 =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hx0 : v = [] ∨ v ≠ [] := by by_cases h : v = [] <;> simp [h]
            obtain ⟨a1, a2, a3⟩ := pass_ok k _ v 0 [] 0 _ _ _ h1 (max (costW v 0 2) (last v 0)) (by simp)
              (fun l₁ l₂ h h2 => Nat.le_trans (x_le_cost v 0 2 l₁ l₂ h h2) (Nat.le_max_left _ _)) (Nat.le_max_right _ _)
            rw [← a1, Nat.max_eq_left (Nat.zero_le _)] at a3
            rw [last_x] at a1
            rw [List.append_nil] at a2
            have e2 := modes_eq (outs v 0) []
            rw [← a2, List.append_nil] at e2
            change modes ps .A [] = _ at e2
            rw [h2, Prod.mk.injEq, mode_eq] at e2
            obtain ⟨b1, b2⟩ := e2
            obtain ⟨c1, c2, c3⟩ := pass_ok k _ ks 2 [] _ _ _ _ h3 (max (costW v 0 2) (last ks 2))
              (Nat.le_trans a3 (Nat.succ_le_succ (Nat.le_max_left _ _)))
              (fun l₁ l₂ h h2 => Nat.le_trans (n_le_cost v 0 2 l₁ l₂ (b2.symm.trans h) h2) (Nat.le_max_left _ _))
              (Nat.le_max_right _ _)
            rw [← c1, Nat.max_eq_left (Nat.zero_le _)] at c3
            rw [List.append_nil] at c2
            subst c2
            obtain ⟨d1, d2⟩ := spread_ok _ _ _ h4
            rw [List.reverse_reverse, List.append_nil] at d2
            have hk : ks = kindsW v 0 := b2
            subst hk
            obtain ⟨f1, f2⟩ := outs_n v 0 2 (fun h => d1 (List.mem_reverse.2 h))
            rw [last_n] at c1
            obtain ⟨n, hn, e⟩ := round_step v f1 b1.symm a1.symm c1.symm
            refine ⟨n, by omega, ?_⟩
            have ep : rcfg (cellsW v) = rcfg (cellsW u) := by
              apply rcfg_congr; rw [← hv, cellsW_append, cellsW_Ks, app_pad]
            rw [dec_eq] at h5
            simp only [Option.map_eq_some_iff, List.append_nil] at h5
            obtain ⟨z, hz, rfl⟩ := h5
            rw [← ep, e, ← f2, ← d2]
            congr 1
            apply rcfg_congr
            rw [trim_ok, List.reverse_reverse, decodeB_app _ _ hz]; rfl
          next => cases h
        next => cases h
      next => cases h
    next => cases h
  next => cases h

/-- `r` rounds; the size of the largest count seen in the last one. -/
def far (k : Nat) : Nat → List Tok → Nat → Option Nat
  | 0, _, M => some M
  | r + 1, u, _ =>
    match round k (u.length / 4 + 64) u with
    | some (u', M) => far k r u' M
    | none => none

theorem far_sound (k r : Nat) (u : List Tok) (M0 M : Nat) (hr : r ≠ 0) (h : far k r u M0 = some M) :
    ∃ n c, 2 ^ M ≤ n ∧ steps n (rcfg (cellsW u)) = some c := by
  induction r generalizing u M0 with
  | zero => exact absurd rfl hr
  | succ r ih =>
    rw [far] at h
    split at h
    next u' M1 h1 =>
      obtain ⟨n, hn, e⟩ := round_sound _ _ _ _ _ h1
      by_cases h0 : r = 0
      · subst h0
        simp only [far, Option.some.injEq] at h
        exact ⟨n, _, h ▸ hn, e⟩
      · obtain ⟨m, c, hm, e2⟩ := ih u' M1 h0 h
        exact ⟨n + m, c, by omega, steps_seq trans e e2⟩
    next => cases h

end H130046
