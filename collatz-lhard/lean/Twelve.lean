import Basic
import Finite

/-!
# Appendix B: a twelve-slot permutation machine inside the Collatz map

Slot `i` (for `i < 12`) holds the record `1 + 3^i H`.  A *block* of `k` steps with shift `s` acts on the records as a
permutation `g` of the slots: with the low `k` bits of `H` set to a residue `r`,

  `T^k (1 + 3^i (r + 2^k h)) = 1 + 3^(g i) (b + 3^s h)`   for every slot `i` and every integer `h`.

* `blockA`, `blockB`: the two blocks of the draft's table (`k = 54, 62`), from evaluation on twelve numbers each and
  the affine shift law.
* `Block.comp`: blocks compose: there are a residue and an offset making the two blocks run one after the other.
* `runs_every_word`: so for **every** word in `A` and `B` some residue modulo `2^K` makes the Collatz map carry each
  slot to its image under the word, for every value of the higher bits.
* `transpositions`: every transposition of the twelve slots is the permutation of an explicit word (a conjugate of
  `(AB)^21`, which is the transposition `(10 11)`).  Together with `runs_every_word`, every transposition, and so
  every permutation of the twelve slots, is carried out by the Collatz map on suitable seeds.

As the draft says, this is constant width and gives no lower bound beyond NC1-type results.
-/

namespace Collatz

/-- A block of `k` steps with shift `s`, residue `r`, offset `b` and slot map `g`. -/
def Block (k s : Nat) (r b : Int) (g : Nat → Nat) : Prop :=
  ∀ i, i < 12 → ∀ h : Int, Tn k (1 + 3 ^ i * (r + 2 ^ k * h)) = 1 + 3 ^ g i * (b + 3 ^ s * h)

/-- A block from its values on the residue itself, by the shift law. -/
theorem block_of_check (k s : Nat) (r b : Int) (g : Nat → Nat)
    (hc : ∀ i, i < 12 → Tn k (1 + 3 ^ i * r) = 1 + 3 ^ g i * b ∧ un k (1 + 3 ^ i * r) + i = s + g i) :
    Block k s r b g := by
  intro i hi h
  obtain ⟨h1, h2⟩ := hc i hi
  have e : 1 + 3 ^ i * (r + 2 ^ k * h) = (1 + 3 ^ i * r) + 2 ^ k * (3 ^ i * h) := by grind
  rw [e, Tn_shift, h1]
  have : (3 : Int) ^ un k (1 + 3 ^ i * r) * (3 ^ i * h) = 3 ^ g i * (3 ^ s * h) := by
    rw [← Int.mul_assoc, ← Int.pow_add, h2, Int.pow_add]; grind
  rw [this]; grind

def gA : List Nat := [3, 0, 2, 6, 5, 7, 1, 4, 10, 8, 9, 11]
def gB : List Nat := [2, 3, 0, 1, 5, 6, 7, 9, 8, 11, 4, 10]

/-- `r = 3^(−s) C mod 2^k` and `b = (3^s r − C)/2^k` for the draft's `C = −104768838` (block A) and
`C = 419848232958` (block B). -/
def rA : Int := 10655975042513882
def bA : Int := 13532204770785
def rB : Int := 3715247416834427306
def bB : Int := 4478467382080020

theorem rA_def : 3 ^ 28 * rA - (-104768838) = 2 ^ 54 * bA ∧ 0 ≤ rA ∧ rA < 2 ^ 54 := by decide
theorem rB_def : 3 ^ 33 * rB - 419848232958 = 2 ^ 62 * bB ∧ 0 ≤ rB ∧ rB < 2 ^ 62 := by decide

theorem blockA : Block 54 28 rA bA (fun i => gA.getD i 0) := by
  apply block_of_check
  decide +kernel

theorem blockB : Block 62 33 rB bB (fun i => gB.getD i 0) := by
  apply block_of_check
  decide +kernel

/-- Every residue class modulo `2^k` contains a multiple of `3^s`: `3^s h = a + 2^k h'`. -/
theorem three_pow_inv (s k : Nat) (a : Int) : ∃ h h' : Int, 3 ^ s * h = a + 2 ^ k * h' := by
  have one : ∀ (k : Nat) (a : Int), ∃ h h' : Int, 3 * h = a + 2 ^ k * h' := by
    intro k
    induction k with
    | zero => intro a; exact ⟨a, 2 * a, by simp; omega⟩
    | succ k ih =>
      intro a
      obtain ⟨h, h', e⟩ := ih a
      by_cases hp : h' % 2 = 0
      · refine ⟨h, h' / 2, ?_⟩
        have : h' = 2 * (h' / 2) := by omega
        rw [e, Int.pow_succ]; conv => lhs; rw [this]
        grind
      · refine ⟨h + 2 ^ k, (h' + 3) / 2, ?_⟩
        have : h' + 3 = 2 * ((h' + 3) / 2) := by omega
        rw [Int.pow_succ, Int.mul_add, e]
        have : (2 : Int) ^ k * 2 * ((h' + 3) / 2) = 2 ^ k * (h' + 3) := by
          rw [Int.mul_assoc, ← this]
        rw [this]; grind
  induction s generalizing a with
  | zero => exact ⟨a, 0, by simp⟩
  | succ s ih =>
    obtain ⟨h1, h1', e1⟩ := ih a
    obtain ⟨h2, m, e2⟩ := one k h1
    refine ⟨h2, h1' + 3 ^ s * m, ?_⟩
    rw [Int.pow_succ, Int.mul_assoc, e2, Int.mul_add, e1]
    grind

/-- **Blocks compose.** -/
theorem Block.comp {k1 s1 k2 s2 : Nat} {r1 b1 r2 b2 : Int} {g1 g2 : Nat → Nat}
    (B1 : Block k1 s1 r1 b1 g1) (B2 : Block k2 s2 r2 b2 g2) (hg : ∀ i, i < 12 → g1 i < 12) :
    ∃ r b : Int, Block (k1 + k2) (s1 + s2) r b (fun i => g2 (g1 i)) := by
  obtain ⟨h0, h0', e0⟩ := three_pow_inv s1 k2 (r2 - b1)
  refine ⟨r1 + 2 ^ k1 * h0, b2 + 3 ^ s2 * h0', ?_⟩
  intro i hi t
  have e1 : 1 + 3 ^ i * (r1 + 2 ^ k1 * h0 + 2 ^ (k1 + k2) * t)
      = 1 + 3 ^ i * (r1 + 2 ^ k1 * (h0 + 2 ^ k2 * t)) := by rw [Int.pow_add]; grind
  have e2 : b1 + 3 ^ s1 * (h0 + 2 ^ k2 * t) = r2 + 2 ^ k2 * (h0' + 3 ^ s1 * t) := by
    rw [Int.mul_add, e0]; grind
  rw [e1, Nat.add_comm k1 k2, Tn_add, B1 i hi, e2, B2 (g1 i) (hg i hi), Int.pow_add]
  grind

/-! ## Words -/

inductive Letter | A | B
  deriving DecidableEq

def Letter.g : Letter → List Nat
  | .A => gA
  | .B => gB

/-- The slot map of a word, letters applied in execution order. -/
def wordMap : List Letter → Nat → Nat
  | [], i => i
  | l :: w, i => wordMap w (l.g.getD i 0)

theorem letter_lt (l : Letter) : ∀ i, i < 12 → l.g.getD i 0 < 12 := by
  cases l <;> decide +kernel

theorem letter_block (l : Letter) : ∃ k s r b, Block k s r b (fun i => l.g.getD i 0) := by
  cases l
  · exact ⟨_, _, _, _, blockA⟩
  · exact ⟨_, _, _, _, blockB⟩

/-- The empty word: zero steps. -/
theorem block_nil : Block 0 0 0 0 (fun i => i) := by
  intro i _ h; simp [Tn]

/-- **The twelve-slot machine runs every word.**  For every word there are `K`, `S`, a residue `r` and an offset `b`
with `T^K (1 + 3^i (r + 2^K h)) = 1 + 3^(w i) (b + 3^S h)` for every slot `i < 12` and every integer `h`. -/
theorem runs_every_word (w : List Letter) : ∃ K S r b, Block K S r b (wordMap w) := by
  induction w with
  | nil => exact ⟨0, 0, 0, 0, block_nil⟩
  | cons l w ih =>
    obtain ⟨k1, s1, r1, b1, B1⟩ := letter_block l
    obtain ⟨k2, s2, r2, b2, B2⟩ := ih
    obtain ⟨r, b, B⟩ := B1.comp B2 (letter_lt l)
    exact ⟨_, _, r, b, B⟩

/-! ## Generation -/

def power (w : List Letter) : Nat → List Letter
  | 0 => []
  | n + 1 => w ++ power w n

/-- Inverse of a word: `A` has order 12 and `B` order 14. -/
def inv (w : List Letter) : List Letter :=
  (w.reverse.map fun l => match l with
    | .A => List.replicate 11 Letter.A
    | .B => List.replicate 13 Letter.B).flatten

/-- `(AB)^21`. -/
def tw : List Letter := power [.A, .B] 21

theorem tw_transposition : (List.range 12).map (wordMap tw) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10] := by
  decide +kernel

/-- For each pair `i < j`, a word `u` carrying `{10, 11}` to `{i, j}`; then `inv u ++ (AB)^21 ++ u` is the
transposition `(i j)`. -/
def conjugators : List (Nat × Nat × List Letter) :=
  [(0, 1, [.B, .B, .B, .A, .A, .A, .B, .A]),
   (0, 2, [.B, .B, .B, .B, .A, .A, .B, .A, .A]),
   (0, 3, [.B, .B, .B, .A, .A, .A, .B, .A, .A]),
   (0, 4, [.B, .B, .B, .A, .A]),
   (0, 5, [.B, .B, .B, .B, .A, .A]),
   (0, 6, [.B, .B, .B, .A, .A, .B, .B]),
   (0, 7, [.A, .A, .B, .B, .A, .B, .A, .A]),
   (0, 8, [.A, .A, .B, .A, .B, .A, .B, .A, .A]),
   (0, 9, [.A, .A, .B, .B, .B, .B, .A, .A]),
   (0, 10, [.B, .B, .A, .B, .A, .A]),
   (0, 11, [.B, .A, .B, .A, .A]),
   (1, 2, [.B, .B, .B, .B, .A, .A, .B, .A]),
   (1, 3, [.B, .B, .B, .A, .A, .B, .B, .A]),
   (1, 4, [.B, .B, .B, .B, .A]),
   (1, 5, [.A, .A, .B, .B, .A, .B, .A]),
   (1, 6, [.B, .B, .B, .A, .A, .A, .B]),
   (1, 7, [.B, .B, .B, .A]),
   (1, 8, [.B, .B, .A, .B, .A]),
   (1, 9, [.A, .A, .B, .A, .B, .A, .B, .A]),
   (1, 10, [.A, .A, .B, .B, .B, .B, .A]),
   (1, 11, [.B, .A, .B, .A]),
   (2, 3, [.B, .B, .B, .A, .A, .A, .B, .A, .B]),
   (2, 4, [.B, .B, .A, .B, .A, .A, .B]),
   (2, 5, [.B, .B, .B, .A, .A, .B]),
   (2, 6, [.B, .B, .B, .B, .A, .A, .B]),
   (2, 7, [.B, .B, .B, .A, .A, .B, .A]),
   (2, 8, [.B, .A, .B, .A, .A, .B, .A, .A]),
   (2, 9, [.B, .A, .B, .A, .A, .B, .A]),
   (2, 10, [.B, .A, .B, .A, .A, .B]),
   (2, 11, [.A, .A, .B, .B, .B, .B, .A, .A, .B]),
   (3, 4, [.A, .A, .B, .B, .B, .B, .A, .B]),
   (3, 5, [.B, .B, .B, .A, .A, .A]),
   (3, 6, [.A, .A, .B, .B, .A, .B, .A, .B]),
   (3, 7, [.B, .B, .B, .B, .A, .A, .A]),
   (3, 8, [.B, .B, .A, .B, .A, .B]),
   (3, 9, [.B, .B, .B, .A, .B]),
   (3, 10, [.B, .A, .B, .A, .B]),
   (3, 11, [.B, .A, .B, .A, .A, .A]),
   (4, 5, [.B, .B]),
   (4, 6, [.A, .A, .B, .B, .A, .B]),
   (4, 7, [.B, .B, .A, .A]),
   (4, 8, [.A, .A, .B, .B]),
   (4, 9, [.B, .A, .B, .B, .A]),
   (4, 10, [.B]),
   (4, 11, [.A, .A, .B, .A, .B]),
   (5, 6, [.B, .B, .B]),
   (5, 7, [.B, .B, .A]),
   (5, 8, [.A, .A, .B, .B, .B]),
   (5, 9, [.B, .A]),
   (5, 10, [.A, .A, .B, .B, .A]),
   (5, 11, [.A, .A, .B, .A, .B, .A]),
   (6, 7, [.B, .B, .B, .B]),
   (6, 8, [.A, .A, .B, .B, .B, .B]),
   (6, 9, [.B, .B, .A, .B]),
   (6, 10, [.A, .A, .B, .A, .B, .A, .B]),
   (6, 11, [.B, .A, .B]),
   (7, 8, [.B, .A, .A]),
   (7, 9, [.B, .B, .B, .B, .B]),
   (7, 10, [.B, .A, .B, .B]),
   (7, 11, [.B, .B, .A, .B, .B]),
   (8, 9, [.B, .A, .A, .B]),
   (8, 10, [.A, .A, .B]),
   (8, 11, [.A, .A]),
   (9, 10, [.A, .A, .B, .A]),
   (9, 11, [.A]),
   (10, 11, [])]

/-- The transposition of `i` and `j`, as a slot map. -/
def swap (i j x : Nat) : Nat := if x = i then j else if x = j then i else x

/-- The table is checked: each entry's word is the transposition it names. -/
theorem conjugators_ok : ∀ e ∈ conjugators,
    (List.range 12).map (wordMap (inv e.2.2 ++ tw ++ e.2.2)) = (List.range 12).map (swap e.1 e.2.1) := by
  decide +kernel

theorem conjugators_cover' : ∀ i, i < 12 → ∀ j, j < 12 → i < j →
    (conjugators.any fun e => e.1 == i && e.2.1 == j) = true := by decide +kernel

theorem conjugators_cover (i j : Nat) (hij : i < j) (hj : j < 12) : ∃ u, (i, j, u) ∈ conjugators := by
  have := conjugators_cover' i (by omega) j hj hij
  rw [List.any_eq_true] at this
  obtain ⟨⟨a, b, u⟩, hm, he⟩ := this
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨u, hm⟩

theorem map_range_eq {f g : Nat → Nat} (h : (List.range 12).map f = (List.range 12).map g) :
    ∀ x, x < 12 → f x = g x := by
  intro x hx
  have := congrArg (fun l => l.getD x 0) h
  simpa [List.getD_eq_getElem?_getD, hx] using this

/-- **Every transposition of the twelve slots is a word**, hence is run by the Collatz map (`runs_every_word`). -/
theorem transpositions (i j : Nat) (hij : i < j) (hj : j < 12) :
    ∃ w : List Letter, ∀ x, x < 12 → wordMap w x = swap i j x := by
  obtain ⟨u, hu⟩ := conjugators_cover i j hij hj
  exact ⟨_, map_range_eq (conjugators_ok _ hu)⟩

end Collatz
