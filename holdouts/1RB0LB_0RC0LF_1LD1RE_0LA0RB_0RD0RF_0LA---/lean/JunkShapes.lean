import Word

/-! # Every junk shape after the last doubler, for every length

A round's last doubler sends an even count `c` on. Behind it, at the word end, the round reads a chain of blocks
`0 a 0` (a digit block whose first cell is a `0`: `a = 0` for a `000` token of the round before, `a = 1` for a `100`
token), and then a cell `0` followed by whatever comes next. Each block takes one visit on its `0` and halves the
count, so `j` blocks turn `c` into `⌊c / 2 ^ j⌋`, and the pass stops on the first `0` that it reaches with one visit.

`zchain`: when `2 ^ j ≤ c < 2 ^ (j + 1)` the pass crosses all `j` blocks and stops on the `0` right after them,
leaving `1` there (`… 1 1 …` if the next cell is a `1`: a junk event), and the blocks it crossed hold the bits
`bit (c / 2 ^ i)` (`zout`). `zout_zero_iff`: they are all `0 0 0` exactly when `c = 2 ^ j`. That is the safe shape
(the next round meets `0 0 1 1` and passes through `1011`, `junk_offset1`); any other `c` in the window leaves a
`1 0 0` behind the last doubler, and the next round can meet `0 1 1` (here every `111` halts).

So the junk shapes are indexed by `j` alone: `j = 0` cannot stop (an even count `c ≥ 2` passes the `0`), `j = 1` is
always safe (`one_block_safe`: an even `c` in `[2, 4)` is `2`), and for `j ≥ 2` the junk round is dangerous exactly
for the `2 ^ j - 1` values `2 ^ j < c < 2 ^ (j + 1)`. -/

namespace H112145

/-- The cells of a chain of blocks `0 a 0`. -/
def zc : List Bool → List Bool
  | [] => []
  | a :: as => false :: a :: false :: zc as

/-- What a pass entering the chain with count `n` leaves in it: block `i` gets `bit (n / 2 ^ i) 0 0`. -/
def zout : Nat → List Bool → List Bool
  | _, [] => []
  | n, _ :: as => bit n :: false :: false :: zout (n / 2) as

theorem bit_add_two (n : Nat) : bit (n + 2) = bit n := by
  simp [bit]

/-- The chain theorem: `2 ^ j ≤ n < 2 ^ (j + 1)` visits cross the `j` blocks and stop on the next `0`. -/
theorem zchain : ∀ (as : List Bool) (f n : Nat) (rest : List Bool),
    2 * as.length + 2 ≤ f → 2 ^ as.length ≤ n → n < 2 ^ (as.length + 1) →
    visc f n (zc as ++ false :: rest) = .ok (zout n as ++ true :: rest)
  | [], f, n, rest, hf, h1, h2 => by
    simp at h1 h2
    have hn : n = 1 := by omega
    subst hn
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 2 := ⟨f - 2, by simp at hf; omega⟩
    simp [zc, zout, visc]
  | a :: as, f, n, rest, hf, h1, h2 => by
    simp only [List.length_cons] at hf h1 h2
    have hp : 2 ^ (as.length + 1) = 2 * 2 ^ as.length := by rw [Nat.pow_succ]; omega
    have hp2 : 2 ^ (as.length + 1 + 1) = 2 * 2 ^ (as.length + 1) := by rw [Nat.pow_succ]; omega
    have hpos : 1 ≤ 2 ^ as.length := Nat.one_le_two_pow
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 2 := ⟨f - 2, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    have ih := zchain as f' (1 + n' / 2) rest (by omega) (by omega) (by omega)
    have hdiv : (n' + 2) / 2 = 1 + n' / 2 := by omega
    cases a <;> simp [zc, zout, visc, ih, hdiv, bit_add_two]

/-- The blocks are left `0 0 0` exactly when the count is the power of two at the bottom of the window. -/
theorem zout_zero_iff : ∀ (as : List Bool) (n : Nat),
    2 ^ as.length ≤ n → n < 2 ^ (as.length + 1) →
    ((zout n as).all (fun b => !b) = true ↔ n = 2 ^ as.length)
  | [], n, h1, h2 => by
    simp only [List.length_nil, Nat.pow_zero, Nat.zero_add, Nat.pow_one] at h1 h2
    simp only [zout, List.all_nil, List.length_nil, Nat.pow_zero, true_iff]; omega
  | _ :: as, n, h1, h2 => by
    simp only [List.length_cons] at h1 h2
    have hp : 2 ^ (as.length + 1) = 2 * 2 ^ as.length := by rw [Nat.pow_succ]; omega
    have hp2 : 2 ^ (as.length + 1 + 1) = 2 * 2 ^ (as.length + 1) := by rw [Nat.pow_succ]; omega
    have ih := zout_zero_iff as (n / 2) (by omega) (by omega)
    simp only [zout, List.all_cons, Bool.and_eq_true, ih, List.length_cons, hp]
    simp only [bit, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    rw [hp2, hp] at h2; rw [hp] at h1; clear ih hp hp2; generalize 2 ^ as.length = P at *; simp only [true_and]; constructor <;> intro h <;> omega

/-- `j = 1`: a doubler sends an even count, and the only even count in `[2, 4)` is `2`, so the block is left
`0 0 0`: a junk event one block behind the last doubler is always the safe shape. -/
theorem one_block_safe (a : Bool) (c : Nat) (he : c % 2 = 0) (h1 : 2 ≤ c) (h2 : c < 4) :
    zout c [a] = [false, false, false] := by
  have : c = 2 := by omega
  subst this; rfl

/-- `j = 0`: an even count `c ≥ 2` arriving at the `0` right behind the doubler does not stop there. -/
theorem no_block_no_stop (f c : Nat) (rest : List Bool) (h : 2 ≤ c) :
    visc (f + 1) c (false :: rest) = visc f (c - 1) (true :: rest) := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  simp [visc]

/-- The window, concretely: two blocks (`j = 2`). Counts 4 to 7 stop on the `0` after them; 4 leaves `000 000`,
6 leaves `000 100` (the dangerous shape: the next round can meet `0 1 1`). -/
example : visc 10 4 (zc [true, false] ++ false :: true :: []) = .ok ([false, false, false, false, false, false] ++ [true, true]) := by
  decide
example : visc 10 6 (zc [true, false] ++ false :: true :: []) = .ok ([false, false, false, true, false, false] ++ [true, true]) := by
  decide

end H112145
