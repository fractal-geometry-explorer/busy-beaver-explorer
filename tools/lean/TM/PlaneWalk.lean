/-!
# Walks on two growing numbers, many rounds at once

Some machines run in rounds on two numbers `n`, `p` and a shape `s`: with `n = 4 m + r`,

    (s, 4 m + r, p) ↦ (s', a m + b p + c, a' m + b' p + c'),      the rule `T s r = (s', a, b, c, a', b', c')`

(`Table`, `round`).  `k` rounds see only `n` and `p` mod `4^k`: what is above moves through a fixed matrix
(`Block`).  Two blocks compose (`Block.comp`), so `fast` makes `16 · 2^t` rounds by halving, on numbers reduced to the
digits that matter, and returns the matrix as well; `run` makes one long run and saves the matrices nobody needs.

`TM.ResidueWalk` is the same for one number, where the matrix is a power known in advance.  Used by
1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC.
-/

namespace TM.PlaneWalk

structure Rule (σ : Type) where
  s : σ
  a : Nat
  b : Nat
  c : Nat
  a' : Nat
  b' : Nat
  c' : Nat

abbrev Table (σ : Type) := σ → Nat → Rule σ

/-- A 2 × 2 matrix. -/
structure Mat where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

@[inline] def Mat.mul (x y : Mat) : Mat :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d, x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

/-- A state of the walk. -/
structure Pt (σ : Type) where
  s : σ
  n : Nat
  p : Nat

variable {σ : Type} (T : Table σ)

/-- One round. -/
@[inline] def round (x : Pt σ) : Pt σ :=
  let r := T x.s (x.n % 4)
  ⟨r.s, r.a * (x.n / 4) + r.b * x.p + r.c, r.a' * (x.n / 4) + r.b' * x.p + r.c'⟩

/-- `k` rounds. -/
def go : Nat → Pt σ → Pt σ
  | 0, x => x
  | k + 1, x => go k (round T x)

theorem go_add : ∀ i j (x : Pt σ), go T (i + j) x = go T j (go T i x)
  | 0, j, x => by rw [Nat.zero_add]; rfl
  | i + 1, j, x => by rw [show i + 1 + j = (i + j) + 1 by omega]; exact go_add i j (round T x)

/-- Put `q (u, v)` on top of the two numbers. -/
@[inline] def Pt.up (x : Pt σ) (q u v : Nat) : Pt σ := ⟨x.s, x.n + q * u, x.p + q * v⟩

/-- Put `M (u, v)` on top of the two numbers. -/
@[inline] def Pt.add (x : Pt σ) (M : Mat) (u v : Nat) : Pt σ :=
  ⟨x.s, x.n + (M.a * u + M.b * v), x.p + (M.c * u + M.d * v)⟩

/-- `k` rounds take `x` to `y`, and move what is above the digits they see by the matrix `M`. -/
def Block (k : Nat) (x y : Pt σ) (M : Mat) : Prop := ∀ u v, go T k (x.up (4 ^ k) u v) = y.add M u v

variable {T}

theorem Block.start {k : Nat} {x y : Pt σ} {M : Mat} (h : Block T k x y M) : go T k x = y := by
  have := h 0 0
  simpa [Pt.up, Pt.add] using this

/-- **Blocks compose**: the second one may start from the reduced numbers. -/
theorem Block.comp {i j : Nat} {x y z : Pt σ} {M N : Mat} (h₁ : Block T i x y M) (h₂ : Block T j y z N) :
    Block T (i + j) x z (N.mul M) := by
  intro u v
  have e₁ : x.up (4 ^ (i + j)) u v = x.up (4 ^ i) (4 ^ j * u) (4 ^ j * v) := by
    simp only [Pt.up, Nat.pow_add, Nat.mul_assoc]
  have e₂ : y.add M (4 ^ j * u) (4 ^ j * v) = y.up (4 ^ j) (M.a * u + M.b * v) (M.c * u + M.d * v) := by
    simp only [Pt.up, Pt.add, Pt.mk.injEq, true_and]
    constructor <;> grind
  rw [e₁, go_add, h₁, e₂, h₂]
  simp only [Pt.add, Mat.mul, Pt.mk.injEq, true_and]
  constructor <;> grind

/-- What is above the digits can be put back. -/
theorem Block.lift {k : Nat} {x y : Pt σ} {M : Mat} (h : Block T k x y M) (u v : Nat) :
    Block T k (x.up (4 ^ k) u v) (y.add M u v) M := by
  intro u' v'
  have e : (x.up (4 ^ k) u v).up (4 ^ k) u' v' = x.up (4 ^ k) (u + u') (v + v') := by
    simp only [Pt.up, Pt.mk.injEq, true_and]
    constructor <;> grind
  rw [e, h]
  simp only [Pt.add, Pt.mk.injEq, true_and]
  constructor <;> grind

variable (T)

@[inline] def one (x : Pt σ) : Mat :=
  let r := T x.s (x.n % 4)
  ⟨r.a, 4 * r.b, r.a', 4 * r.b'⟩

theorem one_block (x : Pt σ) : Block T 1 x (round T x) (one T x) := by
  intro u v
  have h₁ : (x.n + 4 ^ 1 * u) % 4 = x.n % 4 := by omega
  have h₂ : (x.n + 4 ^ 1 * u) / 4 = x.n / 4 + u := by omega
  simp only [go, round, Pt.up, Pt.add, one, h₁, h₂, Pt.mk.injEq, true_and]
  constructor <;> grind

/-- `k` more rounds one by one, with the matrix. -/
@[specialize T] def slow (T : Table σ) : Nat → Pt σ → Mat → Pt σ × Mat
  | 0, x, M => (x, M)
  | k + 1, x, M => slow T k (round T x) ((one T x).mul M)

theorem slow_sound : ∀ (k i : Nat) (w x : Pt σ) (M : Mat), Block T i w x M →
    Block T (i + k) w (slow T k x M).1 (slow T k x M).2
  | 0, _, _, _, _, h => h
  | k + 1, i, w, x, M, h => by
    rw [show i + (k + 1) = i + 1 + k by omega]
    exact slow_sound k (i + 1) w _ _ (h.comp (one_block T x))

/-- The number of rounds of a block, from the entries `2 s` it uses (`s` rounds see `2 s` bits). -/
def size : List Nat → Nat
  | [] => 16
  | _ :: ps => 2 * size ps

def Good : List Nat → Prop
  | [] => True
  | b :: ps => b = 2 * size ps ∧ Good ps

def bits : Nat → List Nat
  | 0 => []
  | t + 1 => 2 * size (bits t) :: bits t

theorem bits_good : ∀ t, Good (bits t)
  | 0 => trivial
  | t + 1 => ⟨rfl, bits_good t⟩

theorem size_bits : ∀ t, size (bits t) = 16 * 2 ^ t
  | 0 => rfl
  | t + 1 => by rw [bits, size, size_bits t, Nat.pow_succ]; omega

/-- The low `b` bits. -/
@[inline] def lo (n b : Nat) : Nat := n - ((n >>> b) <<< b)

/-- Do `f` on the low `b` bits and put the rest back on. -/
@[inline] def low (f : Pt σ → Pt σ × Mat) (b : Nat) (x : Pt σ) : Pt σ × Mat :=
  let u := x.n >>> b
  let v := x.p >>> b
  let y := f ⟨x.s, lo x.n b, lo x.p b⟩
  (y.1.add y.2 u v, y.2)

/-- `size ps` rounds, with the matrix. -/
@[specialize T] def fast (T : Table σ) : List Nat → Pt σ → Pt σ × Mat
  | [], x => slow T 16 x ⟨1, 0, 0, 1⟩
  | b :: ps, x =>
    let y := low (fast T ps) b x
    let z := low (fast T ps) b y.1
    (z.1, z.2.mul y.2)

theorem lo_up (x : Pt σ) (k : Nat) :
    (Pt.mk x.s (lo x.n (2 * k)) (lo x.p (2 * k))).up (4 ^ k) (x.n >>> (2 * k)) (x.p >>> (2 * k)) = x := by
  have e : (4 : Nat) ^ k = 2 ^ (2 * k) := by rw [Nat.pow_mul]
  have h : ∀ n : Nat, lo n (2 * k) + 4 ^ k * (n >>> (2 * k)) = n := by
    intro n
    have := Nat.div_mul_le_self n (2 ^ (2 * k))
    rw [lo, e, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_comm (2 ^ (2 * k))]
    omega
  simp only [Pt.up, h]

theorem low_sound {f : Pt σ → Pt σ × Mat} {k : Nat} (hf : ∀ x, Block T k x (f x).1 (f x).2) (x : Pt σ) :
    Block T k x (low f (2 * k) x).1 (low f (2 * k) x).2 := by
  have h := (hf ⟨x.s, lo x.n (2 * k), lo x.p (2 * k)⟩).lift (x.n >>> (2 * k)) (x.p >>> (2 * k))
  rw [lo_up] at h
  exact h

/-- **`fast` makes `size ps` rounds.** -/
theorem fast_sound : ∀ ps, Good ps → ∀ x : Pt σ, Block T (size ps) x (fast T ps x).1 (fast T ps x).2
  | [], _, x => by
    have := slow_sound T 16 0 x x ⟨1, 0, 0, 1⟩ (by intro u v; simp [go, Pt.up, Pt.add])
    rw [Nat.zero_add] at this
    exact this
  | b :: ps, ⟨hb, hp⟩, x => by
    subst hb
    rw [show size (2 * size ps :: ps) = size ps + size ps from Nat.two_mul _]
    exact (low_sound T (fast_sound ps hp) x).comp (low_sound T (fast_sound ps hp) _)

/-- `size ps` rounds without the matrix of the last half (and so on). -/
@[specialize T] def run (T : Table σ) : List Nat → Pt σ → Pt σ
  | [], x => (slow T 16 x ⟨1, 0, 0, 1⟩).1
  | b :: ps, x => run T ps (low (fast T ps) b x).1

theorem run_sound : ∀ ps, Good ps → ∀ x : Pt σ, run T ps x = go T (size ps) x
  | [], h, x => ((fast_sound T [] h x).start).symm
  | b :: ps, ⟨hb, hp⟩, x => by
    subst hb
    rw [show size (2 * size ps :: ps) = size ps + size ps from Nat.two_mul _, go_add, (low_sound T (fast_sound T ps hp) x).start]
    exact run_sound ps hp _

theorem run_bits (t : Nat) (x : Pt σ) : run T (bits t) x = go T (16 * 2 ^ t) x := by
  rw [run_sound T _ (bits_good t), size_bits]

end TM.PlaneWalk
