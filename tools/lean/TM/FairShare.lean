import TM.MapOrbit

/-!
# The exact share of starting numbers for which a countdown ends in a halt

Some machines run in rounds on a number `n` and a supply `f`: with `n = q m + r` a round makes `p m + A f r` out of `n`,
and `out f r` says what becomes of the supply: `run f'`, or `fin e` when the countdown ends (`e = 0`: the machine halts).

If `p` is prime to `q`, the remainders are exact dice: over any `q^k` starting numbers in a row, all sequences of `k`
remainders occur equally often.  So the number of starts that end in `e` within `k` rounds is given by a recursion on
the supply alone (`cnt`, `count`), which is easy to solve.  `follow` ties the walk to a machine.
-/

namespace TM.FairShare

/-- A supply, or an ending. -/
inductive D where
  | run (f : Nat)
  | fin (e : Nat)

structure Walk where
  q : Nat
  p : Nat
  A : Nat → Nat → Nat
  out : Nat → Nat → D
  hq : 0 < q

/-- The sum of `g 0, ..., g (n - 1)`. -/
def S : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, g => S n g + g n

theorem S_congr {g h : Nat → Nat} (e : ∀ t, g t = h t) (n : Nat) : S n g = S n h := by rw [funext e]

theorem S_congr' {g h : Nat → Nat} : ∀ {n}, (∀ t, t < n → g t = h t) → S n g = S n h
  | 0, _ => rfl
  | n + 1, e => by rw [S, S, S_congr' fun t ht => e t (by omega), e n (by omega)]

theorem S_const (c : Nat) : ∀ n, S n (fun _ => c) = n * c
  | 0 => by simp [S]
  | n + 1 => by rw [S, S_const c n, Nat.succ_mul]

theorem S_plus (g h : Nat → Nat) : ∀ n, S n (fun t => g t + h t) = S n g + S n h
  | 0 => rfl
  | n + 1 => by simp only [S, S_plus g h n]; omega

theorem S_append (g : Nat → Nat) (a : Nat) : ∀ b, S (a + b) g = S a g + S b (fun t => g (a + t))
  | 0 => rfl
  | b + 1 => by rw [← Nat.add_assoc, S, S, S_append g a b, Nat.add_assoc]

/-- A sum over `q M` numbers, by remainders mod `q`. -/
theorem S_mul (g : Nat → Nat) (q : Nat) : ∀ M, S (q * M) g = S q (fun c => S M (fun u => g (q * u + c)))
  | 0 => by simp [S, S_const]
  | M + 1 => by rw [Nat.mul_succ, S_append, S_mul g q M]; simp only [S, S_plus]

theorem S_pos {g : Nat → Nat} : ∀ {n}, 0 < S n g → ∃ t, t < n ∧ 0 < g t
  | 0, h => absurd h (by simp [S])
  | n + 1, h => by
    by_cases hn : 0 < g n
    · exact ⟨n, by omega, hn⟩
    · obtain ⟨t, ht, hg⟩ := S_pos (n := n) (g := g) (by rw [S] at h; omega)
      exact ⟨t, by omega, hg⟩

variable (W : Walk)

/-- One round; an ending stays. -/
def Walk.adv (W : Walk) : D × Nat → D × Nat
  | (.run f, n) => (W.out f (n % W.q), W.p * (n / W.q) + W.A f (n % W.q))
  | x => x

def Walk.advs (W : Walk) : Nat → D × Nat → D × Nat
  | 0, x => x
  | k + 1, x => W.advs k (W.adv x)

/-- 1 for the ending `e`, 0 otherwise. -/
def ind (e : Nat) : D → Nat
  | .fin e' => if e' = e then 1 else 0
  | .run _ => 0

/-- How many of `q^k` starts in a row end in `e` within `k` rounds. -/
def Walk.cnt (W : Walk) (e : Nat) : Nat → D → Nat
  | k, .fin e' => if e' = e then W.q ^ k else 0
  | 0, .run _ => 0
  | k + 1, .run f => S W.q (fun r => W.cnt e k (W.out f r))

/-- Multiplying by `α` mixes the remainders mod `q`, and so does `p α`. -/
structure Fair (U : Nat → Prop) : Prop where
  one : U 1
  mul : ∀ α, U α → U (W.p * α)
  mix : ∀ α, U α → ∀ (β : Nat) (g : Nat → Nat), S W.q (fun c => g ((α * c + β) % W.q)) = S W.q g

variable {W}

theorem advs_fin (e n : Nat) : ∀ k, W.advs k (.fin e, n) = (.fin e, n)
  | 0 => rfl
  | k + 1 => advs_fin e n k

theorem count_aux {U : Nat → Prop} (hU : Fair W U) (e : Nat) : ∀ (k : Nat) (d : D) (α β : Nat), U α →
    S (W.q ^ k) (fun t => ind e (W.advs k (d, α * t + β)).1) = W.cnt e k d
  | k, .fin e', α, β, _ => by
    simp only [advs_fin, S_const, ind]
    cases k <;> simp only [Walk.cnt] <;> split <;> simp
  | 0, .run f, α, β, _ => by simp [Walk.advs, S, ind, Walk.cnt]
  | k + 1, .run f, α, β, hα => by
    rw [Nat.pow_succ, Nat.mul_comm, S_mul, Walk.cnt, ← hU.mix α hα β (fun r => W.cnt e k (W.out f r))]
    refine S_congr (fun c => ?_) _
    rw [← count_aux hU e k (W.out f ((α * c + β) % W.q)) (W.p * α)
      (W.p * ((α * c + β) / W.q) + W.A f ((α * c + β) % W.q)) (hU.mul α hα)]
    refine S_congr (fun u => ?_) _
    have h : α * (W.q * u + c) + β = α * c + β + W.q * (α * u) := by grind
    have h₁ : (α * (W.q * u + c) + β) % W.q = (α * c + β) % W.q := by rw [h, Nat.add_mul_mod_self_left]
    have h₂ : (α * (W.q * u + c) + β) / W.q = (α * c + β) / W.q + α * u := by rw [h, Nat.add_mul_div_left _ _ W.hq]
    rw [Walk.advs, Walk.adv, h₁, h₂]
    congr 4
    grind

/-- **The exact count**: of any `q^k` starting numbers in a row, `cnt e k (run f)` end in `e` within `k` rounds. -/
theorem count {U : Nat → Prop} (hU : Fair W U) (e k f β : Nat) :
    S (W.q ^ k) (fun t => ind e (W.advs k (.run f, t + β)).1) = W.cnt e k (.run f) := by
  have := count_aux hU e k (.run f) 1 β hU.one
  simpa using this

/-- If the count is positive, some start does it. -/
theorem some_start {U : Nat → Prop} (hU : Fair W U) {e k f : Nat} (β : Nat) (h : 0 < W.cnt e k (.run f)) :
    ∃ t, t < W.q ^ k ∧ (W.advs k (.run f, t + β)).1 = .fin e := by
  rw [← count hU e k f β] at h
  obtain ⟨t, ht, hg⟩ := S_pos h
  refine ⟨t, ht, ?_⟩
  cases hd : (W.advs k (.run f, t + β)).1 with
  | run f' => rw [hd] at hg; simp [ind] at hg
  | fin e' => rw [hd] at hg; simp only [ind] at hg; split at hg <;> simp_all

/-- Odd factors mix the parities. -/
theorem fair_two (h2 : W.q = 2) (hp : W.p % 2 = 1) : Fair W (fun α => α % 2 = 1) := by
  refine ⟨rfl, fun α h => by rw [Nat.mul_mod, hp, h], fun α h β g => ?_⟩
  rw [h2]
  simp only [S, Nat.mul_zero, Nat.mul_one, Nat.zero_add]
  rcases (by omega : β % 2 = 0 ∨ β % 2 = 1) with b | b
  · rw [b, show (α + β) % 2 = 1 by omega]
  · rw [b, show (α + β) % 2 = 0 by omega]; omega

/-- Factors prime to 3 mix the remainders mod 3. -/
theorem fair_three (h3 : W.q = 3) (hp : W.p % 3 ≠ 0) : Fair W (fun α => α % 3 ≠ 0) := by
  refine ⟨by decide, fun α h => ?_, fun α h β g => ?_⟩
  · rw [Nat.mul_mod]
    rcases (by omega : W.p % 3 = 1 ∨ W.p % 3 = 2) with a | a <;> rcases (by omega : α % 3 = 1 ∨ α % 3 = 2) with b | b <;>
      simp [a, b]
  · rw [h3]
    simp only [S, Nat.mul_zero, Nat.mul_one, Nat.zero_add]
    rcases (by omega : α % 3 = 1 ∨ α % 3 = 2) with a | a <;>
      rcases (by omega : β % 3 = 0 ∨ β % 3 = 1 ∨ β % 3 = 2) with b | b | b <;>
      simp [Nat.add_mod, Nat.mul_mod, a, b] <;> omega

/-! ## The machine -/

variable {Q : Type} {tr : Q → Bool → Option (Bool × Dir × Q)}

/-- What the machine does from `c` when the walk is at `x`: `C f n` is the configuration of a round, `G e` what the
ending `e` means. -/
def Does (tr : Q → Bool → Option (Bool × Dir × Q)) (C : Nat → Nat → Cfg Q) (G : Nat → Cfg Q → Prop) (c : Cfg Q) :
    D × Nat → Prop
  | (.run f, n) => Star tr c (C f n)
  | (.fin e, _) => G e c

/-- **The walk tells what the machine does**, if it does so for one round. -/
theorem follow {C : Nat → Nat → Cfg Q} {G : Nat → Cfg Q → Prop} (hG : ∀ e c c', Star tr c c' → G e c' → G e c)
    (step : ∀ f n, Does tr C G (C f n) (W.adv (.run f, n))) :
    ∀ k f n, Does tr C G (C f n) (W.advs k (.run f, n))
  | 0, _, _ => Star.refl _
  | k + 1, f, n => by
    have h := step f n
    rw [Walk.advs]
    generalize W.adv (.run f, n) = x at h
    obtain ⟨d, n'⟩ := x
    cases d with
    | fin e => rw [advs_fin]; exact h
    | run f' =>
      have ih := follow hG step k f' n'
      generalize W.advs k (.run f', n') = y at ih
      obtain ⟨d, n''⟩ := y
      cases d with
      | run g => exact h.trans ih
      | fin e => exact hG e _ _ h ih

end TM.FairShare
