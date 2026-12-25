import LongToken
import QueueMap

/-!
# A longer stretch of tokens 1 changes nothing but the next stretch

In each round the left end first works on a word `W` and sends walls into a stretch of tokens `1`, and then, with the number 0, it eats
such a stretch, one token in three visits (`eat_one`).  Two runs that differ only in the length of the stretch, by `d`, go
through the same round, and the next stretch differs by `5 d` (`Round.longer`, `Rounds.longer`).  Nothing is assumed about how far the walls have come: they
may reach the right end long before the round is over.

* `Shift k X Y`: a visit to `X` leaves two tokens, `1 1` or `0 2`, in front of `Y`.  `Delay k d X Z`: `d` such visits lead from `X` to `Z`.
  So `X` is `Z` seen through `d` more pairs of tokens.  For a stretch at the right end this is `delay_ones`.
* `Gear`: the ways in which walls cross such a stretch.  `Delay` is kept by each of them (`Delay.gear`) and by visits (`Delay.visit`), whatever `Z` is.
* `Round`: what one round needs, for one length of the stretch.  That every wall which comes to the stretch is one of the gears is part of it (`Does`).
-/

namespace H124153

open TM

/-- `n` tokens `1` in front of a tape. -/
def pre (n : Nat) (R : Tape) : Tape := app (tT (List.replicate n 1)) R

theorem pre_succ (n : Nat) (R : Tape) : pre (n + 1) R = app (tk 1) (pre n R) := by
  simp only [pre, List.replicate_succ, tokens_cons]

theorem pre_add (m n : Nat) (R : Tape) : pre (m + n) R = pre m (pre n R) := by
  simp only [pre, ← List.replicate_append_replicate, cut_tokens]

theorem next_pre (n : Nat) {R R' : Tape} (h : Next R R') : Next (pre n R) (pre n R') := next_tokens _ h

theorem ones_pre (m n : Nat) : ones (m + n) = pre m (ones n) := pre_add m n E

/-! ## Stretches, and the walls that cross them -/

/-- What a visit to a stretch leaves in front of the rest: `1 1` (`false`) or `0 2` (`true`). -/
def pair : Bool → Tape → Tape
  | false, R => app (tk 1) (app (tk 1) R)
  | true, R => app (tk 0) (app (tk 2) R)

def Shift : Bool → Tape → Tape → Prop
  | false, X, Y => Next X (pair false Y)
  | true, X, Y => Reg X 2 Y

theorem Shift.next {k : Bool} {X Y : Tape} (h : Shift k X Y) : Next X (pair k Y) := by
  cases k with
  | false => exact h
  | true => exact next_reg h

theorem next_pair (k : Bool) {R R' : Tape} (h : Next R R') : Next (pair k R) (pair k R') := by
  cases k <;> exact next_cons _ (next_cons _ h)

/-- A pair in front, and what a visit makes of the rest. -/
theorem shift_pair (k : Bool) {R R' : Tape} (h : Next R R') : Shift k (pair k R) R' := by
  cases k with
  | false => exact next_pair false h
  | true => exact reg_token (next_cons 2 h)

/-- The ways in which walls stand in a stretch. -/
inductive Gear : Bool → Bool → Type
  | one : Gear false false              -- a token 1
  | away : Gear false true              -- a wall and 0
  | back : Gear true false              -- a wall and 1
  | two : Gear true true                -- two walls and 0
  | ahead : Gear true true              -- a wall that is ahead

def Gear.on : {k k' : Bool} → Gear k k' → Tape → Tape
  | _, _, .one, X => app (tk 1) X
  | _, _, .away, X => app wall (app (tk 0) X)
  | _, _, .back, X => app wall (app (tk 1) X)
  | _, _, .two, X => app wall (app wall (app (tk 0) X))
  | _, _, .ahead, X => H124153.ahead 2 X

/-- **Each gear crosses one pair of tokens in one visit** and stands behind it as before. -/
theorem Shift.gear {k k' : Bool} (g : Gear k k') {X Y : Tape} (h : Shift k X Y) : Shift k' (g.on X) (g.on Y) := by
  cases g with
  | one => exact next_cons 1 h
  | away => exact reg_wall (reg_token h) (front_step 0 _)
  | back => exact next_token 1 1 0 h.next (.succ (front_step 1 Y) (.zero _))
  | two => exact reg_wall (reg_wall (reg_token h.next) (front_step 1 Y)) (front_two 0 Y)
  | ahead => exact reg_ahead 1 h.front

/-- `Z` seen through `d` more pairs of tokens. -/
inductive Delay (k : Bool) : Nat → Tape → Tape → Prop
  | zero (Z : Tape) : Delay k 0 Z Z
  | succ {d : Nat} {X Y Z : Tape} : Shift k X Y → Delay k d Y Z → Delay k (d + 1) X Z

theorem Delay.gear {k k' : Bool} (g : Gear k k') {d : Nat} {X Z : Tape} (h : Delay k d X Z) : Delay k' d (g.on X) (g.on Z) := by
  induction h with
  | zero => exact .zero _
  | succ s _ ih => exact .succ (s.gear g) ih

theorem delay_pair (k : Bool) {d : Nat} {X Y Z Z' : Tape} (s : Shift k X Y) (h : Delay k d Y Z) (n : Next Z Z') :
    Delay k (d + 1) (pair k Y) Z' := by
  induction h generalizing X with
  | zero => exact .succ (shift_pair k n) (.zero _)
  | succ s' _ ih => exact .succ (shift_pair k s'.next) (ih s' n)

/-- A visit to both tapes. -/
theorem Delay.visit {k : Bool} {d : Nat} {X Z Z' : Tape} (h : Delay k d X Z) (n : Next Z Z') : ∃ X', Next X X' ∧ Delay k d X' Z' := by
  cases h with
  | zero => exact ⟨Z', n, .zero _⟩
  | succ s h => exact ⟨_, s.next, delay_pair k s h n⟩

/-- At the right end: `d` tokens more are a delay by `d`. -/
theorem delay_ones (n : Nat) : ∀ d, Delay false d (ones (n + d)) (ones n)
  | 0 => .zero _
  | d + 1 => by
    refine .succ (Y := ones (n + d)) ?_ (delay_ones n d)
    have h := next_ones (n + d + 1)
    rwa [ones_succ (n + d + 1), ones_succ (n + d)] at h

/-- What happens to a stretch: visits, and gears that come to it. -/
inductive Op
  | visit
  | gear (k k' : Bool) (g : Gear k k')

inductive Does : Bool → Tape → List Op → Bool → Tape → Prop
  | nil (k : Bool) (X : Tape) : Does k X [] k X
  | visit {k k' : Bool} {X Y Z : Tape} {l : List Op} : Next X Y → Does k Y l k' Z → Does k X (.visit :: l) k' Z
  | gear {k k' k'' : Bool} {X Z : Tape} {l : List Op} (g : Gear k k') : Does k' (g.on X) l k'' Z → Does k X (.gear k k' g :: l) k'' Z

/-- **The same can be done to the longer stretch, and the delay stays the same.** -/
theorem Does.longer {k k' : Bool} {Z Z' : Tape} {l : List Op} (h : Does k Z l k' Z') : ∀ {d : Nat} {X : Tape}, Delay k d X Z →
    ∃ X', Does k X l k' X' ∧ Delay k' d X' Z' := by
  induction h with
  | nil => intro d X h; exact ⟨X, .nil _ _, h⟩
  | visit n _ ih =>
    intro d X h
    obtain ⟨Y, h1, h2⟩ := h.visit n
    obtain ⟨X', h3, h4⟩ := ih h2
    exact ⟨X', .visit h1 h3, h4⟩
  | gear g _ ih =>
    intro d X h
    obtain ⟨X', h3, h4⟩ := ih (h.gear g)
    exact ⟨X', .gear g h3, h4⟩

/-! ## The left end eats a stretch -/

/-- At least one step leads from `c` to `c'`. -/
def Leads (c c' : Config) : Prop := ∃ n, steps (n + 1) c = some c'

theorem Leads.trans {a b c : Config} : Leads a b → Leads b c → Leads a c
  | ⟨n, h⟩, ⟨m, h'⟩ => ⟨n + 1 + m, steps_congr H124153.trans (by omega) (steps_seq H124153.trans h h')⟩

/-- With the number 0 the token 1 is eaten in three visits, and the number is 0 again. -/
theorem eat_one {R0 R1 R2 R3 : Tape} (h0 : Next R0 R1) (h1 : Next R1 R2) (h2 : Next R2 R3) :
    Leads (conf (some 0) (app (tk 1) R0)) (conf (some 0) R3) := by
  obtain ⟨n0, s0⟩ := move_some (next_cons 1 h0) (.zero _)
  obtain ⟨n1, s1⟩ := move_some (next_cons 0 (next_cons 0 h1)) (.zero _)
  obtain ⟨n2, s2⟩ := move_none (next_cons 0 h2)
  have e : ∀ X : Tape, app (tT [0, 0]) X = app (tk 0) (app (tk 0) X) := fun X => by simp only [tokens_cons]; rfl
  simp only [e] at s0
  exact Leads.trans ⟨n0, s0⟩ (Leads.trans ⟨n1, s1⟩ ⟨n2, s2⟩)

/-- A tape that makes `e 0`, `e 1`, ... tokens 1 in front of itself. -/
def Makes (H : Nat → Tape) (e : Nat → Nat) : Prop := ∀ i, Next (H i) (pre (e i) (H (i + 1)))

/-- The tokens made in the first visits. -/
def made (e : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => made e n + e n

theorem made_le (e : Nat → Nat) (m : Nat) : ∀ n, made e m ≤ made e (m + n)
  | 0 => Nat.le_refl _
  | n + 1 => Nat.le_trans (made_le e m n) (Nat.le_add_right _ _)

/-- **The left end eats `K` tokens**, if there is one each time. -/
theorem eats {H : Nat → Tape} {e : Nat → Nat} (h : Makes H e) (a : Nat) : ∀ K, (∀ k < K + 1, k < a + made e (3 * k)) →
    Leads (conf (some 0) (pre a (H 0))) (conf (some 0) (pre (a + made e (3 * (K + 1)) - (K + 1)) (H (3 * (K + 1))))) := by
  have one : ∀ k b, Leads (conf (some 0) (pre (b + 1) (H (3 * k))))
      (conf (some 0) (pre (b + e (3 * k) + e (3 * k + 1) + e (3 * k + 2)) (H (3 * (k + 1))))) := by
    intro k b
    rw [pre_succ]
    have h0 := next_pre b (h (3 * k))
    have h1 := next_pre (b + e (3 * k)) (h (3 * k + 1))
    have h2 := next_pre (b + e (3 * k) + e (3 * k + 1)) (h (3 * k + 2))
    rw [← pre_add] at h0 h1 h2
    exact eat_one h0 h1 h2
  intro K
  induction K with
  | zero =>
    intro c
    have c0 := c 0 (by omega)
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by simp only [made] at c0; omega⟩
    have := one 0 b
    have m : made e (3 * (0 + 1)) = 0 + e (3 * 0) + e (3 * 0 + 1) + e (3 * 0 + 2) := rfl
    rwa [show b + e (3 * 0) + e (3 * 0 + 1) + e (3 * 0 + 2) = b + 1 + made e (3 * (0 + 1)) - (0 + 1) by omega] at this
  | succ K ih =>
    intro c
    have c0 := c (K + 1) (by omega)
    refine (ih fun k hk => c k (by omega)).trans ?_
    obtain ⟨b, hb⟩ : ∃ b, a + made e (3 * (K + 1)) - (K + 1) = b + 1 := ⟨a + made e (3 * (K + 1)) - (K + 1) - 1, by omega⟩
    have := one (K + 1) b
    rw [hb]
    have m : made e (3 * (K + 1 + 1)) = made e (3 * (K + 1)) + e (3 * (K + 1)) + e (3 * (K + 1) + 1) + e (3 * (K + 1) + 2) := rfl
    rwa [show b + e (3 * (K + 1)) + e (3 * (K + 1) + 1) + e (3 * (K + 1) + 2) = a + made e (3 * (K + 1 + 1)) - (K + 1 + 1) by omega] at this

/-- A delay by `d` in front of such a tape: first `d` visits make `1 1` each. -/
theorem Delay.makes {d : Nat} {X : Tape} {H : Nat → Tape} {e : Nat → Nat} (h : Makes H e) (hd : Delay false d X (H 0)) :
    ∃ H' e', Makes H' e' ∧ H' 0 = X ∧ (∀ i, H' (d + i) = H i) ∧ (∀ i, i ≤ d → made e' i = 2 * i) ∧ ∀ i, made e' (d + i) = 2 * d + made e i := by
  induction d generalizing X with
  | zero =>
    cases hd
    exact ⟨H, e, h, rfl, fun i => by rw [Nat.zero_add], fun i hi => by rw [Nat.le_zero.mp hi]; rfl, fun i => by simp⟩
  | succ d ih =>
    cases hd with
    | succ s hd =>
      obtain ⟨H', e', h1, h2, h3, h4, h5⟩ := ih hd
      let H2 : Nat → Tape := fun | 0 => X | i + 1 => H' i
      let e2 : Nat → Nat := fun | 0 => 2 | i + 1 => e' i
      have m : ∀ i, made e2 (i + 1) = 2 + made e' i := by
        intro i
        induction i with
        | zero => rfl
        | succ i ih => show made e2 (i + 1) + e' i = 2 + (made e' i + e' i); omega
      refine ⟨H2, e2, ?_, rfl, ?_, ?_, ?_⟩
      · intro i
        cases i with
        | zero =>
          show Next X (pre 2 (H' 0))
          rw [h2, pre_succ, pre_succ]
          exact s
        | succ i => exact h1 i
      · intro i
        rw [show d + 1 + i = d + i + 1 by omega]
        exact h3 i
      · intro i hi
        cases i with
        | zero => rfl
        | succ i => rw [m, h4 i (by omega)]; omega
      · intro i
        rw [show d + 1 + i = d + i + 1 by omega, m, h5]
        omega

/-! ## Rounds -/

/-- The left end with the number `l` (or `none`), a word `W` of tokens and walls, and a stretch of `N` tokens at the right end. -/
def tape (l : Option Nat) (W : List Bool) (N : Nat) : Config := conf l (app W (ones N))

/-- **One round.**  The left end works on `W`; `cut` tokens of the stretch belong to this part, the rest is a tape `X` of which only is used that
visits and gears act on it (`work`).  Then the number is 0, with `a` tokens 1 in front of what has become of the rest.  The left end
eats `K + 1` tokens (`ones_left`), and goes on in a way that does not depend on how many visits the right end has had (`after`). -/
structure Round (l : Option Nat) (W : List Bool) (N : Nat) (l' : Option Nat) (W' : List Bool) (N' : Nat) : Prop where
  parts : ∃ (cut n a K : Nat) (ops : List Op) (H : Nat → Tape) (e : Nat → Nat), N = cut + n ∧ 0 < a ∧
    (∀ X X', Does false X ops false X' → Leads (conf l (app W (pre cut X))) (conf (some 0) (pre a X'))) ∧
    Does false (ones n) ops false (H 0) ∧ Makes H e ∧ (∀ k < K + 1, k < a + made e (3 * k)) ∧
    ∀ i, ∃ m, steps m (conf (some 0) (pre (a + made e (3 * (K + 1) + i) - (K + 1)) (H (3 * (K + 1) + i)))) = some (tape l' W' (N' + i))

theorem Round.leads {l l' : Option Nat} {W W' : List Bool} {N N' : Nat} (h : Round l W N l' W' N') : Leads (tape l W N) (tape l' W' N') := by
  obtain ⟨cut, n, a, K, ops, H, e, rfl, _, work, does, makes, left, after⟩ := h.parts
  obtain ⟨m, s⟩ := (work _ _ does).trans (eats makes a K left)
  obtain ⟨m', s'⟩ := after 0
  have s := steps_seq trans s s'
  rw [← ones_pre] at s
  exact ⟨m + m', steps_congr trans (by omega) s⟩

/-- **A longer stretch**: `d` tokens more are `5 d` more in the next round, and nothing else changes. -/
theorem Round.longer {l l' : Option Nat} {W W' : List Bool} {N N' : Nat} (h : Round l W N l' W' N') (d : Nat) :
    Round l W (N + d) l' W' (N' + 5 * d) := by
  obtain ⟨cut, n, a, K, ops, H, e, rfl, ha, work, does, makes, left, after⟩ := h.parts
  obtain ⟨X, h1, h2⟩ := does.longer (delay_ones n d)
  obtain ⟨H', e', h3, rfl, h5, h6, h7⟩ := h2.makes makes
  refine ⟨cut, n + d, a, K + 2 * d, ops, H', e', by omega, ha, work, h1, h3, ?_, ?_⟩
  · intro k hk
    by_cases c : 3 * k ≤ d
    · rw [h6 _ c]; omega
    · obtain ⟨i, hi⟩ : ∃ i, 3 * k = d + i := ⟨3 * k - d, by omega⟩
      rw [hi, h7]
      by_cases c' : k < 2 * d
      · omega
      · have := left (k - 2 * d) (by omega)
        have m := made_le e (3 * (k - 2 * d)) (i - 3 * (k - 2 * d))
        rw [show 3 * (k - 2 * d) + (i - 3 * (k - 2 * d)) = i by omega] at m
        omega
  · intro i
    have h := after (5 * d + i)
    rw [show 3 * (K + 2 * d + 1) + i = d + (3 * (K + 1) + (5 * d + i)) by omega, h5, h7,
      show a + (2 * d + made e (3 * (K + 1) + (5 * d + i))) - (K + 2 * d + 1) = a + made e (3 * (K + 1) + (5 * d + i)) - (K + 1) by omega,
      Nat.add_assoc N']
    exact h

/-- Rounds one after another. -/
inductive Rounds : Nat → Option Nat → List Bool → Nat → Option Nat → List Bool → Nat → Prop
  | zero (l : Option Nat) (W : List Bool) (N : Nat) : Rounds 0 l W N l W N
  | succ {k : Nat} {l l' l'' : Option Nat} {W W' W'' : List Bool} {N N' N'' : Nat} :
      Round l W N l' W' N' → Rounds k l' W' N' l'' W'' N'' → Rounds (k + 1) l W N l'' W'' N''

/-- **After `k` rounds** the difference is `5^k` times as large. -/
theorem Rounds.longer {k : Nat} {l l' : Option Nat} {W W' : List Bool} {N N' : Nat} (h : Rounds k l W N l' W' N') :
    ∀ d, Rounds k l W (N + d) l' W' (N' + 5 ^ k * d) := by
  induction h with
  | zero => intro d; rw [Nat.pow_zero, Nat.one_mul]; exact .zero _ _ _
  | succ r _ ih =>
    intro d
    have h := ih (5 * d)
    rw [← Nat.mul_assoc, ← Nat.pow_succ] at h
    exact .succ (r.longer d) h

theorem Rounds.steps {k : Nat} {l l' : Option Nat} {W W' : List Bool} {N N' : Nat} (h : Rounds k l W N l' W' N') :
    ∃ n, k ≤ n ∧ H124153.steps n (tape l W N) = some (tape l' W' N') := by
  induction h with
  | zero => exact ⟨0, Nat.le_refl _, rfl⟩
  | succ r _ ih =>
    obtain ⟨n, h⟩ := r.leads
    obtain ⟨m, hm, h'⟩ := ih
    exact ⟨n + 1 + m, by omega, steps_seq trans h h'⟩

/-- **If the rounds go on for ever for one length, then the machine never halts from this length or any longer one.** -/
theorem never_halts {l : Option Nat} {W : List Bool} {N : Nat} (h : ∀ k, ∃ l' W' N', Rounds k l W N l' W' N') (d : Nat) :
    ¬ Halts trans (tape l W (N + d)) := by
  apply not_halts_of_forall
  intro k
  obtain ⟨l', W', N', r⟩ := h k
  obtain ⟨n, hn, s⟩ := (r.longer d).steps
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  exact steps_le trans s

#print axioms Round.longer
#print axioms Rounds.longer
#print axioms never_halts

end H124153
