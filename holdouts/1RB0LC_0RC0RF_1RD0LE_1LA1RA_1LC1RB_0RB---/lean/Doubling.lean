/-!
# Period doubling from gate to gate

While no front gate is short, exactly one marker crosses each gate per cycle.  Number the crossings of gate `j` by
`i = 0, 1, 2, ...` and write

* `n i` for the words of the gate just before crossing `i`,
* `a i` for `(words + flag) mod 2` there (1: the marker leaves a waiting frontier behind the gate),
* `t i` for the visits the gate gets between crossing `i` and crossing `i + 1`.

`visits_next` turns the rules of `FrontierGate.lean` for one block of visits into the recurrence `Next` for the gate behind.
How the blocks of neighbouring gates interleave (that the waiting phases are over before the next crossing) is the
hypothesis "no gate is short"; it is explained in decode/NOTES.md, and the recurrence is compared there with the
simulator.  From `Next` on everything is proved here:

* `doubling`: if a gate repeats with period `P`, a multiple of 3 (its lengths and visits up to a constant), the next one
  repeats with period `2 P`; `tripling`: if 3 does not divide `P`, with period `3 P`;
* `all_gates`: behind a gate with period 1, gate `j` repeats with a period `3 * 2 ^ j`.
-/

namespace H104920.Doubling

/-! ## From the rules to the recurrence -/

/-- Visits handed on by a gate with flag `f` that is given `t`. -/
def passed (f t : Int) : Int := if f = 0 then (t + 1) / 2 else t / 2

/-- Visits the part behind gets while the marker crosses a gate of `n` words with flag `f` (`marker_wait`, `marker_pass`). -/
def crossing (f n : Int) : Int := if f = 0 then n / 2 + 1 else (n + 1) / 2

/-- Visits that reach the next gate between two crossings of it, not counting the visit that starts the crossing.
After a crossing with `a = 1` the gate has flag 0 and the frontier waits for three visits, of which the third hands one
visit on (it comes before the marker) and leaves the flag at 1; after one with `a = 0` it has flag 1.  Then, in both
cases, the first visit handed on starts the crossing of the next gate, and the rest are plain visits.  Then the
marker crosses this gate again (`n'` words, flag `f'`, `a'`), and if `a' = 1` one more visit comes with the third
waiting phase. -/
def handed (a t n' f' a' : Int) : Int :=
  (if a = 1 then passed 1 (t - 3) - 1 else passed 1 t - 1) + crossing f' n' + a'

/-- The flag before the next crossing. -/
def flagAfter (a t : Int) : Int := if a = 1 then t % 2 else (1 + t) % 2

theorem visits_next (a t n' f' a' : Int) (ha : a = 0 ∨ a = 1) (hf : f' = flagAfter a t)
    (ha' : a' = (n' + f') % 2) :
    2 * handed a t n' f' a' = t + n' + a' - 3 * a - 1 := by
  subst ha'; subst hf
  unfold handed passed crossing flagAfter
  rcases ha with rfl | rfl <;> simp <;> split <;> omega

/-- One gate: the numbers `a`, `n`, `t` at its crossings. -/
structure Gate where
  a : Nat → Int
  n : Nat → Int
  t : Nat → Int

/-- The recurrence between a gate `g` and the one behind it, `h`. -/
structure Next (g h : Gate) : Prop where
  visits : ∀ i, 2 * h.t i = g.t i + g.n (i + 1) + g.a (i + 1) - 3 * g.a i - 1
  words : ∀ i, h.n (i + 1) = h.n i + h.a i - g.a (i + 1)
  bit : ∀ i, h.a i = 0 ∨ h.a i = 1
  parity : ∀ i, h.a (i + 1) = (h.n (i + 1) + 1 + h.a i + h.t i) % 2

/-- The gate repeats with period `P`, up to a constant change of its length and of its visits. -/
def Repeats (g : Gate) (P : Nat) : Prop :=
  (∀ i, g.a (i + P) = g.a i) ∧ (∃ c, ∀ i, g.n (i + P) = g.n i + c) ∧ (∃ c, ∀ i, g.t (i + P) = g.t i + c)

theorem Repeats.mul {g : Gate} {P : Nat} (h : Repeats g P) (k : Nat) : Repeats g (k * P) := by
  obtain ⟨ha, ⟨c, hc⟩, ⟨d, hd⟩⟩ := h
  induction k with
  | zero => exact ⟨by simp, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  | succ k ih =>
    obtain ⟨ia, ⟨c', ic⟩, ⟨d', id⟩⟩ := ih
    have e : ∀ i, i + (k + 1) * P = (i + k * P) + P := by intro i; rw [Nat.succ_mul]; omega
    refine ⟨fun i => ?_, ⟨c' + c, fun i => ?_⟩, ⟨d' + d, fun i => ?_⟩⟩
    · rw [e, ha, ia]
    · rw [e, hc, ic]; omega
    · rw [e, hd, id]; omega

variable {g h : Gate}

/-- Whether crossing `i + P` differs from crossing `i`. -/
def diff (h : Gate) (P i : Nat) : Int := (h.a (i + P) + h.a i) % 2

/-- Three differences in a row add up to an even number: they follow the Fibonacci numbers mod 2. -/
theorem diff_fib (nx : Next g h) {P : Nat} (rp : Repeats g P) (i : Nat) :
    diff h P (i + 2) = (diff h P (i + 1) + diff h P i) % 2 := by
  obtain ⟨ha, ⟨c, hc⟩, ⟨d, hd⟩⟩ := rp
  have e1 : i + 1 + P = i + P + 1 := by omega
  have e2 : i + 2 + P = i + P + 1 + 1 := by omega
  have v0 := nx.visits i; have v0' := nx.visits (i + P)
  have v1 := nx.visits (i + 1); have v1' := nx.visits (i + P + 1)
  have w0 := nx.words i; have w0' := nx.words (i + P)
  have w1 := nx.words (i + 1); have w1' := nx.words (i + P + 1)
  have p0 := nx.parity i; have p0' := nx.parity (i + P)
  have p1 := nx.parity (i + 1); have p1' := nx.parity (i + P + 1)
  have a0 := ha i; have a1 := ha (i + 1); have a2 := ha (i + 2)
  have n1 := hc (i + 1); have n2 := hc (i + 2)
  have t0 := hd i; have t1 := hd (i + 1)
  rw [e1] at a1 n1 t1; rw [e2] at a2 n2
  unfold diff; rw [e1, e2]
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

theorem diff_three (nx : Next g h) {P : Nat} (rp : Repeats g P) (i : Nat) :
    diff h P (i + 3) = diff h P i := by
  have h1 := diff_fib nx rp i
  have h2 := diff_fib nx rp (i + 1)
  have r : diff h P i = 0 ∨ diff h P i = 1 := by unfold diff; omega
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

theorem diff_mul (nx : Next g h) {P : Nat} (rp : Repeats g P) (i k : Nat) :
    diff h P (i + 3 * k) = diff h P i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show i + 3 * (k + 1) = i + 3 * k + 3 by omega, diff_three nx rp, ih]

/-- If the bits of the gate behind repeat, so do its lengths and visits. -/
theorem repeats_of_bits (nx : Next g h) {Q : Nat} (rq : Repeats g Q) (hb : ∀ i, h.a (i + Q) = h.a i) :
    Repeats h Q := by
  obtain ⟨ha, ⟨c, hc⟩, ⟨d, hd⟩⟩ := rq
  refine ⟨hb, ⟨h.n Q - h.n 0, fun i => ?_⟩, ⟨h.t Q - h.t 0, fun i => ?_⟩⟩
  · induction i with
    | zero => simp; omega
    | succ i ih =>
      have w := nx.words i; have w' := nx.words (i + Q)
      have a1 := ha (i + 1); have b := hb i
      rw [show i + 1 + Q = i + Q + 1 by omega] at *
      omega
  · have key : ∀ i, 2 * h.t (i + Q) = 2 * h.t i + d + c := by
      intro i
      have v := nx.visits i; have v' := nx.visits (i + Q)
      have a0 := ha i; have a1 := ha (i + 1); have n1 := hc (i + 1); have t0 := hd i
      rw [show i + 1 + Q = i + Q + 1 by omega] at *
      omega
    have k0 := key 0; have ki := key i
    rw [Nat.zero_add] at k0
    omega

/-- **Doubling.** -/
theorem doubling (nx : Next g h) {P : Nat} (rp : Repeats g P) (h3 : P % 3 = 0) : Repeats h (2 * P) := by
  refine repeats_of_bits nx (rp.mul 2) fun i => ?_
  have e := diff_mul nx rp i (P / 3)
  rw [show 3 * (P / 3) = P by omega] at e
  have b0 := nx.bit i; have b1 := nx.bit (i + P); have b2 := nx.bit (i + P + P)
  unfold diff at e
  rw [show i + 2 * P = i + P + P by omega]
  omega

/-- **Tripling**, when the period of the gate in front is not a multiple of 3 yet. -/
theorem tripling (nx : Next g h) {P : Nat} (rp : Repeats g P) (h3 : P % 3 ≠ 0) : Repeats h (3 * P) := by
  refine repeats_of_bits nx (rp.mul 3) fun i => ?_
  have b0 := nx.bit i; have b3 := nx.bit (i + P + P + P)
  have r1 : diff h P (i + P) = diff h P (i + P % 3) := by
    have e := diff_mul nx rp (i + P % 3) (P / 3)
    rwa [show i + P % 3 + 3 * (P / 3) = i + P by omega] at e
  have r2 : diff h P (i + P + P) = diff h P (i + P % 3 + P % 3) := by
    have e := diff_mul nx rp (i + P % 3 + P % 3) (P / 3 + P / 3)
    rwa [show i + P % 3 + P % 3 + 3 * (P / 3 + P / 3) = i + P + P by omega] at e
  have f0 := diff_fib nx rp i
  have f3 := diff_three nx rp i; have f4 := diff_three nx rp (i + 1)
  have r : diff h P i = 0 ∨ diff h P i = 1 := by unfold diff; omega
  have s : (diff h P i + diff h P (i + P) + diff h P (i + P + P)) % 2 = 0 := by
    rcases (by omega : P % 3 = 1 ∨ P % 3 = 2) with hp | hp <;> rw [hp] at r1 r2 <;>
      simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega
  unfold diff at s
  rw [show i + 3 * P = i + P + P + P by omega]
  omega

/-- **Speed limits.** If the gate behind does not already repeat with period `P`, then of any three crossings in a row
exactly two differ from the crossing `P` later.  So these six bits have between two and four ones, and the share of
ones over the period `2 P` is between 1/3 and 2/3. -/
theorem two_of_three (nx : Next g h) {P : Nat} (rp : Repeats g P) (hno : ¬ Repeats h P) (i : Nat) :
    let s := h.a i + h.a (i + 1) + h.a (i + 2) + h.a (i + P) + h.a (i + 1 + P) + h.a (i + 2 + P)
    2 ≤ s ∧ s ≤ 4 := by
  have hd : ¬ (diff h P i = 0 ∧ diff h P (i + 1) = 0) := by
    rintro ⟨d0, d1⟩
    have all : ∀ k, diff h P (i + k) = 0 ∧ diff h P (i + k + 1) = 0 := by
      intro k
      induction k with
      | zero => exact ⟨d0, d1⟩
      | succ k ih =>
        have f := diff_fib nx rp (i + k)
        refine ⟨ih.2, ?_⟩
        rw [show i + (k + 1) + 1 = i + k + 2 by omega, f, ih.1, ih.2]; rfl
    refine hno (repeats_of_bits nx rp fun k => ?_)
    have e := diff_mul nx rp k i
    have z := (all (k + 2 * i)).1
    rw [show i + (k + 2 * i) = k + 3 * i by omega, e] at z
    have b0 := nx.bit k; have b1 := nx.bit (k + P)
    unfold diff at z; omega
  have f := diff_fib nx rp i
  have b0 := nx.bit i; have b1 := nx.bit (i + 1); have b2 := nx.bit (i + 2)
  have c0 := nx.bit (i + P); have c1 := nx.bit (i + 1 + P); have c2 := nx.bit (i + 2 + P)
  unfold diff at hd f
  rcases b0 with b0 | b0 <;> rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2 <;> rcases c0 with c0 | c0 <;>
    rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rw [b0, b1, c0, c1] at hd <;> rw [b0, b1, b2, c0, c1, c2] at f <;>
    simp only [b0, b1, b2, c0, c1, c2] <;> revert hd f <;> decide

/-- The length of a gate changes by the ones of its own bits minus the ones of the gate in front. -/
theorem words_sum (nx : Next g h) (k : Nat) :
    h.n k + (List.range k).foldr (fun i s => g.a (i + 1) + s) 0 = h.n 0 + (List.range k).foldr (fun i s => h.a i + s) 0 := by
  have gen : ∀ (f : Nat → Int) (l : List Nat) (z : Int), l.foldr (fun i s => f i + s) z = l.foldr (fun i s => f i + s) 0 + z := by
    intro f l z
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.foldr_cons]; rw [ih]; omega
  induction k with
  | zero => simp
  | succ k ih =>
    have w := nx.words k
    simp only [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, Int.add_zero]
    rw [gen (fun i => g.a (i + 1)), gen h.a]
    omega

/-- Behind a gate with period 1, the `j`-th gate repeats with period `3 * 2 ^ j`. -/
theorem all_gates (G : Nat → Gate) (nx : ∀ j, Next (G j) (G (j + 1))) (h0 : Repeats (G 0) 1) (j : Nat) :
    Repeats (G j) (3 * 2 ^ j) := by
  induction j with
  | zero => exact h0.mul 3
  | succ j ih =>
    have := doubling (nx j) ih (Nat.mul_mod_right 3 _)
    rwa [show 2 * (3 * 2 ^ j) = 3 * 2 ^ (j + 1) by rw [Nat.pow_succ]; omega] at this

/-- The change of a gate's length over a whole period is what the waiting frontiers behind it bring minus what those
in front of it take: the lengths after `k` periods are known exactly. -/
theorem after_periods {P : Nat} (rp : Repeats g P) : ∃ c : Int, ∀ k i : Nat, g.n (i + k * P) = g.n i + k * c := by
  obtain ⟨_, ⟨c, hc⟩, _⟩ := rp
  refine ⟨c, fun k i => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show i + (k + 1) * P = i + k * P + P by rw [Nat.succ_mul]; omega, hc, ih, Int.natCast_succ, Int.add_mul]
    omega

end H104920.Doubling

#print axioms H104920.Doubling.visits_next
#print axioms H104920.Doubling.tripling
#print axioms H104920.Doubling.two_of_three
#print axioms H104920.Doubling.words_sum
#print axioms H104920.Doubling.all_gates
#print axioms H104920.Doubling.after_periods
