import RoundMap

/-! # Reading the queue

What the counter does with the blocks at the front, whatever is behind them and whatever it pushes.  `Go m x l m' x' l'`:
from level `m`, counter `x`, front blocks `l`, any more blocks and any last block, some rounds lead to level `m'`,
counter `x'` and front blocks `l'`, with more blocks pushed behind.  Four moves are enough:

* `up`: `x ≥ v m + 2` goes to level `m+1` with `x - v m - 1`;
* `climb`: `x ≤ v m` rises to `v m` or `v m + 1`, whichever has its parity;
* `eat`: `x = v m` uses up the front block `a` and goes to level `m+1` with `a + 1`;
* `zero`: `x = v m + 1` adds 1 to the front block and goes to level `m+1` with 1, for every size of the block that is
  neither fatal nor one of the five exact sizes. -/

namespace H97509

set_option linter.unusedSimpArgs false

theorem Rounds.trans {s t u : Nums} (h : Rounds s t) (k : Rounds t u) : Rounds s u := by
  induction h with
  | refl => exact k
  | step a _ ih => exact .step a (ih k)

theorem Rounds.one {s t : Nums} (h : Round s t) : Rounds s t := .step h (.refl _)
theorem Rounds.next {s t : Nums} (h : Next s t) : Rounds s t := .one (.inl h)

/-! ### Rounds that eat known blocks

`Go m x l m' x' l'`: at level `m` with counter `x` and the blocks `l` in front, rounds lead to `m'`, `x'`, `l'`, whatever stands
behind.  They push some blocks `w`; `Go` says how many, how large (compared with the total `S` of all blocks) and what the
new total is. -/

/-- the total `N` right after an `up` -/
def Tied (m x S N : Nat) : Prop := N + 1 = S + x ∧ (S + x + v m + v (m+1)) % 2 = 1

/-- the blocks `S` have `e` doublings of a number between `lo` and `hi`, with `V` to spare -/
def Sz (V lo hi e S : Nat) : Prop := 2^e * lo + V ≤ S ∧ S + V ≤ 2^e * hi

/-- how large the numbers in front are -/
def Wt (m x : Nat) (l : List Nat) : Nat := x + v (m+1) + l.sum + l.length + 1

/-- the last block is half of the total -/
def Half (b S : Nat) : Prop := 999 * S ≤ 2000 * b ∧ 2000 * b ≤ 1001 * S

/-- `b` is `p/q` times `a`, up to one percent -/
def Near (p q a b : Nat) : Prop := 99 * (p * a) ≤ 100 * (q * b) ∧ 100 * (q * b) ≤ 101 * (p * a)

/-- the ratios of neighbours in the queue -/
def Rat (a b : Nat) : Prop := Near 2 1 a b ∨ Near 6 1 a b ∨ Near 4 3 a b ∨ Near 14 1 a b ∨ Near 8 7 a b ∨ Near 4 1 a b

/-- which ratio may follow which: 0 after a ratio 2, 4/3 or 8/7, 1 after 6 or 4, 2 after 14 (a block of 7 times the total, pushed by `upper`) -/
def Tg (t a b t' : Nat) : Prop :=
  (t = 0 ∧ Near 2 1 a b ∧ t' = 0) ∨ (t = 0 ∧ Near 6 1 a b ∧ t' = 1) ∨ (t = 1 ∧ Near 4 3 a b ∧ t' = 0) ∨ (t = 0 ∧ Near 14 1 a b ∧ t' = 2) ∨
    (t = 2 ∧ Near 8 7 a b ∧ t' = 0) ∨ (t = 1 ∧ Near 4 1 a b ∧ t' = 1)

theorem Tg.rat {t a b t' : Nat} (h : Tg t a b t') : Rat a b := by
  unfold Rat; rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> simp [h]

/-- the blocks `w` behind `b`, the last one half of the total; the blocks after a ratio 14 have the property `P` -/
def Ch (P : Nat → Prop) : Nat → Nat → List Nat → Nat → Prop
  | t, b, [], S => t = 0 ∧ Half b S
  | t, b, c :: w, S => ∃ t', Tg t b c t' ∧ (t' = 2 → P c) ∧ Ch P t' c w S

theorem Ch.trans {P : Nat → Prop} {S S' : Nat} {w' : List Nat} (h' : ∀ b, Half b S → Ch P 0 b w' S') : ∀ (w : List Nat) (t b : Nat), Ch P t b w S → Ch P t b (w ++ w') S'
  | [], t, b, h => by obtain ⟨rfl, h⟩ := h; exact h' b h
  | c :: w, _, _, ⟨t', h1, h2, h3⟩ => ⟨t', h1, h2, Ch.trans h' w t' c h3⟩

theorem Ch.mono {P Q : Nat → Prop} {S : Nat} (h' : ∀ c, P c → Q c) : ∀ (w : List Nat) (t b : Nat), Ch P t b w S → Ch Q t b w S
  | [], _, _, h => h
  | c :: w, _, _, ⟨t', h1, h2, h3⟩ => ⟨t', h1, fun h => h' _ (h2 h), Ch.mono h' w t' c h3⟩

/-- the blocks grow by a factor of at most 4, from `A` on -/
def Gw : Nat → List Nat → Prop
  | _, [] => True
  | A, c :: w => c ≤ A ∧ Gw (4*A) w

theorem Gw.mono : ∀ {w : List Nat} {A B : Nat}, A ≤ B → Gw A w → Gw B w
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, h, k => ⟨Nat.le_trans k.1 h, k.2.mono (by omega)⟩

theorem Gw.trans {w' : List Nat} : ∀ {w : List Nat} {A : Nat}, Gw A w → Gw (4^w.length * A) w' → Gw A (w ++ w')
  | [], A, _, k => by simpa using k
  | c :: w, A, h, k => ⟨h.1, h.2.trans (by rw [List.length_cons, Nat.pow_succ, Nat.mul_assoc] at k; exact k)⟩

theorem Gw.of_le : ∀ {w : List Nat} {A : Nat}, (∀ c ∈ w, c ≤ A) → Gw A w
  | [], _, _ => trivial
  | c :: w, A, h => ⟨h c (by simp), Gw.of_le fun d hd => Nat.le_trans (h d (by simp [hd])) (by omega)⟩

theorem Rat.le {a b : Nat} (h : Rat a b) : a ≤ b := by
  unfold Rat Near at h; omega

/-- a chain only grows -/
theorem Ch.le {P : Nat → Prop} {S : Nat} : ∀ {w : List Nat} {t b : Nat}, Ch P t b w S → b ≤ S ∧ ∀ c ∈ w, c ≤ S
  | [], t, b, h => ⟨by unfold Ch Half at h; omega, by simp⟩
  | c :: w, t, b, ⟨t', h0, _, h⟩ => by
    obtain ⟨h1, h2⟩ := Ch.le h
    refine ⟨Nat.le_trans h0.rat.le h1, fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h1
    · exact h2 d hd

/-- `c` is `k * S`, up to `d` -/
def Ab (d S k c : Nat) : Prop := k * S ≤ c + d ∧ c ≤ k * S + d

/-- what `n` pushes with `e` doublings do to the numbers in front -/
structure Law (m x : Nat) (l : List Nat) (m' x' : Nat) (l' : List Nat) (n e : Nat) : Prop where
  count : n + (x + v (m+1) + l.sum + l.length) = x' + v (m'+1) + l'.sum + l'.length
  par : (n + m + l.length) % 2 = (m' + l'.length) % 2
  dbl : 2*e + m' + l.length = 3*n + m + l'.length

/-- `c` is 7 times a total that had doubled `u` times, `u` in the list -/
def Ev (lo hi e0 : Nat) (us : List Nat) (c : Nat) : Prop := ∃ u ∈ us, 7 * 2^(e0+u) * lo ≤ c ∧ c ≤ 7 * 2^(e0+u) * hi

/-- what the pushes `w` do to the total `S`; `us` are the doublings before the blocks of 7 times the total -/
structure Push (st st' e : Nat) (us : List Nat) (S : Nat) (w : List Nat) (S' : Nat) : Prop where
  size : ∀ V lo hi e0, 1000 * st' ≤ V → Sz V lo hi e0 S → Sz V lo hi (e0 + e) S'
  big : ∃ f, 1 ≤ f ∧ (w = [] ∨ 2 ≤ f) ∧ st' ≤ f * st ∧ (10000000 * st ≤ S → f * S ≤ S')
  ch : 10000000 * st ≤ S → ∀ V lo hi e0, 1000 * st' ≤ V → Sz V lo hi e0 S → ∀ b, Half b S → Ch (Ev lo hi e0 us) 0 b w S'
  grow : 1 ≤ st → 10000000 * st ≤ S → S' ≤ 4^w.length * S ∧ Gw (1024 * S) w

/-- the same with `e` and `us` known -/
def GoU (e : Nat) (us : List Nat) (m x : Nat) (l : List Nat) (m' x' : Nat) (l' : List Nat) : Prop :=
  ∃ n, Law m x l m' x' l' n e ∧ ∀ z N, ∃ w N', w.length = n ∧
    Rounds ⟨m, x, l ++ z, N⟩ ⟨m', x', l' ++ (z ++ w), N'⟩ ∧ (Tied m x (l ++ z).sum N → Tied m' x' (l' ++ (z ++ w)).sum N' ∧
    Push (Wt m x l) (Wt m' x' l') e us (l ++ z).sum w (l' ++ (z ++ w)).sum)

/-- `u = false`: no block of 7 times the total is pushed -/
def Go (u : Bool) (m x : Nat) (l : List Nat) (m' x' : Nat) (l' : List Nat) : Prop :=
  ∃ e us, (u = false → us = []) ∧ GoU e us m x l m' x' l'

theorem GoU.go {e m x m' x' : Nat} {l l' : List Nat} (u : Bool) (h : GoU e [] m x l m' x' l') : Go u m x l m' x' l' := ⟨e, [], fun _ => rfl, h⟩

theorem GoU.refl (m x : Nat) (l : List Nat) : GoU 0 [] m x l m x l :=
  ⟨0, ⟨by omega, by omega, by omega⟩, fun z N => ⟨[], N, rfl, by simpa using .refl _, fun h => ⟨by simpa using h,
    ⟨fun V lo hi e0 _ h => by simpa using h, ⟨1, by omega, by simp, by omega, fun _ => by simp⟩, fun _ _ _ _ _ _ _ b h => by simpa [Ch] using h,
      fun _ _ => ⟨by simp, trivial⟩⟩⟩⟩⟩

theorem Go.refl (u : Bool) (m x : Nat) (l : List Nat) : Go u m x l m x l := (GoU.refl m x l).go u

/-- what is small stays small -/
theorem Push.small {a b e S S' : Nat} {us w : List Nat} (h : Push a b e us S w S') {K : Nat} (hK : 10000000 ≤ K) (hs : K * a ≤ S) : K * b ≤ S' := by
  obtain ⟨f, h1, h0, h2, h3⟩ := h.big
  have := h3 (Nat.le_trans (Nat.mul_le_mul_right a hK) hs)
  calc K * b ≤ K * (f * a) := Nat.mul_le_mul_left _ h2
    _ = f * (K * a) := by rw [Nat.mul_left_comm]
    _ ≤ f * S := Nat.mul_le_mul_left _ hs
    _ ≤ S' := this

theorem Push.trans {a b c e e' S S' S'' : Nat} {us us' w w' : List Nat} (h : Push a b e us S w S') (k : Push b c e' us' S' w' S'')
    (h3 : b ≤ c) (h4 : 1 ≤ b) : Push a c (e+e') (us ++ us'.map (e + ·)) S (w ++ w') S'' := by
  refine ⟨fun V lo hi e0 hV hs => ?_, ?_, fun hs V lo hi e0 hV hz b hb => ?_, fun ha hs => ?_⟩
  · rw [← Nat.add_assoc]
    exact k.size V lo hi _ hV (h.size V lo hi e0 (by omega) hs)
  · obtain ⟨f, h1, h0, h2, h3⟩ := h.big
    obtain ⟨g, k1, k0, k2, k3⟩ := k.big
    refine ⟨g * f, Nat.mul_pos k1 h1, ?_, ?_, fun hs => ?_⟩
    · rcases h0 with h0 | h0
      · rcases k0 with k0 | k0
        · exact .inl (by simp [h0, k0])
        · exact .inr (Nat.mul_le_mul k0 h1)
      · exact .inr (Nat.mul_le_mul k1 h0)
    · rw [Nat.mul_assoc]; exact Nat.le_trans k2 (Nat.mul_le_mul_left _ h2)
    · rw [Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (h3 hs)) (k3 (h.small (Nat.le_refl _) hs))
  · refine Ch.trans (fun b' hb' => (k.ch (h.small (Nat.le_refl _) hs) V lo hi (e0+e) hV (h.size V lo hi e0 (by omega) hz) b' hb').mono ?_ _ _ _) w 0 b
      ((h.ch hs V lo hi e0 (by omega) hz b hb).mono ?_ _ _ _)
    · rintro c ⟨u, hu, h1, h2⟩
      refine ⟨e + u, List.mem_append_right _ (List.mem_map_of_mem hu), ?_⟩
      rw [← Nat.add_assoc]; exact ⟨h1, h2⟩
    · rintro c ⟨u, hu, h1⟩
      exact ⟨u, List.mem_append_left _ hu, h1⟩
  · obtain ⟨p1, p2⟩ := h.grow ha hs
    obtain ⟨q1, q2⟩ := k.grow h4 (h.small (Nat.le_refl _) hs)
    refine ⟨?_, p2.trans (q2.mono (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ p1))⟩
    rw [List.length_append, Nat.pow_add, Nat.mul_comm (4^_), Nat.mul_assoc]
    exact Nat.le_trans q1 (Nat.mul_le_mul_left _ p1)

theorem GoU.trans {e e' m x m' x' m'' x'' : Nat} {us us' l l' l'' : List Nat} (h : GoU e us m x l m' x' l') (k : GoU e' us' m' x' l' m'' x'' l'') :
    GoU (e+e') (us ++ us'.map (e + ·)) m x l m'' x'' l'' := by
  obtain ⟨n, ⟨a1, a2, a3⟩, h⟩ := h
  obtain ⟨n', ⟨b1, b2, b3⟩, k⟩ := k
  refine ⟨n + n', ⟨by omega, by omega, by omega⟩, fun z N => ?_⟩
  obtain ⟨w, N', c, r, s⟩ := h z N
  obtain ⟨w', N'', c', r', s'⟩ := k (z ++ w) N'
  rw [List.append_assoc] at r' s'
  refine ⟨w ++ w', N'', by simp [c, c'], r.trans r', fun ht => ?_⟩
  obtain ⟨t, s⟩ := s ht
  obtain ⟨t', s'⟩ := s' t
  exact ⟨t', s.trans s' (by unfold Wt; omega) (by unfold Wt; omega)⟩

/-- blocks further behind do not matter -/
theorem GoU.app {e m x m' x' : Nat} {us l l' : List Nat} (h : GoU e us m x l m' x' l') (y : List Nat) :
    GoU e us m x (l ++ y) m' x' (l' ++ y) := by
  obtain ⟨n, ⟨a1, a2, a3⟩, h⟩ := h
  refine ⟨n, ⟨by simp; omega, by simp; omega, by simp; omega⟩, fun z N => ?_⟩
  obtain ⟨w, N', c, r, h⟩ := h (y ++ z) N
  refine ⟨w, N', c, by simpa using r, fun ht => ?_⟩
  rw [List.append_assoc] at ht
  obtain ⟨t, ⟨s1, s2, s3, s4⟩⟩ := h ht
  have g1 : Wt m x (l ++ y) = Wt m x l + y.sum + y.length := by simp [Wt]; omega
  have g2 : Wt m' x' (l' ++ y) = Wt m' x' l' + y.sum + y.length := by simp [Wt]; omega
  simp only [List.append_assoc] at s1 s2 s3 s4 t ⊢
  refine ⟨t, ⟨fun V lo hi e0 hV => s1 V lo hi e0 (by omega), ?_, fun hs V lo hi e0 hV => s3 (by omega) V lo hi e0 (by omega), fun h1 hs => ?_⟩⟩
  rotate_left
  · exact s4 (by unfold Wt; omega) (by omega)
  obtain ⟨f, f1, f0, f2, f3⟩ := s2
  refine ⟨f, f1, f0, ?_, fun hs => f3 (by omega)⟩
  have := Nat.mul_le_mul_right (y.sum + y.length) f1
  rw [g1, g2, Nat.add_assoc, Nat.add_assoc, Nat.mul_add]
  omega

theorem Go.trans {u : Bool} {m x m' x' m'' x'' : Nat} {l l' l'' : List Nat} (h : Go u m x l m' x' l') (k : Go u m' x' l' m'' x'' l'') :
    Go u m x l m'' x'' l'' := by
  obtain ⟨e, us, h0, h⟩ := h
  obtain ⟨e', us', k0, k⟩ := k
  exact ⟨_, _, fun c => by rw [h0 c, k0 c]; rfl, h.trans k⟩

theorem Go.app {u : Bool} {m x m' x' : Nat} {l l' : List Nat} (h : Go u m x l m' x' l') (y : List Nat) :
    Go u m x (l ++ y) m' x' (l' ++ y) := by
  obtain ⟨e, us, h0, h⟩ := h
  exact ⟨e, us, h0, h.app y⟩

/-- the rounds alone -/
theorem Go.rounds {u : Bool} {m x m' x' : Nat} {l l' : List Nat} (h : Go u m x l m' x' l') (z : List Nat) (N : Nat) : ∃ w N', Rounds ⟨m, x, l ++ z, N⟩ ⟨m', x', l' ++ (z ++ w), N'⟩ := by
  obtain ⟨e, us, _, n, _, h⟩ := h
  obtain ⟨w, N', _, r, _⟩ := h z N
  exact ⟨w, N', r⟩

theorem v_two (m : Nat) : v (m+2) = v (m+1) + v m + 2 := rfl

theorem v_mono {a b : Nat} (h : a ≤ b) : v a ≤ v b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ b ih => rcases Nat.lt_or_ge b a with c | c
                 · have : a = b+1 := by omega
                   subst this; exact Nat.le_refl _
                 · exact Nat.le_trans (ih c) (v_le b)

/-- one step: what has to be checked -/
theorem Push.step {st st' e d S S' : Nat} (f : Nat) {us w : List Nat} (P : Nat → Prop)
    (hP : ∀ c, P c → 1 ≤ d ∧ ∃ u ∈ us, Ab d S (7*2^u) c) (hd : d ≤ 1000 * st') (he : 1 ≤ e)
    (h1 : 2^e * S ≤ S' + d) (h2 : S' ≤ 2^e * S + d) (hf : 2 ≤ f) (h5 : st' ≤ f * st) (h3 : 10000000 * st ≤ S → f * S ≤ S') (h4 : 10000000 * st ≤ S → ∀ b, Half b S → Ch P 0 b w S')
    (hx : 2^(e+1) ≤ 4^w.length ∧ 2^(e+1) ≤ 1024 ∧ f ≤ 1000 := by simp) : Push st st' e us S w S' := by
  refine ⟨fun V lo hi e0 hV ⟨a1, a2⟩ => ?_, ⟨f, by omega, .inr hf, h5, h3⟩, fun hS V lo hi e0 hV hz b hb => (h4 hS b hb).mono ?_ _ _ _, fun hs hS => ?_⟩
  rotate_left
  · rintro c hc
    obtain ⟨d1, u, hu, g1, g2⟩ := hP c hc
    refine ⟨u, hu, ?_⟩
    have q : ∀ y, 7 * 2^(e0+u) * y = 7 * 2^u * (2^e0 * y) := fun y => by
      rw [Nat.pow_add, Nat.mul_comm (2^e0), Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
    rw [q, q]
    have h1' := Nat.mul_le_mul_left (7 * 2^u) hz.1
    have h2' := Nat.mul_le_mul_left (7 * 2^u) hz.2
    have p' := Nat.mul_le_mul_right V (show 1 ≤ 7 * 2^u by have := Nat.two_pow_pos u; omega)
    rw [Nat.mul_add] at h1' h2'
    omega
  · have g1 := Nat.mul_le_mul_right st hx.2.2
    have g2 : S' ≤ 2^(e+1) * S := by rw [Nat.pow_succ, Nat.mul_right_comm]; have := Nat.mul_le_mul_right S (Nat.one_le_two_pow (n := e)); omega
    refine ⟨Nat.le_trans g2 (Nat.mul_le_mul_right _ hx.1), Gw.of_le fun c hc => ?_⟩
    exact Nat.le_trans ((h4 hS (S/2) (by unfold Half; omega)).le.2 c hc) (Nat.le_trans g2 (Nat.mul_le_mul_right _ hx.2.1))
  have p : 2 ≤ 2^e := by
    calc 2 = 2^1 := rfl
      _ ≤ 2^e := Nat.pow_le_pow_right (by omega) he
  have q : ∀ y, 2^(e0+e) * y = 2^e * (2^e0 * y) := fun y => by rw [Nat.pow_add, Nat.mul_comm (2^e0), Nat.mul_assoc]
  have h1' := Nat.mul_le_mul_left (2^e) a1
  have h2' := Nat.mul_le_mul_left (2^e) a2
  have p' := Nat.mul_le_mul_right V p
  rw [Nat.mul_add] at h1' h2'
  unfold Sz
  rw [q, q]
  omega

/-- unfolds everything about the blocks and the totals, for `omega` -/
macro "sums" : tactic => `(tactic| simp only [Tied, Wt, Ch, Rat, Near, Half, List.sum_append, List.sum_cons, List.sum_nil, List.length_cons,
  List.length_nil, List.length_append, List.cons_append, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow] at *)

theorem t2 {a b : Nat} (h : Near 2 1 a b) : Tg 0 a b 0 := .inl ⟨rfl, h, rfl⟩
theorem t6 {a b : Nat} (h : Near 6 1 a b) : Tg 0 a b 1 := .inr (.inl ⟨rfl, h, rfl⟩)
theorem t43 {a b : Nat} (h : Near 4 3 a b) : Tg 1 a b 0 := .inr (.inr (.inl ⟨rfl, h, rfl⟩))
theorem t14 {a b : Nat} (h : Near 14 1 a b) : Tg 0 a b 2 := .inr (.inr (.inr (.inl ⟨rfl, h, rfl⟩)))
theorem t87 {a b : Nat} (h : Near 8 7 a b) : Tg 2 a b 0 := .inr (.inr (.inr (.inr (.inl ⟨rfl, h, rfl⟩))))
theorem t4 {a b : Nat} (h : Near 4 1 a b) : Tg 1 a b 1 := .inr (.inr (.inr (.inr (.inr ⟨rfl, h, rfl⟩))))

theorem GoU.up {m x : Nat} (l : List Nat) (h : v m + 2 ≤ x) : GoU 1 [] m x l (m+1) (x - v m - 1) l := by
  have e2 := v_two m
  have e5 : v (m+1+1) = v (m+2) := rfl
  refine ⟨1, ⟨by omega, by omega, by omega⟩, fun z N => ?_⟩
  obtain ⟨e, rfl⟩ : ∃ e, x = v m + (e + 2) := ⟨x - v m - 2, by omega⟩
  refine ⟨[N+1], N + 1 + e + (l ++ z).sum, rfl, ?_, fun ht => ⟨?_, .step 2 (d := v m + e + 2) (fun _ => False) (fun _ h => h.elim) ?_ (by omega) ?_ ?_ (by omega) ?_ (fun hs => ?_) fun hs b hb => ?_⟩⟩
  · have := Rounds.next (.up m e (l ++ z) N)
    rw [show v m + (e+2) - v m - 1 = e + 1 by omega]
    simpa using this
  all_goals try (sums; omega)
  refine ⟨0, t2 ⟨?_, ?_⟩, by omega, rfl, ?_⟩ <;> sums <;> omega


variable {P : Nat → Prop}

theorem ch64 {d S b c1 c2 S' : Nat} (hd : 10000 * d ≤ S) (h1 : Ab d S 3 c1) (h2 : Ab d S 4 c2) (h : Ab d S 8 S') (hb : Half b S) :
    Ch P 0 b [c1, c2] S' := by
  unfold Ab at *; unfold Half at hb
  refine ⟨1, t6 ⟨?_, ?_⟩, by omega, 0, t43 ⟨?_, ?_⟩, by omega, rfl, ?_, ?_⟩ <;> omega

theorem ch22 {d S b c1 c2 S' : Nat} (hd : 10000 * d ≤ S) (h1 : Ab d S 1 c1) (h2 : Ab d S 2 c2) (h : Ab d S 4 S') (hb : Half b S) :
    Ch P 0 b [c1, c2] S' := by
  unfold Ab at *; unfold Half at hb
  refine ⟨0, t2 ⟨?_, ?_⟩, by omega, 0, t2 ⟨?_, ?_⟩, by omega, rfl, ?_, ?_⟩ <;> omega

theorem ch264 {d S b c1 c2 c3 S' : Nat} (hd : 10000 * d ≤ S) (h1 : Ab d S 1 c1) (h2 : Ab d S 6 c2) (h3 : Ab d S 8 c3) (h : Ab d S 16 S')
    (hb : Half b S) : Ch P 0 b [c1, c2, c3] S' := by
  unfold Ab at *; unfold Half at hb
  refine ⟨0, t2 ⟨?_, ?_⟩, by omega, 1, t6 ⟨?_, ?_⟩, by omega, 0, t43 ⟨?_, ?_⟩, by omega, rfl, ?_, ?_⟩ <;> omega

theorem ch22643 {d S b c1 c2 c3 c4 c5 S' : Nat} (hd : 10000 * d ≤ S) (h1 : Ab d S 1 c1) (h2 : Ab d S 2 c2) (h3 : Ab d S 12 c3)
    (h4 : Ab d S 48 c4) (h5 : Ab d S 64 c5) (h : Ab d S 128 S') (hb : Half b S) : Ch P 0 b [c1, c2, c3, c4, c5] S' := by
  unfold Ab at *; unfold Half at hb
  refine ⟨0, t2 ⟨?_, ?_⟩, by omega, 0, t2 ⟨?_, ?_⟩, by omega, 1, t6 ⟨?_, ?_⟩, by omega, 1, t4 ⟨?_, ?_⟩, by omega, 0, t43 ⟨?_, ?_⟩, by omega, rfl, ?_, ?_⟩ <;> omega

theorem ch22278 {d S b c1 c2 c3 c4 c5 S' : Nat} (hd : 10000 * d ≤ S) (h1 : Ab d S 1 c1) (h2 : Ab d S 2 c2) (h3 : Ab d S 4 c3)
    (h4 : Ab d S 56 c4) (h5 : Ab d S 64 c5) (h : Ab d S 128 S') (hb : Half b S) (hP : P c4) : Ch P 0 b [c1, c2, c3, c4, c5] S' := by
  unfold Ab at *; unfold Half at hb
  refine ⟨0, t2 ⟨?_, ?_⟩, by omega, 0, t2 ⟨?_, ?_⟩, by omega, 0, t2 ⟨?_, ?_⟩, by omega, 2, t14 ⟨?_, ?_⟩, fun _ => hP, 0, t87 ⟨?_, ?_⟩, by omega, rfl, ?_, ?_⟩ <;> omega

/-- one turn of a climb, from any total: down (or below), up, up -/
theorem turnx {m x : Nat} (r : List Nat) (M : Nat) (h1 : 1 ≤ x) (h2 : x + 1 ≤ v (m+2)) :
    ∃ c1 c2 N', Rounds ⟨m+2, x, r, M⟩ ⟨m+2, x+2, r ++ [c1, c2], N'⟩ ∧ c1 + x = 2*M + r.sum + v (m+2) ∧
      c2 + v m = c1 + v (m+2) + x + r.sum + 1 ∧ N' + 1 = r.sum + c1 + c2 + x + 2 := by
  have e2 := v_two m
  by_cases h : v (m+2) = x + 1
  · have k := Rounds.next (.below m x (2 * v (m+2) + 1 - v m - 2) r M h (by omega))
    have k2 := Rounds.next (.up (m+1) (x + 1) (r ++ [2*M+1+r.sum]) (2*M + 1 + r.sum + (2 * v (m+2) + 1 - v m - 2) + r.sum))
    rw [show v (m+1) + (x+1+2) = 2 * v (m+2) + 1 - v m - 2 + 1 by omega] at k2
    refine ⟨_, _, _, by simpa using k.trans k2, ?_, ?_, ?_⟩
    all_goals (try simp only [List.sum_append, List.sum_cons, List.sum_nil]) <;> omega
  · have k1 := Rounds.next (.down m x (v (m+2) - x - 2) r M (by omega))
    have k2 := Rounds.next (.up m (v (m+2) + x - v m) r (2*M + r.sum + (v (m+2) - x - 2) + 1))
    rw [show v m + (v (m+2) + x - v m + 2) = v (m+2) + x + 2 by omega] at k2
    have k3 := Rounds.next (.up (m+1) (x+1) (r ++ [2*M + r.sum + (v (m+2) - x - 2) + 1 + 1])
      (2*M + r.sum + (v (m+2) - x - 2) + 1 + 1 + (v (m+2) + x - v m) + r.sum))
    rw [show v (m+1) + (x+1+2) = v (m+2) + x - v m + 1 by omega] at k3
    refine ⟨_, _, _, by simpa using (k1.trans k2).trans k3, ?_, ?_, ?_⟩
    all_goals (try simp only [List.sum_append, List.sum_cons, List.sum_nil]) <;> omega

theorem GoU.turn {m x : Nat} (l : List Nat) (h1 : 1 ≤ x) (h2 : x + 1 ≤ v (m+2)) : GoU 3 [] (m+2) x l (m+2) (x+2) l := by
  have e2 := v_two m
  have e3 := v_two (m+1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at e3
  refine ⟨2, ⟨by omega, by omega, by omega⟩, fun z N => ?_⟩
  obtain ⟨c1, c2, N', r, g1, g2, g3⟩ := turnx (l ++ z) N h1 h2
  rw [List.append_assoc] at r
  refine ⟨[c1, c2], N', rfl, r, fun ht => ⟨?_, ?_⟩⟩ <;> clear r <;> rw [← List.append_assoc, List.sum_append (l₁ := l ++ z)]
  · generalize (l ++ z).sum = S at *
    sums; omega
  have hst : v (m+3) + x ≤ Wt (m+2) x l := by unfold Wt; sums; omega
  have hst' : Wt (m+2) (x+2) l = Wt (m+2) x l + 2 := by unfold Wt; sums; omega
  generalize (l ++ z).sum = S at *
  generalize Wt (m+2) (x+2) l = st' at *
  generalize Wt (m+2) x l = st at *
  refine .step 3 (d := 10 * (v (m+3) + x)) (fun _ => False) (fun _ h => h.elim) ?_ (by omega) ?_ ?_ (by omega) ?_ (fun hs => ?_)
    fun hs b hb => ch64 (d := 10 * (v (m+3) + x)) ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ hb
  all_goals sums; omega

theorem GoU.turns {m x : Nat} (l : List Nat) (k : Nat) (h1 : 1 ≤ x) (h2 : x + 2*k ≤ v (m+2) + 1) :
    GoU (3*k) [] (m+2) x l (m+2) (x+2*k) l := by
  induction k with
  | zero => exact .refl _ _ _
  | succ k ih => exact (ih (by omega)).trans (GoU.turn l (by omega) (by omega))

theorem Go.climb {u : Bool} {m x : Nat} (l : List Nat) (h1 : 1 ≤ x) (h2 : x ≤ v (m+2)) :
    Go u (m+2) x l (m+2) (if x % 2 = v (m+2) % 2 then v (m+2) else v (m+2) + 1) l := by
  split
  · have := (GoU.turns (m := m) l ((v (m+2) - x)/2) h1 (by omega)).go u
    rwa [show x + 2*((v (m+2) - x)/2) = v (m+2) by omega] at this
  · have := (GoU.turns (m := m) l ((v (m+2) + 1 - x)/2) h1 (by omega)).go u
    rwa [show x + 2*((v (m+2) + 1 - x)/2) = v (m+2) + 1 by omega] at this

theorem GoU.eat (m a : Nat) (l : List Nat) : GoU 2 [] (m+1) (v (m+1)) (a :: l) (m+2) (a+1) l := by
  have e2 := v_two m
  have e3 := v_two (m+1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at e3
  refine ⟨2, ⟨by sums; omega, by sums; omega, by sums; omega⟩, fun z N => ?_⟩
  have k := Rounds.next (.eat m a (l ++ z) N)
  have k2 := Rounds.next (.up m (v (m+2) + a - v m - 1) (l ++ z) (N + v (m+2) + 2))
  rw [show v m + (v (m+2) + a - v m - 1 + 2) = v (m+2) + 1 + a by omega] at k2
  have k3 := Rounds.next (.up (m+1) a ((l ++ z) ++ [N + v (m+2) + 2 + 1])
    (N + v (m+2) + 2 + 1 + (v (m+2) + a - v m - 1) + (l ++ z).sum))
  rw [show v (m+1) + (a+2) = v (m+2) + a - v m - 1 + 1 by omega] at k3
  refine ⟨[_, _], _, rfl, by simpa using (k.trans k2).trans k3, fun ht => ⟨?_, .step 3 (d := 10 * (a + v (m+3))) (fun _ => False) (fun _ h => h.elim) ?_ (by omega) ?_ ?_ (by omega) ?_ (fun hs => ?_) fun hs b hb => ch22 (d := 10 * (a + v (m+3))) ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ hb⟩⟩
  all_goals sums; omega

theorem Go.up {u : Bool} {m x : Nat} (l : List Nat) (h : v m + 2 ≤ x) : Go u m x l (m+1) (x - v m - 1) l := (GoU.up l h).go u
theorem Go.turns {u : Bool} {m x : Nat} (l : List Nat) (k : Nat) (h1 : 1 ≤ x) (h2 : x + 2*k ≤ v (m+2) + 1) :
    Go u (m+2) x l (m+2) (x+2*k) l := (GoU.turns l k h1 h2).go u
theorem Go.eat {u : Bool} (m a : Nat) (l : List Nat) : Go u (m+1) (v (m+1)) (a :: l) (m+2) (a+1) l := (GoU.eat m a l).go u

/-- the sizes that `zero` does not cover at level `m`: five exact ones, and the fatal ones -/
def Bad (m a : Nat) : Prop :=
  a = v (m+1) ∨ a = v (m+1) + 1 ∨ a + 1 = v (m+3) ∨ a = v (m+3) ∨ 2 * v (m+3) ≤ a + 1

theorem ab_mono {d d' S k c : Nat} (h : d ≤ d') (q : Ab d S k c) : Ab d' S k c := ⟨by have := q.1; omega, by have := q.2; omega⟩

/-- three pushes `S`, `6 S`, `8 S` -/
theorem zero3 {m a : Nat} {l : List Nat}
    (h : ∀ (r : List Nat) (N : Nat), ∃ c1 c2 c3 N',
      Rounds ⟨m+1, v (m+1) + 1, a :: r, N⟩ ⟨m+2, 1, (a+1) :: (r ++ [c1, c2, c3]), N'⟩ ∧ ∀ S, S = a + r.sum → N = S + v (m+1) →
      N' = S + 1 + c1 + c2 + c3 ∧ c3 = S + 1 + c1 + c2 + v (m+1) + 2 ∧
      Ab (10 * (a + v (m+4))) S 1 c1 ∧ Ab (10 * (a + v (m+4))) S 6 c2) :
    GoU 4 [] (m+1) (v (m+1) + 1) (a :: l) (m+2) 1 ((a+1) :: l) := by
  have e2 := v_two m
  have e3 := v_two (m+1)
  have e4 := v_two (m+2)
  have e5 : v (m+1+1) = v (m+2) := rfl
  have e7 : v (m+2+1) = v (m+3) := rfl
  simp only [Nat.add_assoc, Nat.reduceAdd] at e3 e4
  refine ⟨3, ⟨by sums; omega, by sums; omega, by sums; omega⟩, fun z N => ?_⟩
  obtain ⟨c1, c2, c3, N', r, h⟩ := h (l ++ z) N
  replace r : Rounds ⟨m+1, v (m+1) + 1, (a :: l) ++ z, N⟩ ⟨m+2, 1, ((a+1) :: l) ++ (z ++ [c1, c2, c3]), N'⟩ := by simpa using r
  have hs : ∀ T, (((a+1) :: l) ++ (z ++ T)).sum = ((a :: l) ++ z).sum + 1 + T.sum := by intro T; sums; omega
  have hst : a + v (m+2) + 1 ≤ Wt (m+1) (v (m+1) + 1) (a :: l) := by unfold Wt; sums; omega
  have hst' : a + v (m+3) ≤ Wt (m+2) 1 ((a+1) :: l) := by unfold Wt; sums; omega
  have hst2 : Wt (m+2) 1 ((a+1) :: l) ≤ 4 * Wt (m+1) (v (m+1) + 1) (a :: l) := by unfold Wt; sums; omega
  refine ⟨[c1, c2, c3], N', rfl, r, fun ht => ?_⟩
  have hS : ((a :: l) ++ z).sum = a + (l ++ z).sum := by simp
  have hN : N = ((a :: l) ++ z).sum + v (m+1) := by unfold Tied at ht; omega
  obtain ⟨g1, g2, h1, h2⟩ := h _ hS hN
  refine ⟨?_, ?_⟩ <;> clear r <;> rw [hs] <;> simp only [List.sum_cons, List.sum_nil]
  · unfold Tied; omega
  clear hs ht hS hN
  generalize ((a :: l) ++ z).sum = S at *
  generalize Wt (m+2) 1 ((a+1) :: l) = st' at *
  generalize Wt (m+1) (v (m+1) + 1) (a :: l) = st at *
  have b1 := ab_mono (d' := 100 * (a + v (m+4))) (by omega) h1
  have b2 := ab_mono (d' := 100 * (a + v (m+4))) (by omega) h2
  have b3 : Ab (100 * (a + v (m+4))) S 8 c3 := by unfold Ab at *; omega
  have b4 : Ab (100 * (a + v (m+4))) S 16 (S + 1 + (c1 + (c2 + (c3 + 0)))) := by unfold Ab at *; omega
  have b5 := b4
  unfold Ab at b5
  exact .step 4 (d := 100 * (a + v (m+4))) (fun _ => False) (fun _ h => h.elim) (by omega) (by omega) (by omega) (by omega) (by omega) hst2 (fun hs' => by omega)
    fun hs' b hb => ch264 (by omega) b1 b2 b3 b4 hb

/-- a hard round and a turn -/
theorem zero5 {m a k1 k2 k3 K : Nat} {us : List Nat} {l : List Nat} (hv : 3 ≤ v (m+2))
    (hk : (∀ (d S b c1 c2 c3 c4 c5 S' : Nat), 10000 * d ≤ S → Ab d S k1 c1 → Ab d S k2 c2 → Ab d S k3 c3 → Ab d S (2*K+k1+k2+k3+1) c4 →
      Ab d S (2*K+2*(k1+k2+k3+1)) c5 → Ab d S 128 S' → Half b S → Ch (fun c => c = c4 ∧ us = [3]) 0 b [c1, c2, c3, c4, c5] S') ∧ 4*K + 4*(k1+k2+k3+1) = 128)
    (hu : us = [3] → 2*K+k1+k2+k3+1 = 56)
    (h : ∀ (r : List Nat) (N : Nat), ∃ c1 c2 c3 M,
      Rounds ⟨m+1, v (m+1) + 1, a :: r, N⟩ ⟨m+2, 1, (a+1) :: (r ++ [c1, c2, c3]), M⟩ ∧ ∀ S, S = a + r.sum → N = S + v (m+1) →
      Ab (10 * (a + v (m+4))) S k1 c1 ∧ Ab (10 * (a + v (m+4))) S k2 c2 ∧
      Ab (10 * (a + v (m+4))) S k3 c3 ∧ Ab (10 * (a + v (m+4))) S K M) :
    GoU 7 us (m+1) (v (m+1) + 1) (a :: l) (m+2) 3 ((a+1) :: l) := by
  have e2 := v_two m
  have e3 := v_two (m+1)
  have e4 := v_two (m+2)
  have e5 : v (m+1+1) = v (m+2) := rfl
  have e7 : v (m+2+1) = v (m+3) := rfl
  simp only [Nat.add_assoc, Nat.reduceAdd] at e3 e4
  refine ⟨5, ⟨by sums; omega, by sums; omega, by sums; omega⟩, fun z N => ?_⟩
  obtain ⟨c1, c2, c3, M, r, h⟩ := h (l ++ z) N
  replace r : Rounds ⟨m+1, v (m+1) + 1, (a :: l) ++ z, N⟩ ⟨m+2, 1, ((a+1) :: l) ++ (z ++ [c1, c2, c3]), M⟩ := by simpa using r
  obtain ⟨hk, h7⟩ := hk
  obtain ⟨c4, c5, N', r', g1, g2, g3⟩ := turnx (m := m) (x := 1) (((a+1) :: l) ++ (z ++ [c1, c2, c3])) M (by omega) (by omega)
  have hs : ∀ T, (((a+1) :: l) ++ (z ++ T)).sum = ((a :: l) ++ z).sum + 1 + T.sum := by intro T; sums; omega
  rw [hs] at g1 g2 g3
  have r2 := r.trans r'
  refine ⟨[c1, c2, c3, c4, c5], N', rfl, by simpa using r2, fun ht => ?_⟩
  clear r2
  have hS : ((a :: l) ++ z).sum = a + (l ++ z).sum := by simp
  have hN : N = ((a :: l) ++ z).sum + v (m+1) := by unfold Tied at ht; omega
  obtain ⟨h1, h2, h3, h4⟩ := h _ hS hN
  clear hS hN h
  have ha : a ≤ ((a :: l) ++ z).sum := by sums; omega
  have hst : a + v (m+2) + 1 ≤ Wt (m+1) (v (m+1) + 1) (a :: l) := by unfold Wt; sums; omega
  have hst' : a + v (m+3) ≤ Wt (m+2) 3 ((a+1) :: l) := by unfold Wt; sums; omega
  have hst2 : Wt (m+2) 3 ((a+1) :: l) ≤ 6 * Wt (m+1) (v (m+1) + 1) (a :: l) := by unfold Wt; sums; omega
  simp only [List.sum_cons, List.sum_nil] at g1 g2 g3
  have a4 : Ab (100 * (a + v (m+4))) ((a :: l) ++ z).sum (2*K+k1+k2+k3+1) c4 := by
    generalize ((a :: l) ++ z).sum = S at *
    clear r r' hk hs ht hst hst' hst2
    unfold Ab at *
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at *
    omega
  have a5 : Ab (150 * (a + v (m+4))) ((a :: l) ++ z).sum (2*K+2*(k1+k2+k3+1)) c5 := by
    generalize ((a :: l) ++ z).sum = S at *
    clear r r' hk hs ht hst hst' hst2
    unfold Ab at *
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at *
    omega
  have a6 : Ab (300 * (a + v (m+4))) ((a :: l) ++ z).sum 128 (((a+1) :: l) ++ (z ++ [c1, c2, c3, c4, c5])).sum := by
    rw [hs]
    simp only [List.sum_cons, List.sum_nil]
    rw [← h7]
    generalize ((a :: l) ++ z).sum = S at *
    clear r r' hk hs ht hst hst' hst2
    unfold Ab at *
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at *
    omega
  refine ⟨?_, ?_⟩
  · rw [hs]
    unfold Tied
    simp only [List.sum_cons, List.sum_nil]
    omega
  clear r r' g1 g2 g3 ht hs
  generalize (((a+1) :: l) ++ (z ++ [c1, c2, c3, c4, c5])).sum = S' at *
  generalize ((a :: l) ++ z).sum = S at *
  generalize Wt (m+2) 3 ((a+1) :: l) = st' at *
  generalize Wt (m+1) (v (m+1) + 1) (a :: l) = st at *
  have b1 := ab_mono (d' := 300 * (a + v (m+4))) (by omega) h1
  have b2 := ab_mono (d' := 300 * (a + v (m+4))) (by omega) h2
  have b3 := ab_mono (d' := 300 * (a + v (m+4))) (by omega) h3
  have b4 := ab_mono (d' := 300 * (a + v (m+4))) (by omega) a4
  have b5 := ab_mono (d' := 300 * (a + v (m+4))) (by omega) a5
  have b6 := a6
  unfold Ab at a6
  have p7 : 2^7 * S = 128 * S := rfl
  exact .step 6 (d := 300 * (a + v (m+4))) (fun c => c = c4 ∧ us = [3])
    (by rintro c ⟨rfl, h⟩; rw [hu h] at b4; exact ⟨by omega, 3, by simp [h], b4⟩) (by omega) (by omega) (by rw [p7]; exact a6.1) (by rw [p7]; exact a6.2) (by omega) hst2 (fun hs' => by omega)
    fun hs' b hb => hk _ S b _ _ _ _ _ _ (by omega) b1 b2 b3 b4 b5 b6 hb

/-- after `mid`, `top` and `upper` a turn follows, so that the state is tied again -/
theorem GoU.zero (m a : Nat) (l : List Nat) (h : ¬ Bad (m+1) a) :
    GoU (if v (m+2) < a then 7 else 4) (if v (m+4) < a then [3] else []) (m+1) (v (m+1) + 1) (a :: l) (m+2) (if v (m+2) < a then 3 else 1) ((a+1) :: l) := by
  have e2 := v_two m
  have e3 := v_two (m+1)
  have e4 := v_two (m+2)
  have e5 : v (m+1+1) = v (m+2) := rfl
  have e6 : v (m+1+3) = v (m+4) := rfl
  have e7 : v (m+2+1) = v (m+3) := rfl
  simp only [Nat.add_assoc, Nat.reduceAdd] at e3 e4
  simp only [Bad, not_or, e5, e6] at h
  obtain ⟨c1, c2, c3, c4, c5⟩ := h
  by_cases d1 : a + 2 ≤ v (m+2)
  · have i1 : ¬ v (m+2) < a := by omega
    have i2 : ¬ v (m+4) < a := by omega
    simp only [i1, i2, ↓reduceIte]
    refine zero3 fun r N => ?_
    have k := Rounds.next (.bump m a (v (m+2) - a - 2) r N (by omega))
    have k2 := Rounds.next (.up m (v (m+1) + 1) ((a+1) :: r ++ [N+1]) (3*N + 3*r.sum + a + v (m+2)))
    rw [show v m + (v (m+1) + 1 + 2) = v (m+2) + 1 by omega] at k2
    have k3 := Rounds.next (.up (m+1) 0 (((a+1) :: r ++ [N+1]) ++ [3*N + 3*r.sum + a + v (m+2) + 1])
      (3*N + 3*r.sum + a + v (m+2) + 1 + (v (m+1) + 1) + ((a+1) :: r ++ [N+1]).sum))
    refine ⟨_, _, _, _, by simpa using (k.trans k2).trans k3, fun S hS hN => ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    all_goals clear k k2 k3; (try simp only [r3, N4, N3, N2, e5, e6, List.sum_append, List.sum_cons, List.sum_nil]); omega
  by_cases d2 : a + 1 = v (m+2)
  · have i1 : ¬ v (m+2) < a := by omega
    have i2 : ¬ v (m+4) < a := by omega
    simp only [i1, i2, ↓reduceIte]
    refine zero3 fun r N => ?_
    have k := Rounds.one (.inr (.low (m+1) a r N d2))
    have k2 := Rounds.next (.up (m+1) 0 ((a+1) :: (r ++ [N+1]) ++ [2 * N2 a r N + 1 + (r ++ [N+1]).sum])
      (2 * N2 a r N + 1 + (r ++ [N+1]).sum + (v (m+1) + 1) + ((a+1) :: (r ++ [N+1])).sum))
    refine ⟨_, _, _, _, by simpa using k.trans k2, fun S hS hN => ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    all_goals clear k k2; (try simp only [r3, N4, N3, N2, e5, e6, List.sum_append, List.sum_cons, List.sum_nil]); omega
  have i1 : v (m+2) < a := by omega
  simp only [i1, ↓reduceIte]
  have hv : 3 ≤ v (m+2) := by have := v_mono (show 2 ≤ m+2 by omega); exact this
  by_cases d3 : a + 3 ≤ v (m+4)
  · have i2 : ¬ v (m+4) < a := by omega
    simp only [i2, ↓reduceIte]
    refine zero5 (k1 := 1) (k2 := 2) (k3 := 12) (K := 16) hv ⟨fun d S b c1 c2 c3 c4 c5 S' hd h1 h2 h3 h4 h5 h hb => ch22643 hd h1 h2 h3 h4 h5 h hb, by omega⟩ (by simp) fun r N => ?_
    have k := Rounds.one (.inr (.mid (m+1) a r N (by simp only [e5]; omega) d3))
    have k2 := Rounds.next (.up (m+1) 0 ((a+1) :: r3 a r N) (6*N + 6*r.sum + 4*a + v (m+1) + 4))
    refine ⟨_, _, _, _, by simpa [r3] using k.trans k2, fun S hS hN => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    all_goals clear k k2; (try simp only [r3, N4, N3, N2, e5, e6, List.sum_append, List.sum_cons, List.sum_nil]); omega
  by_cases d4 : a + 2 = v (m+4)
  · have i2 : ¬ v (m+4) < a := by omega
    simp only [i2, ↓reduceIte]
    refine zero5 (k1 := 1) (k2 := 2) (k3 := 12) (K := 16) hv ⟨fun d S b c1 c2 c3 c4 c5 S' hd h1 h2 h3 h4 h5 h hb => ch22643 hd h1 h2 h3 h4 h5 h hb, by omega⟩ (by simp) fun r N => ?_
    have k := Rounds.one (.inr (.top (m+1) a r N d4))
    refine ⟨_, _, _, _, by simpa [r3] using k, fun S hS hN => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    all_goals clear k; (try simp only [r3, N4, N3, N2, e5, e6, List.sum_append, List.sum_cons, List.sum_nil]); omega
  · obtain ⟨y, rfl⟩ : ∃ y, a = v (m+4) + 1 + y := ⟨a - v (m+4) - 1, by omega⟩
    have i2 : v (m+4) < v (m+4) + 1 + y := by omega
    simp only [i2, ↓reduceIte]
    refine zero5 (k1 := 1) (k2 := 2) (k3 := 4) (K := 24) hv ⟨fun d S b c1 c2 c3 c4 c5 S' hd h1 h2 h3 h4 h5 h hb => ch22278 hd h1 h2 h3 h4 h5 h hb ⟨rfl, rfl⟩, by omega⟩ (by omega) fun r N => ?_
    have k := Rounds.one (.inr (.upper (m+1) y r N (by simp only [e6]; omega)))
    refine ⟨_, _, _, _, by simpa [r3] using k, fun S hS hN => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    all_goals clear k; (try simp only [r3, N4, N3, N2, e5, e6, List.sum_append, List.sum_cons, List.sum_nil]); omega

theorem Go.zero {u : Bool} (m a : Nat) (l : List Nat) (h : ¬ Bad (m+1) a) (hu : u = false → a ≤ v (m+4)) :
    Go u (m+1) (v (m+1) + 1) (a :: l) (m+2) (if v (m+2) < a then 3 else 1) ((a+1) :: l) :=
  ⟨_, _, fun e => ite_eq_right (by have := hu e; omega), GoU.zero m a l h⟩

/-- the fatal block -/
theorem Go.fatal {u : Bool} {m x m' a : Nat} {l l' : List Nat} (h : Go u m x l (m'+1) (v (m'+1) + 1) (a :: l')) (ha : 2 * v (m'+4) ≤ a)
    (z : List Nat) (N : Nat) : ∃ t, Rounds ⟨m, x, l ++ z, N⟩ t ∧ Fatal t := by
  obtain ⟨w, N', h⟩ := h.rounds z N
  exact ⟨_, h, m', a, _, N', rfl, ha⟩

end H97509
