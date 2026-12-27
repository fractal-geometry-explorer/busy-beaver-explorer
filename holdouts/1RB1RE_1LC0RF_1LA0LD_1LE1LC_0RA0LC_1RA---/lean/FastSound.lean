import Fast

/-! # The program of `Fast.lean` is right

Machine: 1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---.

* `Inc`, `Incs t`: one count, `t` counts on a list of digits; `Incs.run`: `t` counts are a run of the machine, in at least
  `t p + t (t - 1) / 2` steps when the lead block has `p + 2` copies at the start (each sweep crosses the lead block).
* `count`: `t` counts at a digit whose timer lasts, given the counts that reach the digits above; `ups_count`: `t` counts on a
  lazy part are `v + t`; `go_sound`.
* `turn_sound`, `through_sound`, `more_sound`, `tidy_sound`, `full_sound`: the other moves; `adv_sound`: one move.
* `still_running`: if the program counts to `N`, the machine is still running after `N` steps from blank tape. -/

namespace Q175626
open H175626 TM

/-- From the one tape to the other in at least `c` steps. -/
def Run (c : Nat) (x y : List Chunk) : Prop := ∃ n, c ≤ n ∧ steps n (tape x) = some (tape y)

/-- The same cells, whatever follows. -/
def Eqv (x y : List Chunk) : Prop := ∀ R, blk x R = blk y R

theorem Eqv.rfl {x} : Eqv x x := fun _ => _root_.rfl
theorem Eqv.symm {x y} (h : Eqv x y) : Eqv y x := fun R => (h R).symm
theorem Eqv.trans {x y z} (h : Eqv x y) (g : Eqv y z) : Eqv x z := fun R => (h R).trans (g R)
theorem Eqv.app {x y z w} (h : Eqv x y) (g : Eqv z w) : Eqv (x ++ z) (y ++ w) := fun R => by
  rw [blk_append, blk_append, g, h]
theorem Eqv.tape {x y} (h : Eqv x y) : tape x = tape y := by simp only [H175626.tape, h blank]

theorem Run.refl (x) : Run 0 x x := ⟨0, Nat.le_refl _, rfl⟩
theorem Run.trans {c d x y z} (h : Run c x y) (g : Run d y z) : Run (c + d) x z := by
  obtain ⟨n, l, h⟩ := h
  obtain ⟨m, k, g⟩ := g
  exact ⟨n + m, by omega, steps_seq _ h g⟩
theorem Run.le {c d x y} (h : Run c x y) (l : d ≤ c) : Run d x y := by
  obtain ⟨n, k, h⟩ := h; exact ⟨n, by omega, h⟩
theorem Run.to {c x y z} (h : Run c x y) (e : Eqv y z) : Run c x z := by
  obtain ⟨n, k, h⟩ := h; exact ⟨n, k, by rw [h, e.tape]⟩
theorem Run.of {c x y z} (e : Eqv x y) (h : Run c y z) : Run c x z := by
  obtain ⟨n, k, h⟩ := h; exact ⟨n, k, by rw [e.tape, h]⟩

/-! ## Counting -/

/-- One count on the digits: the digits 3 at the bottom become 0, and the next digit goes up by one. -/
inductive Inc : List Chunk → List Chunk → Prop
  | d0 (q r) : Inc (([false], q + 1) :: r) (([false, true, true], q) :: r)
  | d1 (q r) : Inc (([false, true, true], q) :: r) (([false, false], q) :: r)
  | d2 (q r) : Inc (([false, false], q + 1) :: r) (([false, true, false, true], q) :: r)
  | d3 (q) {r r'} : Inc r r' → Inc (([false, true, false, true], q + 1) :: r) (([false], q + 2) :: r')

theorem Inc.run {r r'} (h : Inc r r') (p : Nat) (z) : Run p (([], p + 2) :: r ++ z) (([], p + 3) :: r' ++ z) := by
  suffices H : ∃ ts : List (Nat × Nat) × List Chunk × List Chunk, ∀ (p : Nat) (us : List (Nat × Nat)),
      Run p (([], p + 2) :: carryA (us ++ ts.1) ++ ts.2.1 ++ z) (([], p + 3) :: outA (us ++ ts.1) ++ ts.2.2 ++ z) ∧
      r = carryA ts.1 ++ ts.2.1 ∧ r' = outA ts.1 ++ ts.2.2 by
    obtain ⟨⟨ts, a, b⟩, H⟩ := H
    obtain ⟨g, rfl, rfl⟩ := H p []
    simpa using g
  clear p
  induction h with
  | d0 q r =>
    refine ⟨([], _, _), fun p us => ⟨?_, rfl, rfl⟩⟩
    obtain ⟨n, l, h⟩ := c_T_0 p q us (r ++ z)
    exact ⟨n, l, by simpa [stdL] using h⟩
  | d1 q r =>
    refine ⟨([], _, _), fun p us => ⟨?_, rfl, rfl⟩⟩
    obtain ⟨n, l, h⟩ := c_T_011 p q us (r ++ z)
    exact ⟨n, l, by simpa [stdL] using h⟩
  | d2 q r =>
    refine ⟨([], _, _), fun p us => ⟨?_, rfl, rfl⟩⟩
    obtain ⟨n, l, h⟩ := c_T_00 p q us (r ++ z)
    exact ⟨n, l, by simpa [stdL] using h⟩
  | @d3 q r r' _ ih =>
    obtain ⟨⟨ts, a, b⟩, H⟩ := ih
    refine ⟨((0, q) :: ts, a, b), fun p us => ?_⟩
    obtain ⟨h, e, e'⟩ := H p (us ++ [(0, q)])
    refine ⟨by simpa using h, ?_, ?_⟩
    · rw [e]; rfl
    · rw [e']; rfl

/-- `t` counts in a row. -/
inductive Incs : Nat → List Chunk → List Chunk → Prop
  | zero (r) : Incs 0 r r
  | succ {t a b c} : Inc a b → Incs t b c → Incs (t + 1) a c

theorem Incs.one {a b} (h : Inc a b) : Incs 1 a b := .succ h (.zero b)
theorem Incs.trans {t u a b c} (h : Incs t a b) (g : Incs u b c) : Incs (t + u) a c := by
  induction h with
  | zero => simpa using g
  | @succ t _ _ _ h _ ih => rw [Nat.add_right_comm]; exact .succ h (ih g)

theorem Incs.run {t r r'} (h : Incs t r r') : ∀ (p : Nat) (z),
    Run (t * p + t * (t - 1) / 2) (([], p + 2) :: r ++ z) (([], p + 2 + t) :: r' ++ z) := by
  induction h with
  | zero r => intro p z; simpa using Run.refl _
  | @succ t a b c h _ ih =>
    intro p z
    have h2 := (h.run p z).trans (ih (p + 1) z)
    rw [show p + 1 + 2 + t = p + 2 + (t + 1) by omega] at h2
    refine h2.le ?_
    have e1 : (t + 1) * p = t * p + p := Nat.succ_mul _ _
    have e2 : t * (p + 1) = t * p + t := Nat.mul_succ _ _
    have e3 : (t + 1) * (t + 1 - 1) / 2 = t * (t - 1) / 2 + t := by
      cases t with
      | zero => rfl
      | succ s =>
        have : (s + 1 + 1) * (s + 1 + 1 - 1) = (s + 1) * (s + 1 - 1) + (s + 1) * 2 := by
          simp only [Nat.add_sub_cancel]; rw [← Nat.mul_add, Nat.mul_comm]
        rw [this, Nat.add_mul_div_right _ _ (by omega)]
    omega

/-- From digit 0 all the way round `w` times. -/
theorem wraps {w r r'} (h : Incs w r r') : ∀ N, w + 2 ≤ N → Incs (4 * w) (dg 0 N :: r) (dg 0 (N - w) :: r') := by
  induction h with
  | zero r => intro N _; exact .zero _
  | @succ w a b c h _ ih =>
    intro N hN
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ N by omega)
    have g := ih (M + 2) (by omega)
    rw [show M + 2 - w = 3 + M - (w + 1) by omega] at g
    rw [show 4 * (w + 1) = 4 * w + 1 + 1 + 1 + 1 by omega]
    have a0 : dg 0 (3 + M) = ([false], M + 2 + 1) := by simp only [dg, sep, off]; congr 1; omega
    rw [a0]
    exact .succ (.d0 _ _) (.succ (.d1 _ _) (.succ (.d2 _ _) (.succ (.d3 _ h) g)))

theorem ups0 {d e N r} (hd : d ≤ e) (he : e < 4) (hN : 2 ≤ N) : Incs (e - d) (dg d N :: r) (dg e N :: r) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  have a0 : dg 0 (2 + M) = ([false], M + 1 + 1) := by simp only [dg, sep, off]; congr 1; omega
  have a1 : dg 1 (2 + M) = ([false, true, true], M + 1) := by simp only [dg, sep, off]; congr 1; omega
  have a2 : dg 2 (2 + M) = ([false, false], M + 1) := by simp only [dg, sep, off]; congr 1; omega
  have a3 : dg 3 (2 + M) = ([false, true, false, true], M) := by simp only [dg, sep, off]; congr 1; omega
  have s0 := Inc.d0 (M + 1) r
  have s1 := Inc.d1 (M + 1) r
  have s2 := Inc.d2 M r
  rw [← a0, ← a1] at s0
  rw [← a1, ← a2] at s1
  rw [← a2, ← a3] at s2
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  · obtain rfl : d = 0 := by omega
    exact .zero _
  · obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    · exact .one s0
    · exact .zero _
  · obtain rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    · exact .succ s0 (.one s1)
    · exact .one s1
    · exact .zero _
  · obtain rfl | rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    · exact .succ s0 (.succ s1 (.one s2))
    · exact .succ s1 (.one s2)
    · exact .one s2
    · exact .zero _

/-- `t` counts arrive at a digit whose timer lasts. -/
theorem count {d t w N r r'} (hd : d < 4) (h : Incs w r r') (hw : (d + t) / 4 = w) (hN : w + 2 ≤ N) :
    Incs t (dg d N :: r) (dg ((d + t) % 4) (N - w) :: r') := by
  cases h with
  | zero =>
    have h2 := @ups0 d (d + t) N r (by omega) (by omega) (by omega)
    rw [show d + t - d = t by omega] at h2
    rw [Nat.mod_eq_of_lt (by omega), Nat.sub_zero]; exact h2
  | @succ w _ b _ h g =>
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ N by omega)
    have x := @ups0 d 3 (3 + M) r (by omega) (by omega) (by omega)
    have y : Inc (dg 3 (3 + M) :: r) (dg 0 (2 + M) :: b) := by
      have := Inc.d3 M h
      have a0 : dg 0 (2 + M) = ([false], M + 2) := by simp only [dg, sep, off]; congr 1; omega
      have a3 : dg 3 (3 + M) = ([false, true, false, true], M + 1) := by simp only [dg, sep, off]; congr 1; omega
      rwa [← a0, ← a3] at this
    have z := wraps g (2 + M) (by omega)
    have u := @ups0 0 ((d + t) % 4) (2 + M - w) r' (by omega) (by omega) (by omega)
    have := x.trans ((Incs.one y).trans (z.trans u))
    rw [show 3 - d + (1 + (4 * w + ((d + t) % 4 - 0))) = t by omega] at this
    rwa [show 3 + M - (w + 1) = 2 + M - w by omega]

/-! ## The lazy part -/

/-- No timer of the lazy part has run out at the count `v`. -/
def Below : Nat → List D → Prop
  | _, [] => True
  | v, x :: s => v / 4 + 2 ≤ x.a ∧ Below (v / 4) s

/-- What the stored numbers mean. -/
def Good : List D → Prop
  | [] => True
  | [x] => x.lim = 4 * (x.a - 1) ∧ x.len = 1
  | x :: y :: s => x.lim = 4 * min (x.a - 1) y.lim ∧ x.len = y.len + 1 ∧ Good (y :: s)

theorem Good.tail {x s} (h : Good (x :: s)) : Good s := by
  cases s with
  | nil => trivial
  | cons y s => exact h.2.2

theorem below {s : List D} : ∀ {x v}, Good (x :: s) → v < x.lim → Below v (x :: s) := by
  induction s with
  | nil => intro x v h l; obtain ⟨h, _⟩ := h; exact ⟨by omega, trivial⟩
  | cons y s ih => intro x v h l; obtain ⟨h1, _, h⟩ := h; exact ⟨by omega, ih h (by omega)⟩

theorem ups_count : ∀ (s : List D) (v t : Nat), Below (v + t) s → (v + t) / 4 ^ s.length = v / 4 ^ s.length →
    Incs t (ups v s) (ups (v + t) s)
  | [], v, t, _, h => by
    have : t = 0 := by simpa using h
    subst this; exact .zero _
  | x :: s, v, t, hb, h => by
    rw [List.length_cons, Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
    have e : (v + t) / 4 = v / 4 + ((v + t) / 4 - v / 4) := by omega
    obtain ⟨h1, h2⟩ := hb
    have ih := ups_count s (v / 4) ((v + t) / 4 - v / 4) (by rw [← e]; exact h2) (by rw [← e]; exact h)
    rw [← e] at ih
    have := @count (v % 4) t _ (x.a - v / 4) _ _ (by omega) ih (by omega) (by omega)
    simp only [ups]
    rwa [show (v % 4 + t) % 4 = (v + t) % 4 by omega,
      show x.a - v / 4 - ((v + t) / 4 - v / 4) = x.a - (v + t) / 4 by omega] at this

theorem Good.len {x s} (h : Good (x :: s)) : x.len = (x :: s).length := by
  induction s generalizing x with
  | nil => exact h.2
  | cons y s ih => rw [h.2.1, ih h.2.2]; rfl

theorem shift_eq (n : Nat) : 1 <<< (2 * n) = 4 ^ n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]

theorem goU_sound {u : U} {q : Nat} (h : Good u.s) :
    (goU u q).2 ≤ q ∧ Good (goU u q).1.s ∧ Incs (goU u q).2 u.chunks (goU u q).1.chunks := by
  obtain ⟨v, s⟩ := u
  cases s with
  | nil => exact ⟨Nat.zero_le _, trivial, .zero _⟩
  | cons x s =>
    simp only [goU, shift_eq]
    generalize ht : min q (min (x.lim - 1 - v) (4 ^ x.len - 1 - v % 4 ^ x.len)) = t
    refine ⟨by omega, h, ?_⟩
    by_cases h0 : t = 0
    · rw [h0]; exact .zero _
    · have hp : 0 < 4 ^ x.len := Nat.pow_pos (by omega)
      show Incs t (ups v (x :: s)) (ups (v + t) (x :: s))
      refine ups_count _ _ _ (below h (by omega)) ?_
      rw [← h.len]
      have : (v + t) = v % 4 ^ x.len + t + 4 ^ x.len * (v / 4 ^ x.len) := by
        have := Nat.mod_add_div v (4 ^ x.len); omega
      rw [this, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem sep_digit {w} (h : digit w < 4) : w = sep (digit w) := by
  unfold digit at h ⊢; split at h <;> first | rfl | omega

theorem go_sound : ∀ (l : List Chunk) {u : U} {t}, Good u.s →
    (go l u t).2.2 ≤ t ∧ Good (go l u t).2.1.s ∧
      Incs (go l u t).2.2 (l ++ u.chunks) ((go l u t).1 ++ (go l u t).2.1.chunks)
  | [], u, t, h => by simpa [go] using goU_sound h
  | (w, n) :: r, u, t, h => by
    simp only [go]
    split
    · exact ⟨Nat.zero_le _, h, .zero _⟩
    · rename_i hc
      have ih := go_sound r (t := min ((digit w + t) / 4) (n + off (digit w) - 2)) h
      generalize go r u (min ((digit w + t) / 4) (n + off (digit w) - 2)) = g at ih ⊢
      obtain ⟨r', u', k⟩ := g
      obtain ⟨h1, h2, h3⟩ := ih
      simp only at h1 h2 h3 ⊢
      refine ⟨by omega, h2, ?_⟩
      have e : (w, n) = dg (digit w) (n + off (digit w)) := by
        simp only [dg, Nat.add_sub_cancel]; rw [← sep_digit (by omega)]
      simp only [List.cons_append]
      rw [e]
      exact count (by omega) h3 (by omega) (by omega)

/-! ## Giving digits back and taking them out -/

theorem push_sound {n d : Nat} {u : U} (h : Good u.s) (hd : d < 4) :
    Good (push n d u).s ∧ (push n d u).chunks = (sep d, n) :: u.chunks := by
  have a1 : ∀ v, (4 * v + d) % 4 = d := by omega
  have a2 : ∀ v, (4 * v + d) / 4 = v := by omega
  have a3 : ∀ v, n + off d + v - v - off d = n := by omega
  obtain ⟨v, s⟩ := u
  cases s with
  | nil => exact ⟨⟨rfl, rfl⟩, by simp only [push, U.chunks, ups, a1, a2, dg, a3]⟩
  | cons x s => exact ⟨⟨rfl, rfl, h⟩, by simp only [push, U.chunks, ups, a1, a2, dg, a3]⟩

theorem settle_sound : ∀ (l : List Chunk) {u : U}, Good u.s →
    Good (settle l u).2.s ∧ (settle l u).1 ++ (settle l u).2.chunks = l ++ u.chunks
  | [], u, h => ⟨h, rfl⟩
  | (w, n) :: r, u, h => by
    obtain ⟨h1, h2⟩ := settle_sound r h
    simp only [settle]
    split
    · rename_i hc
      have hd : digit w < 4 := by
        have := hc.2; simp only [regular, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1
      obtain ⟨g1, g2⟩ := push_sound (n := n) h1 hd
      refine ⟨g1, ?_⟩
      rw [List.isEmpty_iff.1 hc.1] at h2
      rw [List.nil_append, g2, ← sep_digit hd, ← List.nil_append (settle r u).2.chunks, h2]; rfl
    · exact ⟨h1, by simp only [List.cons_append, h2]⟩

theorem pops_sound (b : Bool) : ∀ (s : List D) (v : Nat), Good s →
    Good (pops b v s).2.s ∧ (pops b v s).1 ++ (pops b v s).2.chunks = ups v s
  | [], v, h => ⟨trivial, rfl⟩
  | x :: s, v, h => by
    simp only [pops]
    split
    · obtain ⟨h1, h2⟩ := pops_sound b s (v / 4) h.tail
      exact ⟨h1, by simp only [List.cons_append, h2, ups]⟩
    · exact ⟨h.tail, rfl⟩

theorem pops_nil {b v s u} (h : pops b v s = ([], u)) : s = [] := by
  cases s with
  | nil => rfl
  | cons x s => simp only [pops] at h; split at h <;> cases h

/-! ## One sweep -/

theorem Run.ofPos {x y} (h : ∃ k, 0 < k ∧ steps k (H175626.tape x) = some (H175626.tape y)) : Run 0 x y := by
  obtain ⟨k, _, h⟩ := h; exact ⟨k, Nat.zero_le _, h⟩

theorem carryA_app (a b) : carryA (a ++ b) = carryA a ++ carryA b := List.flatMap_append
theorem outA_app (a b) : outA (a ++ b) = outA a ++ outA b := List.flatMap_append

theorem leadOf_app (b p us ts) : leadOf b p (us ++ ts) = leadOf b p us ++ outA ts := by
  cases b <;> simp [leadOf, stdL, H175626.rotL, outA_app]

theorem turn_sound {cs cs' : List Chunk} {b : Bool} (h : turn cs = some (b, cs')) (p : Nat) (vs : List (Nat × Nat))
    (z : List Chunk) : Run 0 (([], p + 2) :: carryA vs ++ cs ++ z) (leadOf b p vs ++ cs' ++ z) := by
  apply Run.ofPos
  unfold turn at h
  rcases hsp : spanA cs with ⟨ts, r⟩
  rw [hsp] at h
  have e := spanA_spec cs
  rw [hsp] at e
  simp only at e
  subst e
  rcases r with _ | ⟨⟨w, n⟩, rest⟩
  · cases h
  · simp only at h
    cases ht : turnOut w n with
    | some bo =>
      obtain ⟨b', out⟩ := bo
      rw [ht] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simpa only [carryA_app, leadOf_app, List.cons_append, List.append_assoc] using turnOut_sound ht p (vs ++ ts) (rest ++ z)
    | none =>
      rw [ht] at h
      cases n with
      | zero => cases h
      | succ y =>
        simp only at h
        rcases hsb : spanB rest with ⟨us, r2⟩
        have eb := spanB_spec rest
        rw [hsb] at eb
        simp only at eb
        by_cases w1 : w = [false, true]
        · subst w1
          simp only [↓reduceIte, hsb] at h
          subst eb
          rcases r2 with _ | ⟨⟨t, m⟩, rest2⟩
          · cases h
          · simp only at h
            cases hi : iOut t m with
            | none => rw [hi] at h; cases h
            | some out =>
              rw [hi] at h
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              have := iOut_sound hi p y (vs ++ ts) us (rest2 ++ z)
              rw [show H175626.rotL p (vs ++ ts) = leadOf true p vs ++ outA ts from leadOf_app true p vs ts] at this
              simpa only [carryA_app, List.cons_append, List.append_assoc] using this
        · by_cases w2 : w = [false, true, false, true, false, true]
          · subst w2
            simp only [w1, ↓reduceIte, hsb] at h
            subst eb
            rcases r2 with _ | ⟨⟨t, m⟩, rest2⟩
            · cases h
            · simp only at h
              cases hi : jOut t m with
              | none => rw [hi] at h; cases h
              | some out =>
                rw [hi] at h
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                have := jOut_sound hi p y (vs ++ ts) us (rest2 ++ z)
                rw [show H175626.rotL p (vs ++ ts) = leadOf true p vs ++ outA ts from leadOf_app true p vs ts] at this
                simpa only [carryA_app, List.cons_append, List.append_assoc] using this
          · simp only [w1, w2, ↓reduceIte] at h; cases h

/-- When every digit of the lazy part is 3, a carry through it is one count more. -/
theorem all3 : ∀ (s : List D) (v : Nat), Below (v + 1) s → (v + 1) % 4 ^ s.length = 0 →
    ∃ ts, ups v s = carryA ts ∧ ups (v + 1) s = outA ts
  | [], _, _, _ => ⟨[], rfl, rfl⟩
  | x :: s, v, hb, h => by
    obtain ⟨h1, h2⟩ := hb
    rw [List.length_cons, Nat.pow_succ'] at h
    have hd := Nat.dvd_of_mod_eq_zero h
    have h4 : (v + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right _ _) hd)
    have e : (v + 1) / 4 = v / 4 + 1 := by omega
    have h5 : (v / 4 + 1) % 4 ^ s.length = 0 := by
      rw [← e]; apply Nat.mod_eq_zero_of_dvd
      obtain ⟨c, hc⟩ := hd
      exact ⟨c, by rw [hc, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega)]⟩
    obtain ⟨ts, a, b⟩ := all3 s (v / 4) (by rw [← e]; exact h2) h5
    refine ⟨(0, x.a - v / 4 - 3) :: ts, ?_, ?_⟩
    · simp only [ups, a, show v % 4 = 3 by omega, dg, sep, off, carryA, List.flatMap_cons, wA, List.cons_append, List.nil_append]
      congr 2; omega
    · simp only [ups, h4, e, b, dg, sep, off, outA, List.flatMap_cons, outA1, List.cons_append, List.nil_append]
      congr 2; omega

/-! ## The state -/

theorem norm_eqv (l) : Eqv (norm l) l := blk_norm l

/-- The lazy parts further right are in order. -/
def GoodF : List Frame → Prop
  | [] => True
  | (_, u) :: fs => Good u.s ∧ GoodF fs

def S.Ok (x : S) : Prop := Good x.u.s ∧ GoodF x.fs

theorem tidy_sound {l u fs e} (h : Good u.s) (hf : GoodF fs) :
    (tidy l u fs e).Ok ∧ Eqv (l ++ u.chunks ++ fchunks fs ++ e) (tidy l u fs e).flat := by
  have hn := norm_eqv l
  unfold tidy
  split
  · rename_i h0
    rw [h0] at hn
    exact ⟨⟨h, hf⟩, ((hn.symm.app .rfl).app .rfl).app .rfl⟩
  · rename_i c r h0
    rw [h0] at hn
    obtain ⟨h1, h2⟩ := settle_sound r h
    have h3 : Eqv (l ++ u.chunks ++ fchunks fs ++ e)
        (c :: (settle r u).1 ++ (settle r u).2.chunks ++ fchunks fs ++ e) := by
      refine (((hn.symm.app .rfl).app .rfl).app .rfl).trans ?_
      simp only [List.cons_append, h2]
      exact .rfl
    simp only
    split
    · exact ⟨⟨h1, hf⟩, h3⟩
    · obtain ⟨g1, g2⟩ := settle_sound ((settle r u).1.takeWhile regular) (u := ⟨0, []⟩) trivial
      refine ⟨⟨g1, h1, hf⟩, h3.trans ?_⟩
      simp only [U.chunks, ups, List.append_nil] at g2
      conv => lhs; rw [← List.takeWhile_append_dropWhile (p := regular) (l := (settle r u).1), ← g2]
      simp only [S.flat, fchunks, U.chunks, List.cons_append, List.append_assoc]
      exact .rfl

theorem full_sound {cs : List Chunk} {y : S} (h : full cs = some y) : y.Ok ∧ Run 0 cs y.flat := by
  unfold full at h
  cases hs : sweep (norm cs) with
  | none => rw [hs] at h; cases h
  | some c1 =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hr : Run 0 cs (norm c1) := ((Run.ofPos (sweep_sound hs)).of (norm_eqv cs).symm).to (norm_eqv c1).symm
    cases hl : (norm c1).getLast? with
    | none =>
      rw [hl] at h; subst h
      rw [List.getLast?_eq_none_iff.1 hl] at hr
      exact ⟨⟨trivial, trivial⟩, hr⟩
    | some c =>
      rw [hl] at h; subst h
      obtain ⟨h1, h2⟩ := tidy_sound (l := (norm c1).dropLast) (u := ⟨0, []⟩) (fs := []) (e := [c]) trivial trivial
      refine ⟨h1, hr.to (.trans ?_ h2)⟩
      have : (norm c1).dropLast ++ [c] = norm c1 := by
        obtain ⟨h3, h4⟩ := List.getLast?_eq_some_iff.1 hl
        rw [h4, List.dropLast_concat]
      simp only [U.chunks, ups, fchunks, List.append_nil, this]
      exact .rfl

theorem more_sound {l : List Chunk} {u : U} {fs e} {y : S} (hg : Good u.s) (hf : GoodF fs)
    (h : more l u fs e = some y) : y.Ok ∧ Run 0 (l ++ u.chunks ++ fchunks fs ++ e) y.flat := by
  unfold more at h
  obtain ⟨h4, h5⟩ := pops_sound (openEnd l) u.s u.v hg
  split at h
  · rename_i u1 hp
    have hs : u.chunks = [] := by rw [U.chunks, pops_nil hp]; rfl
    split at h
    · simpa only [hs, fchunks, List.append_nil] using full_sound h
    · rename_i m u' fs
      simp only [Option.some.injEq] at h; subst h
      refine ⟨⟨hf.1, hf.2⟩, (Run.refl _).to ?_⟩
      have := (((norm_eqv (l ++ m)).symm.app (Eqv.rfl (x := u'.chunks))).app (Eqv.rfl (x := fchunks fs))).app (Eqv.rfl (x := e))
      simpa only [S.flat, hs, fchunks, List.append_nil, List.append_assoc] using this
  · rename_i c1 u1 _ hp
    rw [hp] at h4 h5
    simp only [Option.some.injEq] at h; subst h
    refine ⟨⟨h4, hf⟩, (Run.refl _).to ?_⟩
    have := (((norm_eqv (l ++ c1)).symm.app (Eqv.rfl (x := u1.chunks))).app (Eqv.rfl (x := fchunks fs))).app (Eqv.rfl (x := e))
    simp only at h5
    rw [show u.chunks = c1 ++ u1.chunks from h5.symm]
    simpa only [S.flat, List.append_assoc] using this

theorem through_sound {p ts u e fs} {y : S} (hg : Good u.s) (hf : GoodF fs) (ho : isOver u = true)
    (h : through p ts u e fs = some y) :
    y.Ok ∧ Run 0 (([], p + 2) :: carryA ts ++ u.chunks ++ fchunks fs ++ e) y.flat := by
  have H : ∃ us, u.chunks = carryA us ∧ ups (u.v + 1) u.s = outA us := by
    obtain ⟨v, s⟩ := u
    cases s with
    | nil => cases ho
    | cons d s =>
      simp only [isOver, shift_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ho
      exact all3 (d :: s) v (below hg ho.1) (by rw [← Good.len hg]; exact ho.2)
  obtain ⟨us, a, b⟩ := H
  unfold through at h
  split at h
  · split at h
    · rename_i he; subst he
      simp only [Option.some.injEq] at h; subst h
      refine ⟨⟨hg, trivial⟩, ?_⟩
      have := Run.ofPos (endOut_sound (w := [false, true]) rfl p (ts ++ us))
      rw [leadOf_app, carryA_app] at this
      simp only [S.flat, a]
      simpa only [b, U.chunks, leadOf, fchunks, List.append_nil, List.cons_append, List.append_assoc] using this
    · cases h
  · rename_i m u' fs
    split at h
    · rename_i b' m' hm
      split at hm
      · cases hm
      have r0 := turn_sound hm p (ts ++ us) (u'.chunks ++ fchunks fs ++ e)
      rw [leadOf_app, carryA_app] at r0
      have e0 : Run 0 (([], p + 2) :: carryA ts ++ u.chunks ++ fchunks ((m, u') :: fs) ++ e)
          (leadOf b' p ts ++ ups (u.v + 1) u.s ++ norm m' ++ u'.chunks ++ fchunks fs ++ e) := by
        rw [a, b]
        refine Run.to (y := leadOf b' p ts ++ outA us ++ m' ++ u'.chunks ++ fchunks fs ++ e) ?_ ?_
        · simpa only [fchunks, List.cons_append, List.append_assoc] using r0
        · exact (((Eqv.rfl.app (norm_eqv m').symm).app .rfl).app .rfl).app .rfl
      simp only at h
      split at h
      · simp only [Option.some.injEq] at h; subst h
        refine ⟨⟨hg, hf⟩, ?_⟩
        simpa only [S.flat, fchunks, U.chunks, List.append_assoc] using e0
      · simp only [Option.some.injEq] at h; subst h
        obtain ⟨h1, h2⟩ := tidy_sound (l := leadOf b' p ts ++ ups (u.v + 1) u.s ++ norm m') (e := e) hf.1 hf.2
        exact ⟨h1, e0.to h2⟩
    · obtain ⟨h4, h5⟩ := pops_sound (openEnd m) u'.s u'.v hf.1
      split at h
      · cases h
      · rename_i c1 u1 _ hp
        rw [hp] at h4 h5
        simp only [Option.some.injEq] at h; subst h
        refine ⟨⟨hg, h4, hf.2⟩, (Run.refl _).to ?_⟩
        simp only at h5
        simp only [S.flat, fchunks]
        rw [show u'.chunks = c1 ++ u1.chunks from h5.symm]
        have := (norm_eqv (m ++ c1)).symm.app (Eqv.rfl (x := u1.chunks ++ (fchunks fs ++ e)))
        have := (Eqv.rfl (x := ([], p + 2) :: carryA ts ++ u.chunks)).app this
        simpa only [List.append_assoc, List.cons_append] using this

theorem adv_sound {T : Nat} {x y : S} {c : Nat} (hg : x.Ok) (h : adv T x = some (y, c)) :
    y.Ok ∧ Run c x.flat y.flat := by
  unfold adv at h
  split at h
  case h_2 => cases h
  rename_i l p r u fs e
  obtain ⟨hg, hf⟩ := hg
  simp only at hg hf
  split at h
  · rename_i hl; subst hl
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := tidy_sound (l := ([], 2) :: ([false, true, true], p + 1) :: r) (e := e) hg hf
    refine ⟨h1, Run.to ?_ h2⟩
    simpa only [S.flat, List.cons_append] using Run.ofPos (g_L p (r ++ u.chunks ++ fchunks fs ++ e))
  split at h
  · cases h
  rename_i hl
  simp only [ne_eq, Decidable.not_not] at hl
  subst hl
  have hb : Good (if blocked r then (r, u, 0) else go r u T).2.1.s ∧
      Incs (if blocked r then (r, u, 0) else go r u T).2.2 (r ++ u.chunks)
        ((if blocked r then (r, u, 0) else go r u T).1 ++ (if blocked r then (r, u, 0) else go r u T).2.1.chunks) := by
    split
    · exact ⟨hg, .zero _⟩
    · exact (go_sound r (t := T) hg).2
  obtain ⟨h2, h3⟩ := hb
  generalize (if blocked r then (r, u, 0) else go r u T) = g at h h2 h3
  obtain ⟨r', u', t⟩ := g
  simp only at h h2 h3
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨h2, hf⟩, ?_⟩
    have := (h3.run p (fchunks fs ++ e)).to (z := norm (([], p + 2 + t) :: r') ++ (u'.chunks ++ (fchunks fs ++ e)))
      (by simpa only [List.cons_append, List.append_assoc] using
        (norm_eqv (([], p + 2 + t) :: r')).symm.app (Eqv.rfl (x := u'.chunks ++ (fchunks fs ++ e))))
    simpa only [S.flat, List.cons_append, List.append_assoc] using this
  split at h
  · rename_i b r1 hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    split at hs
    · cases hs
    obtain ⟨h1, h4⟩ := tidy_sound (l := leadOf b p [] ++ r1) (e := e) hg hf
    refine ⟨h1, Run.to ?_ h4⟩
    simpa only [S.flat, List.append_assoc, List.cons_append, carryA, List.flatMap_nil, List.nil_append] using
      turn_sound hs p [] (u.chunks ++ fchunks fs ++ e)
  split at h
  · rename_i hc
    obtain ⟨c1, c2⟩ := hc
    split at h
    · rename_i y1 ht
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      have e0 := spanA_spec r
      rw [List.isEmpty_iff.1 c1, List.append_nil] at e0
      have := through_sound hg hf c2 ht
      rwa [e0] at this
    · cases hm : more (([], p + 2) :: r ++ u.chunks) ⟨0, []⟩ fs e with
      | none => rw [hm] at h; cases h
      | some y1 =>
        rw [hm] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        simpa only [S.flat, U.chunks, ups, List.append_nil] using more_sound (u := ⟨0, []⟩) trivial hf hm
  · cases hm : more (([], p + 2) :: r) u fs e with
    | none => rw [hm] at h; cases h
    | some y1 =>
      rw [hm] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact more_sound hg hf hm

theorem runs_sound {T N : Nat} : ∀ (f : Nat) {x : S} {c : Nat} {i : List Chunk}, x.Ok → Run c i x.flat →
    (runs T N f x c).2.2 = true → ∃ y, Run N i y
  | 0, _, _, _, _, _, h => by cases h
  | f + 1, x, c, i, hg, hr, h => by
    simp only [runs] at h
    split at h
    · rename_i l; exact ⟨_, hr.le l⟩
    split at h
    · cases h
    · rename_i y k ha
      obtain ⟨h1, h2⟩ := adv_sound hg ha
      exact runs_sound f h1 (hr.trans h2) h

/-- **If the program counts to `N`, the machine is still running after `N` steps from blank tape.** -/
theorem still_running {T N f : Nat} (h : (runs T N f s0 0).2.2 = true) : ∃ c, steps N init = some c := by
  obtain ⟨y, n, l, hn⟩ := runs_sound f (x := s0) (i := c0) ⟨trivial, trivial⟩ (Run.refl _) h
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show N ≤ 176 + n by omega)
  exact steps_le (b := d) _ (hd ▸ steps_seq _ start hn)

end Q175626
