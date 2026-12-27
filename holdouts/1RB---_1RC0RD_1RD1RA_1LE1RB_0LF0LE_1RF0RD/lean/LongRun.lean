import Converse

/-!
# A whole round of the map in a few operations, and a long proved run

A *round* is the chain of event phases from one overflow to the next, and that overflow.

* `chain`: from `PN d M Y` with `Y < 2^(d+1)` the event phases run to `PN (M-1) M (Y + 2^M - 2^(d+1))`; if there is at
  least one, they take at least `2^(M-2)` steps.
* `arun_J`: with a J junction the right side is one counter, so the junction machine ends at a known place (no loop).
* `arun_K`: with a K junction only the low end of the counter is read, digit by digit (`kgo`).
* `ov d M Y`: the round on numbers, with a few additions and shifts; `round_spec` proves it from `phase`.
* `rounds k`: 2^k rounds.  `rounds_spec` and `long_of_rounds` turn an evaluation of `rounds` into a bound on the machine's run.
-/

namespace H140108

open TM

/-! ## Step counts -/

/-- `a` reaches `b` in at least `n` steps. -/
def ReachN (n : Nat) (a b : Cfg St) : Prop := ∃ t, n ≤ t ∧ steps t a = some b

theorem Reach.toN {a b : Cfg St} (h : Reach a b) : ReachN 0 a b := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, by omega, ht⟩

theorem ReachN.trans' {m n : Nat} {a b c : Cfg St} (h1 : ReachN m a b) (h2 : ReachN n b c) : ReachN (m + n) a c := by
  obtain ⟨t1, l1, h1⟩ := h1
  obtain ⟨t2, l2, h2⟩ := h2
  exact ⟨t1 + t2, by omega, TM.steps_seq trans h1 h2⟩

theorem ReachN.mono {m n : Nat} {a b : Cfg St} (h : ReachN m a b) (hn : n ≤ m) : ReachN n a b := by
  obtain ⟨t, l, h⟩ := h
  exact ⟨t, by omega, h⟩

theorem ctr_inc_ne (ds : List Bool) (hd : false ∈ ds) (T : Tape) : ctr (inc ds) T ≠ ctr ds T := by
  intro h
  have h2 := congrFun h 2
  match ds, hd with
  | false :: l, _ => exact Bool.noConfusion h2
  | true :: l, _ => exact Bool.noConfusion h2

theorem count_nat_pos (w v : Nat) (hv : v + 2 < 2 ^ (w + 1)) (ds : List Bool) (hd : false ∈ ds) (L T : Tape) :
    ReachN 1 ⟨enc (false :: bitsOf (w + 1) v) L, ctr ds T, .B⟩
      ⟨enc (false :: bitsOf (w + 1) (v + 2)) L, ctr (inc ds) T, .B⟩ := by
  obtain ⟨t, ht⟩ := count_nat w v hv ds hd L T
  refine ⟨t, ?_, ht⟩
  cases t with
  | zero =>
    exfalso
    have h := congrArg Cfg.r (Option.some.inj ht)
    exact ctr_inc_ne ds hd T h.symm
  | succ t => omega

/-- `n` counts take at least `n` steps. -/
theorem count_manyN (w v l c : Nat) (L T : Tape) : ∀ n : Nat, v + 2 * n < 2 ^ (w + 1) → c + n < 2 ^ l →
    ReachN n ⟨enc (false :: bitsOf (w + 1) v) L, ctr (bitsOf l c) T, .B⟩
      ⟨enc (false :: bitsOf (w + 1) (v + 2 * n)) L, ctr (bitsOf l (c + n)) T, .B⟩
  | 0, _, _ => ⟨0, by omega, rfl⟩
  | n + 1, hv, hc => by
    refine ReachN.trans' (count_manyN w v l c L T n (by omega) (by omega)) ?_
    have h := count_nat_pos w (v + 2 * n) (by omega) (bitsOf l (c + n)) (false_mem_bitsOf l (c + n) (by omega)) L T
    rw [bitsOf_inc l (c + n) (by omega)] at h
    rw [show v + 2 * (n + 1) = v + 2 * n + 2 by omega, show c + (n + 1) = c + n + 1 by omega]
    exact h

/-- An event phase takes at least `2^d` steps. -/
theorem event_stepN {d M Y : Nat} (hY : Y + 2 ^ (d + 1) < 2 ^ M) :
    ReachN (2 ^ d) (PN d M Y) (PN (d + 1) M (Y + 2 ^ (d + 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := by
    cases M with
    | zero => have := pow_pos' (d + 1); simp at hY
    | succ m => exact ⟨m, rfl⟩
  have hp0 := two_pow_pos d
  have h1 := pow_succ' d
  unfold PN P
  rw [ctr_P_pad]
  have := count_manyN m Y (d + 2) (2 ^ d) L0 blank (2 ^ d) (by omega) (by rw [pow_succ', pow_succ']; omega)
  rw [show 2 ^ d + 2 ^ d = 2 ^ (d + 1) by omega, bitsOf_pow, show Y + 2 * 2 ^ d = Y + 2 ^ (d + 1) by omega] at this
  exact this

theorem chain : ∀ (i d M Y : Nat), d + 1 + i = M → Y < 2 ^ (d + 1) →
    ReachN (if i = 0 then 0 else 2 ^ (M - 2)) (PN d M Y) (PN (M - 1) M (Y + 2 ^ M - 2 ^ (d + 1)))
  | 0, d, M, Y, hi, hY => by
    subst hi
    rw [show Y + 2 ^ (d + 1 + 0) - 2 ^ (d + 1) = Y by simp]
    exact ⟨0, by simp, rfl⟩
  | i + 1, d, M, Y, hi, hY => by
    have h1 := pow_succ' (d + 1)
    have h2 : 2 ^ (d + 1 + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hs := event_stepN (d := d) (M := M) (Y := Y) (by omega)
    have hc := chain i (d + 1) M (Y + 2 ^ (d + 1)) (by omega) (by omega)
    rw [show Y + 2 ^ (d + 1) + 2 ^ M - 2 ^ (d + 1 + 1) = Y + 2 ^ M - 2 ^ (d + 1) by omega] at hc
    refine (hs.trans' hc).mono ?_
    rw [if_neg (by omega)]
    split
    · rw [show M - 2 = d by omega]; omega
    · omega

/-! ## The junction machine without a loop -/

/-- Behind a J junction the right side is one counter; it stops when that counter is a power of two. -/
theorem arun_J : ∀ (n w v l c : Nat) (H : List Bool) {d w' v' : Nat},
    arun n ⟨w, v, l, c, false, H⟩ = .done d w' v' → c < 2 ^ l →
    ((H = [] ∧ 1 ≤ l ∧ c = 2 ^ (l - 1)) ∨ (H ≠ [] ∧ valOf H < 2 ^ (H.length - 1))) →
    d + 1 = l + H.length ∧ w' = w ∧ v' + 2 * (c + 2 ^ l * valOf H) = v + 2 * 2 ^ (l + H.length - 1)
  | 0, _, _, _, _, _, _, _, _, h, _, _ => by cases h
  | n + 1, w, v, l, c, [], d, w', v', h, hc, hV => by
    obtain ⟨-, hl, hc'⟩ : [] = ([] : List Bool) ∧ 1 ≤ l ∧ c = 2 ^ (l - 1) := by
      rcases hV with h | h
      · exact h
      · exact absurd rfl h.1
    have hs : astep ⟨w, v, l, c, false, []⟩ = .done (l - 1) w v := by
      simp only [astep]
      rw [if_neg (by omega), if_pos hc']
    simp only [arun, hs, Res.done.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    subst hc'
    simp [valOf]; omega
  | n + 1, w, v, l, c, hd :: H1, d, w', v', h, hc, hV => by
    have hV' : valOf (hd :: H1) < 2 ^ H1.length := by
      rcases hV with h | h
      · exact absurd h.1 (by simp)
      · simpa using h.2
    have hlen : (hd :: H1).length = H1.length + 1 := rfl
    rw [hlen]
    by_cases h1 : c + 1 < 2 ^ l
    · by_cases hv : v + 2 * (2 ^ l - 1 - c) < 2 ^ (w + 1)
      · have hs : astep ⟨w, v, l, c, false, hd :: H1⟩
            = .next ⟨w, v + 2 * (2 ^ l - 1 - c), l, 2 ^ l - 1, false, hd :: H1⟩ := by
          simp only [astep]; rw [if_pos h1, if_pos hv]
        simp only [arun, hs] at h
        have := arun_J n _ _ _ _ _ h (by omega) (Or.inr ⟨by simp, by simpa using hV'⟩)
        rw [hlen] at this
        omega
      · have hs : astep ⟨w, v, l, c, false, hd :: H1⟩ = .stuck := by
          simp only [astep]; rw [if_pos h1, if_neg hv]
        simp only [arun, hs] at h; cases h
    · have hc' : c = 2 ^ l - 1 := by omega
      have hpl := two_pow_pos l
      by_cases hv : v + 2 < 2 ^ (w + 1)
      · cases hd with
        | false =>
          have hs : astep ⟨w, v, l, c, false, false :: H1⟩ = .next ⟨w, v + 2, l + 1, 2 ^ l, false, H1⟩ := by
            simp only [astep]; rw [if_neg h1, if_pos hc', if_pos trivial, if_pos hv]
          simp only [arun, hs] at h
          have e : valOf (false :: H1) = 2 * valOf H1 := by simp [valOf]
          rw [e] at hV' ⊢
          have hps := pow_succ' l
          have := arun_J n _ _ _ _ _ h (by omega) (by
            cases H1 with
            | nil => exact Or.inl ⟨rfl, by omega, by simp⟩
            | cons a T =>
              refine Or.inr ⟨by simp, ?_⟩
              rw [List.length_cons, pow_succ'] at hV'
              simp only [List.length_cons, Nat.add_sub_cancel]
              omega)
          rw [hps] at this
          rw [show l + (H1.length + 1) - 1 = l + 1 + H1.length - 1 by omega]
          have e2 : 2 ^ l * (2 * valOf H1) = 2 * 2 ^ l * valOf H1 := by
            rw [Nat.mul_left_comm, Nat.mul_assoc]
          rw [e2]
          omega
        | true =>
          have hs : astep ⟨w, v, l, c, false, true :: H1⟩ = .next ⟨w, v + 2, l + leadOnes H1 + 2,
              2 ^ (l + leadOnes H1 + 1), false, H1.drop (leadOnes H1 + 1)⟩ := by
            simp only [astep]; rw [if_neg h1, if_pos hc', if_neg (by simp), if_neg (by simp), if_pos hv]
          simp only [arun, hs] at h
          have e : valOf (true :: H1) = 1 + 2 * valOf H1 := by simp [valOf]
          rw [e] at hV' ⊢
          obtain ⟨e1, e2⟩ := leadOnes_spec H1
          generalize leadOnes H1 = s at *
          have hps := two_pow_pos s
          rcases e2 with e2 | e2
          · exfalso
            rw [e2, List.append_nil] at e1
            have a := valOf_ones_append [] s
            rw [List.append_nil, ← e1] at a
            have b : H1.length = s := by rw [e1]; simp
            simp [valOf] at a
            rw [b] at hV'
            omega
          · generalize H1.drop (s + 1) = D at *
            rw [e2] at e1
            have a := valOf_ones_append (false :: D) s
            rw [← e1] at a
            have a2 : valOf (false :: D) = 2 * valOf D := by simp [valOf]
            rw [a2] at a
            have b : H1.length = s + (D.length + 1) := by rw [e1]; simp
            rw [b] at hV' ⊢
            have hb2 : 2 ^ (s + (D.length + 1)) = 2 ^ s * (2 * 2 ^ D.length) := by rw [Nat.pow_add, pow_succ']
            have hD : 2 * valOf D + 1 ≤ 2 ^ D.length := by
              have h3 : 2 ^ s * (2 * (2 * valOf D + 1)) < 2 ^ s * (2 * 2 ^ D.length + 1) := by
                rw [Nat.mul_left_comm, ← a, Nat.mul_add (2 ^ s), ← hb2]; omega
              have := Nat.lt_of_mul_lt_mul_left h3
              omega
            have := arun_J n _ _ _ _ _ h (by rw [pow_succ' (l + s + 1)]; have := two_pow_pos (l + s + 1); omega) (by
              cases D with
              | nil => exact Or.inl ⟨rfl, by omega, by simp⟩
              | cons a T =>
                refine Or.inr ⟨by simp, ?_⟩
                rw [List.length_cons, pow_succ'] at hD
                simp only [List.length_cons, Nat.add_sub_cancel]
                omega)
            obtain ⟨c1, c2, c3⟩ := this
            refine ⟨by omega, c2, ?_⟩
            rw [show l + (s + (D.length + 1) + 1) - 1 = l + s + 2 + D.length - 1 by omega]
            have p1 : 2 ^ (l + s + 1) = 2 ^ l * (2 * 2 ^ s) := by rw [Nat.add_assoc, Nat.pow_add, pow_succ']
            have p2 : 2 ^ (l + s + 2) = 2 * (2 ^ l * (2 * 2 ^ s)) := by rw [pow_succ' (l + s + 1), p1]
            have key : 2 ^ l * (1 + 2 * valOf H1) + 2 ^ l = 2 ^ (l + s + 1) + 2 ^ (l + s + 2) * valOf D := by
              have q : 1 + 2 * valOf H1 + 1 = 2 * (2 ^ s * (2 * valOf D + 1)) := by omega
              have q2 : 2 ^ l * (1 + 2 * valOf H1) + 2 ^ l = 2 ^ l * (1 + 2 * valOf H1 + 1) := by
                rw [Nat.mul_add _ _ 1, Nat.mul_one]
              rw [q2, q, p2, p1]
              generalize 2 ^ l = A
              generalize 2 ^ s = B
              generalize valOf D = X
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
              have z : A * (2 * (B * (2 * X))) = 2 * (A * (2 * B)) * X := by
                ac_rfl
              rw [z]; omega
            omega
      · exfalso
        have hs : astep ⟨w, v, l, c, false, hd :: H1⟩ = .stuck := by
          simp only [astep]; rw [if_neg h1, if_pos hc', if_neg hv]; cases hd <;> simp [hv]
        simp only [arun, hs] at h; cases h

/-- Behind a K junction: `low` is `l` ones, the shifted counter has `m` digits and value `h`; result `(d, M, Y)`. -/
def kgo : Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, _, _, _, _, _ => none
  | f + 1, w, v, l, m, h =>
    bif h % 2 == 0 then
      (bif m == 1 then some (l, w + 1, v + 2) else kgo f w (v + 2 * 2 ^ l) (l + 1) (m - 1) (h / 2))
    else bif l % 2 == 0 then
      some (m - 2, w + 3 * (l / 2) + 2, 2 ^ (3 * (l / 2)) * (1 + 2 * v) + 2 * (2 ^ (m - 2) - h / 2))
    else kgo f (w + 3 * (l / 2) + 3) (1 + 2 ^ (3 * (l / 2) + 2) * (1 + 2 * v)) 0 (m - 1) (h / 2)

theorem arun_K : ∀ (n w v l c m h : Nat) {d w' v' : Nat},
    arun n ⟨w, v, l, c, true, bitsOf m h⟩ = .done d w' v' → c < 2 ^ l → 1 ≤ m → h < 2 ^ (m - 1) →
    ∀ f, m ≤ f → kgo f w (v + 2 * (2 ^ l - 1 - c)) l m h = some (d, w' + 1, v')
  | 0, _, _, _, _, _, _, _, _, _, h, _, _, _ => by cases h
  | n + 1, w, v, l, c, m, h, d, w', v', hr, hc, hm, hh => by
    intro f hf
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨f, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hh
    rw [bitsOf_succ] at hr
    by_cases h1 : c + 1 < 2 ^ l
    · by_cases hv : v + 2 * (2 ^ l - 1 - c) < 2 ^ (w + 1)
      · have hs : astep ⟨w, v, l, c, true, (h % 2 == 1) :: bitsOf m (h / 2)⟩
            = .next ⟨w, v + 2 * (2 ^ l - 1 - c), l, 2 ^ l - 1, true, (h % 2 == 1) :: bitsOf m (h / 2)⟩ := by
          simp only [astep]; rw [if_pos h1, if_pos hv]
        simp only [arun, hs] at hr
        rw [← bitsOf_succ] at hr
        have := arun_K n _ _ _ _ _ _ hr (by omega) hm (by simpa using hh) (f + 1) hf
        simpa using this
      · have hs : astep ⟨w, v, l, c, true, (h % 2 == 1) :: bitsOf m (h / 2)⟩ = .stuck := by
          simp only [astep]; rw [if_pos h1, if_neg hv]
        simp only [arun, hs] at hr; cases hr
    · have hc' : c = 2 ^ l - 1 := by omega
      have hpl := two_pow_pos l
      rw [show v + 2 * (2 ^ l - 1 - c) = v by omega]
      rcases Nat.mod_two_eq_zero_or_one h with h2 | h2
      · by_cases hv : v + 2 < 2 ^ (w + 1)
        · have hs : astep ⟨w, v, l, c, true, (h % 2 == 1) :: bitsOf m (h / 2)⟩
              = .next ⟨w, v + 2, l + 1, 2 ^ l, true, bitsOf m (h / 2)⟩ := by
            simp only [astep]; rw [if_neg h1, if_pos hc', h2, if_pos (by rfl), if_pos hv]
          simp only [arun, hs] at hr
          simp only [kgo, h2, BEq.rfl, Bool.cond_true]
          cases m with
          | zero =>
            simp only [Nat.zero_add, BEq.rfl, Bool.cond_true]
            cases n with
            | zero => cases hr
            | succ n =>
              have hs2 : astep ⟨w, v + 2, l + 1, 2 ^ l, true, bitsOf 0 (h / 2)⟩ = .done l w (v + 2) := by
                simp [astep, bitsOf]
              simp only [arun, hs2, Res.done.injEq] at hr
              obtain ⟨rfl, rfl, rfl⟩ := hr
              rfl
          | succ m =>
            rw [show (m + 1 + 1 == 1) = false by simp, Bool.cond_false, Nat.add_sub_cancel]
            rw [pow_succ'] at hh
            have hps := pow_succ' l
            have := arun_K n _ _ _ _ _ _ hr (by omega) (by omega) (by rw [Nat.add_sub_cancel]; omega) f (by omega)
            rw [show v + 2 + 2 * (2 ^ (l + 1) - 1 - 2 ^ l) = v + 2 * 2 ^ l by omega] at this
            exact this
        · have hs : astep ⟨w, v, l, c, true, (h % 2 == 1) :: bitsOf m (h / 2)⟩ = .stuck := by
            simp only [astep]; rw [if_neg h1, if_pos hc', h2, if_pos (by rfl), if_neg hv]
          simp only [arun, hs] at hr; cases hr
      · have hm1 : 1 ≤ m := by
          cases m with
          | zero => simp at hh; omega
          | succ m => omega
        obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [pow_succ'] at hh
        have hh2 : h / 2 < 2 ^ m := by omega
        rcases Nat.mod_two_eq_zero_or_one l with l2 | l2
        · have hs : astep ⟨w, v, l, c, true, (h % 2 == 1) :: bitsOf (m + 1) (h / 2)⟩
              = .next ⟨w + 3 * (l / 2) + 1, 2 ^ (3 * (l / 2)) * (1 + 2 * v), 0, 0, false, bitsOf (m + 1) (h / 2)⟩ := by
            simp only [astep]; rw [if_neg h1, if_pos hc', h2, if_neg (by decide), if_pos trivial, if_pos l2]
          simp only [arun, hs] at hr
          have hval : valOf (bitsOf (m + 1) (h / 2)) = h / 2 := by
            rw [valOf_bitsOf, Nat.mod_eq_of_lt (by rw [pow_succ']; omega)]
          have := arun_J n _ _ _ _ _ hr (by simp) (Or.inr ⟨by simp [bitsOf_succ], by
            rw [hval, length_bitsOf]; exact hh2⟩)
          rw [hval, length_bitsOf] at this
          simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul, Nat.add_sub_cancel] at this
          obtain ⟨c1, rfl, c3⟩ := this
          simp only [kgo, h2, l2, BEq.rfl, Bool.cond_true, show ((1 : Nat) == 0) = false from rfl, Bool.cond_false,
            show m + 1 + 1 - 2 = m by omega]
          simp only [Option.some.injEq, Prod.mk.injEq]
          exact ⟨by omega, trivial, by omega⟩
        · have hs : astep ⟨w, v, l, c, true, (h % 2 == 1) :: bitsOf (m + 1) (h / 2)⟩
              = .next ⟨w + 3 * (l / 2) + 3, 1 + 2 ^ (3 * (l / 2) + 2) * (1 + 2 * v), 0, 0, true,
                  bitsOf (m + 1) (h / 2)⟩ := by
            simp only [astep]; rw [if_neg h1, if_pos hc', h2, if_neg (by decide), if_pos trivial, if_neg (by omega)]
          simp only [arun, hs] at hr
          have := arun_K n _ _ _ _ _ _ hr (by simp) (by omega) (by simpa using hh2) f (by omega)
          simp only [kgo, h2, l2, show ((1 : Nat) == 0) = false from rfl, Bool.cond_false, Nat.add_sub_cancel]
          simpa using this

/-! ## One round -/

/-- The configurations right after an overflow. -/
def Nice (d M Y : Nat) : Prop := 2 ≤ Y ∧ Y < 2 ^ (d + 1) ∧ d + 1 ≤ M

/-- The overflow of `PN (M-1) M R`. -/
def ovR (M R : Nat) : Option (Nat × Nat × Nat) :=
  bif R % 2 == 0 then some (M, M + 1, R + 1) else kgo (M + 2) (M - 1) 0 0 (M + 2) (2 ^ (M + 1) + 1 - R)

/-- The next configuration right after an overflow. -/
def ov (d M Y : Nat) : Option (Nat × Nat × Nat) := ovR M (Y + 2 ^ M - 2 ^ (d + 1))

theorem ovR_spec {M R : Nat} (hM : 1 ≤ M) (hR : 2 ≤ R) (hRM : R < 2 ^ M) :
    ∃ d' M' Y', ovR M R = some (d', M', Y') ∧ Good d' M' Y' ∧ Reach (PN (M - 1) M R) (PN d' M' Y') := by
  obtain ⟨d', M', Y', hp, hg⟩ := phase_some (d := M - 1) (M := M) (Y := R) ⟨hR, hRM, by omega⟩
    (fun h => by have := h.1; omega)
  refine ⟨d', M', Y', ?_, hg, phase_sound hp⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hp
  have hps := pow_succ' m
  have hps2 := pow_succ' (m + 1)
  have hps3 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := pow_succ' (m + 1)
  unfold phase at hp
  rw [if_neg (by omega), if_neg (by omega)] at hp
  split at hp
  · rename_i s0 d1 w1 v1 hrun
    split at hp
    · cases hp
    · simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      unfold overflowStart at hrun
      unfold ovR
      rcases Nat.mod_two_eq_zero_or_one R with h | h
      · rw [if_neg (by omega)] at hrun
        have hx : 2 * ((2 ^ (m + 1) - 2 + R % 2 - R) / 2) = 2 ^ (m + 1) - 2 - R := by omega
        have hval : valOf (bitsOf (m + 2) (2 ^ m + (2 ^ (m + 1) - 2 + R % 2 - R) / 2 + 1))
            = 2 ^ m + (2 ^ (m + 1) - 2 + R % 2 - R) / 2 + 1 := by
          rw [valOf_bitsOf, Nat.mod_eq_of_lt (by omega)]
        have := arun_J _ _ _ _ _ _ hrun (by simp) (Or.inr ⟨by simp [bitsOf_succ], by
          rw [hval, length_bitsOf, show m + 2 - 1 = m + 1 by omega]; omega⟩)
        rw [hval, length_bitsOf, Nat.pow_zero, Nat.one_mul, show 0 + (m + 2) - 1 = m + 1 by omega] at this
        simp only [h, BEq.rfl, Bool.cond_true, Option.some.injEq, Prod.mk.injEq]
        omega
      · rw [if_pos h, Nat.add_sub_cancel] at hrun
        have hx : 2 * ((2 ^ (m + 1) - 2 + R % 2 - R) / 2) = 2 ^ (m + 1) - 1 - R := by omega
        have e : false :: bitsOf (m + 2) (2 ^ m + (2 ^ (m + 1) - 2 + R % 2 - R) / 2 + 1)
            = bitsOf (m + 1 + 2) (2 ^ (m + 1 + 1) + 1 - R) := by
          rw [show 2 ^ (m + 1 + 1) + 1 - R
            = (if false then 1 else 0) + 2 * (2 ^ m + (2 ^ (m + 1) - 2 + R % 2 - R) / 2 + 1) by simp; omega,
            show m + 1 + 2 = (m + 2) + 1 by omega, bitsOf_cons]
        rw [e] at hrun
        have := arun_K _ _ _ _ _ _ _ hrun (by simp) (by omega)
          (by rw [show m + 1 + 2 - 1 = m + 1 + 1 by omega]; omega) (m + 1 + 2) (by omega)
        rw [h, show ((1 : Nat) == 0) = false from rfl, Bool.cond_false]
        simpa using this
  · cases hp

theorem round_spec {d M Y : Nat} (h : Nice d M Y) :
    ∃ d' M' Y', ov d M Y = some (d', M', Y') ∧ Good d' M' Y' ∧ Reach (PN d M Y) (PN d' M' Y') := by
  obtain ⟨h1, h2, h3⟩ := h
  have hp : 2 ^ (d + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) h3
  obtain ⟨d', M', Y', e, hg, hr⟩ := ovR_spec (M := M) (R := Y + 2 ^ M - 2 ^ (d + 1)) (by omega) (by omega) (by omega)
  obtain ⟨t, -, ht⟩ := chain (M - (d + 1)) d M Y (by omega) h2
  exact ⟨d', M', Y', e, hg, Reach.trans' ⟨t, ht⟩ hr⟩

/-! ## Many rounds, written so that Lean's kernel can evaluate them -/

/-- `force x f = f x`; the kernel evaluates `x` to a numeral before it goes on. -/
def force {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | n + 1 => f (Nat.succ n)

theorem force_eq {α : Type} (x : Nat) (f : Nat → α) : force x f = f x := by cases x <;> rfl

/-- `kgo` with its arguments evaluated at every step. -/
def kgoF : Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, _, _, _, _, _ => none
  | f + 1, w, v, l, m, h =>
    bif h % 2 == 0 then
      (bif m == 1 then some (l, w + 1, v + 2) else
        force (v + 2 * 2 ^ l) fun v => force (l + 1) fun l => force (m - 1) fun m => force (h / 2) fun h => kgoF f w v l m h)
    else bif l % 2 == 0 then
      some (m - 2, w + 3 * (l / 2) + 2, 2 ^ (3 * (l / 2)) * (1 + 2 * v) + 2 * (2 ^ (m - 2) - h / 2))
    else force (w + 3 * (l / 2) + 3) fun w => force (1 + 2 ^ (3 * (l / 2) + 2) * (1 + 2 * v)) fun v =>
      force (m - 1) fun m => force (h / 2) fun h => kgoF f w v 0 m h

theorem kgoF_eq : ∀ (f w v l m h : Nat), kgoF f w v l m h = kgo f w v l m h
  | 0, _, _, _, _, _ => rfl
  | f + 1, w, v, l, m, h => by simp only [kgoF, kgo, force_eq, kgoF_eq f]

/-- One round; `none` if the result is not `Nice`. -/
def roundF (s : Nat × Nat × Nat) : Option (Nat × Nat × Nat) :=
  match s with
  | (d, M, Y) =>
    force (Y + 2 ^ M - 2 ^ (d + 1)) fun R =>
      match (bif R % 2 == 0 then some (M, M + 1, R + 1) else
          force (2 ^ (M + 1) + 1 - R) fun h => force (M - 1) fun w => force (M + 2) fun m => kgoF m w 0 0 m h) with
      | none => none
      | some (d, M, Y) => force d fun d => force M fun M => force Y fun Y =>
        bif Nat.blt Y (2 ^ (d + 1)) then some (d, M, Y) else none

theorem roundF_spec {d M Y d' M' Y' : Nat} (hn : Nice d M Y) (h : roundF (d, M, Y) = some (d', M', Y')) :
    Nice d' M' Y' ∧ Reach (PN d M Y) (PN d' M' Y') := by
  obtain ⟨d1, M1, Y1, e, hg, hr⟩ := round_spec hn
  unfold ov ovR at e
  simp only [roundF, force_eq, kgoF_eq, e] at h
  cases hb : Nat.blt Y1 (2 ^ (d1 + 1)) with
  | false => simp [hb] at h
  | true =>
    simp only [hb, Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨⟨hg.1, Nat.blt_eq.mp hb, hg.2.2⟩, hr⟩

/-- `2^k` rounds. -/
def rounds : Nat → Nat × Nat × Nat → Option (Nat × Nat × Nat)
  | 0, s => roundF s
  | k + 1, s => match rounds k s with
    | none => none
    | some s' => rounds k s'

theorem rounds_spec : ∀ (k : Nat) {d M Y d' M' Y' : Nat}, Nice d M Y → rounds k (d, M, Y) = some (d', M', Y') →
    Nice d' M' Y' ∧ Reach (PN d M Y) (PN d' M' Y')
  | 0, _, _, _, _, _, _, hn, h => roundF_spec hn h
  | k + 1, d, M, Y, d', M', Y', hn, h => by
    unfold rounds at h
    split at h
    · cases h
    · rename_i s hs
      obtain ⟨d1, M1, Y1⟩ := s
      obtain ⟨n1, r1⟩ := rounds_spec k hn hs
      obtain ⟨n2, r2⟩ := rounds_spec k n1 h
      exact ⟨n2, r1.trans' r2⟩

/-- From a configuration right after an overflow with a counter shorter than the string, the next overflow is at least
`2^(M-2)` steps away. -/
theorem long_of_nice {d M Y : Nat} (hn : Nice d M Y) (hd : d + 2 ≤ M) (hr : ∃ t, steps t init = some (PN d M Y)) :
    ∃ s c, 2 ^ (M - 2) ≤ s ∧ steps s init = some c := by
  obtain ⟨t, ht⟩ := hr
  obtain ⟨u, hu, hs⟩ := chain (M - (d + 1)) d M Y (by have := hn.2.2; omega) hn.2.1
  rw [if_neg (by omega)] at hu
  exact ⟨t + u, _, by omega, TM.steps_seq trans ht hs⟩

end H140108
