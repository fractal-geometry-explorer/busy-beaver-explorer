import Count
import TM.GapQueueLong

/-!
# A fast version of the closed map: `1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB`

One rebuild reads 2 i + 1 low digits of the up-counter N, moves the rest down over them, subtracts a small number and
writes one new digit 1 at the top (`nextS` in `Orbit.lean`).  `loc` is that step on a window of low digits, computed
with numbers instead of digit lists; `loc_sound` proves that it agrees with `nextS` whatever stands above the window.
So `TM/GapQueue.lean` can run the map with a queue.

`far` ends such a run at a state where the map is defined, where `rebuild_lasts` (`Count.lean`) gives at least 2^n
further steps.
-/

set_option linter.unusedVariables false
set_option exponentiation.threshold 1000

namespace H49767
open TM TM.GapQueue
open H49767Delta (Mode walkAux walk termO termQ termStop pv lower)

/-! ## The walk on numbers -/

/-- The variables of `walkAux`. -/
structure WS where
  S : Mode
  flag : Bool
  borrow : Bool
  k : Nat
  p : Nat
  d : Nat

/-- The walk after some pairs: it goes on, or it has stopped (and the next digit is the new header). -/
inductive WR
  | more (s : WS)
  | stop (k p d : Nat)

/-- The walk over the `m` lowest pairs of the number `x`. -/
def w1 : Nat → Nat → WS → WR
  | 0, _, s => .more s
  | m + 1, x, ⟨S, flag, borrow, k, p, d⟩ =>
    let v := lower borrow (x % 4)
    if v = 3 then w1 m (x / 4) ⟨S, flag, borrow && x % 4 == 0, k + 1, p, d⟩
    else match S with
      | .O =>
        if v = 1 then .stop k p d
        else w1 m (x / 4) ⟨if v = 0 then .O else .Q, if v = 0 then flag else false, v == 0, 0, p + k + 1,
          d * 2 ^ (5 * (k + 1)) + termO k⟩
      | .Q => w1 m (x / 4) ⟨if v = 0 then .Q else .O, if v = 0 then true else flag, true, 0, p + k + 1,
          d * 2 ^ (5 * (k + 1)) + termQ flag k v⟩

/-- The same by halves, at most `e` times. -/
def wD : Nat → Nat → Nat → WS → WR
  | 0, m, x, s => w1 m x s
  | e + 1, m, x, s =>
    if m ≤ 30 then w1 m x s else
      let h := m / 2
      let y := x >>> (2 * h)
      match wD e h (x - y <<< (2 * h)) s with
      | .stop k p d => .stop k p d
      | .more s' => wD e (m - h) y s'

/-- `walkAux` with its variables in one value. -/
def wa (l : List Bool) (s : WS) : Option (Nat × Bool × Nat) := walkAux (pairsOf l) s.S s.flag s.borrow s.k s.p s.d

/-- The answer after a stop, `l` being the digits not read yet. -/
def fin (k p d : Nat) (l : List Bool) : Option (Nat × Bool × Nat) :=
  match l with
  | [] => none
  | a :: _ => some (p + k + 1, a, d * 2 ^ (5 * (k + 1)) + termStop k a)

/-- `r` is what the walk does with the digits `u`, whatever follows them. -/
def Does (u : List Bool) (s : WS) (r : WR) : Prop :=
  match r with
  | .more s' => 2 * (s'.p + s'.k) = 2 * (s.p + s.k) + u.length ∧ ∀ Y, wa (u ++ Y) s = wa Y s'
  | .stop k p d => ∃ t, p + k + 1 = s.p + s.k + t ∧ 2 * t ≤ u.length ∧ ∀ Y, wa (u ++ Y) s = fin k p d ((u ++ Y).drop (2 * t))

theorem pv_mod (x : Nat) : pv (x % 2 == 1, x / 2 % 2 == 1) = x % 4 := by
  have h1 : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have h2 : x / 2 % 2 = 0 ∨ x / 2 % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [pv, h1, h2] <;> omega

theorem Does.cons {a b : Bool} {u : List Bool} {s s' : WS} {r : WR} (hk : s'.p + s'.k = s.p + s.k + 1)
    (h1 : ∀ Y, wa (a :: b :: Y) s = wa Y s') (h : Does u s' r) : Does (a :: b :: u) s r := by
  cases r with
  | more s2 => exact ⟨by have := h.1; simp only [List.length_cons]; omega, fun Y => by
      rw [List.cons_append, List.cons_append, h1, h.2]⟩
  | stop k p d =>
    obtain ⟨t, h2, h3, h4⟩ := h
    refine ⟨t + 1, by omega, by simp only [List.length_cons]; omega, fun Y => ?_⟩
    rw [List.cons_append, List.cons_append, h1, h4]
    rfl

theorem w1_does : ∀ (m x : Nat) (s : WS), Does (bitsOf (2 * m) x) s (w1 m x s)
  | 0, x, s => ⟨rfl, fun Y => rfl⟩
  | m + 1, x, ⟨S, flag, borrow, k, p, d⟩ => by
    have e : bitsOf (2 * (m + 1)) x = (x % 2 == 1) :: (x / 2 % 2 == 1) :: bitsOf (2 * m) (x / 4) := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
      simp only [bitsOf]
      rw [show x / 2 / 2 = x / 4 by omega]
    rw [e]
    have hw : ∀ Y, wa ((x % 2 == 1) :: (x / 2 % 2 == 1) :: Y) ⟨S, flag, borrow, k, p, d⟩ = _ := fun Y =>
      walkAux_cons (x % 2 == 1, x / 2 % 2 == 1) (pairsOf Y) S flag borrow k p d
    simp only [pv_mod] at hw
    simp only [w1]
    split
    · rename_i h3
      exact Does.cons (by simp only; omega) (fun Y => by rw [hw, ite_eq_left h3]; rfl) (w1_does m _ _)
    · rename_i h3
      cases S with
      | O =>
        simp only
        split
        · rename_i h1
          refine ⟨1, by simp only, by simp, fun Y => ?_⟩
          rw [List.cons_append, List.cons_append, hw, ite_eq_right h3]
          simp only [ite_eq_left h1]
          show _ = fin k p d (bitsOf (2 * m) (x / 4) ++ Y)
          generalize bitsOf (2 * m) (x / 4) ++ Y = l
          cases l with
          | nil => rfl
          | cons a l => cases l <;> rfl
        · rename_i h1
          exact Does.cons (by simp only [Nat.add_zero]) (fun Y => by rw [hw, ite_eq_right h3]; simp only [ite_eq_right h1]; rfl)
            (w1_does m _ _)
      | Q =>
        exact Does.cons (by simp only [Nat.add_zero]) (fun Y => by rw [hw, ite_eq_right h3]; rfl) (w1_does m _ _)

theorem Does.append {u u' : List Bool} {s s' : WS} {r : WR} (h1 : Does u s (.more s')) (h2 : Does u' s' r) :
    Does (u ++ u') s r := by
  obtain ⟨a1, a2⟩ := h1
  cases r with
  | more s2 => exact ⟨by have := h2.1; rw [List.length_append]; omega, fun Y => by rw [List.append_assoc, a2, h2.2]⟩
  | stop k p d =>
    obtain ⟨t, b1, b2, b3⟩ := h2
    obtain ⟨c, hc⟩ : ∃ c, u.length = 2 * c := ⟨s'.p + s'.k - (s.p + s.k), by omega⟩
    refine ⟨c + t, by omega, by rw [List.length_append]; omega, fun Y => ?_⟩
    rw [List.append_assoc, a2, b3, show 2 * (c + t) = u.length + 2 * t by omega, ← List.drop_drop, List.drop_left]

theorem Does.right {u : List Bool} (u' : List Bool) {s : WS} {k p d : Nat} (h : Does u s (.stop k p d)) :
    Does (u ++ u') s (.stop k p d) := by
  obtain ⟨t, h1, h2, h3⟩ := h
  exact ⟨t, h1, by rw [List.length_append]; omega, fun Y => by rw [List.append_assoc, h3]⟩

theorem bitsOf_split : ∀ (l m x Z : Nat), x < 2 ^ l → bitsOf (l + m) (x + 2 ^ l * Z) = bitsOf l x ++ bitsOf m Z
  | 0, m, x, Z, h => by obtain rfl : x = 0 := by simpa using h
                        simp [bitsOf]
  | l + 1, m, x, Z, h => by
    rw [Nat.pow_succ] at h
    have e : 2 ^ (l + 1) * Z = 2 * (2 ^ l * Z) := by rw [Nat.pow_succ]; grind
    have ih := bitsOf_split l m (x / 2) Z (by omega)
    rw [show l + 1 + m = (l + m) + 1 by omega, e]
    simp only [bitsOf, List.cons_append]
    rw [show (x + 2 * (2 ^ l * Z)) / 2 = x / 2 + 2 ^ l * Z by omega, ih,
      show (x + 2 * (2 ^ l * Z)) % 2 = x % 2 by omega]


theorem wD_does : ∀ (e m x : Nat) (s : WS), x < 2 ^ (2 * m) → Does (bitsOf (2 * m) x) s (wD e m x s)
  | 0, m, x, s, _ => w1_does m x s
  | e + 1, m, x, s, hx => by
    simp only [wD]
    split
    · exact w1_does m x s
    · have hp := Nat.two_pow_pos (2 * (m / 2))
      have hm : 2 * (m / 2) + 2 * (m - m / 2) = 2 * m := by omega
      have h0 : x - (x >>> (2 * (m / 2))) <<< (2 * (m / 2)) = x % 2 ^ (2 * (m / 2)) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        have := Nat.div_add_mod x (2 ^ (2 * (m / 2))); rw [Nat.mul_comm] at this; omega
      rw [h0, Nat.shiftRight_eq_div_pow]
      have hlo := Nat.mod_lt x hp
      have hs := bitsOf_split (2 * (m / 2)) (2 * (m - m / 2)) (x % 2 ^ (2 * (m / 2))) (x / 2 ^ (2 * (m / 2))) hlo
      rw [hm, Nat.mod_add_div] at hs
      rw [hs]
      have ih1 := wD_does e (m / 2) _ s hlo
      split
      · rename_i k p d h
        rw [h] at ih1
        exact ih1.right _
      · rename_i s' h
        rw [h] at ih1
        exact ih1.append (wD_does e (m - m / 2) _ s' (by
          rw [Nat.div_lt_iff_lt_mul hp, ← Nat.pow_add]; rwa [show 2 * (m - m / 2) + 2 * (m / 2) = 2 * m by omega]))

/-- The walk on a window: (i, next digit, δ). -/
def wk (h : Bool) (L w : Nat) : Option (Nat × Bool × Nat) :=
  let m := (L - 1) / 2
  match wD 64 m (if L = 2 * m then w else w - (w >>> (2 * m)) <<< (2 * m)) ⟨if h then .Q else .O, false, false, 0, 0, 0⟩ with
  | .stop k p d =>
    let b := (w >>> (2 * (p + k + 1))) % 2 == 1
    some (p + k + 1, b, d * 2 ^ (5 * (k + 1)) + termStop k b)
  | .more _ => none

/-- One rebuild on the window. -/
def loc (h : Bool) (L w : Nat) : Loc Bool :=
  match wk h L w with
  | some (i, b, δ) =>
    let x := w >>> (2 * i + 1)
    if 2 * i + 2 ≤ L ∧ δ ≤ x then .ok b (5 * i + 3) (L - (2 * i + 1)) (x - δ) else .no
  | none => .no

theorem drop_bitsOf : ∀ (k m x : Nat), (bitsOf (k + m) x).drop k = bitsOf m (x / 2 ^ k)
  | 0, m, x => by simp
  | k + 1, m, x => by
    rw [show k + 1 + m = (k + m) + 1 by omega]
    simp only [bitsOf, List.drop_succ_cons]
    rw [drop_bitsOf k m (x / 2), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2]

/-- The machine gets from the V = 0 moment of s4 to that of the state (h, N, n). -/
def At (h : Bool) (N n : Nat) : Prop := 1 ≤ n ∧ Reach (mc s4) (mc (h, bitsOf (n + 1) N, n))

/-- A shift of a number whose window has `L` digits. -/
theorem shift_split {w L Z j : Nat} (hj : j ≤ L) : (w + 2 ^ L * Z) / 2 ^ j = w / 2 ^ j + 2 ^ (L - j) * Z := by
  have e : 2 ^ L * Z = 2 ^ j * (2 ^ (L - j) * Z) := by rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  rw [e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]

theorem sub_shift (a b c d : Nat) (h : d ≤ a) : a - d + b + c = a + b + c - d := by omega

/-- One rebuild whose walk gives (i, b, δ), in terms of the window. -/
theorem at_next {g b : Bool} {L w Z n i δ : Nat} (hw : w < 2 ^ L) (hL : L ≤ n + 1) (hZ : Z < 2 ^ (n + 1 - L))
    (hr : walk g (pairsOf (bitsOf (n + 1) (w + 2 ^ L * Z))) = some (i, b, δ)) (hi : 2 * i + 2 ≤ L) (hδ : δ ≤ w / 2 ^ (2 * i + 1))
    (h : At g (w + 2 ^ L * Z) n) :
    At b (w / 2 ^ (2 * i + 1) - δ + 2 ^ (L - (2 * i + 1)) * Z + 2 ^ (n + (5 * i + 3))) (n + (5 * i + 3)) := by
  obtain ⟨h1, h2⟩ := h
  have hN : w + 2 ^ L * Z < 2 ^ (n + 1) := by
    have : 2 ^ (n + 1) = 2 ^ L * 2 ^ (n + 1 - L) := by rw [← Nat.pow_add]; congr 1; omega
    have h3 : 2 ^ L * (Z + 1) ≤ 2 ^ L * 2 ^ (n + 1 - L) := Nat.mul_le_mul_left _ hZ
    rw [Nat.mul_add] at h3; omega
  have hn : nextS (g, bitsOf (n + 1) (w + 2 ^ L * Z), n) = some (b, bitsOf (n + 5 * i + 3 + 1)
      (val ((bitsOf (n + 1) (w + 2 ^ L * Z)).drop (2 * i + 1)) + 2 ^ (n + 5 * i + 3) - δ), n + 5 * i + 3) := by
    simp only [nextS, hr, length_bitsOf]
    rw [ite_eq_left (by omega)]
  rw [show n + 1 = (2 * i + 1) + (n - 2 * i) by omega, drop_bitsOf, val_bitsOf _ _ (by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    rwa [show n - 2 * i + (2 * i + 1) = n + 1 by omega]), shift_split (by omega)] at hn
  obtain ⟨-, t, -, ht⟩ := nextS_plus _ _ ⟨h1, by simp [length_bitsOf]; omega⟩ hn
  refine ⟨by omega, h2.trans ⟨t, ?_⟩⟩
  rw [show n + 1 = (2 * i + 1) + (n - 2 * i) by omega, ht]
  rw [show n + (5 * i + 3) = n + 5 * i + 3 by omega]
  rw [sub_shift _ _ _ _ hδ]

/-- `loc` finds the walk of the whole counter. -/
theorem walk_of_wk {h : Bool} {L w Z n : Nat} {r : Nat × Bool × Nat} (hw : w < 2 ^ L) (hL : L ≤ n + 1)
    (hr : wk h L w = some r) :
    walk h (pairsOf (bitsOf (n + 1) (w + 2 ^ L * Z))) = some r := by
  unfold wk at hr
  simp only at hr
  split at hr
  · rename_i k p d hD
    simp only [Option.some.injEq] at hr
    subst hr
    generalize hm : (L - 1) / 2 = m at *
    have hp := Nat.two_pow_pos (2 * m)
    have h0 : (if L = 2 * m then w else w - (w >>> (2 * m)) <<< (2 * m)) = w % 2 ^ (2 * m) := by
      split
      · rename_i h; rw [← h, Nat.mod_eq_of_lt hw]
      · rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        have := Nat.div_add_mod w (2 ^ (2 * m)); rw [Nat.mul_comm] at this; omega
    rw [h0] at hD
    have hd := wD_does 64 m (w % 2 ^ (2 * m)) ⟨if h then .Q else .O, false, false, 0, 0, 0⟩ (Nat.mod_lt _ hp)
    rw [hD] at hd
    obtain ⟨t, h1, h2, h3⟩ := hd
    rw [length_bitsOf] at h2
    simp only [Nat.zero_add] at h1
    subst h1
    -- the digits of N as the ones read and the ones above
    have e2 : w + 2 ^ L * Z = w % 2 ^ (2 * m) + 2 ^ (2 * m) * (w / 2 ^ (2 * m) + 2 ^ (L - 2 * m) * Z) := by
      have := Nat.div_add_mod w (2 ^ (2 * m))
      have e3 : 2 ^ L = 2 ^ (2 * m) * 2 ^ (L - 2 * m) := by rw [← Nat.pow_add]; congr 1; omega
      rw [Nat.mul_add, ← Nat.mul_assoc, ← e3]; omega
    have e := bitsOf_split (2 * m) (n + 1 - 2 * m) (w % 2 ^ (2 * m)) (w / 2 ^ (2 * m) + 2 ^ (L - 2 * m) * Z) (Nat.mod_lt _ hp)
    rw [show 2 * m + (n + 1 - 2 * m) = n + 1 by omega, ← e2] at e
    have h4 := h3 (bitsOf (n + 1 - 2 * m) (w / 2 ^ (2 * m) + 2 ^ (L - 2 * m) * Z))
    rw [← e] at h4
    refine Eq.trans h4 ?_
    obtain ⟨c, hc⟩ : ∃ c, n + 1 = 2 * (p + k + 1) + (c + 1) := ⟨n - 2 * (p + k + 1), by omega⟩
    rw [hc, drop_bitsOf, shift_split (by omega)]
    simp only [bitsOf, fin]
    have e5 : (w / 2 ^ (2 * (p + k + 1)) + 2 ^ (L - 2 * (p + k + 1)) * Z) % 2 = w / 2 ^ (2 * (p + k + 1)) % 2 := by
      rw [show L - 2 * (p + k + 1) = (L - 2 * (p + k + 1) - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
      omega
    rw [e5, Nat.shiftRight_eq_div_pow]
  · cases hr

theorem loc_sound : GapQueue.Sound loc At := by
  intro fl L w fl' p L' w' Z n h hw hL hZ hp hL' hat
  unfold loc at h
  split at h
  · rename_i i b δ hwk
    dsimp only at h
    split at h
    · rename_i h2
      simp only [Loc.ok.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rw [Nat.shiftRight_eq_div_pow] at h2 ⊢
      exact at_next hw hL hZ (walk_of_wk hw hL hwk) h2.1 h2.2 hat
    · cases h
  · cases h

/-! ## A run from s5 -/

/-- The state after s4, all of N in the window.  (The rebuild from s4 borrows from the new digit at the top, which
`loc` does not do.) -/
def start : GapQueue.St Bool :=
  ⟨false, 530, 3514776401986872174070733209129673327241950873673372369609125386824681433320640857831539136261433893472811576588198116511619809784687849534463317129262905950207, 531, [], []⟩

/-- The window decides the next rebuild. -/
def goes (s : GapQueue.St Bool) : Bool :=
  match wk s.fl s.L s.w with
  | some (i, _, _) => decide (2 * i + 2 ≤ s.L)
  | none => false

/-- `k` rebuilds from s5, then one more whose length counts; is n at least `n` there? -/
def far (k n : Nat) : Bool :=
  match run2 loc 64 k start with
  | some s => match seek2 goes 64 1 s with
    | some s => decide (n ≤ s.n)
    | none => false
  | none => false

theorem next_s4 : nextS s4 = some (start.fl, bitsOf (start.n + 1) start.w, start.n) := by decide +kernel

theorem start_at : start.Ok ∧ At start.fl start.N start.n := by
  obtain ⟨-, t, -, ht⟩ := nextS_plus _ _ good_s4 next_s4
  exact ⟨⟨by decide, rfl⟩, by decide, t, ht⟩

theorem far_sound {k n : Nat} (h : far k n = true) : Lasts (2 ^ n) (mc s4) := by
  unfold far at h
  split at h
  · rename_i s1 h1
    split at h
    · rename_i s2 h2
      have hn := of_decide_eq_true h
      obtain ⟨a1, b3, b4⟩ := run2_sound loc_sound 64 k start s1 start_at.1 start_at.2 h1
      obtain ⟨⟨b1, b2⟩, c1, c2, c3, b5⟩ := seek2_sound goes 64 1 s1 s2 a1 h2
      rw [← c1, ← c2, ← c3] at b4
      rw [← c2] at b3
      unfold goes at b5
      split at b5
      · rename_i i b δ hwk
        have hi := of_decide_eq_true b5
        refine Lasts.after b4 ?_
        obtain ⟨t, ht, c, hc⟩ := rebuild_lasts s2.fl (bitsOf (s2.n + 1) s2.N) s2.n b3 i b δ
          (walk_of_wk b1 (by omega) hwk) (by simp [length_bitsOf]) (by rw [length_bitsOf]; omega)
        exact ⟨t, Nat.le_trans (Nat.pow_le_pow_right (by decide) hn) ht, c, hc⟩
      · cases b5
    · cases h
  · cases h

/-- The run from blank tape lasts at least 2^n steps if `far k n` holds. -/
theorem lasts_of_far {k n : Nat} (h : far k n = true) : Lasts (2 ^ n) init :=
  Lasts.after blank_to_s4 (far_sound h)

theorem runs_of_far {k n : Nat} (h : far k n = true) : ∃ c, steps (2 ^ n) init = some c := by
  obtain ⟨t, ht, c, hc⟩ := lasts_of_far h
  rw [show t = 2 ^ n + (t - 2 ^ n) by omega] at hc
  exact steps_le trans hc

end H49767
