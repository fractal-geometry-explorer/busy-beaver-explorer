import GrownEnds

/-!
# From level to level: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  A digit has become a stock, and two words u and its marker are left of it.  J more packets cross the stock.  Do they get through?

* `Cell.fars`: the packets cross what is left of the digit and the inert cells behind it.  Then the last string in front of the next level turns the digit of that level into a stock as well, and at most
  J + ex - red packets cross this stock.  So the question for one level becomes the same question for the next level further back, with fewer packets.
* `Node`: one kind of level with its certificates.  `Closed G`: behind every level of the list G stands a level of the list again.
* `hands_levels`: the answer is yes for every level of a closed list (GrownNodes.lean), if enough packets have come before (2^E) and the digits are large.  Each step back takes 18 from J + w (w: a weight of
  the level) and 3 from E, so the steps end before the newest levels are met.
* `kind_trips`: a stock of any kind answers N packets with N + `Kind.ex` crossings.  `crs_fars`, `crk_fars`, `loop_fars`: lists of crossings.  `far_turn`: a packet that crosses a stock turns the next digit into one.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! ## A stock of any kind answers N packets -/

theorem third_trips {K : Third} {l : List LOp} {C : List Bool} {k : Nat} (h : K.from l C k = true) {N m : Nat} (hm : 200 ≤ m) {B B' : Tape} (hB : Fars (lfars l + N) B B') : Long N (app C (rep m wL B)) := by
  simp only [Third.from, Bool.and_eq_true] at h
  obtain ⟨h0, h⟩ := h
  split at h
  · rename_i S n v c e
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, hn⟩ := h
    obtain rfl := lprog_fars l e
    obtain ⟨B1, h1, h2⟩ := Fars.split hB
    obtain ⟨t1, f1, r1, k1⟩ := lprog_sound l e (m - 200) h1
    have k2 := blk_trips k (third_lasts h0 (M := m - 200 + n) (by omega) N h2)
    generalize rep (m - 200 + n) wL B1 = S1 at *
    rw [u_front] at k1
    obtain ⟨f3, r3, k3⟩ := r1.trips k2
    rw [Nat.sub_add_cancel hm] at k1
    exact trips_less (Trips.add k1 k3) (by have := Nat.mul_le_mul (Nat.one_le_pow v 4 (by decide)) (Nat.le_refl (4 * N)); omega)
  · cases h

theorem fast_trips {l0 l : List LOp} {C S : List Bool} {v q c : Nat} (h : fastP l0 l C S v q c = true) (r m : Nat) {B B' : Tape} (hB : Fars (lfars l0 + c * r) B B') :
    ∃ Z, Trips (lcost l0 + lcost l * r) (app C (rep (q * r + (m + 400)) wL B)) Z := by
  simp only [fastP, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  split at h1
  · rename_i S1 n1 w1 c1 e1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨⟨rfl, hq⟩, rfl⟩, rfl⟩ := h1
    have H : ∀ (r m : Nat) {B B' : Tape}, Fars (c1 * r) B B' → ∃ f, Row 0 f ∧ Trips (lcost l * r) (app S1 (rep (q * r + (m + 200)) wL B)) (f (app S1 (rep (m + 200) wL B'))) := by
      intro r
      induction r with
      | zero => intro m B B' hB; cases hB; exact ⟨id, .nil, by rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add]; rfl⟩
      | succ r ih =>
        intro m B B' hB
        rw [Nat.mul_succ, Nat.add_comm] at hB
        obtain ⟨B1, h3, h4⟩ := Fars.split hB
        obtain ⟨f1, r1, k1⟩ := lprog_cost l e1 (q * (r + 1) + m) h3
        obtain ⟨f2, r2, k2⟩ := ih m h4
        rw [show q * (r + 1) + m + n1 = q * r + (m + 200) by rw [Nat.mul_succ]; omega] at k1
        obtain ⟨f3, r3, k3⟩ := r1.trips k2
        refine ⟨_, r3.comp r2, ?_⟩
        rw [Nat.mul_succ (lcost l), Nat.add_comm (lcost l * r)]
        rw [Nat.pow_zero, Nat.one_mul] at k3
        exact Trips.add k1 k3
    split at h2
    · rename_i S2 n2 w2 c2 e2
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
      obtain ⟨⟨rfl, rfl⟩, -⟩ := h2
      obtain rfl := lprog_fars l0 e2
      obtain ⟨B1, h3, h4⟩ := Fars.split hB
      obtain ⟨f1, r1, k1⟩ := lprog_cost l0 e2 (q * r + (m + 200)) h3
      obtain ⟨f2, r2, k2⟩ := H r (m + n2) h4
      rw [show q * r + (m + 200) + 200 = q * r + (m + 400) by omega, show q * r + (m + 200) + n2 = q * r + (m + n2 + 200) by omega] at k1
      obtain ⟨f3, r3, k3⟩ := r1.trips k2
      exact trips_less (Trips.add k1 k3) (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))) _)
    · cases h2
  · cases h1

/-- N packets need at most N + `ex` crossings. -/
def Kind.ex : Kind → Nat
  | .slow l => lfars l + 15
  | .third _ l _ => lfars l
  | .fast l0 _ _ _ _ c => max (lfars l0) (lfars l0 + c - lcost l0)

/-- In fast rounds, a packet takes at most one word and one crossing. -/
def Kind.fit : Kind → Bool
  | .fast _ l _ _ q c => decide (q ≤ lcost l ∧ c ≤ lcost l ∧ 1 ≤ lcost l ∧ lcost l ≤ 100)
  | _ => true

theorem pow_big : ∀ x : Nat, 256 * (5 * x + 4) + 1 ≤ 4 ^ (4 * (2 + x) + 3)
  | 0 => by decide
  | x + 1 => by
    have := pow_big x
    rw [show 4 * (2 + (x + 1)) + 3 = 4 * (2 + x) + 3 + 4 by omega, Nat.pow_add]; omega

/-- **A stock of any kind answers N packets.** -/
theorem kind_trips {K : Kind} {C : List Bool} (h : K.ok C = true) (hf : K.fit = true) {N m : Nat} (hm : 6 * N + 1500 ≤ m) {B B' : Tape} (hB : Fars (K.ex + N) B B') : Long N (app C (rep m wL B)) := by
  cases K with
  | slow l =>
    simp only [Kind.ex] at hB
    obtain ⟨B1, h1⟩ := fars_less hB (j := lfars l + (5 * ((4 * (2 + N / 5) + 3) / 4) + 5)) (by omega)
    exact stock_answers h h1 (by omega) (Nat.le_trans (by omega) (pow_big (N / 5)))
  | third K l k =>
    exact third_trips h (by omega) hB
  | fast l0 l S v q c =>
    simp only [Kind.fit, decide_eq_true_eq] at hf
    obtain ⟨f1, f2, f3, f4⟩ := hf
    simp only [Kind.ex] at hB
    simp only [Kind.ok] at h
    generalize hP : lcost l = P at *
    obtain ⟨r, a1, a2, a3⟩ : ∃ r, N ≤ lcost l0 + P * r ∧ (r = 0 ∨ c * r + lcost l0 ≤ c + N) ∧ q * r ≤ N + 100 := by
      by_cases hN : N ≤ lcost l0
      · exact ⟨0, by omega, .inl rfl, by omega⟩
      · obtain ⟨x, hx⟩ : ∃ x, N = lcost l0 + 1 + x := ⟨N - lcost l0 - 1, by omega⟩
        have d1 := Nat.div_add_mod x P
        have d2 := Nat.mod_lt x f3
        have d3 := Nat.mul_le_mul_right (x / P) f2
        have d4 := Nat.mul_le_mul_right (x / P) f1
        refine ⟨x / P + 1, ?_, .inr ?_, ?_⟩ <;> rw [Nat.mul_add, Nat.mul_one] <;> omega
    obtain ⟨B1, h1⟩ := fars_less hB (j := lfars l0 + c * r) (by
      rcases a2 with rfl | a2
      · rw [Nat.mul_zero]; omega
      · omega)
    obtain ⟨Z, h2⟩ := fast_trips h r (m - q * r - 400) h1
    rw [show q * r + (m - q * r - 400 + 400) = m by omega, hP] at h2
    exact trips_less h2 a1

/-! ## Crossings -/

/-- Crossings of a string in front of a digit: `go as b` with the words and packets that each of them takes from the digit. -/
def crs : List Op → List Bool → Option (List Bool)
  | [], S => some S
  | .go as b :: p, S => ((runG .C b as S cA .A).bind (splitPre tl)).bind (crs p)
  | _ :: _, _ => none

theorem crs_fars : ∀ (p : List Op) {S S' : List Bool}, crs p S = some S' → ∀ {Y Y' : Tape}, RespP p Y Y' → Fars (cost p) (app S Y) (app S' Y')
  | [], S, S', h, Y, Y', hy => by
    simp only [crs, Option.some.injEq] at h; subst h
    have hy : Y = Y' := hy
    subst hy; rfl
  | .go as b :: p, S, S', h, Y, Y', ⟨Y1, h1, hy⟩ => by
    obtain ⟨S1, e1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S2, e2, e3⟩ := Option.bind_eq_some_iff.mp e1
    rw [splitPre_sound _ _ _ e3] at e2
    exact ⟨_, far_any e2 h1, crs_fars p h hy⟩
  | .lev _ _ :: _, _, _, h, _, _, _ => by cases h
  | .ink _ _ :: _, _, _, h, _, _, _ => by cases h

/-- A crossing of a string in front of a stock.  `q`: it uses the first a words and gives b back.  `f`: it also crosses that stock; Y is what it leaves on its way in, and it meets k words on its way back. -/
inductive KOp where
  | q (a : Nat) (D : List Bool) (b : Nat)
  | f (a : Nat) (Y : List Bool) (k : Nat) (D : List Bool)

def endC (o : Option (LR St)) (l : List Bool) : Bool := match o with
  | some (.exR _ l' .C) => l' == l
  | _ => false

theorem endC_sound {l r l' : List Bool} {q : St} (h : endC (lrun trans 20000 0 l r q) l' = true) (L R : Tape) : ∃ s, steps s ⟨app l L, app r R, q⟩ = some ⟨app l' L, R, .C⟩ := by
  unfold endC at h; split at h
  · rename_i n l1 e
    obtain rfl := eq_of_beq h
    exact ⟨_, lrun_sound trans 20000 0 _ _ _ _ e L R⟩
  · cases h

/-- The words that are left of n, and the packets that cross the stock. -/
def crk : List KOp → List Bool → Nat → Option (List Bool × Nat × Nat)
  | [], S, n => some (S, n, 0)
  | .q a D b :: l, S, n => if a ≤ n ∧ endC (lrun trans 20000 0 (S ++ Wn a) cA .A) (tl ++ (D ++ Wn b)) = true then crk l D (n - a + b) else none
  | .f a Y k D :: l, S, n => if a + k ≤ n ∧ isA (lrun trans 20000 0 (S ++ Wn a) cA .A) (cA ++ Y) = true ∧ endC (lrun trans 20000 0 (Wr k) Y .C) (tl ++ (D ++ [true])) = true then
      (crk l D (n - a - k + 1)).map fun x => (x.1, x.2.1, x.2.2 + 1) else none

/-- What a packet does that crosses a stock and then the tape X. -/
theorem far_mk {X X' : Tape} (h : ∀ R, ∃ s, steps s ⟨X, app cA R, .A⟩ = some ⟨app tl X', R, .C⟩) : Far X X' := by
  intro n R
  obtain ⟨s1, h1⟩ := far_ws n X R
  obtain ⟨s2, h2⟩ := h (rep n cwA R)
  obtain ⟨s3, h3⟩ := far_cs n (app tl X') R
  exact ⟨_, steps_seq trans (steps_seq trans h1 h2) h3⟩

/-- The head comes back over a stock with Y right of it. -/
theorem back_far {Y D : List Bool} {k : Nat} (h2 : endC (lrun trans 20000 0 (Wr k) Y .C) (tl ++ (D ++ [true])) = true) (j : Nat) {B B' : Tape} (hB : Far B B') {c : Config} {R : Tape}
    (h1 : ∃ s, steps s c = some (lcfg (rep (k + j) wL B) (app (cA ++ Y) R) .A)) : ∃ s, steps s c = some ⟨app tl (app D (rep (j + 1) wL B')), R, .C⟩ := by
  obtain ⟨n1, s1⟩ := h1
  rw [← app_app] at s1
  obtain ⟨n2, s2⟩ := cA_lcfg (hB (k + j) (app Y R)) (by simp)
  obtain ⟨n3, s3⟩ := endC_sound h2 (rep j wr (app tl B')) R
  rw [app_Wr, ← rep_add, ← app_app, ← app_app, show app [true] (rep j wr (app tl B')) = rep (j + 1) wL B' from wr_wL j B'] at s3
  exact ⟨_, steps_seq trans (steps_seq trans s1 s2) s3⟩

theorem crk_fars : ∀ (l : List KOp) {S S' : List Bool} {n n' c : Nat}, crk l S n = some (S', n', c) → ∀ (m : Nat) {B B' : Tape}, Fars c B B' →
    Fars l.length (app S (rep (m + n) wL B)) (app S' (rep (m + n') wL B'))
  | [], S, S', n, n', c, h, m, B, B', hB => by
    simp only [crk, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases hB; rfl
  | .q a D b :: l, S, S', n, n', c, h, m, B, B', hB => by
    unfold crk at h
    split at h
    · rename_i hc
      refine ⟨_, far_mk fun R => ?_, crk_fars l h m hB⟩
      obtain ⟨s, e⟩ := endC_sound hc.2 (rep (m + (n - a)) wL B) R
      rw [← app_app, ← app_app, ← app_app, app_Wn, app_Wn, ← rep_add, ← rep_add, show a + (m + (n - a)) = m + n by omega, show b + (m + (n - a)) = m + (n - a + b) by omega] at e
      exact ⟨s, e⟩
    · cases h
  | .f a Y k D :: l, S, S', n, n', c, h, m, B, B', hB => by
    unfold crk at h
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3⟩ := hc
      obtain ⟨⟨x1, x2, x3⟩, hx, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨B1, b1, b2⟩ := hB
      refine ⟨_, far_mk fun R => ?_, crk_fars l hx m b2⟩
      obtain ⟨s, e⟩ := isA_sound h2 (rep (k + (m + (n - a - k))) wL B) R
      rw [← app_app, app_Wn, ← rep_add, show a + (k + (m + (n - a - k))) = m + n by omega] at e
      have := back_far h3 (m + (n - a - k)) b1 ⟨s, e⟩
      rwa [show m + (n - a - k) + 1 = m + (n - a - k + 1) by omega] at this
    · cases h

/-- A crossing that leaves everything as it was, any number of times. -/
theorem loop_fars {o : KOp} {C : List Bool} (h : crk [o] C 1000 = some (C, 1000, 1)) (m : Nat) : ∀ (x : Nat) {B B' : Tape}, Fars x B B' → Fars x (app C (rep (m + 1000) wL B)) (app C (rep (m + 1000) wL B'))
  | 0, _, _, hB => by cases hB; rfl
  | x + 1, _, _, ⟨B1, b1, b2⟩ => by
    obtain ⟨X, h1, h2⟩ := crk_fars [o] h m (B' := B1) ⟨B1, b1, rfl⟩
    cases h2
    exact ⟨_, h1, loop_fars h m x b2⟩

/-- How the head comes back over a new stock after a packet that crossed another one: over j words, or it turns, crosses the new stock, and meets k words. -/
inductive Back where
  | go (j : Nat)
  | turn (j : Nat) (Y : List Bool) (k : Nat)

def Back.ok (F C : List Bool) : Back → Bool
  | .go j => endC (lrun trans 20000 0 (Wn j) F .D) (tl ++ C)
  | .turn j Y k => isA (lrun trans 20000 0 (Wn j) F .D) (cA ++ Y) && endC (lrun trans 20000 0 (Wr k) Y .C) (tl ++ (C ++ [true]))

/-- The words of the conversion that are not in the stock, the crossings, and the words that are there again. -/
def Back.w : Back → Nat
  | .go j => j
  | .turn j _ k => j + k
def Back.c : Back → Nat
  | .go _ => 0
  | .turn .. => 1

/-- **A packet that crosses a stock turns the digit behind the next string into another stock.** -/
theorem far_turn {S F C : List Bool} {at' : List Nat} {b : Back} (h1 : runF at' S cA .A = some F) (h2 : b.ok F C = true) {m : Nat} {Y Y1 L A B : Tape} (r1 : Resp at' 0 Y Y1) (r2 : ConvT (m + b.w) Y1 L)
    (r3 : Ends L A) (hB : Fars b.c A B) : Far (app S Y) (app C (rep (m + b.c) wL B)) := by
  refine far_mk fun R => ?_
  obtain ⟨n1, s1⟩ := runF_sound _ _ _ _ _ h1 r1 R
  obtain ⟨n2, s2⟩ := conv_ends r2 r3 (app F R)
  cases b with
  | go j =>
    cases hB
    obtain ⟨n3, s3⟩ := endC_sound h2 (rep m wL A) R
    simp only [Back.w] at s2
    rw [app_Wn, ← rep_add, Nat.add_comm j m, ← app_app] at s3
    exact ⟨_, steps_seq trans (steps_seq trans s1 s2) s3⟩
  | turn j Y k =>
    obtain ⟨B1, b1, b2⟩ := hB
    cases b2
    simp only [Back.ok, Bool.and_eq_true] at h2
    obtain ⟨n3, s3⟩ := isA_sound h2.1 (rep (k + m) wL A) R
    simp only [Back.w] at s2
    rw [app_Wn, ← rep_add, show j + (k + m) = m + (j + k) by omega] at s3
    exact back_far h2.2 m b1 ⟨_, steps_seq trans (steps_seq trans s1 s2) s3⟩

/-! ## What is left of a digit in front of the next level -/

/-- What becomes of the string left of the new stock in the end.  All of them end with a string p that hands every packet on.  `calm`: the string behind p makes no stock.  `turn`, `turn2`: it turns the next
digit into a stock, as in `Plan` and `End2`.  `cross`: a packet that crosses the first stock does this before; then the crossings ks lead to p and E.
`loop`: as `cross`, but there is no p: each crossing goes on over the new stock too, and leaves the string C as it was. -/
inductive Close2 where
  | calm (p E : List Bool) (q : List Op)
  | turn (p E : List Bool) (q : List Op) (as : List Nat) (s F : List Bool) (j : Nat) (C : List Bool) (K : Kind)
  | turn2 (p E : List Bool) (P : End2) (K : Kind)
  | cross (S : List Bool) (as : List Nat) (F : List Bool) (b : Back) (C : List Bool) (ks : List KOp) (n c : Nat) (p E : List Bool) (K : Kind)
  | loop (S : List Bool) (as : List Nat) (F : List Bool) (b : Back) (C : List Bool) (o : KOp)

/-- as, b, e: the last window of the conversion.  sp: the crossings until the end. -/
structure Cell where
  as : List Nat
  b : Nat
  e : List Bool
  sp : List Op
  fin : Close2

/-- J crossings need at most J + ex - red crossings of the next digit. -/
def Cell.ex (c : Cell) : Nat := match c.fin with
  | .calm .. => 0
  | .turn _ _ _ _ _ _ _ _ K => K.ex
  | .turn2 _ _ P K => P.ks.length + K.ex
  | .cross _ _ _ b _ _ _ f _ _ K => b.c + f + K.ex
  | .loop _ _ _ b _ _ => b.c
def Cell.red (c : Cell) : Nat := match c.fin with
  | .calm .. => 1000000
  | .turn _ _ q _ _ _ _ _ _ => cost c.sp + cost q + 1
  | .turn2 _ _ P _ => cost c.sp + cost P.prog + 1
  | .cross .. => cost c.sp + 1
  | .loop .. => cost c.sp + 1

/-- The words and packets that the end takes from the next digit. -/
def Close2.nums : Close2 → Nat × Nat
  | .calm _ _ q => (takes q, sends q)
  | .turn _ _ q as _ _ j _ _ => (takes q + as.sum + 2 * j, sends q + as.length)
  | .turn2 _ _ P _ => (takes P.prog + P.as.sum + 2 * (P.j + P.ks.sum), sends P.prog + P.as.length)
  | .cross _ as _ b _ _ _ _ _ _ _ => (as.sum + 2 * b.w, as.length)
  | .loop _ as _ b _ _ => (as.sum + 2 * b.w, as.length)

/-- S: what stands left of the first stock after the crossings `sp`. -/
def Close2.ok (S : List Bool) : Close2 → Bool
  | .calm p E q => S == p ++ E && passX p && (⟨q, .calm⟩ : Plan).ok E
  | .turn p E q as s F j C K => S == p ++ E && passX p && (⟨q, .turn as s F j C⟩ : Plan).ok E && K.ok C && K.fit
  | .turn2 p E P K => S == p ++ E && passX p && P.ok E && K.ok P.C && K.fit
  | .cross S1 as F b C ks n c p E K => S == S1 && runF as S1 cA .A == some F && b.ok F C && crk ks C 1000 == some (p ++ E, n, c) && passX p && K.ok E && K.fit
  | .loop S1 as F b C o => S == S1 && runF as S1 cA .A == some F && b.ok F C && crk [o] C 1000 == some (C, 1000, 1)

/-- l: the two words, the marker, and the inert cells in front of the next digit. -/
def Cell.ok (c : Cell) (l : List Bool) : Bool := runS c.b c.as l Z12 .D == some c.e && (match crs c.sp c.e with | some S => c.fin.ok S | none => false) &&
  decide (c.as.sum + c.b + takes c.sp + c.fin.nums.1 ≤ 1500 ∧ c.as.length + sends c.sp + c.fin.nums.2 ≤ 1500)

/-- A string p that hands packets on, and behind it a tape that answers. -/
theorem fars_long {p E S : List Bool} (h1 : S = p ++ E) (hp : passX p = true) {J z : Nat} {A Y : Tape} (h2 : Fars z A (app S Y)) (h3 : Long (J - z) (app E Y)) : ∃ B, Fars J A B := by
  obtain ⟨Z, h3⟩ := h3
  rw [h1, ← app_app] at h2
  exact fars_less (fars_add h2 (fars_pass hp h3)) (by omega)

/-- **From one digit to the next.**  Two words and the marker are left of a digit; then come some inert cells and the next digit, with k / 2 words.  J packets that cross the new stock get through, if the
next digit lets J + ex - red packets through when it has become a stock itself. -/
theorem Cell.fars {c : Cell} {l : List Bool} (h : c.ok l = true) {M : Mark} (hM : M.ok = true) {W Y : Tape} {k n C J E : Nat} (hY : Own M W k n Y) (hC : Long C W)
    (hH : c.red ≤ J → Hands M W (J + c.ex - c.red) C E) (hk : 20 * J + 20000 ≤ k) (hE : 4 * 2 ^ E + 3 ≤ n + 4000) (hR : 3 * n + k + 12 * (J + c.ex) + 20000 ≤ 12 * C) :
    ∃ A B, Ends (app l Y) A ∧ Fars J A B := by
  simp only [Cell.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  split at h2
  rotate_left
  · cases h2
  rename_i S hS
  obtain ⟨Y1, k1, r1, b1, e1⟩ := own_resp hM (b := c.b) hY hC c.as (by omega) (by omega)
  obtain ⟨Y2, k2, r2, b2, e2⟩ := own_respP hM b1 hC c.sp (by omega) (by omega)
  have f := crs_fars _ hS r2
  suffices H : ∃ B, Fars J (app c.e Y1) B by obtain ⟨B, H⟩ := H; exact ⟨_, B, ends_of h1 r1, H⟩
  cases hf : c.fin with
  | calm p E1 q =>
    simp only [hf, Close2.ok, Close2.nums, Bool.and_eq_true, beq_iff_eq] at h2 h3 h4
    obtain ⟨⟨w1, w2⟩, w3⟩ := h2
    obtain ⟨Y3, k3, r3, b3, e3⟩ := own_respP hM b2 hC q (by omega) (by omega)
    obtain ⟨Y4, r4, -⟩ := own_trips hM b3 hC J (by omega) (by omega)
    obtain ⟨-, w4⟩ := any_calm w3 rfl r3
    obtain ⟨g, -, w5⟩ := w4 r4
    refine fars_long w1 w2 f (trips_less w5 ?_)
    have := Nat.le_mul_of_pos_left J (Nat.pow_pos (n := levs q) (show 0 < 4 by omega))
    simp only; omega
  | turn p E1 q as s F j C1 K =>
    simp only [Cell.ex, Cell.red, hf] at hH hR
    simp only [hf, Close2.ok, Close2.nums, Bool.and_eq_true, beq_iff_eq] at h2 h3 h4
    obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩ := h2
    refine fars_long w1 w2 f ?_
    obtain ⟨Y3, k3, r3, b3, e3⟩ := own_respP hM b2 hC q (by omega) (by omega)
    by_cases hJ : cost c.sp + cost q + 1 ≤ J
    · obtain ⟨Y4, k4, r4, b4, e4⟩ := own_resp hM (b := 0) b3 hC as (by omega) (by omega)
      obtain ⟨m, hm⟩ : ∃ m, (k4 - 4) / 3 = m + j := ⟨(k4 - 4) / 3 - j, by omega⟩
      obtain ⟨L, A, B, c5, w6, w7⟩ := own_stock hM b4 hC (hH hJ) (m + j) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨g, r5, t1⟩ := any_stock' w3 rfl r3 r4 c5 w6
      obtain ⟨Z, t2⟩ := kind_trips w4 w5 (N := J - (cost c.sp + cost q + 1)) (m := m) (by omega) (by rwa [show K.ex + (J - (cost c.sp + cost q + 1)) = J + K.ex - (cost c.sp + cost q + 1) by omega])
      obtain ⟨g2, r6, t3⟩ := r5.trips t2
      have a1 := Nat.pow_pos (n := levs q) (show 0 < 4 by omega)
      have a2 := Nat.le_mul_of_pos_left (J - (cost c.sp + cost q + 1)) a1
      exact trips_less (Trips.add t1 t3) (by simp only [Plan.packets]; omega)
    · obtain ⟨g, -, t⟩ := exec_cost _ _ _ (exec_of w3) r3
      exact trips_less t (by omega)
  | turn2 p E1 P K =>
    simp only [Cell.ex, Cell.red, hf] at hH hR
    simp only [hf, Close2.ok, Close2.nums, Bool.and_eq_true, beq_iff_eq] at h2 h3 h4
    obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩ := h2
    refine fars_long w1 w2 f ?_
    obtain ⟨Y3, k3, r3, b3, e3⟩ := own_respP hM b2 hC P.prog (by omega) (by omega)
    by_cases hJ : cost c.sp + cost P.prog + 1 ≤ J
    · obtain ⟨Y4, k4, r4, b4, e4⟩ := own_resp hM (b := 0) b3 hC P.as (by omega) (by omega)
      obtain ⟨m, hm⟩ : ∃ m, (k4 - 4) / 3 = P.ks.sum + m + P.j := ⟨(k4 - 4) / 3 - P.j - P.ks.sum, by omega⟩
      obtain ⟨L, A, B, c5, w6, w7⟩ := own_stock hM b4 hC (hH hJ) (P.ks.sum + m + P.j) (by omega) (by omega) (by omega) (by omega)
      rw [show J + (P.ks.length + K.ex) - (cost c.sp + cost P.prog + 1) = P.ks.length + (K.ex + (J - (cost c.sp + cost P.prog + 1))) by omega] at w7
      obtain ⟨B1, w8, w9⟩ := Fars.split w7
      obtain ⟨g, r5, t1⟩ := any_stock2' w3 r3 r4 c5 w6 w8
      obtain ⟨Z, t2⟩ := kind_trips w4 w5 (N := J - (cost c.sp + cost P.prog + 1)) (m := m + P.ks.length) (by omega) w9
      obtain ⟨g2, r6, t3⟩ := r5.trips t2
      have a1 := Nat.pow_pos (n := levs P.prog) (show 0 < 4 by omega)
      have a2 := Nat.le_mul_of_pos_left (J - (cost c.sp + cost P.prog + 1)) a1
      exact trips_less (Trips.add t1 t3) (by omega)
    · have w3' := w3
      simp only [End2.ok, Bool.and_eq_true, beq_iff_eq] at w3'
      obtain ⟨g, -, t⟩ := exec_cost _ _ _ w3'.1.1.1 r3
      exact trips_less t (by omega)
  | cross S1 as F b C1 ks n1 c1 p E1 K =>
    simp only [Cell.ex, Cell.red, hf] at hH hR
    simp only [hf, Close2.ok, Close2.nums, Bool.and_eq_true, beq_iff_eq] at h2 h3 h4
    obtain ⟨⟨⟨⟨⟨⟨rfl, w1⟩, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩ := h2
    by_cases hJ : cost c.sp + 1 ≤ J
    · obtain ⟨Y3, k3, r3, b3, e3⟩ := own_resp hM (b := 0) b2 hC as (by omega) (by omega)
      obtain ⟨m, hm⟩ : ∃ m, (k3 - 4) / 3 = 1000 + m + b.w := ⟨(k3 - 4) / 3 - b.w - 1000, by omega⟩
      obtain ⟨L, A, B, c5, w7, w8⟩ := own_stock hM b3 hC (hH hJ) (1000 + m + b.w) (by omega) (by omega) (by omega) (by omega)
      rw [show J + (b.c + c1 + K.ex) - (cost c.sp + 1) = b.c + (c1 + (K.ex + (J - (cost c.sp + 1)))) by omega] at w8
      obtain ⟨B1, u1, w8⟩ := Fars.split w8
      obtain ⟨B2, u2, w8⟩ := Fars.split w8
      have t1 := far_turn w1 w2 r3 c5 w7 u1
      have t2 := crk_fars ks w3 (m + b.c) u2
      rw [show 1000 + m + b.c = m + b.c + 1000 by omega] at t1
      have t3 := kind_trips w5 w6 (N := J - (cost c.sp + 1)) (m := m + b.c + n1) (by omega) w8
      have t4 : Fars (cost c.sp + (1 + ks.length)) (app c.e Y1) _ := fars_add f (fars_add ⟨_, t1, rfl⟩ t2)
      exact fars_long rfl w4 t4 (t3.less (by omega))
    · exact fars_less f (by omega)
  | loop S1 as F b C1 o =>
    simp only [Cell.ex, Cell.red, hf] at hH hR
    simp only [hf, Close2.ok, Close2.nums, Bool.and_eq_true, beq_iff_eq] at h2 h3 h4
    obtain ⟨⟨⟨rfl, w1⟩, w2⟩, w3⟩ := h2
    by_cases hJ : cost c.sp + 1 ≤ J
    · obtain ⟨Y3, k3, r3, b3, e3⟩ := own_resp hM (b := 0) b2 hC as (by omega) (by omega)
      obtain ⟨m, hm⟩ : ∃ m, (k3 - 4) / 3 = 1000 + m + b.w := ⟨(k3 - 4) / 3 - b.w - 1000, by omega⟩
      obtain ⟨L, A, B, c5, w7, w8⟩ := own_stock hM b3 hC (hH hJ) (1000 + m + b.w) (by omega) (by omega) (by omega) (by omega)
      rw [show J + b.c - (cost c.sp + 1) = b.c + (J - (cost c.sp + 1)) by omega] at w8
      obtain ⟨B1, u1, w8⟩ := Fars.split w8
      have t1 := far_turn w1 w2 r3 c5 w7 u1
      rw [show 1000 + m + b.c = m + b.c + 1000 by omega] at t1
      have t4 : Fars (cost c.sp + (1 + (J - (cost c.sp + 1)))) (app c.e Y1) _ := fars_add f (fars_add ⟨_, t1, rfl⟩ (loop_fars w3 (m + b.c) _ w8))
      exact fars_less t4 (by omega)
    · exact fars_less f (by omega)

/-! ## The levels -/

/-- An inert string hands every packet on and stays the same. -/
def Inert (I : List Bool) : Prop := ∀ {t : Nat} {X X' : Tape}, Trips t X X' → Trips t (app I X) (app I X')

theorem inert_app {I J : List Bool} (h1 : Inert I) (h2 : Inert J) : Inert (I ++ J) := fun h => by rw [← app_app, ← app_app]; exact h1 (h2 h)

theorem inert_front {q : List Op} {s s' : List Bool} (h : exec q s = some s') : Inert (front q) := fun ht => front_trips q h ht

theorem inert_lfront : ∀ (l : List LOp) {S S' : List Bool} {n n' v c : Nat}, lprog l S n = some (S', n', v, c) → Inert (lfront l)
  | [], _, _, _, _, _, _, _ => fun h => h
  | .run p a D b :: l, S, S', n, n', v, c, h => by
    unfold lprog at h
    split at h
    · rename_i hc
      obtain ⟨⟨x1, x2, x3, x4⟩, hx, -⟩ := Option.map_eq_some_iff.mp h
      exact inert_app (inert_front hc.2.2) (inert_lfront l hx)
    · cases h
  | .far a Y ks D :: l, S, S', n, n', v, c, h => by
    unfold lprog at h
    obtain ⟨S0, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨⟨x1, x2, x3, x4⟩, hx, -⟩ := Option.map_eq_some_iff.mp h
      exact inert_lfront l hx
    · cases h

/-- The way from a string to its first level.  `dig`: the string stands in front of a digit and gets the level before it needs that digit.  `turn`: it turns the digit into a stock before, and the program l
follows.  `stock`: it stands in front of a stock.  n: the words that are left of 1000. -/
inductive Path where
  | dig (q : List Op)
  | turn (q : List Op) (as : List Nat) (s F : List Bool) (j : Nat) (C : List Bool) (l : List LOp) (n : Nat)
  | stock (l : List LOp) (n : Nat)

/-- The packets on the way, and the inert strings that it leaves. -/
def Path.c : Path → Nat
  | .dig q => cost q
  | .turn q _ _ _ _ _ l _ => cost q + 1 + lcost l
  | .stock l _ => lcost l
def Path.I : Path → List Bool
  | .dig q => front q
  | .turn q _ _ _ _ _ l _ => front q ++ lfront l
  | .stock l _ => lfront l

/-- What the tape behind a level looks like when the level is new: the string S in front of a digit or (b) of a stock. -/
structure Key where
  M : Mark
  b : Bool
  S : List Bool
  w : Nat
  deriving DecidableEq

/-- S1: the string after the way. -/
def Path.ok (S S1 : List Bool) (b b1 : Bool) : Path → Bool
  | .dig q => !b && !b1 && exec q S == some S1 && levs q == 0 && decide (takes q ≤ 1000 ∧ sends q ≤ 500)
  | .turn q as s F j C l n => !b && b1 && (⟨q, .turn as s F j C⟩ : Plan).ok S && levs q == 0 && lprog l C 1000 == some (S1, n, 0, lfars l) &&
      decide (takes q + as.sum ≤ 1000 ∧ sends q + as.length ≤ 500 ∧ j ≤ 60 ∧ lfars l ≤ 3 ∧ 1000 ≤ n + 36)
  | .stock l n => b && b1 && lprog l S 1000 == some (S1, n, 0, lfars l) && decide (lfars l ≤ 3 ∧ 1000 ≤ n + 36)

/-- K: the level that stands left of S.  A, l: S makes a stock with slow rounds (A), or has one (l).  k, K1: the next level.  c0 to c3: what is left of the digit K.M, for the digits 0 to 3. -/
structure Node where
  K : Key
  A : SlowC
  l : List LOp
  way : Path
  k : Nat
  K1 : Key
  c0 : Cell
  c1 : Cell
  c2 : Cell
  c3 : Cell

/-- The weight K.w falls from level to level by 18 more than the crossings get fewer. -/
def Cell.fit (c : Cell) (w w1 : Nat) : Bool := decide (c.ex + w1 + 18 ≤ c.red + w ∧ c.ex ≤ 1000)

def Node.ok (N : Node) : Bool :=
  N.K.M.three && N.K1.M.ok && decide (120 ≤ N.K.w ∧ N.way.c ≤ 1000 ∧ 1 ≤ N.k ∧ N.k ≤ 1000) && (if N.K.b then slowP N.l N.K.S && decide (lfars N.l ≤ 50) else N.A.ok && N.A.S == N.K.S) &&
  N.way.ok N.K.S (U N.k ++ (N.K1.M.m0 ++ N.K1.S)) N.K.b N.K1.b &&
  (N.c0.fit N.K.w N.K1.w && N.c1.fit N.K.w N.K1.w && N.c2.fit N.K.w N.K1.w && N.c3.fit N.K.w N.K1.w) &&
  (N.c0.ok (U 2 ++ (N.K.M.m0 ++ N.way.I)) && N.c1.ok (U 2 ++ (N.K.M.m1 ++ N.way.I)) && N.c2.ok (U 2 ++ (N.K.M.m2 ++ N.way.I)) && N.c3.ok (U 2 ++ (N.K.M.m3 ++ N.way.I)))

def Node.plan (N : Node) : Bool := if N.K.b then slowP N.l N.K.S && decide (lfars N.l ≤ 50) else N.A.ok && N.A.S == N.K.S
def Node.walk (N : Node) : Bool := N.way.ok N.K.S (U N.k ++ (N.K1.M.m0 ++ N.K1.S)) N.K.b N.K1.b
/-- The numbers of a level, and what its way leaves. -/
def Node.small (N : Node) (I : List Bool) : Bool := N.K.M.three && N.K1.M.ok && decide (120 ≤ N.K.w ∧ N.way.c ≤ 1000 ∧ 1 ≤ N.k ∧ N.k ≤ 1000) &&
  (N.c0.fit N.K.w N.K1.w && N.c1.fit N.K.w N.K1.w && N.c2.fit N.K.w N.K1.w && N.c3.fit N.K.w N.K1.w) && N.way.I == I

/-- The check of a level in parts, so that Lean needs less memory and checks equal cells once. -/
theorem Node.of {N : Node} {I : List Bool} (h : N.small I = true) (h1 : N.plan = true) (h2 : N.walk = true) (k0 : N.c0.ok (U 2 ++ (N.K.M.m0 ++ I)) = true) (k1 : N.c1.ok (U 2 ++ (N.K.M.m1 ++ I)) = true)
    (k2 : N.c2.ok (U 2 ++ (N.K.M.m2 ++ I)) = true) (k3 : N.c3.ok (U 2 ++ (N.K.M.m3 ++ I)) = true) : N.ok = true := by
  simp only [Node.small, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, ⟨⟨a4, a5⟩, a6⟩, a7⟩, rfl⟩ := h
  unfold Node.plan at h1; unfold Node.walk at h2
  unfold Node.ok; rw [a1, a2, a3, h1, h2, a4, a5, a6, a7, k0, k1, k2, k3]; rfl

/-- The tape W is the string S in front of a digit or a stock that is long enough for w more crossings, and for 4^r / 256 packets. -/
def Stands (b : Bool) (S : List Bool) (W : Tape) (r w C : Nat) : Prop := match b with
  | false => ∃ M0 W0 Y k n J E, W = app S Y ∧ M0.ok = true ∧ Own M0 W0 k n Y ∧ Long C W0 ∧ Hands M0 W0 J C E ∧ 6 * cross r + w ≤ 6 * J ∧ 21 * r + 16000 + 200 * w + 16 * 2 ^ E ≤ k ∧
      3 * n + k + 6000 + 12 * J + 200 * w ≤ 12 * C
  | true => ∃ m R B B', W = app S (rep m wL B) ∧ Fars R B B' ∧ 6 * cross r + w ≤ 6 * R ∧ 7 * r + 2036 + 2 * w ≤ m

theorem Stands.long {N : Node} (h : N.ok = true) {W : Tape} {r w C : Nat} (hW : Stands N.K.b N.K.S W r w C) (hr : 256 * C + 1 ≤ 4 ^ r) : Long C W := by
  simp only [Node.ok, Bool.and_eq_true] at h
  have h1 := h.1.1.1.2
  cases hb : N.K.b with
  | false =>
    rw [hb] at hW h1
    obtain ⟨M0, W0, Y, k, n, J, E, rfl, a1, a2, a3, a4, a5, a6, a7⟩ := hW
    simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at h1
    rw [← h1.2]
    exact slow_answers h1.1 a1 a2 a3 a4 (by omega) (by omega) (by omega) (by omega) hr
  | true =>
    rw [hb] at hW h1
    obtain ⟨m, R, B, B', rfl, a1, a2, a3⟩ := hW
    simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    unfold cross at a2
    obtain ⟨B1, a1⟩ := fars_less a1 (j := lfars N.l + (5 * (r / 4) + 5)) (by omega)
    exact stock_answers h1.1 a1 (by omega) hr

/-- The first level behind the tape W. -/
theorem Stands.next {N : Node} (h : N.ok = true) {W : Tape} {r w C : Nat} (hW : Stands N.K.b N.K.S W r (w + 18) C) :
    ∃ W1, Trips N.way.c W (app N.way.I (rep N.k uL (app N.K1.M.m0 W1))) ∧ Inert N.way.I ∧ Stands N.K1.b N.K1.S W1 r w C := by
  simp only [Node.ok, Bool.and_eq_true] at h
  have h1 := h.1.1.2
  have cut : ∀ T : Tape, app (U N.k ++ (N.K1.M.m0 ++ N.K1.S)) T = rep N.k uL (app N.K1.M.m0 (app N.K1.S T)) := fun T => by rw [← app_app, ← app_app, app_U]
  generalize N.way = y at *
  cases y with
  | dig q =>
    simp only [Path.ok, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5, b6⟩ := h1
    rw [b1] at hW; rw [b2]
    obtain ⟨M0, W0, Y, k, n, J, E, rfl, a1, a2, a3, a4, a5, a6, a7⟩ := hW
    obtain ⟨Y1, k1, r1, c1, e1⟩ := own_respP a1 a2 a3 q (by omega) (by omega)
    have t := exec_flat _ _ _ b3 b4 r1
    rw [cut] at t
    exact ⟨_, t, inert_front b3, M0, W0, Y1, k1, _, J, E, rfl, a1, c1, a3, a4, by omega, by omega, by omega⟩
  | turn q as s F j C1 l n1 =>
    simp only [Path.ok, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6, b7, b8, b9, b10⟩ := h1
    rw [b1] at hW; rw [b2]
    obtain ⟨M0, W0, Y, k, n, J, E, rfl, a1, a2, a3, a4, a5, a6, a7⟩ := hW
    obtain ⟨Y1, k1, r1, c1, e1⟩ := own_respP a1 a2 a3 q (by omega) (by omega)
    obtain ⟨Y2, k2, r2, c2, e2⟩ := own_resp a1 (b := 0) c1 a3 as (by omega) (by omega)
    obtain ⟨m, hm⟩ : ∃ m, (k2 - 4) / 3 = m + 1000 + j := ⟨(k2 - 4) / 3 - j - 1000, by omega⟩
    obtain ⟨L, A, B, c5, w6, w7⟩ := own_stock a1 c2 a3 a4 (m + 1000 + j) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨R, rfl⟩ : ∃ R, J = lfars l + R := ⟨J - lfars l, by omega⟩
    obtain ⟨B1, w7, w8⟩ := Fars.split w7
    have t1 := flat_stock' b3 b4 r1 r2 c5 w6
    have t2 := lprog_flat l b5 m w7
    rw [cut] at t2
    have i1 : Inert (front q) := inert_front (exec_of b3)
    have t3 := Trips.add t1 (i1 t2)
    rw [app_app] at t3
    exact ⟨_, t3, inert_app i1 (inert_lfront l b5), m + n1, R, B1, B, rfl, w8, by omega, by omega⟩
  | stock l n1 =>
    simp only [Path.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨b1, b2⟩, b5⟩, b6, b7⟩ := h1
    rw [b1] at hW; rw [b2]
    obtain ⟨m, R, B, B', rfl, a1, a2, a3⟩ := hW
    obtain ⟨R1, rfl⟩ : ∃ R1, R = lfars l + R1 := ⟨R - lfars l, by omega⟩
    obtain ⟨B1, w7, w8⟩ := Fars.split a1
    obtain ⟨m1, rfl⟩ : ∃ m1, m = m1 + 1000 := ⟨m - 1000, by omega⟩
    have t2 := lprog_flat l b5 m1 w7
    rw [cut] at t2
    exact ⟨_, t2, inert_lfront l b5, m1 + n1, R1, B1, B', rfl, w8, by omega, by omega⟩

/-- A new digit of one word or more takes any number of packets. -/
theorem new_trips {M : Mark} (hM : M.ok = true) {W : Tape} {u C : Nat} (hu : 1 ≤ u) (hC : Long C W) (t : Nat) (ht : t ≤ 4 * C + 3) :
    ∃ Y, Trips t (rep u uL (app M.m0 W)) Y ∧ Own M W (2 * u + t) t Y := by
  have h0 := Own.new (M := M) (W := W) u
  by_cases h2 : 2 ≤ u
  · obtain ⟨Y, h1, h3⟩ := own_trips hM h0 hC t (by omega) (by omega)
    exact ⟨Y, h1, by rwa [Nat.zero_add] at h3⟩
  · obtain rfl : u = 1 := by omega
    cases t with
    | zero => exact ⟨_, rfl, h0⟩
    | succ t =>
      have hM' := hM
      simp only [Mark.ok, Bool.and_eq_true] at hM'
      have v := turn_V hM'.1.1.1 0 W
      have h1 : Own M W 3 1 (rep (0 + 1) uL (app M.m1 W)) := ⟨1, 1, W, 0, rfl, by omega, by omega, rfl, rfl⟩
      obtain ⟨Y, h3, h4⟩ := own_trips hM h1 hC t (by omega) (by omega)
      exact ⟨Y, ⟨_, ⟨_, rfl, v⟩, h3⟩, by rwa [show 2 * 1 + (t + 1) = 3 + t by omega, Nat.add_comm t 1]⟩

/-- The list G has the next level of each of its levels. -/
def Closed (G : List Node) : Prop := ∀ N ∈ G, N.ok = true ∧ ∃ N1 ∈ G, N1.K = N.K1

theorem two_pow_big : ∀ x : Nat, 20 * (6 * x + 6) + 40000 ≤ 2 ^ (19 + x)
  | 0 => by decide
  | x + 1 => by have := two_pow_big x; rw [← Nat.add_assoc, Nat.pow_succ]; omega

/-- **From level to level.**  The digit in front of W has become a stock, two or three words are left of it.  J packets that cross the stock get through, if J and the weight of the level are at most 6 E, if 2^E
packets or more have come to W, and if W is long enough. -/
theorem hands_levels {G : List Node} (hG : Closed G) {r C : Nat} (hr : 256 * C + 1 ≤ 4 ^ r) : ∀ (w : Nat) (N : Node), N ∈ G → ∀ {W : Tape} {J E : Nat}, J + N.K.w ≤ w → w ≤ 6 * E →
    Stands N.K.b N.K.S W r w C → Hands N.K.M W J C E := by
  intro w
  induction w using Nat.strongRecOn with
  | _ w ih =>
    intro N hN W J E h1 h2 hW
    obtain ⟨hk, N1, hN1, hK⟩ := hG N hN
    have hL := hW.long hk hr
    have hk' := hk
    simp only [Node.ok, Bool.and_eq_true, decide_eq_true_eq] at hk'
    obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3, g4, g5, g6⟩, -⟩, -⟩, f0⟩, k0⟩ := hk'
    refine hands_of g1 hL fun i X t hi a1 a2 a3 => ?_
    obtain ⟨w0, rfl⟩ : ∃ w0, w = w0 + 18 := ⟨w - 18, by omega⟩
    obtain ⟨W1, b1, b2, b3⟩ := hW.next hk
    rw [← hK] at b3
    have hL1 := b3.long (hG N1 hN1).1 hr
    obtain ⟨x, rfl⟩ : ∃ x, E = 19 + x + 1 := ⟨E - 20, by omega⟩
    have p := two_pow_big x
    rw [Nat.pow_succ] at a1
    obtain ⟨n, rfl⟩ : ∃ n, t = N.way.c + n := ⟨t - N.way.c, by omega⟩
    obtain ⟨Y, c1, c2⟩ := new_trips g2 (W := W1) g5 hL1 n (by omega)
    obtain rfl := Trips_det a3 (Trips.add b1 (b2 c1))
    have key : ∀ (c : Cell) (m : List Bool), c.ok (U 2 ++ (m ++ N.way.I)) = true → c.fit N.K.w N.K1.w = true → ∃ A B, Ends (app (U 2 ++ m) (app N.way.I Y)) A ∧ Fars J A B := by
      intro c m d1 d2
      simp only [Cell.fit, decide_eq_true_eq] at d2
      have d3 := Cell.fars d1 g2 c2 hL1 (J := J) (E := 19 + x + 1 - 3) (fun d => by
        rw [← hK]
        exact ih w0 (by omega) N1 hN1 (by rw [hK]; omega) (by omega) b3) (by omega) (by
          have : 2 ^ (19 + x) = 4 * 2 ^ (19 + x + 1 - 3) := by
            obtain ⟨y, hy⟩ : ∃ y, 19 + x = y + 2 := ⟨17 + x, by omega⟩
            rw [hy, show y + 2 + 1 - 3 = y by omega, Nat.pow_add]; omega
          omega) (by omega)
      rwa [← List.append_assoc, ← app_app] at d3
    match i, hi with
    | 0, _ => exact key N.c0 _ k0.1.1.1 f0.1.1.1
    | 1, _ => exact key N.c1 _ k0.1.1.2 f0.1.1.2
    | 2, _ => exact key N.c2 _ k0.1.2 f0.1.2
    | 3, _ => exact key N.c3 _ k0.2 f0.2

end H60438

#print axioms H60438.hands_levels
