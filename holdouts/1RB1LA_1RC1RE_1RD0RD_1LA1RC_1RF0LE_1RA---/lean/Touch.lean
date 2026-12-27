import Shield

/-!
# Whatever stands right of a stock, only ordinary packets get through it: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  The head is right of a stock w^n, with ANY tape there and in any state.  Each time it steps on the stock (a touch) the machine halts, or the head goes back, and then the stock has lost
at most 13 words and the tape left of it has got at most two packets, both ordinary (`Far`).

* `touch_ok`: the check, for all 2^11 windows of 11 cells right of the stock and the 2 states in which the head can come.
* `touch_rule`: the statement above, for every length n and every tape left of the stock that answers packets.
* `reach`: until the first touch nothing of the stock or left of it changes.
* `Held`, `Visits`, `held_for`: k touches take at most 13 k words and send at most 2 k packets.
* `counter_holds`: with a counter behind the stock, the tape T behind the counter does not change before the counter is full.
* `second_holds`: the second new stock of the real run: more than 5 * 10^20 touches are needed before the first new stock can change, whatever happens on the right.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! ## One touch -/

/-- The cells of `wL` after the first. -/
def wT : List Bool := wL.tail

/-- The head comes back over the stock with Y right of it.  Within 5 words it halts, or leaves the window to the right, or crosses the stock again, fewer than n times. -/
def back : Nat → List Bool → Bool
  | 0, _ => false
  | n + 1, Y => match lrun trans 20000 0 (Wr 5) Y .C with
    | some .halt => true
    | some (.exR _ l _) => l == l.dropLast ++ [true]
    | some (.exL _ r .A) => match splitPre (true :: cA) r with
      | some Y' => back n Y'
      | none => false
    | _ => false

/-- The head stands on the first cell of r, or right of r if it is empty, with the cells l of the stock left of it.  When it leaves r to the right, the next cell is looked at, for both of its values,
and n times at most. -/
def touch : Nat → List Bool → List Bool → St → Bool
  | n, l, r, q => match lrun trans 20000 0 l r q with
    | some .halt => true
    | some (.exR _ l' q') => match n with
      | 0 => true
      | n + 1 => touch n l' [false] q' && touch n l' [true] q'
    | some (.exL _ r' .A) => match splitPre cA r' with
      | some Y => back 2 Y
      | none => false
    | _ => false

/-- All right sides, 11 cells wide.  A packet that crosses needs these 11 cells, so a crossing is one touch and not one touch for each word. -/
theorem touch_ok : touch 11 (wT ++ Wn 4) [true] .A = true ∧ touch 11 (wT ++ Wn 4) [true] .E = true := by decide +kernel

theorem halts_later {s : Nat} {c d : Config} (h : steps s c = some d) (hd : Halts trans d) : Halts trans c := by
  obtain ⟨n, e, h1, h2⟩ := hd
  exact ⟨s + n, e, steps_seq trans h h1, h2⟩

theorem halts_of_steps_none : ∀ (t : Nat) (c : Config), steps t c = none → Halts trans c
  | 0, c, h => by cases h
  | t + 1, c, h => by
    cases e : TM.step trans c with
    | none => exact ⟨0, c, rfl, e⟩
    | some d =>
      exact halts_later (s := 1) (steps_succ_of_step trans 0 e) (halts_of_steps_none t d ((steps_succ_of_step trans t e).symm.trans h))

theorem lcfg_wL (n : Nat) (B R : Tape) (q : St) : lcfg (rep (n + 1) wL B) R q = ⟨app wT (rep n wL B), cons true R, q⟩ := rfl

theorem touch_start (n : Nat) (B R : Tape) (q : St) :
    lcfg (rep (n + 5) wL B) R q = ⟨app (wT ++ Wn 4) (rep n wL B), app [true] R, q⟩ := by
  rw [lcfg_wL (n + 4), ← app_app, app_Wn, ← rep_add, Nat.add_comm 4 n]; rfl

/-- I i B says that the tape B left of the stock has got i packets.  Up to K packets are answered. -/
def Answers (I : Nat → Tape → Prop) (K : Nat) : Prop := ∀ i B, i < K → I i B → ∃ B', Far B B' ∧ I (i + 1) B'

theorem back_sound {I : Nat → Tape → Prop} {K : Nat} (hI : Answers I K) : ∀ (c : Nat) {Y : List Bool}, back c Y = true → ∀ (n i : Nat) {B' : Tape}, I i B' → i + c ≤ K + 1 → ∀ (R : Tape),
    Halts trans ⟨rep (n + 5 * c) wr (app tl B'), app Y R, .C⟩ ∨
      ∃ s S q' m i' B2, steps s ⟨rep (n + 5 * c) wr (app tl B'), app Y R, .C⟩ = some ⟨app S (rep m wL B2), R, q'⟩ ∧ I i' B2 ∧ n + 1 + (c - 1) ≤ m ∧ i' + 1 ≤ i + c
  | 0, _, h, _, _, _, _, _, _ => by cases h
  | c + 1, Y, h, n, i, B', hB, hi, R => by
    unfold back at h
    have e1 : rep (n + 5 * (c + 1)) wr (app tl B') = app (Wr 5) (rep (n + 5 * c) wr (app tl B')) := by rw [app_Wr, ← rep_add]; congr 1; omega
    rw [e1]
    split at h
    · rename_i h2; exact .inl (lrun_sound trans 20000 0 _ _ _ _ h2 _ _)
    · rename_i m l q' h2
      have s4 := lrun_sound trans 20000 0 _ _ _ _ h2 (rep (n + 5 * c) wr (app tl B')) R
      rw [eq_of_beq h, ← app_app, show app [true] (rep (n + 5 * c) wr (app tl B')) = rep (n + 5 * c + 1) wL B' from wr_wL _ B'] at s4
      exact .inr ⟨_, l.dropLast, q', _, i, B', s4, hB, by omega, by omega⟩
    · rename_i m r h2
      split at h
      · rename_i Y' hY
        have hc : c ≠ 0 := by rintro rfl; cases h
        obtain ⟨B2, b1, b2⟩ := hI i B' (by omega) hB
        have s1 := lrun_sound trans 20000 0 _ _ _ _ h2 (rep (n + 5 * c) wr (app tl B')) R
        rw [splitPre_sound _ _ _ hY, ← app_app] at s1
        obtain ⟨n2, s2⟩ := cA_lcfg (b1 (n + 1 + 5 * c) (app Y' R)) (by simp)
        have e4 : TM.step trans (lcfg (rep (n + 1 + 5 * c) wL B') (app cA (app Y' R)) .A) =
            some (lcfg (rep (n + 5 * c) wr (app tl B')) (app (true :: cA) (app Y' R)) .A) := by
          rw [show n + 1 + 5 * c = n + 5 * c + 1 by omega, ← wr_wL]; rfl
        have s3 : ∃ s, steps s (lcfg (rep (n + 5 * c) wr (app tl B')) (app (true :: cA) (app Y' R)) .A) = some ⟨rep (n + 1 + 5 * c) wr (app tl B2), app Y' R, .C⟩ := by
          match n2, s2 with
          | 0, h => simp [steps, TM.steps, lcfg] at h
          | s + 1, h => exact ⟨s, (steps_succ_of_step trans s e4).symm.trans h⟩
        obtain ⟨n3, s3⟩ := s3
        rcases back_sound hI c h (n + 1) (i + 1) b2 (by omega) R with g | ⟨s, S, q', m', i', B3, g1, g2, g3, g4⟩
        · exact .inl (halts_later (steps_seq trans s1 s3) g)
        · exact .inr ⟨_, S, q', m', i', B3, steps_seq trans (steps_seq trans s1 s3) g1, g2, by omega, by omega⟩
      · cases h
    · cases h

theorem touch_sound {I : Nat → Tape → Prop} {K : Nat} (hI : Answers I K) (n i : Nat) {B : Tape} (hB : I i B) (hi : i + 2 ≤ K) : ∀ (c : Nat) {l r : List Bool} {q : St},
    touch c l r q = true → ∀ (R : Tape), Halts trans ⟨app l (rep (n + 10) wL B), app r R, q⟩ ∨
    ∃ s S R' q' m i' B', steps s ⟨app l (rep (n + 10) wL B), app r R, q⟩ = some ⟨app S (rep m wL B'), R', q'⟩ ∧ I i' B' ∧ n + 2 ≤ m ∧ i' ≤ i + 2 := by
  intro c
  induction c with
  | zero | succ c ih =>
    intro l r q ht R
    unfold touch at ht
    split at ht
    · rename_i h; exact .inl (lrun_sound trans 20000 0 _ _ _ _ h _ _)
    · rename_i s l' q' h
      have s1 := lrun_sound trans 20000 0 _ _ _ _ h (rep (n + 10) wL B) R
      first
      | exact .inr ⟨_, l', R, q', _, i, B, s1, hB, by omega, by omega⟩
      | simp only [Bool.and_eq_true] at ht
        have e : R = app [R 0] (tail R) := by funext i; cases i <;> rfl
        have hb : touch c l' [R 0] q' = true := by cases R 0 <;> first | exact ht.1 | exact ht.2
        have g := ih hb (tail R)
        rw [← e] at g
        rcases g with g | ⟨s, S, R', q', m, i', B', g, g2⟩
        · exact .inl (halts_later s1 g)
        · exact .inr ⟨_, S, R', q', m, i', B', steps_seq trans s1 g, g2⟩
    · rename_i s r' h
      split at ht
      · rename_i Y hY
        obtain ⟨B', b1, b2⟩ := hI i B (by omega) hB
        have s1 := lrun_sound trans 20000 0 _ _ _ _ h (rep (n + 10) wL B) R
        rw [splitPre_sound _ _ _ hY, ← app_app] at s1
        obtain ⟨n2, s2⟩ := cA_lcfg (b1 (n + 10) (app Y R)) (by simp)
        rcases back_sound hI 2 ht n (i + 1) b2 (by omega) R with g | ⟨m, S, q', m', i', B2, g, g2, g3, g4⟩
        · exact .inl (halts_later (steps_seq trans s1 s2) g)
        · exact .inr ⟨_, S, R, q', m', i', B2, steps_seq trans (steps_seq trans s1 s2) g, g2, by omega, by omega⟩
      · cases ht
    · cases ht

/-- **One touch**, for every tape R on the right.  The machine halts, or the head goes back.  Then the stock has lost at most 13 words, and the tape left of it has got ordinary packets
only, at most two. -/
theorem touch_rule {I : Nat → Tape → Prop} {K : Nat} (hI : Answers I K) {q : St} (hq : q = .A ∨ q = .E) (n i : Nat) {B : Tape} (hB : I i B) (hi : i + 2 ≤ K) (R : Tape) :
    Halts trans (lcfg (rep (n + 15) wL B) R q) ∨
    ∃ s S R' q' m i' B', steps s (lcfg (rep (n + 15) wL B) R q) = some ⟨app S (rep m wL B'), R', q'⟩ ∧ I i' B' ∧ n + 2 ≤ m ∧ i' ≤ i + 2 := by
  have h : touch 11 (wT ++ Wn 4) [true] q = true := by rcases hq with rfl | rfl <;> first | exact touch_ok.1 | exact touch_ok.2
  rw [touch_start (n + 10)]
  exact touch_sound hI n i hB hi 11 h R

/-! ## Between the touches -/

/-- **Until the first touch** the tape X left of the piece S stays as it is.  The head comes to X in state A or E only. -/
theorem reach (X : Tape) : ∀ (t : Nat) (S : List Bool) (R : Tape) (q : St),
    steps t ⟨app S X, R, q⟩ = none ∨ (∃ S' R' q', steps t ⟨app S X, R, q⟩ = some ⟨app S' X, R', q'⟩) ∨
    ∃ m R' q', m ≤ t ∧ (q' = .A ∨ q' = .E) ∧ steps m ⟨app S X, R, q⟩ = some (lcfg X R' q')
  | 0, S, R, q => .inr (.inl ⟨S, R, q, rfl⟩)
  | t + 1, S, R, q => by
    cases hd : trans q (R 0) with
    | none => exact .inl (by simp only [TM.steps, TM.step, hd])
    | some x =>
      obtain ⟨w, dir, s⟩ := x
      cases dir with
      | R =>
        have e : TM.step trans ⟨app S X, R, q⟩ = some ⟨app (w :: S) X, tail R, s⟩ := by simp only [TM.step, hd]; rfl
        rw [show ∀ c, steps (t + 1) c = TM.steps trans (t + 1) c from fun _ => rfl, steps_succ_of_step trans t e]
        rcases reach X t (w :: S) (tail R) s with h | h | ⟨m, R', q', h1, h2, h3⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨m + 1, R', q', by omega, h2, (steps_succ_of_step trans m e).trans h3⟩)
      | L =>
        have hs : s = .A ∨ s = .E := by
          revert hd; cases q <;> cases R 0 <;> simp [trans] <;> rintro - rfl <;> simp
        match S with
        | [] => exact .inr (.inr ⟨1, cons w (tail R), s, by omega, hs, by simp only [TM.steps, TM.step, hd]; rfl⟩)
        | b :: S =>
          have e : TM.step trans ⟨app (b :: S) X, R, q⟩ = some ⟨app S X, cons b (cons w (tail R)), s⟩ := by simp only [TM.step, hd]; rfl
          rw [show ∀ c, steps (t + 1) c = TM.steps trans (t + 1) c from fun _ => rfl, steps_succ_of_step trans t e]
          rcases reach X t S (cons b (cons w (tail R))) s with h | h | ⟨m, R', q', h1, h2, h3⟩
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr ⟨m + 1, R', q', by omega, h2, (steps_succ_of_step trans m e).trans h3⟩)

/-! ## Many touches -/

/-- After k touches: any piece S, a stock of n words, a tape B that has got i packets.  At least N words are there if 13 more are counted for each touch, and i ≤ 2 k. -/
def Held (I : Nat → Tape → Prop) (N k : Nat) (x : Config) : Prop :=
  ∃ S R q n i B, x = ⟨app S (rep n wL B), R, q⟩ ∧ I i B ∧ N ≤ n + 13 * k ∧ i ≤ 2 * k

/-- k touches lead from x to y: each time the head steps on the first cell of the stock. -/
inductive Visits (I : Nat → Tape → Prop) : Nat → Config → Config → Prop
  | rest (x : Config) : Visits I 0 x x
  | touch {k : Nat} {x y z : Config} {s s' n i : Nat} {B R : Tape} {q : St} : I i B → steps s x = some (lcfg (rep n wL B) R q) →
      steps s' (lcfg (rep n wL B) R q) = some y → Visits I k y z → Visits I (k + 1) x z

/-- **What a stock holds.**  The stock has at least N words, and the tape left of it answers K packets.  From any tape S on the right, head anywhere there, one of three:
the machine halts; or there are fewer than k touches, and at arbitrarily late times the tape has the same form; or k touches happen and the form is still there.  Here k is any number with
13 k + 2 ≤ N and 2 k ≤ K. -/
theorem held_for {I : Nat → Tape → Prop} {K N : Nat} (hI : Answers I K) :
    ∀ (k j : Nat) (x : Config), Held I N j x → 2 * (j + k) ≤ K → 13 * (j + k) + 2 ≤ N →
      Halts trans x ∨ (∀ t, ∃ t' y m, t ≤ t' ∧ m < j + k ∧ steps t' x = some y ∧ Held I N m y) ∨ ∃ y, Visits I k x y ∧ Held I N (j + k) y
  | 0, j, x, h, _, _ => .inr (.inr ⟨x, .rest x, h⟩)
  | k + 1, j, x, h, h1, h2 => by
    obtain ⟨S, R, q, n, i, B, rfl, hB, hn, hi⟩ := h
    by_cases hr : ∃ m R' q', (q' = .A ∨ q' = .E) ∧ steps m ⟨app S (rep n wL B), R, q⟩ = some (lcfg (rep n wL B) R' q')
    · obtain ⟨m, R', q', hq, hm⟩ := hr
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 15 := ⟨n - 15, by omega⟩
      have go : ∀ {s : Nat} {y : Config}, steps s (lcfg (rep (n + 15) wL B) R' q') = some y → Held I N (j + 1) y →
          Halts trans ⟨app S (rep (n + 15) wL B), R, q⟩ ∨ (∀ t, ∃ t' y m, t ≤ t' ∧ m < j + (k + 1) ∧ steps t' ⟨app S (rep (n + 15) wL B), R, q⟩ = some y ∧ Held I N m y) ∨
          ∃ y, Visits I (k + 1) ⟨app S (rep (n + 15) wL B), R, q⟩ y ∧ Held I N (j + (k + 1)) y := by
        intro s y hs hy
        rcases held_for hI k (j + 1) y hy (by omega) (by omega) with g | g | ⟨z, g1, g2⟩
        · exact .inl (halts_later (steps_seq trans hm hs) g)
        · refine .inr (.inl fun t => ?_)
          obtain ⟨t', z, m', a, b, c, d⟩ := g t
          exact ⟨_, z, m', by omega, by omega, steps_seq trans (steps_seq trans hm hs) c, d⟩
        · exact .inr (.inr ⟨z, .touch hB hm hs g1, by rwa [show j + (k + 1) = j + 1 + k by omega]⟩)
      rcases touch_rule hI hq n i hB (by omega) R' with g | ⟨s, S', R2, q2, m', i', B', g, g2, g3, g4⟩
      · exact .inl (halts_later hm g)
      · exact go g ⟨S', R2, q2, m', i', B', rfl, g2, by omega, by omega⟩
    · by_cases hh : Halts trans ⟨app S (rep n wL B), R, q⟩
      · exact .inl hh
      refine .inr (.inl fun t => ?_)
      rcases reach (rep n wL B) t S R q with g | ⟨S', R', q', g⟩ | ⟨m, R', q', _, a, b⟩
      · exact absurd (halts_of_steps_none t _ g) hh
      · exact ⟨t, _, j, Nat.le_refl t, by omega, g, S', R', q', n, i, B, rfl, hB, hn, hi⟩
      · exact absurd ⟨m, R', q', a, b⟩ hr

/-! ## With a counter behind the stock -/

/-- The tape left of the stock: the string e, the counter l after i more packets, and T. -/
def CountI (e : List Bool) (l : List Piece) (T : Tape) (i : Nat) (B : Tape) : Prop :=
  ∃ l', l'.all Piece.ok = true ∧ lvs l' = lvs l ∧ value l' = value l + i ∧ B = app e (encG l' T)

theorem countI_step {e : List Bool} (he : passX e = true) (l : List Piece) (T : Tape) : Answers (CountI e l T) (4 ^ lvs l - 1 - value l) := by
  intro i B hi h
  obtain ⟨l', h1, h2, h3, rfl⟩ := h
  obtain ⟨l2, k1, k2, k3⟩ := count_one l' h1
  rcases k3 with ⟨a, b, c⟩ | ⟨a, -, -⟩
  · obtain ⟨B', b1, b2⟩ := fars_pass he (Trips.one (c T))
    cases b2
    exact ⟨_, b1, l2, k1, k2.trans h2, by omega, rfl⟩
  · rw [h2] at a; omega

/-- **The tape T behind the counter stays as it is**, whatever stands right of the stock and wherever the head is there: for k touches, as long as the counter is not full and the stock has
words.  `Held` says what the tape looks like. -/
theorem counter_holds {e : List Bool} (he : passX e = true) {l : List Piece} (hl : l.all Piece.ok = true) {N k : Nat} (h1 : value l + 2 * k < 4 ^ lvs l) (h2 : 13 * k + 2 ≤ N)
    (S : List Bool) (R : Tape) (q : St) (T : Tape) :
    let x : Config := ⟨app S (rep N wL (app e (encG l T))), R, q⟩
    Halts trans x ∨ (∀ t, ∃ t' y m, t ≤ t' ∧ m < k ∧ steps t' x = some y ∧ Held (CountI e l T) N m y) ∨
      ∃ y, Visits (CountI e l T) k x y ∧ Held (CountI e l T) N k y := by
  intro x
  have h := held_for (N := N) (countI_step he l T) k 0 x ⟨S, R, q, N, 0, _, rfl, ⟨l, hl, rfl, rfl, rfl⟩, by omega, by omega⟩ (by omega) (by omega)
  rwa [Nat.zero_add] at h

/-- **Only ordinary packets get past the second new stock of the real run.**  Take the second stock and the 35 digits left of it as they stand after 60 digits of the old row, any tape T left of
them (the first new stock and the rest), and ANY tape S, R and state on the right.  Then 527086888868635275854 touches of the second stock are needed before T can change. -/
theorem second_holds (S : List Bool) (R : Tape) (q : St) (T : Tape) :
    let x : Config := ⟨app S (rep 80878884700051073938702 wL (app midE (encG midC T))), R, q⟩
    Halts trans x ∨ (∀ t, ∃ t' y m, t ≤ t' ∧ m < 527086888868635275854 ∧ steps t' x = some y ∧ Held (CountI midE midC T) 80878884700051073938702 m y) ∨
      ∃ y, Visits (CountI midE midC T) 527086888868635275854 x y ∧ Held (CountI midE midC T) 80878884700051073938702 527086888868635275854 y := by
  obtain ⟨h1, h2, h3, h4⟩ := mid_ok
  exact counter_holds h4 h1 (by rw [h2, h3]; decide) (by decide) S R q T

end H60438

#print axioms H60438.touch_rule
#print axioms H60438.reach
#print axioms H60438.held_for
#print axioms H60438.counter_holds
#print axioms H60438.second_holds
