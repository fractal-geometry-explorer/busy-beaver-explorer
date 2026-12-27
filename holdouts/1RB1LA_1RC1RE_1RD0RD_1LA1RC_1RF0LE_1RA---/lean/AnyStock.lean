import EndAll

/-!
# A stock with any string on its left: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  The rounds of Deep.lean are for a stock with the string `XL 0` on its left.  Only one of the 18 moves of a round gets that
far.  `far_any`: a packet that crosses a stock of any length arrives at the tape on its left always in the same way (state A, `cA` on the
right), and what it does there is a window run of that tape alone (`runG`).  The other 17 carries of a round are a fixed list (`progR`).
So a round needs only `Far B B'`, and `roundsZ` counts r rounds over any tape that answers r such packets.  The second half of the file
computes whether a tape answers (`Ans`, `FAns`): finite strings step by step, levels and inert strings by rule, counters by `itN`.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 20000

/-- `runS` with the state at the end as a parameter. -/
def runG (qe : St) (b : Nat) : List Nat → List Bool → List Bool → St → Option (List Bool)
  | [], l, r, q =>
    match lrun trans 20000 0 (l ++ U b) r q with
    | some (.exR _ l' q') => if q' = qe then some l' else none
    | _ => none
  | a :: as, l, r, q =>
    match lrun trans 20000 0 (l ++ U a) r q with
    | some (.exL _ r' .E) => (splitPre pk1 r').bind (fun r1 => runG qe b as [] r1 .D)
    | _ => none

theorem runG_sound (qe : St) (b : Nat) : ∀ (as : List Nat) (l r : List Bool) (q : St) (l' : List Bool), runG qe b as l r q = some l' →
    ∀ {Y Y' : Tape}, Resp as b Y Y' → ∀ R, ∃ s, steps s ⟨app l Y, app r R, q⟩ = some ⟨app l' Y', R, qe⟩
  | [], l, r, q, l', h, Y, Y', hy, R => by
    unfold runG at h
    split at h
    · rename_i n l2 q2 e
      split at h
      · rename_i hq
        simp only [Option.some.injEq] at h; subst h; subst hq
        have hs := lrun_sound trans 20000 0 _ r q _ e Y' R
        rw [← app_app, app_U] at hs
        have hy : Y = rep b uL Y' := hy
        rw [hy]; exact ⟨_, hs⟩
      · cases h
    · cases h
  | a :: as, l, r, q, l', h, Y, Y', ⟨Y1, ⟨Z, hz, hv⟩, hy⟩, R => by
    unfold runG at h
    split at h
    · rename_i n r2 e
      obtain ⟨r1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      have hs := lrun_sound trans 20000 0 _ r q _ e Z R
      rw [← app_app, app_U, ← hz, splitPre_sound _ _ _ h1, ← app_app] at hs
      obtain ⟨s2, h3⟩ := hv.lcfg (app r1 R)
      obtain ⟨s3, h4⟩ := runG_sound qe b as [] r1 .D l' h2 hy R
      exact ⟨_, steps_seq trans (steps_seq trans hs h3) h4⟩
    · cases h

/-- What stands right of the head while the packet runs left through a stock, in state A. -/
def cA : List Bool := [true, true, true, true, true, true, true, false, false, false, false]
/-- A word w the packet has crossed. -/
def cwA : List Bool := [false, true, true, true, true, true, true, true]
/-- A word w one cell on. -/
def wr : List Bool := [true, false, true, false, true, false, true, true]
/-- The first seven cells of the string as the head leaves it. -/
def tl : List Bool := [true, false, true, false, true, false, true]

/-- A packet that crosses a stock w^n, for every n: it arrives at the tape B on the left, and B' is what it leaves there. -/
def Far (B B' : Tape) : Prop :=
  ∀ n R, ∃ s, steps s ⟨rep n wL B, app cA R, .A⟩ = some ⟨rep n wr (app tl B'), R, .C⟩

/-- r such packets. -/
def Fars : Nat → Tape → Tape → Prop
  | 0, X, Y => X = Y
  | r + 1, X, Z => ∃ Y, Far X Y ∧ Fars r Y Z

theorem far_w (L R : Tape) : steps 70 ⟨app wL L, app cA R, .A⟩ = some ⟨L, app cA (app cwA R), .A⟩ := rfl
theorem far_c (L R : Tape) : steps 8 ⟨L, app cwA R, .C⟩ = some ⟨app wr L, R, .C⟩ := rfl

theorem far_ws (n : Nat) : ∀ (L R : Tape), ∃ s, steps s ⟨rep n wL L, app cA R, .A⟩ = some ⟨L, app cA (rep n cwA R), .A⟩ := by
  induction n with
  | zero => intro L R; exact ⟨0, rfl⟩
  | succ n ih =>
    intro L R
    obtain ⟨s, h⟩ := ih L (app cwA R)
    rw [rep_app_comm] at h
    exact ⟨_, steps_seq trans (far_w (rep n wL L) R) h⟩

theorem far_cs (n : Nat) : ∀ (L R : Tape), ∃ s, steps s ⟨L, rep n cwA R, .C⟩ = some ⟨rep n wr L, R, .C⟩ := by
  induction n with
  | zero => intro L R; exact ⟨0, rfl⟩
  | succ n ih =>
    intro L R
    obtain ⟨s, h⟩ := ih (app wr L) R
    rw [rep_app_comm] at h
    exact ⟨_, steps_seq trans (far_c L (rep n cwA R)) h⟩

/-- **A packet across a stock.**  If the window run on the string S left of the stock ends with the string `tl ++ S'`, taking the words
and packets `as`, b from the tape Y behind it, then the packet turns S into S'. -/
theorem far_any {S S' : List Bool} {as : List Nat} {b : Nat} {Y Y' : Tape} (h : runG .C b as S cA .A = some (tl ++ S'))
    (hy : Resp as b Y Y') : Far (app S Y) (app S' Y') := by
  intro n R
  obtain ⟨s1, h1⟩ := far_ws n (app S Y) R
  obtain ⟨s2, h2⟩ := runG_sound .C b as S cA .A _ h hy (rep n cwA R)
  obtain ⟨s3, h3⟩ := far_cs n (app (tl ++ S') Y') R
  rw [← app_app] at h3
  exact ⟨_, steps_seq trans (steps_seq trans h1 h2) h3⟩

/-! ## Programs: carries and crossings -/

/-- Quiet carries that use a words of the stock and give b back, or a packet that crosses the stock: Y is what it leaves right of the
stock on its way in, and on its way back it needs k words. -/
inductive SOp where
  | run (p : List Op) (a : Nat) (D : List Bool) (b : Nat)
  | cross (Y : List Bool) (k : Nat) (D : List Bool)

def isA (o : Option (LR St)) (r : List Bool) : Bool := match o with
  | some (.exL _ r' .A) => r' == r
  | _ => false

def Wr : Nat → List Bool
  | 0 => []
  | n + 1 => wr ++ Wr n

theorem app_Wr (n : Nat) (T : Tape) : app (Wr n) T = rep n wr T := by
  induction n with
  | zero => rfl
  | succ n ih => show app (wr ++ Wr n) T = app wr (rep n wr T); rw [← app_app, ih]

/-- What a program makes of the bottom S when n words are certainly there: the bottom, the words, the new levels and the crossings. -/
def prog : List SOp → List Bool → Nat → Option (List Bool × Nat × Nat × Nat)
  | [], S, n => some (S, n, 0, 0)
  | .run p a D b :: l, S, n =>
    if a ≤ n ∧ p.all quiet = true ∧ exec p (S ++ Wn a) = some (D ++ Wn b) then
      (prog l D (n - a + b)).map fun x => (x.1, x.2.1, levs p + x.2.2.1, x.2.2.2)
    else none
  | .cross Y k D :: l, S, n =>
    match splitPre uL S with
    | some S0 =>
      if k ≤ n ∧ isA (lrun trans 20000 0 S0 pk .E) (cA ++ Y) = true ∧
          isR (lrun trans 20000 0 (Wr k) Y .C) (D ++ [true]) = true then
        (prog l D (n - k + 1)).map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2 + 1)
      else none
    | none => none

/-- One step before the head leaves a window to the left, it stands on the first cell of the window. -/
theorem cA_lcfg {L : Tape} {R : Tape} {c : Config} (h : ∃ s, steps s ⟨L, app cA R, .A⟩ = some c) (hc : c.st ≠ .A) :
    ∃ s, steps s (lcfg L (app cA R) .A) = some c := by
  obtain ⟨s, h⟩ := h
  match s, h with
  | 0, h => cases h; exact absurd rfl hc
  | s + 1, h => exact ⟨s, h⟩

theorem cross_sound {S0 Y D : List Bool} {k : Nat} (h1 : isA (lrun trans 20000 0 S0 pk .E) (cA ++ Y) = true)
    (h2 : isR (lrun trans 20000 0 (Wr k) Y .C) (D ++ [true]) = true)
    (j : Nat) {B B' : Tape} (h : Far B B') : V (app S0 (rep (k + j) wL B)) (app D (rep (j + 1) wL B')) := by
  intro R
  unfold isA at h1; split at h1
  · rename_i n1 r' e1
    have hr := eq_of_beq h1; subst hr
    have s1 := lrun_sound trans 20000 0 _ _ _ _ e1 (rep (k + j) wL B) R
    rw [← app_app] at s1
    obtain ⟨n2, s2⟩ := cA_lcfg (h (k + j) (app Y R)) (by simp)
    unfold isR at h2; split at h2
    · rename_i n3 l' e3
      have hl := eq_of_beq h2; subst hl
      have s3 := lrun_sound trans 20000 0 _ _ _ _ e3 (rep j wr (app tl B')) R
      rw [app_Wr, ← rep_add, ← app_app] at s3
      have e : app [true] (rep j wr (app tl B')) = rep (j + 1) wL B' := by
        rw [rep_rotate j [true] wr wL rfl]
        show rep j wL (app wL B') = rep (j + 1) wL B'
        rw [rep_app_comm]
      rw [e] at s3
      exact ⟨_, steps_seq trans (steps_seq trans s1 s2) s3⟩
    · simp at h2
  · cases h1

theorem Fars.split : ∀ {a b : Nat} {X Z : Tape}, Fars (a + b) X Z → ∃ Y, Fars a X Y ∧ Fars b Y Z
  | 0, b, X, Z, h => ⟨X, rfl, by rwa [Nat.zero_add] at h⟩
  | a + 1, b, X, Z, h => by
    rw [Nat.succ_add] at h
    obtain ⟨Y, h1, h2⟩ := h
    obtain ⟨W, h3, h4⟩ := Fars.split h2
    exact ⟨W, ⟨Y, h1, h3⟩, h4⟩

/-- **A checked program runs over any tape that answers its crossings**, with a stock of any length m + n. -/
theorem prog_sound : ∀ (l : List SOp) {S S' : List Bool} {n n' v c : Nat}, prog l S n = some (S', n', v, c) →
    ∀ (m : Nat) {B B' : Tape}, Fars c B B' →
    ∃ t f, c ≤ t ∧ Row v f ∧ Trips t (app S (rep (m + n) wL B)) (f (app S' (rep (m + n') wL B')))
  | [], S, S', n, n', v, c, h, m, B, B', hB => by
    simp only [prog, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    cases hB; exact ⟨0, id, Nat.le_refl 0, .nil, rfl⟩
  | .run p a D b :: l, S, S', n, n', v, c, h, m, B, B', hB => by
    unfold prog at h
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3⟩ := hc
      obtain ⟨x, hx, h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x1, x2, x3, x4⟩ := x
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨t1, f1, r1, k1⟩ := exec_sound _ _ _ h3 (quiet_resp _ h2 (rep (m + (n - a)) wL B))
      obtain ⟨t2, f2, g2, r2, k2⟩ := prog_sound l hx m hB
      rw [← app_app, ← app_app, app_Wn, app_Wn, ← rep_add, ← rep_add, show a + (m + (n - a)) = m + n by omega,
        show b + (m + (n - a)) = m + (n - a + b) by omega] at k1
      obtain ⟨f3, r3, k3⟩ := r1.trips k2
      refine ⟨t1 + 4 ^ levs p * t2, _, ?_, r3.comp r2, Trips.add k1 k3⟩
      have := Nat.mul_le_mul (Nat.one_le_pow (levs p) 4 (by omega)) (Nat.le_refl t2)
      omega
    · cases h
  | .cross Y k D :: l, S, S', n, n', v, c, h, m, B, B', hB => by
    unfold prog at h
    split at h
    · rename_i S0 h0
      split at h
      · rename_i hc
        have h1 := hc.1
        have h2 := hc.2.1
        have h3 := hc.2.2
        obtain ⟨x, hx, h⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨x1, x2, x3, x4⟩ := x
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨B1, hB1, hB2⟩ := hB
        obtain ⟨t2, f2, g2, r2, k2⟩ := prog_sound l hx m hB2
        have k1 := cross_sound h2 h3 (m + (n - k)) hB1
        rw [show k + (m + (n - k)) = m + n by omega, show m + (n - k) + 1 = m + (n - k + 1) by omega] at k1
        refine ⟨1 + t2, f2, by omega, r2, Trips.add (Trips.one ⟨_, ?_, k1⟩) k2⟩
        rw [splitPre_sound _ _ _ h0, ← app_app]
      · simp at h
    · simp at h

/-- **Rounds**: a program that comes back to its bottom S with w words less can be repeated as long as the stock lasts. -/
theorem rounds_sound {l : List SOp} {S : List Bool} {n w v c : Nat} (h : prog l S (n + w) = some (S, n, v, c)) (hc : 1 ≤ c) (m : Nat) :
    ∀ (r : Nat) {B B' : Tape}, Fars (c * r) B B' →
    ∃ t f, 4 ^ (v * r) ≤ 4 ^ v * t + 1 ∧ Row (v * r) f ∧
      Trips t (app S (rep (w * r + (m + n)) wL B)) (f (app S (rep (m + n) wL B')))
  | 0, B, B', hB => by cases hB; exact ⟨0, id, by simp, .nil, by rw [Nat.mul_zero, Nat.zero_add]; rfl⟩
  | r + 1, B, B', hB => by
    rw [Nat.mul_succ, Nat.add_comm] at hB
    obtain ⟨B1, h1, h2⟩ := Fars.split hB
    obtain ⟨t1, f1, g1, r1, k1⟩ := prog_sound l h (w * r + m) h1
    obtain ⟨t2, f2, g2, r2, k2⟩ := rounds_sound h hc m r h2
    rw [show w * r + m + (n + w) = w * (r + 1) + (m + n) by rw [Nat.mul_succ]; omega, Nat.add_assoc (w * r) m n] at k1
    obtain ⟨f3, r3, k3⟩ := r1.trips k2
    refine ⟨t1 + 4 ^ v * t2, _, ?_, (show v + v * r = v * (r + 1) by rw [Nat.mul_succ]; omega) ▸ r3.comp r2, Trips.add k1 k3⟩
    have p := Nat.mul_le_mul_left (4 ^ v) g2
    have q := Nat.mul_le_mul_left (4 ^ v) (Nat.le_trans hc g1)
    rw [Nat.mul_succ, Nat.add_comm (v * r), Nat.pow_add, Nat.mul_add, ← Nat.mul_assoc]
    rw [Nat.mul_add, ← Nat.mul_assoc] at p
    omega

/-! ## The two kinds of rounds -/

def mqA : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true], [true, true,
    true, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true], [false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, false, true], [true, true, true, true, true,
    true, false, true, false, true, false, true, true, true, true, true, true, true, false, true]⟩
def mqB : Mark := ⟨[false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true], [true, true, true, true, true, true, false, true, false,
    true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true], [false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, false, true], [true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true,
    false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, false, true]⟩
def mqC : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true], [true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true], [false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true], [true, true, true, true, true, true, false, true, false, true, false, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true]⟩
def mqD : Mark := ⟨[false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true], [true,
    true, true, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true], [false,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true,
    false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true], [true, true,
    true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true]⟩
/-- The bottom of the second kind of round. -/
def botB : List Bool := [true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, true]
/-- The round of bottom 0: 11 words, 2 levels, 1 crossing. -/
def roundA : List SOp :=
  [.cross [false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, false, false, true, true, true, true, true, false] 2 [true, true, false, true, false, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true],
   .run [.go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false,
    true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true], .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true,
    true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .lev 5 mqA,
    .lev 1 mqA, .go [] 0, .go [] 0] 10 [true, true, false, true, false, true, true, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true,
    true, false, true] 0]
/-- From the end of a stock with 12 words left to the second kind of round. -/
def enter12 : List SOp :=
  [.cross [false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false,
    true, true, true, true, true, false] 5 [true, true, false, true, false, true, true, true, false, true, false, true, true,
    true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true,
    true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false,
    true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true,
    true, true, false, true, false, true, true, true, true, true, true, true],
   .run [.go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .lev 18 mqB] 2 [true, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, true, true, true, true, false, true] 0]
/-- From the end of a stock with 17 words left to the second kind of round. -/
def enter17 : List SOp :=
  [.cross [false, false, false, false, false, false, false, true, true, true, true, true, false, false, false, false, false,
    true, true, true, true, true, true, true, false, false, false, false, false, false, false, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true,
    true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true,
    true, true, true, true, true, true, false, false, false, false, false, false, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true,
    true, true, true, true, false, false, false, true, true, true, true, true, false] 4 [true, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true],
   .run [.go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true], .go [] 0] 0 [true, true, false, true, false, true, true,
    true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, true, true, true, true, true, true, false, true] 0,
   .cross [false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, false, false, true, true, true, true, true, false, false, false, false, false, false, false, true,
    true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, true, true,
    true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false] 2 [true,
    true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
    false, true, false, true, true, true, true, true, true, true],
   .run [.go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .lev 11 mqC, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .lev 11 mqC, .go [] 0, .go [] 0] 2 [true, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true] 0,
   .cross [false, false, false, false, false, false, false, true, true, true, true, true, false, false, false, false, false,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, true, true,
    false, false, false, true, true, true, true, true, false] 4 [true, true, false, true, false, true, true, true, true,
    true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true,
    true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false,
    true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, false, true],
   .run [.go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true], .go [] 0,
    .go [] 0] 0 [true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
    true] 0,
   .cross [false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true,
    true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true,
    true, true, true, false, false, false, true, true, true, true, true, false] 4 [true, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, false,
    true, false, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true],
   .run [.go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true], .go [] 0, .go [] 0] 0 [true, true, false, true, false, true, true, true, false, true, false, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true] 0,
   .cross [false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true,
    false, true, true, true, true, true, false] 5 [true, true, false, true, false, true, true, true, false, true, false,
    true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true,
    false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false,
    true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false,
    true, false, true, true, true, false, true, false, true, true, true, true, true, true, true],
   .run [.go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .lev 17 mqD] 2 [true, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, true, true, true, true, false, true] 0]
/-- The second kind of round: 27 words, 4 levels, 5 crossings. -/
def roundB : List SOp :=
  [.run [.go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true, true, false,
    true, true, true, false, true, false, true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0,
    .go [] 0] 0 [true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true,
    true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true] 0,
   .cross [false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true,
    true, false, true, true, true, true, true, false] 4 [true, true, false, true, false, true, true, true, false, true,
    false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true,
    false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, true, true, true, true, false, true],
   .run [.go [] 0, .go [] 0, .go [] 0, .go [] 0, .lev 5 mqA] 0 [true, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true] 0,
   .cross [false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, false, false, true, true, true, true, true, false, false, false, false, false, false, false, true,
    true, true, true, true, false] 2 [true, true, false, true, false, true, true, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true,
    true, true, true, true],
   .run [.go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0] 5 [true, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, false,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, true, true, true, true, false, true] 0,
   .cross [false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, false, false, true, true, true, true, true, false, true, true, true, true, true, false, false, false,
    false, false, true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, true, true,
    true, true, true, true, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, false, false, true, true, true, true, true, false] 2 [true, true, false, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, true,
    true, true, true, true, true],
   .run [.go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true],
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true,
    false, true, false, true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .lev 3 mqA, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true,
    true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0] 5 [true, true, false, true, false, true, true, true, false, true, false, true,
    true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true,
    true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, true,
    true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true, false, true] 0,
   .cross [false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, false, false, true, true, true, true, true, false, true, true, true, true, true, false, false, false,
    false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true,
    false, true, true, true, true, true, false, true, true, true, true, true, false] 2 [true, true, false, true, false, true,
    true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true,
    true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true,
    false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true,
    true, true, true],
   .run [.go [] 0, .go [] 0, .go [] 0, .go [] 0, .lev 8 mqA, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true], .go [] 0,
    .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true,
    true, true, true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0] 5 [true, true,
    false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true,
    true, false, true] 0,
   .cross [false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true,
    false] 5 [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false,
    true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true,
    false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, false,
    true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true,
    true, true],
   .run [.go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .lev 17 mqB] 2 [true, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, true, true, true, true, false, true] 0]

/-- The first kind of round uses 11 words of the stock, adds 2 levels and crosses the stock once. -/
theorem roundA_ok : prog roundA (BL 0) (9 + 11) = some (BL 0, 9, 2, 1) := by decide +kernel

/-- The second kind of round uses 27 words of the stock, adds 4 levels and crosses the stock 5 times. -/
theorem roundB_ok : prog roundB botB (0 + 27) = some (botB, 0, 4, 5) := by decide +kernel

/-- A stock that ends with 12 words left leads to the second kind of round in the new stock, after 6 more words. -/
theorem enter12_ok : prog enter12 end12.fin 6 = some (botB, 0, 1, 1) := by decide +kernel

/-- A stock that ends with 17 words left does so after 18 more words. -/
theorem enter17_ok : prog enter17 end17.fin 18 = some (botB, 0, 3, 5) := by decide +kernel

/-- **r rounds of the first kind, over any string.** -/
theorem roundsA (r m : Nat) {B B' : Tape} (h : Fars r B B') :
    ∃ t f, 4 ^ (2 * r) ≤ 16 * t + 1 ∧ Row (2 * r) f ∧
      Trips t (app (BL 0) (rep (11 * r + (m + 9)) wL B)) (f (app (BL 0) (rep (m + 9) wL B'))) :=
  rounds_sound roundA_ok (Nat.le_refl 1) m r (by rwa [Nat.one_mul])

/-- **r rounds of the second kind, over any string.** -/
theorem roundsB (r m : Nat) {B B' : Tape} (h : Fars (5 * r) B B') :
    ∃ t f, 4 ^ (4 * r) ≤ 256 * t + 1 ∧ Row (4 * r) f ∧
      Trips t (app botB (rep (27 * r + m) wL B)) (f (app botB (rep m wL B'))) :=
  rounds_sound roundB_ok (by omega) m r h

/-! ## Tapes that answer -/

/-- T answers k packets, each with a word u of its own. -/
def Ans (k : Nat) (T : Tape) : Prop := ∃ T', Trips k T T'
/-- T answers k packets that have crossed the stock. -/
def FAns (k : Nat) (T : Tape) : Prop := ∃ T', Fars k T T'

theorem Ans.mono : ∀ {j k : Nat} {T : Tape}, j ≤ k → Ans k T → Ans j T
  | 0, _, T, _, _ => ⟨T, rfl⟩
  | j + 1, k + 1, _, h, ⟨T', Y, h1, h2⟩ => by
    obtain ⟨Z, h3⟩ := Ans.mono (Nat.le_of_succ_le_succ h) ⟨T', h2⟩
    exact ⟨Z, Y, h1, h3⟩

theorem Ans.add {j k : Nat} {T T1 : Tape} (h : Trips j T T1) : Ans k T1 → Ans (j + k) T
  | ⟨T', h2⟩ => ⟨T', Trips.add h h2⟩

theorem Ans.ink {I : List Bool} (hI : inkOk I = true) (n : Nat) {k : Nat} {T : Tape} : Ans k T → Ans k (rep (n + 1) uL (app I T))
  | ⟨_, h⟩ => ⟨_, Trips.ink hI n h⟩

theorem Ans.lev {M : Mark} (hM : M.ok = true) (n : Nat) {k : Nat} {T : Tape} : Ans k T → Ans (4 * k) (rep (n + 1) uL (app M.m0 T))
  | ⟨_, h⟩ => by obtain ⟨n', h'⟩ := M.level hM n h; exact ⟨_, h'⟩

theorem FAns.add : ∀ {j k : Nat} {T T1 : Tape}, Fars j T T1 → FAns k T1 → FAns (j + k) T
  | 0, k, _, _, h, h2 => by cases h; rwa [Nat.zero_add]
  | j + 1, k, _, _, ⟨Y, h, h1⟩, h2 => by
    obtain ⟨Z, h3⟩ := FAns.add h1 h2
    rw [Nat.succ_add]; exact ⟨Z, Y, h, h3⟩

/-- A string that hands every packet on. -/
theorem FAns.pass {X : List Bool} (hX : runG .C 0 [1] X cA .A = some (tl ++ X)) : ∀ {k : Nat} {T : Tape}, Ans k T → FAns k (app X T)
  | 0, T, _ => ⟨app X T, rfl⟩
  | k + 1, T, ⟨T', Y, ⟨Z, hz, hv⟩, h2⟩ => by
    obtain ⟨W, h3⟩ := FAns.pass hX (k := k) ⟨T', h2⟩
    exact ⟨W, _, far_any hX (Y' := Y) ⟨Y, ⟨Z, hz, hv⟩, rfl⟩, h3⟩

/-! ## Finite strings over a counter, computed -/

/-- The words a window run takes at its next exit: the fewest that let it go on. -/
def seg (qe : St) (S r : List Bool) (q : St) : Nat → Nat → Option (Nat × Option (List Bool))
  | 0, _ => none
  | f + 1, k =>
    match lrun trans 20000 0 (S ++ U k) r q with
    | some (.exR _ _ q') => if q' = qe then some (k, none) else none
    | some (.exL _ r' .E) =>
      match splitPre pk1 r' with
      | some r1 => some (k, some r1)
      | none => seg qe S r q f (k + 1)
    | some (.exL _ _ _) => seg qe S r q f (k + 1)
    | _ => none

def script (qe : St) : Nat → List Bool → List Bool → St → Option (List Nat × Nat)
  | 0, _, _, _ => none
  | f + 1, S, r, q =>
    match seg qe S r q 9 0 with
    | some (k, none) => some ([], k)
    | some (k, some r1) => (script qe f [] r1 .D).map fun p => (k :: p.1, p.2)
    | none => none

/-- One packet across the stock into the string S over the counter c. -/
def farC (S : List Bool) (c : List It) : Option (List Bool × List It) :=
  (script .C 9 S cA .A).bind fun p => (runG .C p.2 p.1 S cA .A).bind fun e => (splitPre tl e).bind fun S' =>
    (respN p.1 p.2 c).map fun c' => (S', c')

/-- One packet with a word u of S. -/
def tripC (S : List Bool) (c : List It) : Option (List Bool × List It) :=
  (splitPre uL S).bind fun S1 => (script .D 9 S1 pk .E).bind fun p => (runG .D p.2 p.1 S1 pk .E).bind fun S' =>
    (respN p.1 p.2 c).map fun c' => (S', c')

def iter (f : List Bool → List It → Option (List Bool × List It)) : Nat → List Bool → List It → Option (List Bool × List It)
  | 0, S, c => some (S, c)
  | n + 1, S, c => (f S c).bind fun p => iter f n p.1 p.2

theorem farC_sound {S S' : List Bool} {c c' : List It} (h : farC S c = some (S', c')) (L : Tape) :
    Far (app S (encN c L)) (app S' (encN c' L)) := by
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨S2, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c2, h3, h⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  rw [splitPre_sound _ _ _ h2] at h1
  exact far_any h1 (respN_sound h3 L)

theorem tripC_sound {S S' : List Bool} {c c' : List It} (h : tripC S c = some (S', c')) (L : Tape) :
    W (app S (encN c L)) (app S' (encN c' L)) := by
  obtain ⟨S1, h0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c2, h3, h⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  refine ⟨app S1 (encN c L), by rw [splitPre_sound _ _ _ h0, ← app_app], fun R => ?_⟩
  exact runG_sound .D p.2 p.1 S1 pk .E _ h1 (respN_sound h3 L) R

theorem fars_iter (L : Tape) : ∀ (n : Nat) {S S' : List Bool} {c c' : List It}, iter farC n S c = some (S', c') →
    Fars n (app S (encN c L)) (app S' (encN c' L))
  | 0, _, _, _, _, h => by simp only [iter, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | n + 1, _, _, _, _, h => by
    obtain ⟨p, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨_, farC_sound h1 L, fars_iter L n h2⟩

theorem trips_iter (L : Tape) : ∀ (n : Nat) {S S' : List Bool} {c c' : List It}, iter tripC n S c = some (S', c') →
    Trips n (app S (encN c L)) (app S' (encN c' L))
  | 0, _, _, _, _, h => by simp only [iter, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | n + 1, _, _, _, _, h => by
    obtain ⟨p, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨_, tripC_sound h1 L, trips_iter L n h2⟩

end H60438

#print axioms H60438.roundsA
#print axioms H60438.roundsB
#print axioms H60438.enter17_ok
#print axioms H60438.farC_sound
#print axioms H60438.fars_iter
#print axioms H60438.trips_iter
#print axioms H60438.FAns.pass
