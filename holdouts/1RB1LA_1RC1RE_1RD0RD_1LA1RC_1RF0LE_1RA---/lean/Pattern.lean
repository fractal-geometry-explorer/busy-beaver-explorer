import PieceRuns

/-!
# The pattern that makes up most of the old row: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  Nearly all of the old row (2,307,000 of its 2,386,495 digits, computed) is one pattern: a string K and two digits, again and again, with blocks of any length between them
(`patt`).  Over this pattern the strings that stand left of a gap do not grow: behind every K stands one of four.

* `exec_front`, `front_trips`: what a list of carries leaves nearest to the gap (`front`) stays there, whatever happens behind it.
* `runs_front`: for all 12 strings of PieceRuns.lean this is `litP`.  So a gap behind K forgets everything that was there before.
* `mark_over`: the way over a swept digit.  It leaves `m4` or `m6`.
* `turn_over`: one turn of the pattern: a gap, the way over a digit, a gap, the way over K.
* `pattern_strings`: any number of turns.  The string left of the gap is always one of the four `turnS`.
* `turnS_life`: each of the four makes a stock that lasts, and `litP` is left in front of it.
* `steadyD`: outside this pattern a stock can go fast: a round that takes 3 words for 11 packets and makes no new level.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! ## What stays next to the gap -/

/-- The inert strings that a program leaves before its first level. -/
def front : List Op → List Bool
  | [] => []
  | .go _ _ :: p => front p
  | .lev _ _ :: _ => []
  | .ink k I :: p => U k ++ (I ++ front p)

theorem app_front (k : Nat) (I F : List Bool) (X : Tape) : app (U k ++ (I ++ F)) X = rep k uL (app I (app F X)) := by
  rw [← app_app, ← app_app, app_U]

/-- `exec_cost`, with the inert strings nearest to the gap named. -/
theorem exec_front : ∀ (p : List Op) (s s' : List Bool), exec p s = some s' → ∀ {Y Y' : Tape}, RespP p Y Y' →
    ∃ g, Row (levs p) g ∧ Trips (cost p) (app s Y) (app (front p) (g (app s' Y')))
  | [], s, s', h, Y, Y', hy => by
    simp only [exec, Option.some.injEq] at h; subst h
    have hy : Y = Y' := hy
    subst hy; exact ⟨id, .nil, rfl⟩
  | .go as b :: p, s, s', h, Y, Y', ⟨Y1, h1, hy⟩ => by
    obtain ⟨s1, e1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s2, e2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g, hg, ht⟩ := exec_front p s2 s' h hy
    refine ⟨g, hg, _, ⟨app s1 Y, ?_, carry e2 h1⟩, ht⟩
    rw [splitPre_sound _ _ _ e1, app_app]
  | .lev k M :: p, s, s', h, Y, Y', hy => exec_cost (.lev k M :: p) s s' h hy
  | .ink k I :: p, s, s', h, Y, Y', hy => by
    simp only [exec] at h
    split at h
    · rename_i hk
      obtain ⟨s1, e1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨g, hg, ht⟩ := exec_front p s1 s' h hy
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.1
      refine ⟨g, hg, ?_⟩
      rw [splitPre_sound _ _ _ e1, ← app_app, ← app_app, app_U, front, app_front]; exact Trips.ink hk.2 n ht
    · cases h

/-- Without a new level nothing else is left. -/
theorem exec_flat : ∀ (p : List Op) (s s' : List Bool), exec p s = some s' → levs p = 0 → ∀ {Y Y' : Tape}, RespP p Y Y' →
    Trips (cost p) (app s Y) (app (front p) (app s' Y'))
  | [], s, s', h, _, Y, Y', hy => by
    simp only [exec, Option.some.injEq] at h; subst h
    have hy : Y = Y' := hy
    subst hy; rfl
  | .go as b :: p, s, s', h, h0, Y, Y', ⟨Y1, h1, hy⟩ => by
    obtain ⟨s1, e1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s2, e2, h⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨_, ⟨app s1 Y, ?_, carry e2 h1⟩, exec_flat p s2 s' h h0 hy⟩
    rw [splitPre_sound _ _ _ e1, app_app]
  | .lev k M :: p, s, s', h, h0, Y, Y', hy => by simp [levs] at h0
  | .ink k I :: p, s, s', h, h0, Y, Y', hy => by
    simp only [exec] at h
    split at h
    · rename_i hk
      obtain ⟨s1, e1, h1⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.1
      rw [splitPre_sound _ _ _ e1, ← app_app, ← app_app, app_U, front, app_front]
      exact Trips.ink hk.2 n (exec_flat p s1 s' h1 h0 hy)
    · cases h

/-- **It stays there**: every later packet goes through and leaves it as it was. -/
theorem front_trips : ∀ (p : List Op) {s s' : List Bool}, exec p s = some s' → ∀ {t : Nat} {X X' : Tape}, Trips t X X' →
    Trips t (app (front p) X) (app (front p) X')
  | [], _, _, _, _, _, _, h => h
  | .go as b :: p, s, s', h, _, _, _, ht => by
    obtain ⟨s1, e1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s2, e2, h⟩ := Option.bind_eq_some_iff.mp h
    exact front_trips p h ht
  | .lev k M :: p, _, _, _, _, _, _, ht => ht
  | .ink k I :: p, s, s', h, _, _, _, ht => by
    simp only [exec] at h
    split at h
    · rename_i hk
      obtain ⟨s1, e1, h1⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.1
      rw [front, app_front, app_front]; exact Trips.ink hk.2 n (front_trips p h1 ht)
    · cases h
/-! ## The 12 strings behind K -/

/-- **A gap behind K forgets.**  Whatever string was there before, `litP` is left next to the gap, and new levels stand behind it. -/
theorem runs_front : ∀ x ∈ runs, front x.2.1.prog = litP ∧ 0 < levs x.2.1.prog := by decide +kernel

/-- `endP_trips` with the front named. -/
theorem endP_front {P : Plan} {S : List Bool} (h : P.ok S = true) {m : Nat} {as : List Nat} {b : Nat} {l l' : List It} {C e : List Bool}
    (he : endP P m as b l = some (C, e, l')) (L : Tape) :
    ∃ f, Row (levs P.prog) f ∧ Trips P.packets (app S (encN l L)) (app (front P.prog) (f (app C (rep m wL (app e (encN l' L)))))) := by
  unfold endP at he
  split at he
  rotate_left
  · cases he
  · rename_i at' s F j C' hc
    obtain ⟨l1, h1, he⟩ := Option.bind_eq_some_iff.mp he
    simp only [Plan.ok, hc, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨k1, k2⟩, k3⟩ := h
    have ok : (Plan.mk [] (.turn at' s F j C')).ok (uL ++ s) = true := by
      simp only [Plan.ok, exec, Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨trivial, k2⟩, k3⟩
    have he' : endP ⟨[], .turn at' s F j C'⟩ m as b l1 = some (C, e, l') := he
    obtain ⟨f2, r2, t2⟩ := endP_trips ok he' L
    obtain ⟨f1, r1, t1⟩ := exec_front _ _ _ k1 (respPN_sound P.prog h1 L)
    obtain ⟨f3, r3, t3⟩ := r1.trips t2
    have t4 := Trips.add t1 (front_trips _ k1 t3)
    refine ⟨_, r3.comp r2, ?_⟩
    have e1 : P.packets = cost P.prog + 4 ^ levs P.prog * (cost [] + 4 ^ levs []) := by simp only [Plan.packets, hc]; simp [cost, levs]
    rw [e1]; exact t4

/-- **Each of the 12 strings makes a stock that lasts, and `litP` stays in front of it** (`runs_life` with the front named). -/
theorem runs_life_front {x : Run} (hx : x ∈ runs) : ∃ (X : List Bool) (n w v c p q k : Nat), 0 < p ∧ q ≤ 7 * p ∧
    ∀ (r m : Nat) {as : List Nat} {b : Nat} {l l' : List It} {C e : List Bool} {L B : Tape},
      endP x.2.1 (q * r + m + n) as b l = some (C, e, l') → Fars (c + k * r) (app e (encN l' L)) B →
      ∃ t f, 4 ^ (p * r) ≤ 256 * t + 1 ∧ Row (v + p * r) f ∧ Trips t (app x.1 (encN l L)) (app litP (f (app X (rep (m + w) wL B)))) := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (runs_ok x hx)
  replace h2 := (Bool.and_eq_true_iff.mp h2).1
  obtain ⟨X, n, w, v, c, p, q, k, hp, hq, H⟩ := slow_life h2
  refine ⟨X, n, w, levs x.2.1.prog + v, c, p, q, k, hp, hq, fun r m as b l l' C e L B he hB => ?_⟩
  obtain rfl := endP_C he
  obtain ⟨f1, r1, k1⟩ := endP_front h1 he L
  obtain ⟨t, f, g, r2, k2⟩ := H r m hB
  obtain ⟨f3, r3, k3⟩ := r1.trips k2
  have k4 : ∀ {t : Nat} {X X' : Tape}, Trips t X X' → Trips t (app (front x.2.1.prog) X) (app (front x.2.1.prog) X') := by
    have h1' := h1
    unfold Plan.ok at h1'
    split at h1' <;> simp only [Bool.and_eq_true, beq_iff_eq] at h1'
    · exact fun {_ _ _} h => front_trips _ h1' h
    · exact fun {_ _ _} h => front_trips _ h1' h
    · exact fun {_ _ _} h => front_trips _ h1'.1.1 h
  rw [(runs_front x hx).1] at k1 k4
  refine ⟨_, _, ?_, Nat.add_assoc _ v (p * r) ▸ r3.comp r2, Trips.add k1 (k4 k3)⟩
  have := Nat.mul_le_mul (Nat.one_le_pow (levs x.2.1.prog) 4 (by omega)) (Nat.le_refl t)
  omega

/-! ## The way over a swept digit -/

/-- The number of packets that the tape behind has to answer, if each takes one word u. -/
def ones : List Op → Option Nat
  | [] => some 0
  | .go as b :: p => if as.all (· == 1) = true ∧ b = 0 then (ones p).map (as.length + ·) else none
  | _ :: p => ones p

theorem ones_resp : ∀ (p : List Op) {n : Nat}, ones p = some n → ∀ {Y Y' : Tape}, Trips n Y Y' → RespP p Y Y'
  | [], n, h, Y, Y', ht => by cases h; exact ht
  | .go as b :: p, n, h, Y, Y', ht => by
    simp only [ones] at h
    split at h
    · rename_i ha
      obtain ⟨k, e, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨Y1, h1, h2⟩ := ht.split
      refine ⟨Y1, ?_, ones_resp p e h2⟩
      rw [ha.2]; exact resp_ones as ha.1 h1
    · cases h
  | .lev _ _ :: p, n, h, _, _, ht => ones_resp p (n := n) h ht
  | .ink _ _ :: p, n, h, _, _, ht => ones_resp p (n := n) h ht

/-- A swept digit: the cells left before it, the string that is left of it, the inert string that this becomes, and the packets that takes. -/
def digits : List (Nat × List Bool × List Bool × Nat) := [(4, m4, x4, 1), (6, m6, x6, 2)]

theorem mark_run : ∀ D ∈ digits, runG .D 0 [1, 1] tailD (Fz D.1 ++ (mk27 ++ Fz 3)) .D = some (tailD ++ D.2.1) := by decide +kernel

/-- **Over a swept digit.**  4 or 6 cells before its marks the head comes out at a checkpoint in the next gap, and leaves `m4` or `m6`. -/
theorem mark_over {D : Nat × List Bool × List Bool × Nat} (hD : D ∈ digits) {X X' : Tape} (hx : Trips 2 X X') (n : Nat) (M : Tape) : ∃ s,
    steps s ⟨app tailD X, z1 D.1 (marksE [n] M), .D⟩ = some ⟨app tailD (app D.2.1 X'), z1 (6 * n + 2) M, .D⟩ := by
  obtain ⟨s, h⟩ := runG_sound _ _ _ _ _ _ _ (mark_run D hD) (resp_ones [1, 1] rfl hx) (z1 (6 * n + 2) M)
  rw [← app_app, ← app_app, app_Fz, app_Fz, z1_add, show 3 + (6 * n + 2) = 6 * n + 5 by omega, ← app_app] at h
  exact ⟨s, h⟩

theorem digit_plan : ∀ D ∈ digits, exec (planOf 400 D.2.1).prog D.2.1 = some [] ∧ front (planOf 400 D.2.1).prog = D.2.2.1 ∧ levs (planOf 400 D.2.1).prog = 0 ∧
    cost (planOf 400 D.2.1).prog = 4 ∧ ones (planOf 400 D.2.1).prog = some D.2.2.2 := by decide +kernel

/-- After four packets the inert string stands there, and it stays. -/
theorem digit_calm {D : Nat × List Bool × List Bool × Nat} (hD : D ∈ digits) {j : Nat} {Y Y' : Tape} (h : Trips (D.2.2.2 + j) Y Y') :
    Trips (4 + j) (app D.2.1 Y) (app D.2.2.1 Y') := by
  obtain ⟨Y1, h1, h2⟩ := h.split
  obtain ⟨e1, e2, e3, e4, e5⟩ := digit_plan D hD
  have k1 := exec_flat _ _ _ e1 e3 (ones_resp _ e5 h1)
  rw [e4, e2] at k1
  have k2 := front_trips _ e1 h2
  rw [e2] at k2
  exact Trips.add k1 k2

theorem lit_plan : exec (planOf 400 litP).prog litP = some [] ∧ front (planOf 400 litP).prog = litP := by decide +kernel

theorem lit_trips {t : Nat} {X X' : Tape} (h : Trips t X X') : Trips t (app litP X) (app litP X') := by
  have k := front_trips _ lit_plan.1 h
  rwa [lit_plan.2] at k

/-! ## One turn of the pattern -/

/-- The two ways over K. -/
def ways : List Way := [wayK4, wayK6]

theorem ways_all : ∀ G ∈ ways, G.ok = true ∧ G.str = KR ∧ G.as.all (· == 1) = true := by decide +kernel

/-- The strings behind K in the pattern. -/
def turnS (G : Way) (D : Nat × List Bool × List Bool × Nat) : List Bool := G.start ++ D.2.2.1 ++ litP

/-- **One turn.**  The head is at a checkpoint behind K, in a gap of 6 k + 2 cells, with any string S on its left.  Behind the gap stand the marks of a swept digit, a gap, a string K, and a
row that ends where a sweep turns.  If t packets fill the gap and leave `litP` next to it (`runs_life_front`), and the tape behind `litP` answers the packets that follow, then the head comes over the
digit and over K, and stands behind K again.  Now one of the four strings `turnS` is on its left. -/
theorem turn_over {D : Nat × List Bool × List Bool × Nat} (hD : D ∈ digits) {G : Way} (hG : G ∈ ways) {S : List Bool} {Y Z0 Z1 : Tape} {t j k n : Nat}
    (h1 : Trips t (app S Y) (app litP Z0)) (hk : 6 * k + 2 = 4 * t + D.1) (h2 : Trips (2 + (D.2.2.2 + j) + G.as.length) Z0 Z1) (hn : 6 * n + 2 = 4 * (4 + j) + G.dist)
    {T M : Tape} (hT : Turns T M) (k' : Nat) (ns : List Nat) : ∃ s,
    steps s ⟨app tailD (app S Y), z1 (6 * k + 2) (marksE [n] (app KR (app vR (rowE (k' :: ns) T)))), .D⟩ =
      some ⟨app tailD (app (turnS G D) Z1), z1 (6 * k' + 2) (marksE ns M), .D⟩ := by
  obtain ⟨w1, w2, w3⟩ := ways_all G hG
  obtain ⟨Z', a1, a3⟩ := h2.split
  obtain ⟨Z, a1, a2⟩ := a1.split
  have d1 : 4 ≤ D.1 := by
    simp only [digits, List.mem_cons, List.not_mem_nil, or_false] at hD; rcases hD with rfl | rfl <;> decide
  have d2 : 4 ≤ G.dist := by
    simp only [ways, List.mem_cons, List.not_mem_nil, or_false] at hG; rcases hG with rfl | rfl <;> decide
  obtain ⟨s1, -, e1⟩ := gap_trips h1 (D.1 - 4) (marksE [n] (app KR (app vR (rowE (k' :: ns) T))))
  rw [show 4 * t + 4 + (D.1 - 4) = 6 * k + 2 by omega, show 4 + (D.1 - 4) = D.1 by omega] at e1
  obtain ⟨s2, e2⟩ := mark_over hD (lit_trips a1) n (app KR (app vR (rowE (k' :: ns) T)))
  obtain ⟨s3, -, e3⟩ := gap_trips (digit_calm hD (lit_trips a2)) (G.dist - 4) (app KR (app vR (rowE (k' :: ns) T)))
  rw [show 4 * (4 + j) + 4 + (G.dist - 4) = 6 * n + 2 by omega, show 4 + (G.dist - 4) = G.dist by omega] at e3
  have a4 : Trips G.as.length (app D.2.2.1 (app litP Z')) (app D.2.2.1 (app litP Z1)) := by
    obtain ⟨p1, p2, -⟩ := digit_plan D hD
    have := front_trips _ p1 (lit_trips a3)
    rwa [p2] at this
  obtain ⟨s4, e4⟩ := way_over w1 (resp_ones _ w3 a4) hT k' ns
  rw [w2] at e4
  refine ⟨_, steps_seq trans (steps_seq trans (steps_seq trans e1 e2) e3) (e4.trans ?_)⟩
  simp only [turnS, app_app, List.append_assoc]

/-! ## Any number of turns -/

/-- The swept form of K behind its first 26 cells. -/
def KT : List Bool := KR.drop 21

theorem KR_eq : KR = KM ++ KT := by decide +kernel

/-- The pattern as the last packet leaves it: a string K, then two digits with blocks of k + 3 and n + 3 words, and so on, up to a tape E. -/
def patt : List (Nat × Nat) → Tape → Tape
  | [], E => E
  | (k, n) :: r, E => app (KP ++ KT) (app vR (rowE [k, n] (patt r E)))

/-- The same after a sweep that turned at its first K. -/
def pattM : List (Nat × Nat) → Tape → Tape → Tape
  | [], _, M => M
  | (k, n) :: r, E, _ => app KR (app vR (rowE [k, n] (patt r E)))

theorem turns_patt {E M : Tape} (h : Turns E M) : ∀ r, Turns (patt r E) (pattM r E M)
  | [] => h
  | (k, n) :: r => by
    show Turns (app (KP ++ KT) _) (app KR _)
    rw [KR_eq, ← app_app, ← app_app]; exact turns_K _

/-- **The left side serves the turns r**: from the string S before the tape Y, in a gap (k, n), it comes to S' before Y' in the gap (k', n').  In every gap behind K the packets that fill the gap leave `litP`
next to it, and the tape behind answers the rest.  Nothing is asked of the strings. -/
inductive Serves : Nat × Nat → List (Nat × Nat) → List Bool → Tape → Nat × Nat → List Bool → Tape → Prop
  | done (b : Nat × Nat) (S : List Bool) (Y : Tape) : Serves b [] S Y b S Y
  | turn {k n : Nat} {b b' : Nat × Nat} {r : List (Nat × Nat)} {S S' : List Bool} {Y Z0 Z1 Y' : Tape} {t j : Nat} {D : Nat × List Bool × List Bool × Nat} {G : Way}
      (hD : D ∈ digits) (hG : G ∈ ways) (h1 : Trips t (app S Y) (app litP Z0)) (hk : 6 * k + 2 = 4 * t + D.1)
      (h2 : Trips (2 + (D.2.2.2 + j) + G.as.length) Z0 Z1) (hn : 6 * n + 2 = 4 * (4 + j) + G.dist) (h : Serves b r (turnS G D) Z1 b' S' Y') :
      Serves (k, n) (b :: r) S Y b' S' Y'

/-- **Any number of turns.**  Over a pattern with any number of digits, and any tape E behind it at which a sweep turns, the head comes to the last gap, and the string on its left is still one
of the four: the start of a K, `x4` or `x6` of one digit, and `litP`. -/
theorem pattern_strings {E M : Tape} (hT : Turns E M) {b b' : Nat × Nat} {r : List (Nat × Nat)} {S S' : List Bool} {Y Y' : Tape} (h : Serves b r S Y b' S' Y') :
    (r = [] ∨ ∃ G ∈ ways, ∃ D ∈ digits, S' = turnS G D) ∧ ∃ s,
      steps s ⟨app tailD (app S Y), z1 (6 * b.1 + 2) (marksE [b.2] (pattM r E M)), .D⟩ = some ⟨app tailD (app S' Y'), z1 (6 * b'.1 + 2) (marksE [b'.2] M), .D⟩ := by
  induction h with
  | done b S Y => exact ⟨.inl rfl, 0, rfl⟩
  | @turn k n b b' r S S' Y Z0 Z1 Y' t j D G hD hG h1 hk h2 hn h ih =>
    obtain ⟨i1, s2, e2⟩ := ih
    obtain ⟨s1, e1⟩ := turn_over hD hG h1 hk h2 hn (turns_patt hT r) b.1 [b.2]
    refine ⟨.inr ?_, _, steps_seq trans e1 e2⟩
    rcases i1 with rfl | i1
    · cases h; exact ⟨G, hG, D, hD, rfl⟩
    · exact i1

/-- **What each of the four strings does in its gap.**  It turns the block behind it into a stock, r rounds take at most 7 words for every new level, and `litP` is left next to the gap: just what `Serves`
asks for, as long as the stock lasts and the tape behind it answers the crossings. -/
theorem turnS_life {G : Way} (hG : G ∈ ways) {D : Nat × List Bool × List Bool × Nat} (hD : D ∈ digits) : ∃ P : Plan, P.ok (turnS G D) = true ∧
    ∃ (X : List Bool) (n w v c p q k : Nat), 0 < p ∧ q ≤ 7 * p ∧
      ∀ (r m : Nat) {as : List Nat} {b : Nat} {l l' : List It} {C e : List Bool} {L B : Tape},
        endP P (q * r + m + n) as b l = some (C, e, l') → Fars (c + k * r) (app e (encN l' L)) B →
        ∃ t f, 4 ^ (p * r) ≤ 256 * t + 1 ∧ Row (v + p * r) f ∧ Trips t (app (turnS G D) (encN l L)) (app litP (f (app X (rep (m + w) wL B)))) := by
  have : ∀ G ∈ ways, ∀ D ∈ digits, turnS G D ∈ runs.map (·.1) := by decide +kernel
  obtain ⟨x, hx, e⟩ := List.mem_map.mp (this G hG D hD)
  refine ⟨x.2.1, ?_, ?_⟩
  · rw [← e]; exact (Bool.and_eq_true_iff.mp (runs_ok x hx)).1
  · rw [← e]; exact runs_life_front hx

/-! ## A fourth kind of round -/

/-- Beside a stock, in small rows with the second pattern (`py/after/gaps.cpp second 1`). -/
def botD : List Bool := bs 80 0xbfaabfebaaabbfbffeab

/-- Its carries, as `startP` finds them. -/
def roundD : List LOp := [
  .run [.go [] 0] 12 (bs 84 0xbfaabfebaaabbfbffefeb) 12,
  .run [.go [] 0] 12 (bs 88 0xbfaabfebfeaababaafeaeb) 12,
  .run [.go [] 0] 12 (bs 92 0xbfaabfebfeaababaafffaeb) 12,
  .run [.go [] 0] 12 (bs 96 0xbfaabfebfeaabfebafeffaeb) 12,
  .run [.go [] 0] 12 (bs 100 0xbfaabfebfeaabfebfefeffaeb) 12,
  .run [.go [] 0] 12 (bs 104 0xbfaabfebfefebfaabfefeffaeb) 12,
  .run [.go [] 0] 12 (bs 108 0xbfaabfebfefebffeabfefeffaeb) 12,
  .run [.go [] 0] 12 (bs 112 0xbfaabfffafefffbfeabfefeffaeb) 12,
  .far 0 (bs 105 0xfbe03ff8fff80ffff83efe0f80) [4] (bs 136 0xbfaabfebaaabbfaaeabfbfeabfefeffaeb),
  .run [.go [] 0] 12 (bs 140 0xbfaabfebaaabbfaaebfbfbfeabfefeffaeb) 12,
  .run [.go [] 0, .ink 2 (bs 52 0xbfbfeabfefeff)] 12 (bs 80 0xbfaabfebaaabbfbffeab) 12]

theorem roundD_ok : lprog roundD botD 20 = some (botD, 17, 0, 1) ∧ lcost roundD = 11 := by decide +kernel

/-- **Another round without a new level**, like `steady`: 3 words and one crossing packet for every 11 packets that arrive.  So a stock with this string beside it does not last long. -/
theorem steadyD (m : Nat) : ∀ (r : Nat) {B B' : Tape}, Fars r B B' →
    ∃ f, Row 0 f ∧ Trips (11 * r) (app botD (rep (3 * r + (m + 17)) wL B)) (f (app botD (rep (m + 17) wL B')))
  | 0, _, _, h => by cases h; exact ⟨id, .nil, by rw [show 3 * 0 + (m + 17) = m + 17 by omega]; rfl⟩
  | r + 1, B, B', h => by
    rw [show r + 1 = 1 + r by omega] at h
    obtain ⟨B1, h1, h2⟩ := Fars.split h
    obtain ⟨f1, r1, k1⟩ := lprog_cost _ roundD_ok.1 (3 * r + m) h1
    obtain ⟨f2, r2, k2⟩ := steadyD m r h2
    obtain ⟨f3, r3, k3⟩ := r1.trips k2
    rw [roundD_ok.2, show 3 * r + m + 20 = 3 * (r + 1) + (m + 17) by omega, show 3 * r + m + 17 = 3 * r + (m + 17) by omega] at k1
    refine ⟨_, r3.comp r2, ?_⟩
    have := Trips.add k1 k3
    rwa [Nat.pow_zero, Nat.one_mul, show 11 + 11 * r = 11 * (r + 1) by omega] at this

end H60438

#print axioms H60438.runs_life_front
#print axioms H60438.turn_over
#print axioms H60438.pattern_strings
#print axioms H60438.turnS_life
#print axioms H60438.steadyD
