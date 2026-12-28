import Grown
import Steady

/-!
# More strings whose erased run becomes a stock: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written, for blocks of any length.  In Grown.lean the string behind the erased run gets its first level before it meets the next run.  Here it may meet the next run first.  That run is erased too, or it is
crossed, or the same packet has already erased it.  All these cases have one form:

* `Arr A X a`: the head comes in state E to the tape A, turns, and stands at a checkpoint in the new gap with X behind it.
* `Cnt M Z X c k R I`: after c packets, all the packets count on one digit with the marker M.
* `B`: a certificate, a tree, for the tape behind a run; its nodes are runs.  `B.sound`: the tape counts.
* `more_stock`, `more_lasts`: from the erased run to the stock, and how it lasts.  `third_life`, `fast_life`: two other ways in which a stock can be used.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! ## The head comes to a tape and turns -/

def Arr (A X : Tape) (a : Nat) : Prop := ∀ R, ∃ s, steps s (lcfg A (z1 a R) .E) = some ⟨app tailD X, R, .D⟩

/-- as, b: the words and packets that the head asks for while it turns. -/
theorem arr_ask {c : Bool} {G X : List Bool} {a b : Nat} {as : List Nat} (h : runG .D b as G (c :: Fz a) .E = some (tailD ++ X)) {Y Y1 : Tape} (hr : Resp as b Y Y1) :
    Arr (app (c :: G) Y) (app X Y1) a := by
  intro R
  obtain ⟨n, s⟩ := runG_sound _ _ _ _ _ _ _ h hr R
  have e : app (c :: Fz a) R = cons c (z1 a R) := by show cons c (app (Fz a) _) = _; rw [app_Fz]
  rw [e, ← app_app] at s
  exact ⟨n, s⟩

theorem arr_turn {c : Bool} {G X : List Bool} {a : Nat} (h : runG .D 0 [] G (c :: Fz a) .E = some (tailD ++ X)) (Y : Tape) : Arr (app (c :: G) Y) (app X Y) a :=
  arr_ask h (Y := Y) (Y1 := Y) rfl

/-- The cells c :: T between two runs: the head goes over them in state E, erases the run behind them, fills that gap with t trips, and comes back over them. -/
theorem arr_sep {c : Bool} {T R1 I J : List Bool} {as : List Nat} {a a1 a3 b z t : Nat} (h1 : isE (lrun trans 20000 0 T (c :: Fz a1) .E) R1 = true)
    (h2 : runG .D b as (tailD ++ I) (Fz (4 + z) ++ (R1 ++ Fz a3)) .D = some (tailD ++ J)) {A X Y1 Y2 : Tape} (hA : Arr A X a) (ht : Trips t X (app I Y1)) (hr : Resp as b Y1 Y2) :
    Arr (app (c :: T) (rep (a + (4 * t + 4 + z)) [true] A)) (app J Y2) (a1 + a3) := by
  intro R
  unfold isE at h1; split at h1
  · rename_i n1 r' e1
    have hr' := eq_of_beq h1; subst hr'
    have s1 := lrun_sound trans 20000 0 _ _ _ _ e1 (rep (a + (4 * t + 4 + z)) [true] A) (z1 a3 R)
    have e : app (c :: Fz a1) (z1 a3 R) = cons c (z1 (a1 + a3) R) := by show cons c (app (Fz a1) _) = _; rw [app_Fz, z1_add]
    rw [e] at s1
    obtain ⟨n2, s2⟩ := ones_erase (a + (4 * t + 4 + z)) A (app r' (z1 a3 R))
    rw [← z1_add a] at s2
    obtain ⟨n3, s3⟩ := hA (z1 (4 * t + 4 + z) (app r' (z1 a3 R)))
    obtain ⟨n4, -, s4⟩ := gap_trips ht z (app r' (z1 a3 R))
    obtain ⟨n5, s5⟩ := runG_sound _ _ _ _ _ _ _ h2 hr R
    rw [← app_app, ← app_app, ← app_app, ← app_app, app_Fz, app_Fz] at s5
    exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s1 s2) s3) s4) s5⟩
  · cases h1

/-- A packet that leaves its window in state E erases the run behind it, and comes back when the gap is full. -/
theorem erase_pack {S0 R1 I F : List Bool} {as : List Nat} {a b z t : Nat} (h1 : isE (lrun trans 20000 0 S0 pk .E) R1 = true)
    (h2 : runG .D b as (tailD ++ I) (Fz (4 + z) ++ R1) .D = some F) {A X Y1 Y2 : Tape} (hA : Arr A X a) (ht : Trips t X (app I Y1)) (hr : Resp as b Y1 Y2) :
    V (app S0 (rep (a + (4 * t + 4 + z)) [true] A)) (app F Y2) := by
  intro R
  unfold isE at h1; split at h1
  · rename_i n1 r' e1
    have hr' := eq_of_beq h1; subst hr'
    have s1 := lrun_sound trans 20000 0 _ _ _ _ e1 (rep (a + (4 * t + 4 + z)) [true] A) R
    obtain ⟨n2, s2⟩ := ones_erase (a + (4 * t + 4 + z)) A (app r' R)
    rw [← z1_add a] at s2
    obtain ⟨n3, s3⟩ := hA (z1 (4 * t + 4 + z) (app r' R))
    obtain ⟨n4, -, s4⟩ := gap_trips ht z (app r' R)
    obtain ⟨n5, s5⟩ := runG_sound _ _ _ _ _ _ _ h2 hr R
    rw [← app_app, ← app_app, app_Fz] at s5
    exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s1 s2) s3) s4) s5⟩
  · cases h1

/-! ## A tape that counts on one digit -/

def Cnt (M : Mark) (Z X : Tape) (c k R : Nat) (I : List Bool) : Prop := ∀ t, t ≤ R → ∃ Y, Trips (c + t) X (app I Y) ∧ Has M Z (k + t) (R - t) Y

theorem Cnt.after {M : Mark} {Z X X1 : Tape} {c c0 k R : Nat} {I : List Bool} (h : Cnt M Z X1 c k R I) (h0 : Trips c0 X X1) : Cnt M Z X (c0 + c) k R I := by
  intro t ht
  obtain ⟨Y, h1, h2⟩ := h t ht
  exact ⟨Y, by rw [Nat.add_assoc]; exact Trips.add h0 h1, h2⟩

theorem Has.cnt {M : Mark} (hM : M.ok = true) {Z X Y : Tape} {q : List Op} {s s' : List Bool} (hq : exec q s = some s') {c k R : Nat} (h0 : Trips c X (app (front q) Y)) (h : Has M Z k R Y) (hk : 3 ≤ k) :
    Cnt M Z X c k R (front q) := by
  intro t ht
  obtain ⟨Y', h1, h2⟩ := has_trips hM t (R := R - t) (by rwa [Nat.sub_add_cancel ht]) hk
  exact ⟨Y', Trips.add h0 (front_trips q hq h1), h2⟩

/-- How a program ends: it has made the whole string inert, and the digit behind the string counts; or it stands in front of a new level of k words u with S1 behind it; or the next packet turns the digit
behind the string into a stock (as, s, D, j, C as in `Plan`), and the program q2 takes the string C with w words of the stock to a new level.  `over`: before q2 the program l takes C to C2, and some of its
packets cross the new stock. -/
inductive Tail where
  | calm
  | conv (as : List Nat) (s D : List Bool) (j : Nat) (C : List Bool) (w : Nat) (q2 : List Op) (k : Nat) (M : Mark) (S1 : List Bool)
  | over (as : List Nat) (s D : List Bool) (j : Nat) (C : List Bool) (l : List LOp) (C2 : List Bool) (w : Nat) (q2 : List Op) (k : Nat) (M : Mark) (S1 : List Bool)
  | lev (k : Nat) (M : Mark) (S1 : List Bool)

/-- The last window of a conversion asks for nothing or for one packet, but perhaps not if two words and the marker at digit 1 are left. -/
def easy2 (M : Mark) : Bool := [(2, 0), (2, 2), (2, 3), (3, 0), (3, 2)].all fun x => (runS 0 [] (U x.1 ++ M.dig x.2) Z12 .D).isSome || (runS 0 [1] (U x.1 ++ M.dig x.2) Z12 .D).isSome

/-- The last window of a conversion asks for nothing or for one packet. -/
def easy (M : Mark) : Bool := [(2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 2)].all fun x => (runS 0 [] (U x.1 ++ M.dig x.2) Z12 .D).isSome || (runS 0 [1] (U x.1 ++ M.dig x.2) Z12 .D).isSome

/-- The inert strings that a program without new levels leaves, and the packets that cross the stock. -/
def lfront : List LOp → List Bool
  | [] => []
  | .run p _ _ _ :: l => front p ++ lfront l
  | .far .. :: l => lfront l
def lfars : List LOp → Nat
  | [] => 0
  | .run .. :: l => lfars l
  | .far _ _ ks _ :: l => ks.length + lfars l

/-- The packets that it still wants from the digit behind the string, which has K / 2 words or less. -/
def Tail.want (K r : Nat) : Tail → Nat
  | .calm => r
  | .lev .. => 0
  | .conv .. => K / 3 + 200
  | .over .. => K / 3 + 200

/-- The packets of the program q and of the end, and the inert cells in front of the digit that counts then. -/
def Tail.c (q : List Op) : Tail → Nat
  | .conv _ _ _ _ _ _ q2 _ _ _ => cost q + 1 + cost q2
  | .over _ _ _ _ _ l _ _ q2 _ _ _ => cost q + 1 + (lcost l + cost q2)
  | _ => cost q
def Tail.I (q : List Op) : Tail → List Bool
  | .conv _ _ _ _ _ _ q2 _ _ _ => front q2
  | .over _ _ _ _ _ _ _ _ q2 _ _ _ => front q2
  | _ => front q
def Tail.M (M : Mark) : Tail → Mark
  | .calm => M
  | .lev _ M1 _ => M1
  | .conv _ _ _ _ _ _ _ _ M1 _ => M1
  | .over _ _ _ _ _ _ _ _ _ _ M1 _ => M1
def Tail.base : Tail → Option Nat
  | .calm => none
  | .lev k _ _ => some k
  | .conv _ _ _ _ _ _ _ k _ _ => some k
  | .over _ _ _ _ _ _ _ _ _ k _ _ => some k
/-- For `conv`: the marker of the digit behind the string is not too bad. -/
def Tail.easy (M : Mark) : Tail → Bool
  | .conv .. => easy2 M
  | .over .. => easy2 M
  | _ => true
def Tail.top (K : Nat) : Tail → Nat
  | .calm => K
  | .lev k _ _ => 2 * k
  | .conv _ _ _ _ _ _ _ k _ _ => 2 * k
  | .over _ _ _ _ _ _ _ _ _ k _ _ => 2 * k

def Tail.ok (q : List Op) (S : List Bool) : Tail → Bool
  | .calm => levs q == 0 && exec q S == some []
  | .lev k M S1 => levs q == 0 && exec q S == some (U k ++ M.m0 ++ S1) && M.ok && decide (2 ≤ k)
  | .conv as s D j C w q2 k M S1 => levs q == 0 && (⟨q, .turn as s D j C⟩ : Plan).ok S && q2.all quiet && decide (w ≤ 100 ∧ j ≤ 100 ∧ as.length ≤ 100 ∧ as.sum ≤ 100) &&
      (levs q2 == 0 && exec q2 (front q ++ (C ++ Wn w)) == some (U k ++ M.m0 ++ S1) && M.ok && decide (2 ≤ k))
  | .over as s D j C l C2 w q2 k M S1 => levs q == 0 && (⟨q, .turn as s D j C⟩ : Plan).ok S && q2.all quiet && decide (w ≤ 100 ∧ j ≤ 100 ∧ as.length ≤ 100 ∧ as.sum ≤ 100) &&
      (levs q2 == 0 && exec q2 ((front q ++ lfront l) ++ (C2 ++ Wn w)) == some (U k ++ M.m0 ++ S1) && M.ok && decide (2 ≤ k)) &&
      (match lprog l C 100 with | some (S', n, v, _) => S' == C2 && v == 0 && decide (w ≤ n) | none => false)

/-- **The assumption on the tape behind a new level.**  X: the tape after the head has turned at A.  W: the tape behind the level when it is new, c packets later (there is only one such W).  It answers r / 4 packets. -/
def Behind (A : Tape) (a c : Nat) (I : List Bool) (k : Nat) (M : Mark) (r : Nat) : Prop :=
  ∀ X W, Arr A X a → Trips c X (app I (rep k uL (app M.m0 W))) → ∃ N Z, r ≤ 4 * N + 3 ∧ Trips N W Z

/-- **The assumption on the tape behind a stock deeper in the row.**  c packets after the turn the string C and the stock stand in front of the tape W.  W answers x packets that cross the stock. -/
def Crossed (A : Tape) (a c : Nat) (I C : List Bool) (x : Nat) : Prop :=
  ∀ X W m, Arr A X a → Trips c X (app I (app C (rep m wL W))) → ∃ B, Fars x W B

/-- c0: the packets before the program q. -/
def Tail.behind (A : Tape) (a c0 : Nat) (q : List Op) (r : Nat) (T : Tail) : Prop := match T with
  | .calm => True
  | .lev k M _ => Behind A a (c0 + T.c q) (T.I q) k M r
  | .conv _ _ _ _ _ _ _ k M _ => Behind A a (c0 + T.c q) (T.I q) k M r
  | .over _ _ _ _ C l _ _ _ k M _ => Crossed A a (c0 + (cost q + 1)) (front q) C (lfars l) ∧ Behind A a (c0 + T.c q) (T.I q) k M r

/-- The program q on a string S in front of a tape that answers it. -/
theorem lev_cnt {q : List Op} {S S1 : List Bool} {k : Nat} {M : Mark} (h : (Tail.lev k M S1).ok q S = true) {A X Y Y1 : Tape} {a c r : Nat} (hA : Arr A X a) (h0 : Trips c X (app S Y))
    (hr : RespP q Y Y1) (hB : Behind A a (c + cost q) (front q) k M r) : ∃ Z R, R % 4 = 3 ∧ r ≤ R ∧ Cnt M Z X (c + cost q) (2 * k) R (front q) := by
  simp only [Tail.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, hM⟩, hk⟩ := h
  have a1 := exec_flat _ _ _ h2 h1 hr
  rw [← app_app, ← app_app, app_U] at a1
  have a2 := Trips.add h0 a1
  obtain ⟨N, Z, hN, hZ⟩ := hB X _ hA a2
  exact ⟨Z, 4 * N + 3, by omega, hN, Has.cnt hM h2 a2 ⟨k, 0, _, N, rfl, by omega, by omega, by omega, hZ⟩ (by omega)⟩

theorem calm_cnt {q : List Op} {S : List Bool} (h : Tail.calm.ok q S = true) {M : Mark} (hM : M.ok = true) {Z X Y : Tape} {c k R : Nat} (h0 : Trips c X (app S Y))
    (hY : Has M Z k (R + sends q) Y) (hk : 2 * takes q + 4 ≤ k) : ∃ k', 4 ≤ k' ∧ k' ≤ k + 3 * sends q ∧ Cnt M Z X (c + cost q) k' R (front q) := by
  simp only [Tail.ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨Y1, k1, r1, b1, e1⟩ := has_respP hM q hY (by omega)
  exact ⟨k1, by omega, by omega, Has.cnt hM h2 (Trips.add h0 (exec_flat _ _ _ h2 h1 r1)) b1 (by omega)⟩

/-! ## Certificates -/

/-- What happens when a gap is almost full (as, b, and the string F that is left), and then the program q. -/
structure Close where
  as : List Nat
  b : Nat
  F : List Bool
  q : List Op
  t : Tail

/-- The tape behind an erased run.  c :: G: the cells up to the next run.
* `lev`: no run is met.  X: the cells after the turn; q takes them to the first level.
* `ask`: the same, but the head turns only behind the cells c :: G, in the tape Y (as, b: what it asks for).
* `hit`: X meets a run after the program p, and crosses it.  F: what is then left of the new words 10.
* `run`: X meets a run after the program p, and erases it.  o: is the block of this run odd.  x: the tape behind that run.
* `sep`: the head goes over the cells c :: G without a turn and erases the next run too. -/
inductive B where
  | lev (c : Bool) (G X : List Bool) (a : Nat) (q : List Op) (k : Nat) (M : Mark) (S1 : List Bool)
  | ask (c : Bool) (G : List Bool) (as : List Nat) (b : Nat) (X : List Bool) (a : Nat) (q : List Op) (k : Nat) (M : Mark) (S1 : List Bool)
  | hit (c : Bool) (G X : List Bool) (a : Nat) (p : List Op) (S R : List Bool) (e d : Nat) (F : List Bool) (q : List Op) (k : Nat) (M : Mark) (S1 : List Bool)
  | run (c : Bool) (G X : List Bool) (a : Nat) (p : List Op) (S R : List Bool) (o : Bool) (x : B) (e : Close)
  | sep (c : Bool) (G : List Bool) (a1 a3 : Nat) (R : List Bool) (o : Bool) (x : B) (e : Close)

/-- The tape; the list has the numbers of words of the blocks of the runs, Y stands behind the last cells. -/
def B.tape : B → List Nat → Tape → Tape
  | .lev c G .., _, Y => app (c :: G) Y
  | .ask c G .., _, Y => app (c :: G) Y
  | .hit c G .., ms, Y => app (c :: G) (rep (6 * ms.headD 0 + 7) [true] (app [false, true, false] Y))
  | .run c G _ _ _ _ _ _ x _, ms, Y => app (c :: G) (rep (6 * ms.headD 0 + 7) [true] (x.tape ms.tail Y))
  | .sep c G _ _ _ _ x _, ms, Y => app (c :: G) (rep (6 * ms.headD 0 + 7) [true] (x.tape ms.tail Y))

/-- The zeros that the head needs for the turn. -/
def B.a : B → Nat
  | .lev _ _ _ a .. => a
  | .ask _ _ _ _ _ a .. => a
  | .hit _ _ _ a .. => a
  | .run _ _ _ a .. => a
  | .sep _ _ a1 a3 .. => a1 + a3

/-- The packets until the digit counts, and the inert cells in front of it. -/
def B.c : B → Nat
  | .lev _ _ _ _ q _ _ _ => cost q
  | .ask _ _ _ _ _ _ q _ _ _ => cost q
  | .hit _ _ _ _ p _ _ _ _ _ q _ _ _ => cost p + 1 + cost q
  | .run _ _ _ _ p _ _ _ _ e => cost p + 1 + e.t.c e.q
  | .sep _ _ _ _ _ _ _ e => 0 + e.t.c e.q

def B.I : B → List Bool
  | .lev _ _ _ _ q _ _ _ => front q
  | .ask _ _ _ _ _ _ q _ _ _ => front q
  | .hit _ _ _ _ _ _ _ _ _ _ q _ _ _ => front q
  | .run _ _ _ _ _ _ _ _ _ e => e.t.I e.q
  | .sep _ _ _ _ _ _ _ e => e.t.I e.q

def B.M : B → Mark
  | .lev _ _ _ _ _ _ M _ => M
  | .ask _ _ _ _ _ _ _ _ M _ => M
  | .hit _ _ _ _ _ _ _ _ _ _ _ _ M _ => M
  | .run _ _ _ _ _ _ _ _ x e => e.t.M x.M
  | .sep _ _ _ _ _ _ x e => e.t.M x.M

/-- The words of the new level, if the certificate ends with one. -/
def B.base : B → Option Nat
  | .lev _ _ _ _ _ k _ _ => some k
  | .ask _ _ _ _ _ _ _ k _ _ => some k
  | .hit _ _ _ _ _ _ _ _ _ _ _ k _ _ => some k
  | .run _ _ _ _ _ _ _ _ _ e => e.t.base
  | .sep _ _ _ _ _ _ _ e => e.t.base

/-- For `conv`: the last window of the conversion asks for more than one packet only if two words u and the marker at digit 1 are left, and only for some markers M.
t: the packets that have come to the digit when the gap is almost full; k: the words of the level when it was new. -/
def Close.win (e : Close) (M : Mark) (k : Option Nat) (t : Nat) : Prop := match e.t with
  | .conv as _ _ _ _ _ _ _ _ _ | .over as _ _ _ _ _ _ _ _ _ _ _ => H60438.easy M = true ∨ ∃ k0, k = some k0 ∧
      ¬ ((2 * k0 + t + 3 * (e.as.length + sends e.q + as.length) - 2 * (e.as.sum + e.b + takes e.q + as.sum)) % 3 = 2 ∧
        (t + (e.as.length + sends e.q + as.length) + (2 * k0 + t + 3 * (e.as.length + sends e.q + as.length) - 2 * (e.as.sum + e.b + takes e.q + as.sum) - 4) / 3) % 4 = 1)
  | _ => True

/-- What `close_cnt` needs of k and R. -/
def Tail.win (q : List Op) (M : Mark) (k R : Nat) : Tail → Prop
  | .conv as _ _ _ _ _ _ _ _ _ | .over as _ _ _ _ _ _ _ _ _ _ _ => H60438.easy M = true ∨ ¬ ((k + 3 * (sends q + as.length) - 2 * (takes q + as.sum)) % 3 = 2 ∧ (R - (sends q + as.length) - (k + 3 * (sends q + as.length) - 2 * (takes q + as.sum) - 4) / 3) % 4 = 2)
  | _ => True

/-- Small numbers in the end of a gap: the bounds of `B.sound` hold for blocks of 3000 words. -/
def Close.small (e : Close) : Bool := decide (e.as.sum + e.b + takes e.q ≤ 700 ∧ e.as.length + sends e.q ≤ 900)

def zOf (o : Bool) : Nat := if o then 1 else 3

def hitOk (p : List Op) (X S R F : List Bool) (e d : Nat) : Bool := p.all quiet && levs p == 0 && exec p (X ++ Os e) == some (uL ++ S) && isA (lrun trans 20000 0 S pk .E) R &&
  isR (lrun trans 20000 0 (tens d) R .C) F && decide (e % 2 = 0 ∧ e / 2 + d ≤ 900)

/-- The checks at one node of the tree. -/
def B.here : B → Bool
  | .lev c G X a q k M S1 => runG .D 0 [] G (c :: Fz a) .E == some (tailD ++ X) && (Tail.lev k M S1).ok q X
  | .ask c G as b X a q k M S1 => runG .D b as G (c :: Fz a) .E == some (tailD ++ X) && (Tail.lev k M S1).ok q X
  | .hit c G X a p S R e d F q k M S1 => runG .D 0 [] G (c :: Fz a) .E == some (tailD ++ X) && hitOk p X S R F e d && q.all quiet && (Tail.lev k M S1).ok q (front p ++ F)
  | .run c G X a p S R o x e => runG .D 0 [] G (c :: Fz a) .E == some (tailD ++ X) && p.all quiet && levs p == 0 && exec p (X ++ Os 8) == some (uL ++ S) && isE (lrun trans 20000 0 S pk .E) R &&
      runG .D e.b e.as (tailD ++ x.I) (Fz (4 + zOf o) ++ R) .D == some e.F && e.small && e.t.ok e.q (front p ++ e.F) && decide (x.a = 20 ∧ x.c ≤ 1500) && e.t.easy x.M
  | .sep c G a1 a3 R o x e => isE (lrun trans 20000 0 G (c :: Fz a1) .E) R &&
      runG .D e.b e.as (tailD ++ x.I) (Fz (4 + zOf o) ++ (R ++ Fz a3)) .D == some (tailD ++ e.F) && e.small && e.t.ok e.q e.F && decide (x.a = 20 ∧ x.c ≤ 1500) && e.t.easy x.M

def B.sub : B → Option B
  | .run _ _ _ _ _ _ _ _ x _ => some x
  | .sep _ _ _ _ _ _ x _ => some x
  | _ => none

def B.ok : B → Bool
  | .run c G X a p S R o x e => (B.run c G X a p S R o x e).here && x.ok
  | .sep c G a1 a3 R o x e => (B.sep c G a1 a3 R o x e).here && x.ok
  | .lev c G X a q k M S1 => (B.lev c G X a q k M S1).here
  | .ask c G as b X a q k M S1 => (B.ask c G as b X a q k M S1).here
  | .hit c G X a p S R e d F q k M S1 => (B.hit c G X a p S R e d F q k M S1).here

/-- A tree is right if its first node and the tree behind it are.  So a part of several trees is checked once. -/
theorem B.step {b : B} (h : b.here = true) (hs : ∀ x, b.sub = some x → x.ok = true) : b.ok = true := by
  cases b with
  | run => simp only [B.ok, Bool.and_eq_true]; exact ⟨h, hs _ rfl⟩
  | sep => simp only [B.ok, Bool.and_eq_true]; exact ⟨h, hs _ rfl⟩
  | lev => exact h
  | ask => exact h
  | hit => exact h

/-- The blocks have 3000 words or more, and are even or odd as the certificate says. -/
def B.fits : B → List Nat → Prop
  | .lev .., _ => True
  | .ask .., _ => True
  | .hit .., ms => 3000 ≤ ms.headD 0
  | .run _ _ _ _ _ _ _ o x e, ms => 3000 ≤ ms.headD 0 ∧ ms.headD 0 % 2 = o.toNat ∧ x.fits ms.tail ∧ e.win x.M x.base (fill (ms.headD 0) - x.c)
  | .sep _ _ _ _ _ o x e, ms => 3000 ≤ ms.headD 0 ∧ ms.headD 0 % 2 = o.toNat ∧ x.fits ms.tail ∧ e.win x.M x.base (fill (ms.headD 0) + 2 - x.c)

/-- Twice the words that the digit can have when it starts to count. -/
def B.top : B → List Nat → Nat
  | .lev _ _ _ _ _ k _ _, _ => 2 * k
  | .ask _ _ _ _ _ _ _ k _ _, _ => 2 * k
  | .hit _ _ _ _ _ _ _ _ _ _ _ k _ _, _ => 2 * k
  | .run _ _ _ _ _ _ _ _ x e, ms => e.t.top (x.top ms.tail + fill (ms.headD 0) + 7000)
  | .sep _ _ _ _ _ _ x e, ms => e.t.top (x.top ms.tail + fill (ms.headD 0) + 7000)

/-- What is assumed: the tape Y answers the few packets of the first program, and the tape behind each new level answers as many packets as come to it (r / 4). -/
def B.ans : B → List Nat → Tape → Nat → Prop
  | b@(.lev _ _ _ a q k M _), ms, Y, r => (∃ Y1, RespP q Y Y1) ∧ Behind (b.tape ms Y) a (cost q) (front q) k M r
  | b@(.ask _ _ as d _ a q k M _), ms, Y, r => (∃ Y0 Y1, Resp as d Y Y0 ∧ RespP q Y0 Y1) ∧ Behind (b.tape ms Y) a (cost q) (front q) k M r
  | b@(.hit _ _ _ a p _ _ _ _ _ q k M _), ms, Y, r => Behind (b.tape ms Y) a (cost p + 1 + cost q) (front q) k M r
  | b@(.run _ _ _ a p _ _ _ x e), ms, Y, r => x.ans ms.tail Y (fill (ms.headD 0) + 1000 + e.t.want (x.top ms.tail + fill (ms.headD 0) + 7000) r) ∧
      e.t.behind (b.tape ms Y) a (cost p + 1) e.q r
  | b@(.sep _ _ a1 a3 _ _ x e), ms, Y, r => x.ans ms.tail Y (fill (ms.headD 0) + 1000 + e.t.want (x.top ms.tail + fill (ms.headD 0) + 7000) r) ∧
      e.t.behind (b.tape ms Y) (a1 + a3) 0 e.q r

/-! ## The certificates are right -/

theorem easy_window {M : Mark} (h : easy2 M = true) {Z : Tape} {k R : Nat} {Y : Tape} (hY : Has M Z k R Y) (hk : 4 ≤ k) (hk2 : k ≤ 6) (hR : 4 ≤ R) (h2 : easy M = true ∨ ¬ (k = 5 ∧ R % 4 = 2)) :
    ∃ lit X' as e Y', Y = app lit X' ∧ runS 0 as lit Z12 .D = some e ∧ Resp as 0 X' Y' := by
  obtain ⟨n, i, X', N, rfl, hi, hk', hR', hX⟩ := hY
  have hm : ((runS 0 [] (U n ++ M.dig i) Z12 .D).isSome || (runS 0 [1] (U n ++ M.dig i) Z12 .D).isSome) = true := by
    rcases h2 with h2 | h2
    · have hm : (n, i) ∈ [(2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 2)] := by
        have : n = 2 ∨ n = 3 := by omega
        rcases this with rfl | rfl
        · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> simp
        · have : i = 0 ∨ i = 2 := by omega
          rcases this with rfl | rfl <;> simp
      exact List.all_eq_true.mp h2 _ hm
    · have hm : (n, i) ∈ [(2, 0), (2, 2), (2, 3), (3, 0), (3, 2)] := by
        have : n = 2 ∨ n = 3 := by omega
        rcases this with rfl | rfl
        · have : i = 0 ∨ i = 2 ∨ i = 3 := by omega
          rcases this with rfl | rfl | rfl <;> simp
        · have : i = 0 ∨ i = 2 := by omega
          rcases this with rfl | rfl <;> simp
      exact List.all_eq_true.mp h _ hm
  have this := hm
  simp only [Bool.or_eq_true] at this
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  obtain ⟨X1, ⟨X2, e2, v2⟩, -⟩ := hX
  refine ⟨U n ++ M.dig i, X', ?_⟩
  rw [← app_app, app_U]
  rcases this with h | h
  · exact ⟨[], _, X', rfl, (Option.some_get h).symm, rfl⟩
  · exact ⟨[1], _, X1, rfl, (Option.some_get h).symm, X1, ⟨X2, e2, v2⟩, rfl⟩

/-- `any_stock` for a plan without levels. -/
theorem flat_stock {q : List Op} {S : List Bool} {at' : List Nat} {s F C : List Bool} {j : Nat} (h : (⟨q, .turn at' s F j C⟩ : Plan).ok S = true) (h0 : levs q = 0)
    {m : Nat} {Y Y1 Y2 Y3 Y4 : Tape} {lit e : List Bool} {as : List Nat} {b : Nat} (h1 : RespP q Y Y1) (h2 : Resp at' 0 Y1 Y2) (h3 : ConvT (m + j) Y2 (app lit Y3))
    (h4 : runS b as lit Z12 .D = some e) (h5 : Resp as b Y3 Y4) : Trips (cost q + 1) (app S Y) (app (front q) (app C (rep m wL (app e Y4)))) := by
  simp only [Plan.ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨k1, k2⟩, k3⟩ := h
  have v : V (app s Y1) (app C (rep m wL (app e Y4))) := by
    intro R
    obtain ⟨n1, s1⟩ := runF_sound _ _ _ _ _ k2 h2 R
    obtain ⟨n2, s2⟩ := h3.run (app F R)
    obtain ⟨n3, s3⟩ := runS_sound b as lit Z12 .D e h4 h5 (rep (m + j) cw (app F R))
    obtain ⟨n4, s4⟩ := cross_cw (m + j) (app e Y4) (app F R)
    unfold isR at k3; split at k3
    · rename_i n' l' hr
      obtain rfl := eq_of_beq k3
      have s5 := lrun_sound trans 20000 0 _ _ _ _ hr (rep m wL (app e Y4)) R
      rw [app_Wn, ← rep_add, Nat.add_comm j m] at s5
      exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s1 s2) s3) s4) s5⟩
    · cases k3
  have t := exec_flat _ _ _ k1 h0 h1
  rw [← app_app] at t
  exact Trips.add t (front_trips q k1 (Trips.one ⟨_, rfl, v⟩))

theorem exec_of {q : List Op} {S s D C : List Bool} {as : List Nat} {j : Nat} (h : (⟨q, .turn as s D j C⟩ : Plan).ok S = true) : exec q S = some (uL ++ s) := by
  simp only [Plan.ok, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1

theorem lprog_fars : ∀ (l : List LOp) {S S' : List Bool} {n n' v c : Nat}, lprog l S n = some (S', n', v, c) → c = lfars l
  | [], S, S', n, n', v, c, h => by simp only [lprog, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.2.2.symm
  | .run p a D b :: l, S, S', n, n', v, c, h => by
    unfold lprog at h
    split at h
    · obtain ⟨⟨x1, x2, x3, x4⟩, hx, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, -, -, rfl⟩ := h
      exact lprog_fars l hx
    · cases h
  | .far a Y ks D :: l, S, S', n, n', v, c, h => by
    unfold lprog at h
    obtain ⟨S0, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨⟨x1, x2, x3, x4⟩, hx, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, -, -, rfl⟩ := h
      rw [lprog_fars l hx]; rfl
    · cases h

/-- `lprog_cost` for a program that makes no new level. -/
theorem lprog_flat : ∀ (l : List LOp) {S S' : List Bool} {n n' c : Nat}, lprog l S n = some (S', n', 0, c) → ∀ (m : Nat) {B B' : Tape}, Fars c B B' →
    Trips (lcost l) (app S (rep (m + n) wL B)) (app (lfront l) (app S' (rep (m + n') wL B')))
  | [], S, S', n, n', c, h, m, B, B', hB => by
    simp only [lprog, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -, rfl⟩ := h
    cases hB; rfl
  | .run p a D b :: l, S, S', n, n', c, h, m, B, B', hB => by
    unfold lprog at h
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3⟩ := hc
      obtain ⟨⟨x1, x2, x3, x4⟩, hx, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, h4, rfl⟩ := h
      obtain ⟨h5, rfl⟩ : levs p = 0 ∧ x3 = 0 := by omega
      have k1 := exec_flat _ _ _ h3 h5 (quiet_resp _ h2 (rep (m + (n - a)) wL B))
      have k2 := front_trips p h3 (lprog_flat l hx m hB)
      rw [← app_app, ← app_app, app_Wn, app_Wn, ← rep_add, ← rep_add, show a + (m + (n - a)) = m + n by omega, show b + (m + (n - a)) = m + (n - a + b) by omega] at k1
      have k3 := Trips.add k1 k2
      simp only [lcost, h5, Nat.pow_zero, Nat.one_mul, lfront]
      rw [← app_app]; exact k3
    · cases h
  | .far a Y ks D :: l, S, S', n, n', c, h, m, B, B', hB => by
    unfold lprog at h
    obtain ⟨S0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3⟩ := hc
      obtain ⟨⟨x1, x2, x3, x4⟩, hx, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨B1, hB1, hB2⟩ := Fars.split hB
      refine Trips.add (Trips.one ⟨app S0 (rep (ks.sum + (m + (n - a - ks.sum))) wL B), ?_, fun R => ?_⟩) (lprog_flat l hx m hB2)
      · rw [app_app, ← splitPre_sound _ _ _ h0, ← app_app, app_Wn, ← rep_add]; congr 2; omega
      · obtain ⟨s1, e1⟩ := isA_sound h2 (rep (ks.sum + (m + (n - a - ks.sum))) wL B) R
        obtain ⟨s2, e2⟩ := bounce ks h3 (m + (n - a - ks.sum)) hB1 R
        rw [← app_app] at e1
        rw [show m + (n - a - ks.sum) + ks.length = m + (n - a - ks.sum + ks.length) by omega] at e2
        exact ⟨_, steps_seq trans e1 e2⟩
    · cases h

/-- The end of a certificate `run` or `sep`: the front S and a digit Y that has got its packets. -/
theorem close_cnt {q : List Op} {S : List Bool} {T : Tail} (h : T.ok q S = true) {M : Mark} (hM : M.ok = true) (hE : T.easy M = true) {A X Z Y : Tape} {a c k K R r : Nat} (hW : T.win q M k R) (hA : Arr A X a)
    (h0 : Trips c X (app S Y)) (hY : Has M Z k R Y) (hk : 2 * takes q + 1000 ≤ k) (hK : k + 3 * sends q + 1000 ≤ K) (hR : sends q + T.want K r ≤ R)
    (hB : T.behind A a c q r) :
    ∃ Z' k' R', (∀ k0, T.base = some k0 → k' = 2 * k0 ∧ R' % 4 = 3) ∧ k' ≤ T.top K ∧ (T.M M).ok = true ∧ 4 ≤ k' ∧ r ≤ R' ∧ Cnt (T.M M) Z' X (c + T.c q) k' R' (T.I q) := by
  obtain ⟨R1, rfl⟩ : ∃ R1, R = R1 + sends q := ⟨R - sends q, by omega⟩
  cases T with
  | calm =>
    obtain ⟨k', h1, h3, h2⟩ := calm_cnt h hM h0 hY (by omega)
    exact ⟨Z, k', R1, (fun _ h => nomatch h), by simp only [Tail.top]; omega, hM, h1, by simp only [Tail.want] at hR; omega, h2⟩
  | lev k1 M1 S1 =>
    obtain ⟨Y1, k2, r1, -, -⟩ := has_respP hM q hY (by omega)
    obtain ⟨Z', R', h9, h1, h2⟩ := lev_cnt h hA h0 r1 hB
    simp only [Tail.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨Z', 2 * k1, R', (fun k0 e => by simp only [Tail.base, Option.some.injEq] at e; subst e; exact ⟨rfl, h9⟩), Nat.le_refl _, h.1.2, by have := h.2; omega, h1, h2⟩
  | conv as s D j C w q2 k1 M1 S1 =>
    simp only [Tail.want] at hR
    simp only [Tail.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨l1, l2⟩, l3⟩, l4, l5, l6, l7⟩, l8⟩ := h
    obtain ⟨Y1, k2, r1, b1, e1⟩ := has_respP hM q hY (by omega)
    obtain ⟨R2, rfl⟩ : ∃ R2, R1 = R2 + as.length := ⟨R1 - as.length, by omega⟩
    obtain ⟨Y2, k3, r2, b2, e2⟩ := has_resp hM (b := 0) as b1 (by omega)
    obtain ⟨m, u, hu, u1, u2⟩ : ∃ m u, k3 = u + 3 * (w + m + j) ∧ 4 ≤ u ∧ u ≤ 6 := ⟨(k3 - 4) / 3 - w - j, (k3 - 4) % 3 + 4, by omega, by omega, by omega⟩
    obtain ⟨R3, rfl⟩ : ∃ R3, R2 = R3 + (w + m + j) := ⟨R2 - (w + m + j), by omega⟩
    rw [hu] at b2
    obtain ⟨Y3, c3, b3⟩ := has_conv hM (w + m + j) b2 u1
    obtain ⟨lit, X', as2, e, Y4, rfl, w1, w2⟩ := easy_window hE b3 u1 u2 (by omega) (by
      simp only [Tail.win] at hW
      refine hW.imp id fun hW h => hW ?_
      have g1 : k + 3 * (sends q + as.length) - 2 * (takes q + as.sum) = k3 := by omega
      rw [g1]
      omega)
    have t1 := Trips.add h0 (flat_stock l2 l1 r1 r2 c3 w1 w2)
    have e3 : app (front q) (app C (rep (w + m) wL (app e Y4))) = app (front q ++ (C ++ Wn w)) (rep m wL (app e Y4)) := by rw [← app_app, ← app_app, app_Wn, rep_add]
    rw [e3] at t1
    have l9 : (Tail.lev k1 M1 S1).ok q2 (front q ++ (C ++ Wn w)) = true := by simp only [Tail.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact l8
    simp only [Tail.behind, Tail.c, Tail.I] at hB ⊢
    rw [show c + (cost q + 1 + cost q2) = c + (cost q + 1) + cost q2 by omega] at hB ⊢
    obtain ⟨Z', R', h9, h1, h2⟩ := lev_cnt l9 hA t1 (quiet_resp q2 l3 _) hB
    exact ⟨Z', 2 * k1, R', (fun k0 e => by simp only [Tail.base, Option.some.injEq] at e; subst e; exact ⟨rfl, h9⟩), Nat.le_refl _, l8.1.2, by have := l8.2; omega, h1, h2⟩
  | over as s D j C l C2 w q2 k1 M1 S1 =>
    simp only [Tail.want] at hR
    simp only [Tail.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4, l5, l6, l7⟩, l8⟩, l10⟩ := h
    split at l10
    rotate_left
    · cases l10
    rename_i S' n v x hl
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at l10
    obtain ⟨⟨rfl, rfl⟩, l11⟩ := l10
    obtain rfl := lprog_fars l hl
    obtain ⟨Y1, k2, r1, b1, e1⟩ := has_respP hM q hY (by omega)
    obtain ⟨R2, rfl⟩ : ∃ R2, R1 = R2 + as.length := ⟨R1 - as.length, by omega⟩
    obtain ⟨Y2, k3, r2, b2, e2⟩ := has_resp hM (b := 0) as b1 (by omega)
    obtain ⟨m, u, hu, u1, u2⟩ : ∃ m u, k3 = u + 3 * (100 + m + j) ∧ 4 ≤ u ∧ u ≤ 6 := ⟨(k3 - 4) / 3 - 100 - j, (k3 - 4) % 3 + 4, by omega, by omega, by omega⟩
    obtain ⟨R3, rfl⟩ : ∃ R3, R2 = R3 + (100 + m + j) := ⟨R2 - (100 + m + j), by omega⟩
    rw [hu] at b2
    obtain ⟨Y3, c3, b3⟩ := has_conv hM (100 + m + j) b2 u1
    obtain ⟨lit, X', as2, e, Y4, rfl, w1, w2⟩ := easy_window hE b3 u1 u2 (by omega) (by
      simp only [Tail.win] at hW
      refine hW.imp id fun hW h => hW ?_
      have g1 : k + 3 * (sends q + as.length) - 2 * (takes q + as.sum) = k3 := by omega
      rw [g1]
      omega)
    have t1 := Trips.add h0 (flat_stock l2 l1 r1 r2 c3 w1 w2)
    obtain ⟨⟨B, hc⟩, hB⟩ : (∃ B, Fars (lfars l) (app e Y4) B) ∧ _ := ⟨hB.1 X _ _ hA t1, hB.2⟩
    have t2 := front_trips q (exec_of l2) (lprog_flat l hl m hc)
    rw [Nat.add_comm m 100] at t2
    have t1 := Trips.add t1 t2
    have e3 : app (front q) (app (lfront l) (app S' (rep (m + n) wL B))) = app ((front q ++ lfront l) ++ (S' ++ Wn w)) (rep (m + n - w) wL B) := by
      rw [← app_app, ← app_app, ← app_app, app_Wn, ← rep_add, show w + (m + n - w) = m + n by omega]
    rw [e3] at t1
    have l9 : (Tail.lev k1 M1 S1).ok q2 ((front q ++ lfront l) ++ (S' ++ Wn w)) = true := by simp only [Tail.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact l8
    simp only [Tail.c, Tail.I] at hB ⊢
    rw [show c + (cost q + 1 + (lcost l + cost q2)) = c + (cost q + 1) + lcost l + cost q2 by omega] at hB ⊢
    obtain ⟨Z', R', h9, h1, h2⟩ := lev_cnt l9 hA t1 (quiet_resp q2 l3 _) hB
    exact ⟨Z', 2 * k1, R', (fun k0 e => by simp only [Tail.base, Option.some.injEq] at e; subst e; exact ⟨rfl, h9⟩), Nat.le_refl _, l8.1.2, by have := l8.2; omega, h1, h2⟩

/-- A packet at the run of a block of m words, for the first gap or for a later one. -/
theorem run_pack {x : B} {e : Close} {S R : List Bool} {o : Bool} (h1 : isE (lrun trans 20000 0 S pk .E) R = true)
    (h2 : runG .D e.b e.as (tailD ++ x.I) (Fz (4 + zOf o) ++ R) .D = some e.F) (h3 : e.small = true) (hc : x.c ≤ 1500) {m : Nat} (hm : 3000 ≤ m) (ho : m % 2 = o.toNat)
    {A X Z : Tape} {M : Mark} {k r : Nat} (hM : M.ok = true) (hk : 4 ≤ k) (hr : fill m + 1000 ≤ r) (hA : Arr A X 20) (hX : Cnt M Z X x.c k r x.I) :
    ∃ Y k', V (app S (rep (6 * m - 1) [true] A)) (app e.F Y) ∧ Has M Z k' (r - fill m + x.c - e.as.length) Y ∧ k' + 2 * (e.as.sum + e.b) + x.c = k + fill m + 3 * e.as.length := by
  simp only [Close.small, decide_eq_true_eq] at h3
  have hf : 6 * m - 1 = 20 + (4 * fill m + 4 + zOf o) := by cases o <;> simp only [Bool.toNat_false, Bool.toNat_true] at ho <;> unfold fill zOf <;> simp <;> omega
  have f0 : 4000 ≤ fill m := by unfold fill; omega
  obtain ⟨Y1, t1, b1⟩ := hX (fill m - x.c) (by omega)
  rw [Nat.add_sub_cancel' (by omega)] at t1
  obtain ⟨Y2, k2, r2, b2, e2⟩ := has_resp hM (b := e.b) e.as (R := r - fill m + x.c - e.as.length) (by rwa [show r - fill m + x.c - e.as.length + e.as.length = r - (fill m - x.c) by omega]) (by omega)
  exact ⟨Y2, k2, by rw [hf]; exact erase_pack h1 h2 hA t1 r2, b2, by omega⟩

theorem sep_pack {x : B} {e : Close} {c : Bool} {G R : List Bool} {a1 a3 : Nat} {o : Bool} (h1 : isE (lrun trans 20000 0 G (c :: Fz a1) .E) R = true)
    (h2 : runG .D e.b e.as (tailD ++ x.I) (Fz (4 + zOf o) ++ (R ++ Fz a3)) .D = some (tailD ++ e.F)) (h3 : e.small = true) (hc : x.c ≤ 1500) {m : Nat} (hm : 3000 ≤ m) (ho : m % 2 = o.toNat)
    {A X Z : Tape} {M : Mark} {k r : Nat} (hM : M.ok = true) (hk : 4 ≤ k) (hr : fill m + 1000 ≤ r + 0) (_hr2 : e.as.length + 2 ≤ 1000) (hA : Arr A X 20) (hX : Cnt M Z X x.c k r x.I) :
    ∃ Y k', Arr (app (c :: G) (rep (6 * m + 7) [true] A)) (app e.F Y) (a1 + a3) ∧ Has M Z k' (r - (fill m + 2) + x.c - e.as.length) Y ∧ k' + 2 * (e.as.sum + e.b) + x.c = k + fill m + 2 + 3 * e.as.length := by
  simp only [Close.small, decide_eq_true_eq] at h3
  have hf : 6 * m + 7 = 20 + (4 * (fill m + 2) + 4 + zOf o) := by cases o <;> simp only [Bool.toNat_false, Bool.toNat_true] at ho <;> unfold fill zOf <;> simp <;> omega
  have f0 : 4000 ≤ fill m := by unfold fill; omega
  obtain ⟨Y1, t1, b1⟩ := hX (fill m + 2 - x.c) (by omega)
  rw [Nat.add_sub_cancel' (by omega)] at t1
  obtain ⟨Y2, k2, r2, b2, e2⟩ := has_resp hM (b := e.b) e.as (R := r - (fill m + 2) + x.c - e.as.length) (by rwa [show r - (fill m + 2) + x.c - e.as.length + e.as.length = r - (fill m + 2 - x.c) by omega]) (by omega)
  exact ⟨Y2, k2, by rw [hf]; exact arr_sep h1 h2 hA t1 r2, b2, by omega⟩

theorem win_of {e : Close} {M : Mark} {o : Option Nat} {t k R k' R' c : Nat} (h : e.win M o t) (hB : ∀ k0, o = some k0 → k = 2 * k0 ∧ R % 4 = 3)
    (h1 : k' + 2 * (e.as.sum + e.b) + c = k + (t + c) + 3 * e.as.length) (h2 : R' + t + e.as.length = R) (h3 : 4000 ≤ t + 1500)
    (h4 : e.as.sum + e.b + takes e.q ≤ 700) {K r : Nat} (_ : k' + 3 * sends e.q + 1000 ≤ K) (_ : sends e.q + e.t.want K r ≤ R') {S : List Bool} (h8 : e.t.ok e.q S = true) (h9 : 2 * takes e.q + 1000 ≤ k') : e.t.win e.q M k' R' := by
  unfold Close.win at h; unfold Tail.win
  cases e1 : e.t with
  | calm => trivial
  | lev => trivial
  | conv as s D j C w q2 k1 M1 S1 =>
    simp only [e1] at h ⊢
    rename_i h6 h7
    simp only [e1, Tail.want] at h7
    simp only [e1, Tail.ok, Bool.and_eq_true, decide_eq_true_eq] at h8
    have h12 := h8.1.2.2.2.2
    refine h.imp id fun ⟨k0, h14, h9⟩ h10 => h9 ?_
    obtain ⟨rfl, h11⟩ := hB k0 h14
    have g : 2 * k0 + t + 3 * (e.as.length + sends e.q + as.length) - 2 * (e.as.sum + e.b + takes e.q + as.sum) = k' + 3 * (sends e.q + as.length) - 2 * (takes e.q + as.sum) := by omega
    rw [g]
    omega
  | over as s D j C l C2 w q2 k1 M1 S1 =>
    simp only [e1] at h ⊢
    rename_i h6 h7
    simp only [e1, Tail.want] at h7
    simp only [e1, Tail.ok, Bool.and_eq_true, decide_eq_true_eq] at h8
    have h12 := h8.1.1.2.2.2.2
    refine h.imp id fun ⟨k0, h14, h9⟩ h10 => h9 ?_
    obtain ⟨rfl, h11⟩ := hB k0 h14
    have g : 2 * k0 + t + 3 * (e.as.length + sends e.q + as.length) - 2 * (e.as.sum + e.b + takes e.q + as.sum) = k' + 3 * (sends e.q + as.length) - 2 * (takes e.q + as.sum) := by omega
    rw [g]
    omega

/-- The packets of a quiet program in front of a run, and then one packet that comes back. -/
theorem run_front {p : List Op} {X S F : List Bool} {e j : Nat} {A Y : Tape} (h1 : p.all quiet = true) (h2 : levs p = 0) (h3 : exec p (X ++ Os e) = some (uL ++ S))
    (hv : V (app S (rep j [true] A)) (app F Y)) : Trips (cost p + 1) (app X (rep (e + j) [true] A)) (app (front p ++ F) Y) := by
  have a1 := exec_flat _ _ _ h3 h2 (quiet_resp _ h1 (rep j [true] A))
  rw [rep_add, ← app_ones, app_app, ← app_app (front p)]
  exact Trips.add a1 (front_trips p h3 (Trips.one ⟨_, (app_app ..).symm, hv⟩))

/-- **The tape behind an erased run counts on one digit.** -/
theorem B.sound : ∀ (b : B), b.ok = true → ∀ (ms : List Nat) (Y : Tape) (r : Nat), b.fits ms → b.ans ms Y r →
    ∃ X Z k R, (∀ k0, b.base = some k0 → k = 2 * k0 ∧ R % 4 = 3) ∧ k ≤ b.top ms ∧ b.M.ok = true ∧ 4 ≤ k ∧ r ≤ R ∧ Arr (b.tape ms Y) X b.a ∧ Cnt b.M Z X b.c k R b.I
  | .lev c G X a q k M S1, h, ms, Y, r, _, ⟨⟨Y1, h1⟩, hB⟩ => by
    simp only [B.ok, B.here, Bool.and_eq_true, beq_iff_eq] at h
    have hA := arr_turn h.1 Y
    obtain ⟨Z, R, h9, h2, h3⟩ := lev_cnt (c := 0) h.2 hA rfl h1 (by rw [Nat.zero_add]; exact hB)
    rw [Nat.zero_add] at h3
    have h4 := h.2
    simp only [Tail.ok, Bool.and_eq_true, decide_eq_true_eq] at h4
    exact ⟨_, Z, 2 * k, R, (fun k0 e => by simp only [B.base, Option.some.injEq] at e; subst e; exact ⟨rfl, h9⟩), Nat.le_refl _, h4.1.2, by have := h4.2; omega, h2, hA, h3⟩
  | .ask c G as b X a q k M S1, h, ms, Y, r, _, ⟨⟨Y0, Y1, h0, h1⟩, hB⟩ => by
    simp only [B.ok, B.here, Bool.and_eq_true, beq_iff_eq] at h
    have hA := arr_ask h.1 h0
    obtain ⟨Z, R, h9, h2, h3⟩ := lev_cnt (c := 0) h.2 hA rfl h1 (by rw [Nat.zero_add]; exact hB)
    rw [Nat.zero_add] at h3
    have h4 := h.2
    simp only [Tail.ok, Bool.and_eq_true, decide_eq_true_eq] at h4
    exact ⟨_, Z, 2 * k, R, (fun k0 e => by simp only [B.base, Option.some.injEq] at e; subst e; exact ⟨rfl, h9⟩), Nat.le_refl _, h4.1.2, by have := h4.2; omega, h2, hA, h3⟩
  | .hit c G X a p S R1 e d F q k M S1, h, ms, Y, r, hf, hB => by
    simp only [B.ok, B.here, hitOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, ⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6, p7⟩⟩, h3⟩, h4⟩ := h
    simp only [B.fits] at hf
    simp only [B.ans, B.tape] at hB ⊢
    have hA := arr_turn h1 (rep (6 * ms.headD 0 + 7) [true] (app [false, true, false] Y))
    obtain ⟨j, hj⟩ : ∃ j, 6 * ms.headD 0 + 7 = e + (2 * (d + j) + 3) := ⟨3 * ms.headD 0 + 2 - e / 2 - d, by omega⟩
    have t1 := run_front p1 p2 p3 (H60438.hit p4 p5 j Y)
    rw [← hj] at t1
    obtain ⟨Z, R, h9, h5, h6⟩ := lev_cnt (c := cost p + 1) h4 hA t1 (quiet_resp q h3 _) hB
    simp only [Tail.ok, Bool.and_eq_true, decide_eq_true_eq] at h4
    exact ⟨_, Z, 2 * k, R, (fun k0 e => by simp only [B.base, Option.some.injEq] at e; subst e; exact ⟨rfl, h9⟩), Nat.le_refl _, h4.1.2, by have := h4.2; omega, h5, hA, h6⟩
  | .run c G X a p S R1 o x e, h, ms, Y, r, ⟨f1, f2, f3, f4⟩, ⟨hx, hB⟩ => by
    simp only [B.ok, B.here, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, p1⟩, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩, p8, p9⟩, p10⟩, h9⟩ := h
    have hs := p6
    simp only [Close.small, decide_eq_true_eq] at hs
    have f0 : 4000 ≤ fill (ms.headD 0) := by unfold fill; omega
    obtain ⟨X1, Z, k, R, iB, i0, i1, i2, i3, i4, i5⟩ := x.sound h9 ms.tail Y _ f3 hx
    rw [p8] at i4
    obtain ⟨Y2, k2, v, b2, e2⟩ := run_pack p4 p5 p6 p9 f1 f2 i1 i2 (by omega) i4 i5
    have hA := arr_turn h1 (rep (6 * ms.headD 0 + 7) [true] (x.tape ms.tail Y))
    have t1 := run_front (e := 8) p1 p2 p3 v
    rw [show 8 + (6 * ms.headD 0 - 1) = 6 * ms.headD 0 + 7 by omega] at t1
    obtain ⟨Z', k', R', jB, j0, j1, j2, j3, j4⟩ := close_cnt (r := r) p7 i1 p10 (win_of (c := x.c) f4 iB (by omega) (by omega) (by omega) hs.1 (K := x.top ms.tail + fill (ms.headD 0) + 7000) (r := r) (by omega) (by omega) p7 (by omega)) hA t1 b2 (by omega) (K := x.top ms.tail + fill (ms.headD 0) + 7000) (by omega) (by omega) hB
    exact ⟨_, Z', k', R', jB, j0, j1, j2, j3, hA, j4⟩
  | .sep c G a1 a3 R1 o x e, h, ms, Y, r, ⟨f1, f2, f3, f4⟩, ⟨hx, hB⟩ => by
    simp only [B.ok, B.here, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨p4, p5⟩, p6⟩, p7⟩, p8, p9⟩, p10⟩, h9⟩ := h
    have hs := p6
    simp only [Close.small, decide_eq_true_eq] at hs
    have f0 : 4000 ≤ fill (ms.headD 0) := by unfold fill; omega
    obtain ⟨X1, Z, k, R, iB, i0, i1, i2, i3, i4, i5⟩ := x.sound h9 ms.tail Y _ f3 hx
    rw [p8] at i4
    obtain ⟨Y2, k2, hA, b2, e2⟩ := sep_pack p4 p5 p6 p9 f1 f2 i1 i2 (by omega) (by omega) i4 i5
    obtain ⟨Z', k', R', jB, j0, j1, j2, j3, j4⟩ := close_cnt (c := 0) (r := r) p7 i1 p10 (win_of (c := x.c) f4 iB (by omega) (by omega) (by omega) hs.1 (K := x.top ms.tail + fill (ms.headD 0) + 7000) (r := r) (by omega) (by omega) p7 (by omega)) hA rfl b2 (by omega) (K := x.top ms.tail + fill (ms.headD 0) + 7000) (by omega) (by omega) hB
    exact ⟨_, Z', k', R', jB, j0, j1, j2, j3, hA, j4⟩

/-! ## The erased run becomes a stock -/

/-- F, p, S, R: as in `ErC`; o: is the block of the run odd; x: the tape behind the run; v: the end of the packet, and the plan of the front that is then left of the gap. -/
structure MoreC where
  F : List Bool
  p : List Op
  S : List Bool
  R : List Bool
  o : Bool
  x : B
  v : Turn

def MoreC.here (C : MoreC) : Bool := C.p.all quiet && exec C.p (C.F ++ Os 8) == some (uL ++ C.S) && isE (lrun trans 20000 0 C.S pk .E) C.R && C.v.ok C.x.I C.R (zOf C.o) &&
  decide (C.v.words ≤ 700 ∧ C.v.sent ≤ 900 ∧ C.v.j ≤ 100 ∧ C.x.a = 20 ∧ C.x.c ≤ 1500)

def MoreC.ok (C : MoreC) : Bool := C.here && C.x.ok

theorem gap_cells {n : Nat} {o : Bool} (hn : 3000 ≤ n) (ho : n % 2 = o.toNat) : 6 * n + 7 = 8 + (20 + (4 * fill n + 4 + zOf o)) := by
  cases o <;> simp only [Bool.toNat_false, Bool.toNat_true] at ho <;> unfold fill zOf <;> simp <;> omega

/-- The packets until the new stock is there.  They do not depend on the blocks. -/
def MoreC.packets (C : MoreC) : Nat := cost C.p + 4 ^ levs C.p * (1 + (cost C.v.prog + 4 ^ levs C.v.prog))

/-- The packets (r / 4 of them) that the tape behind the digit must answer. -/
def MoreC.asks (C : MoreC) (n : Nat) (ms : List Nat) (r : Nat) : Prop := 4 * fill n + C.x.top ms + 12000 ≤ 3 * r

/-- **The erased run becomes a stock**, for a block of n words, and for any blocks ms of the other runs that belong to the certificate.  The stock has n / 2 - 1200 words or more. -/
theorem more_stock {C : MoreC} (h : C.ok = true) {n : Nat} (hn : 3000 ≤ n) (ho : n % 2 = C.o.toNat) {ms : List Nat} (hm : C.x.fits ms) {Y : Tape} {r : Nat} (hr : C.asks n ms r)
    (hY : C.x.ans ms Y r) :
    ∃ m k i X' N' Z, n ≤ 2 * m + 2400 ∧ i < 4 ∧ 4 ≤ 2 * k + i % 2 ∧ 2 * k + i % 2 ≤ 6 ∧ Trips N' X' Z ∧
      ∀ {as : List Nat} {b : Nat} {e : List Bool} {Y' : Tape}, runS b as (U k ++ C.x.M.dig i) Z12 .D = some e → Resp as b X' Y' →
        ∃ l f, Row l f ∧ Trips C.packets (app C.F (rep (6 * n + 7) [true] (C.x.tape ms Y))) (f (app C.v.C (rep m wL (app e Y')))) := by
  simp only [MoreC.ok, MoreC.here, Turn.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, v1, v2⟩, w1, w2, w3, w4, w5⟩, hx⟩ := h
  unfold MoreC.asks at hr
  unfold MoreC.packets
  obtain ⟨X, Z, k0, R, -, i0, i1, i2, i3, i4, i5⟩ := C.x.sound hx ms Y r hm hY
  rw [w4] at i4
  generalize C.v = v at *
  simp only [Turn.words, Turn.sent] at w1 w2
  have f0 : 4000 ≤ fill n ∧ 6 * n ≤ 4 * fill n + 29 := by unfold fill; omega
  have hf := gap_cells hn ho
  obtain ⟨t, ht⟩ : ∃ t, fill n = C.x.c + t := ⟨fill n - C.x.c, by omega⟩
  obtain ⟨m, q, hq, r1, r2⟩ : ∃ m q, k0 + t + 3 * (v.as.length + sends v.prog + v.at'.length) = 2 * (v.as.sum + v.b + takes v.prog + v.at'.sum) + 3 * (m + v.j) + q ∧ 4 ≤ q ∧ q ≤ 6 := by
    obtain ⟨u, hu⟩ : ∃ u, k0 + t + 3 * (v.as.length + sends v.prog + v.at'.length) = 2 * (v.as.sum + v.b + takes v.prog + v.at'.sum) + 3 * v.j + 4 + u :=
      ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
    exact ⟨u / 3, u % 3 + 4, by omega, by omega, by omega⟩
  obtain ⟨Rr, hR⟩ : ∃ Rr, R - t = Rr + (m + v.j) + v.at'.length + sends v.prog + v.as.length := ⟨R - t - ((m + v.j) + v.at'.length + sends v.prog + v.as.length), by omega⟩
  obtain ⟨Y1, c1, b1⟩ := i5 t (by omega)
  rw [hR] at b1
  obtain ⟨Y2, k2, c2, b2, e2⟩ := has_resp i1 (b := v.b) v.as b1 (by omega)
  obtain ⟨Y3, k3, c3, b3, e3⟩ := has_respP i1 v.prog b2 (by omega)
  obtain ⟨Y4, k4, c4, b4, e4⟩ := has_resp i1 (b := 0) v.at' b3 (by omega)
  obtain rfl : k4 = q + 3 * (m + v.j) := by omega
  obtain ⟨Y5, c5, b5⟩ := has_conv i1 (m + v.j) b4 r1
  obtain ⟨k, i, X', N', rfl, hi, hk5, hR5, hX⟩ := b5
  refine ⟨m, k, i, X', N', Z, by omega, hi, by omega, by omega, hX, fun {as b e Y'} d1 d2 => ?_⟩
  rw [← ht] at c1
  have a3 := erase_pack h3 v1 i4 c1 c2
  obtain ⟨f1, r3, k1⟩ := exec_cost _ _ _ h2 (quiet_resp _ h1 (rep (20 + (4 * fill n + 4 + zOf C.o)) [true] (C.x.tape ms Y)))
  have c5' : ConvT (m + v.j) Y4 (app (U k ++ C.x.M.dig i) X') := by rw [← app_app, app_U]; exact c5
  obtain ⟨f2, r4, k3⟩ := any_stock (P := v.plan) v2 rfl c3 c4 c5' d1 d2
  obtain ⟨f3, r5, k4⟩ := r3.trips (Trips.add (Trips.one ⟨_, (app_app ..).symm, a3⟩) k3)
  refine ⟨_, _, r5.comp r4, ?_⟩
  rw [hf, rep_add, ← app_ones, app_app]
  exact Trips.add k1 k4

/-- The last window of the conversion is one of the three kinds of `window`. -/
def MoreC.fine (C : MoreC) : Bool := [(2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 2)].all (fun x => winOk C.x.M x.1 x.2)

/-- **And the new stock lasts** (`slow_life`).  as, b: what the last window of the conversion asks for. -/
theorem more_lasts {C : MoreC} {l : List LOp} (h : (C.ok && C.fine && slowP l C.v.C) = true) {n : Nat} (hn : 3000 ≤ n) (ho : n % 2 = C.o.toNat) {ms : List Nat} (hm : C.x.fits ms) {Y : Tape} {r0 : Nat}
    (hr : C.asks n ms r0) (hY : C.x.ans ms Y r0) :
    ∃ m k i X' N' Z as b e, n ≤ 2 * m + 2400 ∧ Trips N' X' Z ∧ runS b as (U k ++ C.x.M.dig i) Z12 .D = some e ∧ ((as = [] ∧ b = 0) ∨ (as = [1] ∧ b = 0) ∨ (as = [2] ∧ b = 2)) ∧
      ∃ (X : List Bool) (n0 w c p q g : Nat), 0 < p ∧ q ≤ 7 * p ∧ ∀ {Y' A : Tape}, Resp as b X' Y' → ∀ r m', q * r + m' + n0 = m → Fars (c + g * r) (app e Y') A →
        ∃ t f v, 4 ^ (p * r) ≤ 256 * t + 1 ∧ p * r ≤ v ∧ Row v f ∧
          Trips (C.packets + t) (app C.F (rep (6 * n + 7) [true] (C.x.tape ms Y))) (f (app X (rep (m' + w) wL A))) := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, k, i, X', N', Z, a1, a2, a3, a4, a5, H⟩ := more_stock h1 hn ho hm hr hY
  obtain ⟨X, n0, w, v, c, p, q, g, hp, hq, K⟩ := slow_life h3
  obtain ⟨as, b, e, e1, e2⟩ := window h2 a2 a3 a4
  refine ⟨m, k, i, X', N', Z, as, b, e, a1, a5, e1, e2, X, n0, w, c, p, q, g, hp, hq, fun d2 r m' hm hB => ?_⟩
  obtain ⟨l1, f1, r1, k1⟩ := H e1 d2
  obtain ⟨t, f2, b1, r2, k2⟩ := K r m' hB
  rw [hm] at k2
  obtain ⟨f3, r3, k3⟩ := r1.trips k2
  exact ⟨4 ^ l1 * t, _, _, Nat.le_trans b1 (Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.one_le_pow l1 4 (by decide))))), by omega, r3.comp r2, Trips.add k1 k3⟩

/-! ## Two more kinds of rounds

At two gaps (405 and 818) the string next to the new stock does not come to one of the two slow rounds. -/

theorem blk_trips (n : Nat) : ∀ {t : Nat} {X X' : Tape}, Trips t X X' → Trips t (rep n uL X) (rep n uL X')
  | 0, _, _, h => by cases h; rfl
  | _ + 1, _, _, ⟨_, ⟨X1, e, hv⟩, h⟩ => ⟨_, ⟨rep n uL X1, by rw [e, rep_app_comm]; rfl, V.blk n hv⟩, blk_trips n h⟩

/-- **The third kind.**  Words u and then the string T stand next to the stock.  Three packets stay in the first words of the stock and leave uL ++ D, the fourth one carries Y over the stock.  Then the stock
has all its words again, and there are two more words u. -/
structure Third where
  T : List Bool
  D : List Bool
  Y : List Bool

def Third.ok (K : Third) : Bool := exec [.go [] 0, .go [] 0, .go [] 0] ((U 2 ++ K.T) ++ Wn 14) == some ((uL ++ K.D) ++ Wn 13) && isA (lrun trans 20000 0 K.D pk .E) (cA ++ K.Y) &&
  bnc [0] K.Y == some (U 4 ++ K.T)

theorem round3 {K : Third} (h : K.ok = true) {B B' : Tape} (hB : Far B B') (m : Nat) : Trips 4 (app (U 2 ++ K.T) (rep (14 + m) wL B)) (app (U 4 ++ K.T) (rep (14 + m) wL B')) := by
  simp only [Third.ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have a := exec_flat _ _ _ h1 rfl (quiet_resp _ (by decide) (rep m wL B))
  rw [← app_app, ← app_app (uL ++ _), app_Wn, app_Wn, ← rep_add, ← rep_add] at a
  refine Trips.add (a := 3) a (Trips.one ⟨_, (app_app ..).symm, fun R => ?_⟩)
  obtain ⟨s1, e1⟩ := isA_sound h2 (rep (13 + m) wL B) R
  obtain ⟨s2, e2⟩ := bounce [0] h3 (13 + m) (B' := B') ⟨B', hB, rfl⟩ R
  rw [← app_app] at e1
  rw [show [0].sum + (13 + m) = 13 + m by simp, show 13 + m + [0].length = 14 + m by simp; omega] at e2
  exact ⟨_, steps_seq trans e1 e2⟩

theorem u_front (k : Nat) (T : List Bool) (X : Tape) : app (U (k + 2) ++ T) X = rep k uL (app (U 2 ++ T) X) := by rw [← app_app, ← app_app, app_U, app_U, ← rep_add]

/-- **A stock of the third kind is never used up**: after 4 r packets it still has all its words, if the tape behind it answers r crossings.  So string and stock together are like one more digit: they let one
packet of four through. -/
theorem third_lasts {K : Third} (h : K.ok = true) {M : Nat} (hM : 14 ≤ M) : ∀ (r : Nat) {B B' : Tape}, Fars r B B' →
    Trips (4 * r) (app (U 2 ++ K.T) (rep M wL B)) (rep (2 * r) uL (app (U 2 ++ K.T) (rep M wL B')))
  | 0, _, _, h => by cases h; rfl
  | r + 1, B, B', ⟨B1, h1, h2⟩ => by
    obtain ⟨m, rfl⟩ : ∃ m, M = 14 + m := ⟨M - 14, by omega⟩
    have a := round3 h h1 m
    have b := blk_trips 2 (third_lasts h hM r h2)
    generalize rep (14 + m) wL B = S0 at *
    generalize rep (14 + m) wL B1 = S1 at *
    generalize rep (14 + m) wL B' = S2 at *
    rw [u_front 2] at a
    rw [← rep_add, show 2 + 2 * r = 2 * (r + 1) by omega] at b
    rw [show 4 * (r + 1) = 4 + 4 * r by omega]
    exact Trips.add a b

/-- The program l takes the string C next to the stock to k + 2 words u and T. -/
def Third.from (K : Third) (l : List LOp) (C : List Bool) (k : Nat) : Bool := K.ok && match lprog l C 200 with
  | some (S, n, _, _) => S == U (k + 2) ++ K.T && decide (14 ≤ n)
  | none => false

theorem third_life {K : Third} {l : List LOp} {C : List Bool} {k : Nat} (h : K.from l C k = true) : ∃ n v c, 14 ≤ n ∧ ∀ (r m : Nat) {B B' : Tape}, Fars (c + r) B B' →
    ∃ t f, r ≤ t ∧ Row v f ∧ Trips t (app C (rep (m + 200) wL B)) (f (rep (k + 2 * r) uL (app (U 2 ++ K.T) (rep (m + n) wL B')))) := by
  simp only [Third.from, Bool.and_eq_true] at h
  obtain ⟨h0, h⟩ := h
  split at h
  · rename_i S n v c e
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, hn⟩ := h
    refine ⟨n, v, c, hn, fun r m B B' hB => ?_⟩
    obtain ⟨B1, h1, h2⟩ := Fars.split hB
    obtain ⟨t1, f1, r1, k1⟩ := lprog_sound l e m h1
    have k2 := blk_trips k (third_lasts h0 (M := m + n) (by omega) r h2)
    generalize rep (m + n) wL B1 = S1 at *
    rw [u_front] at k1
    rw [← rep_add] at k2
    obtain ⟨f3, r3, k3⟩ := r1.trips k2
    exact ⟨_, _, by have := Nat.mul_le_mul (Nat.one_le_pow v 4 (by decide)) (Nat.le_refl (4 * r)); omega, r3, Trips.add k1 k3⟩
  · cases h

/-! The other one is a steady round, as in Steady.lean: no new level, and every round takes the same number of packets and of words.  Such a stock is used up fast. -/

/-- The program l0 takes the string C next to the stock to S and makes v new levels.  The program l takes S back to S, uses q words of the stock and crosses it c times. -/
def fastP (l0 l : List LOp) (C S : List Bool) (v q c : Nat) : Bool := (match lprog l S 200 with | some (S', n, w, c') => S' == S && n + q == 200 && w == 0 && c' == c | none => false) &&
  (match lprog l0 C 200 with | some (S', n, w, _) => S' == S && w == v && decide (n ≤ 200) | none => false)

/-- **A stock with steady rounds is used up fast**: r rounds take `lcost l * r` packets behind the v new levels, and q r words. -/
theorem fast_life {l0 l : List LOp} {C S : List Bool} {v q c : Nat} (h : fastP l0 l C S v q c = true) : ∃ n c0, ∀ (r m : Nat) {B B' : Tape}, Fars (c0 + c * r) B B' →
    ∃ f, Row v f ∧ Trips (lcost l0 + 4 ^ v * (lcost l * r)) (app C (rep (q * r + (m + 400)) wL B)) (f (app S (rep (m + n) wL B'))) := by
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
        rw [Nat.mul_succ (lcost l), Nat.add_comm (lcost l * r), ← Nat.add_assoc]
        rw [Nat.pow_zero, Nat.one_mul] at k3
        exact Trips.add k1 k3
    split at h2
    · rename_i S2 n2 w2 c2 e2
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
      obtain ⟨⟨rfl, rfl⟩, -⟩ := h2
      refine ⟨200 + n2, c2, fun r m B B' hB => ?_⟩
      obtain ⟨B1, h3, h4⟩ := Fars.split hB
      obtain ⟨f1, r1, k1⟩ := lprog_cost l0 e2 (q * r + (m + 200)) h3
      obtain ⟨f2, r2, k2⟩ := H r (m + n2) h4
      rw [show q * r + (m + 200) + 200 = q * r + (m + 400) by omega, show q * r + (m + 200) + n2 = q * r + (m + n2 + 200) by omega] at k1
      obtain ⟨f3, r3, k3⟩ := r1.trips k2
      exact ⟨_, r3.comp r2, by rw [show m + (200 + n2) = m + n2 + 200 by omega]; exact Trips.add k1 k3⟩
    · cases h2
  · cases h1

/-- How the new stock is used, with the programs. -/
inductive Kind where
  | slow (l : List LOp)
  | third (K : Third) (l : List LOp) (k : Nat)
  | fast (l0 l : List LOp) (S : List Bool) (v q c : Nat)

def Kind.ok (C : List Bool) : Kind → Bool
  | .slow l => slowP l C
  | .third K l k => K.from l C k
  | .fast l0 l S v q c => fastP l0 l C S v q c

/-! ## The lengths for which a certificate holds -/

/-- As `B.fits`, without the condition `Close.win` on the last window of a conversion. -/
def B.good : B → List Nat → Prop
  | .lev .., _ => True
  | .ask .., _ => True
  | .hit .., ms => 3000 ≤ ms.headD 0
  | .run _ _ _ _ _ _ _ o x _, ms => 3000 ≤ ms.headD 0 ∧ ms.headD 0 % 2 = o.toNat ∧ x.good ms.tail
  | .sep _ _ _ _ _ o x _, ms => 3000 ≤ ms.headD 0 ∧ ms.headD 0 % 2 = o.toNat ∧ x.good ms.tail

/-- The packets and the words of a conversion: the numbers in `Close.win`. -/
def Close.nums (e : Close) : Nat × Nat := match e.t with
  | .conv as _ _ _ _ _ _ _ _ _ | .over as _ _ _ _ _ _ _ _ _ _ _ => (e.as.length + sends e.q + as.length, e.as.sum + e.b + takes e.q + as.sum)
  | _ => (0, 0)

/-- Of the block lengths modulo 24, those that are odd or even as o says and for which the last window is the bad one. -/
def Close.never (e : Close) (M : Mark) (k : Option Nat) (o : Bool) (d c : Nat) : Bool := match e.t with
  | .conv .. | .over .. => easy M || match k with
    | some k0 => decide (d ≤ 2 ∧ c ≤ 1500 ∧ e.nums.2 ≤ 990) && (List.range 24).all fun u => u % 2 != o.toNat ||
        !((2 * k0 + (fill (2400 + u) + d - c) + 3 * e.nums.1 - 2 * e.nums.2) % 3 == 2 &&
          ((fill (2400 + u) + d - c) + e.nums.1 + (2 * k0 + (fill (2400 + u) + d - c) + 3 * e.nums.1 - 2 * e.nums.2 - 4) / 3) % 4 == 1)
    | none => false
  | _ => true

theorem never_win {e : Close} {M : Mark} {k : Option Nat} {o : Bool} {d c m : Nat} (h : e.never M k o d c = true) (hm : 3000 ≤ m) (ho : m % 2 = o.toNat) : e.win M k (fill m + d - c) := by
  unfold Close.never at h
  unfold Close.win
  cases e1 : e.t with
  | calm => trivial
  | lev => trivial
  | conv as s D j C w q2 k1 M1 S1 =>
    simp only [e1, Bool.or_eq_true] at h ⊢
    refine h.imp id fun h => ?_
    cases k with
    | none => cases h
    | some k0 =>
      refine ⟨k0, rfl, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
      have h5 := List.all_eq_true.mp h4 (m % 24) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
      have e2 : (m % 24 % 2 != o.toNat) = false := by rw [bne_eq_false_iff_eq]; omega
      rw [e2, Bool.false_or, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne] at h5
      have e3 : e.nums = (e.as.length + sends e.q + as.length, e.as.sum + e.b + takes e.q + as.sum) := by simp only [Close.nums, e1]
      rw [e3] at h5 h3
      simp only at h5 h3
      generalize e.as.length + sends e.q + as.length = n at *
      generalize e.as.sum + e.b + takes e.q + as.sum = w at *
      obtain ⟨a, ha⟩ : ∃ a, m = 2400 + m % 24 + 24 * a := ⟨m / 24 - 100, by omega⟩
      have h8 : fill m = fill (2400 + m % 24) + 36 * a := by unfold fill; omega
      have h9 : 3500 ≤ fill (2400 + m % 24) := by unfold fill; omega
      rw [h8]
      generalize fill (2400 + m % 24) = F at *
      obtain ⟨T, hT⟩ : ∃ T, F + d = T + c := ⟨F + d - c, by omega⟩
      rw [show F + d - c = T by omega] at h5
      rw [show F + 36 * a + d - c = T + 36 * a by omega]
      obtain ⟨K, hK⟩ : ∃ K, 2 * k0 + T + 3 * n = K + 4 + 2 * w := ⟨2 * k0 + T + 3 * n - 2 * w - 4, by omega⟩
      rw [show 2 * k0 + T + 3 * n - 2 * w = K + 4 by omega, Nat.add_sub_cancel] at h5
      rw [show 2 * k0 + (T + 36 * a) + 3 * n - 2 * w = K + 36 * a + 4 by omega, Nat.add_sub_cancel]
      rintro ⟨h6, h7⟩
      omega
  | over as s D j C l C2 w q2 k1 M1 S1 =>
    simp only [e1, Bool.or_eq_true] at h ⊢
    refine h.imp id fun h => ?_
    cases k with
    | none => cases h
    | some k0 =>
      refine ⟨k0, rfl, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
      have h5 := List.all_eq_true.mp h4 (m % 24) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
      have e2 : (m % 24 % 2 != o.toNat) = false := by rw [bne_eq_false_iff_eq]; omega
      rw [e2, Bool.false_or, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne] at h5
      have e3 : e.nums = (e.as.length + sends e.q + as.length, e.as.sum + e.b + takes e.q + as.sum) := by simp only [Close.nums, e1]
      rw [e3] at h5 h3
      simp only at h5 h3
      generalize e.as.length + sends e.q + as.length = n at *
      generalize e.as.sum + e.b + takes e.q + as.sum = w at *
      obtain ⟨a, ha⟩ : ∃ a, m = 2400 + m % 24 + 24 * a := ⟨m / 24 - 100, by omega⟩
      have h8 : fill m = fill (2400 + m % 24) + 36 * a := by unfold fill; omega
      have h9 : 3500 ≤ fill (2400 + m % 24) := by unfold fill; omega
      rw [h8]
      generalize fill (2400 + m % 24) = F at *
      obtain ⟨T, hT⟩ : ∃ T, F + d = T + c := ⟨F + d - c, by omega⟩
      rw [show F + d - c = T by omega] at h5
      rw [show F + 36 * a + d - c = T + 36 * a by omega]
      obtain ⟨K, hK⟩ : ∃ K, 2 * k0 + T + 3 * n = K + 4 + 2 * w := ⟨2 * k0 + T + 3 * n - 2 * w - 4, by omega⟩
      rw [show 2 * k0 + T + 3 * n - 2 * w = K + 4 by omega, Nat.add_sub_cancel] at h5
      rw [show 2 * k0 + (T + 36 * a) + 3 * n - 2 * w = K + 36 * a + 4 by omega, Nat.add_sub_cancel]
      rintro ⟨h6, h7⟩
      omega

def B.never : B → Bool
  | .lev .. => true
  | .ask .. => true
  | .hit .. => true
  | .run _ _ _ _ _ _ _ o x e => x.never && e.never x.M x.base o 0 x.c
  | .sep _ _ _ _ _ o x e => x.never && e.never x.M x.base o 2 x.c

theorem B.good_fits : ∀ (b : B), b.never = true → ∀ (ms : List Nat), b.good ms → b.fits ms
  | .lev .., _, _, _ => trivial
  | .ask .., _, _, _ => trivial
  | .hit .., _, _, h => h
  | .run _ _ _ _ _ _ _ o x e, h, ms, ⟨h1, h2, h3⟩ => by
    simp only [B.never, Bool.and_eq_true] at h
    exact ⟨h1, h2, x.good_fits h.1 _ h3, never_win h.2 h1 h2⟩
  | .sep _ _ _ _ _ o x e, h, ms, ⟨h1, h2, h3⟩ => by
    simp only [B.never, Bool.and_eq_true] at h
    exact ⟨h1, h2, x.good_fits h.1 _ h3, never_win h.2 h1 h2⟩

theorem more_step {C : MoreC} {K : Kind} (h : (C.here && C.fine && K.ok C.v.C && C.x.never) = true) (hx : C.x.ok = true) : (C.ok && C.fine && K.ok C.v.C && C.x.never) = true := by
  simp only [MoreC.ok, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1, hx⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

end H60438

#print axioms H60438.B.sound
#print axioms H60438.more_stock
#print axioms H60438.more_lasts
#print axioms H60438.third_life
#print axioms H60438.fast_life
