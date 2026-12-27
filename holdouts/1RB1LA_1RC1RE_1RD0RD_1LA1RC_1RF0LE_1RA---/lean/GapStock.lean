import AnyStock
import Collapse
import GapMoves

/-!
# How a gap becomes a stock: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written; the ways over the strings K and I5 and the records are read off exact runs, and Lean checks them (`ways_ok`, `gapEnds_ok`).

In a gap a checkpoint moves four cells to the right with every packet.  At the string K (or I5) behind the gap the head comes out in state E, if
4 or 6 cells are left there.  The sweep it starts erases the blocks behind the string and turns, so that a new gap is left where they stood.  The
packets that follow use up a short string right of the last block, as at the end of a stock.  Then that block is turned into a stock.

* `cost`, `end_cost`: how many packets a list of carries, and a whole record, needs.
* `gap_trip`, `gap_trips`: packets in a gap, whatever stands behind it.
* `Way.ok`: the check of a way over a string, up to the first checkpoint in the new gap.
* `way_over`: the way over the string and the sweep behind it, for every row and every tape on the left.
* `gap_stock`: the rule, for every distance, every block length and every tape on the left that answers the packets.
* `gap_stock_counter`: the same over a counter on the left, for the five records.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 40000

/-! ## Counting packets -/

/-- The packets that a list of carries needs. -/
def cost : List Op → Nat
  | [] => 0
  | .go _ _ :: p => cost p + 1
  | .lev _ _ :: p => 4 * cost p
  | .ink _ _ :: p => cost p

theorem exec_cost : ∀ (p : List Op) (s s' : List Bool), exec p s = some s' → ∀ {Y Y' : Tape}, RespP p Y Y' →
    ∃ f, Row (levs p) f ∧ Trips (cost p) (app s Y) (f (app s' Y'))
  | [], s, s', h, Y, Y', hy => by
    simp only [exec, Option.some.injEq] at h; subst h
    have hy : Y = Y' := hy
    subst hy; exact ⟨id, .nil, rfl⟩
  | .go as b :: p, s, s', h, Y, Y', ⟨Y1, h1, hy⟩ => by
    obtain ⟨s1, e1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s2, e2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f, hf, ht⟩ := exec_cost p s2 s' h hy
    refine ⟨f, hf, _, ⟨app s1 Y, ?_, carry e2 h1⟩, ht⟩
    rw [splitPre_sound _ _ _ e1, app_app]
  | .lev k M :: p, s, s', h, Y, Y', hy => by
    simp only [exec] at h
    split at h
    · rename_i hk
      obtain ⟨s1, e1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨f, hf, ht⟩ := exec_cost p s1 s' h hy
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.1
      obtain ⟨n', h2⟩ := M.level hk.2 n ht
      refine ⟨_, .lev M hk.2 n' hf, ?_⟩
      rw [splitPre_sound _ _ _ e1, ← app_app, ← app_app, app_U]; exact h2
    · cases h
  | .ink k I :: p, s, s', h, Y, Y', hy => by
    simp only [exec] at h
    split at h
    · rename_i hk
      obtain ⟨s1, e1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨f, hf, ht⟩ := exec_cost p s1 s' h hy
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.1
      refine ⟨_, .ink I hk.2 n hf, ?_⟩
      rw [splitPre_sound _ _ _ e1, ← app_app, ← app_app, app_U]; exact Trips.ink hk.2 n ht
    · cases h

/-- The packets that a whole record needs. -/
def EndData.packets (E : EndData) : Nat := cost E.progA + 4 ^ levs E.progA * (1 + cost E.progC)

/-- **The end of a record with its number of packets.** `stock_end_from` with the exact count. -/
theorem end_cost (E : EndData) {S : List Bool} (hE : E.okFrom S = true) {m : Nat} {Y Y1 Y2 Y3 Y4 : Tape} {lit e : List Bool} {as : List Nat} {b : Nat}
    (h0 : RespP E.progA Y Y1) (h1 : Take 1 Y1 Y2) (h2 : ConvT (m + E.used) Y2 (app lit Y3))
    (h3 : runS b as lit Z12 .D = some e) (h4 : Resp as b Y3 Y4) :
    ∃ f, Row (levs E.progA + levs E.progC) f ∧ Trips E.packets (app S Y) (f (app E.fin (rep m wL (app e Y4)))) := by
  have c := E.turn hE h1 h2 h3 h4
  simp only [EndData.okFrom, Bool.and_eq_true, beq_iff_eq] at hE
  obtain ⟨⟨⟨⟨⟨kA, -⟩, -⟩, kC⟩, kq⟩, -⟩ := hE
  obtain ⟨f1, r1, k1⟩ := exec_cost _ _ _ kA h0
  obtain ⟨f2, r2, k2⟩ := exec_cost _ _ _ kC (quiet_resp _ kq (rep m wL (app e Y4)))
  have k3 := Trips.add (Trips.one ⟨_, (app_app _ _ _).symm, c⟩) k2
  obtain ⟨f3, r3, k4⟩ := r1.trips k3
  exact ⟨_, r3.comp r2, Trips.add k1 k4⟩

/-! ## Packets in a gap with marks behind it -/

/-- A packet in a gap needs four of its cells. -/
theorem gap_trip {X X' : Tape} (h : W X X') (z : Nat) (R : Tape) : ∃ s,
    1 ≤ s ∧ steps s ⟨app tailD X, z1 (8 + z) R, .D⟩ = some ⟨app tailD X', z1 (4 + z) R, .D⟩ := by
  obtain ⟨X1, rfl, hv⟩ := h
  rw [← z1_add, ← z1_add]
  have h1 := dstart X1 (z1 z R)
  obtain ⟨s, h2⟩ := hv (app [true, true, true, true, true, true, true, false, false, false, false, false, false, false] (z1 z R))
  have h3 := dfinish X' (z1 4 (z1 z R))
  exact ⟨34 + s + 24, by omega, steps_seq trans (steps_seq trans h1 h2) h3⟩

theorem gap_trips : ∀ {t : Nat} {X X' : Tape}, Trips t X X' → ∀ (z : Nat) (R : Tape), ∃ s,
    t ≤ s ∧ steps s ⟨app tailD X, z1 (4 * t + 4 + z) R, .D⟩ = some ⟨app tailD X', z1 (4 + z) R, .D⟩
  | 0, X, X', h, z, R => by cases h; exact ⟨0, Nat.le_refl _, by rw [Nat.mul_zero, Nat.zero_add]; rfl⟩
  | t + 1, X, X', ⟨Y, hw, h⟩, z, R => by
    obtain ⟨s1, l1, h1⟩ := gap_trip hw (4 * t + z) R
    obtain ⟨s2, l2, h2⟩ := gap_trips h z R
    rw [show 4 + (4 * t + z) = 4 * t + 4 + z by omega] at h1
    rw [show 4 * (t + 1) + 4 + z = 8 + (4 * t + z) by omega]
    exact ⟨s1 + s2, by omega, steps_seq trans h1 h2⟩

/-! ## The records -/

/-- n blank cells as a list. -/
def Fz : Nat → List Bool
  | 0 => []
  | n + 1 => false :: Fz n

theorem app_Fz (n : Nat) (T : Tape) : app (Fz n) T = z1 n T := by
  induction n with
  | zero => rfl
  | succ n ih => show cons false (app (Fz n) T) = cons false (z1 n T); rw [ih]

/-- The marks that a swept marker leaves. -/
def mk27 : List Bool := [true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, false, false, false,
  false, false, true, true, true, true, true, true, true]

/-- A way over a string `str`, `dist` cells right of a checkpoint: the words the left part gives for each packet that leaves on the way, the
string `left` that the head leaves behind it when it is out in E, and the string `start` at the first checkpoint in the new gap. -/
structure Way where
  (dist : Nat) (str : List Bool) (as : List Nat) (left start : List Bool)

def exitsR (o : Option (LR St)) (l : List Bool) (q : St) : Bool := match o with
  | some (.exR _ l' q') => l' == l && q' == q
  | _ => false

theorem exitsR_sound {l r l' : List Bool} {q q' : St} (h : exitsR (lrun trans 20000 0 l r q) l' q' = true) (L R : Tape) :
    ∃ s, steps s ⟨app l L, app r R, q⟩ = some ⟨app l' L, R, q'⟩ := by
  unfold exitsR at h; split at h
  · rename_i n l1 q1 e
    rw [Bool.and_eq_true] at h
    have h1 := eq_of_beq h.1; have h2 := eq_of_beq h.2
    subst h1; subst h2
    exact ⟨_, lrun_sound trans 20000 0 _ _ _ _ e L R⟩
  · cases h

/-- The check of a way: over the string, and the first moves after the sweep. -/
def Way.ok (G : Way) : Bool :=
  runG .E 0 G.as tailD (Fz G.dist ++ (G.str ++ vR)) .D == some ([true, true, true, false, true] ++ G.left) &&
  exitsR (lrun trans 20000 0 G.left (true :: (Fz 9 ++ (mk27 ++ Fz 3))) .E) (tailD ++ G.start) .D

/-- **Over the string and back.**  A row follows the string, its first block has k + 3 words, and it ends where a sweep turns.  The row is erased
up to that place, and the head is at a checkpoint in the new gap, 6 k + 2 cells before the next marks. -/
theorem way_over {G : Way} (hG : G.ok = true) {X Y : Tape} (hx : Resp G.as 0 X Y) {T M : Tape} (hT : Turns T M) (k : Nat) (ns : List Nat) :
    ∃ s, steps s ⟨app tailD X, z1 G.dist (app G.str (app vR (rowE (k :: ns) T))), .D⟩ =
      some ⟨app tailD (app G.start Y), z1 (6 * k + 2) (marksE ns M), .D⟩ := by
  rw [Way.ok, Bool.and_eq_true, beq_iff_eq] at hG
  obtain ⟨g1, g2⟩ := hG
  obtain ⟨s1, e1⟩ := runG_sound _ _ _ _ _ _ _ g1 hx (rowE (k :: ns) T)
  simp only [← app_app, app_Fz] at e1
  obtain ⟨s3, e3⟩ := collapse T M hT (k :: ns) (app G.left Y)
  obtain ⟨s4, e4⟩ := exitsR_sound g2 Y (z1 (6 * k + 2) (marksE ns M))
  have e5 : app (true :: (Fz 9 ++ (mk27 ++ Fz 3))) (z1 (6 * k + 2) (marksE ns M)) = cons true (z1 9 (marksE (k :: ns) M)) := by
    show cons true (app (Fz 9 ++ (mk27 ++ Fz 3)) _) = _
    rw [← app_app, ← app_app, app_Fz, app_Fz, z1_add, show 3 + (6 * k + 2) = 6 * k + 5 by omega]
    rfl
  rw [e5, ← app_app] at e4
  exact ⟨_, steps_seq trans (steps_seq trans e1 e3) e4⟩

/-- **How a gap becomes a stock.**  The head is at a checkpoint in a gap, 4 n + `dist` cells before the string.  The left part X answers n packets
and those on the way; then it is a string P and a tape Y behind it, and E is a record for `start` and P.  If the first block behind the
string is long enough for the packets of E, then left of the new gap stand new levels, the bottom `fin` and a stock of m words. -/
theorem gap_stock {G : Way} (hG : G.ok = true) {P : List Bool} {E : EndData} (hE : E.okFrom (G.start ++ P) = true) {n : Nat} {X X1 Y : Tape}
    (ha : Trips n X X1) (hx : Resp G.as 0 X1 (app P Y)) {T M : Tape} (hT : Turns T M) (k : Nat) (ns : List Nat)
    (hk : 4 * E.packets + 2 ≤ 6 * k) {m : Nat} {Y1 Y2 Y3 Y4 : Tape} {lit e : List Bool} {as : List Nat} {b : Nat}
    (h0 : RespP E.progA Y Y1) (h1 : Take 1 Y1 Y2) (h2 : ConvT (m + E.used) Y2 (app lit Y3))
    (h3 : runS b as lit Z12 .D = some e) (h4 : Resp as b Y3 Y4) (hd : 4 ≤ G.dist) :
    ∃ s f, n + E.packets ≤ s ∧ Row (levs E.progA + levs E.progC) f ∧
      steps s ⟨app tailD X, z1 (4 * n + G.dist) (app G.str (app vR (rowE (k :: ns) T))), .D⟩ =
        some ⟨app tailD (f (app E.fin (rep m wL (app e Y4)))), z1 (6 * k + 2 - 4 * E.packets) (marksE ns M), .D⟩ := by
  obtain ⟨s1, l1, e1⟩ := gap_trips ha (G.dist - 4) (app G.str (app vR (rowE (k :: ns) T)))
  rw [show 4 * n + 4 + (G.dist - 4) = 4 * n + G.dist by omega, show 4 + (G.dist - 4) = G.dist by omega] at e1
  obtain ⟨s2, e2⟩ := way_over hG hx hT k ns
  obtain ⟨f, r, t⟩ := end_cost E hE h0 h1 h2 h3 h4
  rw [← app_app] at t
  obtain ⟨s5, l5, e6⟩ := gap_trips t (6 * k - 2 - 4 * E.packets) (marksE ns M)
  rw [show 4 * E.packets + 4 + (6 * k - 2 - 4 * E.packets) = 6 * k + 2 by omega,
    show 4 + (6 * k - 2 - 4 * E.packets) = 6 * k + 2 - 4 * E.packets by omega] at e6
  exact ⟨s1 + s2 + s5, f, by omega, r, steps_seq trans (steps_seq trans e1 e2) e6⟩

def mkI : Mark := ⟨[false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, false, true, false, true, false, true, false, true, false, true, false, true], [true, true, true, true,
    true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true,
    false, true, false, true, false, true, false, true, false, true, false, true], [false, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true,
    true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true], [true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true,
    true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true]⟩
def mkJ : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false,
    true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true], [true, true, true, true, true, true, false, true, false,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false,
    true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true], [false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true], [true, true, true, true, true, true, false, true,
    false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true,
    false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, false, true]⟩
def mkK : Mark := ⟨[false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, false, true], [true, true, true, true, true, true, false, true, false, true, false, true, true,
    true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, false, true], [false, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false,
    true], [true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true]⟩
def mkL : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true,
    false, true], [true, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true], [false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], [true, true, true, true, true, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true]⟩
def mkM : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true,
    true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false,
    true, false, true], [true, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true,
    true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true,
    false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false,
    true, false, true, false, true, false, true], [false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true,
    true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true,
    true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true,
    false, true, false, true, false, true, false, true, false, true], [true, true, true, true, true, true, false, true,
    false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
    false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false,
    true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true]⟩
def mkN : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true], [true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true,
    true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true], [false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true], [true, true, true, true, true,
    true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true,
    false, true]⟩

/-- The string between the block and the place where the head comes out, in a counter that has walked through a gap. -/
def litP : List Bool := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false,
    true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true]

/-- The same at the first string K that the real run meets after its collapse. -/
def litR : List Bool := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false,
    true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true,
    true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true,
    false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true,
    true, true, false, true, false, true, false, true, false, true, false, true, false, true]

/-- Over the string K, 4 cells right of a checkpoint. -/
def wayK4 : Way where
  dist := 4
  str := KR
  as := [1]
  left := [false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true,
    true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true,
    false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, false,
    true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true,
    false, true]
  start := [true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true,
    false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true]

/-- Over the string K, 6 cells right of a checkpoint. -/
def wayK6 : Way where
  dist := 6
  str := KR
  as := [1, 1]
  left := [false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true,
    true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true,
    false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, false,
    true, false, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true]
  start := [true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true,
    false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true,
    false, true, false, true, true, true, false, true, false, true, false, true]

/-- Over the string I5, 4 cells right of a checkpoint. -/
def wayI4 : Way where
  dist := 4
  str := IR
  as := [1]
  left := [false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true]
  start := [true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true,
    false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, true,
    true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true,
    true, true, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true]

/-- Over the string I5, 6 cells right of a checkpoint. -/
def wayI6 : Way where
  dist := 6
  str := IR
  as := [1, 1]
  left := [false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true,
    false, true, false, true]
  start := [true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true,
    false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, true,
    true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true,
    true, true, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    false, true, false, true, false, true, true, true, false, true, false, true, false, true]

/-- After `wayK4`, with `litP` behind it: 60 carries before the conversion and 44 after it; 4125 packets in all. -/
def gapEndK4 : EndData where
  words := 0
  progA := [.go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0,
    .go [] 0, .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true,
    true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false,
    true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [1] 0, .lev 4 mkA, .lev 1 mkA, .go [] 0, .go [] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0,
    .go [] 0, .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false,
    true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .ink 1 [true, true, true, true,
    true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false,
    true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true], .go [] 0, .go [1, 1, 0] 2,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0]
  strA := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true]
  restF := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, false,
    false, false, false, false, false, false, true, true, true, true, true, false]
  back := 1
  strC := [true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, true,
    true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true,
    false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, true, true, true,
    true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false,
    true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, false, true, false, true,
    false, true]
  progC := [.go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true,
    true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true],
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true],
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .lev 4 mkI, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false,
    true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true,
    false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .lev 5 mkA, .lev 1 mkA, .go [] 0, .go [] 0]
  used := 14
  fin := BL 0

/-- After `wayK6`, with `litP` behind it: 100 carries before the conversion and 20 after it; 2653 packets in all. -/
def gapEndK6 : EndData where
  words := 0
  progA := [.go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true,
    true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false,
    true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .lev 4 mkA, .lev 1 mkA, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true,
    true, true, true, true, true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [1, 1, 1] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [1, 1, 0, 3] 2, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .lev 33 mkJ, .go [] 0, .go [] 0, .go [] 0]
  strA := [true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true,
    false, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true]
  restF := [true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, true,
    true, true, true, true, true, false, false, false, true, true, true, true, true, false, true, true, true, true, true,
    false, true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, true, true,
    true, true, true, true, false, false, false, true, true, true, true, true, false, true, true, true, true, true, false]
  back := 1
  strC := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true,
    true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true,
    true, false, true, false, true, false, true]
  progC := [.go [] 0, .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false,
    true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0]
  used := 6
  fin := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true,
    true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, false,
    true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, true]

/-- After `wayI4`, with `litP` behind it: 82 carries before the conversion and 44 after it; 4198 packets in all. -/
def gapEndI4 : EndData where
  words := 0
  progA := [.go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true, true, false, true,
    true, true, false, true, false, true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [1] 0, .lev 16 mkK, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true,
    true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true,
    false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [1] 0, .lev 8 mkL, .go [] 0, .go [] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true],
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true,
    true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true],
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [1, 1, 1] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true,
    true, true, true, true, true, false, true, false, true, false, true, false, true], .go [] 0, .go [1, 1, 0] 2, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0]
  strA := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true]
  restF := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false,
    false, false, false, false, false, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, false,
    false, false, false, false, false, false, true, true, true, true, true, false]
  back := 1
  strC := [true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, true,
    true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true,
    false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, true, true, true,
    true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false,
    true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, false, true, false, true,
    false, true]
  progC := [.go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true,
    true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true],
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true],
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .lev 4 mkI, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false,
    true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true,
    false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .lev 5 mkA, .lev 1 mkA, .go [] 0, .go [] 0]
  used := 14
  fin := BL 0

/-- After `wayI6`, with `litP` behind it: 119 carries before the conversion and 20 after it; 2726 packets in all. -/
def gapEndI6 : EndData where
  words := 0
  progA := [.go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true, true, false, true,
    true, true, false, true, false, true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .lev 16 mkK, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true,
    true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true,
    false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [1] 0, .lev 6 mkL,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [1, 1, 1] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [1, 1, 0, 3] 2, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .lev 33 mkJ,
    .go [] 0, .go [] 0, .go [] 0]
  strA := [true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true,
    false, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true,
    true, true, true, true, true, true]
  restF := [true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, true,
    true, true, true, true, true, false, false, false, true, true, true, true, true, false, true, true, true, true, true,
    false, true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, true, true,
    true, true, true, true, false, false, false, true, true, true, true, true, false, true, true, true, true, true, false]
  back := 1
  strC := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true,
    true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true,
    true, false, true, false, true, false, true]
  progC := [.go [] 0, .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false,
    true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0]
  used := 6
  fin := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true,
    true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, false,
    true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, true]

/-- After `wayK6`, with `litR` behind it: 166 carries before the conversion and 32 after it; 3798493 packets in all. -/
def gapEndK6R : EndData where
  words := 0
  progA := [.go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true,
    true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false,
    true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .lev 4 mkA, .lev 1 mkA, .go [] 0, .go [] 0, .go [] 0, .go [1] 0, .ink 2 [true, true, true,
    true, true, true, true, true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [1, 1] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [1, 1, 1, 1] 0, .lev 21 mkM, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .lev 9 mkA, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], .go [] 0, .go [1, 1] 0, .lev 3 mkA, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true], .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [1, 1, 1] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 1, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 1, .go [] 0, .go [] 0, .go [] 0, .go [1] 2, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .lev 19 mkN, .go [] 0, .go [] 1, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .lev 6 mkA, .go [] 0, .go [1] 2, .go [] 0, .go [] 0, .go [] 0, .go [1] 2, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0]
  strA := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true,
    true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true,
    true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]
  restF := [false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true,
    true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true,
    true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true,
    true, true, false, true, true, true, true, true, false]
  back := 2
  strC := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true,
    true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true,
    true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true,
    true, true, true, true, true, true]
  progC := [.go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .lev 14 mkE, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .lev 5 mkA, .lev 1 mkA, .go [] 0, .go [] 0]
  used := 12
  fin := BL 0

/-! ## The checks -/

theorem ways_ok : [wayK4, wayK6, wayI4, wayI6].all Way.ok = true := by decide +kernel

/-- P is two words u and an inert string. -/
def inkLead (P : List Bool) : Bool := match splitPre (U 2) P with
  | some I => inkOk I
  | none => false

/-- A way, the string behind it, and the record for both. -/
def gapEnds : List (Way × List Bool × EndData) :=
  [(wayK4, litP, gapEndK4), (wayK6, litP, gapEndK6), (wayI4, litP, gapEndI4), (wayI6, litP, gapEndI6), (wayK6, litR, gapEndK6R)]

def gapEndOk (x : Way × List Bool × EndData) : Bool :=
  x.1.ok && x.2.2.okFrom (x.1.start ++ x.2.1) && inkLead x.2.1 && x.1.as.all (· == 1) && decide (4 ≤ x.1.dist)

theorem gapEnds_ok : gapEnds.all gapEndOk = true := by decide +kernel

/-- Cells before the string, packets, new levels, words by which the stock is shorter than the conversion was long, and whether the bottom is
number 0. -/
theorem gapEnds_table : gapEnds.map (fun x => (x.1.dist, x.2.2.packets, levs x.2.2.progA + levs x.2.2.progC, x.2.2.used, x.2.2.fin == BL 0)) =
    [(4, 4125, 5, 14, true), (6, 2653, 3, 6, false), (4, 4198, 5, 14, true), (6, 2726, 3, 6, false),
    (6, 3798493, 10, 12, true)] := by decide +kernel

theorem Trips.split : ∀ {a b : Nat} {X Z : Tape}, Trips (a + b) X Z → ∃ Y, Trips a X Y ∧ Trips b Y Z
  | 0, b, X, Z, h => ⟨X, rfl, by rw [Nat.zero_add] at h; exact h⟩
  | a + 1, b, X, Z, h => by
    rw [show a + 1 + b = (a + b) + 1 by omega] at h
    obtain ⟨X1, h1, h2⟩ := h
    obtain ⟨Y, h3, h4⟩ := Trips.split h2
    exact ⟨Y, ⟨X1, h1, h3⟩, h4⟩

/-- Packets that take one word each. -/
theorem resp_ones : ∀ (as : List Nat), as.all (· == 1) = true → ∀ {X Y : Tape}, Trips as.length X Y → Resp as 0 X Y
  | [], _, X, Y, h => h
  | a :: as, ha, X, Y, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at ha
    obtain ⟨rfl, ha⟩ := ha
    obtain ⟨X1, ⟨Z, h1, h2⟩, h3⟩ := h
    exact ⟨X1, ⟨Z, h1, h2⟩, resp_ones as ha h3⟩

/-- **The rule over a counter on the left**, for the five records.  Left of the gap stand the string P and a counter, which answers n packets and
those on the way over the string and is l then. -/
theorem gap_stock_counter {G : Way} {P : List Bool} {E : EndData} (hx : (G, P, E) ∈ gapEnds) {n : Nat} {X L : Tape} {l l' : List It}
    (ha : Trips (n + G.as.length) X (encN l L)) {T M : Tape} (hT : Turns T M) (k : Nat) (ns : List Nat)
    (hk : 4 * E.packets + 2 ≤ 6 * k) {m : Nat} {as : List Nat} {b : Nat} {e : List Bool} (h : endE E m as b l = some (e, l')) :
    ∃ s f, n + E.packets ≤ s ∧ Row (levs E.progA + levs E.progC) f ∧
      steps s ⟨app tailD (app P X), z1 (4 * n + G.dist) (app G.str (app vR (rowE (k :: ns) T))), .D⟩ =
        some ⟨app tailD (f (app E.fin (rep m wL (app e (encN l' L))))), z1 (6 * k + 2 - 4 * E.packets) (marksE ns M), .D⟩ := by
  have ok := List.all_eq_true.mp gapEnds_ok _ hx
  simp only [gapEndOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := ok
  have ha' : Trips (n + G.as.length) (app P X) (app P (encN l L)) := by
    unfold inkLead at g3; split at g3
    · rename_i I e1
      rw [splitPre_sound _ _ _ e1, ← app_app, ← app_app, app_U]
      exact Trips.ink g3 1 ha
    · cases g3
  obtain ⟨X1, a1, a2⟩ := Trips.split ha'
  unfold endE at h
  obtain ⟨l1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l2, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l3, h3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e1, h4, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l4, h5, h⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have c := convN_sound h3 L
  rw [litOf_sound l3 L] at c
  exact gap_stock g1 g2 a1 (resp_ones _ g4 a2) hT k ns hk (respPN_sound E.progA h1 L) (takeN_sound h2 L) c h4 (respN_sound h5 L) g5

/-! ## How long the stock is -/

/-- 2 n + (d mod 2) for the first block of a counter, n words and digit d behind it. -/
def two (l : List It) : Option Nat := match l with
  | It.lev d n :: _ => if d < 4 then some (2 * n + d % 2) else none
  | _ => none

/-- Every packet adds 3 to it. -/
theorem two_nxt {l l' : List It} {t : Nat} (h : nxtN l = some l') (ht : two l = some t) : two l' = some (t + 3) := by
  unfold nxtN at h
  split at h <;> simp only [reduceCtorEq, Option.map_eq_some_iff, Option.some.injEq, Option.ite_none_right_eq_some] at h
  all_goals first
    | (subst h; simp [two] at ht ⊢; omega)
    | (obtain ⟨z, -, rfl⟩ := h; simp [two] at ht ⊢; omega)
    | (obtain ⟨-, z, -, rfl⟩ := h; simp [two] at ht ⊢; omega)

theorem two_give {l l' : List It} {b t : Nat} (h : giveN b l = some l') (ht : two l = some t) : ∃ t', two l' = some t' ∧ t' + 2 * b = t := by
  unfold two at ht
  split at ht
  · rename_i d n r
    simp only [giveN, Option.ite_none_right_eq_some, Option.some.injEq] at h ht
    obtain ⟨h1, rfl⟩ := h
    obtain ⟨h2, rfl⟩ := ht
    exact ⟨2 * (n - b) + d % 2, by simp [two, h2], by omega⟩
  · cases ht

theorem two_take {l l' : List It} {a t : Nat} (h : takeN a l = some l') (ht : two l = some t) : ∃ t', two l' = some t' ∧ t' + 2 * a = t + 3 := by
  unfold two at ht
  split at ht
  · rename_i d n r
    simp only [takeN, Option.ite_none_right_eq_some, Option.some.injEq] at h ht
    obtain ⟨h1, h⟩ := h
    obtain ⟨h2, rfl⟩ := ht
    exact ⟨_, two_nxt h (t := 2 * (n - a) + d % 2) (by simp [two, h2]), by omega⟩
  · cases ht

theorem two_resp : ∀ (as : List Nat) {b t : Nat} {l l' : List It}, respN as b l = some l' → two l = some t →
    ∃ t', two l' = some t' ∧ t' + 2 * (as.sum + b) = t + 3 * as.length
  | [], b, t, l, l', h, ht => by
    unfold respN at h
    obtain ⟨t', h1, h2⟩ := two_give h ht
    exact ⟨t', h1, by simp only [List.sum_nil, List.length_nil]; omega⟩
  | a :: as, b, t, l, l', h, ht => by
    unfold respN at h
    obtain ⟨l1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t1, p1, q1⟩ := two_take h1 ht
    obtain ⟨t2, p2, q2⟩ := two_resp as h2 p1
    exact ⟨t2, p2, by simp only [List.sum_cons, List.length_cons]; omega⟩

/-- The words a list of carries takes from the left, and the packets it sends there. -/
def takes : List Op → Nat
  | [] => 0
  | .go as b :: p => as.sum + b + takes p
  | _ :: p => takes p
def sends : List Op → Nat
  | [] => 0
  | .go as _ :: p => as.length + sends p
  | _ :: p => sends p

theorem two_prog : ∀ (p : List Op) {t : Nat} {l l' : List It}, respPN p l = some l' → two l = some t →
    ∃ t', two l' = some t' ∧ t' + 2 * takes p = t + 3 * sends p
  | [], t, l, l', h, ht => by
    simp only [respPN, Option.some.injEq] at h; subst h; exact ⟨t, ht, rfl⟩
  | .go as b :: p, t, l, l', h, ht => by
    obtain ⟨l1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t1, p1, q1⟩ := two_resp as h1 ht
    obtain ⟨t2, p2, q2⟩ := two_prog p h2 p1
    exact ⟨t2, p2, by simp only [takes, sends]; omega⟩
  | .lev _ _ :: p, t, l, l', h, ht => two_prog p (by simpa [respPN] using h) ht
  | .ink _ _ :: p, t, l, l', h, ht => two_prog p (by simpa [respPN] using h) ht

theorem two_conv : ∀ (j : Nat) {t : Nat} {l l' : List It}, convN j l = some l' → two l = some t → ∃ t', two l' = some t' ∧ t' + 3 * j = t
  | 0, t, l, l', h, ht => by simp only [convN, Option.some.injEq] at h; subst h; exact ⟨t, ht, rfl⟩
  | j + 1, t, l, l', h, ht => by
    unfold convN at h
    split at h
    · cases ‹j + 1 = 0›
    · rename_i i d n r e
      obtain ⟨l1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      cases e
      simp only [two, Option.ite_none_right_eq_some, Option.some.injEq] at ht
      obtain ⟨hd, rfl⟩ := ht
      obtain ⟨t', p, q⟩ := two_conv j h2 (two_nxt h1 (t := 2 * n + d % 2) (by simp [two, hd]))
      exact ⟨t', p, by omega⟩
    · cases h

/-- **The new stock has two thirds as many words as the block had**, up to a few: with N words and digit d the conversion makes
m + used = (2 N + d mod 2 + 3 sends + 1 - 2 takes - t) / 3 words, where t < 6 when it stops with fewer than 3 words left. -/
theorem gap_words {E : EndData} {m : Nat} {as : List Nat} {b d N : Nat} {r l' : List It} {e : List Bool} (hd : d < 4)
    (h : endE E m as b (It.lev d N :: r) = some (e, l')) :
    ∃ t, 3 * (m + E.used) + t + 2 * takes E.progA = 2 * N + d % 2 + 3 * sends E.progA + 1 := by
  unfold endE at h
  obtain ⟨l1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l2, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l3, h3, -⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t1, p1, q1⟩ := two_prog _ h1 (t := 2 * N + d % 2) (by simp [two, hd])
  obtain ⟨t2, p2, q2⟩ := two_take h2 p1
  obtain ⟨t3, p3, q3⟩ := two_conv _ h3 p2
  exact ⟨t3, by omega⟩

/-- `takes` and `sends` of the five records.  So with N words and an even digit the conversion makes at most (2 N + 8) / 3 words in rows 1 and 3,
(2 N + 3) / 3 in rows 2 and 4 and (2 N - 1) / 3 in row 5. -/
theorem gapEnds_words : gapEnds.map (fun x => (takes x.2.2.progA, sends x.2.2.progA)) =
    [(10, 9), (11, 8), (10, 9), (11, 8), (25, 16)] := by decide +kernel

end H60438

#print axioms H60438.gap_stock
#print axioms H60438.gap_stock_counter
#print axioms H60438.gap_words
