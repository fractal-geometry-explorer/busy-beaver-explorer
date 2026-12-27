import Nested
import DeepMoves
import TM.MacroRun

/-!
# The second counter cannot stop before its stock is used up: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  `V X X'`: one packet turns the tape X left of the head into X'.  `W X X'`: the same, the packet taking one word u
of X along.  `Trips t X X'`: t packets in a row.  A level (`Lv k d n X`: a block u^n, a marker of kind k at digit d, the tape X)
sends one packet on for every four that arrive (`Trips.level`), so a row of l levels sends one on for every 4^l (`Trips.row`).
At the lower end of the row a stock w^m is eaten, 11 words per round, and every round adds two levels (`round`, `rounds`).
`deep`: with a stock of 11 r + 9 words, the machine makes at least 4^(2r) trips before anything else can happen, if the counter
on the left of the stock takes r packets.
-/

namespace H60438

open TM

set_option maxRecDepth 8000

/-- One packet. -/
def V (X X' : Tape) : Prop := ∀ R, ∃ s, steps s ⟨X, app pk R, .E⟩ = some ⟨X', R, .D⟩
/-- One packet with a word u of the tape. -/
def W (X X' : Tape) : Prop := ∃ X1, X = app uL X1 ∧ V X1 X'
/-- t packets. -/
def Trips : Nat → Tape → Tape → Prop
  | 0, X, Y => X = Y
  | t + 1, X, Z => ∃ Y, W X Y ∧ Trips t Y Z

theorem Trips.add : ∀ {a b : Nat} {X Y Z : Tape}, Trips a X Y → Trips b Y Z → Trips (a + b) X Z
  | 0, b, X, Y, Z, h1, h2 => by cases h1; rwa [Nat.zero_add]
  | a + 1, b, X, Y, Z, ⟨M, hw, h1⟩, h2 => by
    rw [Nat.succ_add]; exact ⟨M, hw, Trips.add h1 h2⟩

theorem Trips.one {X Y : Tape} (h : W X Y) : Trips 1 X Y := ⟨Y, h, rfl⟩

/-- A level: a block u^n and its marker. -/
def Lv (k d n : Nat) (X : Tape) : Tape := rep n uL (app (MK k d) X)

/-- Words gained when the packet turns at digit d. -/
def gain (d : Nat) : Nat := if d = 1 then 2 else 1

theorem turn_fix (k d : Nat) (hk : k < 9) (hd : d < 3) (L R : Tape) :
    ∃ s, steps s ⟨app (MK k d) L, app pk R, .E⟩ = some ⟨rep (gain d) uL (app (MK k (d + 1)) L), R, .D⟩ := by
  match k, d, hk, hd with
  | 0, 0, _, _ => exact ⟨_, dturn_0_0 L R⟩
  | 0, 1, _, _ => exact ⟨_, dturn_0_1 L R⟩
  | 0, 2, _, _ => exact ⟨_, dturn_0_2 L R⟩
  | 1, 0, _, _ => exact ⟨_, dturn_1_0 L R⟩
  | 1, 1, _, _ => exact ⟨_, dturn_1_1 L R⟩
  | 1, 2, _, _ => exact ⟨_, dturn_1_2 L R⟩
  | 2, 0, _, _ => exact ⟨_, dturn_2_0 L R⟩
  | 2, 1, _, _ => exact ⟨_, dturn_2_1 L R⟩
  | 2, 2, _, _ => exact ⟨_, dturn_2_2 L R⟩
  | 3, 0, _, _ => exact ⟨_, dturn_3_0 L R⟩
  | 3, 1, _, _ => exact ⟨_, dturn_3_1 L R⟩
  | 3, 2, _, _ => exact ⟨_, dturn_3_2 L R⟩
  | 4, 0, _, _ => exact ⟨_, dturn_4_0 L R⟩
  | 4, 1, _, _ => exact ⟨_, dturn_4_1 L R⟩
  | 4, 2, _, _ => exact ⟨_, dturn_4_2 L R⟩
  | 5, 0, _, _ => exact ⟨_, dturn_5_0 L R⟩
  | 5, 1, _, _ => exact ⟨_, dturn_5_1 L R⟩
  | 5, 2, _, _ => exact ⟨_, dturn_5_2 L R⟩
  | 6, 0, _, _ => exact ⟨_, dturn_6_0 L R⟩
  | 6, 1, _, _ => exact ⟨_, dturn_6_1 L R⟩
  | 6, 2, _, _ => exact ⟨_, dturn_6_2 L R⟩
  | 7, 0, _, _ => exact ⟨_, dturn_7_0 L R⟩
  | 7, 1, _, _ => exact ⟨_, dturn_7_1 L R⟩
  | 7, 2, _, _ => exact ⟨_, dturn_7_2 L R⟩
  | 8, 0, _, _ => exact ⟨_, dturn_8_0 L R⟩
  | 8, 1, _, _ => exact ⟨_, dturn_8_1 L R⟩
  | 8, 2, _, _ => exact ⟨_, dturn_8_2 L R⟩

theorem pass_fix (k : Nat) (hk : k < 9) (L R : Tape) :
    ∃ s, steps s ⟨app (MK k 3) (app uL L), app pk R, .E⟩ = some ⟨L, app pk (app (PY k) R), .E⟩ := by
  match k, hk with
  | 0, _ => exact ⟨_, dpass_0 L R⟩
  | 1, _ => exact ⟨_, dpass_1 L R⟩
  | 2, _ => exact ⟨_, dpass_2 L R⟩
  | 3, _ => exact ⟨_, dpass_3 L R⟩
  | 4, _ => exact ⟨_, dpass_4 L R⟩
  | 5, _ => exact ⟨_, dpass_5 L R⟩
  | 6, _ => exact ⟨_, dpass_6 L R⟩
  | 7, _ => exact ⟨_, dpass_7 L R⟩
  | 8, _ => exact ⟨_, dpass_8 L R⟩

theorem back_fix (k : Nat) (hk : k < 9) (L R : Tape) :
    ∃ s, steps s ⟨L, app (PY k) R, .D⟩ = some ⟨rep 2 uL (app (MK k 0) L), R, .D⟩ := by
  match k, hk with
  | 0, _ => exact ⟨_, dback_0 L R⟩
  | 1, _ => exact ⟨_, dback_1 L R⟩
  | 2, _ => exact ⟨_, dback_2 L R⟩
  | 3, _ => exact ⟨_, dback_3 L R⟩
  | 4, _ => exact ⟨_, dback_4 L R⟩
  | 5, _ => exact ⟨_, dback_5 L R⟩
  | 6, _ => exact ⟨_, dback_6 L R⟩
  | 7, _ => exact ⟨_, dback_7 L R⟩
  | 8, _ => exact ⟨_, dback_8 L R⟩

theorem lv_turn (k d n : Nat) (hk : k < 9) (hd : d < 3) (X : Tape) :
    V (Lv k d n X) (Lv k (d + 1) (n + gain d) X) := by
  intro R
  obtain ⟨s, h⟩ := turn_fix k d hk hd X (rep n vR R)
  unfold Lv
  rw [rep_add]
  exact ⟨_, steps_seq trans (steps_seq trans (sweep_row n _ R) h) (back_v n _ R)⟩

theorem lv_pass (k n : Nat) (hk : k < 9) {X X' : Tape} (h : W X X') : V (Lv k 3 n X) (Lv k 0 (n + 2) X') := by
  intro R
  obtain ⟨X1, rfl, hv⟩ := h
  obtain ⟨s1, h1⟩ := pass_fix k hk X1 (rep n vR R)
  obtain ⟨s2, h2⟩ := hv (app (PY k) (rep n vR R))
  obtain ⟨s3, h3⟩ := back_fix k hk X' (rep n vR R)
  unfold Lv
  rw [rep_add]
  exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (sweep_row n _ R) h1) h2) h3) (back_v n _ R)⟩

/-- Digit 3 is reached after three packets; the fourth does what V says. -/
theorem four (k n : Nat) (hk : k < 9) {X Y : Tape} (h : V (Lv k 3 (n + 1) X) Y) : Trips 4 (Lv k 0 (n + 1) X) Y :=
  ⟨_, ⟨_, rfl, lv_turn k 0 n hk (by omega) X⟩, _, ⟨_, rfl, lv_turn k 1 n hk (by omega) X⟩,
    _, ⟨_, rfl, lv_turn k 2 (n + 1) hk (by omega) X⟩, _, ⟨_, rfl, h⟩, rfl⟩

/-- **A level sends on one packet of four.** -/
theorem Trips.level (k : Nat) (hk : k < 9) : ∀ {j : Nat} (n : Nat) {X X' : Tape}, Trips j X X' →
    ∃ n', Trips (4 * j) (Lv k 0 (n + 1) X) (Lv k 0 (n' + 1) X')
  | 0, n, X, X', h => by cases h; exact ⟨n, rfl⟩
  | j + 1, n, X, X', ⟨Y, hw, h⟩ => by
    obtain ⟨n', h2⟩ := Trips.level k hk (n + 2) h
    refine ⟨n', ?_⟩
    rw [show 4 * (j + 1) = 4 + 4 * j by omega]
    exact Trips.add (four k n hk (lv_pass k (n + 1) hk hw)) h2

/-- A row of levels at digit 0: (kind, block length less one), nearest first. -/
def rowT : List (Nat × Nat) → Tape → Tape
  | [], X => X
  | (k, n) :: l, X => Lv k 0 (n + 1) (rowT l X)

def Kinds (l : List (Nat × Nat)) : Prop := ∀ p ∈ l, p.1 < 9

theorem rowT_append (a b : List (Nat × Nat)) (X : Tape) : rowT (a ++ b) X = rowT a (rowT b X) := by
  induction a with
  | nil => rfl
  | cons p a ih => simp only [List.cons_append, rowT, ih]

/-- **A row of l levels sends on one packet of 4^l.** -/
theorem Trips.row {j : Nat} {X X' : Tape} (h : Trips j X X') : ∀ (l : List (Nat × Nat)), Kinds l →
    ∃ l', Kinds l' ∧ l'.length = l.length ∧ Trips (4 ^ l.length * j) (rowT l X) (rowT l' X')
  | [], _ => ⟨[], (fun _ h => nomatch h), rfl, by simpa [rowT] using h⟩
  | (k, n) :: l, hl => by
    obtain ⟨l', h1, h2, h3⟩ := Trips.row h l (fun p hp => hl p (List.mem_cons_of_mem _ hp))
    have hk : k < 9 := hl (k, n) List.mem_cons_self
    obtain ⟨n', h4⟩ := Trips.level k hk n h3
    refine ⟨(k, n') :: l', ?_, by simp [h2], ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hk
      · exact h1 p hp
    · have e : 4 ^ ((k, n) :: l).length * j = 4 * (4 ^ l.length * j) := by
        rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (4 ^ l.length) 4, Nat.mul_assoc]
      rw [e]; exact h4

/-! ## The bottom -/

/-- The stock w^m, the string X_0 and the tape on its left. -/
def stk (m : Nat) (B : Tape) : Tape := rep m wL (app (XL 0) B)

theorem mk1 (d : Nat) (hd : d < 4) (T : Tape) : app (MK 1 d) T = app (SL d) (app uL (app (IL 0) T)) := by
  match d, hd with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- A bottom under a level of kind 0. -/
theorem zone0 (b m : Nat) (z : List It) (h : zmove b m 0 = some z) (n : Nat) (B : Tape) :
    Trips 4 (Lv 0 0 (n + 1) (app (BL b) (stk (m + 4) B))) (rep (n + 3) uL (app (SL 0) (encN z B))) :=
  four 0 n (by omega) (fun R => zmove_step b m 0 (n + 1) z h B R)

/-- A bottom under a level of kind 1. -/
theorem zone1 (b m : Nat) (z : List It) (h : kmove b m 0 = some z) (n : Nat) (B : Tape) :
    Trips 4 (Lv 1 0 (n + 1) (app (BL b) (stk (m + 4) B))) (rep (n + 3) uL (app (SL 0) (encN z B))) := by
  refine four 1 n (by omega) (fun R => ?_)
  unfold Lv
  rw [mk1 3 (by omega)]
  exact kmove_step b m 0 (n + 1) z h B R

/-- Bottom 0: the packet goes on to the counter left of the stock. -/
theorem zoneFar (m n : Nat) {B B' : Tape} (h : W B B') :
    Trips 4 (Lv 0 0 (n + 1) (app (BL 0) (stk (m + 4) B))) (Lv 0 0 (n + 3) (app (BL 1) (stk (m + 3) B'))) := by
  refine four 0 n (by omega) (fun R => ?_)
  obtain ⟨B1, rfl, hv⟩ := h
  obtain ⟨s1, h1⟩ := far_pass 0 m (by omega) (n + 1) B1 R
  obtain ⟨s2, h2⟩ := hv (ZY 0 m (app phiS (rep (n + 1 + 2) vR R)))
  obtain ⟨s3, h3⟩ := far_back 0 m (by omega) B' (app phiS (rep (n + 1 + 2) vR R))
  exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans h1 h2) h3) (back_row (n + 1 + 2) _ R)⟩

/-- A bottom that only changes. -/
theorem zs (b m m' : Nat) (h : zmove b m 0 = some [It.zone (b + 1) m' 0]) (n : Nat) (B : Tape) :
    Trips 4 (Lv 0 0 (n + 1) (app (BL b) (stk (m + 4) B))) (Lv 0 0 (n + 3) (app (BL (b + 1)) (stk m' B))) :=
  zone0 b m _ h n B

theorem z11 (m n : Nat) (B : Tape) :
    Trips 4 (Lv 0 0 (n + 1) (app (BL 11) (stk (m + 4) B))) (Lv 1 0 (n + 3) (app (BL 12) (stk (m + 4) B))) := by
  have h := zone0 11 m _ rfl n B
  unfold Lv at h ⊢
  rw [mk1 0 (by omega)]
  exact h

theorem z12 (m n : Nat) (B : Tape) :
    Trips 4 (Lv 1 0 (n + 1) (app (BL 12) (stk (m + 4) B))) (Lv 1 0 (n + 3) (app (BL 13) (stk (m + 4) B))) := by
  have h := zone1 12 m _ rfl n B
  have e : rep (n + 3) uL (app (SL 0) (encN [It.ink 0, It.zone 13 (m + 4) 0] B)) =
      Lv 1 0 (n + 3) (app (BL 13) (stk (m + 4) B)) := by
    unfold Lv; rw [mk1 0 (by omega), encN_ink, encN_zone, encN_nil]; rfl
  rw [e] at h; exact h

theorem z13 (m n : Nat) (B : Tape) :
    Trips 4 (Lv 1 0 (n + 1) (app (BL 13) (stk (m + 4) B))) (Lv 1 0 (n + 3) (Lv 0 0 1 (app (BL 14) (stk (m + 3) B)))) := by
  have h := zone1 13 m _ rfl n B
  have e : rep (n + 3) uL (app (SL 0) (encN [It.ink 0, It.lev 0 1, It.zone 14 (m + 3) 0] B)) =
      Lv 1 0 (n + 3) (Lv 0 0 1 (app (BL 14) (stk (m + 3) B))) := by
    unfold Lv; rw [mk1 0 (by omega), encN_ink, encN_lev1, encN_zone, encN_nil]; rfl
  rw [e] at h; exact h

theorem z15 (m n : Nat) (B : Tape) :
    Trips 4 (Lv 0 0 (n + 1) (app (BL 15) (stk (m + 4) B))) (Lv 0 0 (n + 3) (Lv 0 0 1 (app (BL 16) (stk (m + 3) B)))) :=
  zone0 15 m _ rfl n B

theorem z17 (m n : Nat) (B : Tape) :
    Trips 4 (Lv 0 0 (n + 1) (app (BL 17) (stk (m + 4) B))) (Lv 0 0 (n + 3) (app (BL 0) (stk (m + 4) B))) :=
  zone0 17 m _ rfl n B

attribute [local irreducible] Lv stk Trips BL app in
/-- **One round of the bottom**: 11 words of the stock become two levels, and one packet goes on to the left of the stock. -/
theorem round (m n : Nat) {B B' : Tape} (h : W B B') :
    ∃ t p1 p2 n', Trips t (Lv 0 0 (n + 1) (app (BL 0) (stk (m + 20) B)))
      (Lv 1 0 (p1 + 1) (Lv 0 0 (p2 + 1) (Lv 0 0 (n' + 1) (app (BL 0) (stk (m + 9) B'))))) := by
  have a0 : Trips 4 (Lv 0 0 (n + 1) (app (BL 0) (stk (m + 20) B))) (Lv 0 0 (n + 3) (app (BL 1) (stk (m + 19) B'))) :=
    zoneFar (m + 16) n h
  have a1 : Trips 4 (Lv 0 0 (n + 3) (app (BL 1) (stk (m + 19) B'))) (Lv 0 0 (n + 5) (app (BL 2) (stk (m + 16) B'))) :=
    zs 1 (m + 15) (m + 16) rfl (n + 2) B'
  have a2 : Trips 4 (Lv 0 0 (n + 5) (app (BL 2) (stk (m + 16) B'))) (Lv 0 0 (n + 7) (app (BL 3) (stk (m + 16) B'))) :=
    zs 2 (m + 12) (m + 16) rfl (n + 4) B'
  have a3 : Trips 4 (Lv 0 0 (n + 7) (app (BL 3) (stk (m + 16) B'))) (Lv 0 0 (n + 9) (app (BL 4) (stk (m + 14) B'))) :=
    zs 3 (m + 12) (m + 14) rfl (n + 6) B'
  have a4 : Trips 4 (Lv 0 0 (n + 9) (app (BL 4) (stk (m + 14) B'))) (Lv 0 0 (n + 11) (app (BL 5) (stk (m + 14) B'))) :=
    zs 4 (m + 10) (m + 14) rfl (n + 8) B'
  have a5 : Trips 4 (Lv 0 0 (n + 11) (app (BL 5) (stk (m + 14) B'))) (Lv 0 0 (n + 13) (app (BL 6) (stk (m + 14) B'))) :=
    zs 5 (m + 10) (m + 14) rfl (n + 10) B'
  have a6 : Trips 4 (Lv 0 0 (n + 13) (app (BL 6) (stk (m + 14) B'))) (Lv 0 0 (n + 15) (app (BL 7) (stk (m + 14) B'))) :=
    zs 6 (m + 10) (m + 14) rfl (n + 12) B'
  have a7 : Trips 4 (Lv 0 0 (n + 15) (app (BL 7) (stk (m + 14) B'))) (Lv 0 0 (n + 17) (app (BL 8) (stk (m + 14) B'))) :=
    zs 7 (m + 10) (m + 14) rfl (n + 14) B'
  have a8 : Trips 4 (Lv 0 0 (n + 17) (app (BL 8) (stk (m + 14) B'))) (Lv 0 0 (n + 19) (app (BL 9) (stk (m + 14) B'))) :=
    zs 8 (m + 10) (m + 14) rfl (n + 16) B'
  have a9 : Trips 4 (Lv 0 0 (n + 19) (app (BL 9) (stk (m + 14) B'))) (Lv 0 0 (n + 21) (app (BL 10) (stk (m + 13) B'))) :=
    zs 9 (m + 10) (m + 13) rfl (n + 18) B'
  have a10 : Trips 4 (Lv 0 0 (n + 21) (app (BL 10) (stk (m + 13) B'))) (Lv 0 0 (n + 23) (app (BL 11) (stk (m + 13) B'))) :=
    zs 10 (m + 9) (m + 13) rfl (n + 20) B'
  have a11 := z11 (m + 9) (n + 22) B'
  have a12 := z12 (m + 9) (n + 24) B'
  have a13 := z13 (m + 9) (n + 26) B'
  have b14 : Trips 4 (Lv 0 0 1 (app (BL 14) (stk (m + 12) B'))) (Lv 0 0 3 (app (BL 15) (stk (m + 12) B'))) :=
    zs 14 (m + 8) (m + 12) rfl 0 B'
  have b15 := z15 (m + 8) 2 B'
  have c16 : Trips 4 (Lv 0 0 1 (app (BL 16) (stk (m + 11) B'))) (Lv 0 0 3 (app (BL 17) (stk (m + 9) B'))) :=
    zs 16 (m + 7) (m + 9) rfl 0 B'
  have c17 := z17 (m + 5) 2 B'
  have u1 := Trips.add a0 (Trips.add a1 (Trips.add a2 (Trips.add a3 (Trips.add a4 (Trips.add a5 a6)))))
  have u2 := Trips.add a7 (Trips.add a8 (Trips.add a9 a10))
  have u3 := Trips.add a11 (Trips.add a12 a13)
  obtain ⟨p2, i1⟩ := Trips.level 0 (by omega) 4 (Trips.add c16 c17)
  obtain ⟨p1, i2⟩ := Trips.level 1 (by omega) (n + 28) (Trips.add (Trips.add b14 b15) i1)
  exact ⟨_, p1, p2, 4, Trips.add u1 (Trips.add u2 (Trips.add u3 i2))⟩

/-- **r rounds**: 11 r words of the stock become 2 r levels. -/
theorem rounds : ∀ (r n : Nat) {B B' : Tape}, Trips r B B' →
    ∃ t l n', Kinds l ∧ l.length = 2 * r ∧ Trips t (Lv 0 0 (n + 1) (app (BL 0) (stk (11 * r + 9) B)))
      (rowT l (Lv 0 0 (n' + 1) (app (BL 0) (stk 9 B'))))
  | 0, n, B, B', h => by cases h; exact ⟨0, [], n, (fun _ h => nomatch h), rfl, rfl⟩
  | r + 1, n, B, B', ⟨B1, hw, h⟩ => by
    obtain ⟨t1, p1, p2, n1, h1⟩ := round (11 * r) n hw
    obtain ⟨t2, l2, n2, k2, e2, h2⟩ := rounds r n1 h
    obtain ⟨l1, k1, e1, h3⟩ := Trips.row h2 [(1, p1), (0, p2)] (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> simp)
    refine ⟨t1 + 4 ^ 2 * t2, l1 ++ l2, n2, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact k1 p hp
      · exact k2 p hp
    · rw [List.length_append, e1, e2]; simp; omega
    · rw [rowT_append, show 11 * (r + 1) + 9 = 11 * r + 20 by omega]
      exact Trips.add h1 h3

/-! ## A row at any digits, and the trips as steps -/

/-- A row of levels (kind, digit, block length less one). -/
def rowD : List (Nat × Nat × Nat) → Tape → Tape
  | [], X => X
  | (k, d, n) :: l, X => Lv k d (n + 1) (rowD l X)

theorem level_from (k d n : Nat) (hk : k < 9) (hd : d < 4) {X X' : Tape} (h : W X X') :
    ∃ t n', Trips (t + 1) (Lv k d (n + 1) X) (Lv k 0 (n' + 1) X') := by
  match d, hd with
  | 0, _ => exact ⟨3, _, four k n hk (lv_pass k (n + 1) hk h)⟩
  | 1, _ => exact ⟨2, _, _, ⟨_, rfl, lv_turn k 1 n hk (by omega) X⟩, _, ⟨_, rfl, lv_turn k 2 (n + 1) hk (by omega) X⟩,
      _, ⟨_, rfl, lv_pass k (n + 1) hk h⟩, rfl⟩
  | 2, _ => exact ⟨1, _, _, ⟨_, rfl, lv_turn k 2 n hk (by omega) X⟩, _, ⟨_, rfl, lv_pass k n hk h⟩, rfl⟩
  | 3, _ => exact ⟨0, _, _, ⟨_, rfl, lv_pass k n hk h⟩, rfl⟩

theorem row_from {X X' : Tape} (h : W X X') : ∀ (l : List (Nat × Nat × Nat)), (∀ p ∈ l, p.1 < 9 ∧ p.2.1 < 4) →
    ∃ t l', Kinds l' ∧ l'.length = l.length ∧ Trips (t + 1) (rowD l X) (rowT l' X')
  | [], _ => ⟨0, [], (fun _ h => nomatch h), rfl, Trips.one h⟩
  | (k, d, n) :: l, hl => by
    obtain ⟨t, l', h1, h2, Y, h3, h4⟩ := row_from h l (fun p hp => hl p (List.mem_cons_of_mem _ hp))
    obtain ⟨hk, hd⟩ : k < 9 ∧ d < 4 := hl (k, d, n) List.mem_cons_self
    obtain ⟨t1, n1, h5⟩ := level_from k d n hk hd h3
    obtain ⟨n2, h6⟩ := Trips.level k hk n1 h4
    refine ⟨t1 + 4 * t, (k, n2) :: l', ?_, by simp [h2], ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hk
      · exact h1 p hp
    · rw [show t1 + 4 * t + 1 = (t1 + 1) + 4 * t by omega]
      exact Trips.add h5 h6

/-- The tail `a 1^8` at a checkpoint. -/
def tailD : List Bool := [true, true, true, true, true, true, true, true, false, true]
/-- A checkpoint: the head in D on blank tape, right of the tail. -/
def ckpt (X : Tape) : Config := ⟨app tailD X, blank, .D⟩

/-- **A packet is a trip of the machine** from one checkpoint to the next. -/
theorem trip {X X' : Tape} (h : W X X') : ∃ s, 1 ≤ s ∧ steps s (ckpt X) = some (ckpt X') := by
  obtain ⟨X1, rfl, hv⟩ := h
  have z8 : app [false, false, false, false, false, false, false, false] blank = blank := MR.app_replicate_false_blank 8
  have z3 : app [false, false, false] blank = blank := MR.app_replicate_false_blank 3
  have z7 : app [false, false, false, false, false, false, false] blank = blank := MR.app_replicate_false_blank 7
  have h1 := dstart X1 blank
  obtain ⟨s, h2⟩ := hv (app [true, true, true, true, true, true, true] blank)
  have h3 := dfinish X' blank
  have e1 : ckpt (app uL X1) = ⟨app tailD (app uL X1), app [false, false, false, false, false, false, false, false] blank, .D⟩ := by
    rw [z8]; rfl
  have h1' : steps 34 (ckpt (app uL X1)) = some ⟨X1, app pk (app [true, true, true, true, true, true, true] blank), .E⟩ := by
    rw [e1]; refine h1.trans ?_
    show some (⟨X1, app pk (app [true, true, true, true, true, true, true] (app [false, false, false, false, false, false, false] blank)), .E⟩ : Config) = _
    rw [z7]
  have h3' : steps 24 ⟨X', app [true, true, true, true, true, true, true] blank, .D⟩ = some (ckpt X') := by
    refine Eq.trans ?_ h3
    show _ = steps 24 ⟨X', app [true, true, true, true, true, true, true] (app [false, false, false] blank), .D⟩
    rw [z3]
  exact ⟨34 + s + 24, by omega, steps_seq trans (steps_seq trans h1' h2) h3'⟩

theorem Trips.steps : ∀ {t : Nat} {X X' : Tape}, Trips t X X' → ∃ s, t ≤ s ∧ steps s (ckpt X) = some (ckpt X')
  | 0, X, X', h => by cases h; exact ⟨0, Nat.le_refl _, rfl⟩
  | t + 1, X, X', ⟨Y, hw, h⟩ => by
    obtain ⟨s1, l1, h1⟩ := trip hw
    obtain ⟨s2, l2, h2⟩ := Trips.steps h
    exact ⟨s1 + s2, by omega, steps_seq trans h1 h2⟩

/-- r packets into the counter left of the stock, computed. -/
def itN : Nat → List It → Option (List It)
  | 0, l => some l
  | r + 1, It.lev d (n + 1) :: l =>
    match nxtN (It.lev d n :: l) with
    | some l' => itN r l'
    | none => none
  | _ + 1, _ => none

theorem itN_trips : ∀ (r : Nat) (l o : List It), itN r l = some o → ∀ L, Trips r (encN l L) (encN o L)
  | 0, l, o, h, L => by simp only [itN, Option.some.injEq] at h; subst h; rfl
  | r + 1, l, o, h, L => by
    unfold itN at h
    split at h
    · contradiction
    · rename_i r' d n l1 e1 
      simp only [Nat.succ.injEq] at e1
      subst e1
      split at h
      · rename_i l' e
        exact ⟨encN l' L, ⟨encN (It.lev d n :: l1) L, rfl, fun R => nested_step _ _ e L R⟩, itN_trips _ _ _ h L⟩
      · cases h
    · cases h

/-- **The lower bound.**  From a checkpoint with a row of levels, the bottom 17 on a stock of 11 r + 9 words and a counter on its
left that takes r packets, the machine runs for at least 4^(levels + 2 r) steps. -/
theorem deep (l : List (Nat × Nat × Nat)) (hl : ∀ p ∈ l, p.1 < 9 ∧ p.2.1 < 4) (n r : Nat) (β o : List It)
    (hβ : itN r β = some o) (L : Tape) :
    ∃ s c, 4 ^ (l.length + 2 * r) ≤ s ∧
      steps s (ckpt (rowD l (Lv 0 3 (n + 1) (app (BL 17) (stk (11 * r + 9) (encN β L)))))) = some c := by
  have h0 : W (Lv 0 3 (n + 1) (app (BL 17) (stk (11 * r + 9) (encN β L))))
      (Lv 0 0 (n + 2) (app (BL 0) (stk (11 * r + 9) (encN β L)))) :=
    ⟨_, rfl, fun R => zmove_step 17 (11 * r + 5) 0 n _ rfl (encN β L) R⟩
  obtain ⟨t0, l0, k0, e0, h1⟩ := row_from h0 l hl
  obtain ⟨t1, l1, n1, k1, e1, h2⟩ := rounds r (n + 1) (itN_trips r β o hβ L)
  obtain ⟨l2, k2, e2, h3⟩ := Trips.row h2 l0 k0
  have h4 : W (Lv 0 0 (n1 + 1) (app (BL 0) (stk 9 (encN o L)))) _ := ⟨_, rfl, lv_turn 0 0 n1 (by omega) (by omega) _⟩
  obtain ⟨l3, _, _, h5⟩ := Trips.row (Trips.one h4) (l2 ++ l1) (by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact k2 p hp
    · exact k1 p hp)
  rw [rowT_append] at h5
  obtain ⟨s, hs, h6⟩ := (Trips.add (Trips.add h1 h3) h5).steps
  refine ⟨s, _, ?_, h6⟩
  have e : (l2 ++ l1).length = l.length + 2 * r := by rw [List.length_append, e2, e0, e1]
  rw [e, Nat.mul_one] at hs
  exact Nat.le_trans (Nat.le_add_left _ _) hs

end H60438

