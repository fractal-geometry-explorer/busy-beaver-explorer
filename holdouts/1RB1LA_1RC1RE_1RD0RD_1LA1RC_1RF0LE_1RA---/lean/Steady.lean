import Touch

/-!
# A stock that is used up at a steady rate: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  In the two kinds of rounds of StockLife.lean a stock is used up very slowly: 11 words for 2 new levels, so 4^(2 r) packets for 11 r words.  There is a third kind with no new level: the
bottom `botC` takes 6 words with every 11 packets.  Here is a string that stands left of a gap and leads to it, so not every new stock lasts long.

* `lcost`, `lprog_cost`: the exact number of packets of a program of carries.
* `steady`: r rounds of the third kind take 6 r words and 11 r packets, for every r, and make no level.
* `steady_gap`: the string `badS` left of a gap turns the block behind it into a stock, and that stock is then used up in this way.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-- The packets of a program. -/
def lcost : List LOp → Nat
  | [] => 0
  | .run p _ _ _ :: l => cost p + 4 ^ levs p * lcost l
  | .far .. :: l => 1 + lcost l

/-- `lprog_sound` with the number of packets. -/
theorem lprog_cost : ∀ (l : List LOp) {S S' : List Bool} {n n' v c : Nat}, lprog l S n = some (S', n', v, c) →
    ∀ (m : Nat) {B B' : Tape}, Fars c B B' →
    ∃ f, Row v f ∧ Trips (lcost l) (app S (rep (m + n) wL B)) (f (app S' (rep (m + n') wL B')))
  | [], S, S', n, n', v, c, h, m, B, B', hB => by
    simp only [lprog, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    cases hB; exact ⟨id, .nil, rfl⟩
  | .run p a D b :: l, S, S', n, n', v, c, h, m, B, B', hB => by
    unfold lprog at h
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3⟩ := hc
      obtain ⟨x, hx, h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x1, x2, x3, x4⟩ := x
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨f1, r1, k1⟩ := exec_cost _ _ _ h3 (quiet_resp _ h2 (rep (m + (n - a)) wL B))
      obtain ⟨f2, r2, k2⟩ := lprog_cost l hx m hB
      rw [← app_app, ← app_app, app_Wn, app_Wn, ← rep_add, ← rep_add, show a + (m + (n - a)) = m + n by omega,
        show b + (m + (n - a)) = m + (n - a + b) by omega] at k1
      obtain ⟨f3, r3, k3⟩ := r1.trips k2
      exact ⟨_, r3.comp r2, Trips.add k1 k3⟩
    · cases h
  | .far a Y ks D :: l, S, S', n, n', v, c, h, m, B, B', hB => by
    unfold lprog at h
    obtain ⟨S0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3⟩ := hc
      obtain ⟨x, hx, h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x1, x2, x3, x4⟩ := x
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨B1, hB1, hB2⟩ := Fars.split hB
      obtain ⟨f2, r2, k2⟩ := lprog_cost l hx m hB2
      refine ⟨f2, r2, Trips.add (Trips.one ⟨app S0 (rep (ks.sum + (m + (n - a - ks.sum))) wL B), ?_, fun R => ?_⟩) k2⟩
      · rw [app_app, ← splitPre_sound _ _ _ h0, ← app_app, app_Wn, ← rep_add]; congr 2; omega
      · obtain ⟨s1, e1⟩ := isA_sound h2 (rep (ks.sum + (m + (n - a - ks.sum))) wL B) R
        obtain ⟨s2, e2⟩ := bounce ks h3 (m + (n - a - ks.sum)) hB1 R
        rw [← app_app] at e1
        rw [show m + (n - a - ks.sum) + ks.length = m + (n - a - ks.sum + ks.length) by omega] at e2
        exact ⟨_, steps_seq trans e1 e2⟩
    · cases h

/-! ## The third kind of round -/

def botC : List Bool := bs 60 0xbfaabfebaaabfeb

theorem roundC_ok : lprog (startP 11 botC) botC 20 = some (botC, 14, 0, 2) ∧ lcost (startP 11 botC) = 11 := by decide +kernel

/-- **Rounds without a new level.**  6 words and 2 crossing packets for every 11 packets that arrive.  The levels and inert strings right of the bottom are inert strings only (`Row 0`). -/
theorem steady (m : Nat) : ∀ (r : Nat) {B B' : Tape}, Fars (2 * r) B B' →
    ∃ f, Row 0 f ∧ Trips (11 * r) (app botC (rep (6 * r + (m + 14)) wL B)) (f (app botC (rep (m + 14) wL B')))
  | 0, _, _, h => by cases h; exact ⟨id, .nil, by rw [show 6 * 0 + (m + 14) = m + 14 by omega]; rfl⟩
  | r + 1, B, B', h => by
    rw [show 2 * (r + 1) = 2 + 2 * r by omega] at h
    obtain ⟨B1, h1, h2⟩ := Fars.split h
    obtain ⟨f1, r1, k1⟩ := lprog_cost _ roundC_ok.1 (6 * r + m) h1
    obtain ⟨f2, r2, k2⟩ := steady m r h2
    obtain ⟨f3, r3, k3⟩ := r1.trips k2
    rw [roundC_ok.2, show 6 * r + m + 20 = 6 * (r + 1) + (m + 14) by omega, show 6 * r + m + 14 = 6 * r + (m + 14) by omega] at k1
    refine ⟨_, r3.comp r2, ?_⟩
    have := Trips.add k1 k3
    rwa [Nat.pow_zero, Nat.one_mul, show 11 + 11 * r = 11 * (r + 1) by omega] at this

/-! ## From a gap -/

/-- A string left of a gap. -/
def badS : List Bool := bs 26 0x37f5d6b
/-- What it leaves right of the new stock. -/
def badC : List Bool := bs 80 0xbfaabfebaaababbfbfeb

/-- The string right of the stock at the end of a plan. -/
def Plan.endC (P : Plan) : List Bool := match P.fin with
  | .turn _ _ _ _ C => C
  | _ => []

/-- 14 packets make no level and end with the conversion; one more packet leads to the bottom `botC`. -/
theorem bad_ok : (planOf 200 badS).endC = badC ∧ (planOf 200 badS).packets = 14 ∧ levs (planOf 200 badS).prog = 0 ∧
    lprog (startP 1 badC) badC 20 = some (botC, 20, 0, 0) ∧ lcost (startP 1 badC) = 1 := by decide +kernel

/-- **From the gap to the steady rounds.**  The string `badS` stands left of a gap, a counter l behind it.  After 14 packets the block at the start of l is a stock of m words (`endP`).
If the string e left of the stock hands packets on, r rounds follow, for every r with 6 r + 20 ≤ m: 11 r packets take 6 r words and make no level. -/
theorem steady_gap {m : Nat} {as : List Nat} {b : Nat} {l l' : List It} {C e : List Bool} (he : endP (planOf 200 badS) m as b l = some (C, e, l')) (hx : passX e = true)
    (r : Nat) (hr : 6 * r + 20 ≤ m) (L : Tape) {T : Tape} (ht : Trips (2 * r) (encN l' L) T) :
    ∃ f, Row 0 f ∧ Trips (15 + 11 * r) (app badS (encN l L)) (f (app botC (rep (m - 6 * r) wL (app e T)))) := by
  obtain ⟨h1, h2, h0, h3, h4⟩ := bad_ok
  have ok := planOf_ok 200 badS
  generalize planOf 200 badS = P at he h1 h2 h0 ok
  have hC : C = badC := by
    rw [← h1]
    unfold endP at he
    unfold Plan.endC
    split at he
    · rename_i hf
      rw [hf]
      obtain ⟨l1, -, he⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨l2, -, he⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨l3, -, he⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨e1, -, he⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨l4, -, he⟩ := Option.map_eq_some_iff.mp he
      exact (congrArg Prod.fst he).symm
    · cases he
  subst hC
  obtain ⟨f1, r1, k1⟩ := endP_trips ok he L
  rw [h0] at r1
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 20 + 6 * r := ⟨m - 20 - 6 * r, by omega⟩
  obtain ⟨f2, r2, k2⟩ := lprog_cost _ h3 (m' + 6 * r) (B := app e (encN l' L)) rfl
  obtain ⟨f3, r3, k3⟩ := steady (m' + 6) r (fars_pass hx ht)
  rw [h2] at k1
  rw [h4, show m' + 6 * r + 20 = m' + 20 + 6 * r by omega] at k2
  rw [show 6 * r + (m' + 6 + 14) = m' + 20 + 6 * r by omega] at k3
  obtain ⟨f4, r4, k4⟩ := r2.trips k3
  obtain ⟨f5, r5, k5⟩ := r1.trips (Trips.add k2 k4)
  refine ⟨_, (r5.comp r4).comp r3, ?_⟩
  rw [show m' + 20 + 6 * r - 6 * r = m' + 6 + 14 by omega]
  have q := Trips.add k1 k5
  simp only [Nat.pow_zero, Nat.one_mul] at q
  rwa [show 14 + (1 + 11 * r) = 15 + 11 * r by omega] at q

end H60438

#print axioms H60438.lprog_cost
#print axioms H60438.steady
#print axioms H60438.steady_gap
