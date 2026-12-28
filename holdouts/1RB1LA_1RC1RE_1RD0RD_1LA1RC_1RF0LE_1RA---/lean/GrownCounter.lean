import GrownAnswers
import GrownRowCells

/-!
# The first digit of the new counter: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  `sure_runs` (GrownAnswers.lean) assumes that the last words of the first digit of the new counter let some crossings through.  Here this is proved for counters with a certificate (`rowOk`), and so
for a counter of the real run.

* `sure_row`: `sure_runs` for a counter that starts with a row of digits with certificates.
* `stock_shield`: a stock with a counter behind it answers many packets, whatever stands further left.
* `sure_counter`: `sure_runs` with a whole counter behind the string, a stock behind it, and any tape further left, for every r.
* `sure_gap`: `sure_runs` with the counter behind the string that the real run has at a gap of 3 * 10^24 cells.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-- **The string in front of the gap answers C packets if the counter behind it starts with a row of digits with certificates.**  The first digit has u words, the marker M0 and the digit i.  The digits of the
row l take more than 6 (r / 4) + 101 crossings together, and each of their blocks has 60 (r / 4) + 11050 to 7 C / 2 words.  Behind the row the tape answers C packets. -/
theorem sure_row {x : MoreC × Kind × List Bool} (hx : x ∈ sureList) {M0 : Mark} (hM : M0.ok = true) {l : List Step} (hl : rowOk M0 l) {W0 : Tape} {u i r C : Nat} (hi : i < 4)
    (hW : Digits (7 * C) (120 * (r / 4) + 22100) C l W0) (hg : 6 * (r / 4) + 101 < gains l) (hk : 2 ^ (r / 4 + 51) ≤ 2 * u) (hR : 2 * u + 10 + 2 * 2 ^ (r / 4 + 51) ≤ 12 * C) (hN : 256 * C + 1 ≤ 4 ^ r)
    {n : Nat} (hn : 2 ^ (r / 4 + 51) ≤ fill n) (ho : n % 2 = x.1.o.toNat) {ms : List Nat} (hm : x.1.x.room (2 ^ (r / 4 + 51)) C ms) (hK : 2 * (x.1.x.top ms + fill n + 7000) ≤ C) :
    Long C (app x.1.F (rep (6 * n + 7) [true] (x.1.x.tape ms (app x.2.2 (rep u uL (app (M0.dig i) W0)))))) := by
  have p : 48 * (r / 4) + 41000 ≤ C := by
    have h1 := pow_room (r / 4)
    have h2 : 2 ^ (r / 4 + 51) = 2 ^ 31 * 2 ^ (r / 4 + 20) := pow_up 31 (r / 4 + 20)
    rw [h2] at hR; clear h2 hk hn hm
    generalize 2 ^ (r / 4 + 20) = p at *
    omega
  have own : Own M0 W0 (2 * u + i % 2) i (rep u uL (app (M0.dig i) W0)) := ⟨u, i, W0, 0, rfl, hi, rfl, by omega, rfl⟩
  exact sure_runs hx hM own (hW.long (by omega) (by omega) hl) ((row_hands (J0 := 6 * (r / 4) + 101) (by omega) (by omega) l hl hW (Nat.le_refl _) hg).late _) (by omega) (by omega) hN hn ho hm hK

/-- The digits of the row l as pieces of a counter.  ns: the words (less one) and the digit of each. -/
def rowP : List Step → List (Nat × Nat) → List Piece → List Piece
  | s :: l, (n, d) :: ns, r => s.inks.map (fun x => .ink x.1 x.2) ++ .lev s.N d n :: rowP l ns r
  | _, _, r => r

theorem encG_lev (M : Mark) (d n : Nat) (l : List Piece) (T : Tape) : encG (.lev M d n :: l) T = rep (n + 1) uL (app (M.dig d) (encG l T)) := by
  match d with
  | 0 | 1 | 2 | _ + 3 => rfl

theorem encG_inks : ∀ (I : List (List Bool × Nat)) (l : List Piece) (T : Tape), encG (I.map (fun x => .ink x.1 x.2) ++ l) T = app (inkS I) (encG l T)
  | [], _, _ => rfl
  | (I, n) :: L, l, T => by
    simp only [List.map_cons, List.cons_append, encG, inkS, ← app_app, app_U, encG_inks L l T]

theorem row_digits {A B C : Nat} {r : List Piece} {T : Tape} (hr : Long C (encG r T)) : ∀ (l : List Step) (ns : List (Nat × Nat)), ns.length = l.length →
    (∀ x ∈ ns, x.2 < 4 ∧ B ≤ 2 * (x.1 + 1) ∧ 2 * (x.1 + 1) ≤ A) → Digits A B C l (encG (rowP l ns r) T)
  | [], [], _, _ => hr
  | s :: l, (n, d) :: ns, h1, h2 => by
    have h3 := h2 _ (List.mem_cons_self ..)
    exact ⟨n + 1, d, _, by rw [rowP, encG_inks, encG_lev], h3.1, h3.2.1, h3.2.2, row_digits hr l ns (Nat.succ.inj h1) fun x hx => h2 x (List.mem_cons_of_mem _ hx)⟩

/-- A counter answers about 4^lvs times as many packets as the tape behind it. -/
theorem count_long {l : List Piece} (h : l.all Piece.ok = true) {C : Nat} {T : Tape} (hT : Long (C / 4 ^ lvs l + 1) T) : Long C (encG l T) := by
  obtain ⟨l', -, -, -, h4⟩ := count_through C l h
  have hv := value_lt l h
  have hp : 0 < 4 ^ lvs l := Nat.pow_pos (by omega)
  obtain ⟨Z, hZ⟩ := hT.less (n := (value l + C) / 4 ^ lvs l) (by
    rw [← Nat.add_div_right _ hp]
    exact Nat.div_le_div_right (by omega))
  exact ⟨_, h4 hZ⟩

/-- **A stock with slow rounds and a counter behind it** answer 4^r / 256 packets, whatever stands further left.  The counter is not full after the crossings of these rounds. -/
theorem stock_shield {p : List LOp} {S e : List Bool} (h : slowP p S = true) (he : passX e = true) {l : List Piece} (hl : l.all Piece.ok = true) {r N m : Nat} (hv : value l + (lfars p + (5 * (r / 4) + 5)) < 4 ^ lvs l)
    (hm : 7 * r + 1036 ≤ m) (hN : 256 * N + 1 ≤ 4 ^ r) (T : Tape) : Long N (app S (rep m wL (app e (encG l T)))) := by
  obtain ⟨l', -, -, -, h4⟩ := shield he (lfars p + (5 * (r / 4) + 5)) l hl
  rw [Nat.div_eq_of_lt hv] at h4
  exact stock_answers h (h4 (T := T) (T' := T) rfl) hm hN

/-- **`sure_runs` with a whole counter behind the string, for every r.**  From right to left: the first digit (n0 + 1 words, digit i), the digits of the row l with certificates, the rest c of the counter, a
stock of m words with slow rounds, a counter e that is not full, and any tape T.  The digits of l take more than 6 (r / 4) + 101 crossings together. -/
theorem sure_counter {x : MoreC × Kind × List Bool} (hx : x ∈ sureList) {M0 : Mark} (hM : M0.ok = true) {l : List Step} (hl : rowOk M0 l) {ns : List (Nat × Nat)} (h1 : ns.length = l.length) {i n0 r C : Nat} (hi : i < 4)
    (h2 : ∀ x ∈ ns, x.2 < 4 ∧ 120 * (r / 4) + 22100 ≤ 2 * (x.1 + 1) ∧ 2 * (x.1 + 1) ≤ 7 * C) (hg : 6 * (r / 4) + 101 < gains l) {c e : List Piece} (hc : c.all Piece.ok = true) (he : e.all Piece.ok = true)
    {p : List LOp} {S E : List Bool} (hS : slowP p S = true) (hE : passX E = true) (hv : value e + (lfars p + (5 * ((r + 1) / 4) + 5)) < 4 ^ lvs e) {m : Nat} (h3 : 7 * r + 1043 ≤ m) (T : Tape)
    (hk : 2 ^ (r / 4 + 51) ≤ 2 * (n0 + 1)) (hR : 2 * (n0 + 1) + 10 + 2 * 2 ^ (r / 4 + 51) ≤ 12 * C) (hN : 256 * C + 1 ≤ 4 ^ r)
    {n : Nat} (hn : 2 ^ (r / 4 + 51) ≤ fill n) (ho : n % 2 = x.1.o.toNat) {ms : List Nat} (hm : x.1.x.room (2 ^ (r / 4 + 51)) C ms) (hK : 2 * (x.1.x.top ms + fill n + 7000) ≤ C) :
    Long C (app x.1.F (rep (6 * n + 7) [true] (x.1.x.tape ms (app x.2.2 (encG (.lev M0 i n0 :: rowP l ns c) (app S (rep m wL (app E (encG e T))))))))) := by
  have h4 : C / 4 ^ lvs c ≤ C := Nat.div_le_self _ _
  have h5 : Long C (encG c (app S (rep m wL (app E (encG e T))))) := count_long hc (stock_shield hS hE he hv (by omega) (by
    have : 0 < 2 ^ (r / 4 + 51) := Nat.pow_pos (by omega)
    rw [Nat.pow_succ]; omega) T)
  rw [encG_lev]
  exact sure_row hx hM hl hi (row_digits h5 l ns h1 h2) hg hk hR hN hn ho hm hK

/-! ## The counter of the real run at a gap -/

/-- The counter in front of the newest stock, at the start of a gap of 3105749172481961237953143 cells. -/
def gapTop : List Piece := .lev gm0 1 388218646560245154906623 :: rowP gapRow gapAt gapRest

/-- The stock, and the counter behind it.  T: the rest of the row. -/
def gapTail (T : Tape) : Tape := app gapC (rep gapM wL (app gapE (encG gapDeep T)))

theorem gap_gain : gains gapRow = 220 := by decide +kernel

theorem gap_parts : gapRest.all Piece.ok = true ∧ gapDeep.all Piece.ok = true ∧ lvs gapDeep = 35 ∧ value gapDeep + 1000 < 4 ^ 35 ∧ passX gapE = true ∧ slowP gapL gapC = true ∧ lfars gapL ≤ 50 := by
  decide +kernel

theorem gap_at : gapAt.length = gapRow.length ∧ ∀ x ∈ gapAt, x.2 < 4 ∧ 24380 ≤ 2 * (x.1 + 1) ∧ 2 * (x.1 + 1) ≤ 2 * 10 ^ 23 := by decide +kernel

/-- **The string in front of the gap answers C packets when the counter of the real run stands behind it**, for r up to 79.  T is the rest of the row, and nothing is assumed about it. -/
theorem sure_gap {x : MoreC × Kind × List Bool} (hx : x ∈ sureList) {r C : Nat} (hr : r ≤ 79) (hC : 7 * 10 ^ 22 ≤ C) (hN : 256 * C + 1 ≤ 4 ^ r) (T : Tape)
    {n : Nat} (hn : 2 ^ (r / 4 + 51) ≤ fill n) (ho : n % 2 = x.1.o.toNat) {ms : List Nat} (hm : x.1.x.room (2 ^ (r / 4 + 51)) C ms) (hK : 2 * (x.1.x.top ms + fill n + 7000) ≤ C) :
    Long C (app x.1.F (rep (6 * n + 7) [true] (x.1.x.tape ms (app x.2.2 (encG gapTop (gapTail T)))))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := gap_parts
  have p : 2 ^ (r / 4 + 51) ≤ 2 ^ 70 := Nat.pow_le_pow_right (by omega) (by omega)
  exact sure_counter hx (by decide +kernel) gapRow_ok gap_at.1 (by omega) (fun x hx => by have := gap_at.2 x hx; omega) (by rw [gap_gain]; omega) h1 h2 h6 h5 (by rw [h3]; omega) (by unfold gapM; omega) T
    (by omega) (by omega) hN hn ho hm hK

/-! ## Counters of any length -/

/-- The two digits that a stock with slow rounds of 11 words makes again and again, h times. -/
def pairs : Nat → List Step
  | 0 => []
  | h + 1 => gs0 :: gs8 :: pairs h

theorem pairs_ok : ∀ h : Nat, rowOk gm0 (pairs h)
  | 0 => trivial
  | h + 1 => ⟨gs0_ok, gs8_ok, pairs_ok h⟩

theorem pairs_gain : ∀ h : Nat, gains (pairs h) = 50 * h
  | 0 => rfl
  | h + 1 => by
    have h1 : gs0.gain = 5 ∧ gs8.gain = 45 := by decide +kernel
    simp only [pairs, gains, pairs_gain h, h1.1, h1.2]; omega

/-- About r / 33 + 2 such pairs are enough, for every r. -/
theorem pairs_enough {r h : Nat} (hh : r + 74 ≤ 33 * h) : 6 * (r / 4) + 101 < gains (pairs h) := by rw [pairs_gain]; omega

end H60438

#print axioms H60438.sure_row
#print axioms H60438.sure_counter
#print axioms H60438.sure_gap
#print axioms H60438.pairs_enough
