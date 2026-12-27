import RightEnds
import Behind

/-!
# How many packets get through a counter: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  Between two stocks stands a counter: levels with a digit 0 to 3 and inert strings.  A packet that arrives counts one up, and only a carry out of the last level goes on.

* `Piece`, `encG`: such a counter with any markers and inert strings (`Mark.ok`, `inkOk`), any digits and any block lengths.
* `value`: the number that the digits show, `lvs`: the number of digits.
* `count_through`: **of j packets exactly (value + j) / 4^lvs get through**, and the digits show the rest afterwards.
* `shield`: the same for packets that have crossed a stock, if the string left of the stock hands them on.
* `lifeA_shield`, `lifeB_shield`: a stock that is used up in rounds sends at most one packet of 4^lvs through.
* `second_takes_nothing`: the second new stock of the real run, with the 35 digits left of it.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-- n + 1 words and a marker at digit d, or n + 1 words and an inert string. -/
inductive Piece where
  | lev (M : Mark) (d n : Nat)
  | ink (I : List Bool) (n : Nat)
  deriving DecidableEq

def Mark.at' (M : Mark) : Nat → List Bool
  | 0 => M.m0
  | 1 => M.m1
  | 2 => M.m2
  | _ => M.m3

/-- The tape, nearest piece first. -/
def encG : List Piece → Tape → Tape
  | [], T => T
  | .lev M d n :: l, T => rep (n + 1) uL (app (M.at' d) (encG l T))
  | .ink I n :: l, T => rep (n + 1) uL (app I (encG l T))

def Piece.ok : Piece → Bool
  | .lev M d _ => M.ok && decide (d < 4)
  | .ink I _ => inkOk I

def lvs : List Piece → Nat
  | [] => 0
  | .lev .. :: l => lvs l + 1
  | .ink .. :: l => lvs l

/-- The digit next to the head counts single packets. -/
def value : List Piece → Nat
  | [] => 0
  | .lev _ d _ :: l => d + 4 * value l
  | .ink .. :: l => value l

theorem value_lt : ∀ (l : List Piece), l.all Piece.ok = true → value l < 4 ^ lvs l
  | [], _ => by simp [value, lvs]
  | .lev M d n :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, Piece.ok, decide_eq_true_eq] at h
    have := value_lt l h.2
    simp only [value, lvs, Nat.pow_succ]; omega
  | .ink I n :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact value_lt l h.2

/-- **One packet.**  It counts one up; if all digits are 3 they become 0 and the tape T behind the counter gets a packet. -/
theorem count_one : ∀ (l : List Piece), l.all Piece.ok = true → ∃ l', l'.all Piece.ok = true ∧ lvs l' = lvs l ∧
    ((value l + 1 < 4 ^ lvs l ∧ value l' = value l + 1 ∧ ∀ T, W (encG l T) (encG l' T)) ∨
     (value l + 1 = 4 ^ lvs l ∧ value l' = 0 ∧ ∀ T T', W T T' → W (encG l T) (encG l' T')))
  | [], _ => ⟨[], rfl, rfl, .inr ⟨rfl, rfl, fun _ _ h => h⟩⟩
  | .ink I n :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, Piece.ok] at h
    obtain ⟨l', h1, h2, h3⟩ := count_one l h.2
    refine ⟨.ink I n :: l', by simp only [List.all_cons, Bool.and_eq_true, Piece.ok]; exact ⟨h.1, h1⟩, h2, ?_⟩
    rcases h3 with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact .inl ⟨a, b, fun T => ⟨_, rfl, pass_V (g := 1) h.1 n (c T)⟩⟩
    · exact .inr ⟨a, b, fun T T' ht => ⟨_, rfl, pass_V (g := 1) h.1 n (c T T' ht)⟩⟩
  | .lev M d n :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, Piece.ok, decide_eq_true_eq] at h
    obtain ⟨⟨hM, hd⟩, hl⟩ := h
    have hv := value_lt l hl
    have hM' := hM
    simp only [Mark.ok, Bool.and_eq_true] at hM
    obtain ⟨⟨⟨m0, m1⟩, m2⟩, m3⟩ := hM
    have ok : ∀ e k, e < 4 → ∀ l', l'.all Piece.ok = true → (Piece.lev M e k :: l').all Piece.ok = true := fun e k he l' h' => by
      simp only [List.all_cons, Bool.and_eq_true, Piece.ok, decide_eq_true_eq]; exact ⟨⟨hM', he⟩, h'⟩
    match d, hd with
    | 0, _ => exact ⟨.lev M 1 n :: l, ok 1 n (by omega) l hl, rfl, .inl ⟨by simp only [value, lvs, Nat.pow_succ]; omega, by simp only [value]; omega,
        fun T => ⟨_, rfl, turn_V m0 n _⟩⟩⟩
    | 1, _ => exact ⟨.lev M 2 (n + 1) :: l, ok 2 _ (by omega) l hl, rfl, .inl ⟨by simp only [value, lvs, Nat.pow_succ]; omega, by simp only [value]; omega,
        fun T => ⟨_, rfl, turn_V m1 n _⟩⟩⟩
    | 2, _ => exact ⟨.lev M 3 n :: l, ok 3 _ (by omega) l hl, rfl, .inl ⟨by simp only [value, lvs, Nat.pow_succ]; omega, by simp only [value]; omega,
        fun T => ⟨_, rfl, turn_V m2 n _⟩⟩⟩
    | 3, _ =>
      obtain ⟨l', h1, h2, h3⟩ := count_one l hl
      refine ⟨.lev M 0 (n + 1) :: l', ok 0 _ (by omega) l' h1, by simp only [lvs, h2], ?_⟩
      rcases h3 with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · exact .inl ⟨by simp only [value, lvs, Nat.pow_succ]; omega, by simp only [value]; omega, fun T => ⟨_, rfl, pass_V (g := 2) m3 n (c T)⟩⟩
      · exact .inr ⟨by simp only [value, lvs, Nat.pow_succ]; omega, by simp only [value]; omega, fun T T' ht => ⟨_, rfl, pass_V (g := 2) m3 n (c T T' ht)⟩⟩
    | d + 4, hd => omega

/-- **The count.**  Of j packets that arrive at a counter, exactly (value + j) / 4^lvs get through to the tape T behind it. -/
theorem count_through : ∀ (j : Nat) (l : List Piece), l.all Piece.ok = true → ∃ l', l'.all Piece.ok = true ∧ lvs l' = lvs l ∧
    value l' = (value l + j) % 4 ^ lvs l ∧ ∀ {T T' : Tape}, Trips ((value l + j) / 4 ^ lvs l) T T' → Trips j (encG l T) (encG l' T')
  | 0, l, h => by
    have := value_lt l h
    refine ⟨l, h, rfl, by rw [Nat.add_zero, Nat.mod_eq_of_lt this], fun ht => ?_⟩
    rw [Nat.add_zero, Nat.div_eq_of_lt this] at ht
    cases ht; rfl
  | j + 1, l, h => by
    obtain ⟨l1, h1, h2, h3⟩ := count_one l h
    obtain ⟨l2, k1, k2, k3, k4⟩ := count_through j l1 h1
    have hp : 0 < 4 ^ lvs l := Nat.pow_pos (by omega)
    refine ⟨l2, k1, k2.trans h2, ?_⟩
    rcases h3 with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · rw [h2, b, show value l + 1 + j = value l + (j + 1) by omega] at k3 k4
      exact ⟨k3, fun ht => ⟨_, c _, k4 ht⟩⟩
    · rw [h2, b, Nat.zero_add] at k3 k4
      rw [show value l + (j + 1) = j + 4 ^ lvs l by omega, Nat.add_mod_right, Nat.add_div_right _ hp]
      exact ⟨k3, fun ⟨Y, hy, ht⟩ => ⟨_, c _ _ hy, k4 ht⟩⟩

/-- A string e that hands every packet on, with the tape it leaves. -/
theorem fars_pass {e : List Bool} (he : passX e = true) : ∀ {j : Nat} {T T' : Tape}, Trips j T T' → Fars j (app e T) (app e T')
  | 0, _, _, h => by cases h; rfl
  | _ + 1, _, _, ⟨_, ⟨Z, hz, hv⟩, h⟩ => ⟨_, far_any (eq_of_beq he) ⟨_, ⟨Z, hz, hv⟩, rfl⟩, fars_pass he h⟩

/-- **The shield.**  A stock, the string e on its left, a counter l and any tape T behind it.  If j packets cross the stock, (value + j) / 4^lvs of them reach T. -/
theorem shield {e : List Bool} (he : passX e = true) (j : Nat) (l : List Piece) (h : l.all Piece.ok = true) :
    ∃ l', l'.all Piece.ok = true ∧ lvs l' = lvs l ∧ value l' = (value l + j) % 4 ^ lvs l ∧
      ∀ {T T' : Tape}, Trips ((value l + j) / 4 ^ lvs l) T T' → Fars j (app e (encG l T)) (app e (encG l' T')) := by
  obtain ⟨l', h1, h2, h3, h4⟩ := count_through j l h
  exact ⟨l', h1, h2, h3, fun ht => fars_pass he (h4 ht)⟩

/-- At most one packet in 4^lvs. -/
theorem shield_few {l : List Piece} (h : l.all Piece.ok = true) {j : Nat} (hj : j ≤ 4 ^ lvs l) : (value l + j) / 4 ^ lvs l ≤ 1 := by
  have := value_lt l h
  have hp : 0 < 4 ^ lvs l := Nat.pow_pos (by omega)
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (by omega))

/-- **What a whole stock lets through.**  C is the string right of a stock, e and l the string and the counter left of it, T any tape behind them that answers one packet.
If C leads to the first kind of round, r rounds use 11 r words of the stock, and T has got one packet at most, as long as r is smaller than 4^lvs. -/
theorem lifeA_shield {k : Nat} {C e : List Bool} {w v c : Nat} (h : startOf k C = some (0, w, v, c)) (he : passX e = true) {l : List Piece}
    (hl : l.all Piece.ok = true) (r m : Nat) (hr : c + r ≤ 4 ^ lvs l) {T T1 : Tape} (ht : W T T1) :
    ∃ t f l' T', 4 ^ (2 * r) ≤ 16 * t + 1 ∧ Row (v + 2 * r) f ∧ lvs l' = lvs l ∧ (T' = T ∨ T' = T1) ∧
      Trips t (app C (rep (11 * r + (m + 9) + 100) wL (app e (encG l T)))) (f (app (BL 0) (rep (m + w + 9) wL (app e (encG l' T'))))) := by
  obtain ⟨l', -, h2, -, h4⟩ := shield he (c + r) l hl
  have q := shield_few hl hr
  generalize (value l + (c + r)) / 4 ^ lvs l = n at q h4
  match n, q with
  | 0, _ => obtain ⟨t, f, a, b, d⟩ := lifeA (startOf_A h) r m (h4 (T := T) (T' := T) rfl); exact ⟨t, f, l', T, a, b, h2, .inl rfl, d⟩
  | 1, _ => obtain ⟨t, f, a, b, d⟩ := lifeA (startOf_A h) r m (h4 (Trips.one ht)); exact ⟨t, f, l', T1, a, b, h2, .inr rfl, d⟩

/-- The same for the second kind of round: 27 words and 5 crossings a round. -/
theorem lifeB_shield {k : Nat} {C e : List Bool} {w v c : Nat} (h : startOf k C = some (1, w, v, c)) (he : passX e = true) {l : List Piece}
    (hl : l.all Piece.ok = true) (r m : Nat) (hr : c + 5 * r ≤ 4 ^ lvs l) {T T1 : Tape} (ht : W T T1) :
    ∃ t f l' T', 4 ^ (4 * r) ≤ 256 * t + 1 ∧ Row (v + 4 * r) f ∧ lvs l' = lvs l ∧ (T' = T ∨ T' = T1) ∧
      Trips t (app C (rep (27 * r + m + 100) wL (app e (encG l T)))) (f (app botB (rep (m + w) wL (app e (encG l' T'))))) := by
  obtain ⟨l', -, h2, -, h4⟩ := shield he (c + 5 * r) l hl
  have q := shield_few hl hr
  generalize (value l + (c + 5 * r)) / 4 ^ lvs l = n at q h4
  match n, q with
  | 0, _ => obtain ⟨t, f, a, b, d⟩ := lifeB (startOf_B h) r m (h4 (T := T) (T' := T) rfl); exact ⟨t, f, l', T, a, b, h2, .inl rfl, d⟩
  | 1, _ => obtain ⟨t, f, a, b, d⟩ := lifeB (startOf_B h) r m (h4 (Trips.one ht)); exact ⟨t, f, l', T1, a, b, h2, .inr rfl, d⟩

/-! ## The real run -/

def ms0 : Mark := ⟨bs 32 0xbfbfeaaa, bs 36 0xbfbfeaabf, bs 34 0x2feffbfaa, bs 38 0x2feffbfabf⟩
def ms1 : Mark := ⟨bs 14 0x2aaa, bs 18 0x2aabf, bs 16 0xbfaa, bs 20 0xbfabf⟩
def ms2 : Mark := ⟨bs 62 0x2abfeabfeabfeaaa, bs 66 0x2abfeabfeabfeaabf, bs 64 0xaaffaaffaaffbfaa, bs 68 0xaaffaaffaaffbfabf⟩
def ms3 : Mark := ⟨bs 214 0x2abfaffbfbfeabfefeaefebfeaababbfefeffbfabbfaffbfbfeaaa, bs 218 0x2abfaffbfbfeabfefeaefebfeaababbfefeffbfabbfaffbfbfeaabf, bs 216
    0xaafebfefeffaaffbfabbfaffaaaeaeffbfbfefeaefebfefeffbfaa, bs 220 0xaafebfefeffaaffbfabbfaffaaaeaeffbfbfefeaefebfefeffbfabf⟩
def ms4 : Mark := ⟨bs 62 0x2aababbfeabfeaaa, bs 66 0x2aababbfeabfeaabf, bs 64 0xaaaeaeffaaffbfaa, bs 68 0xaaaeaeffaaffbfabf⟩
def is0 : List Bool := bs 34 0x2feffaaff
def is1 : List Bool := bs 16 0xaaff
def is2 : List Bool := bs 34 0x2abfefeff
def is3 : List Bool := bs 68 0xbfbfefeffaaaeaeff
def is4 : List Bool := bs 90 0x2abfefeffaaaeaeffaaaeff
def is5 : List Bool := bs 24 0xaaaeff
def is6 : List Bool := bs 44 0xaafebfefeff
def is7 : List Bool := bs 18 0x2feff
def is8 : List Bool := bs 26 0x2abfaff
def is9 : List Bool := bs 48 0xaaaeaeffaaff

/-- The string left of the second new stock. -/
def midE : List Bool := bs 246 0x2abfeabfefeffbfabbfebaefeffaebaaffaeabfeabfeabfefeffaeabfefefe

/-- The counter between the second and the first new stock, as the real run has it after 60 digits of the old row, nearest piece first. -/
def midC : List Piece := [
  .lev ms0 2 40439442350025536969429, .lev ms1 0 10109860587506384242354, .lev ms1 2 2527465146876596060588, .ink is0 0, .ink is1 0, .ink is2 1, .lev ms2 1
  631866286719149015138, .ink is3 1, .ink is4 0, .ink is5 1, .ink is6 1, .lev ms3 3 157966571679787253763, .lev ms4 2 39491642919946813428, .ink is7 1, .ink is8
  0, .lev ms1 1 9872910729986703348, .lev ms1 0 2468227682496675836, .ink is9 0, .ink is7 1, .ink is8 0, .lev ms1 2 617056920624168951, .lev ms1 1
  154264230156042236, .ink is9 0, .ink is7 1, .ink is8 0, .lev ms1 2 38566057539010551, .lev ms1 1 9641514384752636, .ink is9 0, .ink is7 1, .ink is8 0, .lev
  ms1 2 2410378596188151, .lev ms1 1 602594649047036, .ink is9 0, .ink is7 1, .ink is8 0, .lev ms1 2 150648662261751, .lev ms1 1 37662165565436, .ink is9 0,
  .ink is7 1, .ink is8 0, .lev ms1 2 9415541391351, .lev ms1 1 2353885347836, .ink is9 0, .ink is7 1, .ink is8 0, .lev ms1 2 588471336951, .lev ms1 1
  147117834236, .ink is9 0, .ink is7 1, .ink is8 0, .lev ms1 2 36779458551, .lev ms1 1 9194864636, .ink is9 0, .ink is7 1, .ink is8 0, .lev ms1 2 2298716151,
  .lev ms1 1 574679036, .ink is9 0, .ink is7 1, .ink is8 0, .lev ms1 2 143669751, .lev ms1 1 35917436, .ink is9 0, .ink is7 1, .ink is8 0, .lev ms1 2 8979351,
  .lev ms1 1 2244836, .ink is9 0, .ink is7 1, .ink is8 0, .lev ms1 2 561201, .lev ms1 2 140299, .ink is9 0, .ink is7 1, .ink is8 0, .lev ms1 1 35066, .lev ms1 3
  8765, .ink is9 0, .ink is7 1, .ink is8 0, .lev ms1 2 2183, .lev ms1 1 544, .ink is9 0, .ink is7 1, .ink is8 0, .lev ms1 0 128]

theorem mid_ok : midC.all Piece.ok = true ∧ lvs midC = 35 ∧ value midC = 126417842980140751714 ∧ passX midE = true := by decide +kernel

/-- The string right of the second new stock at the same time, up to the first level. -/
def midR : List Bool := bs 50 0x2feafeaafeaeb

/-- It leads to the first kind of round after 5 words, with 2 new levels and no crossing. -/
theorem midR_ok : lprog (startP 60 midR) midR 100 = some (BL 0, 95, 2, 0) := by decide +kernel

/-- **The second new stock takes nothing from the first one.**  T is everything left of the counter `midC`: the first new stock and all that stands behind it.  The second stock has
80878884700051073938702 words.  For every r up to 1054173777737270551709 the packets that arrive right of it make 2 r + 2 levels and use 11 r + 5 words, and T is the same as before.
At least (4 ^ (2 r) - 1) / 16 packets are needed. -/
theorem second_takes_nothing (r : Nat) (hr : r ≤ 1054173777737270551709) (T : Tape) :
    ∃ t f l, 4 ^ (2 * r) ≤ 16 * t + 1 ∧ Row (2 + 2 * r) f ∧ lvs l = 35 ∧
      Trips t (app midR (rep 80878884700051073938702 wL (app midE (encG midC T))))
        (f (app (BL 0) (rep (80878884700051073938697 - 11 * r) wL (app midE (encG l T))))) := by
  obtain ⟨h1, h2, h3, h4⟩ := mid_ok
  obtain ⟨l, -, k2, -, k4⟩ := shield h4 (0 + r) midC h1
  rw [h2, h3, Nat.div_eq_of_lt (by omega)] at k4
  obtain ⟨t, f, a, b, d⟩ := lifeA midR_ok r (80878884700051073938593 - 11 * r) (k4 (T := T) (T' := T) rfl)
  rw [show 11 * r + (80878884700051073938593 - 11 * r + 9) + 100 = 80878884700051073938702 by omega, show 80878884700051073938593 - 11 * r + 95 + 9 = 80878884700051073938697 - 11 * r by omega] at d
  exact ⟨t, f, l, a, b, k2.trans h2, d⟩

/-- **Digits in one gap.**  With fewer than 4^D packets there are at most (D + 2) / 2 rounds. -/
theorem rounds_in_gap {r t D : Nat} (h : 4 ^ (2 * r) ≤ 16 * t + 1) (ht : t < 4 ^ D) : 2 * r ≤ D + 2 := by
  refine Nat.le_of_not_lt fun hlt => ?_
  have h1 : 4 ^ (D + 3) ≤ 4 ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 4 ^ (D + 3) = 64 * 4 ^ D := by rw [Nat.pow_add]; omega
  omega

/-- The count for the old row: 5 million gaps, each with fewer than 4^2400000 packets, give far fewer rounds than `second_takes_nothing` allows. -/
theorem old_row_count : 5000000 * ((2400000 + 2) / 2) * 100000000 ≤ 1054173777737270551709 := by decide

end H60438

#print axioms H60438.count_through
#print axioms H60438.shield
#print axioms H60438.lifeB_shield
#print axioms H60438.second_takes_nothing
#print axioms H60438.rounds_in_gap
