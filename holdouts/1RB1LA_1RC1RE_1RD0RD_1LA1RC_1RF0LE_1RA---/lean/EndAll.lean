import EndOfStock

/-!
# The end of a stock for every remainder mod 11: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written; the eleven records `end9` to `end19` are read off exact runs, and Lean checks them (`ends_all_ok`).

The rounds of Deep.lean stop with 9 to 19 words of the stock left.  For each of these numbers the carries that follow are a fixed list,
until the head reaches the block left of the stock and converts it (`conv_run`).  The carries after the conversion are a fixed list as
well.  They lead to bottom 0, except with 12 or 17 words left: there the list stops at a bottom from which the next packet crosses the
whole new stock (`fin`).  `stock_end_any` is the rule for every record, and `stock_end_of` lists the results.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 40000

/-- n words w as a list. -/
def Wn : Nat → List Bool
  | 0 => []
  | n + 1 => wL ++ Wn n

theorem app_Wn (n : Nat) (T : Tape) : app (Wn n) T = rep n wL T := by
  induction n with
  | zero => rfl
  | succ n ih => show app (wL ++ Wn n) T = app wL (rep n wL T); rw [← app_app, ih]

/-- How a stock ends with `words` words left: the carries before the conversion, the string the last of them meets, what it leaves right
of the front, the words the head crosses on its way back and the string it leaves, the carries after that, the new words all this uses up,
and the bottom at the end. -/
structure EndData where
  (words : Nat) (progA : List Op) (strA restF : List Bool) (back : Nat) (strC : List Bool) (progC : List Op) (used : Nat) (fin : List Bool)

/-- Carries that take nothing from the left. -/
def quiet : Op → Bool
  | .go as b => as.isEmpty && b == 0
  | _ => true

theorem quiet_resp : ∀ (p : List Op), p.all quiet = true → ∀ Y, RespP p Y Y
  | [], _, _ => rfl
  | .go as b :: p, h, Y => by
    simp only [List.all_cons, Bool.and_eq_true, quiet, List.isEmpty_iff, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact ⟨Y, rfl, quiet_resp p h Y⟩
  | .lev _ _ :: p, h, Y => quiet_resp p (by simpa [quiet] using h) Y
  | .ink _ _ :: p, h, Y => quiet_resp p (by simpa [quiet] using h) Y

def isL (o : Option (LR St)) (r : List Bool) : Bool := match o with
  | some (.exL _ r' .E) => r' == r
  | _ => false
def isR (o : Option (LR St)) (l : List Bool) : Bool := match o with
  | some (.exR _ l' .D) => l' == l
  | _ => false

/-- The check of a record whose carries start from the string S. -/
def EndData.okFrom (E : EndData) (S : List Bool) : Bool :=
  exec E.progA S == some (uL ++ E.strA) &&
  isL (lrun trans 20000 0 (E.strA ++ U 1) pk .E) (pk1 ++ (Z12 ++ E.restF)) &&
  isR (lrun trans 20000 0 (Wn E.back) E.restF .D) E.strC &&
  exec E.progC (E.strC ++ Wn (E.used - E.back)) == some E.fin &&
  E.progC.all quiet && decide (1 ≤ E.back ∧ E.back ≤ E.used)

/-- The record starts from bottom 0, `words` words of the stock and the string `XL 0`. -/
def EndData.ok (E : EndData) : Bool := E.okFrom (BL 0 ++ Wn E.words ++ XL 0)

/-- **The conversion as one packet**: the head goes through the string `strA`, turns the block behind it into m + used words w, and comes back. -/
theorem EndData.turn (E : EndData) {S : List Bool} (hE : E.okFrom S = true) {m : Nat} {Y1 Y2 Y3 Y4 : Tape} {lit e : List Bool} {as : List Nat} {b : Nat}
    (h1 : Take 1 Y1 Y2) (h2 : ConvT (m + E.used) Y2 (app lit Y3)) (h3 : runS b as lit Z12 .D = some e) (h4 : Resp as b Y3 Y4) :
    V (app E.strA Y1) (app (E.strC ++ Wn (E.used - E.back)) (rep m wL (app e Y4))) := by
  simp only [EndData.okFrom, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hE
  obtain ⟨⟨⟨⟨⟨-, kF⟩, kR⟩, -⟩, -⟩, hb, hu⟩ := hE
  intro R
  obtain ⟨Z, rfl, hv⟩ := h1
  unfold isL at kF; split at kF
  · rename_i n r' hl
    have hr := eq_of_beq kF; subst hr
    have s1 := lrun_sound trans 20000 0 _ _ _ _ hl Z R
    rw [← app_app, app_U, ← app_app, ← app_app] at s1
    obtain ⟨n2, s2⟩ := hv.lcfg (app Z12 (app E.restF R))
    obtain ⟨n3, s3⟩ := h2.run (app E.restF R)
    obtain ⟨n4, s4⟩ := runS_sound b as lit Z12 .D e h3 h4 (rep (m + E.used) cw (app E.restF R))
    obtain ⟨n5, s5⟩ := cross_cw (m + E.used) (app e Y4) (app E.restF R)
    unfold isR at kR; split at kR
    · rename_i n' l' hr
      have hr2 := eq_of_beq kR; subst hr2
      have s6 := lrun_sound trans 20000 0 _ _ _ _ hr (app (Wn (E.used - E.back)) (rep m wL (app e Y4))) R
      have ew : app (Wn E.back) (app (Wn (E.used - E.back)) (rep m wL (app e Y4))) = rep (m + E.used) wL (app e Y4) := by
        rw [app_Wn, app_Wn, ← rep_add, ← rep_add]; congr 1; omega
      rw [ew] at s6
      rw [← app_app]
      exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s1 s2) s3) s4) s5) s6⟩
    · cases kR
  · cases kF

/-- **The end of a stock, for a checked record and any string S at the start.**  Over any tape Y that answers the packets: new levels, the bottom `fin`, and a new
stock of m words, when the conversion makes m + used steps. -/
theorem stock_end_from (E : EndData) {S : List Bool} (hE : E.okFrom S = true) {m : Nat} {Y Y1 Y2 Y3 Y4 : Tape} {lit e : List Bool} {as : List Nat} {b : Nat}
    (h0 : RespP E.progA Y Y1) (h1 : Take 1 Y1 Y2) (h2 : ConvT (m + E.used) Y2 (app lit Y3))
    (h3 : runS b as lit Z12 .D = some e) (h4 : Resp as b Y3 Y4) :
    ∃ t f, 1 ≤ t ∧ Row (levs E.progA + levs E.progC) f ∧
      Trips t (app S Y) (f (app E.fin (rep m wL (app e Y4)))) := by
  have c := E.turn hE h1 h2 h3 h4
  simp only [EndData.okFrom, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hE
  obtain ⟨⟨⟨⟨⟨kA, -⟩, -⟩, kC⟩, kq⟩, -, -⟩ := hE
  obtain ⟨t1, f1, r1, k1⟩ := exec_sound _ _ _ kA h0
  obtain ⟨t2, f2, r2, k2⟩ := exec_sound _ _ _ kC (quiet_resp _ kq (rep m wL (app e Y4)))
  have k3 := Trips.add (Trips.one ⟨_, (app_app _ _ _).symm, c⟩) k2
  obtain ⟨f3, r3, k4⟩ := r1.trips k3
  refine ⟨t1 + 4 ^ levs E.progA * (1 + t2), _, ?_, r3.comp r2, ?_⟩
  · have := Nat.mul_le_mul (Nat.one_le_pow (levs E.progA) 4 (by omega)) (Nat.le_add_right 1 t2)
    omega
  · exact Trips.add k1 k4

/-- The end of a stock with one of the records below. -/
theorem stock_end_any (E : EndData) (hE : E.ok = true) {m : Nat} {Y Y1 Y2 Y3 Y4 : Tape} {lit e : List Bool} {as : List Nat} {b : Nat}
    (h0 : RespP E.progA Y Y1) (h1 : Take 1 Y1 Y2) (h2 : ConvT (m + E.used) Y2 (app lit Y3))
    (h3 : runS b as lit Z12 .D = some e) (h4 : Resp as b Y3 Y4) :
    ∃ t f, 1 ≤ t ∧ Row (levs E.progA + levs E.progC) f ∧
      Trips t (app (BL 0) (stk E.words Y)) (f (app E.fin (rep m wL (app e Y4)))) := by
  have e0 : app (BL 0) (stk E.words Y) = app (BL 0 ++ Wn E.words ++ XL 0) Y := by unfold stk; rw [← app_app, ← app_app, app_Wn]
  rw [e0]; exact stock_end_from E hE h0 h1 h2 h3 h4

/-- The rule computed over a counter: `endN` of EndOfStock.lean for any record. -/
def endE (E : EndData) (m : Nat) (as : List Nat) (b : Nat) (l : List It) : Option (List Bool × List It) :=
  (respPN E.progA l).bind fun l1 => (takeN 1 l1).bind fun l2 => (convN (m + E.used) l2).bind fun l3 =>
    (runS b as (litOf l3).1 Z12 .D).bind fun e => (respN as b (litOf l3).2).map fun l4 => (e, l4)

theorem endE_sound {E : EndData} {S : List Bool} (hE : E.okFrom S = true) {m : Nat} {as : List Nat} {b : Nat} {l l' : List It}
    {e : List Bool} (h : endE E m as b l = some (e, l')) (L : Tape) : ∃ t f, 1 ≤ t ∧ Row (levs E.progA + levs E.progC) f ∧
      Trips t (app S (encN l L)) (f (app E.fin (rep m wL (app e (encN l' L))))) := by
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
  exact stock_end_from E hE (respPN_sound E.progA h1 L) (takeN_sound h2 L) c h4 (respN_sound h5 L)

/-! ## The eleven records -/

def mkA : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true], [true, true,
    true, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true], [false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, false, true], [true, true, true, true, true,
    true, false, true, false, true, false, true, true, true, true, true, true, true, false, true]⟩
def mkB : Mark := ⟨[false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true,
    false, true], [true, true, true, true, true, true, false, true, false, true, false, true, true, true, false, true, false,
    true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true], [false, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true], [true, true, true, true, true, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true]⟩
def mkC : Mark := ⟨[false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
    false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true,
    false, true], [true, true, true, true, true, true, false, true, false, true, false, true, true, true, false, true, false,
    true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false,
    true, false, true, false, true], [false, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true,
    true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    false, true, false, true, false, true], [true, true, true, true, true, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true,
    false, true, false, true, false, true, false, true, false, true, false, true]⟩
def mkD : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true], [true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true,
    true, true, true, false, true, false, true, false, true, false, true], [false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true,
    false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true], [true, true, true,
    true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true]⟩
def mkE : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true], [true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true,
    false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true],
    [false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false,
    true, false, true, false, true, false, true], [true, true, true, true, true, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true,
    false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true]⟩
def mkF : Mark := ⟨[false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, false, true], [true, true, true, true,
    true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, false, true], [false, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, false, true], [true, true, true, true, true, true, false, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, false, true]⟩
def mkG : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false,
    true, false, true, false, true, false, true, false, true, false, true], [true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false,
    true, true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true,
    false, true, false, true], [false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false,
    true, true, true, false, true, false, true, false, true, false, true, false, true, false, true], [true, true, true, true,
    true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true,
    false, true, false, true, false, true, false, true, false, true]⟩
def mkH : Mark := ⟨[false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true], [true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true], [false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true], [true, true, true, true, true, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true]⟩

/-- 9 words left: 64 carries before the conversion and 6 after it. -/
def end9 : EndData where
  words := 9
  progA := [.go [1] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false,
    true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .lev 5 mkA, .lev 1 mkA, .go [1] 0, .ink 1 [true, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [1, 2] 2, .go [] 0, .go [] 0, .go [] 0,
    .go [1] 3, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .lev 19 mkB, .go [] 0, .go [] 1, .go [] 0, .go [] 0, .go [] 0]
  strA := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true]
  restF := [true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    false, false, false, false, false, false, false, true, true, true, true, true, false]
  back := 1
  strC := [true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    false, true]
  progC := [.go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true],
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true,
    false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, false, true, false, true, false, true, false, true], .go [] 0]
  used := 7
  fin := BL 0

/-- 10 words left: 42 carries before the conversion and 32 after it. -/
def end10 : EndData where
  words := 10
  progA := [.go [1] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false,
    true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .lev 5 mkA, .lev 1 mkA, .go [] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .go [1] 0, .ink 1 [true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0,
    .go [2] 2, .go [] 0, .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, false, true, false,
    true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0]
  strA := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true,
    true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]
  restF := [false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
    true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true,
    true, true, true, true, false, true, true, true, true, true, false]
  back := 2
  strC := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true,
    true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, false,
    true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false,
    true, true, true, true, true, true, true]
  progC := [.go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .lev 12 mkC, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .lev 5 mkA, .lev 1 mkA, .go [] 0, .go [] 0]
  used := 12
  fin := BL 0

/-- 11 words left: 47 carries before the conversion and 23 after it. -/
def end11 : EndData where
  words := 11
  progA := [.go [1] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false,
    true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .lev 5 mkA, .lev 1 mkA, .go [] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .go [] 0, .go [1, 2] 2,
    .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, true], .go [1] 3, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true,
    true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 1,
    .lev 4 mkA, .go [] 0, .go [1] 2, .go [] 0, .go [] 1, .ink 1 [true, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0]
  strA := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]
  restF := [false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    false, false, false, false, false, false, false, true, true, true, true, true, false]
  back := 2
  strC := [true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, true, true, true, true, true, true]
  progC := [.go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false,
    true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .lev 5 mkA, .lev 1 mkA, .go [] 0, .go [] 0]
  used := 12
  fin := BL 0

/-- 12 words left: 39 carries before the conversion and 5 after it. -/
def end12 : EndData where
  words := 12
  progA := [.go [1] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false,
    true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .lev 5 mkA, .lev 1 mkA, .go [] 0, .go [] 0, .go [1] 0, .go [1] 0, .go [2] 2, .go [] 0, .go [] 0,
    .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true,
    true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .lev 4 mkA, .go [] 0, .go [] 0, .go [] 0]
  strA := [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true]
  restF := [false, false, false, false, false, false, true, true, true, true, true, false, false, false, false, false, true,
    true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true,
    true, false]
  back := 4
  strC := [true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true,
    false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, false, true]
  progC := [.go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true], .go [] 0, .go [] 0, .go [] 0, .go [] 0]
  used := 4
  fin := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, true, true, true, true, false, true]

/-- 13 words left: 59 carries before the conversion and 32 after it. -/
def end13 : EndData where
  words := 13
  progA := [.go [1] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false,
    true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .lev 5 mkA, .lev 1 mkA, .go [] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .go [1, 1] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false,
    true, false, true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [2] 2, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [1] 2, .lev 13 mkD, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0]
  strA := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true,
    true, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]
  restF := [false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true,
    true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true,
    true, true, true, false, true, true, true, true, true, false]
  back := 2
  strC := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true,
    true, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false,
    true, true, true, true, true, true, true]
  progC := [.go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .lev 11 mkE, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .lev 5 mkA, .lev 1 mkA, .go [] 0, .go [] 0]
  used := 12
  fin := BL 0

/-- 14 words left: 69 carries before the conversion and 32 after it. -/
def end14 : EndData where
  words := 14
  progA := [.go [1] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false,
    true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .lev 5 mkA, .lev 1 mkA, .go [] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false,
    true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [1] 0, .go [1, 2] 2,
    .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [1] 3, .ink 2 [true, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true],
    .go [] 0, .go [] 0, .go [] 0, .go [] 1, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [1] 2,
    .lev 7 mkF, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0]
  strA := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true,
    true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true]
  restF := [false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true,
    false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false]
  back := 2
  strC := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true,
    true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, false,
    true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true]
  progC := [.go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .lev 12 mkG, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true,
    true, true, true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .lev 5 mkA, .lev 1 mkA, .go [] 0, .go [] 0]
  used := 12
  fin := BL 0

/-- 15 words left: 73 carries before the conversion and 32 after it. -/
def end15 : EndData where
  words := 15
  progA := [.go [1] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false,
    true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .lev 5 mkA, .lev 1 mkA, .go [] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .go [1] 0, .ink 1 [true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false,
    true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [2] 2,
    .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true],
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true,
    true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 1, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [1] 2, .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true], .go [] 0,
    .go [1] 2, .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true],
    .go [] 0, .go [] 1, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, true, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true], .go [] 0, .go [1] 2, .go [] 0, .go [] 0, .go [] 0, .go [1] 2, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0]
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

/-- 16 words left: 59 carries before the conversion and 6 after it. -/
def end16 : EndData where
  words := 16
  progA := [.go [1] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false,
    true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .lev 5 mkA, .lev 1 mkA, .go [] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false,
    true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true],
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .lev 4 mkA, .go [] 0, .go [1, 2] 2, .go [1] 3, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true], .go [] 0,
    .go [] 1, .go [] 0, .go [] 0, .go [] 0]
  strA := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true]
  restF := [true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    false, false, false, false, false, false, false, true, true, true, true, true, false]
  back := 1
  strC := [true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true,
    false, true]
  progC := [.go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true],
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true,
    false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, false, true, false, true, false, true, false, true], .go [] 0]
  used := 7
  fin := BL 0

/-- 17 words left: 56 carries before the conversion and 9 after it. -/
def end17 : EndData where
  words := 17
  progA := [.go [1] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false,
    true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .lev 5 mkA, .lev 1 mkA, .go [] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false,
    true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true],
    .go [] 0, .go [] 0, .go [] 0, .go [1] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, false,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .lev 5 mkA, .go [] 0, .go [] 0, .go [] 0, .go [1, 2] 2,
    .go [] 0, .go [] 0, .go [] 0, .go [1] 3, .go [] 0, .go [] 0]
  strA := [true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false,
    true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true]
  restF := [true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, true, true, false, false,
    false, false, false, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false,
    false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true,
    true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, true, true,
    true, true, true, false, true, true, true, true, true, false]
  back := 1
  strC := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true,
    false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true]
  progC := [.go [] 0, .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true], .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0]
  used := 7
  fin := [true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true]

/-- 18 words left: 89 carries before the conversion and 6 after it. -/
def end18 : EndData where
  words := 18
  progA := [.go [1] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false,
    true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .lev 5 mkA, .lev 1 mkA, .go [] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false,
    true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true],
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .lev 5 mkA, .go [] 0, .go [] 0, .go [] 0, .go [1] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [1, 2] 2, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 1,
    .lev 15 mkH, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 1, .lev 5 mkA, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0]
  strA := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true,
    true, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, true, true, true, true, true, true]
  restF := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false,
    true, true, true, true, true, false]
  back := 1
  strC := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true,
    true, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false,
    true, false, true, false, true, false, true, true, true, false, true, false, true, false, true]
  progC := [.go [] 0, .go [] 0, .go [] 0, .go [] 0, .lev 7 mkA, .go [] 0, .go [] 0]
  used := 3
  fin := BL 0

/-- 19 words left: 66 carries before the conversion and 6 after it. -/
def end19 : EndData where
  words := 19
  progA := [.go [1] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false,
    true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false,
    true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .lev 5 mkA, .lev 1 mkA, .go [] 0, .go [] 0, .go [1] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true,
    true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true,
    true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, false, true, false,
    true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0,
    .ink 2 [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true],
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 1 [true, true, true, true, true, true, true, true, false, true, false, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true], .go [] 0, .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .lev 5 mkA, .lev 1 mkA, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [1,
    2, 3] 3, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .ink 2 [true, true, true, true, true, true, true,
    true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true], .go [] 0, .go [] 0,
    .go [] 0, .go [] 0, .lev 3 mkA, .go [] 0, .go [] 0, .go [] 0, .go [] 0, .go [] 0]
  strA := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true,
    false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true]
  restF := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false]
  back := 1
  strC := [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true,
    true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true,
    false, true, true, true, false, true, false, true, false, true]
  progC := [.go [] 0, .go [] 0, .go [] 0, .go [] 0, .lev 6 mkA, .go [] 0, .go [] 0]
  used := 3
  fin := BL 0

def endsAll : List EndData := [end9, end10, end11, end12, end13, end14, end15, end16, end17, end18, end19]

theorem ends_all_ok : endsAll.all EndData.ok = true := by decide +kernel

/-- The words left, the new levels, the words by which the new stock is shorter than the conversion was long, and whether the bottom is
number 0 at the end. -/
theorem ends_all_table : endsAll.map (fun E => (E.words, levs E.progA + levs E.progC, E.used, E.fin == BL 0)) =
    [(9, 3, 7, true),
     (10, 5, 12, true),
     (11, 5, 12, true),
     (12, 3, 4, false),
     (13, 6, 12, true),
     (14, 6, 12, true),
     (15, 5, 12, true),
     (16, 3, 7, true),
     (17, 3, 7, false),
     (18, 6, 3, true),
     (19, 6, 3, true)] := by decide +kernel

/-- **Every stock of 9 words or more ends by one of the records**: it has 11 r + k words with k from 9 to 19. -/
theorem stock_split (n : Nat) (h : 9 ≤ n) : ∃ r, ∃ E ∈ endsAll, n = 11 * r + E.words := by
  have key : ∀ k, 9 ≤ k → k < 20 → ∃ E ∈ endsAll, E.words = k := by
    intro k h1 h2
    have := (List.mem_map (f := EndData.words) (l := endsAll) (b := k)).mp (by
      rw [show endsAll.map EndData.words = [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] from rfl]
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    exact this
  obtain ⟨E, h1, h2⟩ := key ((n - 9) % 11 + 9) (by omega) (by omega)
  exact ⟨(n - 9) / 11, E, h1, by omega⟩

end H60438

#print axioms H60438.stock_end_any
#print axioms H60438.ends_all_ok
#print axioms H60438.stock_split
