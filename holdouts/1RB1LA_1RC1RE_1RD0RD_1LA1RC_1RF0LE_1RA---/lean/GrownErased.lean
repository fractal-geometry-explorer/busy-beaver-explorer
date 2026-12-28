import GrownErasedCells
import GrownCounter

/-!
# A real gap where a packet erases a run: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  At the gap of 776437293120490309813309 cells the string in front of the gap ends at a run of 194109323280122577453331 ones, and a counter of 33 digits stands behind the string left of that run.
A packet erases the run.  Here this is followed with the real string and the real counter, and nothing is assumed about the tape further left.

* `calm_answers`: `calm_lasts` (GrownTwice.lean) without its assumption on the tape, if the levels are in a closed list and the counter lets enough crossings through.
* `prog_long`: a string with a program answers as many packets as the program has.
* `erased_gap`: the real gap.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-- Levels that lead to a closed list can be put in front of it. -/
theorem Closed.more {A G : List Node} (hG : Closed G) (h1 : ∀ N ∈ A, N.ok = true) (h2 : (A.all fun N => (A ++ G).any fun N1 => decide (N1.K = N.K1)) = true) : Closed (A ++ G) := by
  intro N hN
  rcases List.mem_append.mp hN with h | h
  · obtain ⟨N1, a, b⟩ := List.any_eq_true.mp (List.all_eq_true.mp h2 N h)
    exact ⟨h1 N h, N1, a, of_decide_eq_true b⟩
  · obtain ⟨a, N1, b, c⟩ := hG N h
    exact ⟨a, N1, List.mem_append_right _ b, c⟩

/-- **The packets go on until the counter has answered about 4 C of them.**  The digit Y0 stands behind the string.  `hH`: when it has become a stock and two or three of its words are left, enough crossings get
through. -/
theorem calm_answers {c : CalmC} (h : c.ok = true) {L : List Node} {rest : List Bool} (hd : c.x.deep L rest = true) (hL : Closed L) (hv : L.all (fun N => decide (N.K.w ≤ 175)) = true) {M0 : Mark} (hM : M0.ok = true)
    {W0 Y0 : Tape} {k0 n0 r C : Nat} (hY : Own M0 W0 k0 n0 Y0) (hC : Long C W0) (hH : Hands M0 W0 (6 * (r / 4) + 101) C (r / 4 + 46)) (hk : 2 ^ (r / 4 + 51) ≤ k0) (hR : 3 * n0 + k0 + 2 * 2 ^ (r / 4 + 51) ≤ 12 * C)
    (hN : 256 * C + 1 ≤ 4 ^ r) {n : Nat} (hn : 3000 ≤ n) (ho : n % 2 = c.o.toNat) {ms : List Nat} (hm : c.x.room (2 ^ (r / 4 + 51)) C ms) (hf : c.x.fits ms) (hK : fill n + 1000 + c.x.slack ms ≤ 4 * C + 3) :
    ∃ Z k R, 1000 ≤ k ∧ 4 * C + 3 ≤ R + (fill n + 1000 + c.x.slack ms) ∧ ∀ j, j ≤ R → ∃ f Y', Row (levs c.p + levs c.q) f ∧ Has c.x.M Z (k + j) (R - j) Y' ∧
      Trips (c.packets + 4 ^ (levs c.p + levs c.q) * j) (app c.F (rep (6 * n + 7) [true] (c.x.tape ms (app rest Y0)))) (f Y') := by
  have h1 := h
  simp only [CalmC.ok, Bool.and_eq_true] at h1
  have z := sizes hN
  obtain ⟨h2, -⟩ := B.sure z hL hv hM hY hC hH hk (z.fits hR) _ h1.2 hd _ hm
  obtain ⟨Z, k, R, a, b, d⟩ := calm_lasts h hn ho hf (r := 4 * C + 3 - c.x.slack ms) (by omega) (h2 _ (by omega))
  exact ⟨Z, k, R, a, by omega, d⟩

theorem prog_long {p : List Op} {s s' : List Bool} (h : exec p s = some s') (hq : p.all quiet = true) {N : Nat} (hN : N ≤ cost p) (Y : Tape) : Long N (app s Y) := by
  obtain ⟨f, -, h2⟩ := exec_cost _ _ _ h (quiet_resp _ hq Y)
  exact Long.less ⟨_, h2⟩ hN

/-! ## The real gap -/

theorem er_closed : Closed (erNodes ++ nodeList) := node_closed.more erNodes_ok (by decide +kernel)

theorem er_weight : ((erNodes ++ nodeList).all fun N => decide (N.K.w ≤ 175)) = true := by
  rw [List.all_append, node_weight]; decide +kernel

theorem erC_ok : erC.ok = true := by decide +kernel

theorem erC_deep : erC.x.deep (erNodes ++ nodeList) erRest = true := by decide +kernel

theorem erS_ok : (exec erP erS).isSome = true ∧ erP.all quiet = true ∧ 2 * 10 ^ 9 ≤ cost erP := by decide +kernel

theorem er_at : erAt.length = erRow.length ∧ ∀ x ∈ erAt, x.2 < 4 ∧ 23300 ≤ 2 * (x.1 + 1) ∧ 2 * (x.1 + 1) ≤ 10 ^ 22 := by decide +kernel

theorem er_gain : 161 < gains erRow := by decide +kernel

theorem er_more : erMore.all Piece.ok = true ∧ lvs erMore = 23 := by decide +kernel

/-- The string of the certificate. -/
def B.str : B → List Bool
  | .lev c G .. => c :: G
  | _ => []

theorem er_slack : erC.x.slack [] = 0 := rfl

theorem erC_nums : levs erC.p + levs erC.q = 0 ∧ erC.packets = 5 := by decide +kernel

/-- The certificate starts the string behind the run. -/
theorem er_tape (Y : Tape) : erC.x.tape [] (app erRest Y) = app erG Y := by
  have h : erC.x.str ++ erRest = erG := by decide +kernel
  rw [← h, ← app_app]; rfl

/-- The counter answers 14 * 10^22 packets, whatever stands further left. -/
theorem er_long (T : Tape) : Long (14 * 10 ^ 22) (encG erMore (app erS T)) := by
  obtain ⟨h1, h2, h3⟩ := erS_ok
  obtain ⟨s, h1⟩ := Option.isSome_iff_exists.mp h1
  exact count_long er_more.1 (prog_long h1 h2 (by rw [er_more.2]; omega) T)

/-- **At this gap the packets come back.**  In front of the gap stand the string `erC.F`, the run of ones, the string `erG`, the counter `erTop` with its 33 digits and the string `erS`, as in the real run.  The
first five packets erase the run and turn it into a digit with its own marker; then this digit counts on for 5 * 10^23 packets or more.
Row 0 f: only inert strings stand in front of it.  T is the rest of the row, and nothing is assumed about it. -/
theorem erased_gap (T : Tape) : ∃ Z k R, 1000 ≤ k ∧ 5 * 10 ^ 23 ≤ R ∧ ∀ j, j ≤ R → ∃ f Y', Row 0 f ∧ Has erC.x.M Z (k + j) (R - j) Y' ∧
    Trips (5 + j) (app erC.F (rep 194109323280122577453331 [true] (app erG (encG erTop (app erS T))))) (f Y') := by
  have own : Own em6 (encG (rowP erRow erAt erMore) (app erS T)) 12131832705007661090770 0 (encG erTop (app erS T)) :=
    ⟨6065916352503830545385, 0, _, 0, by rw [erTop, encG_lev], by omega, rfl, by omega, rfl⟩
  have dig := row_digits (A := 10 ^ 22) (B := 23300) (er_long T) erRow erAt er_at.1 er_at.2
  obtain ⟨Z, k, R, a, b, d⟩ := calm_answers erC_ok erC_deep er_closed er_weight (r := 43) (C := 14 * 10 ^ 22) (by decide +kernel) own (dig.long (by omega) (by omega) erRow_ok)
    ((row_hands (J0 := 161) (by omega) (by omega) erRow erRow_ok dig (Nat.le_refl _) er_gain).late _) (by omega) (by omega) (by omega) (n := erN) (by unfold erN; omega) (by decide +kernel) (ms := []) trivial trivial
    (by rw [er_slack]; unfold fill erN; omega)
  refine ⟨Z, k, R, a, by rw [er_slack] at b; unfold fill erN at b; omega, fun j hj => ?_⟩
  obtain ⟨f, Y', h1, h2, h3⟩ := d j hj
  rw [er_tape, erC_nums.1, erC_nums.2, Nat.pow_zero, Nat.one_mul] at h3
  rw [erC_nums.1] at h1
  exact ⟨f, Y', h1, h2, h3⟩

end H60438

#print axioms H60438.erased_gap
