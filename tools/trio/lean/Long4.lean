import ZCount

/-!
# The fourth layer of `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC`: the long block as a list of digits

`Block3.lean` leaves the tape `R` behind the third block, which has to answer `sched3 (2^k)` in every width `k ≥ 7`.
From width 13 on, `R` is `(011)^6` followed by one long block of digits `0011 0001 0111` running to the end of the tape;
a digit may also be a half-cleared `0000` (`hole`). The word `(011)^6` multiplies every visit by 8 (`us_word`,
`ZCount.lean`). This file proves what the visits do to the block, for every list of digits:

* a visit in `E` (`incD`) adds 1, lowest digit first, with carries; it breaks off at a hole or past the last digit;
* a look in `C` (`lookD`) passes the zeros; the first other digit decides: a 1 becomes a hole, a hole becomes 0, and a 2
  becomes 0 and adds 4 to the digits above it; a look that passes every digit adds a digit 0 at the end of the tape.

`runD l ds` applies the visits of `l` to the list `ds`, or is `none` if one of them breaks off (`runD_ok`). So
(`machine3_of_model`) the machine never halts if the digit map `runD (dbls 6 (sched3 (2^k)))`, started at width 13
from `d13 = 2 1 2 2 1 0 2 0^2668`, never breaks off. This is a statement about lists of digits only. The start at width
13 (31,860,224 steps) is evaluated by compiled code (`native_decide`); everything else is checked by the kernel.
-/

set_option maxRecDepth 20000

namespace Trio

open TM

def hw : List Bool := bits [0,0,0,0]

theorem look_one {X0 : Tape}  :
    AnsB .C (app (zd 1) X0) (app hw X0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app (zd 1) X0, .C⟩ = some (onL L (app hw X0) .B) := rfl
  exact s0

theorem look_hole {X0 : Tape}  :
    AnsB .C (app hw X0) (app (zd 0) X0) (7) := by
  intro L
  have s0 : steps 7 ⟨L, app hw X0, .C⟩ = some (onL L (app (zd 0) X0) .B) := rfl
  exact s0

theorem look_two {X0 X1 X2 X3 X4 : Tape} {j1 j2 j3 j4 : Nat} (h1 : AnsB .E X0 X1 j1) (h2 : AnsB .E X1 X2 j2) (h3 : AnsB .E X2 X3 j3) (h4 : AnsB .E X3 X4 j4) :
    AnsB .C (app (zd 2) X0) (app (zd 0) X4) (4 + j1 + 3 + j2 + 5 + j3 + 3 + j4 + 4) := by
  intro L
  have s0 : steps 4 ⟨L, app (zd 2) X0, .C⟩ = some ⟨app (bits [0,0,0,1]) L, X0, .E⟩ := rfl
  have s1 : steps 3 (onL (app (bits [0,0,0,1]) L) X1 .B) = some ⟨app (bits [0,1,0,1]) L, X1, .E⟩ := rfl
  have s2 : steps 5 (onL (app (bits [0,1,0,1]) L) X2 .B) = some ⟨app (bits [0,0,1,1]) L, X2, .E⟩ := rfl
  have s3 : steps 3 (onL (app (bits [0,0,1,1]) L) X3 .B) = some ⟨app (bits [0,1,1,1]) L, X3, .E⟩ := rfl
  have s4 : steps 4 (onL (app (bits [0,1,1,1]) L) X4 .B) = some (onL L (app (zd 0) X4) .B) := rfl
  exact steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (s0) (h1 _)) s1) (h2 _)) s2) (h3 _)) s3) (h4 _)) s4


inductive Dg where
  | z0 | z1 | z2 | hole
  deriving DecidableEq, Repr

def dw : Dg → List Bool
  | .z0 => zd 0
  | .z1 => zd 1
  | .z2 => zd 2
  | .hole => hw

/-- The digits, lowest first, in front of `X`. -/
def dt : List Dg → Tape → Tape
  | [], X => X
  | d :: r, X => app (dw d) (dt r X)

def incD : List Dg → Option (List Dg)
  | [] => none
  | .z0 :: r => some (.z1 :: r)
  | .z1 :: r => some (.z2 :: r)
  | .z2 :: r => (incD r).map (.z0 :: ·)
  | .hole :: _ => none

def incN : Nat → List Dg → Option (List Dg)
  | 0, ds => some ds
  | n + 1, ds => (incD ds).bind (incN n)

def lookD : List Dg → Option (List Dg)
  | [] => some [.z0]
  | .z0 :: r => (lookD r).map (.z0 :: ·)
  | .z1 :: r => some (.hole :: r)
  | .hole :: r => some (.z0 :: r)
  | .z2 :: r => (incN 4 r).map (.z0 :: ·)

def runD : List St → List Dg → Option (List Dg)
  | [], ds => some ds
  | .C :: l, ds => (lookD ds).bind (runD l)
  | .E :: l, ds => (incD ds).bind (runD l)
  | _ :: _, _ => none

theorem incD_ok : ∀ {ds ds' : List Dg}, incD ds = some ds' → ∃ j, AnsB .E (dt ds blank) (dt ds' blank) j
  | [], _, h => by simp [incD] at h
  | .z0 :: r, _, h => by simp only [incD, Option.some.injEq] at h; subst h; exact ⟨_, z_zero _⟩
  | .z1 :: r, _, h => by simp only [incD, Option.some.injEq] at h; subst h; exact ⟨_, z_one _⟩
  | .hole :: r, _, h => by simp [incD] at h
  | .z2 :: r, ds', h => by
    cases hr : incD r with
    | none => simp [incD, hr] at h
    | some r' =>
      simp only [incD, hr, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨j, hj⟩ := incD_ok hr
      exact ⟨_, z_two hj⟩

theorem incN_ok (n : Nat) : ∀ {ds ds' : List Dg}, incN n ds = some ds' →
    ZAns (List.replicate n .E) (dt ds blank) (dt ds' blank) := by
  induction n with
  | zero => intro ds ds' h; simp only [incN, Option.some.injEq] at h; subst h; exact .nil _
  | succ n ih =>
    intro ds ds' h
    cases hd : incD ds with
    | none => simp [incN, hd] at h
    | some d1 =>
      simp only [incN, hd, Option.bind_some] at h
      obtain ⟨j, hj⟩ := incD_ok hd
      exact .cons hj (ih h)

theorem lookD_ok : ∀ {ds ds' : List Dg}, lookD ds = some ds' → ∃ j, AnsB .C (dt ds blank) (dt ds' blank) j
  | [], _, h => by simp only [lookD, Option.some.injEq] at h; subst h; exact ⟨_, look_blank⟩
  | .z1 :: r, _, h => by simp only [lookD, Option.some.injEq] at h; subst h; exact ⟨_, look_one⟩
  | .hole :: r, _, h => by simp only [lookD, Option.some.injEq] at h; subst h; exact ⟨_, look_hole⟩
  | .z0 :: r, ds', h => by
    cases hr : lookD r with
    | none => simp [lookD, hr] at h
    | some r' =>
      simp only [lookD, hr, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨j, hj⟩ := lookD_ok hr
      exact ⟨_, z_look hj⟩
  | .z2 :: r, ds', h => by
    cases hr : incN 4 r with
    | none => simp [lookD, hr] at h
    | some r' =>
      simp only [lookD, hr, Option.map_some, Option.some.injEq] at h
      subst h
      have h4 := incN_ok 4 hr
      obtain ⟨_, _, h1, h4⟩ := zans_cons h4
      obtain ⟨_, _, h2, h4⟩ := zans_cons h4
      obtain ⟨_, _, h3, h4⟩ := zans_cons h4
      obtain ⟨_, _, h5, h4⟩ := zans_cons h4
      cases zans_nil h4
      exact ⟨_, look_two h1 h2 h3 h5⟩

/-- **The long block, any list of digits.** -/
theorem runD_ok : ∀ {l : List St} {ds ds' : List Dg}, runD l ds = some ds' → ZAns l (dt ds blank) (dt ds' blank)
  | [], _, _, h => by simp only [runD, Option.some.injEq] at h; subst h; exact .nil _
  | .C :: l, ds, ds', h => by
    cases hd : lookD ds with
    | none => simp [runD, hd] at h
    | some d1 =>
      simp only [runD, hd, Option.bind_some] at h
      obtain ⟨j, hj⟩ := lookD_ok hd
      exact .cons hj (runD_ok h)
  | .E :: l, ds, ds', h => by
    cases hd : incD ds with
    | none => simp [runD, hd] at h
    | some d1 =>
      simp only [runD, hd, Option.bind_some] at h
      obtain ⟨j, hj⟩ := incD_ok hd
      exact .cons hj (runD_ok h)
  | .A :: _, _, _, h | .B :: _, _, _, h | .D :: _, _, _, h | .F :: _, _, _, h => by simp [runD] at h

/-! ## The layer -/

theorem W3_E : ∀ u, u < 81 → ∀ s ∈ W3 u, s = St.E := by decide

theorem CE_sched3 (N : Nat) : CE (sched3 N) := by
  intro s hs
  simp only [sched3, List.mem_append, List.mem_replicate] at hs
  rcases hs with (hs | ⟨_, rfl⟩) | ⟨_, rfl⟩
  · exact .inr (W3_E _ (Nat.mod_lt _ (by decide)) s hs)
  · exact .inl rfl
  · exact .inr rfl

theorem width4 (N : Nat) {ds ds' : List Dg} (h : runD (dbls 6 (sched3 N)) ds = some ds') :
    ZAns (sched3 N) (us 6 (dt ds blank)) (us 6 (dt ds' blank)) :=
  us_word 6 _ (CE_sched3 N) (runD_ok h)

/-! ## From any width `k ≥ 7` -/

theorem vst_next' (k j : Nat) : bE (2 ^ (k + j)) % 81 = vst (2 ^ (k + (j + 1))) := by
  simp only [vst, Nat.pow_succ, ← Nat.add_assoc]
  rw [Nat.mul_div_cancel _ (by decide)]

theorem never_halts_R (k : Nat) (hk : 7 ≤ k) (R : Nat → Tape)
    (h : ∀ j, ZAns (sched3 (2 ^ (k + j))) (R j) (R (j + 1))) :
    ¬ Halts trans ⟨counter k 0, app P0 (blk 0 (zb (vst (2 ^ k)) (R 0))), .A⟩ := by
  have hN : ∀ j, 128 ≤ 2 ^ (k + j) := fun j => by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k + j); simpa using this
  have hz : ∀ j, ZAns (sched (2 ^ (k + j))) (zb (vst (2 ^ (k + j))) (R j)) (zb (vst (2 ^ (k + (j + 1)))) (R (j + 1))) :=
    fun j => by rw [← vst_next']; exact width3 _ (hN j) (h j)
  have hw : ∀ j, ∃ Y, Answers .E (2 * 2 ^ (k + j)) (blk 0 (zb (vst (2 ^ (k + j))) (R j))) Y ∧
      Answers .F (2 * 2 ^ (k + j)) Y (blk 0 (zb (vst (2 ^ (k + (j + 1)))) (R (j + 1)))) :=
    fun j => width _ (by have := hN j; omega) (hz j)
  have := never_halts_P0 k (fun j => blk 0 (zb (vst (2 ^ (k + j))) (R j))) (fun j => (hw j).choose)
    (fun j => (hw j).choose_spec.1) (fun j => (hw j).choose_spec.2)
  simpa using this

/-! ## The machine from width 13 -/

def d13 : List Dg := [.z2, .z1, .z2, .z2, .z1, .z0, .z2] ++ List.replicate 2668 .z0

theorem dt_eq : ∀ (ds : List Dg) (X : Tape), dt ds X = app (ds.flatMap dw) X
  | [], _ => rfl
  | d :: r, X => by rw [List.flatMap_cons, ← app_app, ← dt_eq r X]; rfl

def list13 : List Bool :=
  P0 ++ (bits [1,0,0,1, 1,0,0,1, 1,0,0,1, 1,0,1,1] ++ (bits [0,1,1,1, 0,0,0,1, 0,0,0,1, 0,0,1,1] ++
    (bits [0,1,1, 0,1,1, 0,1,1, 0,1,1, 0,1,1, 0,1,1] ++ d13.flatMap dw)))

theorem vst13 : vst (2 ^ 13) = 14 := by decide

theorem start13 : steps 31860224 (blankCfg .A) =
    some ⟨counter 13 0, app P0 (blk 0 (zb (vst (2 ^ 13)) (us 6 (dt d13 blank)))), .A⟩ := by
  have h : steps 31860224 (blankCfg .A) = some ⟨counter 13 0, app list13 blank, .A⟩ :=
    blank_reaches trans (c := ⟨cells 13 0, list13, .A⟩) (by native_decide)
  have hb : ∀ Y, app (bits [1,0,0,1, 1,0,0,1, 1,0,0,1, 1,0,1,1]) Y = blk 0 Y := fun _ => rfl
  have hz : ∀ Y, app (bits [0,1,1,1, 0,0,0,1, 0,0,0,1, 0,0,1,1]) Y = zb 14 Y := fun _ => rfl
  have hu : ∀ Y, app (bits [0,1,1, 0,1,1, 0,1,1, 0,1,1, 0,1,1, 0,1,1]) Y = us 6 Y := fun _ => rfl
  have e : app list13 blank = app P0 (blk 0 (zb 14 (us 6 (dt d13 blank)))) := by
    rw [list13, ← app_app, ← app_app, ← app_app, ← app_app, ← dt_eq, hu, hz, hb]
  rw [h, vst13, e]

/-- **The fourth layer.** `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` never halts if the digit map, started at width 13
from `d13`, never breaks off: `D 0 = d13` and `runD (dbls 6 (sched3 (2^k))) (D j) = some (D (j+1))` for `k = 13 + j`. -/
theorem machine3_of_model (D : Nat → List Dg) (h0 : D 0 = d13)
    (h : ∀ j, runD (dbls 6 (sched3 (2 ^ (13 + j)))) (D j) = some (D (j + 1))) :
    ¬ Halts trans (blankCfg .A) := by
  rw [halts_iff_of_steps trans start13, ← h0]
  exact never_halts_R 13 (by decide) (fun j => us 6 (dt (D j) blank)) (fun j => width4 _ (h j))

end Trio
