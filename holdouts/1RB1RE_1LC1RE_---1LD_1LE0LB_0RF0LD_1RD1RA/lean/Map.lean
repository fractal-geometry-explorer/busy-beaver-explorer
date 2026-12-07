import MapRules
import MapTrip
import Rules

/-!
# 1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA: halts-iff from the phase map

Hand-written.  The states of the map are the phases of a round (`MapDefs.lean` has the words; a = 01, b = 0111,
M = 0110101; lists on the left of the head are nearest-first):

* `A bl`        the round starts:      E> 0 1 a^x0 110 a^x1 ... 110 a^xk          (`bl` = [x0, ..., xk])
* `S segs rest` the carry sweeps right: segs M D> a^y0 110 a^y1 ...              (`rest` = [y0, ...])
* `B segs rest` after an empty block:   segs M 011 B> a^y0 110 ...
* `F segs T rest` the sweep stopped:   segs a^t 1 ... 1 a^t' 0 F> a^y0 110 ...   (`T` the blocks, nearest first)
* `R segs Rb`   the drains:            segs a^r 1 ... 1 a^r' D>, blank right      (`Rb` nearest first)
* `T Lb Rr`     the return:            a^l 1 ... 1 a^l' E> 1 1 a^s0 110 a^s1 ...
* `raw f`       a configuration the map advances one machine step at a time, for the shapes the rules do not cover.

`segs` lists the groups left of the blocks, nearest first: (p, g) is b^g and, beyond it, the patch P_p.  Each step of
`next` is one symbolic rule (`MapRules.lean`), the drains of a whole group (`MapTrip.lean`, any number of blocks),
or a halt (`Rules.lean`).  By `TM.halts_iff_orbit` the machine halts from blank tape if and only if the orbit of
`next` from `A [7]` (reached at step 120) stops.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace H4905

open TM

inductive State where
  | A (bl : List Nat)
  | S (segs : List (Nat × Nat)) (rest : List Nat)
  | B (segs : List (Nat × Nat)) (rest : List Nat)
  | F (segs : List (Nat × Nat)) (T rest : List Nat)
  | R (segs : List (Nat × Nat)) (Rb : List Nat)
  | T (Lb Rr : List Nat)
  | raw (f : FCfg St)

def toF : State → FCfg St
  | .A bl => ⟨[], [false, true] ++ rrest bl, .E⟩
  | .S segs rest => ⟨ML ++ lsegs segs, rrest rest, .D⟩
  | .B segs rest => ⟨[true, true, false] ++ ML ++ lsegs segs, rrest rest, .B⟩
  | .F segs T rest => ⟨false :: (blk T ++ lsegs segs), rrest rest, .F⟩
  | .R segs Rb => ⟨blk Rb ++ lsegs segs, [], .D⟩
  | .T Lb Rr => ⟨blk Lb, [true, true] ++ rrest Rr, .E⟩
  | .raw f => f

def Rel (s : State) (c : Config) : Prop := c = (toF s).toCfg

/-- One raw step. -/
def rawNext (f : FCfg St) : Option State := (TM.fstep trans f).map State.raw

theorem lands_raw (f : FCfg St) : Lands trans Rel f.toCfg (rawNext f) := by
  unfold rawNext
  cases h : TM.fstep trans f with
  | none => exact ⟨0, f.toCfg, rfl, by rw [FCfg.step_eq, h]; rfl⟩
  | some f' =>
    refine ⟨f'.toCfg, ⟨0, ?_⟩, rfl⟩
    simp only [Nat.zero_add, TM.steps, FCfg.step_eq, h, Option.map_some]

theorem lraw (s : State) : Lands trans Rel (toF s).toCfg (rawNext (toF s)) := lands_raw _

theorem lplus {s s' : State} (h : Plus trans (toF s).toCfg (toF s').toCfg) : Lands trans Rel (toF s).toCfg (some s') :=
  ⟨_, h, rfl⟩

/-! ## The map -/

def nextA (bl : List Nat) : Option State :=
  match bl with
  | [] => rawNext (toF (.A bl))
  | [x] =>
    if x % 2 = 1 ∧ 5 ≤ x then some (.R [(0, x / 2 + 1)] [1])
    else if x % 2 = 0 ∧ 4 ≤ x then some (.R [(0, x / 2 - 1)] [1, 1, 2])
    else rawNext (toF (.A bl))
  | x :: z :: t =>
    if x = 1 then
      (if 1 ≤ z then none
       else match t with
         | w :: _ => if 1 ≤ w then none else rawNext (toF (.A bl))
         | [] => rawNext (toF (.A bl)))
    else if x % 2 = 1 then some (.S [(0, x / 2)] (z :: t))
    else if x = 0 then rawNext (toF (.A bl))
    else some (.F [(0, x / 2 - 1)] [4] (z :: t))

def nextS (segs : List (Nat × Nat)) (rest : List Nat) : Option State :=
  match segs, rest with
  | (p, g + 1) :: sg, [x] =>
    if x % 2 = 0 ∧ 4 ≤ x then some (.R ((1, x / 2) :: (p, g) :: sg) [1])
    else if x % 2 = 1 ∧ 5 ≤ x then some (.R ((1, x / 2 - 1) :: (p, g) :: sg) [1, 1, 2])
    else rawNext (toF (.S segs rest))
  | (p, g + 1) :: sg, x :: z :: t =>
    if x % 2 = 0 ∧ 4 ≤ x then some (.S ((1, x / 2 - 1) :: (p, g) :: sg) (z :: t))
    else if x = 2 then some (.S ((1, 0) :: (p, g) :: sg) (z :: t))
    else if x = 0 then some (.B ((p, g + 1) :: sg) (z :: t))
    else if x % 2 = 1 ∧ 5 ≤ x then some (.F ((1, x / 2 - 1) :: (p, g) :: sg) [4] (z :: t))
    else if x = 3 then some (.F ((p, g) :: sg) [7, 2] (z :: t))
    else rawNext (toF (.S segs rest))
  | (1, 0) :: (p, g + 1) :: sg, x :: z :: t =>
    if x % 2 = 0 ∧ 6 ≤ x then some (.S ((2, x / 2 - 1) :: (p, g) :: sg) (z :: t))
    else if x % 2 = 1 ∧ 7 ≤ x then some (.F ((2, x / 2 - 1) :: (p, g) :: sg) [4] (z :: t))
    else rawNext (toF (.S segs rest))
  | _, _ => rawNext (toF (.S segs rest))

def nextB (segs : List (Nat × Nat)) (rest : List Nat) : Option State :=
  match segs, rest with
  | (p, g + 2) :: sg, [x] =>
    if x % 2 = 0 ∧ 6 ≤ x then some (.R ((3, x / 2 - 2) :: (p, g) :: sg) [1, 1, 2])
    else if x % 2 = 1 ∧ 7 ≤ x then some (.R ((3, x / 2) :: (p, g) :: sg) [1])
    else rawNext (toF (.B segs rest))
  | (p, g + 2) :: sg, x :: z :: t =>
    if x % 2 = 0 ∧ 6 ≤ x then some (.F ((3, x / 2 - 2) :: (p, g) :: sg) [4] (z :: t))
    else if x % 2 = 1 ∧ 7 ≤ x then some (.S ((3, x / 2 - 1) :: (p, g) :: sg) (z :: t))
    else rawNext (toF (.B segs rest))
  | _, _ => rawNext (toF (.B segs rest))

def nextF (segs : List (Nat × Nat)) (T rest : List Nat) : Option State :=
  match T, rest with
  | t0 :: T', [x] => some (.R segs ((x + t0 + 1) :: T'))
  | t0 :: T', x :: z :: t => some (.F segs (0 :: (x + t0 + 1) :: T') (z :: t))
  | _, _ => rawNext (toF (.F segs T rest))

/-- The blocks of the patch P_p join the blocks: its nearest block merges with the farthest one. -/
def joinP (p : Nat) (D : List Nat) : List Nat :=
  match pre p with
  | q :: u => addLast q D ++ u
  | [] => D

def nextR (segs : List (Nat × Nat)) (Rb : List Nat) : Option State :=
  match segs, Rb with
  | [(0, g + 1)], (z + 1) :: rs =>
    if valid rs = true then some (.R [] (drainN (g + 1) ((z + 1) :: rs))) else rawNext (toF (.R segs Rb))
  | (p, g + 1) :: sg, (z + 1) :: rs =>
    if valid rs = true ∧ 1 ≤ p ∧ p ≤ 3 then some (.R sg (joinP p (drainN (g + 1) ((z + 1) :: rs))))
    else rawNext (toF (.R segs Rb))
  | [], [x + 1] => some (.A [x + 1])
  | [], (q + 1) :: u :: w => some (.T (u :: w) [q + 1])
  | [(0, 0)], [x + 1] => some (.A [x + 1])
  | [(0, 0)], (q + 1) :: u :: w => some (.T (u :: w) [q + 1])
  | _, _ => rawNext (toF (.R segs Rb))

def nextT (Lb Rr : List Nat) : Option State :=
  match Lb, Rr with
  | [l], s0 :: rs => if 2 ≤ l then some (.A ((l - 2) :: (s0 + 1) :: rs)) else rawNext (toF (.T Lb Rr))
  | l :: l' :: w, s0 :: rs =>
    if l = 1 then
      if 2 ≤ l' then
        match w with
        | [] => some (.A ((l' - 2) :: 0 :: (s0 + 1) :: rs))
        | u :: w' => some (.T (u :: w') ((l' - 2) :: 0 :: (s0 + 1) :: rs))
      else rawNext (toF (.T Lb Rr))
    else if 2 ≤ l then some (.T (l' :: w) ((l - 2) :: (s0 + 1) :: rs))
    else rawNext (toF (.T Lb Rr))
  | _, _ => rawNext (toF (.T Lb Rr))

def next : State → Option State
  | .A bl => nextA bl
  | .S segs rest => nextS segs rest
  | .B segs rest => nextB segs rest
  | .F segs T rest => nextF segs T rest
  | .R segs Rb => nextR segs Rb
  | .T Lb Rr => nextT Lb Rr
  | .raw f => rawNext f

/-! ## Every state lands where `next` says -/

/-- Normalize a configuration: unfold the encodings to `cons`/`rep` and push literals into the repeats. -/
macro "map_simp" : tactic => `(tactic| simp only [FCfg.toCfg, toF, lsegs, rrest_cons, rtail_nil, rtail_cons, app_append', app_wrep,
  app_blk, leftT, bL, ML, aL, pwL0, pwL1, pwL2, pwL3, app_cons, app_nil, rep_succ, rep_zero, rep2, List.cons_append,
  List.nil_append, rot01, rot10, rot0111, rot1011, rot1101, rot1110, rot0101, rot1010, Nat.add_sub_cancel])

theorem landsA (bl : List Nat) : Lands trans Rel (toF (.A bl)).toCfg (nextA bl) := by
  match bl with
  | [] => exact lraw _
  | [x] =>
    simp only [nextA]
    split
    · next h =>
      obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y + 5 := ⟨(x - 5) / 2, by omega⟩
      rw [show (2 * y + 5) / 2 + 1 = y + 3 by omega]
      exact lplus (plus_of (rA0o y) (by map_simp) (by map_simp))
    · split
      · next h _ =>
        obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y + 4 := ⟨(x - 4) / 2, by omega⟩
        rw [show (2 * y + 4) / 2 - 1 = y + 1 by omega]
        exact lplus (plus_of (rA0e y) (by map_simp) (by map_simp))
      · exact lraw _
  | x :: z :: t =>
    simp only [nextA]
    split
    · next hx =>
      subst hx
      split
      · next hz =>
        obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
        exact halts_at (halt1S w (app (rtail t) blank)) (by map_simp) (halt1S_stop _ _)
      · next hz =>
        obtain rfl : z = 0 := by omega
        split
        · next w t' =>
          split
          · next hw =>
            obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
            exact halts_at (halt1D v (app (rtail t') blank)) (by map_simp) (halt1D_stop _ _)
          · exact lraw _
        · exact lraw _
    · split
      · next hx h =>
        obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y + 3 := ⟨(x - 3) / 2, by omega⟩
        rw [show (2 * y + 3) / 2 = y + 1 by omega]
        exact lplus (plus_of (rA1o y (app (rrest (z :: t)) blank)) (by map_simp) (by map_simp))
      · split
        · exact lraw _
        · next hx h h0 =>
          obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y + 2 := ⟨(x - 2) / 2, by omega⟩
          cases y with
          | zero =>
            rw [show (2 * 0 + 2) / 2 - 1 = 0 from rfl]
            exact lplus (plus_of (rA1e2 (app (rrest (z :: t)) blank)) (by map_simp) (by map_simp))
          | succ y =>
            rw [show (2 * (y + 1) + 2) / 2 - 1 = y + 1 by omega]
            exact lplus (plus_of (rA1e y (app (rrest (z :: t)) blank)) (by map_simp) (by map_simp))

theorem landsS (segs : List (Nat × Nat)) (rest : List Nat) :
    Lands trans Rel (toF (.S segs rest)).toCfg (nextS segs rest) := by
  unfold nextS
  split
  · next p g sg x =>
    split
    · next h =>
      obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y + 4 := ⟨(x - 4) / 2, by omega⟩
      rw [show (2 * y + 4) / 2 = y + 2 by omega]
      exact lplus (plus_of (rLe y (app (wrep g bL (pwL p ++ lsegs sg)) blank)) (by map_simp) (by map_simp))
    · split
      · next _ h =>
        obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y + 5 := ⟨(x - 5) / 2, by omega⟩
        rw [show (2 * y + 5) / 2 - 1 = y + 1 by omega]
        exact lplus (plus_of (rLo y (app (wrep g bL (pwL p ++ lsegs sg)) blank)) (by map_simp) (by map_simp))
      · exact lraw _
  · next p g sg x z t =>
    split
    · next h =>
      obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y + 4 := ⟨(x - 4) / 2, by omega⟩
      rw [show (2 * y + 4) / 2 - 1 = y + 1 by omega]
      exact lplus (plus_of (rPe y (app (wrep g bL (pwL p ++ lsegs sg)) blank) (app (rrest (z :: t)) blank))
        (by map_simp) (by map_simp))
    · split
      · next _ h =>
        subst h
        exact lplus (plus_of (rP2 (app (wrep g bL (pwL p ++ lsegs sg)) blank) (app (rrest (z :: t)) blank))
          (by map_simp) (by map_simp))
      · split
        · next _ _ h =>
          subst h
          exact lplus (plus_of (rP0 (app (wrep g bL (pwL p ++ lsegs sg)) blank) (app (rrest (z :: t)) blank))
            (by map_simp) (by map_simp))
        · split
          · next _ _ _ h =>
            obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y + 5 := ⟨(x - 5) / 2, by omega⟩
            rw [show (2 * y + 5) / 2 - 1 = y + 1 by omega]
            exact lplus (plus_of (rPo y (app (wrep g bL (pwL p ++ lsegs sg)) blank) (app (rrest (z :: t)) blank))
              (by map_simp) (by map_simp))
          · split
            · next _ _ _ _ h =>
              subst h
              exact lplus (plus_of (rP3 (app (wrep g bL (pwL p ++ lsegs sg)) blank) (app (rrest (z :: t)) blank))
                (by map_simp) (by map_simp))
            · exact lraw _
  · next p g sg x z t =>
    split
    · next h =>
      obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y + 6 := ⟨(x - 6) / 2, by omega⟩
      rw [show (2 * y + 6) / 2 - 1 = y + 2 by omega]
      exact lplus (plus_of (rNe y (app (wrep g bL (pwL p ++ lsegs sg)) blank) (app (rrest (z :: t)) blank))
        (by map_simp) (by map_simp))
    · split
      · next _ h =>
        obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y + 7 := ⟨(x - 7) / 2, by omega⟩
        rw [show (2 * y + 7) / 2 - 1 = y + 2 by omega]
        exact lplus (plus_of (rNo y (app (wrep g bL (pwL p ++ lsegs sg)) blank) (app (rrest (z :: t)) blank))
          (by map_simp) (by map_simp))
      · exact lraw _
  · exact lraw _

theorem landsB (segs : List (Nat × Nat)) (rest : List Nat) :
    Lands trans Rel (toF (.B segs rest)).toCfg (nextB segs rest) := by
  unfold nextB
  split
  · next p g sg x =>
    split
    · next h =>
      obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y + 6 := ⟨(x - 6) / 2, by omega⟩
      rw [show (2 * y + 6) / 2 - 2 = y + 1 by omega]
      exact lplus (plus_of (rBLe y (app (wrep g bL (pwL p ++ lsegs sg)) blank)) (by map_simp) (by map_simp))
    · split
      · next _ h =>
        obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y + 7 := ⟨(x - 7) / 2, by omega⟩
        rw [show (2 * y + 7) / 2 = y + 3 by omega]
        exact lplus (plus_of (rBLo y (app (wrep g bL (pwL p ++ lsegs sg)) blank)) (by map_simp) (by map_simp))
      · exact lraw _
  · next p g sg x z t =>
    split
    · next h =>
      obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y + 6 := ⟨(x - 6) / 2, by omega⟩
      rw [show (2 * y + 6) / 2 - 2 = y + 1 by omega]
      exact lplus (plus_of (rBe y (app (wrep g bL (pwL p ++ lsegs sg)) blank) (app (rrest (z :: t)) blank))
        (by map_simp) (by map_simp))
    · split
      · next _ h =>
        obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y + 7 := ⟨(x - 7) / 2, by omega⟩
        rw [show (2 * y + 7) / 2 - 1 = y + 2 by omega]
        exact lplus (plus_of (rBo y (app (wrep g bL (pwL p ++ lsegs sg)) blank) (app (rrest (z :: t)) blank))
          (by map_simp) (by map_simp))
      · exact lraw _
  · exact lraw _

theorem landsF (segs : List (Nat × Nat)) (T rest : List Nat) :
    Lands trans Rel (toF (.F segs T rest)).toCfg (nextF segs T rest) := by
  unfold nextF
  split
  · next t0 T' x =>
    exact lplus (plus_of (rFL x (app (blk (t0 :: T') ++ lsegs segs) blank)) (by map_simp)
      (by map_simp; rw [rep_add x t0]))
  · next t0 T' x z t =>
    exact lplus (plus_of (rFx x (app (blk (t0 :: T') ++ lsegs segs) blank) (app (rrest (z :: t)) blank))
      (by map_simp) (by map_simp; rw [rep_add x t0]))
  · exact lraw _

theorem plus_congr {a a' b b' : Config} (h : Plus trans a b) (e₁ : a' = a) (e₂ : b = b') : Plus trans a' b' := by
  subst e₁; subst e₂; exact h

theorem blk_join (D : List Nat) (hD : D ≠ []) (q : Nat) (u : List Nat) (Y : Tape) :
    app (blk (addLast q D ++ u)) Y = app (blk D) (app (blk (q :: u)) Y) := by
  obtain ⟨x, rs, rfl⟩ : ∃ x rs, D = x :: rs := by
    cases D with
    | nil => exact absurd rfl hD
    | cons x rs => exact ⟨x, rs, rfl⟩
  obtain ⟨x', rs', e⟩ : ∃ x' rs', addLast q (x :: rs) = x' :: rs' := by
    cases rs with
    | nil => exact ⟨_, _, rfl⟩
    | cons w u => exact ⟨_, _, rfl⟩
  rw [app_blk rs x, app_blk u q, leftT_rep, e, List.cons_append, app_blk, app_blk, leftT_append]

theorem drainN_ne (g z : Nat) (rs : List Nat) : drainN g ((z + 1) :: rs) ≠ [] := by
  cases rs with
  | nil => simp [drainN]
  | cons y t => simp [drainN]

theorem landsR (segs : List (Nat × Nat)) (Rb : List Nat) :
    Lands trans Rel (toF (.R segs Rb)).toCfg (nextR segs Rb) := by
  unfold nextR
  split
  · next g z rs =>
    split
    · next h =>
      refine lplus (plus_congr (drains g z rs h blank) ?_ ?_)
      · simp only [FCfg.toCfg, toF, lsegs, app_append', app_wrep, pwL0, List.nil_append, app_nil]
      · simp only [FCfg.toCfg, toF, lsegs, app_nil, List.append_nil]
    · exact lraw _
  · next p g sg z rs _ =>
    split
    · next h =>
      obtain ⟨hv, hp1, hp3⟩ := h
      obtain ⟨q, u, hpre⟩ : ∃ q u, pre p = q :: u := by
        rcases (show p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
      have hj : joinP p (drainN (g + 1) ((z + 1) :: rs)) = addLast q (drainN (g + 1) ((z + 1) :: rs)) ++ u := by
        simp only [joinP, hpre]
      refine lplus (plus_congr (drains g z rs hv (app (pwL p ++ lsegs sg) blank)) ?_ ?_)
      · simp only [FCfg.toCfg, toF, lsegs, app_append', app_wrep, app_nil]
      · rw [hj]
        simp only [FCfg.toCfg, toF, app_append', app_nil]
        rw [blk_join _ (drainN_ne _ _ _), ← hpre]
        rfl
    · exact lraw _
  · next x => exact lplus (plus_of (rRzs x) (by map_simp) (by map_simp))
  · next q u w => exact lplus (plus_of (rRz q (app (blk (u :: w)) blank)) (by map_simp) (by map_simp))
  · next x => exact lplus (plus_of (rRzs x) (by map_simp) (by map_simp))
  · next q u w => exact lplus (plus_of (rRz q (app (blk (u :: w)) blank)) (by map_simp) (by map_simp))
  · exact lraw _

theorem landsT (Lb Rr : List Nat) : Lands trans Rel (toF (.T Lb Rr)).toCfg (nextT Lb Rr) := by
  unfold nextT
  split
  · next l s0 rs =>
    split
    · next h =>
      obtain ⟨p, hp⟩ : ∃ p, l = 2 * p + 2 ∨ l = 2 * p + 3 := ⟨(l - 2) / 2, by omega⟩
      rcases hp with rfl | rfl
      · rw [show 2 * p + 2 - 2 = 2 * p by omega]
        exact lplus (plus_of (rT0e p (app (rrest (s0 :: rs)) blank)) (by map_simp) (by map_simp))
      · rw [show 2 * p + 3 - 2 = 2 * p + 1 by omega]
        exact lplus (plus_of (rT0o p (app (rrest (s0 :: rs)) blank)) (by map_simp) (by map_simp))
    · exact lraw _
  · next l l' w s0 rs =>
    split
    · next h1 =>
      subst h1
      split
      · next h =>
        split
        · obtain ⟨p, hp⟩ : ∃ p, l' = 2 * p + 2 ∨ l' = 2 * p + 3 := ⟨(l' - 2) / 2, by omega⟩
          rcases hp with rfl | rfl
          · rw [show 2 * p + 2 - 2 = 2 * p by omega]
            exact lplus (plus_of (rT01e p (app (rrest (s0 :: rs)) blank)) (by map_simp) (by map_simp))
          · rw [show 2 * p + 3 - 2 = 2 * p + 1 by omega]
            exact lplus (plus_of (rT01o p (app (rrest (s0 :: rs)) blank)) (by map_simp) (by map_simp))
        · next u w' =>
          obtain ⟨p, rfl⟩ : ∃ p, l' = p + 2 := ⟨l' - 2, by omega⟩
          exact lplus (plus_of (rTm1 p (app (blk (u :: w')) blank) (app (rrest (s0 :: rs)) blank))
            (by map_simp) (by map_simp))
      · exact lraw _
    · split
      · next h1 h =>
        obtain ⟨p, rfl⟩ : ∃ p, l = p + 2 := ⟨l - 2, by omega⟩
        exact lplus (plus_of (rTm p (app (blk (l' :: w)) blank) (app (rrest (s0 :: rs)) blank))
          (by map_simp) (by map_simp))
      · exact lraw _
  · exact lraw _

theorem step_rel (s : State) (c : Config) (h : Rel s c) : Lands trans Rel c (next s) := by
  subst h
  cases s with
  | A bl => exact landsA bl
  | S segs rest => exact landsS segs rest
  | B segs rest => exact landsB segs rest
  | F segs T rest => exact landsF segs T rest
  | R segs Rb => exact landsR segs Rb
  | T Lb Rr => exact landsT Lb Rr
  | raw f => exact lands_raw f

/-! ## From blank tape -/

/-- The blank run reaches `A [7]` (E> 0 1 a^7) at step 120 (checked by the kernel on the list simulator). -/
theorem blank_A7 : steps 120 init = some (toF (.A [7])).toCfg :=
  blank_reaches trans (by decide +kernel)

/-- **Halts-iff**: 1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA halts from blank tape if and only if the orbit of
`next` from `A [7]` stops. -/
theorem halts_iff : HaltsFromBlank ↔ ∃ n, orbit next (State.A [7]) n = none :=
  halts_iff_orbit (Rel := Rel) ⟨120, _, blank_A7, rfl⟩ step_rel

end H4905
