import Machine
import M127908
import TM.Sync
import TM.Fin

/-!
# The twin tables part only at the right end

Written by hand (the list `rows` by a script).  Kernel only.

`1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE` (Y) is the table of `1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE` (X)
with the states renamed (`ren`).  After 1,598 steps of X and 447 steps of Y the two tapes, heads and states are the same up to the
last cells at the right end: X's tape is `m ++ tX`, Y's is `m ++ tY`, with `(tX, tY)` one of the six pairs in
`rows`.  When the head enters such an end from the left in the state named in the row, both machines come back out of it
over the same cell, in the same state, and leave the next pair of the cycle behind the same new cells (`visit_ok`).

So the two runs stay the same outside the end as long as every arrival at the end is in the right state.
`GoodArrivals` says that, about X's run alone.  It is **not proved**; it was checked by computation only.

* `halts_iff_of_good`: if X's run has only good arrivals, X halts from blank tape if and only if Y does.
* `halts_iff_or_bad`: with no condition, the two halt together, or X's run has a wrong arrival.
-/

namespace Twin

open TM TM.Sync

abbrev X := H88925.trans
abbrev Y := H127908.trans

/-- X's states as Y's. -/
def ren : H88925.St → H127908.St
  | .A => .F | .B => .A | .C => .B | .D => .C | .E => .D | .F => .E

theorem ren_trans (s : H88925.St) (b : Bool) : Y (ren s) b = (X s b).map (fun t => (t.1, t.2.1, ren t.2.2)) := by
  cases s <;> cases b <;> rfl

/-- One pair of right ends and the visit to it: X's end, Y's end, the state of the arrival, steps and blank cells used
by X, the same for Y, the cells that become common, the state of the exit, the number of the next row. -/
structure Row where
  tX : List Bool
  tY : List Bool
  s : H88925.St
  nX : Nat
  zX : Nat
  nY : Nat
  zY : Nat
  pre : List Bool
  s' : H88925.St
  next : Nat

def rows : List Row := [
  ⟨[true, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true],
   [true, false, false, true, false, true, true, true, true, true, true],
   .A, 147, 0, 49, 3, [], .C, 1⟩,
  ⟨[true, false, false, true, false, true, false, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, true, true, true, true, true],
   [true, false, true, true, true, true, true, false, true, true, true, true, true, true],
   .A, 185, 3, 29, 0, [true], .C, 2⟩,
  ⟨[false, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, true],
   [false, false, true, false, true, false, false, true, false, true, true, true, true],
   .F, 163, 0, 57, 4, [false, true, true, true, true, true, true, true, false, true], .B, 3⟩,
  ⟨[true, true, true, true, true, true, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, true, true, true],
   [true, true, true, true, true, true, true],
   .F, 3, 0, 3, 0, [], .C, 4⟩,
  ⟨[true, false, true, true, true, true, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, true, true, true],
   [true, false, true, true, true, true, true],
   .A, 151, 4, 67, 9, [], .C, 5⟩,
  ⟨[true, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true],
   [true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true],
   .A, 201, 9, 29, 0, [true, false, false, true, false], .C, 0⟩]

/-- The run of a window over `n` steps ends just left of it, on cell `a`, with `r` to the right of that cell. -/
def lands {Q : Type} [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q)) (n : Nat) (a : Bool) (w : List Bool)
    (s : Q) (r : List Bool) (s' : Q) : Bool :=
  match wrun δ n ⟨[a], w, s⟩ with
  | .ok ⟨[], r', q⟩ => decide (r' = a :: r) && decide (q = s')
  | _ => false

theorem lands_ok {Q : Type} [DecidableEq Q] {δ : Q → Bool → Option (Bool × Dir × Q)} {n : Nat} {a : Bool}
    {w r : List Bool} {s s' : Q} (h : lands δ n a w s r s' = true) (L R : Tape) :
    steps δ n ⟨cons a L, app w R, s⟩ = some ⟨L, cons a (app r R), s'⟩ := by
  unfold lands at h
  split at h
  · rename_i r' q hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact wrun_ok δ n hw L R
  · cases h

def zeros (k : Nat) : List Bool := List.replicate k false

theorem app_zeros : ∀ k : Nat, app (zeros k) blank = blank
  | 0 => rfl
  | k + 1 => by
    show cons false (app (zeros k) blank) = blank
    rw [app_zeros k, cons_false_blank]

theorem app_pad (w : List Bool) (k : Nat) : app (w ++ zeros k) blank = app w blank := by
  rw [← app_app, app_zeros]

/-- The two visits of a row, on a window with enough blank cells; `e` more blank cells may be left over. -/
def rowOK (r : Row) (r' : Row) : Bool :=
  decide (0 < r.nX) && decide (0 < r.nY) &&
  [false, true].all (fun a =>
    lands X r.nX a (r.tX ++ zeros r.zX) r.s
      (r.pre ++ r'.tX ++ zeros (r.tX.length + r.zX - r.pre.length - r'.tX.length)) r.s' &&
    lands Y r.nY a (r.tY ++ zeros r.zY) (ren r.s)
      (r.pre ++ r'.tY ++ zeros (r.tY.length + r.zY - r.pre.length - r'.tY.length)) (ren r.s'))

def rowsOK : Bool := rows.all (fun r => rows.any (fun r' => rowOK r r'))

theorem rowsOK_true : rowsOK = true := by decide +kernel

/-- Both machines leave the end the same way, for every tape `L` to the left. -/
theorem visit_ok {r : Row} (hr : r ∈ rows) : ∃ r' ∈ rows, 0 < r.nX ∧ 0 < r.nY ∧ ∀ (a : Bool) (L : Tape),
    steps X r.nX ⟨cons a L, app r.tX blank, r.s⟩ = some ⟨L, cons a (app r.pre (app r'.tX blank)), r.s'⟩ ∧
    steps Y r.nY ⟨cons a L, app r.tY blank, ren r.s⟩ = some ⟨L, cons a (app r.pre (app r'.tY blank)), ren r.s'⟩ := by
  have h := rowsOK_true
  simp only [rowsOK, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨r', hr', hk⟩ := h r hr
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hk
  refine ⟨r', hr', h1, h2, fun a L => ?_⟩
  obtain ⟨hx, hy⟩ := h3 a (by cases a <;> simp)
  have hx := lands_ok hx L blank
  have hy := lands_ok hy L blank
  rw [app_pad, app_pad, ← app_app] at hx hy
  exact ⟨hx, hy⟩

/-- The head enters one of the six ends, by a right move, only in the state of its row.  A statement about X alone. -/
def GoodArrivals : Prop :=
  ∀ r ∈ rows, ∀ (n : Nat) (L : Tape) (b w : Bool) (s s' : H88925.St),
    steps X n (blankCfg .A) = some ⟨L, cons b (app r.tX blank), s⟩ → X s b = some (w, .R, s') → s' = r.s

/-- The two runs at the same place: the same tape, head and state up to the pair of ends. -/
def Rel (c : Cfg H88925.St) (d : Cfg H127908.St) : Prop :=
  (∃ n, steps X n (blankCfg .A) = some c) ∧ ∃ r ∈ rows, ∃ (L : Tape) (m : List Bool) (s : H88925.St),
    (m = [] → s = r.s) ∧ c = ⟨L, app m (app r.tX blank), s⟩ ∧ d = ⟨L, app m (app r.tY blank), ren s⟩

theorem Rel.progress (hg : GoodArrivals) {c : Cfg H88925.St} {d : Cfg H127908.St} (h : Rel c d) :
    (step X c = none ∧ step Y d = none) ∨
    ∃ n m c' d', 0 < n ∧ 0 < m ∧ steps X n c = some c' ∧ steps Y m d = some d' ∧ Rel c' d' := by
  obtain ⟨⟨k, hk⟩, r, hr, L, m, s, hm, rfl, rfl⟩ := h
  cases m with
  | nil =>
    obtain rfl := hm rfl
    obtain ⟨r', hr', h1, h2, hv⟩ := visit_ok hr
    have hL : cons (L 0) (tail L) = L := CTL.cons_head_tail L
    obtain ⟨hx, hy⟩ := hv (L 0) (tail L)
    rw [hL] at hx hy
    exact Or.inr ⟨_, _, _, _, h1, h2, hx, hy, ⟨_, steps_seq X hk hx⟩, r', hr', tail L, L 0 :: r.pre, r.s',
      by simp, rfl, rfl⟩
  | cons b m =>
    have hy := ren_trans s b
    rcases hx : X s b with _ | ⟨w, dir, s'⟩
    · rw [hx] at hy
      exact Or.inl ⟨by simp [step, hx], by simp [step, hy]⟩
    · rw [hx] at hy
      right
      cases dir with
      | R =>
        have h1 : steps X 1 ⟨L, app (b :: m) (app r.tX blank), s⟩ = some ⟨cons w L, app m (app r.tX blank), s'⟩ := by
          simp [steps, step, hx]
        have h2 : steps Y 1 ⟨L, app (b :: m) (app r.tY blank), ren s⟩ =
            some ⟨cons w L, app m (app r.tY blank), ren s'⟩ := by simp [steps, step, hy]
        refine ⟨1, 1, _, _, by omega, by omega, h1, h2, ⟨_, steps_seq X hk h1⟩, r, hr, _, m, s', ?_, rfl, rfl⟩
        rintro rfl
        exact hg r hr k L b w s s' hk hx
      | L =>
        have h1 : steps X 1 ⟨L, app (b :: m) (app r.tX blank), s⟩ =
            some ⟨tail L, app (L 0 :: w :: m) (app r.tX blank), s'⟩ := by simp [steps, step, hx]
        have h2 : steps Y 1 ⟨L, app (b :: m) (app r.tY blank), ren s⟩ =
            some ⟨tail L, app (L 0 :: w :: m) (app r.tY blank), ren s'⟩ := by simp [steps, step, hy]
        exact ⟨1, 1, _, _, by omega, by omega, h1, h2, ⟨_, steps_seq X hk h1⟩, r, hr, _, _, s', by simp, rfl, rfl⟩

theorem fwd (hg : GoodArrivals) : ∀ (N : Nat) {c : Cfg H88925.St} {d : Cfg H127908.St} {ch : Cfg H88925.St},
    Rel c d → steps X N c = some ch → step X ch = none → Halts Y d := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro c d ch hrel hN hh
    rcases hrel.progress hg with ⟨_, hd⟩ | ⟨n, m, c', d', hn, _, hc', hd', hrel'⟩
    · exact ⟨0, d, rfl, hd⟩
    · obtain ⟨hle, hrest⟩ := halt_after X hc' hN hh
      exact halts_of_steps Y hd' (ih (N - n) (by omega) hrel' hrest hh)

theorem bwd (hg : GoodArrivals) : ∀ (N : Nat) {c : Cfg H88925.St} {d dh : Cfg H127908.St},
    Rel c d → steps Y N d = some dh → step Y dh = none → Halts X c := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro c d dh hrel hN hh
    rcases hrel.progress hg with ⟨hc, _⟩ | ⟨n, m, c', d', _, hm, hc', hd', hrel'⟩
    · exact ⟨0, c, rfl, hc⟩
    · obtain ⟨hle, hrest⟩ := halt_after Y hd' hN hh
      exact halts_of_steps X hc' (ih (N - m) (by omega) hrel' hrest hh)

/-! ## The start -/

/-- The common part of the two tapes at the start of the comparison. -/
def m0 : List Bool := [false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, false, true, false, true, false, false, true, false]

/-- A finite run from blank tape ends at the leftmost written cell, with `r` (and blank cells) from the head on. -/
def starts {Q : Type} [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q)) (n : Nat) (q : Q) (r : List Bool)
    (s : Q) : Bool :=
  match fsteps δ n (FCfg.blank q) with
  | some ⟨l, r', q'⟩ => decide (l = zeros l.length) && decide (r' = r ++ zeros (r'.length - r.length)) && decide (q' = s)
  | none => false

theorem starts_ok {Q : Type} [DecidableEq Q] {δ : Q → Bool → Option (Bool × Dir × Q)} {n : Nat} {q s : Q}
    {r : List Bool} (h : starts δ n q r s = true) : steps δ n (blankCfg q) = some ⟨blank, app r blank, s⟩ := by
  unfold starts at h
  split at h
  · rename_i l r' q' hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hr⟩, rfl⟩ := h
    have := blank_reaches δ hf
    rw [this]
    simp only [FCfg.toCfg]
    rw [hl, app_zeros, hr, app_pad]
  · cases h

theorem startX : starts X 1598 .A (m0 ++ (rows.head (by decide)).tX) .E = true := by decide +kernel
theorem startY : starts Y 447 .A (m0 ++ (rows.head (by decide)).tY) (ren .E) = true := by decide +kernel

theorem rel_start : Rel ⟨blank, app (m0 ++ (rows.head (by decide)).tX) blank, .E⟩
    ⟨blank, app (m0 ++ (rows.head (by decide)).tY) blank, ren .E⟩ :=
  ⟨⟨_, starts_ok startX⟩, _, List.head_mem _, blank, m0, .E, fun h => by simp [m0] at h, by rw [app_app], by rw [app_app]⟩

/-- **If X's run arrives at its right end only in the expected states, the two machines halt together.** -/
theorem halts_iff_of_good (hg : GoodArrivals) : H88925.HaltsFromBlank ↔ H127908.HaltsFromBlank := by
  constructor
  · rintro ⟨n, ch, h1, h2⟩
    obtain ⟨_, hrest⟩ := halt_after X (starts_ok startX) h1 h2
    exact halts_of_steps Y (starts_ok startY) (fwd hg _ rel_start hrest h2)
  · rintro ⟨n, ch, h1, h2⟩
    obtain ⟨_, hrest⟩ := halt_after Y (starts_ok startY) h1 h2
    exact halts_of_steps X (starts_ok startX) (bwd hg _ rel_start hrest h2)

/-- **With no condition: the two machines halt together, or X's run arrives at its right end in a wrong state.** -/
theorem halts_iff_or_bad : (H88925.HaltsFromBlank ↔ H127908.HaltsFromBlank) ∨ ¬ GoodArrivals :=
  (Classical.em GoodArrivals).imp halts_iff_of_good id

end Twin
