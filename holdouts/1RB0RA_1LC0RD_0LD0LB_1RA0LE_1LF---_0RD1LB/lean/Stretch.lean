import PairRule

/-! # The sleep/wake rule for stretches of every length

A stretch is a row of equal units in a regular rhythm: `asleep` when every unit is `11100`, `awake` when every unit is
`1110101010000`.  The gaps may be of any size in one class mod 4, and all different.

A *trip* is one way of the head from the left into the row and back out on the left.  A trip `(q, e)` arrives at the
first cell of the row in phase `q`; the row begins `8 - e` cells further left afterwards.  `Trips w X X'`: the row `X`
answers the trips `w` one after another and is `X'` in the end, whatever the tape on its left.

* `awake_keeps`: an awake stretch hands on the steady signal `C` unchanged, and no gap changes.
* `falls_asleep`: it hands on the signal `S` unchanged and is then asleep, with 8 more cells in every gap.
* `wakes`: a sleeping stretch hands on the waking signals `A` and `B` in turn, a few cycles shorter each time, and is
  then awake; its gaps change by -4 and +12 in turn.  `wakes_alone`: nothing has to be known about the tape behind.
* `night`: waking, any number of steady cycles, falling asleep: every gap has grown by 4 or by 20.
* `runs_through`: a third signal `T` runs through an awake stretch; every gap grows by 12.
* `steady_wakes`: the steady rhythm becomes `A` or `B` behind the first 1 to 3 units, wherever its block begins.

One unit is enough: `run` follows a single unit through a finite list of trips while the row behind it answers another
list, and `run_sound` says that this is what the machine does.  The lists are checked by the kernel (`decide`). -/
set_option maxRecDepth 4000
namespace H138104
open TM

/-! ## Trips -/

/-- One trip: 8 or more free cells on the left of `X`, and 8 - `e` fewer afterwards. -/
def Trip (q e : Nat) (X X' : Tape) : Prop :=
  ∀ (x : Nat) (L : Tape), ∃ n, 0 < n ∧ steps n ⟨alt true (8 + x) L, X, st q⟩ =
    some (lcfg L (pre true (e + x) X') (lst (true ^^ odd (e + x))))

def Trips : List (Nat × Nat) → Tape → Tape → Prop
  | [], X, X' => X = X'
  | (q, e) :: w, X, X' => ∃ Y, Trip q e X Y ∧ Trips w Y X'

theorem trips_append {v w : List (Nat × Nat)} {X X' : Tape} :
    Trips (v ++ w) X X' ↔ ∃ Y, Trips v X Y ∧ Trips w Y X' := by
  induction v generalizing X with
  | nil => simp [Trips]
  | cons a v ih =>
    simp only [List.cons_append, Trips, ih]
    constructor
    · rintro ⟨Y, h, Z, h1, h2⟩; exact ⟨Z, ⟨Y, h, h1⟩, h2⟩
    · rintro ⟨Z, ⟨Y, h, h1⟩, h2⟩; exact ⟨Y, h, Z, h1, h2⟩

/-! ## One unit in front of a row -/

/-- After the visit `o` of a unit with `i` and `y` free cells on its sides: the head leaves on the left, or it makes a
trip into the row behind, for which the next entry of `es` is used, and visits the unit from the right. -/
def after (o : Out) (i y : Nat) : List (Nat × Nat) → Option (Sh × Nat × Nat × List (Nat × Nat))
  | [] => if o.right = false ∧ 4 ≤ i ∧ 4 ≤ y ∧ fc o.s = true ∧ lc o.s = false
      then some (o.s, i - 4 + o.x, y - 4 + o.y, []) else none
  | (q, e) :: es =>
    if 4 ≤ i ∧ 4 ≤ y then
      if o.right then
        if 8 ≤ y - 4 + o.y ∧ (lc o.s ^^ odd (y - 4 + o.y)) = true ∧ q % 4 = (o.j + (y - 4)) % 4 ∧
            (true ^^ odd (e + (y - 4 + o.y - 8))) = lc o.s then
          match hitR o.s with
          | some o' => after o' (i - 4 + o.x) (e + (y - 4 + o.y - 8)) es
          | none => none
        else none
      else if fc o.s = true ∧ lc o.s = false then some (o.s, i - 4 + o.x, y - 4 + o.y, (q, e) :: es) else none
    else none

/-- The unit `s`, `y` cells before the row behind, answers the trips `w` while that row answers `es`. -/
def run (s : Sh) (y : Nat) : List (Nat × Nat) → List (Nat × Nat) → Option (Sh × Nat)
  | [], es => if es = [] then some (s, y) else none
  | (q, e) :: w, es =>
    if fc s = true ∧ lc s = false then
      match hitL s (q % 4) with
      | some o => match after o 8 y es with
        | some (s', i, y', es') => if i = e then run s' y' w es' else none
        | none => none
      | none => none
    else none

theorem st_congr {p q : Nat} (h : p % 4 = q % 4) : st p = st q := by simp [st, h]

theorem odd_add_four (n k : Nat) : odd (n + 4 * k) = odd n := by rw [odd_add, odd_four, Bool.xor_false]

/-- The end of a visit on the left. -/
theorem after_left (o : Out) (i y k : Nat) (r : o.right = false) (f : fc o.s = true) (l : lc o.s = false)
    (x : Nat) (L X : Tape) :
    o.far (i - 4 + x) (y - 4 + 4 * k) L X = lcfg L (pre true (i - 4 + o.x + x) (rt o.s (alt true (y - 4 + o.y + 4 * k) X)))
      (lst (true ^^ odd (i - 4 + o.x + x))) := by
  simp only [Out.far, r, f, l]
  rw [show o.x + (i - 4 + x) = i - 4 + o.x + x by omega, show o.y + (y - 4 + 4 * k) = y - 4 + o.y + 4 * k by omega]
  rfl

theorem after_sound (es : List (Nat × Nat)) : ∀ (o : Out) (i y : Nat) (s' : Sh) (i' y' : Nat) (rest : List (Nat × Nat)),
    after o i y es = some (s', i', y', rest) → ∃ used, es = used ++ rest ∧ ∀ X X', Trips used X X' →
      ∀ (k x : Nat) (L : Tape), ∃ n, steps n (o.far (i - 4 + x) (y - 4 + 4 * k) L X) =
        some (lcfg L (pre true (i' + x) (rt s' (alt true (y' + 4 * k) X'))) (lst (true ^^ odd (i' + x)))) := by
  induction es with
  | nil =>
    intro o i y s' i' y' rest h
    simp only [after] at h
    split at h
    · rename_i c
      obtain ⟨r, _, _, f, l⟩ := c
      cases h
      refine ⟨[], rfl, ?_⟩
      intro X X' t k x L
      cases t
      exact ⟨0, congrArg some (after_left o i y k r f l x L X)⟩
    · cases h
  | cons a es ih =>
    obtain ⟨q, e⟩ := a
    intro o i y s' i' y' rest h
    simp only [after] at h
    split at h
    case isFalse => cases h
    split at h
    · rename_i c4 r
      split at h
      case isFalse => cases h
      rename_i c
      obtain ⟨c8, cp, cq, ce⟩ := c
      split at h
      case h_2 => cases h
      rename_i o' ho
      obtain ⟨used, eu, H⟩ := ih o' _ _ s' i' y' rest h
      refine ⟨(q, e) :: used, by rw [eu]; rfl, ?_⟩
      intro X X' t k x L
      obtain ⟨Y, t1, t2⟩ := t
      -- the way through the gap and the trip into the row behind
      obtain ⟨n1, _, h1⟩ := t1 (y - 4 + o.y - 8 + 4 * k) (lt o.s (alt (!fc o.s) (o.x + (i - 4 + x)) L))
      have a1 : o.far (i - 4 + x) (y - 4 + 4 * k) L X =
          ⟨alt true (8 + (y - 4 + o.y - 8 + 4 * k)) (lt o.s (alt (!fc o.s) (o.x + (i - 4 + x)) L)), X, st q⟩ := by
        simp only [Out.far, r, pre]
        rw [show o.y + (y - 4 + 4 * k) = (y - 4 + o.y) + 4 * k by omega, odd_add_four, cp,
          show 8 + (y - 4 + o.y - 8 + 4 * k) = (y - 4 + o.y) + 4 * k by omega,
          st_congr (p := o.j + (y - 4 + 4 * k)) (q := q) (by omega)]
      -- the visit from the right; both units keep 4 free cells
      have g4 : 4 ≤ e + (y - 4 + o.y - 8) ∧ 4 ≤ i - 4 + o.x := by
        cases es <;> simp only [after] at h <;> split at h
        · rename_i c; exact ⟨c.2.2.1, c.2.1⟩
        · cases h
        · rename_i c; exact ⟨c.2, c.1⟩
        · cases h
      obtain ⟨n2, _, h2⟩ := visitR o.s o' ho (i - 4 + o.x - 4 + x) (e + (y - 4 + o.y - 8) - 4 + 4 * k) L Y
      have a2 : lcfg (lt o.s (alt (!fc o.s) (o.x + (i - 4 + x)) L)) (pre true (e + (y - 4 + o.y - 8 + 4 * k)) Y)
            (lst (true ^^ odd (e + (y - 4 + o.y - 8 + 4 * k)))) =
          lcfg (lt o.s (alt (!fc o.s) (4 + (i - 4 + o.x - 4 + x)) L))
            (alt (lc o.s) (4 + (e + (y - 4 + o.y - 8) - 4 + 4 * k)) Y) (lst (lc o.s)) := by
        unfold pre
        rw [show e + (y - 4 + o.y - 8 + 4 * k) = e + (y - 4 + o.y - 8) + 4 * k by omega, odd_add_four, ce,
          show o.x + (i - 4 + x) = 4 + (i - 4 + o.x - 4 + x) by omega,
          show e + (y - 4 + o.y - 8) + 4 * k = 4 + (e + (y - 4 + o.y - 8) - 4 + 4 * k) by omega]
      obtain ⟨n3, h3⟩ := H Y X' t2 k x L
      refine ⟨n1 + (n2 + n3), ?_⟩
      rw [a1]
      refine steps_seq trans h1 ?_
      rw [a2]
      exact steps_seq trans h2 h3
    · rename_i r
      split at h
      · rename_i c
        cases h
        refine ⟨[], rfl, ?_⟩
        intro X X' t k x L
        cases t
        exact ⟨0, congrArg some (after_left o i y k (by simpa using r) c.1 c.2 x L X)⟩
      · cases h

/-- The unit `s` with `y` free cells behind it, in front of the row `X`. -/
def put (s : Sh) (y : Nat) (X : Tape) : Tape := rt s (alt true y X)

/-- **What `run` finds is what the machine does**, for every gap of the class `y` mod 4 that is not smaller. -/
theorem run_sound (w : List (Nat × Nat)) : ∀ (s : Sh) (y : Nat) (es : List (Nat × Nat)) (s' : Sh) (y' : Nat),
    run s y w es = some (s', y') → ∀ X X', Trips es X X' → ∀ k,
      Trips w (put s (y + 4 * k) X) (put s' (y' + 4 * k) X') := by
  induction w with
  | nil =>
    intro s y es s' y' h X X' t k
    simp only [run] at h
    split at h
    · rename_i c; subst c; cases h; cases t; rfl
    · cases h
  | cons a w ih =>
    obtain ⟨q, e⟩ := a
    intro s y es s' y' h X X' t k
    simp only [run] at h
    split at h
    case isFalse => cases h
    rename_i c
    split at h
    case h_2 => cases h
    rename_i o ho
    split at h
    case h_2 => cases h
    rename_i s1 i y1 es1 ha
    split at h
    case isFalse => cases h
    rename_i ie
    obtain ⟨used, eu, H⟩ := after_sound es o 8 y s1 i y1 es1 ha
    subst eu ie
    obtain ⟨Y, t1, t2⟩ := trips_append.1 t
    refine ⟨put s1 (y1 + 4 * k) Y, ?_, ih s1 y1 es1 s' y' h Y X' t2 k⟩
    intro x L
    have g4 : 4 ≤ y := by
      generalize used ++ es1 = es at ha
      cases es <;> simp only [after] at ha <;> split at ha
      · rename_i c; exact c.2.2.1
      · cases ha
      · rename_i c; exact c.2
      · cases ha
    obtain ⟨n, hn, h1⟩ := visitL s q o ho (4 + x) (y - 4 + 4 * k) L X
    obtain ⟨m, h2⟩ := H X Y t1 k x L
    refine ⟨n + m, by omega, ?_⟩
    rw [c.1, c.2, show 4 + (4 + x) = 8 + x by omega, show 4 + (y - 4 + 4 * k) = y + 4 * k by omega] at h1
    exact steps_seq trans h1 h2

/-! ## The signals -/

/-- One steady cycle, the letters `0222`: the row goes on by 6 cells. -/
def C : List (Nat × Nat) := [(0, 8), (2, 6), (2, 6), (2, 6)]

/-- The signal that puts a stretch to sleep. -/
def S : List (Nat × Nat) := [(2, 6), (0, 18), (0, 6), (0, 6), (0, 10)]

/-- The beginnings of the two waking signals. -/
def A₀ : List (Nat × Nat) := [(2, 6), (2, 6), (2, 6), (2, 6), (0, 14), (0, 6), (0, 10), (0, 6), (0, 6), (0, 10),
  (2, 6), (2, 6), (2, 6), (2, 6), (0, 14), (0, 6), (0, 10), (0, 6), (2, 6), (2, 6), (2, 6), (2, 6), (0, 12),
  (2, 6), (2, 6), (2, 6)]
def B₀ : List (Nat × Nat) := [(2, 6), (2, 6), (2, 6), (2, 6), (0, 14), (0, 6), (0, 10), (0, 6), (2, 6), (2, 6),
  (2, 6), (2, 6), (0, 12), (2, 6), (2, 6), (2, 6), (2, 6), (2, 6), (0, 12), (2, 6), (2, 6), (2, 6)]

/-- `m` steady cycles. -/
def cycles : Nat → List (Nat × Nat)
  | 0 => []
  | m + 1 => C ++ cycles m

/-- The waking signal `A` (`true`) or `B` (`false`), followed by `m` steady cycles. -/
def wake (b : Bool) (m : Nat) : List (Nat × Nat) := (if b then A₀ else B₀) ++ cycles m

theorem cycles_add (m n : Nat) : cycles (m + n) = cycles m ++ cycles n := by
  induction m with
  | zero => simp [cycles]
  | succ m ih => rw [show m + 1 + n = m + n + 1 by omega, cycles, ih, cycles, List.append_assoc]

/-! ## One unit -/

deriving instance DecidableEq for Sh

/-- The unit of the awake stretch. -/
abbrev v6 : Sh := .u4o 1
/-- The unit of the sleeping stretch. -/
abbrev u0 : Sh := .u2e 0

theorem run_C : run v6 14 C C = some (v6, 14) := by decide +kernel
theorem run_S : run v6 14 S S = some (u0, 22) := by decide +kernel
theorem run_A : run u0 18 (A₀ ++ cycles 1) B₀ = some (v6, 14) := by decide +kernel
theorem run_B : run u0 18 (B₀ ++ cycles 3) A₀ = some (v6, 30) := by decide +kernel

theorem unit_cycles (m k : Nat) : ∀ X X', Trips (cycles m) X X' →
    Trips (cycles m) (put v6 (14 + 4 * k) X) (put v6 (14 + 4 * k) X') := by
  induction m with
  | zero => intro X X' t; cases t; rfl
  | succ m ih =>
    intro X X' t
    obtain ⟨Y, t1, t2⟩ := trips_append.1 t
    exact trips_append.2 ⟨_, run_sound C v6 14 C v6 14 run_C X Y t1 k, ih Y X' t2⟩

/-- The steady cycles that a unit keeps from the waking signal. -/
def lag (b : Bool) : Nat := if b then 1 else 3
/-- The gap `18 + 4 k` behind a unit after waking: 4 cells less or 12 more. -/
def gap (b : Bool) (k : Nat) : Nat := if b then 14 + 4 * k else 30 + 4 * k

theorem unit_wakes (b : Bool) (m k : Nat) (X X' : Tape) (t : Trips (wake (!b) m) X X') :
    Trips (wake b (lag b + m)) (put u0 (18 + 4 * k) X) (put v6 (gap b k) X') := by
  obtain ⟨Y, t1, t2⟩ := trips_append.1 t
  unfold wake
  rw [cycles_add, ← List.append_assoc]
  refine trips_append.2 ?_
  cases b
  · have h := unit_cycles m (k + 4) Y X' t2
    rw [show 14 + 4 * (k + 4) = 30 + 4 * k by omega] at h
    exact ⟨_, run_sound _ u0 18 A₀ v6 30 run_B X Y t1 k, h⟩
  · exact ⟨_, run_sound _ u0 18 B₀ v6 14 run_A X Y t1 k, unit_cycles m k Y X' t2⟩

/-! ## Stretches of every length -/

/-- A sleeping stretch in front of `X`, one unit for each entry `k` of the list, with `18 + 4 k` cells behind it. -/
def asleep : List Nat → Tape → Tape
  | [], X => X
  | k :: ks, X => put u0 (18 + 4 * k) (asleep ks X)

/-- An awake stretch, with `14 + 4 k` cells behind each unit. -/
def awake : List Nat → Tape → Tape
  | [], X => X
  | k :: ks, X => put v6 (14 + 4 * k) (awake ks X)

/-- The signal behind `n` units: `A` and `B` take turns. -/
def turn (b : Bool) (n : Nat) : Bool := b ^^ odd n

/-- What waking does to the entries: 14 + 4 k is 4 less than 18 + 4 k, and 14 + 4 (k + 4) is 12 more. -/
def woken : Bool → List Nat → List Nat
  | _, [] => []
  | b, k :: ks => (if b then k else k + 4) :: woken (!b) ks

/-- The steady cycles that a whole stretch keeps: 4 for every two units. -/
def lags : Bool → List Nat → Nat
  | _, [] => 0
  | b, _ :: ks => lag b + lags (!b) ks

/-- **An awake stretch stays awake**: it goes on by 6 cells in each cycle and hands on the same cycles. -/
theorem awake_keeps (ks : List Nat) (m : Nat) (X X' : Tape) (t : Trips (cycles m) X X') :
    Trips (cycles m) (awake ks X) (awake ks X') := by
  induction ks with
  | nil => exact t
  | cons k ks ih => exact unit_cycles m k _ _ ih

/-- **A stretch falls asleep**: every gap has 8 cells more, `14 + 4 k` becomes `18 + 4 (k + 1)`. -/
theorem falls_asleep (ks : List Nat) (X X' : Tape) (t : Trips S X X') :
    Trips S (awake ks X) (asleep (ks.map (· + 1)) X') := by
  induction ks with
  | nil => exact t
  | cons k ks ih =>
    have h := run_sound S v6 14 S u0 22 run_S _ _ ih k
    rw [show 22 + 4 * k = 18 + 4 * (k + 1) by omega] at h
    exact h

/-- **A stretch wakes up**: the gaps change by -4 and +12 in turn. -/
theorem wakes (ks : List Nat) (b : Bool) (m : Nat) (X X' : Tape) (t : Trips (wake (turn b ks.length) m) X X') :
    Trips (wake b (lags b ks + m)) (asleep ks X) (awake (woken b ks) X') := by
  induction ks generalizing b with
  | nil =>
    have e : turn b 0 = b := by simp [turn, odd]
    rw [List.length_nil, e] at t
    rw [lags, Nat.zero_add]; exact t
  | cons k ks ih =>
    have e : turn b (k :: ks).length = turn (!b) ks.length := by
      simp only [turn, List.length_cons, odd_succ]; cases b <;> cases odd ks.length <;> rfl
    rw [e] at t
    have h := unit_wakes b (lags (!b) ks + m) k _ _ (ih (!b) t)
    rw [show lag b + (lags (!b) ks + m) = lags b (k :: ks) + m by simp [lags]; omega] at h
    have g : gap b k = 14 + 4 * (if b then k else k + 4) := by cases b <;> simp [gap] <;> omega
    rw [g] at h
    exact h

/-- **A whole night and day**: the stretch wakes up, stays awake for `m` cycles and falls asleep.  Every gap has
grown: `18 + 4 k` by 4 cells or by 20, in turn. -/
theorem night (ks : List Nat) (b : Bool) (m : Nat) (X X' : Tape)
    (t : Trips (wake (turn b ks.length) m ++ S) X X') :
    Trips (wake b (lags b ks + m) ++ S) (asleep ks X) (asleep ((woken b ks).map (· + 1)) X') := by
  obtain ⟨Y, t1, t2⟩ := trips_append.1 t
  exact trips_append.2 ⟨_, wakes ks b m X Y t1, falls_asleep _ Y X' t2⟩

/-! ## The third signal: the stretch sleeps for a moment and goes on -/

/-- A disturbance that runs through an awake stretch: it contains `S` and a waking signal. -/
def T : List (Nat × Nat) := [(0, 8), (2, 6), (0, 6), (0, 10), (0, 6), (0, 6), (2, 6), (2, 6), (2, 6), (2, 6), (0, 18),
  (0, 6), (0, 6), (0, 10), (2, 6), (2, 6), (2, 6), (2, 6), (2, 6), (2, 6), (0, 18), (0, 6), (0, 10), (0, 6), (2, 6),
  (2, 6), (2, 6), (2, 6), (0, 12), (2, 6), (2, 6), (2, 6)]

theorem run_T : run v6 18 (T ++ cycles 3) (C ++ T) = some (v6, 30) := by decide +kernel

/-- **The third signal**: every unit hands it on one cycle later, and every gap has 12 cells more (the gaps
are 18 or more). -/
theorem runs_through (ks : List Nat) (j m : Nat) (X X' : Tape)
    (t : Trips (cycles (j + ks.length) ++ (T ++ cycles m)) X X') :
    Trips (cycles j ++ (T ++ cycles (3 * ks.length + m))) (awake (ks.map (· + 1)) X) (awake (ks.map (· + 4)) X') := by
  induction ks generalizing j with
  | nil => rw [List.length_nil, Nat.mul_zero, Nat.zero_add]; exact t
  | cons k ks ih =>
    have t' := ih (j + 1) (by rw [show j + 1 + ks.length = j + (k :: ks).length by simp; omega]; exact t)
    rw [cycles_add, List.append_assoc, show cycles 1 = C by simp [cycles]] at t'
    obtain ⟨Y, t1, t2⟩ := trips_append.1 t'
    rw [← List.append_assoc] at t2
    obtain ⟨Z, t3, t4⟩ := trips_append.1 t2
    refine trips_append.2 ⟨_, unit_cycles j (k + 1) _ Y t1, ?_⟩
    rw [show 3 * (k :: ks).length + m = 3 + (3 * ks.length + m) by simp; omega, cycles_add, ← List.append_assoc]
    have h := unit_cycles (3 * ks.length + m) (k + 4) Z _ t4
    rw [show 14 + 4 * (k + 4) = 30 + 4 * k by omega] at h
    show Trips _ (put v6 (14 + 4 * (k + 1)) _) _
    rw [show 14 + 4 * (k + 1) = 18 + 4 * k by omega]
    refine trips_append.2 ⟨_, run_sound _ v6 18 (C ++ T) v6 30 run_T Y Z t3 k, ?_⟩
    show Trips _ _ (put v6 (14 + 4 * (k + 4)) _)
    rw [show 14 + 4 * (k + 4) = 30 + 4 * k by omega]
    exact h

/-! ## How the steady rhythm becomes a waking signal -/

/-- The letters of a list of trips: how far the phase at a fixed cell goes on from one trip to the next. -/
def letters : List (Nat × Nat) → List Nat
  | (q, e) :: (q', e') :: w => (q' + 40 - q - e) % 4 :: letters ((q', e') :: w)
  | _ => []

/-- `n` letters of the steady rhythm `0222`, beginning at place `r` of the block. -/
def steady (r n : Nat) : List Nat := (List.range n).map fun i => if (r + i) % 4 = 0 then 0 else 2

/-- The 8 ways to begin: place `i / 2` of the block, first phase 0 or 2.  For each of the first 1 to 3 units of the
sleeping stretch: the trips it answers before the cycles are regular, the cycles it keeps, and its gap `14 + 4 g` after
waking when it was 22 before; and which waking signal the unit after these gets. -/
def start : Nat → Bool × List (List (Nat × Nat) × Nat × Nat)
  | 0 => (true, [([(0, 6), (2, 6), (2, 6), (2, 6), (2, 6), (0, 12), (2, 6), (2, 6), (2, 6)], 3, 4), ([(2, 6),
      (2, 6), (2, 6), (2, 6), (2, 6), (2, 6), (0, 18), (0, 6), (0, 10), (0, 6), (2, 6), (2, 6), (2, 6), (2, 6),
      (0, 12), (2, 6), (2, 6), (2, 6)], 4, 5)])
  | 1 => (true, [([(2, 6), (0, 6), (0, 10), (0, 6), (0, 6), (2, 6), (2, 6), (2, 6), (2, 6), (0, 18), (0, 6),
      (0, 6), (0, 10), (2, 6), (2, 6), (2, 6), (2, 6), (0, 14), (0, 6), (0, 10), (0, 6), (2, 6), (2, 6), (2, 6),
      (2, 6), (0, 12), (2, 6), (2, 6), (2, 6)], 1, 1), ([(0, 6), (0, 6), (0, 10), (2, 6), (2, 6), (2, 6),
      (2, 6), (0, 14), (0, 6), (0, 10), (0, 6), (2, 6), (2, 6), (2, 6), (2, 6), (0, 12), (2, 6), (2, 6), (2, 6),
      (2, 6), (2, 6), (0, 12), (2, 6), (2, 6), (2, 6)], 0, 2), ([(2, 6), (2, 6), (2, 6), (2, 6), (0, 14),
      (0, 6), (0, 10), (0, 6), (2, 6), (2, 6), (2, 6), (2, 6), (2, 6), (2, 6), (0, 16), (2, 6), (2, 6), (2, 6)],
      4, 5)])
  | 2 => (true, [([(0, 6), (0, 6), (0, 10), (0, 6), (2, 6), (2, 6), (2, 6), (2, 6), (0, 12), (2, 6), (2, 6),
      (2, 6)], 4, 5)])
  | 3 => (true, [([(2, 6), (2, 6), (2, 6), (2, 6), (0, 14), (0, 6), (0, 10), (0, 6), (2, 6), (2, 6), (2, 6),
      (2, 6), (0, 12), (2, 6), (2, 6), (2, 6)], 4, 5)])
  | 4 => (true, [([(0, 6), (0, 6), (0, 10), (2, 6), (2, 6), (2, 6), (2, 6), (0, 14), (0, 6), (0, 10), (0, 6),
      (2, 6), (2, 6), (2, 6), (2, 6), (0, 12), (2, 6), (2, 6), (2, 6)], 1, 2), ([(2, 6), (2, 6), (2, 6), (2, 6),
      (0, 14), (0, 6), (0, 10), (0, 6), (2, 6), (2, 6), (2, 6), (2, 6), (2, 6), (2, 6), (0, 16), (2, 6), (2, 6),
      (2, 6)], 4, 5)])
  | 5 => (true, [([(2, 6), (2, 6), (2, 6)], 7, 7), ([(0, 6), (0, 6), (0, 10), (0, 6), (0, 6), (2, 6), (2, 6),
      (2, 6), (2, 6), (0, 18), (0, 6), (0, 6), (0, 10), (2, 6), (2, 6), (2, 6), (2, 6), (0, 14), (0, 6),
      (0, 10), (0, 6), (2, 6), (2, 6), (2, 6), (2, 6), (0, 12), (2, 6), (2, 6), (2, 6)], 1, 0), ([(2, 6),
      (2, 6), (2, 6), (2, 6), (0, 14), (0, 6), (0, 10), (0, 6), (2, 6), (2, 6), (2, 6), (2, 6), (0, 12), (2, 6),
      (2, 6), (2, 6), (0, 8), (2, 6), (2, 6), (2, 6), (2, 6), (2, 6), (0, 12), (2, 6), (2, 6), (2, 6)], 2, 5)])
  | 6 => (false, [([(0, 6), (0, 6), (2, 6), (2, 6), (2, 6), (2, 6), (0, 18), (0, 6), (0, 6), (0, 10), (2, 6),
      (2, 6), (2, 6), (2, 6), (0, 14), (0, 6), (0, 10), (0, 6), (2, 6), (2, 6), (2, 6), (2, 6), (0, 12), (2, 6),
      (2, 6), (2, 6)], 1, 1)])
  | 7 => (true, [([(2, 6), (2, 6), (0, 10), (0, 6), (0, 10), (0, 6), (2, 6), (2, 6), (2, 6), (2, 6), (0, 12),
      (2, 6), (2, 6), (2, 6)], 4, 5)])
  | _ => (true, [])

/-- The trips that the first unit of the list answers; `fin` when no unit is left. -/
def first (l : List (List (Nat × Nat) × Nat × Nat)) (fin : List (Nat × Nat)) : List (Nat × Nat) :=
  match l with
  | [] => fin
  | (w, _, _) :: _ => w

/-- Each unit hands on what the next one answers. -/
def linked : List (List (Nat × Nat) × Nat × Nat) → List (Nat × Nat) → Bool
  | [], _ => true
  | (w, a, g) :: l, fin => decide (run u0 22 (w ++ cycles a) (first l fin) = some (v6, 14 + 4 * g)) && linked l fin

/-- The steady cycles that these units keep. -/
def kept : List (List (Nat × Nat) × Nat × Nat) → Nat
  | [] => 0
  | (_, a, _) :: l => a + kept l

theorem linked_sound (l : List (List (Nat × Nat) × Nat × Nat)) (fin : List (Nat × Nat)) (h : linked l fin = true) :
    ∀ (ks : List Nat), l.length = ks.length → ∀ (m : Nat) (X X' : Tape), Trips (fin ++ cycles m) X X' →
      Trips (first l fin ++ cycles (kept l + m)) (asleep (ks.map (· + 1)) X)
        (awake (List.zipWith (fun a k => a.2.2 + k) l ks) X') := by
  induction l with
  | nil =>
    intro ks e m X X' t
    cases ks with
    | nil => rw [kept, Nat.zero_add]; exact t
    | cons k ks => cases e
  | cons a l ih =>
    obtain ⟨w, a, g⟩ := a
    intro ks e m X X' t
    cases ks with
    | nil => cases e
    | cons k ks =>
      simp only [linked, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨Y, t1, t2⟩ := trips_append.1 (ih h.2 ks (by simpa using e) m X X' t)
      rw [kept, Nat.add_assoc, cycles_add, ← List.append_assoc]
      have h1 := run_sound _ u0 22 _ v6 _ h.1 _ _ t1 k
      have h2 := unit_cycles (kept l + m) (g + k) _ _ t2
      rw [show 14 + 4 * (g + k) = 14 + 4 * g + 4 * k by omega] at h2
      have h3 := trips_append.2 ⟨_, h1, h2⟩
      rw [show 22 + 4 * k = 18 + 4 * (k + 1) by omega,
        show 14 + 4 * g + 4 * k = 14 + 4 * (g + k) by omega] at h3
      exact h3

/-- The trips before the regular cycles, for each of the 8 beginnings. -/
def begin₀ (i : Nat) : List (Nat × Nat) := first (start i).2 (if (start i).1 then A₀ else B₀)

/-- The 8 lists are the steady rhythm, in every place of its block and both phases; at most 3 units are special. -/
theorem start_steady : ∀ i, i < 8 → letters (begin₀ i ++ cycles 2) = steady (i / 2) ((begin₀ i).length + 7) ∧
    (begin₀ i).head?.map Prod.fst = some (2 * (i % 2)) ∧ 1 ≤ (start i).2.length ∧ (start i).2.length ≤ 3 := by
  decide +kernel

theorem start_linked : ∀ i, i < 8 → linked (start i).2 (if (start i).1 then A₀ else B₀) = true := by decide +kernel

/-- **The steady rhythm wakes a stretch of any length**, wherever its block begins and in both phases: at most 3
units in front have their own numbers, behind them `wakes` tells every gap. -/
theorem steady_wakes (i : Nat) (hi : i < 8) (js ks : List Nat) (l : (start i).2.length = js.length) (m : Nat)
    (X X' : Tape) (t : Trips (wake (turn (start i).1 ks.length) m) X X') :
    Trips (begin₀ i ++ cycles (kept (start i).2 + (lags (start i).1 ks + m)))
      (asleep (js.map (· + 1)) (asleep ks X))
      (awake (List.zipWith (fun a k => a.2.2 + k) (start i).2 js) (awake (woken (start i).1 ks) X')) :=
  linked_sound _ _ (start_linked i hi) js l _ _ _ (wakes ks (start i).1 m X X' t)

/-! ## Nothing has to be known about the tape behind -/

/-- The signals that are left behind 1, 2, … more units; the last one is empty. -/
def rest (b : Bool) : List (List (Nat × Nat)) :=
  if b then [B₀.take 18, A₀.take 10, B₀.take 8, B₀.take 5, B₀.take 1, []] else [A₀.take 14, B₀.take 8, B₀.take 5, B₀.take 1, []]

/-- Every unit of a sleeping stretch hands on the next signal of the list. -/
def fades : List (Nat × Nat) → List (List (Nat × Nat)) → Bool
  | w, [] => w = []
  | w, v :: vs => (run u0 18 w v).isSome && fades v vs

theorem fades_sound (vs : List (List (Nat × Nat))) : ∀ (w : List (Nat × Nat)) (js : List Nat) (X : Tape),
    fades w vs = true → vs.length = js.length → ∃ X', Trips w (asleep js X) X' := by
  induction vs with
  | nil =>
    intro w js X h _
    have : w = [] := by simpa [fades] using h
    subst this; exact ⟨_, rfl⟩
  | cons v vs ih =>
    intro w js X h l
    cases js with
    | nil => cases l
    | cons j js =>
      simp only [fades, Bool.and_eq_true] at h
      obtain ⟨X', t⟩ := ih v js X h.2 (by simpa using l)
      obtain ⟨⟨s', y'⟩, r⟩ := Option.isSome_iff_exists.1 h.1
      exact ⟨_, run_sound w u0 18 v s' y' r _ _ t j⟩

theorem rest_fades : ∀ b, fades (wake b 0) (rest b) = true := by decide +kernel

/-- **A sleeping stretch of any length wakes up from the front**, except its last 6 units, which have only begun:
the head never gets beyond them, so the tape `X` behind the stretch is arbitrary. -/
theorem wakes_alone (ks js : List Nat) (b : Bool) (X : Tape) (l : js.length = 6) :
    ∃ X', Trips (wake b (lags b ks)) (asleep ks (asleep js X)) (awake (woken b ks) X') := by
  have h : ∃ X', Trips (wake (turn b ks.length) 0) (asleep js X) X' := by
    cases turn b ks.length
    · match js, l with
      | [j1, j2, j3, j4, j5, j6], _ => exact fades_sound (rest false) _ [j1, j2, j3, j4, j5] _ (rest_fades false) rfl
    · exact fades_sound (rest true) _ js X (rest_fades true) (by rw [l]; rfl)
  obtain ⟨X', t⟩ := h
  exact ⟨X', wakes ks b 0 _ _ t⟩

end H138104
