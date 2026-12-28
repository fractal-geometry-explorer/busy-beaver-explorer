import EraRun

/-!
# 1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB: the way from one two-block tape to the next, by residue classes

A tape of two blocks `[x, y]` with `x + y = 0 mod 4` and `2 y - 6 ≤ x ≤ 2 y + 20` is called *flat*.  `check` follows all flat
tapes with `y = p + 2^k u` at once: every block is a form `a + b u`, and a class is split in two when a parity depends on `u`.
The program returns `true` when every member with `u < 2^(k' - k)` comes to a flat tape again, at most 1000 cells longer.
`climb` puts these trips together: from a flat tape with `y ≥ 1024` the machine gets past every size below `1024 + 1024 * 2^k'`, and the
steps grow like the cube of the size.
-/

namespace H110453.Run

open TM

/-- The form `a + b u`. -/
abbrev Form := Nat × Nat

def Form.at (f : Form) (u : Nat) : Nat := f.1 + f.2 * u

def Form.half (f : Form) : Form := (f.1 / 2, f.2 / 2)

def Form.plus (f g : Form) (n : Nat) : Form := (f.1 + g.1 + n, f.2 + g.2)

/-- `back` on forms. -/
def backF (h : Form) : List Form → Form → Form → List Form → List Form
  | [], c, e, T => c.plus h 2 :: e.plus h 1 :: T
  | h' :: hs, c, e, T => backF h' hs (1, 0) (c.plus h 1) (e.plus h 0 :: T)

/-- What `scan` does on forms: a parity depends on `u`, or the case is not covered, or there is a next list for all `u`. -/
inductive Res where
  | split | fail | next (N : List Form)

def scanF : List Form → Form → List Form → Res
  | M, k, hs =>
    if k.2 % 2 = 1 then .split
    else if k.1 % 2 = 0 then
      if k.1 = 0 then .fail
      else .next (backF ((k.1 - 2) / 2, k.2 / 2) hs ((M.headD (0, 0)).1 + 3, (M.headD (0, 0)).2) (M.tail.headD (0, 0)) M.tail.tail)
    else match M with
      | [] => .fail
      | m :: M => if m.1 = 0 then .fail else scanF M (m.1 - 1, m.2) (k.half :: hs)

/-- The two halves of a class: `u = 2 v` and `u = 2 v + 1`. -/
def Form.even (f : Form) : Form := (f.1, 2 * f.2)
def Form.odd (f : Form) : Form := (f.1 + f.2, 2 * f.2)

/-- `[x, y]` is flat for all `u`, and its size is between 1 and 1000 more than `w`. -/
def good (x y w : Form) : Bool :=
  x.2 == 2 * y.2 && 2 * y.1 ≤ x.1 + 6 && x.1 ≤ 2 * y.1 + 20 && (x.1 + y.1) % 4 == 0 && y.2 % 4 == 0 &&
    x.2 + y.2 == w.2 && w.1 < x.1 + y.1 && x.1 + y.1 ≤ w.1 + 1000

/-- Follow the class `M` until its tapes are flat again; `w` is the size it started with and `k` the digits of `u` still to split. -/
def check : Nat → Nat → List Form → Form → Bool
  | 0, _, _, _ => false
  | fuel + 1, k, M, w =>
    match M with
    | [] => false
    | m :: M' =>
      match scanF M' m [] with
      | .fail => false
      | .split => match k with
        | 0 => check fuel 0 (M.map fun f => (f.1, 0)) (w.1, 0)
        | k + 1 => check fuel k (M.map Form.even) w.even && check fuel k (M.map Form.odd) w.odd
      | .next N => match N with
        | [x, y] => good x y w || check fuel k N w
        | _ => check fuel k N w

/-! ## Why the program is right -/

def ev (u : Nat) (M : List Form) : List Nat := M.map (·.at u)

theorem back_ev (u : Nat) : ∀ (hs : List Form) (h c e : Form) (T : List Form),
    back (h.at u) (ev u hs) (c.at u) (e.at u) (ev u T) = ev u (backF h hs c e T) := by
  have hp : ∀ (f g : Form) (n : Nat), (f.plus g n).at u = f.at u + g.at u + n := by
    intro f g n; simp only [Form.at, Form.plus, Nat.add_mul]; omega
  intro hs
  induction hs with
  | nil => intro h c e T; simp [back, backF, ev, hp]
  | cons h' hs ih =>
    intro h c e T
    have := ih h' (1, 0) (c.plus h 1) (e.plus h 0 :: T)
    rw [backF, ← this]
    simp only [ev, List.map_cons, back, hp]
    simp [Form.at]

theorem headD_ev (u : Nat) (M : List Form) : (ev u M).headD 0 = (M.headD (0, 0)).at u := by
  cases M <;> simp [ev, Form.at]

theorem scan_ev (u : Nat) : ∀ (M : List Form) (k : Form) (hs N : List Form), scanF M k hs = .next N →
    scan (ev u M) (k.at u) (ev u hs) = some (ev u N) := by
  have key : ∀ (M : List Form) (k : Form) (hs N : List Form), k.2 % 2 = 0 → k.1 % 2 = 0 → k.1 ≠ 0 →
      backF ((k.1 - 2) / 2, k.2 / 2) hs ((M.headD (0, 0)).1 + 3, (M.headD (0, 0)).2) (M.tail.headD (0, 0)) M.tail.tail = N →
      scan (ev u M) (k.at u) (ev u hs) = some (ev u N) := by
    intro M k hs N h1 h2 h3 h
    have e : k.2 * u = 2 * (k.2 / 2 * u) := by rw [← Nat.mul_assoc]; congr 1; omega
    have a1 : k.at u % 2 = 0 := by simp only [Form.at]; omega
    have a2 : k.at u ≠ 0 := by simp only [Form.at]; omega
    have a3 : k.at u / 2 - 1 = Form.at ((k.1 - 2) / 2, k.2 / 2) u := by simp only [Form.at]; omega
    rw [← h, ← back_ev, ← a3, ← headD_ev]
    cases M with
    | nil => simp only [ev, List.map_nil, scan, a1, a2, and_true, not_false_eq_true, ne_eq, ite_true]; simp [Form.at]
    | cons m M =>
      have a4 : m.at u + 3 = Form.at (m.1 + 3, m.2) u := by simp only [Form.at]; omega
      simp only [ev, List.map_cons, scan, a1, a2, ite_true, ite_false, a4, List.tail_cons, List.headD_cons, List.map_tail]
  intro M
  induction M with
  | nil =>
    intro k hs N h
    rw [scanF] at h
    split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · injection h with h; exact key [] k hs N (by omega) ‹_› ‹_› h
      · cases h
  | cons m M ih =>
    intro k hs N h
    rw [scanF] at h
    split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · injection h with h; exact key (m :: M) k hs N (by omega) ‹_› ‹_› h
      · split at h
        · cases h
        · have h1 := ih _ _ _ h
          have e : k.2 * u = 2 * (k.2 / 2 * u) := by rw [← Nat.mul_assoc]; congr 1; omega
          have a1 : ¬ k.at u % 2 = 0 := by simp only [Form.at]; omega
          have a2 : ¬ m.at u = 0 := by simp only [Form.at]; omega
          have a3 : m.at u - 1 = Form.at (m.1 - 1, m.2) u := by simp only [Form.at]; omega
          have a4 : k.at u / 2 = k.half.at u := by simp only [Form.at, Form.half]; omega
          rw [← h1]
          simp only [ev, List.map_cons, scan, a1, a2, ite_false, a3, a4]

/-- A flat tape. -/
def Flat (x y : Nat) : Prop := (x + y) % 4 = 0 ∧ 2 * y ≤ x + 6 ∧ x ≤ 2 * y + 20

/-- The machine goes from `M` to a flat tape, at most 1000 cells longer than `w`, in no fewer steps than the first era needs. -/
def Trip (M : List Nat) (w : Nat) : Prop := ∃ n x y, Flat x y ∧ w < x + y ∧ x + y ≤ w + 1000 ∧
  (M.headD 0 / 2 - 1) * (M.headD 0 / 2 - 1) ≤ n ∧ steps n (cfg M) = some (cfg [x, y])

theorem ev_even (v : Nat) (M : List Form) : ev v (M.map Form.even) = ev (2 * v) M := by
  simp only [ev, List.map_map]; congr 1; funext f
  simp only [Function.comp, Form.at, Form.even, Nat.mul_assoc, Nat.mul_left_comm]
theorem ev_odd (v : Nat) (M : List Form) : ev v (M.map Form.odd) = ev (2 * v + 1) M := by
  simp only [ev, List.map_map]; congr 1; funext f
  simp only [Function.comp, Form.at, Form.odd, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_add]; omega

theorem check_sound : ∀ (fuel k : Nat) (M : List Form) (w : Form), check fuel k M w = true →
    ∀ u, u < 2 ^ k → Trip (ev u M) (w.at u) := by
  intro fuel
  induction fuel with
  | zero => intro k M w h; cases h
  | succ fuel ih =>
    intro k M w h u hu
    cases M with
    | nil => cases h
    | cons m M =>
      simp only [check] at h
      split at h
      · cases h
      · split at h
        · have h1 := ih _ _ _ h 0 (by omega)
          have : u = 0 := by simpa using hu
          subst this
          simpa [ev, Form.at, List.map_map, Function.comp_def] using h1
        · rename_i k
          rw [Bool.and_eq_true] at h
          rw [Nat.pow_succ] at hu
          rcases Nat.mod_two_eq_zero_or_one u with hz | hz
          · have h1 := ih _ _ _ h.1 (u / 2) (by omega)
            rw [ev_even, show 2 * (u / 2) = u by omega] at h1
            rwa [show w.even.at (u / 2) = w.at u by
              have := congrArg (·.headD 0) (ev_even (u / 2) [w])
              rwa [show 2 * (u / 2) = u by omega] at this] at h1
          · have h1 := ih _ _ _ h.2 (u / 2) (by omega)
            rw [ev_odd, show 2 * (u / 2) + 1 = u by omega] at h1
            rwa [show w.odd.at (u / 2) = w.at u by
              have := congrArg (·.headD 0) (ev_odd (u / 2) [w])
              rwa [show 2 * (u / 2) + 1 = u by omega] at this] at h1
      · rename_i N hN
        obtain ⟨n, hn, h1⟩ := era_sound (m.at u) (ev u M) (ev u N) (scan_ev u M m [] N hN)
        have go : check fuel k N w = true → Trip (ev u (m :: M)) (w.at u) := by
          intro h
          obtain ⟨n', x, y, a, b, c, _, h2⟩ := ih _ _ _ h u hu
          exact ⟨n + n', x, y, a, b, c, Nat.le_trans hn (Nat.le_add_right _ _), steps_seq trans h1 h2⟩
        split at h
        · rename_i x y
          rw [Bool.or_eq_true] at h
          rcases h with h | h
          · simp only [good, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
            obtain ⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩ := h
            have s1 : x.2 * u = 2 * (y.2 * u) := by rw [e1, Nat.mul_assoc]
            have s2 : y.2 * u = 4 * (y.2 / 4 * u) := by rw [← Nat.mul_assoc]; congr 1; omega
            have s3 : w.2 * u = x.2 * u + y.2 * u := by rw [← e6, Nat.add_mul]
            exact ⟨n, x.at u, y.at u, ⟨by simp only [Form.at]; omega, by simp only [Form.at]; omega,
              by simp only [Form.at]; omega⟩, by simp only [Form.at]; omega, by simp only [Form.at]; omega, hn, h1⟩
          · exact go h
        · exact go h

/-- All flat tapes with `x = 2 y + d - 6` and `y = 1024 + p + 1024 u`, `u < 2^k`. -/
def one (k d p : Nat) : Bool :=
  let y := 1024 + p
  let x := 2 * y + d - 6
  (x + y) % 4 != 0 || check 1000000 k [(x, 2048), (y, 1024)] (x + y, 3072)

/-- All flat tapes with `1024 ≤ y < 1024 + 1024 * 2^k`, in parallel. -/
def checkAll (k : Nat) : Bool :=
  ((List.range (27 * 1024)).map fun i => Task.spawn fun _ => one k (i / 1024) (i % 1024)).all Task.get

theorem one_trip (k d p u : Nat) (h : one k d p = true) (hu : u < 2 ^ k)
    (h4 : (2 * (1024 + p) + d - 6 + (1024 + p)) % 4 = 0) :
    Trip [2 * (1024 + p) + d - 6 + 2048 * u, 1024 + p + 1024 * u] (2 * (1024 + p) + d - 6 + (1024 + p) + 3072 * u) := by
  simp only [one, h4, bne_self_eq_false, Bool.false_or] at h
  exact check_sound _ _ _ _ h u hu

theorem flat_trip (k : Nat) (h : checkAll k = true) (x y : Nat) (hf : Flat x y) (h0 : 1024 ≤ y)
    (h1 : y < 1024 + 1024 * 2 ^ k) : Trip [x, y] (x + y) := by
  obtain ⟨f1, f2, f3⟩ := hf
  simp only [checkAll, List.all_map, List.all_eq_true, List.mem_range, Function.comp] at h
  obtain ⟨p, u, hp, rfl⟩ : ∃ p u, p < 1024 ∧ y = 1024 + p + 1024 * u :=
    ⟨(y - 1024) % 1024, (y - 1024) / 1024, by omega, by omega⟩
  obtain ⟨d, hd, rfl⟩ : ∃ d, d < 27 ∧ x = 2 * (1024 + p) + d - 6 + 2048 * u :=
    ⟨x + 6 - 2 * (1024 + p + 1024 * u), by omega, by omega⟩
  have h2 : one k ((d * 1024 + p) / 1024) ((d * 1024 + p) % 1024) = true := h (d * 1024 + p) (by omega)
  have e1 : (d * 1024 + p) / 1024 = d := by omega
  have e2 : (d * 1024 + p) % 1024 = p := by omega
  rw [e1, e2] at h2
  have h3 := one_trip k d p u h2 (by omega) (by omega)
  have e3 : 2 * (1024 + p) + d - 6 + (1024 + p) + 3072 * u
    = 2 * (1024 + p) + d - 6 + 2048 * u + (1024 + p + 1024 * u) := by omega
  rwa [e3] at h3

/-- The steps of one trip pay for the growth of the cube of the size. -/
theorem cube (z w w' n : Nat) (h1 : w ≤ 3 * z + 32) (h2 : w' ≤ w + 1000) (h0 : 3000 ≤ w)
    (hn : z * z ≤ n) : w' * w' * w' ≤ w * w * w + 40000 * n := by
  have a1 := Nat.mul_le_mul (Nat.mul_le_mul h2 h2) h2
  have a2 : (w + 1000) * (w + 1000) * (w + 1000) = w * w * w + 3000 * (w * w) + 3000000 * w + 1000000000 := by
    simp only [Nat.mul_add, Nat.add_mul]
    have : w * 1000 * w = 1000 * (w * w) := by rw [Nat.mul_comm w 1000, Nat.mul_assoc]
    have := Nat.mul_assoc 1000 w w
    omega
  have a3 := Nat.mul_le_mul_right w h0
  have a4 : (25 * w) * (25 * w) ≤ (76 * z) * (76 * z) := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm 76] at a4
  omega

theorem climb (k : Nat) (h : checkAll k = true) : ∀ (r x y : Nat), Flat x y → 3092 ≤ x + y →
    3 * (1024 + 1024 * 2 ^ k) + 20 ≤ x + y + r →
    ∃ n x' y', 3 * (1024 * 2 ^ k) ≤ x' + y' ∧ (x' + y') * (x' + y') * (x' + y') ≤ (x + y) * (x + y) * (x + y) + 40000 * n ∧
      steps n (cfg [x, y]) = some (cfg [x', y']) := by
  intro r
  induction r with
  | zero => intro x y ⟨_, _, _⟩ h0 h1; exact ⟨0, x, y, by omega, by omega, rfl⟩
  | succ r ih =>
    intro x y hf h0 h1
    have ⟨f1, f2, f3⟩ := hf
    by_cases hy : 1024 + 1024 * 2 ^ k ≤ y
    · exact ⟨0, x, y, by omega, by omega, rfl⟩
    · obtain ⟨n, a, b, g, g1, g2, g3, g4⟩ := flat_trip k h x y hf (by omega) (by omega)
      simp only [List.headD_cons] at g3
      obtain ⟨n', x', y', i1, i3, i4⟩ := ih a b g (by omega) (by omega)
      have hc := cube (y - 4) (x + y) (a + b) n (by omega) g2 (by omega)
        (Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) g3)
      exact ⟨n + n', x', y', i1, by omega, steps_seq trans g4 i4⟩

/-- The eras from `M` until two blocks with at least 3092 cells are left. -/
def begin : Nat → List Nat → Option (List Nat)
  | 0, _ => none
  | f + 1, M => match M with
    | [x, y] => if 3092 ≤ x + y then some [x, y] else (era [x, y]).bind (begin f)
    | M => (era M).bind (begin f)

theorem begin_sound : ∀ (f : Nat) (M N : List Nat), begin f M = some N → ∃ n, steps n (cfg M) = some (cfg N) := by
  intro f
  induction f with
  | zero => intro M N h; cases h
  | succ f ih =>
    have key : ∀ M N, (era M).bind (begin f) = some N → ∃ n, steps n (cfg M) = some (cfg N) := by
      intro M N h
      cases M with
      | nil => cases h
      | cons m M =>
        cases h1 : era (m :: M) with
        | none => rw [h1] at h; cases h
        | some P =>
          rw [h1] at h
          obtain ⟨n, _, h2⟩ := era_sound m M P h1
          obtain ⟨n', h3⟩ := ih P N h
          exact ⟨_, steps_seq trans h2 h3⟩
    intro M N h
    unfold begin at h
    split at h
    · split at h
      · cases h; exact ⟨0, rfl⟩
      · exact key _ _ h
    · exact key _ _ h

theorem first : steps 5 init = some (cfg [4]) := by
  show some (⟨blank, _, _⟩ : Config) = some ⟨blank, _, _⟩
  rw [show (cons false (bl [4]) : Tape) = cons false (rep 4 [true] blank) by simp only [bl, cons_false_blank]]
  rfl

/-- If the program says yes for `k`, the machine runs for about `27 * 8^(k + 10) / 40000` steps. -/
theorem no_halt (k t : Nat) (h : checkAll k = true) (ht : 3092 ^ 3 + 40000 * t ≤ (3 * (1024 * 2 ^ k)) ^ 3) :
    ∃ c, steps t init = some c := by
  have h0 : begin 10000 [4] = some [2061, 1031] := by native_decide
  obtain ⟨n0, h1⟩ := begin_sound _ _ _ h0
  obtain ⟨n, x, y, i1, i2, i3⟩ := climb k h _ 2061 1031 ⟨rfl, by decide, by decide⟩ (by decide) (Nat.le_add_left _ _)
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul i1 i1) i1
  have h5 : (3 * (1024 * 2 ^ k)) ^ 3 = 3 * (1024 * 2 ^ k) * (3 * (1024 * 2 ^ k)) * (3 * (1024 * 2 ^ k)) := by
    simp only [Nat.pow_succ _ 2, Nat.pow_two]
  rw [h5] at ht
  have h3 : t ≤ n := by omega
  have h4 := steps_seq trans (steps_seq trans first h1) i3
  rw [show 5 + n0 + n = t + (5 + n0 + n - t) by omega] at h4
  exact steps_le trans h4

end H110453.Run
