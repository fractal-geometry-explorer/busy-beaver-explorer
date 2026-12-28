import Digits

/-!
# The run from blank tape with many returns at once

`play` lets the head run return by return (`TM.WordRuns.far`).  When the tape at a return is a row of gliders in the background (`read`, unproved, its answer
is checked with `same`), it takes as many returns at once as the gaps between the gliders allow (`returns`).  `play` counts steps from below: only those of
the jumps, at least `53 N (N - 1)` for `N` returns.
-/

namespace H3389

open TM TM.Chunk TM.WordRuns

def eW : Nat := enc W

/-- The words of a row and what follows, as runs. -/
def runsOf : List (Fin 7 × Nat) → Runs → Runs
  | [], E => E
  | (s, m) :: t, E => (enc (G s), 1) :: (eW, m) :: runsOf t E

theorem runsOf_ok (t : List (Fin 7 × Nat)) (E : Runs) : on (runsOf t E) blank = den t (on E blank) := by
  induction t with
  | nil => rfl
  | cons g t ih => obtain ⟨s, m⟩ := g; simp only [runsOf, on, den, eW, dec_enc, rep_one, ih]

def head6 : Nat := enc (bits "001100")

/-! ## Reading a tape (unproved) -/

/-- The first `k` cells at least. -/
def starts (x w : List Bool) : Bool := x.take w.length == w

/-- The background words at the front: how many, and the rest as cells `x` and runs. -/
def readW : Nat → Nat → List Bool → Runs → Nat × List Bool × Runs
  | 0, n, x, s => (n, x, s)
  | fuel + 1, n, x, s =>
    match s with
    | (_, 0) :: s => readW fuel n x s
    | (w, k + 1) :: s =>
      let d := dec w
      let l := d.length / 10
      if d.length % 10 = 0 ∧ 0 < k ∧ x.length < 40 ∧ x ++ d == pow l W ++ x then readW fuel (n + l * (k + 1)) x s
      else if starts x W then readW fuel (n + 1) (x.drop 10) ((w, k + 1) :: s)
      else if x.length < 32 then readW fuel n (x ++ d) (if k = 0 then s else (w, k) :: s)
      else (n, x, (w, k + 1) :: s)
    | [] => if starts x W then readW fuel (n + 1) (x.drop 10) [] else (n, x, [])

def shapeAt (x : List Bool) : Option (Fin 7) :=
  [(0 : Fin 7), 1, 2, 3, 4, 5, 6].find? fun s => starts x (G s ++ W)

/-- What is not read: cells and runs. -/
def rest (x : List Bool) (s : Runs) : Runs := if x.isEmpty then s else (enc x, 1) :: s

/-- The row: gliders with the words after them, while at least `10` words follow.  `c` is at least the number of visits that can matter there; when it is
used up the gliders further out are left unread. -/
def readRow : Nat → Nat → List Bool → Runs → List (Fin 7 × Nat) × Runs
  | 0, _, x, s => ([], rest x s)
  | fuel + 1, c, x, s =>
    match if c = 0 then none else shapeAt x with
    | none => ([], rest x s)
    | some g =>
      let (m, x', s') := readW 1000000 0 (x.drop (G g).length) s
      if m < 10 then ([], rest x s) else
      let v := min c (7 * m)
      let (t, E) := readRow fuel (if v = 1 then 0 else 2 * (v / 7) + min 2 ((v % 7 + 1) / 2)) x' s'
      ((g, m) :: t, E)

/-- At a return: the words before the first glider, the row, the rest; all of the row if `whole`. -/
def read (whole : Bool) (rs : Runs) : Option (Nat × List (Fin 7 × Nat) × Runs) :=
  let (x, s) := take false 50 16 rs
  if starts x (bits "001100") then
    let (n, x', s') := readW 1000000 0 (x.drop 6) s
    if n < 4 then none else
    match readRow 2000 (if whole then 2 ^ 10000 else n / 3 * 7 + 7) x' s' with
    | ([], _) => none
    | (t, E) => some (n, t, E)
  else none

/-! ## How many returns (unproved) -/

/-- The most visits in which a glider in shape `s` lets the head go on at most `a` times. -/
def most : Nat → Fin 7 → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, s, a => if (goes s).toNat ≤ a then most fuel (s + 1) (a - (goes s).toNat) + 1 else 0

def bound (t : List (Fin 7 × Nat)) : Nat := t.foldr (fun (s, _) a => 7 * (a / 2) + most 8 s (a % 2)) 0

/-- The most returns that `adv` can take. -/
def choose (n : Nat) (t : List (Fin 7 × Nat)) : Nat :=
  let ok := fun N => (adv N n t).isSome
  let b := bound t
  if ok b then b else Id.run do
    let mut lo := 0
    let mut hi := b
    for _ in [0:5000] do
      if hi ≤ lo + 1 then break
      let m := (lo + hi) / 2
      if ok m then lo := m else hi := m
    return lo

/-! ## The program -/

/-- One jump, if there is one: the runs after it and the steps.  With `whole` also a jump of no return, which only writes the tape in words again. -/
def jump (whole : Bool) (rs : Runs) : Option (Runs × Nat) :=
  match read whole rs with
  | none => none
  | some (n, t, E) =>
    let N := choose n t
    if N < 2 ∧ !whole then none else
    if same 5000 rs [] ((head6, 1) :: (eW, n) :: runsOf t E) then
      match adv N n t with
      | none => none
      | some (n', t') => some ((head6, 1) :: (eW, N + n') :: runsOf t' E, 53 * (N * (N - 1)))
    else none

theorem jump_ok {whole : Bool} {rs rs' : Runs} {k : Nat} (h : jump whole rs = some (rs', k)) :
    ReachGe trans ⟨blank, cons false (on rs blank), .A⟩ ⟨blank, cons false (on rs' blank), .A⟩ k := by
  unfold jump at h
  split at h
  · cases h
  · next n t E _ =>
    simp only at h
    split at h
    · cases h
    · split at h
      · next hs =>
        split at h
        · cases h
        · next n' t' ha =>
          cases h
          have := returns (adv_ok ha (on E blank))
          rw [← rep_add] at this
          rw [same_sound _ _ _ _ hs blank]
          simpa only [ret, on, head6, eW, dec_enc, rep_one, runsOf_ok, app_nil] using this
      · cases h

/-- The run: `rs` right of a blank left half line, the head on the blank cell before it in state `q`; `a` steps counted. -/
def go : Nat → Runs → St → Book trans → Nat → Nat → Nat
  | 0, _, _, _, a, _ => a
  | fuel + 1, rs, q, S, a, M =>
    if M ≤ a then a else
    match if q = .A then jump (fuel % 500 < 2) rs else none with
    | some (rs', k) =>
      match far 100000 false [] ((2, 1) :: rs') .A S with
      | (S, some (q', rs'')) => go fuel rs'' q' S (a + k) M
      | (_, none) => a + k
    | none =>
      match far 100000 false [] ((2, 1) :: rs) q S with
      | (S, some (q', rs'')) => go fuel rs'' q' S a M
      | (_, none) => a

theorem far_go {fuel : Nat} {rs rs' : Runs} {q q' : St} {S S' : Book trans} (h : far fuel false [] ((2, 1) :: rs) q S = (S', some (q', rs'))) :
    ReachGe trans ⟨blank, cons false (on rs blank), q⟩ ⟨blank, cons false (on rs' blank), q'⟩ 0 := by
  have := far_ok _ _ _ _ _ _ h blank
  simpa [at', onL, on, show dec 2 = [false] by simp [dec], app, tail_blank, show blank 0 = false from rfl] using this

theorem go_ok {start : Config} : ∀ (fuel : Nat) (rs : Runs) (q : St) (S : Book trans) (a M : Nat),
    ReachGe trans start ⟨blank, cons false (on rs blank), q⟩ a → ∃ c, steps (go fuel rs q S a M) start = some c := by
  intro fuel
  induction fuel with
  | zero => intro rs q S a M h; exact h.runs
  | succ fuel ih =>
    intro rs q S a M h
    simp only [go]
    split
    · exact h.runs
    · split
      · next rs' k hj =>
        split at hj
        · next hq =>
          subst hq
          have h₁ := h.trans trans (jump_ok hj)
          split
          · next hf => exact ih _ _ _ _ _ (h₁.trans trans (far_go hf))
          · exact h₁.runs
        · cases hj
      · split
        · next hf => exact ih _ _ _ _ _ (h.trans trans (far_go hf))
        · exact h.runs

def ix : St → Nat | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

/-- At least `N` steps counted from blank tape, started in state `q`. -/
def long (q : St) (N : Nat) : Bool := decide (N ≤ go 1000000000 [] q (Book.new ix 131072) 0 N)

theorem long_sound {q : St} {N : Nat} (h : long q N = true) : ∃ c, steps N (blankCfg q) = some c := by
  have := go_ok 1000000000 [] q (Book.new ix 131072) 0 N (start := blankCfg q) (by
    rw [show cons false (on [] blank) = blank from cons_false_blank]; exact ReachGe.refl trans _)
  obtain ⟨c, hc⟩ := this
  exact ReachGe.runs trans ⟨_, of_decide_eq_true h, hc⟩

end H3389
