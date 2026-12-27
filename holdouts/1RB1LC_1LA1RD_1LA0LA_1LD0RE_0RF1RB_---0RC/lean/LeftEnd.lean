import Machine

/-!
# The left end counts through the strings of 0s and 1s with no two 0s in a row

Cut the tape when the head, coming back after a rebuild, stands in state A on a new blank cell, two cells left of the
first run (the cut `0 0 V` of `Blocks.lean`).  From there the part of the tape left of the first run of 1s does one thing: whenever the head comes to it
from the right in state C, it sends the head back to the right in state B, and its digits go to the next string.

A string is a list of digits, last digit first; on the tape every digit is two equal cells, and `0 1` follows the last
digit.  `succ` is the step from one string to the next (`left_step`, for every string).  The strings met
are those that start and end in 1 and have no two 0s in a row (`Ok`), and `val`, with the Fibonacci weights
1, 1, 2, 3, 5, .. from the last digit on, numbers them 1, 2, 3, .. without a gap: `dig_eq` says that an `Ok` string
with the value `e` **is** the string after `e` steps.  So the string after a number of steps with thousands of digits
can be written down without running the machine.
-/

namespace H148028

open TM

/-- A digit is two equal cells. -/
def dbl : List Bool → List Bool
  | [] => []
  | b :: d => b :: b :: dbl d

/-- The same without deep recursion, for compiled code. -/
def dblAcc : List Bool → List Bool → List Bool
  | [], acc => acc.reverse
  | b :: d, acc => dblAcc d (b :: b :: acc)

def dblTR (d : List Bool) : List Bool := dblAcc d []

@[csimp] theorem dbl_eq_dblTR : @dbl = @dblTR := by
  have h : ∀ (d acc : List Bool), dblAcc d acc = acc.reverse ++ dbl d := by
    intro d
    induction d with
    | nil => intro acc; simp [dblAcc, dbl]
    | cons b d ih => intro acc; simp [dblAcc, dbl, ih]
  funext d; simp [dblTR, h]

/-- `k` times the word `w` in front of a list. -/
def repL (w : List Bool) : Nat → List Bool → List Bool
  | 0, r => r
  | k + 1, r => w ++ repL w k r

/-- How many 1s a string ends in. -/
def ones : List Bool → Nat
  | true :: d => ones d + 1
  | _ => 0

/-- The next string, last digit first. -/
def succ (d : List Bool) : List Bool :=
  let j := ones d
  (if j % 2 = 1 then [true] else []) ++ repL [true, false] (j / 2) (true :: d.drop (j + 1))

theorem ones_split : ∀ d : List Bool, ∃ r, d = repL [true] (ones d) r ∧ (r = [] ∨ ∃ r', r = false :: r')
  | [] => ⟨[], rfl, .inl rfl⟩
  | false :: d => ⟨_, rfl, .inr ⟨d, rfl⟩⟩
  | true :: d => by
    obtain ⟨r, h, h'⟩ := ones_split d
    exact ⟨r, by simp only [ones, repL, List.singleton_append]; rw [← h], h'⟩

theorem ones_rep (j : Nat) (r : List Bool) (h : r = [] ∨ ∃ r', r = false :: r') : ones (repL [true] j r) = j := by
  induction j with
  | zero => rcases h with rfl | ⟨r', rfl⟩ <;> rfl
  | succ j ih => simp [repL, ones, ih]

theorem drop_rep (j : Nat) (r : List Bool) : (repL [true] j r).drop (j + 1) = r.drop 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simpa [repL] using ih

/-! ## The machine -/

/-- The head comes down over the last 1s in C, turning each digit `1 1` into `1 0`. -/
theorem down (j : Nat) : ∀ (Y R : Tape), steps (j * 2) (lcfg (app (dbl (repL [true] j [])) Y) R .C) =
    some (lcfg Y (rep j [true, false] R) .C) := by
  induction j with
  | zero => intro Y R; rfl
  | succ j ih =>
    intro Y R
    have h1 : steps 2 (lcfg (app [true, true] (app (dbl (repL [true] j [])) Y)) R .C) =
        some (lcfg (app (dbl (repL [true] j [])) Y) (app [true, false] R) .C) := rfl
    have h := steps_seq trans h1 (ih Y (app [true, false] R))
    rw [rep_app_comm] at h
    exact steps_congr trans (by omega) h

/-- Going back up in D, two digits at a time become `0 1`. -/
theorem up (q : Nat) : ∀ (Y R : Tape), ∃ n, steps n ⟨Y, rep (2 * q) [true, false] R, .D⟩ =
    some ⟨app (dbl (repL [true, false] q [])) Y, R, .D⟩ := by
  induction q with
  | zero => intro Y R; exact ⟨0, rfl⟩
  | succ q ih =>
    intro Y R
    have h1 : steps 6 ⟨Y, rep 2 [true, false] (rep (2 * q) [true, false] R), .D⟩ =
        some ⟨app [true, true, false, false] Y, rep (2 * q) [true, false] R, .D⟩ := rfl
    obtain ⟨n', h'⟩ := ih (app [true, true, false, false] Y) R
    refine ⟨6 + n', ?_⟩
    have h3 := steps_seq trans h1 h'
    have e2 : rep 2 [true, false] (rep (2 * q) [true, false] R) = rep (2 * (q + 1)) [true, false] R := by
      rw [← rep_add, Nat.add_comm]; rfl
    rw [e2] at h3
    refine h3.trans ?_
    have : ∀ (q : Nat) (Y : Tape), app (dbl (repL [true, false] q [])) (app [true, true, false, false] Y) =
        app (dbl (repL [true, false] (q + 1) [])) Y := by
      intro q
      induction q with
      | zero => intro Y; rfl
      | succ q ih => intro Y; exact congrArg (app [true, true, false, false]) (ih Y)
    rw [this]

theorem dbl_append (a b : List Bool) : dbl (a ++ b) = dbl a ++ dbl b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [dbl, ih]

theorem repL_append (w : List Bool) (k : Nat) (r : List Bool) : repL w k r = repL w k [] ++ r := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [repL]; rw [ih, List.append_assoc]

/-- The tape left of the first run while the left end waits: the string `d`, then `0 1`. -/
def leftT (d : List Bool) : Tape := app ([true, false] ++ dbl d) blank

theorem turn (r : List Bool) (h : r = [] ∨ ∃ r', r = false :: r') (Z : Tape) (hZ : Z 0 = true) :
    steps 3 (lcfg (app (dbl r) blank) Z .C) = some ⟨app [true, true] (app (dbl (r.drop 1)) blank), Z, .D⟩ := by
  have hz : Z = cons true (tail Z) := by funext n; cases n <;> simp [hZ, tail]
  rcases h with rfl | ⟨r', rfl⟩
  · rw [hz]; rfl
  · rw [hz]; rfl

/-- **One step of the left end**, for every string and every tape on the right. -/
theorem left_step (d : List Bool) (R : Tape) :
    ∃ n, 1 ≤ n ∧ steps n (lcfg (leftT d) R .C) = some ⟨leftT (succ d), R, .B⟩ := by
  obtain ⟨r, hd, hr⟩ := ones_split d
  generalize hj : ones d = j at hd
  have h0 : steps 4 (lcfg (leftT d) R .C) = some (lcfg (app (dbl d) blank) (app [true, true] R) .C) := rfl
  have e1 : app (dbl d) blank = app (dbl (repL [true] j [])) (app (dbl r) blank) := by
    rw [app_app, ← dbl_append, ← repL_append, ← hd]
  rw [e1] at h0
  have h1 := steps_seq trans h0 (down j (app (dbl r) blank) (app [true, true] R))
  have hz : rep j [true, false] (app [true, true] R) 0 = true := by cases j <;> rfl
  have h2 := steps_seq trans h1 (turn r hr _ hz)
  have hdrop : d.drop (j + 1) = r.drop 1 := by rw [hd]; exact drop_rep j r
  have es : succ d = (if j % 2 = 1 then [true] else []) ++ repL [true, false] (j / 2) (true :: r.drop 1) := by
    simp only [succ, hj, hdrop]
  have et : app [true, true] (app (dbl (r.drop 1)) blank) = app (dbl (true :: r.drop 1)) blank := rfl
  rw [et] at h2
  generalize r.drop 1 = r' at h2 es
  rcases Nat.mod_two_eq_zero_or_one j with hm | hm
  · obtain ⟨n, hu⟩ := up (j / 2) (app (dbl (true :: r')) blank) (app [true, true] R)
    rw [show 2 * (j / 2) = j by omega] at hu
    have h3 := steps_seq trans h2 hu
    have h4 := steps_seq trans h3 (show steps 2 _ = some ⟨app [true, false] (app (dbl (repL [true, false] (j / 2) []))
      (app (dbl (true :: r')) blank)), R, .B⟩ from rfl)
    refine ⟨_, by omega, h4.trans ?_⟩
    rw [app_app (dbl _), ← dbl_append, ← repL_append, es]; simp [hm, leftT]
  · obtain ⟨n, hu⟩ := up (j / 2) (app (dbl (true :: r')) blank) (app [true, false, true, true] R)
    have e : rep (2 * (j / 2)) [true, false] (app [true, false, true, true] R) =
        rep j [true, false] (app [true, true] R) := by
      have : app [true, false, true, true] R = app [true, false] (app [true, true] R) := rfl
      rw [this, rep_app_comm, show 2 * (j / 2) + 1 = j by omega]
    rw [e] at hu
    have h3 := steps_seq trans h2 hu
    have h4 := steps_seq trans h3 (show steps 12 _ = some ⟨app [true, false, true, true]
      (app (dbl (repL [true, false] (j / 2) [])) (app (dbl (true :: r')) blank)), R, .B⟩ from rfl)
    refine ⟨_, by omega, h4.trans ?_⟩
    rw [app_app (dbl _), ← dbl_append, ← repL_append, es]; simp [hm, leftT, dbl]

/-! ## The number of a string -/

/-- The string after `e` steps from the empty one. -/
def dig : Nat → List Bool
  | 0 => []
  | e + 1 => succ (dig e)

/-- The value with the weights `a`, `b`, `a + b`, .. from the last digit on (tail recursive). -/
def valA : Nat → Nat → Nat → List Bool → Nat
  | acc, _, _, [] => acc
  | acc, a, b, x :: d => valA (if x then acc + a else acc) b (a + b) d

def val (a b : Nat) : List Bool → Nat
  | [] => 0
  | x :: d => (if x then a else 0) + val b (a + b) d

theorem valA_eq : ∀ (d : List Bool) (acc a b : Nat), valA acc a b d = acc + val a b d
  | [], _, _, _ => rfl
  | x :: d, acc, a, b => by
    simp only [valA, val, valA_eq d]
    cases x <;> simp <;> omega

/-- Starts and ends in 1 (or is empty), no two 0s in a row; last digit first. -/
def Ok : List Bool → Bool
  | [] => true
  | false :: _ => false
  | true :: false :: true :: d => Ok (true :: d)
  | true :: false :: _ => false
  | [true] => true
  | true :: true :: d => Ok (true :: d)

theorem carry_val (q : Nat) : ∀ (a b : Nat) (r : List Bool),
    val a b (repL [true, false] q (true :: r)) = val a b (repL [true] (2 * q) (false :: r)) + a := by
  induction q with
  | zero => intro a b r; simp [repL, val]; omega
  | succ q ih =>
    intro a b r
    have := ih (a + b) (b + (a + b)) r
    simp only [show 2 * (q + 1) = 2 * q + 1 + 1 by omega, repL, List.cons_append, List.nil_append, val, this]
    simp; omega

/-- Reading off the digits that the last step has set. -/
theorem parse : ∀ (n : Nat) (t : List Bool), t.length ≤ n → Ok (true :: t) = true →
    ∃ q r, true :: t = repL [true, false] q (true :: r) ∧ (r = [] ∨ ∃ r', r = true :: r' ∧ Ok (true :: r') = true)
  | _, [], _, _ => ⟨0, [], rfl, .inl rfl⟩
  | _, true :: t, _, h => ⟨0, true :: t, rfl, .inr ⟨t, rfl, h⟩⟩
  | _, [false], _, h => by simp [Ok] at h
  | _, false :: false :: t, _, h => by simp [Ok] at h
  | 0, false :: true :: t, hn, _ => by simp at hn
  | n + 1, false :: true :: t, hn, h => by
    obtain ⟨q, r, e, h'⟩ := parse n t (by simp at hn; omega) (by simpa [Ok] using h)
    exact ⟨q + 1, r, by simp [repL, ← e], h'⟩

theorem ok_ones : ∀ (j : Nat) (r : List Bool), Ok (true :: r) = true → Ok (true :: repL [true] j (false :: true :: r)) = true
  | 0, r, h => by simpa [repL, Ok] using h
  | j + 1, r, h => by simpa [repL, Ok] using ok_ones j r h

theorem ok_ones' : ∀ (j : Nat), Ok (repL [true] j []) = true
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by simpa [repL, Ok] using ok_ones' (j + 1)

theorem val_ones_false (j : Nat) : ∀ a b : Nat, val a b (repL [true] j [false]) = val a b (repL [true] j []) := by
  induction j with
  | zero => intro a b; simp [repL, val]
  | succ j ih => intro a b; simp [repL, val, ih]

/-- Every string but the empty one is the next of another. -/
theorem pred_exists (d : List Bool) (hd : Ok d = true) (hne : d ≠ []) :
    ∃ p, Ok p = true ∧ succ p = d ∧ val 1 1 d = val 1 1 p + 1 := by
  -- from the parity `o` of the number of last 1s, `q` pairs, and what stands above
  have key : ∀ (o q : Nat) (r : List Bool), o ≤ 1 → (o = 0 → q = 0 → r = []) →
      (r = [] ∨ ∃ r', r = true :: r' ∧ Ok (true :: r') = true) →
      d = (if o = 1 then [true] else []) ++ repL [true, false] q (true :: r) →
      ∃ p, Ok p = true ∧ succ p = d ∧ val 1 1 d = val 1 1 p + 1 := by
    intro o q r ho hz hr e
    have hs : ∀ s, (s = [] ∨ ∃ s', s = false :: s') → s.drop 1 = r → succ (repL [true] (2 * q + o) s) = d := by
      intro s hs hsr
      have h1 : (2 * q + o) / 2 = q := by omega
      have h2 : ((2 * q + o) % 2 = 1) = (o = 1) := by apply propext; constructor <;> omega
      simp only [succ, ones_rep _ s hs, drop_rep, hsr, h1, h2, e]
    have hv : val 1 1 d = val 1 1 (repL [true] (2 * q + o) (false :: r)) + 1 := by
      rcases (by omega : o = 0 ∨ o = 1) with rfl | rfl
      · rw [e]; simpa using carry_val q 1 1 r
      · rw [e]; simp only [ite_true, List.singleton_append, repL, val]
        rw [carry_val q 1 (1 + 1) r]; omega
    rcases hr with rfl | ⟨r', rfl, hr'⟩
    · exact ⟨repL [true] (2 * q + o) [], ok_ones' _, hs [] (.inl rfl) rfl, by rw [hv, val_ones_false]⟩
    · obtain ⟨m, hm⟩ : ∃ m, 2 * q + o = m + 1 := by
        rcases Nat.eq_zero_or_pos (2 * q + o) with h | h
        · exact absurd (hz (by omega) (by omega)) (by simp)
        · exact ⟨2 * q + o - 1, by omega⟩
      refine ⟨repL [true] (2 * q + o) (false :: true :: r'), ?_, hs _ (.inr ⟨_, rfl⟩) rfl, hv⟩
      rw [hm]; exact ok_ones m r' hr'
  match d, hne, hd with
  | false :: _, _, hd => simp [Ok] at hd
  | [true], _, _ => exact key 0 0 [] (by omega) (fun _ _ => rfl) (.inl rfl) rfl
  | true :: true :: t, _, hd =>
    obtain ⟨q, r, e, hr⟩ := parse _ t (Nat.le_refl _) (by simpa [Ok] using hd)
    exact key 1 q r (by omega) (by omega) hr (by simp [← e])
  | true :: false :: t, _, hd =>
    obtain ⟨q, r, e, hr⟩ := parse _ (false :: t) (Nat.le_refl _) hd
    refine key 0 q r (by omega) ?_ hr (by simpa using e)
    intro _ hq; subst hq
    simp only [repL, List.cons.injEq, true_and] at e
    rcases hr with h | ⟨r', h, _⟩
    · exact h
    · rw [h] at e; simp at e

/-- **The string after `e` steps** is the one with the value `e`. -/
theorem dig_eq : ∀ (e : Nat) (d : List Bool), Ok d = true → val 1 1 d = e → dig e = d
  | 0, [], _, _ => rfl
  | 0, false :: _, h, _ => by simp [Ok] at h
  | 0, true :: d, _, hv => by simp [val] at hv
  | e + 1, d, h, hv => by
    obtain ⟨p, hp, hs, hv'⟩ := pred_exists d h (by rintro rfl; simp [val] at hv)
    rw [dig, dig_eq e p hp (by omega), hs]

end H148028
