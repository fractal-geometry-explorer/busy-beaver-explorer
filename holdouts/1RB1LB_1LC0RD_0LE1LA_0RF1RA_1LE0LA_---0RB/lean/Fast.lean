import Trip

/-!
# 1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB: a round trip as a few operations on one big number

At the start of a round trip everything left of the head is blank, so the tape is one number `X`: bit `i` is the cell
`i` places right of the head (`T X`).  `Trip.lean` proves that a round trip rewrites the cells up to the first `0 0` by
`c'[p] = (c[p] == c[p + 3])` when no 1 stands alone before that point.  On `X` that is a fixed number of shifts and
bitwise operations (`fast`), whatever the length of the tape.  The other round trips (a lone 1 before the first `0 0`:
those that reach the right end of the tape, and a few early ones) are run step by step on lists (`slow`).

* `fast_sound`, `slow_sound`: both are round trips of the machine, `fast` with a lower bound on its steps.
* `far`: if `L` round trips add up to at least `N` steps, the machine runs `N` steps from blank tape without a halt.
-/

namespace H696

open TM

/-- The tape of a number: cell `i` is bit `i`. -/
def T (X : Nat) : Tape := fun i => X.testBit i

/-- The start of a round trip. -/
def C (X : Nat) : Config := ⟨blank, T X, .A⟩

/-! ## Reading a tape as runs -/

theorem app_lt : ∀ (w : List Bool) (S : Tape) (i : Nat), i < w.length → app w S i = w.getD i false := by
  intro w
  induction w with
  | nil => intro S i h; simp at h
  | cons a w ih =>
    intro S i h
    cases i with
    | zero => rfl
    | succ i => simpa using ih S i (by simpa using h)

theorem app_ge : ∀ (w : List Bool) (S : Tape) (n : Nat), app w S (w.length + n) = S n := by
  intro w
  induction w with
  | nil => intro S n; simp
  | cons a w ih =>
    intro S n
    rw [List.length_cons, show w.length + 1 + n = (w.length + n) + 1 by omega]
    exact ih S n

theorem app_at {w : List Bool} {L : Nat} (h : w.length = L) (S : Tape) (n : Nat) : app w S (L + n) = S n :=
  h ▸ app_ge w S n

theorem eq_app {c : Tape} {w : List Bool} (h : ∀ i, i < w.length → c i = w.getD i false) :
    c = app w (fun n => c (w.length + n)) := by
  funext i
  by_cases hi : i < w.length
  · rw [app_lt w _ i hi, h i hi]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
    rw [app_ge]

/-- The first 0 of a stream that has one. -/
theorem first_zero : ∀ (n : Nat) (d : Tape), d n = false → ∃ m, m ≤ n ∧ d m = false ∧ ∀ i, i < m → d i = true := by
  intro n
  induction n with
  | zero => intro d h; exact ⟨0, Nat.le_refl _, h, fun i hi => absurd hi (by omega)⟩
  | succ n ih =>
    intro d h
    cases h0 : d 0 with
    | false => exact ⟨0, by omega, h0, fun i hi => absurd hi (by omega)⟩
    | true =>
      obtain ⟨m, h1, h2, h3⟩ := ih (fun i => d (i + 1)) h
      refine ⟨m + 1, by omega, h2, fun i hi => ?_⟩
      cases i with
      | zero => exact h0
      | succ i => exact h3 i (by omega)

/-- A stretch that starts with a 0, has its first `0 0` at `s` and no lone 1 before it is a list of runs. -/
theorem parse : ∀ (s : Nat) (c : Tape), c 0 = false → c s = false → c (s + 1) = false →
    (∀ i, i < s → c i = true ∨ c (i + 1) = true) → (∀ i, i ≤ s → c (i + 1) = true → c i = true ∨ c (i + 2) = true) →
    ∃ ks, span ks = s ∧ c = cons false (app (runs ks) (cons false (fun n => c (s + 2 + n)))) := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
    intro c h0 hs hs1 hz ho
    by_cases e : s = 0
    · subst e
      refine ⟨[], rfl, ?_⟩
      funext i
      match i with
      | 0 => exact h0
      | 1 => exact hs1
      | i + 2 => show c (i + 2) = c (0 + 2 + i); congr 1; omega
    · have c1 : c 1 = true := (hz 0 (by omega)).resolve_left (by rw [h0]; simp)
      have c2 : c 2 = true := (ho 0 (by omega) c1).resolve_left (by rw [h0]; simp)
      obtain ⟨m, m1, m2, m3⟩ := first_zero (s - 1) (fun i => c (i + 1)) (by
        show c (s - 1 + 1) = false; rw [show s - 1 + 1 = s by omega]; exact hs)
      have m2' : c (m + 1) = false := m2
      have hm : 2 ≤ m := by
        rcases Nat.lt_or_ge m 2 with h | h
        · exfalso
          have : m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl
          · rw [c1] at m2'; simp at m2'
          · rw [c2] at m2'; simp at m2'
        · exact h
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      obtain ⟨ks, i1, i2⟩ := ih (s - (k + 3)) (by omega) (fun n => c (k + 3 + n)) m2'
        (by show c _ = false; rw [show k + 3 + (s - (k + 3)) = s by omega]; exact hs)
        (by show c _ = false; rw [show k + 3 + (s - (k + 3) + 1) = s + 1 by omega]; exact hs1)
        (fun i hi => hz (k + 3 + i) (by omega))
        (fun i hi h => ho (k + 3 + i) (by omega) h)
      refine ⟨k :: ks, by simp only [span, i1]; omega, ?_⟩
      have t1 : tail c = app (run k) (fun n => tail c (k + 3 + n)) := by
        have l : (run k).length = k + 3 := by simp [run]
        have := eq_app (c := tail c) (w := run k) (fun i hi => by
          rw [l] at hi
          rcases Nat.lt_or_ge i (k + 2) with h | h
          · have : tail c i = true := m3 i h
            rw [this]
            simp [run, List.getD, List.getElem?_append_left, h]
          · have e : i = k + 2 := by omega
            subst e
            have : tail c (k + 2) = false := m2'
            rw [this]
            simp [run, List.getD])
        rw [l] at this; exact this
      have t2 : (fun n => tail c (k + 3 + n)) = app (runs ks) (cons false (fun n => c (s + 2 + n))) := by
        funext n
        have := congrFun i2 (n + 1)
        show c (k + 3 + n + 1) = _
        rw [show k + 3 + n + 1 = k + 3 + (n + 1) by omega]
        refine this.trans ?_
        show app (runs ks) _ n = _
        congr 2
        funext j
        show c (k + 3 + (s - (k + 3) + 2 + j)) = _
        congr 1; omega
      funext i
      cases i with
      | zero => exact h0
      | succ i =>
        show tail c i = app (runs (k :: ks)) _ i
        rw [t1, t2, app_app]; rfl

/-! ## The big-number round trip -/

/-- Where the first `0 0` starts, looked for in the lowest `w`, `4 w`, `16 w`, ... bits.  Nothing is proved about this
number: `fast` checks it. -/
def place : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, w, X =>
    let W := X &&& (1 <<< w - 1)
    let Z := W ||| W >>> 1
    let s := Nat.log2 (Z ^^^ (Z + 1))
    if s + 2 < w then s else place n (4 * w) X

/-- A round trip on the number: the new number and a lower bound on the steps.  `none` if a 1 stands alone before the
first `0 0`.  Only the last line touches the whole number, the rest its lowest `s + 3` bits. -/
def fast (X : Nat) : Option (Nat × Nat) :=
  let s := place 40 256 X
  let M := 1 <<< (s + 1) - 1
  let P := X &&& (1 <<< (s + 2 + 1) - 1)
  let P1 := P >>> 1
  let A := P1 &&& M
  if P &&& 1 = 0 ∧ (P ||| P1) &&& M = M >>> 1 ∧ A &&& (P ||| P >>> 2) = A then
    let V := (P &&& M) ||| (3 <<< (s + 1))
    some ((((M ^^^ ((V ^^^ (V >>> 3)) &&& M)) ||| (1 <<< (s + 1))) <<< 1) ||| ((X >>> (s + 2)) <<< (s + 3)), 2 * s + 3)
  else none

theorem bit_M (s i : Nat) : (1 <<< (s + 1) - 1).testBit i = decide (i ≤ s) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩

theorem steps_ge {ks : List Nat} {s : Nat} (h : span ks = s) : 2 * s + 3 ≤ ncost ks + 2 := by
  have h1 := trip_steps ks
  have h2 : ∀ ks : List Nat, 3 * ks.length ≤ span ks := by
    intro ks
    induction ks with
    | nil => simp [span]
    | cons k ks ih => simp only [span, List.length_cons]; omega
  have := h2 ks
  omega

theorem fast_sound {X Y n : Nat} (h : fast X = some (Y, n)) :
    ∃ m, n ≤ m ∧ steps m (C X) = some (C Y) := by
  unfold fast at h
  simp only at h
  generalize place 40 256 X = s at h
  split at h
  · rename_i hc
    obtain ⟨c0, cz, co⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hY, rfl⟩ := h
    have z : ∀ i, i ≤ s → (X.testBit i || X.testBit (i + 1)) = decide (i < s) := by
      intro i hi
      have := congrArg (fun N => N.testBit i) cz
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, bit_M, hi, decide_true, Bool.and_true,
        show i ≤ s + 2 by omega, show 1 + i ≤ s + 2 by omega] at this
      rw [Nat.add_comm 1 i] at this
      rw [this]; congr 1
    have o : ∀ i, i ≤ s → X.testBit (i + 1) = true → X.testBit i = true ∨ X.testBit (i + 2) = true := by
      intro i hi h1
      have := congrArg (fun N => N.testBit i) co
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, bit_M, hi, decide_true, Bool.and_true,
        show i ≤ s + 2 by omega, show 1 + i ≤ s + 2 by omega, show 2 + i ≤ s + 2 by omega] at this
      rw [Nat.add_comm 1 i, Nat.add_comm 2 i, h1] at this
      simpa using this
    have zs := z s (Nat.le_refl s)
    simp only [Nat.lt_irrefl, decide_false, Bool.or_eq_false_iff] at zs
    have c0' : X.testBit 0 = false := by
      have := congrArg (fun N => N.testBit 0) c0
      simpa only [Nat.testBit_and, bit_M, Nat.zero_le, decide_true, Bool.and_true, Nat.testBit_one_zero, Nat.zero_testBit]
        using this
    obtain ⟨ks, hk, ht⟩ := parse s (T X) c0' zs.1 zs.2
      (fun i hi => by have := z i (by omega); simpa [T, hi] using this) o
    refine ⟨ncost ks + 2, steps_ge hk, ?_⟩
    have tr := trip ks blank (fun n => T X (s + 2 + n))
    rw [← ht] at tr
    refine tr.trans (congrArg some ?_)
    -- the new tape, cell by cell
    have lw : (runs ks).length = s := by rw [runs_length, hk]
    have lc : (ca3 (false :: runs ks ++ [true, true, false])).length = s + 1 := by
      rw [ca3_length]; simp [lw]
    have vw : ∀ i, i ≤ s → (false :: runs ks ++ [true, true, false]).getD i false = X.testBit i := by
      intro i hi
      have h1 : T X i = app (false :: runs ks) (cons false (fun n => T X (s + 2 + n))) i := congrFun ht i
      have h2 : i < (false :: runs ks).length := by rw [List.length_cons, lw]; omega
      rw [app_lt _ _ _ h2] at h1
      rw [show X.testBit i = T X i from rfl, h1]
      simp only [List.getD]
      rw [List.getElem?_append_left h2]
    have vh : ∀ i, (false :: runs ks ++ [true, true, false]).getD (s + 1 + i) false = [true, true, false].getD i false := by
      intro i
      have h2 : (false :: runs ks).length = s + 1 := by rw [List.length_cons, lw]
      simp only [List.getD]
      rw [List.getElem?_append_right (by omega), h2, show s + 1 + i - (s + 1) = i by omega]
    have key : cons false (app (ca3 (false :: runs ks ++ [true, true, false])) (cons true (fun n => T X (s + 2 + n))))
        = T Y := by
      funext i
      subst hY
      cases i with
      | zero => simp [T]
      | succ i =>
        show app _ _ i = _
        simp only [T, Nat.testBit_shiftLeft, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
          bit_M, Nat.add_sub_cancel]
        rcases Nat.lt_trichotomy i (s + 1) with hi | hi | hi
        · rw [app_lt _ _ _ (by rw [lc]; exact hi), ca3_getD _ i (by simp [lw]; omega), vw i (by omega)]
          have e1 : decide (i ≤ s) = true := by simp; omega
          have e2 : ¬ (i ≥ s + 1) := by omega
          have e3 : ¬ (i + 1 ≥ s + 3) := by omega
          have e0 : i ≤ s + 2 := by omega
          rcases Nat.lt_or_ge s (i + 3) with h3 | h3
          · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show s + 1 ≤ i + 3 by omega)
            have hj3 : j < 3 := by omega
            rw [hj, vh j]
            have e4 : 3 + i = s + 1 + j := by omega
            have e5 : s < s + 1 + j := by omega
            have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            have b0 : Nat.testBit 3 0 = true := rfl
            have b1 : Nat.testBit 3 1 = true := rfl
            have b2 : Nat.testBit 3 2 = false := rfl
            generalize X.testBit i = a
            rcases this with rfl | rfl | rfl <;> cases a <;>
              simp [e0, e1, e2, e3, e4, e5, b0, b1, b2, Nat.add_sub_cancel_left]
          · rw [vw (i + 3) h3]
            have e4 : ¬ (3 + i ≥ s + 1) := by omega
            have e5 : 3 + i ≤ s := by omega
            have e6 : 3 + i ≤ s + 2 := by omega
            rw [Nat.add_comm i 3]
            generalize X.testBit i = a
            generalize X.testBit (3 + i) = b
            cases a <;> cases b <;> simp [e0, e1, e2, e3, e4, e5, e6]
        · subst hi
          rw [show s + 1 = s + 1 + 0 from rfl, app_at lc]
          simp
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show s + 2 ≤ i by omega)
          rw [show s + 2 + j = s + 1 + (j + 1) by omega, app_at lc]
          have e1 : ¬ (s + 1 + (j + 1) ≤ s) := by omega
          have e2 : s + 1 + (j + 1) + 1 ≥ s + 3 := by omega
          have e3 : s + 2 + (s + 1 + (j + 1) + 1 - (s + 3)) = s + 2 + j := by omega
          have e4 : s + 1 + (j + 1) - (s + 1) = j + 1 := by omega
          have e5 : Nat.testBit 1 (j + 1) = false := by simp [Nat.testBit_succ]
          simp only [e1, e2, e3, e4, e5, cons_succ]
          simp
    show (⟨blank, cons false (app _ _), .A⟩ : Config) = ⟨blank, T Y, .A⟩
    rw [key]
  · exact absurd h (by simp)

/-! ## The other round trips, step by step -/

/-- The `2 ^ d` lowest bits, lowest first (splitting in halves, so that long numbers are read quickly). -/
def bitsD : Nat → Nat → List Bool
  | 0, X => [X.testBit 0]
  | d + 1, X => bitsD d (X % 2 ^ 2 ^ d) ++ bitsD d (X >>> 2 ^ d)

theorem bitsD_length : ∀ (d X : Nat), (bitsD d X).length = 2 ^ d := by
  intro d
  induction d with
  | zero => intro X; rfl
  | succ d ih => intro X; simp only [bitsD, List.length_append, ih]; omega

theorem bitsD_getD : ∀ (d X i : Nat), i < 2 ^ d → (bitsD d X).getD i false = X.testBit i := by
  intro d
  induction d with
  | zero => intro X i h; have : i = 0 := by omega
            subst this; rfl
  | succ d ih =>
    intro X i h
    simp only [bitsD, List.getD]
    by_cases hi : i < 2 ^ d
    · rw [List.getElem?_append_left (by rw [bitsD_length]; exact hi)]
      have := ih (X % 2 ^ 2 ^ d) i hi
      simp only [List.getD] at this
      rw [this, Nat.testBit_mod_two_pow]; simp [hi]
    · rw [List.getElem?_append_right (by rw [bitsD_length]; omega), bitsD_length]
      have := ih (X >>> 2 ^ d) (i - 2 ^ d) (by omega)
      simp only [List.getD] at this
      rw [this, Nat.testBit_shiftRight]; congr 1; omega

theorem T_bits {d X : Nat} (h : X < 2 ^ 2 ^ d) : T X = app (bitsD d X) blank := by
  have h1 := eq_app (c := T X) (w := bitsD d X) (fun i hi => (bitsD_getD d X i (by rwa [bitsD_length] at hi)).symm)
  refine h1.trans (congrArg _ ?_)
  funext n
  show X.testBit _ = false
  rw [bitsD_length]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))

theorem app_blank (n : Nat) : app (List.replicate n false) blank = blank := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, app_cons, ih, cons_false_blank]

/-- Run until the head is back on a new leftmost cell, in state A. -/
def lap : Nat → FCfg St → Option (FCfg St)
  | 0, _ => none
  | n + 1, c =>
    match fstep c with
    | none => none
    | some c' => if c'.l.isEmpty && c'.st == .A then some c' else lap n c'

theorem lap_sound : ∀ (n : Nat) (c c' : FCfg St), lap n c = some c' →
    c'.l = [] ∧ c'.st = .A ∧ ∃ m, steps m c.toCfg = some c'.toCfg := by
  intro n
  induction n with
  | zero => intro c c' h; exact absurd h (by simp [lap])
  | succ n ih =>
    intro c c' h
    unfold lap at h
    cases e : fstep c with
    | none => rw [e] at h; exact absurd h (by simp)
    | some d =>
      rw [e] at h
      have h1 : steps 1 c.toCfg = some d.toCfg := by
        refine (FCfg.steps_eq trans 1 c).trans ?_
        simp only [TM.fsteps]
        rw [show TM.fstep trans c = some d from e]; rfl
      simp only at h
      split at h
      · rename_i hc
        obtain rfl := Option.some.inj h
        simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
        exact ⟨hc.1, hc.2, 1, h1⟩
      · obtain ⟨i1, i2, m, i3⟩ := ih d c' h
        exact ⟨i1, i2, 1 + m, steps_seq trans h1 i3⟩

/-- Neighbours joined, `w` bits each (result reversed). -/
def join1 (w : Nat) : List Nat → List Nat → List Nat
  | a :: b :: l, acc => join1 w l ((a + b <<< w) :: acc)
  | [a], acc => a :: acc
  | [], acc => acc

def join : Nat → Nat → List Nat → Nat
  | n + 1, w, a :: b :: l => join n (2 * w) (join1 w (a :: b :: l) []).reverse
  | _, _, a :: _ => a
  | _, _, [] => 0

/-- A round trip run on lists.  The new number is read back and compared, so nothing about `join` needs proof. -/
def slow (X : Nat) : Option Nat :=
  let d := Nat.log2 (Nat.log2 X + 1) + 1
  match lap (100 * 2 ^ d) ⟨[], bitsD d X, .A⟩ with
  | none => none
  | some c =>
    let Y := join 64 1 (c.r.map (fun b => if b then 1 else 0))
    if X < 2 ^ 2 ^ d ∧ Y < 2 ^ 2 ^ (d + 1) ∧
        (bitsD (d + 1) Y == c.r ++ List.replicate (2 ^ (d + 1) - c.r.length) false) = true then some Y else none

theorem slow_sound {X Y : Nat} (h : slow X = some Y) : ∃ m, steps m (C X) = some (C Y) := by
  unfold slow at h
  simp only at h
  generalize Nat.log2 _ + 1 = d at h
  cases e : lap (100 * 2 ^ d) ⟨[], bitsD d X, .A⟩ with
  | none => rw [e] at h; exact absurd h (by simp)
  | some c =>
    rw [e] at h
    simp only at h
    generalize join _ _ _ = Z at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      obtain ⟨h1, h2, h3⟩ := hc
      obtain ⟨l1, l2, m, l3⟩ := lap_sound _ _ _ e
      refine ⟨m, ?_⟩
      have a1 : C X = FCfg.toCfg ⟨[], bitsD d X, .A⟩ := by
        show (⟨blank, T X, .A⟩ : Config) = ⟨blank, app (bitsD d X) blank, .A⟩
        rw [T_bits h1]
      have a2 : C Z = c.toCfg := by
        show (⟨blank, T Z, .A⟩ : Config) = ⟨app c.l blank, app c.r blank, c.st⟩
        rw [T_bits h2, eq_of_beq h3, ← app_app, app_blank, l1, l2]; rfl
      rw [a1, a2]; exact l3
    · exact absurd h (by simp)

/-! ## Many round trips -/

/-- `L` round trips from the number `X`, adding the step bounds of the fast ones to `a`. -/
def go : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, X, a => some (X, a)
  | L + 1, X, a =>
    match fast X with
    | some (Y, n) => go L Y (a + n)
    | none =>
      match slow X with
      | some Y => go L Y a
      | none => none

theorem go_sound : ∀ (L X a Y b : Nat), go L X a = some (Y, b) →
    ∃ m, b ≤ a + m ∧ steps m (C X) = some (C Y) := by
  intro L
  induction L with
  | zero =>
    intro X a Y b h
    simp only [go, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, by omega, rfl⟩
  | succ L ih =>
    intro X a Y b h
    unfold go at h
    cases e : fast X with
    | some p =>
      obtain ⟨Z, n⟩ := p
      rw [e] at h
      obtain ⟨m1, k1, r1⟩ := fast_sound e
      obtain ⟨m2, k2, r2⟩ := ih Z (a + n) Y b h
      exact ⟨m1 + m2, by omega, steps_seq trans r1 r2⟩
    | none =>
      rw [e] at h
      simp only at h
      cases e2 : slow X with
      | none => rw [e2] at h; exact absurd h (by simp)
      | some Z =>
        rw [e2] at h
        obtain ⟨m1, r1⟩ := slow_sound e2
        obtain ⟨m2, k2, r2⟩ := ih Z a Y b h
        exact ⟨m1 + m2, by omega, steps_seq trans r1 r2⟩

/-- Do `L` round trips from blank tape add up to at least `N` steps? -/
def enough (L N : Nat) : Bool :=
  match go L 0 0 with
  | some (_, b) => decide (N ≤ b)
  | none => false

/-- **If they do, the machine runs `N` steps from blank tape without a halt.** -/
theorem far {L N : Nat} (h : enough L N = true) : ∃ c, steps N init = some c := by
  unfold enough at h
  cases e : go L 0 0 with
  | none => rw [e] at h; exact absurd h (by simp)
  | some p =>
    obtain ⟨Y, b⟩ := p
    rw [e] at h
    obtain ⟨m, k, r⟩ := go_sound L 0 0 Y b e
    have hN : N ≤ b := of_decide_eq_true h
    have hi : init = C 0 := by
      show (⟨blank, blank, .A⟩ : Config) = ⟨blank, T 0, .A⟩
      congr 1; funext i; simp [T, blank]
    rw [hi]
    exact steps_le trans (b := m - N) (by rw [show N + (m - N) = m by omega]; exact r)

end H696
