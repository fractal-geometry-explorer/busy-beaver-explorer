import Stall

/-! # 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA: a fast simulator on digit lists, proved correct

`ev f n l t` puts up to `n` carries into the digits `l`, many at a time: the front digit passes on every fourth
carry, so the digits behind it are run for `n/4` carries first, and a stall is taken in one step (`stall_one`).
`lap` goes from one overflow to the next and `laps` repeats it, counting carries.  `good_ev` proves `ev` right for
all digits; `runs_laps` turns the count into a number of steps without a halt. -/

namespace H153488

open TM Dig Top Res

set_option linter.unusedSimpArgs false

/-- `carry` with a bound on the depth. -/
def car : Nat → List Dig → Top → Res
  | 0, _, _ => stuck
  | f + 1, l, t => match l with
    | [] => carryTop t
    | w0 c :: l => ok (w1 c :: l) t false
    | w1 (c + 1) :: l => ok (w2 c :: l) t true
    | w2 c :: l => ok (w3 c :: l) t false
    | w3 c :: l => pass3 c (car f l t)
    | U c :: l => ok (T c :: l) t false
    | T c :: l => passT c (car f l t)
    | S _ :: _ => stuck
    | [w1 0] => match t with
      | s => ov 0 [] (t0 0)
      | t0 n => ok [] (t0 (n + 2)) true
      | t1 n => carryTop (t3 n)
      | t2 n => ok [w0 1] (t1 n) true
      | t3 n => pass3 0 (carryTop (t1 n))
      | _ => stuck
    | w1 0 :: w0 c :: l => ok (w0 (c + 1) :: l) t true
    | w1 0 :: w1 c :: l => pass3 c (car f l t)
    | w1 0 :: w2 c :: l => ok (w0 1 :: w1 c :: l) t true
    | w1 0 :: w3 c :: l => pass3 0 (car f (w1 c :: l) t)
    | w1 0 :: T c :: l => ok (w0 0 :: S c :: l) t true
    | w1 0 :: S c :: l => passS c (car f l t)
    | w1 0 :: U _ :: _ => stuck

/-- Whether the next carry takes words from the right. -/
def sgn : List Dig → Top → Bool
  | [], t1 _ | [], t3 _ => true
  | [], _ => false
  | w1 _ :: _, _ | w3 _ :: _, _ => true
  | _, _ => false

def isU : List Dig → Bool
  | U _ :: _ => true
  | _ => false

/-- How many of `q` carries take words, when the first one does (`s`) or does not. -/
def cnt (s : Bool) (q : Nat) : Nat := if s then (q + 1) / 2 else q / 2

/-- How many carries it takes until `ρ` of them have taken words. -/
def till (s : Bool) (ρ : Nat) : Nat := if s then 2 * ρ - 1 else 2 * ρ

/-- Phase and life of a digit W0 to W3. -/
def ph : Dig → Option (Nat × Nat)
  | w0 c => some (0, c)
  | w1 c => some (1, c)
  | w2 c => some (2, c + 1)
  | w3 c => some (3, c + 1)
  | _ => none

/-- Carries done, whether the next one is known not to be an ordinary one, and the digits. -/
abbrev Out := Nat × Bool × List Dig × Top

def add (k : Nat) (o : Out) : Out := (k + o.1, o.2)

/-- One plain carry. -/
def one (l : List Dig) (t : Top) : Option (List Dig × Top) :=
  match car (l.length + 1) l t with
  | ok l' t' d => if d == sgn l t then some (l', t') else none
  | _ => none

/-- One plain carry, and on with `g`. -/
def plain (g : Nat → List Dig → Top → Out) (n : Nat) (l : List Dig) (t : Top) : Out :=
  match one l t with
  | some x => if isU l || sgn x.1 x.2 == sgn l t then (1, false, x) else add 1 (g (n - 1) x.1 x.2)
  | none => (0, true, l, t)

/-- Many carries into a digit in phase `p` with life `ρ`, in front of `r`.  The digits `r` get what comes through, up to the carry
that uses up the life. -/
def jump (g : Nat → List Dig → Top → Out) (n p ρ : Nat) (r : List Dig) (t : Top) : Out :=
  let q := (p + n) / 4
  if q = 0 then (n, false, D (p + n) ρ :: r, t) else
  let i := sgn r t
  let e := g (min q (till i ρ)) r t
  let k := e.1
  let a := ρ - cnt i k
  if e.2.1 && !(a == 0) then
    -- the digits behind are at an overflow: go on to W3
    let m := min n (4 * k + 3 - p)
    (m, m == 4 * k + 3 - p, D ((p + m) % 4) a :: e.2.2.1, e.2.2.2)
  else if k = 0 then (0, true, D p ρ :: r, t) else
  if k = q && !(a == 0) then (n, false, D ((p + n) % 4) a :: e.2.2.1, e.2.2.2) else
  add (4 * k - p) (g (n - (4 * k - p)) (w0 a :: e.2.2.1) e.2.2.2)

def evStep (g : Nat → List Dig → Top → Out) (n : Nat) (l : List Dig) (t : Top) : Out :=
  if n = 0 then (0, false, l, t) else
  match l with
  | w0 1 :: w1 (c + 1) :: r =>
    -- a stall: one pair of words every six carries
    let j := min (c + 1) (n / 6)
    if j = 0 then plain g n l t else add (6 * j) (g (n - 6 * j) (w0 1 :: w1 (c + 1 - j) :: r) t)
  | [] => plain g n l t
  | [_] => plain g n l t
  | d :: r => match ph d with
    | none => plain g n l t
    | some x => if x.2 = 0 then plain g n l t else jump g n x.1 x.2 r t

/-- Up to `n` carries into the digits `l`; `f` bounds the depth. -/
def ev : Nat → Nat → List Dig → Top → Out
  | 0, _, l, t => (0, false, l, t)
  | f + 1, n, l, t => evStep (ev f) n l t

/-- From one overflow to the next: carries, new list. -/
def lap (f z : Nat) (l : List Dig) (t : Top) : Option (Nat × Nat × List Dig × Top) :=
  let b := 4 ^ (l.length + 8)
  let e := ev f b l t
  let l' := e.2.2.1
  let z' := z + (e.1 - cnt (sgn l t) e.1)
  match car (l'.length + 1) l' e.2.2.2 with
  | ov p m x => if z' = 0 then none else some (e.1 + 1, 0, w3 (z' - 1) :: U p :: m, x)
  | _ => none

def laps (f : Nat) : Nat → Nat → Nat × List Dig × Top → Nat × Nat × Nat × List Dig × Top
  | 0, a, x => (0, a, x)
  | n + 1, a, (z, l, t) => match lap f z l t with
    | some (k, y) => let r := laps f n (a + k) y; (r.1 + 1, r.2)
    | none => (0, a, z, l, t)

/-! ## The simulator is right -/

theorem car_eq (f : Nat) (l : List Dig) (t : Top) : car f l t = stuck ∨ car f l t = carry l t := by
  induction f generalizing l t with
  | zero => exact Or.inl rfl
  | succ f ih =>
    match l with
    | [] => right; rw [carry]; rfl
    | w0 c :: l => right; rw [carry]; rfl
    | w1 (c + 1) :: l => right; rw [carry]; rfl
    | w2 c :: l => right; rw [carry]; rfl
    | U c :: l => right; rw [carry]; rfl
    | S c :: l => exact Or.inl rfl
    | w3 c :: l =>
      rw [carry]; show pass3 c (car f l t) = _ ∨ pass3 c (car f l t) = _
      rcases ih l t with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr rfl
    | T c :: l =>
      rw [carry]; show passT c (car f l t) = _ ∨ passT c (car f l t) = _
      rcases ih l t with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr rfl
    | [w1 0] =>
      match t with
      | s | t0 n | t1 n | t2 n | t3 n => right; rw [carry]; rfl
      | v | u => exact Or.inl rfl
    | w1 0 :: w0 c :: l => right; rw [carry]; rfl
    | w1 0 :: w2 c :: l => right; rw [carry]; rfl
    | w1 0 :: T c :: l => right; rw [carry]; rfl
    | w1 0 :: U c :: l => exact Or.inl rfl
    | w1 0 :: w1 c :: l =>
      rw [carry]; show pass3 c (car f l t) = _ ∨ pass3 c (car f l t) = _
      rcases ih l t with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr rfl
    | w1 0 :: w3 c :: l =>
      rw [carry]; show pass3 0 (car f (w1 c :: l) t) = _ ∨ pass3 0 (car f (w1 c :: l) t) = _
      rcases ih (w1 c :: l) t with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr rfl
    | w1 0 :: S c :: l =>
      rw [carry]; show passS c (car f l t) = _ ∨ passS c (car f l t) = _
      rcases ih l t with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- `n` carries, of which every second one takes words from the right; `b` tells whether the first does. -/
def Alt : Bool → Nat → List Dig × Top → List Dig × Top → Prop
  | _, 0, a, z => a = z
  | b, n + 1, a, z => ∃ w : List Dig × Top, carry a.1 a.2 = ok w.1 w.2 b ∧ Alt (!b) n w z

/-- Whether carry `i` does. -/
def turn (b : Bool) (i : Nat) : Bool := if i % 2 = 0 then b else !b

theorem turn_succ (b : Bool) (i : Nat) : turn (!b) i = turn b (i + 1) := by
  unfold turn
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), Bool.not_not]

theorem Alt.trans {b : Bool} {n m : Nat} {a z w : List Dig × Top} (h : Alt b n a z) (g : Alt (turn b n) m z w) : Alt b (n + m) a w := by
  induction n generalizing b a with
  | zero => cases h; rw [Nat.zero_add]; exact g
  | succ n ih =>
    obtain ⟨x, h1, h2⟩ := h
    rw [show n + 1 + m = n + m + 1 by omega]
    exact ⟨x, h1, ih h2 (by rw [turn_succ]; exact g)⟩

theorem Alt.of {b : Bool} {n : Nat} {x : Nat → List Dig × Top}
    (h : ∀ i, i < n → carry (x i).1 (x i).2 = ok (x (i + 1)).1 (x (i + 1)).2 (turn b i)) : Alt b n (x 0) (x n) := by
  induction n generalizing b x with
  | zero => exact Eq.refl _
  | succ n ih =>
    exact ⟨x 1, h 0 (by omega), ih (x := fun i => x (i + 1)) fun i hi => by rw [turn_succ]; exact h (i + 1) (by omega)⟩

theorem Alt.fn {b : Bool} {n : Nat} {a z : List Dig × Top} (h : Alt b n a z) :
    ∃ x : Nat → List Dig × Top, x 0 = a ∧ x n = z ∧ ∀ i, i < n → carry (x i).1 (x i).2 = ok (x (i + 1)).1 (x (i + 1)).2 (turn b i) := by
  induction n generalizing b a with
  | zero => cases h; exact ⟨fun _ => _, rfl, rfl, nofun⟩
  | succ n ih =>
    obtain ⟨w, h1, h2⟩ := h
    obtain ⟨x, h0, hn, hx⟩ := ih h2
    refine ⟨fun i => match i with | 0 => a | i + 1 => x i, rfl, hn, fun i hi => ?_⟩
    match i with
    | 0 => show carry a.1 a.2 = ok (x 0).1 (x 0).2 _; rw [h0]; exact h1
    | i + 1 => show carry (x i).1 (x i).2 = ok (x (i + 1)).1 (x (i + 1)).2 _; rw [← turn_succ]; exact hx i (by omega)

theorem cnt_succ (b : Bool) (i : Nat) : cnt b (i + 1) = cnt b i + (if turn b i then 1 else 0) := by
  cases b <;> rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [cnt, turn, h] <;> omega

theorem cnt_till {b : Bool} {i ρ : Nat} (h : i ≤ till b ρ) (h1 : 1 ≤ ρ) : cnt b i ≤ ρ ∧ (i < till b ρ → cnt b i < ρ) := by
  unfold cnt; unfold till at h ⊢
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;> omega

/-- **Many carries at once into a digit W0 to W3.** -/
theorem front_alt {p ρ k n : Nat} {b : Bool} {a z : List Dig × Top} (h : Alt b k a z) (hp : p < 4) (hk : (p + n) / 4 = k) (h1 : 1 ≤ ρ)
    (ht : k ≤ till b ρ) (he : ρ ≠ cnt b k ∨ (p + n) % 4 = 0) :
    Alt (p % 2 == 1) n (D p ρ :: a.1, a.2) (D ((p + n) % 4) (ρ - cnt b k) :: z.1, z.2) := by
  obtain ⟨x, rfl, rfl, hx⟩ := h.fn
  have g := Alt.of (b := p % 2 == 1) (n := n)
    (x := fun i => (D ((p + i) % 4) (ρ - cnt b ((p + i) / 4)) :: (x ((p + i) / 4)).1, (x ((p + i) / 4)).2)) (fun i hi => ?_)
  · rw [Nat.add_zero, Nat.mod_eq_of_lt hp, show p / 4 = 0 by omega, show cnt b 0 = 0 by cases b <;> rfl, Nat.sub_zero, hk] at g
    exact g
  · show carry (D ((p + i) % 4) (ρ - cnt b ((p + i) / 4)) :: (x ((p + i) / 4)).1) (x ((p + i) / 4)).2 =
      ok (D ((p + (i + 1)) % 4) (ρ - cnt b ((p + (i + 1)) / 4)) :: (x ((p + (i + 1)) / 4)).1) (x ((p + (i + 1)) / 4)).2 _
    have par : turn (p % 2 == 1) i = ((p + i) % 2 == 1) := by
      unfold turn
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;> rcases Nat.mod_two_eq_zero_or_one p with g | g
      · rw [ite_eq_left h, g, show (p + i) % 2 = 0 by omega]
      · rw [ite_eq_left h, g, show (p + i) % 2 = 1 by omega]
      · rw [ite_eq_right (by omega), g, show (p + i) % 2 = 1 by omega]; rfl
      · rw [ite_eq_right (by omega), g, show (p + i) % 2 = 0 by omega]; rfl
    rw [par]
    generalize hP : p + i = P
    rw [show p + (i + 1) = P + 1 by omega]
    have hPk : P / 4 ≤ k := by omega
    have life : (P / 4 < k ∨ (P + 1) % 4 ≠ 0 ∧ P % 4 ≠ 0) → 1 ≤ ρ - cnt b (P / 4) := fun h => by
      by_cases e : P / 4 = k
      · have := (cnt_till ht h1).1; rw [e]; omega
      · have := (cnt_till (b := b) (i := P / 4) (by omega) h1).2 (by omega); omega
    have : P % 4 = 0 ∨ P % 4 = 1 ∨ P % 4 = 2 ∨ P % 4 = 3 := by omega
    rcases this with e | e | e | e
    · rw [e, show (P + 1) % 4 = 1 by omega, show (P + 1) / 4 = P / 4 by omega, show P % 2 = 0 by omega, D, D, carry]; rfl
    · obtain ⟨c, hc⟩ : ∃ c, ρ - cnt b (P / 4) = c + 1 := ⟨ρ - cnt b (P / 4) - 1, by have := life (Or.inr (by omega)); omega⟩
      rw [e, show (P + 1) % 4 = 2 by omega, show (P + 1) / 4 = P / 4 by omega, show P % 2 = 1 by omega, hc, D, D, carry]; rfl
    · rw [e, show (P + 1) % 4 = 3 by omega, show (P + 1) / 4 = P / 4 by omega, show P % 2 = 0 by omega]
      show carry (w2 _ :: _) _ = ok (w3 _ :: _) _ _
      rw [carry]; rfl
    · have q : P / 4 < k := by omega
      have L := life (Or.inl q)
      have c := cnt_succ b (P / 4)
      rw [e, show (P + 1) % 4 = 0 by omega, show (P + 1) / 4 = P / 4 + 1 by omega, show P % 2 = 1 by omega]
      show carry (w3 _ :: _) _ = ok (w0 _ :: _) _ _
      rw [carry, hx _ q, c]
      cases turn b (P / 4)
      · show ok (w0 (ρ - cnt b (P / 4) - 1 + 1) :: _) _ _ = ok (w0 (ρ - (cnt b (P / 4) + 0)) :: _) _ _
        rw [show ρ - cnt b (P / 4) - 1 + 1 = ρ - (cnt b (P / 4) + 0) by omega]; rfl
      · show ok (w0 (ρ - cnt b (P / 4) - 1) :: _) _ _ = ok (w0 (ρ - (cnt b (P / 4) + 1)) :: _) _ _
        rw [show ρ - cnt b (P / 4) - 1 = ρ - (cnt b (P / 4) + 1) by omega]; rfl

theorem one_ok {l : List Dig} {t : Top} {x : List Dig × Top} (h : one l t = some x) : carry l t = ok x.1 x.2 (sgn l t) := by
  unfold one at h
  split at h
  · rename_i a b d e
    split at h
    · rename_i hd
      cases h
      rcases car_eq (l.length + 1) l t with g | g
      · rw [g] at e; cases e
      · rw [← g, e, eq_of_beq hd]
    · cases h
  · cases h

/-- What is proved about `ev`. -/
def Good (g : Nat → List Dig → Top → Out) : Prop :=
  ∀ n l t, (g n l t).1 ≤ n ∧ Alt (sgn l t) (g n l t).1 (l, t) (g n l t).2.2

theorem Good.add {g : Nat → List Dig → Top → Out} (h : Good g) {n k : Nat} {l l' : List Dig} {t t' : Top} (hk : k ≤ n)
    (a : Alt (sgn l t) k (l, t) (l', t')) (e : sgn l' t' = turn (sgn l t) k) :
    (add k (g (n - k) l' t')).1 ≤ n ∧ Alt (sgn l t) (add k (g (n - k) l' t')).1 (l, t) (add k (g (n - k) l' t')).2.2 := by
  obtain ⟨h1, h2⟩ := h (n - k) l' t'
  rw [e] at h2
  exact ⟨by show k + _ ≤ n; omega, a.trans h2⟩

theorem good_plain {g : Nat → List Dig → Top → Out} (h : Good g) {n : Nat} (hn : n ≠ 0) (l : List Dig) (t : Top) :
    (plain g n l t).1 ≤ n ∧ Alt (sgn l t) (plain g n l t).1 (l, t) (plain g n l t).2.2 := by
  unfold plain
  split
  · rename_i x e
    have a : Alt (sgn l t) 1 (l, t) x := ⟨x, one_ok e, rfl⟩
    split
    · exact ⟨by omega, a⟩
    · rename_i c
      refine h.add (by omega) a ?_
      show sgn x.1 x.2 = !(sgn l t)
      cases h1 : sgn x.1 x.2 <;> cases h2 : sgn l t <;> simp [h1, h2] at c ⊢
  · exact ⟨Nat.zero_le _, rfl⟩

theorem ph_D {d : Dig} {x : Nat × Nat} (h : ph d = some x) : d = D x.1 x.2 ∧ x.1 < 4 := by
  cases d <;> cases h <;> exact ⟨rfl, by omega⟩

theorem sgn_D {p : Nat} (hp : p < 4) (ρ : Nat) (r : List Dig) (t : Top) : sgn (D p ρ :: r) t = (p % 2 == 1) := by
  match p, hp with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem good_jump {g : Nat → List Dig → Top → Out} (h : Good g) {n p ρ : Nat} (hp : p < 4) (h1 : ρ ≠ 0) (hn : n ≠ 0) (r : List Dig) (t : Top) :
    (jump g n p ρ r t).1 ≤ n ∧ Alt (sgn (D p ρ :: r) t) (jump g n p ρ r t).1 (D p ρ :: r, t) (jump g n p ρ r t).2.2 := by
  have S := sgn_D hp ρ r t
  unfold jump
  by_cases q0 : (p + n) / 4 = 0
  · simp only [q0, ite_true]
    refine ⟨Nat.le_refl _, ?_⟩
    have := front_alt (n := n) (k := 0) (b := false) (a := (r, t)) (z := (r, t)) rfl hp q0 (ρ := ρ) (by omega) (Nat.zero_le _)
      (Or.inl (by show ρ ≠ 0 / 2; omega))
    rw [S]; rw [Nat.mod_eq_of_lt (show p + n < 4 by omega)] at this; exact this
  · simp only [q0, ite_false]
    obtain ⟨e1, e2⟩ := h (min ((p + n) / 4) (till (sgn r t) ρ)) r t
    generalize g (min ((p + n) / 4) (till (sgn r t) ρ)) r t = e at e1 e2 ⊢
    generalize sgn r t = i at e1 e2 ⊢
    obtain ⟨k, st, l', t'⟩ := e
    simp only at e1 e2 ⊢
    have ht : k ≤ till i ρ := by omega
    have hq : k ≤ (p + n) / 4 := by omega
    have c := (cnt_till ht (by omega)).1
    split
    · rename_i b
      have b : ρ - cnt i k ≠ 0 := by
        intro z; rw [z] at b; simp at b
      refine ⟨Nat.min_le_left _ _, ?_⟩
      rw [S]
      exact front_alt e2 hp (by omega) (by omega) ht (Or.inl (by omega))
    · split
      · exact ⟨Nat.zero_le _, rfl⟩
      · rename_i k0
        split
        · rename_i b
          have b : k = (p + n) / 4 ∧ ρ - cnt i k ≠ 0 := by
            simpa using b
          refine ⟨Nat.le_refl _, ?_⟩
          rw [S]
          exact front_alt e2 hp b.1.symm (by omega) ht (Or.inl (by omega))
        · have a := front_alt (n := 4 * k - p) e2 hp (by omega) (ρ := ρ) (by omega) ht (Or.inr (by omega))
          rw [show (p + (4 * k - p)) % 4 = 0 by omega, ← S] at a
          refine h.add (by omega) a ?_
          rw [S]; show false = _
          unfold turn
          match p, hp with
          | 0, _ => rw [ite_eq_left (by omega)]; rfl
          | 1, _ => rw [ite_eq_right (by omega)]; rfl
          | 2, _ => rw [ite_eq_left (by omega)]; rfl
          | 3, _ => rw [ite_eq_right (by omega)]; rfl

theorem Go.alt {b n : Nat} {a z : List Dig × Top} (h : Go b n a z) (hb : 2 ≤ b) : Alt (b % 2 == 0) n a z := by
  induction n generalizing b a with
  | zero => exact h
  | succ n ih =>
    obtain ⟨w, h1, h2⟩ := h
    refine ⟨w, ?_, ?_⟩
    · rw [h1]; congr 1
      rcases Nat.mod_two_eq_zero_or_one b with e | e
      · rw [fl_even e hb, e]; rfl
      · rw [fl_odd e, e]; rfl
    · have := ih h2 (by omega)
      rcases Nat.mod_two_eq_zero_or_one b with e | e
      · rw [e]; rw [show (b + 1) % 2 = 1 by omega] at this; exact this
      · rw [e]; rw [show (b + 1) % 2 = 0 by omega] at this; exact this

/-- Part of a stall. -/
theorem stall_part (k e b : Nat) (l : List Dig) (t : Top) (h : b % 2 = 1) (h2 : 2 ≤ b) :
    Go b (6 * k) (w0 1 :: w1 (e + k) :: l, t) (w0 1 :: w1 e :: l, t) := by
  induction k generalizing b with
  | zero => exact Eq.refl _
  | succ k ih =>
    rw [show 6 * (k + 1) = 6 + 6 * k by omega]
    show Go b _ (w0 1 :: w1 (e + k + 1) :: l, t) _
    refine Go.trans (z := (w0 1 :: w1 (e + k) :: l, t)) ?_ (ih (b + 6) (by omega) (by omega))
    refine ⟨(w1 1 :: w1 (e + k + 1) :: l, t), ?_, (w2 0 :: w1 (e + k + 1) :: l, t), ?_, (w3 0 :: w1 (e + k + 1) :: l, t), ?_,
      (w0 0 :: w2 (e + k) :: l, t), ?_, (w1 0 :: w2 (e + k) :: l, t), ?_, (w0 1 :: w1 (e + k) :: l, t), ?_, Eq.refl _⟩
    all_goals first
      | (rw [fl_odd (by omega)]; simp [carry, pass3]; done)
      | (rw [fl_even (by omega) (by omega)]; simp [carry, pass3])

theorem good_step {g : Nat → List Dig → Top → Out} (h : Good g) : Good (evStep g) := by
  intro n l t
  unfold evStep
  by_cases n0 : n = 0
  · rw [ite_eq_left n0]; exact ⟨Nat.zero_le _, rfl⟩
  · rw [ite_eq_right n0]
    split
    · rename_i c r
      simp only
      split
      · exact good_plain h n0 _ _
      · generalize hj : min (c + 1) (n / 6) = j
        refine h.add (by omega) ?_ ?_
        · have a := (stall_part j (c + 1 - j) 3 r t (by omega) (by omega)).alt (by omega)
          rw [show c + 1 - j + j = c + 1 by omega] at a
          exact a
        · show false = turn false (6 * j)
          unfold turn; rw [ite_eq_left (by omega)]
    · exact good_plain h n0 _ _
    · exact good_plain h n0 _ _
    · rename_i d r _ _
      split
      · exact good_plain h n0 _ _
      · rename_i x e
        split
        · exact good_plain h n0 _ _
        · rename_i x0
          obtain ⟨e1, e2⟩ := ph_D e
          rw [e1]
          exact good_jump h e2 x0 n0 r t

theorem good_ev (f : Nat) : Good (ev f) := by
  induction f with
  | zero => exact fun n l t => ⟨Nat.zero_le _, rfl⟩
  | succ f ih => exact good_step ih

/-! ## From sample to sample -/

theorem cnt_not (b : Bool) (n : Nat) : cnt b (n + 1) = cnt (!b) n + (if b then 1 else 0) ∧ cnt b n ≤ n ∧ cnt (!b) n ≤ n := by
  cases b <;> simp only [cnt, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;> omega

theorem Alt.iter {b : Bool} {n z : Nat} {a w : List Dig × Top} (h : Alt b n a w) :
    iter n (z, a.1, a.2) = some (z + (n - cnt b n), w.1, w.2) := by
  induction n generalizing b z a with
  | zero => cases h; rw [Nat.zero_sub]; rfl
  | succ n ih =>
    obtain ⟨x, h1, h2⟩ := h
    have g := cnt_not b n
    cases b
    · have e : next z a.1 a.2 = some (z + 1, x.1, x.2) := by unfold next; rw [h1]; rfl
      show (next z a.1 a.2).bind (H153488.iter n) = _
      rw [e]; show H153488.iter n _ = _
      rw [ih h2]; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at g ⊢
      rw [show z + 1 + (n - cnt true n) = z + (n + 1 - cnt false (n + 1)) by omega]
    · have e : next z a.1 a.2 = some (z, x.1, x.2) := by unfold next; rw [h1]; rfl
      show (next z a.1 a.2).bind (H153488.iter n) = _
      rw [e]; show H153488.iter n _ = _
      rw [ih h2]; simp only [Bool.not_true, ite_true] at g ⊢
      rw [show n - cnt false n = n + 1 - cnt true (n + 1) by omega]

theorem lap_iter {f z : Nat} {l : List Dig} {t : Top} {k : Nat} {y : Nat × List Dig × Top} (h : lap f z l t = some (k, y)) :
    iter k (z, l, t) = some y := by
  unfold lap at h
  simp only at h
  obtain ⟨_, a⟩ := good_ev f (4 ^ (l.length + 8)) l t
  generalize ev f (4 ^ (l.length + 8)) l t = e at h a
  obtain ⟨m, st, l', t'⟩ := e
  simp only at h a
  have i := a.iter (z := z)
  split at h
  · rename_i p q x c
    split at h
    · cases h
    · rename_i z0
      cases h
      rw [iter_add i]
      have c' : carry l' t' = ov p q x := by
        rcases car_eq (l'.length + 1) l' t' with g | g
        · rw [g] at c; cases c
        · rw [← g, c]
      show (next _ l' t').bind (H153488.iter 0) = _
      unfold next; rw [c']; simp only [after, z0, ite_false]; rfl
  · cases h

theorem laps_iter (f n a : Nat) (x x0 : Nat × List Dig × Top) (h : iter a x0 = some x) :
    iter (laps f n a x).2.1 x0 = some (laps f n a x).2.2 := by
  induction n generalizing a x with
  | zero => exact h
  | succ n ih =>
    obtain ⟨z, l, t⟩ := x
    unfold laps
    split
    · rename_i k y e
      exact ih (a + k) y (by rw [iter_add h]; exact lap_iter e)
    · exact h

theorem iter_steps {n z : Nat} {l : List Dig} {t : Top} {y : Nat × List Dig × Top} (h : iter n (z, l, t) = some y) :
    ∃ m c, n ≤ m ∧ steps m (Sm z l t) = some c := by
  induction n generalizing z l t with
  | zero => exact ⟨0, _, Nat.le_refl _, rfl⟩
  | succ n ih =>
    rw [iter] at h
    cases e : next z l t with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e] at h
      obtain ⟨z', l', t'⟩ := w
      obtain ⟨m, c, hm, hc⟩ := ih h
      obtain ⟨j, g⟩ := next_moves e
      exact ⟨j + 1 + m, c, by omega, steps_seq H153488.trans g hc⟩

/-- **The machine makes at least as many steps from blank tape as `laps` counts carries.** -/
theorem runs_laps (f n N : Nat) (h : N ≤ (laps f n 0 start).2.1) : ∃ c, steps N init = some c := by
  obtain ⟨m, c, hm, hc⟩ := iter_steps (laps_iter f n 0 start start rfl)
  exact steps_le H153488.trans (b := 2162 + m - N) (by rw [show N + (2162 + m - N) = 2162 + m by omega]; exact steps_seq H153488.trans reaches_start hc)

/-- No halt in the first 10^28 steps from blank tape, evaluated by the kernel (500 overflows). -/
theorem no_halt_1e28 : ∃ c, steps (10 ^ 28) init = some c := runs_laps 3000 500 _ (by decide +kernel)

end H153488
