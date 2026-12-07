import Rules

/-!
# 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB: the simple round trip, for every digit list

Each time D is at the left end, the tape is `0 1 1 0 1 1` followed by digits: a digit worth `k + 1` is the word
`dig k = 0 0 1 1 (0 1 1)^k`.  Between two resets, one round trip of the head inserts a digit 2 after the first digit and
takes 1 off the last digit:

    [1, b₁ + 2, …, bₙ + 2, c + 2]  →  [1, 2, b₁ + 2, …, bₙ + 2, c + 1]

in `12 (b₁ + … + bₙ + c) + 24 n + 53` steps (`round_trip`, `round_cost`).  With c = 0 the last digit becomes 1, which is
where a reset starts.  The proof composes the five cell rules of `Rules.lean` (proved there by symbolic traces) by
induction over the list: `sweep_right` (B crosses each digit to the right), `turn`, `sweep_left` (D crosses each digit
back), `finish`, and a tape identity (`back_to_digits`).  Everything is checked by Lean's kernel.
-/

namespace H140963

open TM

/-- A digit worth `k + 1`: `0 0 1 1 (0 1 1)^k`. -/
def dig (k : Nat) (t : Tape) : Tape :=
  cons false (cons false (cons true (cons true (rep k [false, true, true] t))))

/-- A list of digits in front of `t`; the entry `k` stands for the digit worth `k + 1`. -/
def digs : List Nat → Tape → Tape
  | [], t => t
  | k :: ks, t => dig k (digs ks t)

theorem digs_append : ∀ (xs ys : List Nat) (t : Tape), digs (xs ++ ys) t = digs xs (digs ys t)
  | [], _, _ => rfl
  | x :: xs, ys, t => by simp only [List.cons_append, digs, digs_append xs ys t]

/-- The tape when D is at the left end: the first digit `0 1 1` behind the head cell, then the digits `ks`. -/
def visit (ks : List Nat) : Config :=
  ⟨blank, cons false (cons true (cons true (cons false (cons true (cons true (digs ks blank)))))), .D⟩

/-- What the right sweep leaves of a digit worth `b + 2`, pushed on the left tape. -/
def eL (b : Nat) (L : Tape) : Tape :=
  rep b [true, false, true] (cons true (cons true (cons true (cons false (cons true (cons false (cons true L)))))))

def pushAll : List Nat → Tape → Tape
  | [], L => L
  | b :: bs, L => pushAll bs (eL b L)

/-- What the left sweep writes back for a digit worth `b + 2`. -/
def outL (b : Nat) (R : Tape) : Tape :=
  rep b [true, true, false] (cons true (cons true (cons false (cons true (cons true (cons false (cons false R)))))))

def outs : List Nat → Tape → Tape
  | [], R => R
  | b :: bs, R => outL b (outs bs R)

/-- The eight cells left of D during the left sweep. -/
def W (L : Tape) : Tape :=
  cons true (cons true (cons true (cons true (cons false (cons true (cons false (cons true L)))))))

/-- The left part after `start`. -/
def P : Tape := cons true (cons true (cons true (cons false (cons true (cons false blank)))))

def costR : List Nat → Nat
  | [] => 0
  | b :: bs => 5 * b + 15 + costR bs

def costL : List Nat → Nat
  | [] => 0
  | b :: bs => costL bs + (7 * b + 9)

theorem sweep_right : ∀ (bs : List Nat) (L R : Tape),
    steps (costR bs) ⟨L, cons true (digs (bs.map (· + 1)) R), .B⟩ = some ⟨pushAll bs L, cons true R, .B⟩
  | [], L, R => rfl
  | b :: bs, L, R => by
    have h1 := digitR b L (digs (bs.map (· + 1)) R)
    have h2 := sweep_right bs (eL b L) R
    exact steps_seq trans h1 h2

theorem sweep_left : ∀ (bs : List Nat) (L R : Tape),
    steps (costL bs) ⟨W (pushAll bs L), cons false R, .D⟩ = some ⟨W L, cons false (outs bs R), .D⟩
  | [], L, R => rfl
  | b :: bs, L, R => by
    have h1 := sweep_left bs (eL b L) R
    have h2 := digitL b L (outs bs R)
    exact steps_seq trans h1 h2

theorem rot (c : Nat) (t : Tape) :
    rep c [true, true, false] (cons true (cons true t)) = cons true (cons true (rep c [false, true, true] t)) :=
  (rep_rotate c [true, true] [false, true, true] [true, true, false] rfl t).symm

/-- The tape the left sweep leaves is the new digit list. -/
theorem back_to_digits (c : Nat) : ∀ bs : List Nat,
    cons false (cons false (outs bs (rep c [true, true, false] (cons true (cons true blank)))))
      = digs (bs.map (· + 1)) (dig c blank)
  | [] => by simp only [outs, List.map, digs, dig, rot]
  | b :: bs => by
    have ih := back_to_digits c bs
    simp only [outs, List.map, digs]
    rw [← ih]
    simp only [outL, dig]
    rw [rot, ← rep_app_comm]
    rfl

/-- The number of steps of one round trip. -/
def cost (bs : List Nat) (c : Nat) : Nat := 15 + (costR (bs ++ [c]) + (7 * c + 5 + (costL bs + 18)))

/-- **The simple round trip.**  `[1, b₁+2, …, bₙ+2, c+2] → [1, 2, b₁+2, …, bₙ+2, c+1]`. -/
theorem round_trip (bs : List Nat) (c : Nat) :
    steps (cost bs c) (visit ((bs ++ [c]).map (· + 1))) = some (visit (1 :: (bs.map (· + 1) ++ [c]))) := by
  have h0 := start (digs ((bs ++ [c]).map (· + 1)) blank)
  have h1 := sweep_right (bs ++ [c]) P blank
  have h2 := turn c (pushAll bs P)
  have e2 : pushAll (bs ++ [c]) P = eL c (pushAll bs P) := by
    clear h0 h1 h2
    suffices ∀ (bs : List Nat) (L : Tape), pushAll (bs ++ [c]) L = eL c (pushAll bs L) from this bs P
    intro bs; induction bs with
    | nil => intro L; rfl
    | cons b bs ih => intro L; exact ih (eL b L)
  rw [e2] at h1
  have h3 := sweep_left bs P (rep c [true, true, false] (cons true (cons true blank)))
  have h4 := finish (outs bs (rep c [true, true, false] (cons true (cons true blank))))
  have h := steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4)))
  refine Eq.trans ?_ (Eq.trans h ?_)
  · rfl
  · have e : cons false (cons false (outs bs (rep c [true, true, false] (cons true (cons true blank)))))
        = digs (bs.map (· + 1)) (digs [c] blank) := back_to_digits c bs
    simp only [visit, digs, dig]
    rw [digs_append, ← e]
    rfl

/-- The step count in closed form: `12 (Σ bᵢ + c) + 24 n + 53`. -/
theorem round_cost (bs : List Nat) (c : Nat) :
    cost bs c = 12 * (bs.sum + c) + 24 * bs.length + 53 := by
  have hR : ∀ bs : List Nat, costR (bs ++ [c]) = 5 * (bs.sum + c) + 15 * bs.length + 15 := by
    intro bs; induction bs with
    | nil => simp [costR]
    | cons b bs ih => simp only [List.cons_append, costR, ih, List.sum_cons, List.length_cons]; omega
  have hL : ∀ bs : List Nat, costL bs = 7 * bs.sum + 9 * bs.length := by
    intro bs; induction bs with
    | nil => simp [costL]
    | cons b bs ih => simp only [costL, ih, List.sum_cons, List.length_cons]; omega
  simp only [cost, hR, hL]; omega

end H140963
