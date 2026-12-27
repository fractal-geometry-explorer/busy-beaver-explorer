import Digits

/-!
# 1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA: the digit map backwards, and words that repeat for ever

`next` looks for the last digit 0.  `prev` looks for the last odd digit and undoes the excursion: `prev_next` holds for
every word with a digit 0, so no two such words have the same next word (`next_inj`).

A row of 2s at the right end only gets longer (`next_tail`).  So a word can come back to itself up to more 2s, and then the
machine never halts: `loops` is an excursion count of 12 for every word `... 1 0 1 0 3`, whatever stands left of it, and
`never_halts` draws the conclusion.
-/

namespace H157503

open TM

/-! ## Backwards -/

/-- Undoes `G`: `j` is `none` when no zeros are pending, else the number of zeros read since the last open digit. -/
def un (y : List Nat) (z : Option Nat) : List Nat → Option (List Nat × List Nat)
  | [] => none
  | 0 :: r => match z with
    | none => none
    | some j => un y (some (j + 1)) r
  | (d + 1) :: r =>
    let y' := List.replicate (d / 2) 1 ++ (match z with | none => y | some j => (j + 2) :: y)
    if d % 2 = 0 then some (y', r) else un y' (some 0) r

/-- The word one excursion earlier. -/
def prev (w : Nat × List Nat) : Option (Nat × List Nat) :=
  match un [] none w.2 with
  | none => none
  | some (y, r) => match r with
    | 0 :: p :: s => some (w.1, y.reverse ++ 0 :: (p + 1) :: s)
    | (p + 1) :: s => some (w.1, y.reverse ++ 0 :: 0 :: p :: s)
    | [0] => some (w.1 + 2, y.reverse ++ [0])
    | [] => match w.1 with
      | 0 => none
      | 1 => some (2, y.reverse ++ [0])
      | 2 => some (1, y.reverse ++ [0])
      | a + 3 => some (a + 1, y.reverse ++ [0, 0])

theorem ones_shift (k : Nat) (y : List Nat) : List.replicate (k + 1) 1 ++ y = List.replicate k 1 ++ 1 :: y := by
  induction k with
  | zero => rfl
  | succ k ih => show 1 :: (List.replicate (k + 1) 1 ++ y) = 1 :: (List.replicate k 1 ++ 1 :: y); rw [ih]

theorem un_add_two (c : Nat) (y r : List Nat) :
    un y none ((c + 3) :: r) = un (1 :: y) none ((c + 1) :: r) := by
  simp only [un, show (c + 2) / 2 = c / 2 + 1 by omega, show (c + 2) % 2 = c % 2 by omega, ones_shift]

theorem un_zeros (b j c : Nat) (y r : List Nat) :
    un y (some j) (List.replicate b 0 ++ (c + 1) :: r) = un ((j + b + 2) :: y) none ((c + 1) :: r) := by
  induction b generalizing j with
  | zero => rfl
  | succ b ih =>
    show un y (some (j + 1)) (List.replicate b 0 ++ (c + 1) :: r) = _
    rw [ih, show j + 1 + b + 2 = j + (b + 1) + 2 by omega]

theorem un_G (y : List Nat) (h : NZ y) (c : Nat) (r z : List Nat) :
    un z none (G (c + 1) r y) = un (y ++ z) none ((c + 1) :: r) := by
  induction y generalizing c r with
  | nil => rfl
  | cons b y ih =>
    match b, h with
    | 0, h => exact absurd rfl (h 0 (List.mem_cons_self ..))
    | 1, h =>
      show un z none (G (c + 2 + 1) r y) = _
      rw [ih h.tail, un_add_two]; rfl
    | b + 2, h =>
      show un z none (G (1 + 1) (List.replicate b 0 ++ (c + 1) :: r) y) = _
      rw [ih h.tail]
      show un (y ++ z) (some 0) (List.replicate b 0 ++ (c + 1) :: r) = _
      rw [un_zeros, Nat.zero_add]; rfl

theorem un_G_one (y : List Nat) (h : NZ y) (r : List Nat) : un [] none (G 1 r y) = some (y, r) := by
  rw [un_G y h 0 r [], List.append_nil]; rfl

theorem prev_turn (a : Nat) (ha : a ≠ 0) (y : List Nat) (h : NZ y) (r : List Nat) (w : Nat × List Nat)
    (e : turn a y r = some w) : prev w = some (a, y.reverse ++ 0 :: r) := by
  match r, e with
  | (p + 1) :: r, e => cases e; simp only [prev, un_G_one y h]
  | 0 :: b :: r, e => cases e; simp only [prev, un_G_one y h]
  | [0], e =>
    cases e
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp only [prev, un_G_one y h]
  | [], e =>
    match a, e with
    | 1, e => cases e; simp only [prev, un_G_one y h]
    | 2, e => cases e; simp only [prev, un_G_one y h]
    | a + 3, e => cases e; simp only [prev, un_G_one y h]

theorem prev_pas (a : Nat) (ha : a ≠ 0) (r y : List Nat) (h : NZ y) (h0 : 0 ∈ r) (w : Nat × List Nat)
    (e : pas a y r = some w) : prev w = some (a, y.reverse ++ r) := by
  induction r generalizing y with
  | nil => cases h0
  | cons b r ih =>
    match b, e, h0 with
    | 0, e, _ => exact prev_turn a ha y h r w e
    | b + 1, e, h0 =>
      have h1 : NZ ((b + 1) :: y) := by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact h x hx
      have h2 : 0 ∈ r := by
        rcases List.mem_cons.1 h0 with h | h
        · omega
        · exact h
      have := ih ((b + 1) :: y) h1 h2 e
      rw [List.reverse_cons, List.append_assoc] at this
      exact this

/-- `prev` undoes `next` on every word with a digit 0. -/
theorem prev_next (w v : Nat × List Nat) (ha : w.1 ≠ 0) (h0 : 0 ∈ w.2) (e : next w = some v) : prev v = some w :=
  prev_pas w.1 ha w.2 [] (fun _ h => absurd h (by simp)) h0 v e

/-- Two words with a digit 0 and the same next word are equal. -/
theorem next_inj (w w' v : Nat × List Nat) (ha : w.1 ≠ 0) (ha' : w'.1 ≠ 0) (h0 : 0 ∈ w.2) (h0' : 0 ∈ w'.2)
    (e : next w = some v) (e' : next w' = some v) : w = w' :=
  Option.some.inj ((prev_next w v ha h0 e).symm.trans (prev_next w' v ha' h0' e'))

/-! ## The row of 2s at the right end -/

/-- `m` more digits 2 at the right end. -/
def pad (m : Nat) (w : Nat × List Nat) : Nat × List Nat := (w.1, List.replicate m 2 ++ w.2)

theorem twos_shift (m : Nat) (y : List Nat) : List.replicate (m + 1) 2 ++ y = List.replicate m 2 ++ 2 :: y := by
  induction m with
  | zero => rfl
  | succ m ih => show 2 :: (List.replicate (m + 1) 2 ++ y) = 2 :: (List.replicate m 2 ++ 2 :: y); rw [ih]

theorem G_twos (m c : Nat) (r : List Nat) : G c r (List.replicate m 2) = List.replicate m 2 ++ c :: r := by
  induction m generalizing c r with
  | zero => rfl
  | succ m ih => show G 2 (c :: r) (List.replicate m 2) = _; rw [ih, twos_shift]

theorem G_tail (m : Nat) (y : List Nat) (h : NZ y) (c : Nat) (r : List Nat) :
    G c r (y ++ List.replicate m 2) = List.replicate m 2 ++ G c r y := by
  induction y generalizing c r with
  | nil => exact G_twos m c r
  | cons b y ih =>
    match b, h with
    | 0, h => exact absurd rfl (h 0 (List.mem_cons_self ..))
    | 1, h => exact ih h.tail _ _
    | b + 2, h => exact ih h.tail _ _

theorem turn_tail (m a : Nat) (y : List Nat) (h : NZ y) (r : List Nat) (w : Nat × List Nat)
    (e : turn a y r = some w) : turn a (y ++ List.replicate m 2) r = some (pad m w) := by
  match r, e with
  | (p + 1) :: r, e => cases e; simp only [turn, pad, G_tail m y h]
  | 0 :: b :: r, e => cases e; simp only [turn, pad, G_tail m y h]
  | [0], e => cases e; simp only [turn, pad, G_tail m y h]
  | [], e =>
    match a, e with
    | 1, e => cases e; simp only [turn, pad, G_tail m y h]
    | 2, e => cases e; simp only [turn, pad, G_tail m y h]
    | a + 3, e => cases e; simp only [turn, pad, G_tail m y h]

theorem pas_tail (m a : Nat) (r y : List Nat) (h : NZ y) (h0 : 0 ∈ r) (w : Nat × List Nat) (e : pas a y r = some w) :
    pas a (y ++ List.replicate m 2) r = some (pad m w) := by
  induction r generalizing y with
  | nil => cases h0
  | cons b r ih =>
    match b, e, h0 with
    | 0, e, _ => exact turn_tail m a y h r w e
    | b + 1, e, h0 =>
      refine ih ((b + 1) :: y) ?_ ?_ e
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact h x hx
      · rcases List.mem_cons.1 h0 with h | h
        · omega
        · exact h

theorem pas_twos (m a : Nat) (y r : List Nat) :
    pas a y (List.replicate m 2 ++ r) = pas a (List.replicate m 2 ++ y) r := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih => show pas a (2 :: y) (List.replicate m 2 ++ r) = _; rw [ih, twos_shift]

/-- More 2s at the right end change nothing else. -/
theorem next_tail (m : Nat) (w v : Nat × List Nat) (h0 : 0 ∈ w.2) (e : next w = some v) :
    next (pad m w) = some (pad m v) := by
  have := pas_tail m w.1 w.2 [] (fun _ h => absurd h (by simp)) h0 v e
  show pas w.1 [] (List.replicate m 2 ++ w.2) = _
  rw [pas_twos, List.append_nil]; exact this

/-! ## Words that repeat -/

/-- `n` excursions, each from a word with a digit 0. -/
def iter0 : Nat → Nat × List Nat → Option (Nat × List Nat)
  | 0, w => some w
  | n + 1, w => if w.2.elem 0 then (next w).bind (iter0 n) else none

theorem iter0_iter (n m : Nat) (w v : Nat × List Nat) (e : iter0 n w = some v) :
    iter n (pad m w) = some (pad m v) := by
  induction n generalizing w with
  | zero => cases e; rfl
  | succ n ih =>
    rw [iter0] at e
    split at e
    · rename_i h
      obtain ⟨u, h1, h2⟩ := Option.bind_eq_some_iff.1 e
      show (next (pad m w)).bind (iter n) = _
      rw [next_tail m w u (by simpa using h) h1]
      exact ih u h2
    · cases e

theorem iter_add (n k : Nat) (w : Nat × List Nat) : iter (n + k) w = (iter n w).bind (iter k) := by
  induction n generalizing w with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add]
    show (next w).bind (iter (n + k)) = ((next w).bind (iter n)).bind (iter k)
    cases next w with
    | none => rfl
    | some v => exact ih v

/-- An excursion takes at least one step. -/
theorem next_steps (w w' : Nat × List Nat) (e : next w = some w') : ∃ n, steps (n + 1) (conf w) = some (conf w') := by
  obtain ⟨n, h⟩ := pas_run w.1 w.2 [] (fun _ h => absurd h (by simp)) w' e
  have h1 : steps 5 (conf w) = some (dcfg w.1 w.2 []) := rfl
  refine ⟨n + 4, ?_⟩
  rw [show n + 4 + 1 = 5 + n by omega]
  exact steps_seq H157503.trans h1 h

theorem iter_steps (n : Nat) (w v : Nat × List Nat) (e : iter n w = some v) :
    ∃ N, n ≤ N ∧ steps N (conf w) = some (conf v) := by
  induction n generalizing w with
  | zero => cases e; exact ⟨0, Nat.le_refl _, rfl⟩
  | succ n ih =>
    obtain ⟨u, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨k, hk⟩ := next_steps w u h1
    obtain ⟨N, hN, h3⟩ := ih u h2
    exact ⟨k + 1 + N, by omega, steps_seq H157503.trans hk h3⟩

/-- A word that comes back to itself, up to 2s at the right end, never halts. -/
theorem not_halts_of_loop (p k : Nat) (w : Nat × List Nat) (e : iter0 (p + 1) w = some (pad k w)) :
    ¬ TM.Halts H157503.trans (conf w) := by
  have pp : ∀ a b, pad a (pad b w) = pad (a + b) w := fun a b => by
    simp only [pad, ← List.append_assoc, List.replicate_append_replicate]
  have h : ∀ n, iter (n * (p + 1)) w = some (pad (n * k) w) := by
    intro n
    induction n with
    | zero => rw [Nat.zero_mul, Nat.zero_mul]; rfl
    | succ n ih =>
      rw [Nat.succ_mul, iter_add, ih]
      show iter (p + 1) (pad (n * k) w) = _
      rw [iter0_iter _ _ _ _ e, pp, Nat.succ_mul]
  refine not_halts_of_forall H157503.trans (fun n => ?_)
  obtain ⟨N, hN, h1⟩ := iter_steps _ _ _ (h n)
  have : n ≤ N := Nat.le_trans (Nat.le_mul_of_pos_right n (Nat.succ_pos p)) hN
  obtain ⟨d, rfl⟩ : ∃ d, N = n + d := ⟨N - n, by omega⟩
  exact steps_le H157503.trans h1

/-- The word `s 1 0 1 0 3` is back after 12 excursions, with four more 2s, for every `s`. -/
theorem loops (a : Nat) (s : List Nat) :
    iter0 12 (a, 3 :: 0 :: 1 :: 0 :: 1 :: s) = some (pad 4 (a, 3 :: 0 :: 1 :: 0 :: 1 :: s)) := rfl

/-- So the machine never halts from any of these tapes. -/
theorem never_halts (a : Nat) (s : List Nat) :
    ¬ TM.Halts H157503.trans (conf (a, 3 :: 0 :: 1 :: 0 :: 1 :: s)) :=
  not_halts_of_loop 11 4 _ (loops a s)

end H157503
