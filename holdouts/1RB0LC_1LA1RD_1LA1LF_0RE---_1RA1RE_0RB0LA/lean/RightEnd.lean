import Touching

/-!
# The right end

Behind the last token the tape is blank.  `E` is the last token with the blank tape: one visit turns it into `1 E`, so the
end makes one token `1` a visit as long as no wall comes (`ones`).

* `arrive_some`, `arrive_none`: a wall that comes to the end alone, in step or ahead.  It takes the last tokens and is gone
  after `k + 5` or `k + 4` visits; behind it stand `0 2 0 2 ... 0 0 0 1` and the end as before.
* `arrive`: the same with any word of tokens in front, if there is no bad meeting on the way.
* `later`: the visits go on after that, so the end can be the rest `X 0, X 1, ...` for the next wall in `walk_visits`.
* `visits`, `fronts`: tables of short endings with walls that touch or come close together, checked by computation.  With the
  rules for touching walls they give every right end in two runs (`py/right_end.py`).
-/

namespace H124153

open TM

/-! ## Given endings: the machine is run on the cells -/

/-- Run on given cells with a blank tape behind until the head leaves them on the left in state A. -/
def runEnd : Nat → List Bool → List Bool → St → Option (List Bool)
  | 0, _, _, _ => none
  | n + 1, l, r, q =>
    match trans q (r.headD false) with
    | none => none
    | some (w, .R, q) => runEnd n (w :: l) r.tail q
    | some (w, .L, q) =>
      match l with
      | c :: l => runEnd n l (c :: w :: r.tail) q
      | [] => match q with
        | .A => some (w :: r.tail)
        | _ => none

theorem app_headD (r : List Bool) : app r blank = cons (r.headD false) (app r.tail blank) := by
  cases r with
  | nil => exact (app_zeros [] 1).symm
  | cons a r => rfl

theorem runEnd_sound (n : Nat) : ∀ (l r : List Bool) (q : St) (R : List Bool), runEnd n l r q = some R →
    ∃ m, ∀ L, steps m ⟨app l L, app r blank, q⟩ = some (lcfg L (app R blank) .A) := by
  induction n with
  | zero => intro l r q R h; cases h
  | succ n ih =>
    intro l r q R h
    have one : ∀ {c c' : Config}, step c = some c' → steps 1 c = some c' := by
      intro c c' h; exact TM.steps_succ_of_step trans 0 h
    rw [app_headD r]
    unfold runEnd at h
    split at h
    · cases h
    · rename_i ht
      obtain ⟨m, h2⟩ := ih _ _ _ _ h
      refine ⟨1 + m, fun L => steps_seq trans (one ?_) (h2 L)⟩
      simp only [TM.step, cons_zero, ht]
      rfl
    · rename_i ht
      split at h
      · obtain ⟨m, h2⟩ := ih _ _ _ _ h
        refine ⟨1 + m, fun L => steps_seq trans (one ?_) (h2 L)⟩
        simp only [TM.step, app_cons, cons_zero, ht]
        rfl
      · split at h
        · cases h
          refine ⟨1, fun L => one ?_⟩
          simp only [TM.step, cons_zero, ht]
          rfl
        · cases h

/-- The binary digits of a number behind its leading 1. -/
def bits (n : Nat) : List Bool := digits 400 n []
where digits : Nat → Nat → List Bool → List Bool
  | 0, _, s => s
  | f + 1, n, s => if n ≤ 1 then s else digits f (n / 2) ((n % 2 == 1) :: s)

/-- The same cells, apart from blank cells at the end. -/
def same (S T : List Bool) : Bool :=
  S ++ List.replicate (T.length - S.length) false == T ++ List.replicate (S.length - T.length) false

theorem same_tape {S T : List Bool} (h : same S T = true) : app S blank = app T blank := by
  rw [← app_zeros S (T.length - S.length), ← app_zeros T (S.length - T.length), eq_of_beq h]

/-- One visit to the ending `S`. -/
def isVisit (S S' : List Bool) : Bool :=
  match runEnd 20000 [true, true, false] S .A with
  | some R => same ([false, true, false] ++ R) S'
  | none => false

/-- The ending `S` right behind a wall that is ahead. -/
def isFront (S S' : List Bool) : Bool :=
  match runEnd 20000 [true, false, true, false] S .A with
  | some R => same R ([true, false, true, false] ++ S')
  | none => false

theorem isVisit_sound {S S' : List Bool} (h : isVisit S S' = true) : Next (app S blank) (app S' blank) := by
  unfold isVisit at h
  split at h
  · rename_i R hr
    obtain ⟨m, h1⟩ := runEnd_sound _ _ _ _ _ hr
    exact ⟨app R blank, ⟨m, h1⟩, by rw [← same_tape h, app_app]⟩
  · cases h

theorem isFront_sound {S S' : List Bool} (h : isFront S S' = true) : Front (app S blank) (app S' blank) := by
  unfold isFront at h
  split at h
  · rename_i R hr
    obtain ⟨m, h1⟩ := runEnd_sound _ _ _ _ _ hr
    refine ⟨m, fun L => ?_⟩
    rw [h1 L, same_tape h, app_app]
  · cases h

/-! ## The end without a wall -/

/-- The last token, and blank tape. -/
def E : Tape := app (tT [0]) blank

/-- `k` tokens `1` and the end. -/
def ones (k : Nat) : Tape := app (tT (List.replicate k 1)) E

theorem next_end : Next E (app (tk 1) E) := by
  have h : Next (app (tT [0]) blank) (app (tT [1, 0]) blank) := isVisit_sound (by decide +kernel)
  exact h

theorem ones_succ (k : Nat) : ones (k + 1) = app (tk 1) (ones k) := by
  simp only [ones, List.replicate_succ, tT, app_app]

theorem next_ones (k : Nat) : Next (ones k) (ones (k + 1)) := by
  have h := next_tokens (List.replicate k 1) next_end
  have e : app (tT (List.replicate k 1)) (app (tk 1) E) = ones (k + 1) := by
    show _ = app (tT (List.replicate (k + 1) 1)) E
    rw [List.replicate_succ', tT_append, app_app]
    simp only [tT, List.append_nil]
  rwa [e] at h

/-! ## One wall comes to the end -/

theorem Nexts.trans {m n : Nat} {R S T : Tape} (h : Nexts m R S) (h' : Nexts n S T) : Nexts (m + n) R T := by
  induction h with
  | zero => rwa [Nat.zero_add]
  | succ p _ ih => rw [Nat.add_right_comm]; exact .succ p (ih h')

theorem Nexts.one {R S : Tape} (h : Next R S) : Nexts 1 R S := .succ h (.zero _)

/-- The last piece of the wall, `01011010`. -/
def rest3 : List Bool := wall ++ [true, false]

theorem front_end : Front E (app rest3 blank) := isFront_sound (S := tT [0]) (S' := rest3) (by decide +kernel)

/-- What is left of the wall becomes `0 0 0 1` in three visits. -/
theorem last_gone : Nexts 3 (app rest3 blank) (app (tT [0, 0, 0, 1]) E) := by
  let rest2 : List Bool := tT [0, 0] ++ [false, true]
  let rest1 : List Bool := tT [0, 0, 0] ++ pw 3 [false, true] ++ [false, false, true]
  have h3 : Next (app rest3 blank) (app rest2 blank) := isVisit_sound (by decide +kernel)
  have h2 : Next (app rest2 blank) (app rest1 blank) := isVisit_sound (by decide +kernel)
  have h1 : Next (app rest1 blank) (app (tT [0, 0, 0, 1, 0]) blank) := isVisit_sound (by decide +kernel)
  exact .succ h3 (.succ h2 (.one h1))

/-- What a wall leaves of `k` tokens `1` at the end. -/
def twos : Nat → List Nat
  | 0 => [0, 0, 0, 1]
  | k + 1 => 0 :: 2 :: twos k

theorem nexts_behind (js ks : List Nat) {n : Nat} {R : Tape} (h : Nexts n R (app (tT ks) E)) :
    Nexts n (app (tT js) R) (app (tT (js ++ ks)) E) := by
  rw [tT_append, ← app_app]; exact nexts_tokens js h

theorem meet_one (x y k : Nat) : Next (app (wall ++ tT [x, y]) (app (tk 1) (ones k)))
    (app (tT [x, y + 1]) (app (wall ++ tT [0]) (app (tk 1) (ones k)))) := by
  have h := meet_full x y 0 (next_ones k)
  rw [ones_succ, show tT [x, y, 0 + 1] = tT [x, y] ++ tk 1 by simp only [tT, List.append_assoc, List.append_nil], ← List.append_assoc,
    ← app_app] at h
  exact h

/-- A wall in step loses its first two tokens. -/
theorem wall_step (x y k : Nat) :
    Next (app (wall ++ tT [x, y]) (ones k)) (app (tT [x, y + 1]) (app (wall ++ tT [0]) (ones k))) := by
  cases k with
  | zero =>
    have h : Next (app (tk y) E) (app (tk y) (app (tk 1) E)) := by
      have := next_tokens [y] next_end
      rwa [show tT [y] = tk y from List.append_nil _] at this
    have h := trip_walls 0 x y h (.succ (front_take 0 0 E) (.zero _))
    simp only [tT, List.append_nil, ← app_app] at h ⊢
    exact h
  | succ k => exact ones_succ k ▸ meet_one x y k

theorem wall_ones (k : Nat) : Nexts (k + 4) (app (wall ++ tT [0]) (ones k)) (app (tT (twos (k + 1))) E) := by
  induction k with
  | zero =>
    have h := trip_walls 0 0 1 next_end (.succ front_end (.zero _))
    have h : Next (app (wall ++ tT [0]) E) (app (tT [0, 2]) (app rest3 blank)) := by
      simp only [tT, List.append_nil, ← app_app] at h ⊢
      exact h
    exact .succ h (nexts_behind [0, 2] _ last_gone)
  | succ k ih =>
    refine .succ ?_ (nexts_behind [0, 2] _ ih)
    have h := wall_step 0 1 k
    rwa [show tT [0, 1] = tT [0] ++ tk 1 by simp only [tT, List.append_nil], ← List.append_assoc, ← app_app, ← ones_succ] at h

/-- **A wall in step comes to the end.** -/
theorem arrive_some (x y k : Nat) :
    Nexts (k + 5) (app (wall ++ tT [x, y]) (ones k)) (app (tT (x :: (y + 1) :: twos (k + 1))) E) :=
  .succ (wall_step x y k) (nexts_behind [x, y + 1] _ (wall_ones k))

/-- **A wall that is ahead comes to the end.** -/
theorem arrive_none (w k : Nat) : Nexts (k + 4) (ahead w (ones k)) (app (tT (0 :: w :: twos k)) E) := by
  cases k with
  | zero =>
    refine .succ ?_ (nexts_behind [0, w] _ last_gone)
    cases w with
    | zero => exact isVisit_sound (S := [false, true, false, false] ++ tT [0]) (S' := tT [0, 0] ++ rest3) (by decide +kernel)
    | succ w => exact trip_ahead w front_end
  | succ k =>
    have h := catch_up w 0 (ones k)
    rw [List.append_assoc, ← app_app] at h
    exact .succ h (nexts_behind [0, w] _ (wall_ones k))

/-- The two tokens on which the wall stands when it comes to the tokens `1` at the end. -/
def closing (e : Nat) : Option Nat → List Nat
  | some x => [x, e + 1]
  | none => [0, e]

/-- **A wall comes to the end through any word** without a bad meeting: `n` pairs of tokens, the token `e`, then `b` tokens `1`
and the end.  All that it leaves is known, and after `2 n + b + 5` visits there is no wall any more. -/
theorem arrive (e b : Nat) (s : Option Nat) (ps : List (Nat × Nat)) (h : Good s ps) :
    Nexts (ps.length + (b + ps.length + 5)) (front e (ones (b + lead s)) s ps)
      (app (tT (left s ps ++ (closing e (final s ps) ++ twos (b + ps.length + 1)))) E) := by
  refine (walk_visits e ones next_ones ps s b h).trans (nexts_behind _ _ ?_)
  cases final s ps with
  | some x => exact arrive_some x e (b + ps.length)
  | none => exact arrive_none e (b + ps.length + 1)

/-- **The visits go on after that**: the end with a wall in it starts a sequence as `walk_visits` asks for, so the next wall
can come. -/
theorem later {n : Nat} {R S : Tape} (h : Nexts n R S) : ∀ Y : Nat → Tape, Y 0 = S → (∀ i, Next (Y i) (Y (i + 1))) →
    ∃ X : Nat → Tape, X 0 = R ∧ (∀ i, Next (X i) (X (i + 1))) ∧ ∀ i, X (n + i) = Y i := by
  induction h with
  | zero R => intro Y h0 hY; exact ⟨Y, h0, hY, fun i => by rw [Nat.zero_add]⟩
  | succ p _ ih =>
    rename_i R _ _ _
    intro Y h0 hY
    obtain ⟨X, hX0, hX, hXY⟩ := ih Y h0 hY
    refine ⟨fun i => match i with | 0 => R | i + 1 => X i, rfl, ?_, fun i => ?_⟩
    · intro i
      cases i with
      | zero => show Next R (X 0); rw [hX0]; exact p
      | succ i => exact hX i
    · rw [Nat.add_right_comm]; exact hXY i

/-- **A second wall behind the first**: `R` is the end with the first wall in it, which is gone after `n` visits and leaves `js`.
If the second wall has at least `n` pairs of tokens in front of `R`, it comes to `js` and the tokens `1` made since. -/
theorem second (e x : Nat) (qs : List (Nat × Nat)) (h : Good (some x) qs) {n : Nat} {R : Tape} {js : List Nat}
    (hR : Nexts n R (app (tT js) E)) (hn : n ≤ qs.length) :
    Nexts qs.length (front e R (some x) qs) (app (tT (left (some x) qs))
      (front e (app (tT js) (ones (qs.length - n + lead (final (some x) qs)))) (final (some x) qs) [])) := by
  obtain ⟨X, h0, hX, hY⟩ := later hR (fun i => app (tT js) (ones i)) rfl (fun i => next_tokens js (next_ones i))
  have := walk_visits e X hX qs (some x) 0 h
  rw [show (0 : Nat) + lead (some x) = 0 from rfl, h0] at this
  rwa [show 0 + qs.length + lead (final (some x) qs) = n + (qs.length - n + lead (final (some x) qs)) by omega, hY] at this

/-! ## Endings with walls that touch or stand close together -/

/-- One visit to an ending: the cells before and after, as binary digits behind a leading 1. -/
def visits : List (Nat × Nat) := [
  (0b101, 0b101010010101001),
  (0b10101, 0b1010101010100101),
  (0b101001, 0b10101001010101001),
  (0b101011, 0b101010010100101),
  (0b1010001, 0b101010101010101010101001001001),
  (0b1010101, 0b10101010101001),
  (0b10101101, 0b1010100101001),
  (0b101000101, 0b101010010100101101),
  (0b101001001, 0b101010010101001001001),
  (0b101011011, 0b101010010100101),
  (0b1010001011, 0b1010101010100101101),
  (0b1010101001, 0b1010101010100101),
  (0b1010110001, 0b1010100101001011),
  (0b10100010101, 0b1010100101001011),
  (0b10100101001, 0b10101001010101001001001),
  (0b101000101001, 0b101010101010010110101001),
  (0b101000101101, 0b10101010101001011),
  (0b101001001001, 0b10101001010100100101001),
  (0b101010100101, 0b101010101010010101),
  (0b101010101001, 0b10101010101001010101001),
  (0b101011001001, 0b10101001010101010101001001001),
  (0b1010001000101, 0b1010101010100101101101),
  (0b1010001001001, 0b101010101010101010100100101001001001),
  (0b1010110101001, 0b1010100101001001001),
  (0b10100010001001, 0b1010100101001011010101001),
  (0b10100010101001, 0b10101001010010110001),
  (0b10100010110001, 0b10101010101001011011),
  (0b10100100101001, 0b10101001010100100010101001),
  (0b101001001001001, 0b101010010101001001001001001),
  (0b101001010100101, 0b101010010101010100101101),
  (0b101011010101001, 0b101010010100100101001),
  (0b1010001011000101, 0b1010101010100101101101),
  (0b1010100010101001, 0b1010101010100100101001),
  (0b1010101001001001, 0b1010101010100101001001),
  (0b1010110001001001, 0b1010100101001011001001),
  (0b10100100010101001, 0b10101001010101001001001),
  (0b10100101001001001, 0b10101001010101001001001001001),
  (0b10101100010101001, 0b10101001010010110101001),
  (0b101000101001001001, 0b101010101010010110101001001001),
  (0b101001010100101101, 0b10101001010101010010001),
  (0b101010100100101001, 0b101010101010010100101001),
  (0b101010101001001001, 0b10101010101001010100100101001),
  (0b101010110010100101, 0b101010101010010110100101),
  (0b101011000100101001, 0b101010010100101100101001),
  (0b101011001001001001, 0b10101001010101010100100101001001001),
  (0b101011001010010001, 0b10101001010101010101010101010101001001001001001),
  (0b1010001001010100101, 0b1010101010101010100100010101),
  (0b1010010101001011011, 0b1010100101010101001000101),
  (0b1010110101001001001, 0b1010100101001001001001001),
  (0b10100010101001001001, 0b10101001010010110001001001),
  (0b10100010110010100101, 0b101010101010101010101010010001011),
  (0b10100100100100101001, 0b10101001010100100100100010101001),
  (0b101000101100010101001, 0b101010101010010110110101001),
  (0b101010100100010101001, 0b101010101010010100010101001),
  (0b101011000100010101001, 0b101010010100101100010101001),
  (0b1010001010101001001001, 0b1010100101001011001001001001),
  (0b1010010101001010101001, 0b1010100101010101001011001001),
  (0b1010010101001011001001, 0b101010010101010100100101010101001001001),
  (0b1010100010110010100101, 0b1010101010100100110010100101),
  (0b1010101001001001001001, 0b1010101010100101001001001001),
  (0b10100010110101001001001, 0b10101010101001011001001001001),
  (0b10100101010101001001001, 0b10101001010101010101001001001001001),
  (0b10101100010101001001001, 0b10101001010010110101001001001),
  (0b10101100010101010100101, 0b10101001010010110101010100101),
  (0b101001010101010100101101, 0b10101001010101010101010010001),
  (0b101010100100100100101001, 0b101010101010010100100100101001),
  (0b101010101001001001001001, 0b10101010101001010100100100100101001),
  (0b101010101010101001001001, 0b10101010101010101001010100100101001),
  (0b101011001010101001001001, 0b10101010101001010101010100100101001001001),
  (0b101011001010101010010001, 0b10101010101001010101010101010101010101001001001001001),
  (0b101011001011001010010001, 0b10101001010101010101010101010101010101001001001001001001001),
  (0b1010001010100100010101001, 0b1010100101001011000100010101001),
  (0b1010010101010010110101001, 0b1010100101010101010010001001001),
  (0b1010010101010101001001001, 0b1010100101010101010101001001001001001),
  (0b10101010101010010001001001, 0b10101010101010101001010001001001),
  (0b101010100100100100010101001, 0b101010101010010100100100010101001),
  (0b1010010101001010100100101001, 0b1010100101010101001011000100101001),
  (0b10101101010101010010110101001, 0b10101001010010010101010010110101001),
  (0b101000101011001010101010010001, 0b101010010100101101001010101010010001),
  (0b101010100100100100100100101001, 0b101010101010010100100100100100101001),
  (0b101010101010100100101001001001, 0b101010101010101010010100101001001001),
  (0b101010101010101001001001001001, 0b10101010101010101001010100100100100101001),
  (0b101010101010101010101001001001, 0b10101010101010101010101001010100100101001),
  (0b101011001010101010101001001001, 0b10101010101010101001010101010100100101001001001),
  (0b10101100010100100010101010100101, 0b10101001010010110100100010101010100101),
  (0b10101100101010101010010110100101, 0b10101010101010101001010010110110100101),
  (0b1010010101010101001010100100101001, 0b1010100101010101010101001011000100101001),
  (0b10100010110001011001010101010010001, 0b10101010101001011011011001010101010010001),
  (0b101010101010101010100100101001001001, 0b101010101010101010101010010100101001001001),
  (0b101010101010101010100100010110010100101, 0b101010101010101010101010010100010110010100101),
  (0b1010010101010101010101001010100100101001, 0b1010100101010101010101010101001011000100101001),
  (0b101010101010101010101010101001001001001001, 0b10101010101010101010101010101001010100100100100101001),
  (0b101011000101001010101010101010010100101001, 0b101010010100101101001010101010101010010100101001),
  (0b10101010010101010101010100100010110010100101, 0b10101010101001010101010101010100100010110010100101),
  (0b101000101100101100010001010101010010110101001, 0b101010101010101010010001011011010101010010110101001),
  (0b1010010101010101001010101010101010101001001001, 0b1010100101010101010101001011001010101010101001001001),
  (0b10100010001000101001011001011001010010100101001, 0b10101010101001011011010010101010101010100100010110010100101),
  (0b1010110001010010100101001010101010010101010100101, 0b1010100101001011010010100101001010101010010101010100101),
  (0b101010101010101010101010101010101001001001001001001001, 0b10101010101010101010101010101010101001010100100100100100100101001),
  (0b101011000101001010010110010101010100100010110010100101, 0b101010010100101101001010010110010101010100100010110010100101),
  (0b1010110001010010100101010101010101001010101010010110100101001, 0b1010100101001011010010100101010101010101001010101010010110100101001),
  (0b10100010100100010100101010101010101001010101010010110100101001, 0b10101010101010101010101010101001000101100101100010001010101010010110101001),
  (0b10100010001000101001011001011001010010001011001010010101010100101, 0b101010101010010110110100101010101010101010101010101010101001011010010110010100101),
  (0b101010100101010101010101010101010101010101001011010010110010100101, 0b101010101010010101010101010101010101010101010101001011010010110010100101),
  (0b101011000101010101010101010101010101010101001011010010110010100101, 0b101010010100101101010101010101010101010101010101001011010010110010100101),
  (0b1010001010100101010101010101010101010101010101001011010010110010100101, 0b1010100101001011000101010101010101010101010101010101001011010010110010100101),
  (0b10100010110010110001011001010010100101010101010101001010101010010110100101001, 0b10101010101010101001000101101001010010100101010101010101001010101010010110100101001),
  (0b10100010110010100100010100101010101001010101010010101010100101001010101010101010010001010010100101101, 0b1010101010101010101010101010100100010110010110001011001010010100101010101010101001010101010010110100101001),
  (0b1010001000100010100100010101010100101010101001010101010010101010100101010101001010101010010101010100101, 0b1010101010100101101101001010010110010100101010101001010101010010101010100101010101001010101010010101010100101),
  (0b101000100010001010010110010110010100101100101001010101010010101010100101010101001010101010010101010100101, 0b10101010101001011011010010101010101010100101100101100101001011001010010101010100101010101001010101010010101010100101),
  (0b1010110001010101010010101010100101010101001010010101010101010100100010100101001011001010010101010100101010101001010101010010101010100101, 0b1010100101001011010101010010101010100101010101001010010101010101010100100010100101001011001010010101010100101010101001010101010010101010100101),
  (0b1010001000100010100101100101100101001011001010010101010100101010101001010101010010101010100101010101001010101010010101010100101010101001010101010010101010100101, 0b101010101010010110110100101010101010101001011001011001010010110010100101010101001010101010010101010100101010101001010101010010101010100101010101001010101010010101010100101)]

/-- The same for an ending right behind a wall that is ahead (`Front`). -/
def fronts : List (Nat × Nat) := [
  (0b101, 0b101001001),
  (0b10101, 0b10101101),
  (0b101011, 0b101000101),
  (0b1010001, 0b1010110101001),
  (0b10101101, 0b1010001),
  (0b101000101, 0b101000101101),
  (0b101011011, 0b101000101),
  (0b1001001001, 0b110101010101001001001),
  (0b1010101001, 0b1010110001),
  (0b1010110001, 0b1010001011),
  (0b10100101001, 0b10100101001001001),
  (0b101010100101, 0b101011000101),
  (0b101010101001, 0b101011001001),
  (0b1010110101001, 0b1010001001001),
  (0b10100001001001, 0b1010010101010101001001001),
  (0b101010100100101001, 0b101011000100101001),
  (0b101010100100010101001, 0b101011000100010101001),
  (0b101011000100010101001, 0b101000101100010101001),
  (0b1010100010110010100101, 0b1010110110110010100101),
  (0b101010101010101001001001, 0b101011001010101001001001),
  (0b101010101010101010101001001001, 0b101011001010101010101001001001)]

theorem visits_agree : visits.all (fun p => isVisit (bits p.1) (bits p.2)) = true := by decide +kernel

theorem fronts_agree : fronts.all (fun p => isFront (bits p.1) (bits p.2)) = true := by decide +kernel

theorem visit_row {a b : Nat} (h : (a, b) ∈ visits) : Next (app (bits a) blank) (app (bits b) blank) :=
  isVisit_sound (List.all_eq_true.mp visits_agree _ h)

theorem front_row {a b : Nat} (h : (a, b) ∈ fronts) : Front (app (bits a) blank) (app (bits b) blank) :=
  isFront_sound (List.all_eq_true.mp fronts_agree _ h)

#print axioms arrive
#print axioms second
#print axioms visit_row
#print axioms front_row

end H124153
