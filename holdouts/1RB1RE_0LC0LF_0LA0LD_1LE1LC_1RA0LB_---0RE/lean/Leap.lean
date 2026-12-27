import Lists

/-! # The rules on two lists with big numbers

`move` makes many rules of `Lists.lean` at once.  The first list is kept in runs of equal entries, the second in runs of entries `k` or of pairs
`0, k`.  Five kinds of moves are enough for the runs of both holdouts:

* `plain`: the first `k > 0` is used up at once, then the head goes left over a whole run of 1s in the list at once;
* `eat`: an even run eats `c` ones of the list with `c` pairs `0, 1`;
* `grow`: an odd run with nothing left of it grows by 6 for every pair `0, 1`;
* `levels`: `n` levels are pushed at the end `4, …, 4, 3` of the second list, and all but the first are taken back;
* `triple`: from the first list `4` and the second `k, 1, 0, 1, 0, 1, …` the number `k + 1` is multiplied by 3, `j` times at once.

`move_sound` proves each of them for all lists, with a lower bound for the steps of the machine. -/

namespace H40254

open TM

/-- `s` goes to `s'` by rules, in at least `n` steps of the machine. -/
def Reach (n : Nat) (s s' : Sk) : Prop := ∃ t, n ≤ t ∧ steps t s.cfg = some s'.cfg

theorem Reach.refl (s : Sk) : Reach 0 s s := ⟨0, Nat.le_refl 0, rfl⟩

theorem Reach.trans {a b : Nat} {s s' s'' : Sk} (h : Reach a s s') (h' : Reach b s' s'') : Reach (a + b) s s'' := by
  obtain ⟨t, h1, h2⟩ := h
  obtain ⟨u, h3, h4⟩ := h'
  exact ⟨t + u, by omega, steps_seq _ h2 h4⟩

theorem Reach.le {a b : Nat} {s s' : Sk} (h : Reach a s s') (hb : b ≤ a) : Reach b s s' := by
  obtain ⟨t, h1, h2⟩ := h
  exact ⟨t, by omega, h2⟩

theorem Reach.rule {s s' : Sk} (h : rule s = some s') : Reach (cost s) s s' := by
  obtain ⟨t, _, h1, h2⟩ := rule_some h
  exact ⟨t, h1, h2⟩

/-- One rule, then the rest. -/
theorem Reach.next {n : Nat} {s s' s'' : Sk} (h : H40254.rule s = some s') (h' : Reach n s' s'') : Reach (cost s + n) s s'' :=
  (Reach.rule h).trans h'

/-! ## Lists in runs -/

/-- `l` put `n` times in front of `X`. -/
def rp (n : Nat) (l X : List Nat) : List Nat :=
  match n with
  | 0 => X
  | n + 1 => l ++ rp n l X

theorem rp_comm (n : Nat) (l X : List Nat) : rp n l (l ++ X) = l ++ rp n l X := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rp, ih]

theorem rp_add (a b : Nat) (l X : List Nat) : rp (a + b) l X = rp a l (rp b l X) := by
  induction a with
  | zero => simp [rp]
  | succ a ih => rw [show a + 1 + b = (a + b) + 1 by omega]; simp only [rp, ih]

def un (k : Nat) (z : Bool) : List Nat := if z then [0, k] else [k]

/-- The first list. -/
def exS : List (Nat × Nat) → List Nat
  | [] => []
  | (x, n) :: S => rp n [x] (exS S)

/-- The second list. -/
def exV : List (Nat × Bool × Nat) → List Nat
  | [] => []
  | (k, z, n) :: V => rp n (un k z) (exV V)

def ps (x n : Nat) (S : List (Nat × Nat)) : List (Nat × Nat) :=
  match n with
  | 0 => S
  | n + 1 => match S with
    | (y, m) :: S' => if x = y then (x, n + 1 + m) :: S' else (x, n + 1) :: (y, m) :: S'
    | [] => [(x, n + 1)]

def pv (k : Nat) (z : Bool) (n : Nat) (V : List (Nat × Bool × Nat)) : List (Nat × Bool × Nat) :=
  match n with
  | 0 => V
  | n + 1 => match V with
    | (y, w, m) :: V' => if k = y ∧ z = w then (k, z, n + 1 + m) :: V' else (k, z, n + 1) :: (y, w, m) :: V'
    | [] => [(k, z, n + 1)]

@[simp] theorem ps_ex (x n : Nat) (S : List (Nat × Nat)) : exS (ps x n S) = rp n [x] (exS S) := by
  unfold ps
  split
  · rfl
  · split
    · split
      · next h => subst h; rw [exS, exS, rp_add]
      · rfl
    · rfl

@[simp] theorem pv_ex (k : Nat) (z : Bool) (n : Nat) (V : List (Nat × Bool × Nat)) : exV (pv k z n V) = rp n (un k z) (exV V) := by
  unfold pv
  split
  · rfl
  · split
    · split
      · next h => obtain ⟨rfl, rfl⟩ := h; rw [exV, exV, rp_add]
      · rfl
    · rfl

def popS : List (Nat × Nat) → Nat × List (Nat × Nat)
  | [] => (0, [])
  | (_, 0) :: S => popS S
  | (x, 1) :: S => (x, S)
  | (x, n + 2) :: S => (x, (x, n + 1) :: S)

theorem popS_hd (S : List (Nat × Nat)) : hd (exS S) = (popS S).1 := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    obtain ⟨x, n⟩ := p
    match n with
    | 0 => exact ih
    | 1 => rfl
    | n + 2 => rfl

theorem popS_tl (S : List (Nat × Nat)) : (exS S).tail = exS (popS S).2 := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    obtain ⟨x, n⟩ := p
    match n with
    | 0 => exact ih
    | 1 => rfl
    | n + 2 => rfl

/-! ## The rules once more, in the form used here -/

theorem r_B0 {S V : List Nat} : rule (.B S (0 :: V)) = some (.C S V) := rfl
theorem r_Bk {k m : Nat} {S V : List Nat} : rule (.B ((m + 1) :: S) ((k + 1) :: V)) = some (.B (2 :: m :: S) (k :: V)) := rfl

theorem r_even {r : Nat} {S V : List Nat} (h : r % 2 = 0) (m : Nat) : rule (.C (r :: (m + 1) :: S) V) = some (.B ((r + m + 3) :: S) V) := by
  simp [rule, hd, h]

theorem r_odd1 {r : Nat} {S V : List Nat} (h : r % 2 = 1) : rule (.C (r :: 1 :: S) V) = some (.C S (0 :: ((r + 1) / 2) :: V)) := by
  simp [rule, hd, h]

/-- The head uses up `k + 1` at once. -/
theorem use (k m : Nat) (S V : List Nat) : Reach 0 (.B ((m + 1) :: S) ((k + 1) :: V)) (.C (2 :: rp k [1] (m :: S)) V) := by
  induction k generalizing m S with
  | zero => exact ((Reach.rule r_Bk).trans (Reach.rule r_B0)).le (Nat.zero_le _)
  | succ k ih =>
    have h := ((Reach.rule (r_Bk (k := k + 1) (m := m) (S := S) (V := V))).trans (ih 1 (m :: S))).le (Nat.zero_le _)
    have e := rp_comm k [1] (m :: S)
    simp only [List.singleton_append] at e
    rw [e] at h
    exact h

/-! ## Eating and growing -/

theorem eat1 {r : Nat} (h : r % 2 = 0) (T V : List Nat) : Reach r (.B (r :: 1 :: T) (0 :: 1 :: V)) (.B ((r + 6) :: T) V) := by
  have h1 := Reach.next (r_B0 (S := r :: 1 :: T)) (Reach.next (r_even h 0) (Reach.next (r_Bk (k := 0) (m := r + 2) (V := V))
    (Reach.next r_B0 (Reach.next (r_even (r := 2) rfl (r + 1)) (Reach.refl _)))))
  rw [show 2 + (r + 1) + 3 = r + 6 by omega] at h1
  exact h1.le (by simp only [cost, hd, List.headD]; omega)

theorem eat {r : Nat} (h : r % 2 = 0) (c : Nat) (T V : List Nat) :
    Reach (c * r + 3 * (c * (c - 1))) (.B (r :: rp c [1] T) (rp c [0, 1] V)) (.B ((r + 6 * c) :: T) V) := by
  induction c generalizing r with
  | zero => exact (Reach.refl _).le (by simp)
  | succ c ih =>
    have h2 := (eat1 h (rp c [1] T) (rp c [0, 1] V)).trans (ih (r := r + 6) (by omega))
    rw [show r + 6 + 6 * c = r + 6 * (c + 1) by omega] at h2
    refine h2.le ?_
    cases c with
    | zero => simp
    | succ c =>
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul]
      omega

theorem grow1 {r : Nat} (h : r % 2 = 1) (V : List Nat) : Reach r (.B [r] (0 :: 1 :: V)) (.B [r + 6] V) := by
  have h1 := Reach.next (r_B0 (S := [r])) (Reach.next (show rule (.C [r] (1 :: V)) = some (.B [r + 3] (1 :: V)) by simp [rule, hd, h])
    (Reach.next (r_Bk (k := 0) (m := r + 2) (V := V)) (Reach.next r_B0 (Reach.next (r_even (r := 2) rfl (r + 1)) (Reach.refl _)))))
  rw [show 2 + (r + 1) + 3 = r + 6 by omega] at h1
  exact h1.le (by simp only [cost, hd, List.headD]; omega)

theorem grow {r : Nat} (h : r % 2 = 1) (c : Nat) (V : List Nat) :
    Reach (c * r + 3 * (c * (c - 1))) (.B [r] (rp c [0, 1] V)) (.B [r + 6 * c] V) := by
  induction c generalizing r with
  | zero => exact (Reach.refl _).le (by simp)
  | succ c ih =>
    have h2 := (grow1 h (rp c [0, 1] V)).trans (ih (r := r + 6) (by omega))
    rw [show r + 6 + 6 * c = r + 6 * (c + 1) by omega] at h2
    refine h2.le ?_
    cases c with
    | zero => simp
    | succ c =>
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul]
      omega

/-! ## The levels at the end of the second list -/

/-- One level is pushed. -/
theorem push4 (m : Nat) (T V : List Nat) : Reach 0 (.B ((m + 1) :: T) (4 :: V)) (.B (5 :: 1 :: 1 :: m :: T) V) :=
  ((use 3 m T V).trans (Reach.rule (r_even (r := 2) rfl 0))).le (Nat.zero_le _)

/-- `n` levels are pushed on a level. -/
theorem push4s (n : Nat) (T V : List Nat) : Reach 0 (.B (5 :: T) (rp n [4] V)) (.B (5 :: rp n [1, 1, 4] T) V) := by
  induction n generalizing T with
  | zero => exact Reach.refl _
  | succ n ih =>
    have h := ((push4 4 T (rp n [4] V)).trans (ih (1 :: 1 :: 4 :: T))).le (Nat.zero_le _)
    have e := rp_comm n [1, 1, 4] T
    simp only [List.cons_append, List.nil_append] at e
    rw [e] at h
    exact h

/-- One level is taken back. -/
theorem back4 (T V : List Nat) : Reach 0 (.B (7 :: 1 :: 4 :: 1 :: T) (0 :: V)) (.B (7 :: T) (0 :: 4 :: V)) :=
  (Reach.next r_B0 (Reach.next (r_odd1 (r := 7) rfl) (Reach.rule (r_even (r := 4) rfl 0)))).le (Nat.zero_le _)

theorem back4s (n : Nat) (T : List Nat) (V : List Nat) :
    Reach 0 (.B (7 :: rp n [1, 4, 1] T) (0 :: V)) (.B (7 :: T) (0 :: rp n [4] V)) := by
  induction n generalizing V with
  | zero => exact Reach.refl _
  | succ n ih =>
    have h := ((back4 (rp n [1, 4, 1] T) V).trans (ih (4 :: V))).le (Nat.zero_le _)
    have e := rp_comm n [4] V
    simp only [List.singleton_append] at e
    rw [e] at h
    exact h

theorem rot (n : Nat) (Y : List Nat) : rp n [1, 1, 4] (1 :: Y) = 1 :: rp n [1, 4, 1] Y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rp, ih, List.cons_append, List.nil_append]

theorem levels (n m : Nat) (T : List Nat) :
    Reach 0 (.B ((m + 1) :: T) (rp (n + 1) [4] [3])) (.B (7 :: 1 :: m :: T) (0 :: rp n [4] [3])) := by
  have h1 := (push4 m T (rp n [4] [3])).trans (push4s n (1 :: 1 :: m :: T) [3])
  rw [rot n (1 :: m :: T)] at h1
  have h2 := h1.trans ((use 2 4 (1 :: rp n [1, 4, 1] (1 :: m :: T)) []).trans (Reach.next (r_even (r := 2) rfl 0)
    (Reach.next (show rule (.B _ []) = some (.C _ []) from rfl) (Reach.next (r_odd1 (r := 5) rfl) (Reach.next (r_even (r := 4) rfl 0)
      (back4s n (1 :: m :: T) [3]))))))
  exact h2.le (Nat.zero_le _)

/-! ## Multiplying by 3 -/

theorem triple (q n : Nat) (V : List Nat) :
    Reach (3 * (q * q)) (.B [4] ((q + 2) :: 1 :: rp (q + 2 + n) [0, 1] V)) (.B [4] ((3 * q + 8) :: 1 :: rp n [0, 1] V)) := by
  rw [show q + 2 + n = q + (n + 1 + 1) by omega, rp_add]
  have h1 := (use (q + 1) 3 [] (1 :: rp q [0, 1] (rp (n + 1 + 1) [0, 1] V))).trans (Reach.next (r_even (r := 2) rfl 0)
    (Reach.next (r_Bk (k := 0) (m := 4)) (Reach.next r_B0 (Reach.next (r_even (r := 2) rfl 3)
      ((eat (r := 8) rfl q [3] (rp (n + 1 + 1) [0, 1] V)).trans (Reach.next r_B0 (Reach.next (r_even (r := 8 + 6 * q) (by omega) 2)
        (Reach.next (r_Bk (k := 0) (m := 8 + 6 * q + 4)) (Reach.next r_B0 (Reach.next (r_even (r := 2) rfl (8 + 6 * q + 3))
          (Reach.next r_B0 (Reach.next (show rule (.C [2 + (8 + 6 * q + 3) + 3] (1 :: rp n [0, 1] V)) =
              some (.B [1] (0 :: (3 * q + 8) :: 1 :: rp n [0, 1] V)) by
                simp [rule, hd, show (2 + (8 + 6 * q + 3) + 3) % 2 = 0 by omega, show (2 + (8 + 6 * q + 3) + 3) / 2 = 3 * q + 8 by omega])
            (Reach.next r_B0 (Reach.rule (show rule (.C [1] ((3 * q + 8) :: 1 :: rp n [0, 1] V)) = some (.B [4] _) from rfl)))))))))))))))
  refine h1.le ?_
  have : q * (q - 1) + q = q * q := by cases q with
    | zero => rfl
    | succ q => simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
  omega

/-- `k` after `j` times, and the pairs that this uses up. -/
def Kj (k : Nat) : Nat → Nat
  | 0 => k
  | j + 1 => Kj (3 * k + 2) j

def Sj (k : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => k + Sj (3 * k + 2) j

theorem Kj_eq (k j : Nat) : Kj k j + 1 = 3 ^ j * (k + 1) := by
  induction j generalizing k with
  | zero => simp [Kj]
  | succ j ih => rw [Kj, ih, Nat.pow_succ, Nat.mul_assoc]; congr 1

theorem Sj_eq (k j : Nat) : 2 * (Sj k j + j) + (k + 1) = 3 ^ j * (k + 1) := by
  induction j generalizing k with
  | zero => simp [Sj]
  | succ j ih =>
    have h := ih (3 * k + 2)
    rw [Nat.pow_succ, Nat.mul_assoc, show 3 * (k + 1) = 3 * k + 2 + 1 by omega, ← h, Sj]; omega

theorem triples (j k n : Nat) (hk : 2 ≤ k) (V : List Nat) :
    Reach (3 * (((Kj k (j + 1) - 8) / 3) * ((Kj k (j + 1) - 8) / 3))) (.B [4] (k :: 1 :: rp (Sj k (j + 1) + n) [0, 1] V))
      (.B [4] (Kj k (j + 1) :: 1 :: rp n [0, 1] V)) := by
  induction j generalizing k with
  | zero =>
    obtain ⟨q, rfl⟩ : ∃ q, k = q + 2 := ⟨k - 2, by omega⟩
    have h := triple q n V
    simp only [Kj, Sj, Nat.zero_add, Nat.add_zero]
    rw [show (3 * (q + 2) + 2 - 8) / 3 = q by omega, show 3 * (q + 2) + 2 = 3 * q + 8 by omega]
    exact h
  | succ j ih =>
    obtain ⟨q, rfl⟩ : ∃ q, k = q + 2 := ⟨k - 2, by omega⟩
    have h := triple q (Sj (3 * (q + 2) + 2) (j + 1) + n) V
    have h2 := ih (3 * (q + 2) + 2) (by omega)
    rw [show 3 * q + 8 = 3 * (q + 2) + 2 by omega] at h
    rw [show Kj (q + 2) (j + 1 + 1) = Kj (3 * (q + 2) + 2) (j + 1) from rfl,
      show Sj (q + 2) (j + 1 + 1) = q + 2 + Sj (3 * (q + 2) + 2) (j + 1) from rfl, Nat.add_assoc]
    exact (h.trans h2).le (by omega)

/-! ## A pass of the head over many runs -/

theorem ones2 {r : Nat} (h : r % 2 = 1) (i : Nat) (X V : List Nat) :
    Reach r (.C (r :: rp (2 * i + 1) [1] X) V) (.C X (rp i [0, 1] (0 :: ((r + 1) / 2) :: V))) := by
  have key : ∀ i V, Reach 0 (.C (rp (2 * i) [1] X) V) (.C X (rp i [0, 1] V)) := by
    intro i
    induction i with
    | zero => exact fun V => Reach.refl _
    | succ i ih =>
      intro V
      have h := ((Reach.rule (r_odd1 (r := 1) rfl (S := rp (2 * i) [1] X) (V := V))).trans (ih (0 :: 1 :: V))).le (Nat.zero_le _)
      have e := rp_comm i [0, 1] V
      simp only [List.cons_append, List.nil_append] at e
      rw [e] at h
      exact h
  exact ((Reach.rule (r_odd1 h)).trans (key i _)).le (by simp [cost, hd])

/-- The head goes left over the run `r` and on.  Answers the steps (at least) and the lists in state B. -/
def pass : Nat → Nat → List (Nat × Nat) → List (Nat × Bool × Nat) → Option (Nat × List (Nat × Nat) × List (Nat × Bool × Nat))
  | 0, _, _, _ => none
  | fuel + 1, r, S, V =>
    if r % 2 = 0 then
      match popS S with
      | (0, S1) => some (r, ps ((popS S1).1 + 1) 1 (popS S1).2, pv (r / 2) true 1 V)
      | (m + 1, S1) => some (r, ps (r + m + 3) 1 S1, V)
    else
      match S with
      | (1, a + 1) :: S1 =>
        let V1 := pv 1 true (a / 2) (pv ((r + 1) / 2) true 1 V)
        let q := if a % 2 = 0 then popS S1 else (1, S1)
        match pass fuel q.1 q.2 V1 with
        | some (n, y) => some (r + n, y)
        | none => none
      | _ =>
        match popS S with
        | (0, S1) => some (r, ps ((popS S1).1 + r + 3) 1 (popS S1).2, V)
        | (m + 3, S1) => some (r, ps 2 1 (ps m 1 S1), pv ((r + 1) / 2) false 1 V)
        | _ => none

/-- A list from its first entry and the rest. -/
theorem hd_tl {S : List Nat} : rule (.C S V) = rule (.C (hd S :: S.tail) V) := by cases S <;> rfl

theorem reach_hd {n : Nat} {S V : List Nat} {s : Sk} (h : Reach n (.C (hd S :: S.tail) V) s) : Reach n (.C S V) s := by
  obtain ⟨t, h1, h2⟩ := h
  refine ⟨t, h1, ?_⟩
  rw [← h2]
  show steps t (LC (lt S) _) = steps t (LC (rep (hd S) [true] (cons false (lt S.tail))) _)
  rw [← lt_eq]

theorem pass_sound (fuel r : Nat) (S : List (Nat × Nat)) (V : List (Nat × Bool × Nat)) {n : Nat} {S' : List (Nat × Nat)}
    {V' : List (Nat × Bool × Nat)} (h : pass fuel r S V = some (n, S', V')) :
    Reach n (.C (r :: exS S) (exV V)) (.B (exS S') (exV V')) := by
  induction fuel generalizing r S V n with
  | zero => cases h
  | succ fuel ih =>
    simp only [pass] at h
    split at h
    · next hr =>
      split at h
      · next S1 h1 =>
        cases h
        refine (Reach.rule (s' := _) ?_).le (Nat.le_refl _)
        have e1 := popS_hd S; have e2 := popS_tl S
        have e3 := popS_hd S1; have e4 := popS_tl S1
        rw [h1] at e1 e2
        simp only at e1 e2
        simp only [rule, List.tail_cons, e1, e2, e3, e4, show hd (r :: exS S) = r from rfl, hr, ite_true, ps_ex, pv_ex, rp, un,
          List.cons_append, List.nil_append]
      · next m S1 h1 =>
        cases h
        refine (Reach.rule (s' := _) ?_).le (Nat.le_refl _)
        have e1 := popS_hd S; have e2 := popS_tl S
        rw [h1] at e1 e2
        simp only at e1 e2
        simp only [rule, List.tail_cons, e1, e2, show hd (r :: exS S) = r from rfl, hr, ite_true, ps_ex, rp,
          List.cons_append, List.nil_append]
    · next hr =>
      have hr1 : r % 2 = 1 := by omega
      split at h
      · next a S1 =>
        split at h
        · next n1 y hy =>
          cases h
          have h1 := ih _ _ _ hy
          simp only [pv_ex, rp, un, List.cons_append, List.nil_append, ite_true] at h1
          have h2 := ones2 hr1 (a / 2) (if a % 2 = 0 then exS S1 else 1 :: exS S1) (exV V)
          refine Reach.trans (s' := .C (if a % 2 = 0 then exS S1 else 1 :: exS S1) (rp (a / 2) [0, 1] (0 :: ((r + 1) / 2) :: exV V))) ?_ ?_
          · have e : rp (2 * (a / 2) + 1) [1] (if a % 2 = 0 then exS S1 else 1 :: exS S1) = exS ((1, a + 1) :: S1) := by
              by_cases ha : a % 2 = 0
              · simp only [ha, ite_true, exS]; rw [show 2 * (a / 2) + 1 = a + 1 by omega]
              · simp only [ha, ite_false, exS]
                rw [show a + 1 = 2 * (a / 2) + 1 + 1 by omega]
                have := rp_comm (2 * (a / 2) + 1) [1] (exS S1)
                simp only [List.cons_append, List.nil_append] at this
                rw [this]; rfl
            rw [← e]; exact h2
          · by_cases ha : a % 2 = 0
            · simp only [ha, ite_true] at h1 ⊢
              rw [← popS_hd, ← popS_tl] at h1
              exact reach_hd h1
            · simp only [ha, ite_false] at h1 ⊢
              exact h1
        · cases h
      · split at h
        · next S1 h1 =>
          cases h
          refine (Reach.rule (s' := _) ?_).le (Nat.le_refl _)
          have e1 := popS_hd S; have e2 := popS_tl S
          have e3 := popS_hd S1; have e4 := popS_tl S1
          rw [h1] at e1 e2
          simp only at e1 e2
          simp only [rule, List.tail_cons, e1, e2, e3, e4, show hd (r :: exS S) = r from rfl, hr, ite_false, ps_ex, rp,
            List.cons_append, List.nil_append]
        · next m S1 h1 =>
          cases h
          refine (Reach.rule (s' := _) ?_).le (Nat.le_refl _)
          have e1 := popS_hd S; have e2 := popS_tl S
          rw [h1] at e1 e2
          simp only at e1 e2
          simp [rule, e1, e2, show hd (r :: exS S) = r from rfl, hr, ps_ex, pv_ex, rp, un]
        · cases h

/-! ## The program -/

abbrev Two := List (Nat × Nat) × List (Nat × Bool × Nat)

def Two.sk (x : Two) : Sk := .B (exS x.1) (exV x.2)

def cutS (x n : Nat) (S : List (Nat × Nat)) : List (Nat × Nat) := if n = 0 then S else (x, n) :: S
def cutV (k : Nat) (z : Bool) (n : Nat) (V : List (Nat × Bool × Nat)) : List (Nat × Bool × Nat) := if n = 0 then V else (k, z, n) :: V

theorem cutS_ex (x n : Nat) (S : List (Nat × Nat)) : exS (cutS x n S) = rp n [x] (exS S) := by
  unfold cutS; split
  · next h => subst h; rfl
  · rfl

theorem cutV_ex (k : Nat) (z : Bool) (n : Nat) (V : List (Nat × Bool × Nat)) : exV (cutV k z n V) = rp n (un k z) (exV V) := by
  unfold cutV; split
  · next h => subst h; rfl
  · rfl

/-- The first entry of the second list is used, then the head passes. -/
def plain (x : Two) : Option (Nat × Two) :=
  let go := fun S V => pass (x.1.length + 5) (popS S).1 (popS S).2 V
  match x.2 with
  | [] => go x.1 []
  | (k, true, n + 1) :: V => go x.1 (pv k false 1 (cutV k true n V))
  | (0, false, n + 1) :: V => go x.1 (cutV 0 false n V)
  | (k + 1, false, n + 1) :: V => match popS x.1 with
    | (m + 1, S) => go (ps 2 1 (ps 1 k (ps m 1 S))) (cutV (k + 1) false n V)
    | _ => none
  | _ => none

theorem go_sound {fuel n : Nat} {S : List (Nat × Nat)} {V : List (Nat × Bool × Nat)} {y : Two}
    (h : pass fuel (popS S).1 (popS S).2 V = some (n, y)) : Reach n (.C (exS S) (exV V)) y.sk := by
  have h1 := pass_sound _ _ _ _ h
  rw [← popS_hd, ← popS_tl] at h1
  exact reach_hd h1

theorem Reach.zero_add {n : Nat} {a b c : Sk} (h : Reach 0 a b) (h' : Reach n b c) : Reach n a c := (h.trans h').le (by omega)

theorem plain_sound {x y : Two} {n : Nat} (h : plain x = some (n, y)) : Reach n x.sk y.sk := by
  obtain ⟨S, V⟩ := x
  simp only [plain] at h
  split at h
  · exact ((Reach.rule (show rule (.B (exS S) []) = some (.C (exS S) []) from rfl)).le (Nat.zero_le _)).zero_add (go_sound h)
  · next k n V =>
    have h1 := go_sound h
    simp only [pv_ex, cutV_ex, rp, un, List.cons_append, List.nil_append] at h1
    exact ((Reach.rule r_B0).le (Nat.zero_le _)).zero_add h1
  · next n V =>
    have h1 := go_sound h
    simp only [cutV_ex] at h1
    exact ((Reach.rule r_B0).le (Nat.zero_le _)).zero_add h1
  · next k n V =>
    split at h
    · next m S1 hm =>
      have h1 := go_sound h
      simp only [cutV_ex, ps_ex, rp, List.cons_append, List.nil_append] at h1
      have e1 := popS_hd S; have e2 := popS_tl S
      rw [hm] at e1 e2
      simp only at e1 e2
      have e : exS S = (m + 1) :: exS S1 := by
        revert e1 e2; cases exS S with
        | nil => intro h; cases h
        | cons a l => intro h1 h2; rw [← show a = m + 1 from h1, ← h2]; rfl
      show Reach _ (.B (exS S) _) _
      rw [e]
      exact (use k m (exS S1) _).zero_add h1
    · cases h
  · cases h

/-- How often to multiply by 3 at once: as often as the pairs allow (`triples` is used only if they do). -/
def jump (k n : Nat) : Nat → Nat → Nat
  | 0, j => j
  | fuel + 1, j => if (3 ^ (j + 1) * (k + 1) - (k + 1)) / 2 ≤ n + (j + 1) then jump k n fuel (j + 1) else j

/-- Many rules at once. -/
def move (x : Two) : Option (Nat × Two) :=
  match x with
  | ((m + 1, c + 1) :: S, [(4, false, n + 1), (3, false, 1)]) =>
    some (0, ps 7 1 (ps 1 1 (ps m 1 (cutS (m + 1) c S))),
      if n = 0 then [(3, true, 1)] else (4, true, 1) :: cutV 4 false (n - 1) [(3, false, 1)])
  | ([(4, 1)], (k, false, 1) :: (1, false, 1) :: (1, true, n) :: V) =>
    let j := jump k n 100 ((Nat.log2 n - Nat.log2 k - 4) * 100 / 159)
    let X := 3 ^ j * (k + 1)
    let s := (X - (k + 1)) / 2 - j
    if 2 ≤ k ∧ s ≤ n ∧ 0 < j then
      let c := (X - 9) / 3
      some (3 * (c * c), [(4, 1)], (X - 1, false, 1) :: (1, false, 1) :: cutV 1 true (n - s) V)
    else plain x
  | ((r, 1) :: (1, a + 1) :: S, (1, true, n + 1) :: V) =>
    if r % 2 = 0 then
      let c := min (n + 1) (a + 1)
      some (c * r + 3 * (c * (c - 1)), ps (r + 6 * c) 1 (cutS 1 (a + 1 - c) S), cutV 1 true (n + 1 - c) V)
    else plain x
  | ([(r, 1)], (1, true, n + 1) :: V) =>
    if r % 2 = 1 then some ((n + 1) * r + 3 * ((n + 1) * (n + 1 - 1)), [(r + 6 * (n + 1), 1)], V) else plain x
  | _ => plain x

theorem move_sound {x y : Two} {n : Nat} (h : move x = some (n, y)) : Reach n x.sk y.sk := by
  unfold move at h
  split at h
  · next m c S n =>
    cases h
    have h1 := levels n m (rp c [m + 1] (exS S))
    have e : (exS (ps 7 1 (ps 1 1 (ps m 1 (cutS (m + 1) c S))))) = 7 :: 1 :: m :: rp c [m + 1] (exS S) := by
      simp only [ps_ex, cutS_ex, rp, List.cons_append, List.nil_append]
    show Reach 0 (.B _ _) (.B _ _)
    rw [e]
    cases n with
    | zero => exact h1
    | succ n =>
      simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false, exV, cutV_ex, un, rp, List.cons_append, List.nil_append]
      exact h1
  · next k n V =>
    dsimp only at h
    split at h
    · next hc =>
      obtain ⟨hk, hs, hj⟩ := hc
      cases h
      generalize jump k n 100 ((Nat.log2 n - Nat.log2 k - 4) * 100 / 159) = j at *
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have e1 := Kj_eq k (i + 1)
      have e2 := Sj_eq k (i + 1)
      have es : (3 ^ (i + 1) * (k + 1) - (k + 1)) / 2 - (i + 1) = Sj k (i + 1) := by omega
      rw [es] at hs ⊢
      have h1 := triples i k (n - Sj k (i + 1)) hk (exV V)
      rw [show Sj k (i + 1) + (n - Sj k (i + 1)) = n by omega] at h1
      rw [show 3 ^ (i + 1) * (k + 1) - 9 = Kj k (i + 1) - 8 by omega, show 3 ^ (i + 1) * (k + 1) - 1 = Kj k (i + 1) by omega]
      show Reach _ (.B _ _) (.B _ (exV (_ :: _ :: cutV _ _ _ _)))
      simp only [exV, cutV_ex, un, rp, exS, List.cons_append, List.nil_append]
      exact h1
    · exact plain_sound h
  · next r a S n V =>
    split at h
    · next hr =>
      cases h
      have h1 := eat hr (min (n + 1) (a + 1)) (rp (a + 1 - min (n + 1) (a + 1)) [1] (exS S)) (rp (n + 1 - min (n + 1) (a + 1)) [0, 1] (exV V))
      rw [← rp_add, ← rp_add, show min (n + 1) (a + 1) + (a + 1 - min (n + 1) (a + 1)) = a + 1 by omega,
        show min (n + 1) (a + 1) + (n + 1 - min (n + 1) (a + 1)) = n + 1 by omega] at h1
      simp only [Two.sk, cutV_ex, cutS_ex, ps_ex, un, ite_true]
      exact h1
    · exact plain_sound h
  · next r n V =>
    split at h
    · next hr => cases h; exact grow hr (n + 1) (exV V)
    · exact plain_sound h
  · exact plain_sound h

/-- `f` moves; the sum of the lower bounds. -/
def moves : Nat → Nat → Two → Option Nat
  | 0, n, _ => some n
  | f + 1, n, x => match move x with
    | some (k, y) => moves f (n + k) y
    | none => none

theorem moves_sound {f n N : Nat} {x : Two} (h : moves f n x = some N) : ∃ s, Reach (N - n) x.sk s ∧ n ≤ N := by
  induction f generalizing n x with
  | zero => cases h; exact ⟨_, by simpa using Reach.refl _, Nat.le_refl _⟩
  | succ f ih =>
    simp only [moves] at h
    split at h
    · next k y hk =>
      obtain ⟨s, h1, h2⟩ := ih h
      exact ⟨s, ((move_sound hk).trans h1).le (by omega), by omega⟩
    · cases h

/-- The run from the first list `s` makes more than `2^e` steps in `f` moves, without a halt. -/
def far (s f e : Nat) : Bool :=
  match moves f 0 ([(s, 1)], []) with
  | some N => e ≤ Nat.log2 N && 0 < N
  | none => false

theorem far_sound {s f e : Nat} (h : far s f e = true) : ∃ c, steps (2 ^ e) (Sk.cfg (.B [s] [])) = some c := by
  unfold far at h
  split at h
  · next N hN =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨s', ⟨t, h1, h2⟩, _⟩ := moves_sound hN
    have h3 : 2 ^ e ≤ N := (Nat.le_log2 (by omega)).mp h.1
    obtain ⟨d, rfl⟩ : ∃ d, t = 2 ^ e + d := ⟨t - 2 ^ e, by omega⟩
    exact steps_le trans h2
  · cases h

/-- `1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE` makes `2^e` steps from blank tape. -/
theorem blank_far {f e : Nat} (h : far 1 f e = true) : ∃ c, steps (2 ^ e) init = some c := by
  obtain ⟨c, hc⟩ := far_sound h
  have h1 : steps 1 init = some (Sk.cfg (.B [1] [])) := by
    show some _ = some (Cfg.mk _ _ _)
    rw [show lt [1] = cons true (cons false blank) from rfl, cons_false_blank]; rfl
  have h2 := steps_seq trans h1 hc
  rw [Nat.add_comm] at h2
  exact steps_le trans h2

/-- `1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA` makes `2^e` steps from blank tape. -/
theorem sister_far {f e : Nat} (h : far 2 f e = true) : ∃ c, TM.steps sis (2 ^ e) (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := far_sound h
  have h1 : steps 2 (ren (blankCfg .A)) = some (Sk.cfg (.B [2] [])) := by
    show some _ = some (Cfg.mk _ _ _)
    rw [show lt [2] = cons true (cons true (cons false blank)) from rfl, cons_false_blank]; rfl
  have h2 := steps_seq trans h1 hc
  rw [Nat.add_comm] at h2
  obtain ⟨d, hd⟩ := steps_le trans h2
  rw [show TM.steps trans (2 ^ e) (ren _) = _ from ren_steps _ _] at hd
  cases h3 : TM.steps sis (2 ^ e) (blankCfg .A) with
  | none => rw [h3] at hd; cases hd
  | some x => exact ⟨x, rfl⟩

/-! ## By the kernel alone -/

set_option maxRecDepth 100000 in
/-- 10,000 moves: more than 10^20 steps. -/
theorem blank_kernel : ∃ c, steps (2 ^ 68) init = some c := blank_far (f := 10000) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem sister_kernel : ∃ c, TM.steps sis (2 ^ 68) (blankCfg .A) = some c := sister_far (f := 10000) (by decide +kernel)

#print axioms move_sound
#print axioms blank_kernel
#print axioms sister_kernel

end H40254
