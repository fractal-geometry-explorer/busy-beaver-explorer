import Doubling

/-! # A fast run of the common map, with a lower bound on the machine steps

`Doubling.lean` proves that every step of the map `nxt` is a run of each of the two machines. Here the same map runs one record at
a time: a record is `1^t` (blocks of one 1 next to the head) and a list `l` of blocks, and a whole halving is one division.

* Halving a block of `2k` or `2k+1` ones takes `k` rounds and at least `2k²` machine steps on either machine (`halving`).
* `go l b` is the list after the record whose first block longer than one has `b+2` ones, with the units its halvings count for.
* `spin` does many records with the first three blocks held in variables, `gen` does one record on the plain list; `round` is one
  `gen` and one `spin`, `run` is many rounds.
  The number `u` counts machine steps in units of `2^41`, rounded down at each record.
* `run_ok`: a run that ends with `u` units proves that the machine makes `u * 2^41` steps from blank tape without halting.

* `pieces`: the run may be cut at saved states, and each piece checked on its own.

Nothing is claimed about records where a run gives up: then the state is returned as it is.
-/

namespace F10

open TM

/-- What a map step costs at least, in machine steps of either machine. -/
def cost : Fr → Nat
  | .hv _ _ (m + 2) _ _ => 2 * (m + 2)
  | _ => 0

section Generic

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) (C : Fr → Cfg Q)

/-- From a good frame `p` the machine reaches the good frame `p'` in at least `N` steps. -/
def Ev (N : Nat) (p p' : Fr) : Prop := Good p → Good p' ∧ ∃ n, N ≤ n ∧ steps δ n (C p) = some (C p')

variable {δ C}

theorem Ev.trans {A B : Nat} {p p' p'' : Fr} (h : Ev δ C A p p') (h' : Ev δ C B p' p'') : Ev δ C (A + B) p p'' := by
  intro g
  obtain ⟨g1, n, hn, h1⟩ := h g
  obtain ⟨g2, m, hm, h2⟩ := h' g1
  exact ⟨g2, n + m, by omega, steps_seq δ h1 h2⟩

theorem Ev.mono {A B : Nat} {p p' : Fr} (h : Ev δ C A p p') (hb : B ≤ A) : Ev δ C B p p' := by
  intro g
  obtain ⟨g1, n, hn, h1⟩ := h g
  exact ⟨g1, n, by omega, h1⟩

theorem Ev.refl (p : Fr) : Ev δ C 0 p p := fun g => ⟨g, 0, Nat.le_refl 0, rfl⟩

variable (hC : ∀ p p', Good p → nxt p = some p' → ∃ n, cost p ≤ n ∧ steps δ n (C p) = some (C p'))
include hC

theorem Ev.next {p p' : Fr} (h : nxt p = some p') : Ev δ C (cost p) p p' :=
  fun g => ⟨good_next p p' g h, hC p p' g h⟩

/-- A whole halving: `k` rounds, at least `2k²` steps. -/
theorem halving (l ys : List Nat) (e : Nat) : ∀ k a q, Ev δ C (2 * (k * k)) (.hv l a (2 * k + e) q ys) (.hv l (a + k) e (q + k) ys)
  | 0, a, q => by simpa using Ev.refl (δ := δ) (C := C) (.hv l a e q ys)
  | k + 1, a, q => by
    have h1 : Ev δ C (cost (.hv l a (2 * k + e + 2) q ys)) (.hv l a (2 * k + e + 2) q ys) (.hv l (a + 1) (2 * k + e) (q + 1) ys) :=
      Ev.next hC rfl
    have h2 := h1.trans (halving l ys e k (a + 1) (q + 1))
    rw [show 2 * (k + 1) + e = 2 * k + e + 2 by omega, show a + (k + 1) = a + 1 + k by omega, show q + (k + 1) = q + 1 + k by omega]
    refine h2.mono ?_
    simp only [cost, Nat.add_mul, Nat.mul_add]
    omega

omit hC in
theorem lead1_ones (t b : Nat) (l : List Nat) : lead1 (List.replicate t 1 ++ (b + 2) :: l) = (t, (b + 2) :: l) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [List.replicate_succ, List.cons_append, lead1, ih]

/-! ## One record -/

/-- The unit in which steps are counted. -/
@[irreducible] def U : Nat := 2 ^ 41

/-- The units a halving with `k` rounds counts for. -/
@[irreducible, inline] def ticks (k : Nat) : Nat := k / 1048576 * (k / 1048576)

omit hC in
theorem ticks_le (k : Nat) : ticks k * U ≤ 2 * (k * k) := by
  have h : k / 1048576 * 1048576 ≤ k := Nat.div_mul_le_self _ _
  have h2 := Nat.mul_le_mul h h
  have hU : U = 2 * (1048576 * 1048576) := by unfold U; rfl
  have e : ticks k * U = 2 * (k / 1048576 * 1048576 * (k / 1048576 * 1048576)) := by
    rw [hU]; unfold ticks
    generalize k / 1048576 = j
    generalize 1048576 = p
    ac_rfl
  omega

/-- The outcome of a record: the machine halts, or a list `v :: w` and `c` units of steps. -/
inductive G where
  | halt
  | to (c v : Nat) (w : List Nat)

/-- The record from a halving that has reached the left end. -/
def wall (b : Nat) : G :=
  if b % 2 = 0 then .to (ticks (b / 2)) (b / 2 + 1) [b / 2 + 2, 1]
  else if _h : b / 2 = 0 then .halt
  else match wall (b / 2 - 1) with
    | .halt => .halt
    | .to c v w => .to (ticks (b / 2) + c) (b / 2 + 2) (v :: w)
termination_by b
decreasing_by omega

/-- The record in which a block of `b + 2` ones is halved, `l` being the blocks left of it. -/
def go : List Nat → Nat → G
  | [], b => wall b
  | a :: l, b =>
    if b % 2 = 0 then .to (ticks (b / 2)) (b / 2 + 1) ((a + b / 2 + 2) :: bump l)
    else if a + b / 2 = 0 then .halt
    else match go l (a + b / 2 - 1) with
      | .halt => .halt
      | .to c v w => .to (ticks (b / 2) + c) (b / 2 + 2) (v :: w)

/-- The even case: the head sweeps back to a new record. -/
theorem ev_even (l ys : List Nat) (a b : Nat) (h : b % 2 = 0) :
    Ev δ C (2 * (b / 2 * (b / 2))) (.hv l a b 0 ys) (.rd (ys.reverse ++ (b / 2 + 1) :: (a + b / 2 + 2) :: bump l)) := by
  have h1 := halving hC l ys 0 (b / 2) a 0
  have h2 : Ev δ C 0 (.hv l (a + b / 2) 0 (0 + b / 2) ys) (.rd (ys.reverse ++ (0 + b / 2 + 1) :: (a + b / 2 + 2) :: bump l)) :=
    Ev.next hC rfl
  have h3 := h1.trans h2
  rw [show 2 * (b / 2) + 0 = b by omega] at h3
  simpa using h3

/-- The odd case: the one 1 left joins the block after the gap, and the block on the left is halved next. -/
theorem ev_odd (l ys : List Nat) (a b : Nat) (h : b % 2 = 1) (h0 : a + b / 2 ≠ 0) :
    Ev δ C (2 * (b / 2 * (b / 2))) (.hv l a b 0 ys) (.hv l.tail (l.headD 0) (a + b / 2 - 1) 0 ((b / 2 + 2) :: ys)) := by
  have h1 := halving hC l ys 1 (b / 2) a 0
  obtain ⟨c, hc⟩ : ∃ c, a + b / 2 = c + 1 := ⟨a + b / 2 - 1, by omega⟩
  have h2 : Ev δ C 0 (.hv l (c + 1) 1 (0 + b / 2) ys) (.hv l.tail (l.headD 0) c 0 ((0 + b / 2 + 2) :: ys)) := Ev.next hC rfl
  rw [hc] at h1 ⊢
  have h3 := h1.trans h2
  rw [show 2 * (b / 2) + 1 = b by omega] at h3
  simpa using h3

theorem wall_ok (b : Nat) (ys : List Nat) (c v : Nat) (w : List Nat) (h : wall b = .to c v w) :
    Ev δ C (c * U) (.hv [] 0 b 0 ys) (.rd (ys.reverse ++ v :: w)) := by
  induction b using Nat.strongRecOn generalizing ys c v w with
  | _ b ih =>
    have ht := ticks_le (b / 2)
    rw [wall] at h
    split at h
    · rename_i he
      simp only [G.to.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simpa [bump] using (ev_even hC [] ys 0 b he).mono ht
    · split at h
      · simp at h
      · split at h
        · simp at h
        · rename_i c' v' w' e
          simp only [G.to.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have h1 := (ev_odd hC [] ys 0 b (by omega) (by omega)).mono ht
          have h2 := ih (b / 2 - 1) (by omega) ((b / 2 + 2) :: ys) c' v' w' e
          have h3 := h1.trans (by simpa using h2)
          rw [← Nat.add_mul] at h3
          simpa using h3

theorem go_ok : ∀ (l : List Nat) (b : Nat) (ys : List Nat) (c v : Nat) (w : List Nat), go l b = .to c v w →
    Ev δ C (c * U) (.hv l.tail (l.headD 0) b 0 ys) (.rd (ys.reverse ++ v :: w))
  | [], b, ys, c, v, w, h => wall_ok hC b ys c v w h
  | a :: l, b, ys, c, v, w, h => by
    have ht := ticks_le (b / 2)
    rw [go] at h
    split at h
    · rename_i he
      simp only [G.to.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact (ev_even hC l ys a b he).mono ht
    · split at h
      · simp at h
      · split at h
        · simp at h
        · rename_i c' v' w' e
          simp only [G.to.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have h1 := (ev_odd hC l ys a b (by omega) (by omega)).mono ht
          have h2 := go_ok l (a + b / 2 - 1) ((b / 2 + 2) :: ys) c' v' w' e
          have h3 := h1.trans h2
          rw [← Nat.add_mul] at h3
          simpa using h3

/-! ## The state of the fast run -/

/-- `1^t` next to the head, then the blocks `l`; `u` units of `U = 2^41` steps. -/
structure S where
  t : Nat
  l : List Nat
  u : Nat
deriving DecidableEq

variable (δ C) in
/-- What a state says: the machine gets from `c0` to this record in at least `u * U` steps. -/
def Ok (c0 : Cfg Q) (s : S) : Prop :=
  Good (.rd (List.replicate s.t 1 ++ s.l)) ∧ ∃ n, s.u * U ≤ n ∧ steps δ n c0 = some (C (.rd (List.replicate s.t 1 ++ s.l)))

omit hC in
theorem ok_one {c0 : Cfg Q} {t u : Nat} {l : List Nat} (h : Ok δ C c0 ⟨t, 1 :: l, u⟩) : Ok δ C c0 ⟨t + 1, l, u⟩ := by
  have e : List.replicate (t + 1) 1 ++ l = List.replicate t 1 ++ 1 :: l := by
    rw [List.replicate_succ', List.append_assoc]; rfl
  simpa only [Ok, e] using h

theorem ok_record {c0 : Cfg Q} {t u b : Nat} {l : List Nat} {c v : Nat} {w : List Nat} (h : Ok δ C c0 ⟨t, (b + 2) :: l, u⟩)
    (hg : go l b = .to c v w) : Ok δ C c0 ⟨t, v :: w, u + c⟩ := by
  obtain ⟨g, n, hn, h1⟩ := h
  have e : nxt (.rd (List.replicate t 1 ++ (b + 2) :: l)) = some (.hv l.tail (l.headD 0) b 0 (List.replicate t 1)) := by
    simp only [nxt, lead1_ones]
  obtain ⟨g', m, hm, h2⟩ := (Ev.next hC e).trans (go_ok hC l b (List.replicate t 1) c v w hg) g
  rw [List.reverse_replicate] at g' h2
  refine ⟨g', n + m, ?_, steps_seq δ h1 h2⟩
  simp only [Nat.add_mul] at hn ⊢
  omega

/-- One record on the plain list. -/
def gen (s : S) : S :=
  match s with
  | ⟨t, 1 :: l, u⟩ => ⟨t + 1, l, u⟩
  | ⟨t, (b + 2) :: l, u⟩ =>
    match go l b with
    | .halt => ⟨t, (b + 2) :: l, u⟩
    | .to c v w => ⟨t, v :: w, u + c⟩
  | s => s

theorem gen_ok {c0 : Cfg Q} {s : S} (h : Ok δ C c0 s) : Ok δ C c0 (gen s) := by
  unfold gen
  split
  · exact ok_one h
  · split
    · exact h
    · rename_i e
      exact ok_record hC h e
  · exact h

/-- Many records, the first three blocks `x y z` in variables. -/
def spin : Nat → Nat → Nat → Nat → Nat → List Nat → Nat → S
  | 0, t, x, y, z, r, u => ⟨t, x :: y :: z :: r, u⟩
  | n + 1, t, x, y, z, r, u =>
    if x < 2 then
      if x = 1 then
        match r with
        | w :: r' => spin n (t + 1) y z w r' u
        | [] => ⟨t + 1, [y, z], u⟩
      else ⟨t, x :: y :: z :: r, u⟩
    else
      let k := (x - 2) / 2
      if x % 2 = 0 then spin n t (k + 1) (y + k + 2) (z + 1) r (u + ticks k)
      else if y + k = 0 then ⟨t, x :: y :: z :: r, u⟩
      else
        let b := y + k - 1
        let i := b / 2
        if b % 2 = 0 then spin n t (k + 2) (i + 1) (z + i + 2) (bump r) (u + (ticks k + ticks i))
        else if z + i = 0 then ⟨t, x :: y :: z :: r, u⟩
        else
          match go r (z + i - 1) with
          | .to c v w => spin n t (k + 2) (i + 2) v w (u + (ticks k + (ticks i + c)))
          | .halt => ⟨t, x :: y :: z :: r, u⟩

theorem spin_ok {c0 : Cfg Q} : ∀ (n t x y z : Nat) (r : List Nat) (u : Nat), Ok δ C c0 ⟨t, x :: y :: z :: r, u⟩ →
    Ok δ C c0 (spin n t x y z r u)
  | 0, t, x, y, z, r, u, h => h
  | n + 1, t, x, y, z, r, u, h => by
    unfold spin
    split
    · split
      · rename_i hx; subst hx
        split
        · exact spin_ok n _ _ _ _ _ _ (ok_one h)
        · exact ok_one h
      · exact h
    · obtain ⟨b, rfl⟩ : ∃ b, x = b + 2 := ⟨x - 2, by omega⟩
      simp only [Nat.add_sub_cancel]
      have e2 : (b + 2) % 2 = b % 2 := by omega
      rw [e2]
      split
      · rename_i he
        exact spin_ok n _ _ _ _ _ _ (ok_record hC h (by simp only [go, he, ite_true, bump]))
      · rename_i he
        split
        · exact h
        · rename_i h1
          split
          · rename_i h2
            exact spin_ok n _ _ _ _ _ _ (ok_record hC h (by simp only [go, he, ite_false, h1, h2, ite_true]))
          · rename_i h2
            split
            · exact h
            · rename_i h3
              split
              · rename_i c v w hv
                exact spin_ok n _ _ _ _ _ _ (ok_record hC h (by simp only [go, he, ite_false, h1, h2, h3, hv]))
              · exact h

/-- One step of `gen`, then up to `n` records. -/
def round (n : Nat) (s : S) : S :=
  match gen s with
  | ⟨t, x :: y :: z :: r, u⟩ => spin n t x y z r u
  | s' => s'

theorem round_ok {c0 : Cfg Q} (n : Nat) {s : S} (h : Ok δ C c0 s) : Ok δ C c0 (round n s) := by
  have h1 := gen_ok hC h
  unfold round
  split
  · rename_i e
    rw [e] at h1
    exact spin_ok hC _ _ _ _ _ _ _ h1
  · exact h1

/-- `m` rounds. -/
def run (n : Nat) : Nat → S → S
  | 0, s => s
  | m + 1, s => run n m (round n s)

theorem run_inv {c0 : Cfg Q} (n : Nat) : ∀ (m : Nat) (s : S), Ok δ C c0 s → Ok δ C c0 (run n m s)
  | 0, _, h => h
  | m + 1, _, h => run_inv n m _ (round_ok hC n h)

end Generic

/-! ## Cutting the run into pieces -/

theorem run_add (n : Nat) : ∀ (a b : Nat) (s : S), run n (a + b) s = run n b (run n a s)
  | 0, b, s => by rw [Nat.zero_add]; rfl
  | a + 1, b, s => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact run_add n a b (round n s)

/-- Piece `i` of a run with the saved states `L` is right. -/
def piece (n m : Nat) (L : List S) (i : Nat) : Bool :=
  match L[i]?, L[i + 1]? with
  | some a, some b => run n m a == b
  | _, _ => false

theorem pieces (n m : Nat) (L : List S) (a : S) (h0 : L[0]? = some a) :
    ∀ k, (∀ i, i < k → piece n m L i = true) → ∃ s, L[k]? = some s ∧ run n (m * k) a = s
  | 0, _ => ⟨a, h0, rfl⟩
  | k + 1, h => by
    obtain ⟨s, hs, hr⟩ := pieces n m L a h0 k (fun i hi => h i (by omega))
    have hk := h k (by omega)
    unfold piece at hk
    rw [hs] at hk
    split at hk
    · rename_i a' b e1 e2
      simp only [Option.some.injEq] at e1
      subst e1
      exact ⟨b, e2, by rw [Nat.mul_succ, run_add, hr]; exact eq_of_beq hk⟩
    · simp at hk

/-! ## The two machines -/

theorem costY : ∀ p p', Good p → nxt p = some p' → ∃ n, cost p ≤ n ∧ steps H78424.trans n (cY p) = some (cY p')
  | .hv l a (m + 2) q ys, p', _, h => by
    simp only [nxt, Option.some.injEq] at h; subst h
    cases m with
    | zero =>
      exact ⟨7, by simp [cost], H78424.y_round_z a (lb [true] l) (rep (q + 1) [true] (cons false (rb [true] ys)))⟩
    | succ m =>
      exact ⟨2 * m + 9, by simp only [cost]; omega,
        H78424.y_round_s a m (lb [true] l) (rep (q + 1) [true] (cons false (rb [true] ys)))⟩
  | .rd l, p', g, h => by obtain ⟨n, _, h'⟩ := soundY _ _ g h; exact ⟨n, Nat.zero_le _, h'⟩
  | .hv l a 0 q ys, p', g, h => by obtain ⟨n, _, h'⟩ := soundY _ _ g h; exact ⟨n, Nat.zero_le _, h'⟩
  | .hv l a 1 q ys, p', g, h => by obtain ⟨n, _, h'⟩ := soundY _ _ g h; exact ⟨n, Nat.zero_le _, h'⟩

theorem costX : ∀ p p', Good p → nxt p = some p' → ∃ n, cost p ≤ n ∧ steps H25221.trans n (cX p) = some (cX p')
  | .hv l a (m + 2) q ys, p', _, h => by
    simp only [nxt, Option.some.injEq] at h; subst h
    have h := H25221.x_round a m (lb [true, true] l) (cons true (rep q [true, true] (cons false (rb [true, true] ys))))
    simp only [cX]
    simp only [rep_succ, app_cons, app_nil, rep_tt_cons] at h ⊢
    exact ⟨_, by simp only [cost]; omega, h⟩
  | .rd l, p', g, h => by obtain ⟨n, _, h'⟩ := soundX _ _ g h; exact ⟨n, Nat.zero_le _, h'⟩
  | .hv l a 0 q ys, p', g, h => by obtain ⟨n, _, h'⟩ := soundX _ _ g h; exact ⟨n, Nat.zero_le _, h'⟩
  | .hv l a 1 q ys, p', g, h => by obtain ⟨n, _, h'⟩ := soundX _ _ g h; exact ⟨n, Nat.zero_le _, h'⟩

/-- The first record of both runs. -/
def s0 : S := ⟨0, [3, 1], 0⟩

/-- **Both runs are long.** If the fast run ends with at least `N / U` units, both machines make `N` steps from blank tape. -/
theorem run_ok (n m N : Nat) (h : N ≤ (run n m s0).u * U) :
    (∃ c, steps H78424.trans N (blankCfg .A) = some c) ∧ (∃ c, steps H25221.trans N (blankCfg .A) = some c) := by
  constructor
  · obtain ⟨_, k, hk, h1⟩ := run_inv costY n m s0 ⟨good0, 21, by simp [s0], startY⟩
    exact steps_le _ (b := k - N) (by rw [show N + (k - N) = k by omega]; exact h1)
  · obtain ⟨_, k, hk, h1⟩ := run_inv costX n m s0 ⟨good0, 155, by simp [s0], startX⟩
    exact steps_le _ (b := k - N) (by rw [show N + (k - N) = k by omega]; exact h1)

end F10
