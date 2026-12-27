import Visit

/-!
# 1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA: the visit map, run far

The run lists of `Visit.lean` are mostly 1s, so a list is kept as a number of 1s, then an entry followed by a number of 1s,
and so on (`dn` is the list it stands for).  `vis` is the visit map on this form.  `mv` is one visit, or all the visits
`[X, 4, 1, 1, ...] → [X + 6, 4, ...]` of a row of 1s at once (`sweeps`, with their exact number of steps).  The steps of an
epoch grow like the square of the row, so the last row alone gives the bound of `no_halt_kernel` and `EpochsLong.lean`.
-/

namespace H175628

open TM

/-! ## Lists with counted 1s -/

abbrev P := Nat × List (Nat × Nat)

/-- `m` entries 1, then for each pair `(e, k)` the entry `e` and `k` entries 1. -/
def dn : Nat → List (Nat × Nat) → List Nat
  | m, [] => List.replicate m 1
  | m, (e, k) :: l => List.replicate m 1 ++ e :: dn k l

def P.l (p : P) : List Nat := dn p.1 p.2

theorem dn_succ (m : Nat) (l : List (Nat × Nat)) : dn (m + 1) l = 1 :: dn m l := by
  cases l <;> rfl

theorem dn_add (t m : Nat) (l : List (Nat × Nat)) : dn (t + m) l = List.replicate t 1 ++ dn m l := by
  induction t with
  | zero => rw [Nat.zero_add]; rfl
  | succ t ih => rw [show t + 1 + m = t + m + 1 by omega, dn_succ, ih]; rfl

theorem dn_pair (t e k : Nat) (l : List (Nat × Nat)) : dn t ((e, k) :: l) = List.replicate t 1 ++ e :: dn k l := rfl

/-- The first entry, 1 for the empty list. -/
def P.hd : P → Nat
  | (_ + 1, _) => 1
  | (0, []) => 1
  | (0, (e, _) :: _) => e

/-- The list without its first entry. -/
def P.tl : P → P
  | (m + 1, l) => (m, l)
  | (0, []) => (0, [])
  | (0, (_, k) :: l) => (k, l)

theorem P.tl_l (p : P) : p.tl.l = p.l.drop 1 := by
  match p with
  | (m + 1, l) => show dn m l = (dn (m + 1) l).drop 1; rw [dn_succ]; rfl
  | (0, []) => rfl
  | (0, (_, _) :: _) => rfl

theorem P.hd_l (p : P) : p.hd = p.l.getD 0 1 := by
  match p with
  | (m + 1, l) => show 1 = (dn (m + 1) l).getD 0 1; rw [dn_succ]; rfl
  | (0, []) => rfl
  | (0, (_, _) :: _) => rfl

theorem P.snd_l (p : P) : p.tl.hd = p.l.getD 1 1 := by
  rw [P.hd_l, P.tl_l]
  cases p.l with
  | nil => rfl
  | cons a l => cases l <;> rfl

theorem P.tl2_l (p : P) : p.tl.tl.l = p.l.drop 2 := by rw [P.tl_l, P.tl_l, List.drop_drop]

/-- `t` entries 1, the entry `e`, then `p`. -/
def P.put (t e : Nat) (p : P) : P := (t, (e, p.1) :: p.2)

theorem P.put_l (t e : Nat) (p : P) : (P.put t e p).l = List.replicate t 1 ++ e :: p.l := rfl

/-! ## The visit map -/

def fC : List Nat → P → P
  | [], p => .put 0 6 (.put 0 4 p.tl.tl.tl.tl.tl)
  | [c], p => .put 0 (2 * c + 3 + p.tl.hd) p.tl.tl
  | c :: t :: hs, p => fC hs (.put t (2 * c + 4 + p.tl.hd) p.tl.tl)

theorem fC_l : ∀ (hs : List Nat) (p : P), (fC hs p).l = cascC hs p.l
  | [], p => by
    show 6 :: 4 :: p.tl.tl.tl.tl.tl.l = 6 :: 4 :: p.l.drop 5
    simp only [P.tl_l, List.drop_drop]
  | [c], p => by
    show (2 * c + 3 + p.tl.hd) :: p.tl.tl.l = _
    rw [P.snd_l, P.tl2_l]; rfl
  | c :: t :: hs, p => by
    show (fC hs _).l = cascC hs _
    rw [fC_l hs, P.put_l, P.snd_l, P.tl2_l]

def fB : List Nat → Nat → P → P
  | t :: hs, w, p => fC hs (.put t (w + 1) p)
  | [], w, p => .put 0 w p

theorem fB_l (hs : List Nat) (w : Nat) (p : P) : (fB hs w p).l = cascB hs (w :: p.l) := by
  cases hs with
  | nil => rfl
  | cons t hs => exact fC_l hs _

/-- E meets the odd run `r`, with `p` after it. -/
def fE (hs : List Nat) (r : Nat) : P → P
  | (0, []) => fC hs ((r + 1) / 2 + 1, [])
  | p => fB hs (r + p.hd + 1) p.tl

theorem fE_l (hs : List Nat) (r : Nat) (p : P) (hr : ¬ r % 2 = 0) : some (fE hs r p).l = scan hs (r :: p.l) := by
  have go : ∀ (p : P) (a : Nat) (t : List Nat), p.l = a :: t →
      some (fB hs (r + p.hd + 1) p.tl).l = scan hs (r :: p.l) := by
    intro p a t e
    rw [fB_l, P.tl_l, P.hd_l, e]
    simp only [scan, hr, ite_false]
    rfl
  match p with
  | (0, []) =>
    show some (fC hs _).l = scan hs [r]
    rw [fC_l]
    simp only [scan, hr, ite_false]
    rw [show P.l ((r + 1) / 2 + 1, []) = List.replicate ((r + 1) / 2) 1 ++ [1] from dn_add _ 1 []]
  | (m + 1, l) => exact go (m + 1, l) 1 (dn m l) (dn_succ m l)
  | (0, (e, k) :: l) => exact go (0, (e, k) :: l) e (dn k l) rfl

def fS : List Nat → Nat → List (Nat × Nat) → Option P
  | hs, m + 1, l => some (fE hs 1 (m, l))
  | _, 0, [] => none
  | hs, 0, (e, k) :: l => if e % 2 = 0 then fS ((e / 2) :: hs) k l else some (fE hs e (k, l))

theorem fS_l : ∀ (l : List (Nat × Nat)) (hs : List Nat) (m : Nat), (fS hs m l).map P.l = scan hs (dn m l)
  | l, hs, m + 1 => by
    rw [dn_succ, fS]; exact fE_l hs 1 (m, l) (by decide)
  | [], hs, 0 => by rw [fS]; rfl
  | (e, k) :: l, hs, 0 => by
    rw [fS]
    show _ = scan hs (e :: dn k l)
    by_cases h : e % 2 = 0
    · simp only [scan, h, ite_true]; exact fS_l l _ k
    · simp only [h, ite_false]; exact fE_l hs e (k, l) h

/-- One visit. -/
def vis : P → Option P
  | (0, []) => none
  | (m + 1, l) => fS [1] m l
  | (0, (x, k) :: l) => fS [(x + 2) / 2] k l

theorem vis_l (p : P) : (vis p).map P.l = visit p.l := by
  match p with
  | (0, []) => rfl
  | (m + 1, l) =>
    show _ = visit (dn (m + 1) l)
    rw [dn_succ, vis]; exact fS_l l [1] m
  | (0, (x, k) :: l) => rw [vis]; exact fS_l l _ k

/-! ## A row of sweeps -/

theorem sweep_visit (X : Nat) (tl : List Nat) (hX : X % 2 = 0) :
    visit (X :: 4 :: 1 :: 1 :: tl) = some ((X + 6) :: 4 :: tl) := by
  show some ((2 * ((X + 2) / 2) + 3 + 1) :: 4 :: tl) = _
  rw [show 2 * ((X + 2) / 2) + 3 + 1 = X + 6 by omega]

/-- The sweep of `Rules.lean` on run lists. -/
theorem sweep_any (x : Nat) (tl : List Nat) :
    steps (4 * x + 36) (V (2 * (x + 1) :: 4 :: 1 :: 1 :: tl)) = some (V ((2 * (x + 1) + 6) :: 4 :: tl)) := by
  have h := sweep 0 x (runsR tl)
  have e : ∀ Z : Tape, cons true (cons true (cons true (rep x [true, true] (cons true (cons true (cons true (cons true
      (cons true Z)))))))) = rep (2 * (x + 1) + 6) [true] Z := by
    intro Z; simp only [pairs, c1, ones_add]; exact ones_congr (by omega) Z
  rw [pairs, e] at h
  exact h

/-- `j` sweeps, with their exact number of steps. -/
theorem sweeps (n : Nat) (l : List (Nat × Nat)) : ∀ (j X : Nat), X % 2 = 0 → 2 ≤ X → D (X :: 4 :: dn (2 * j + n) l) →
    D ((X + 6 * j) :: 4 :: dn n l) ∧
    steps (j * (2 * X + 32) + 6 * (j * (j - 1))) (V (X :: 4 :: dn (2 * j + n) l)) = some (V ((X + 6 * j) :: 4 :: dn n l)) := by
  intro j
  induction j with
  | zero => intro X _ _ hD; simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.zero_mul] at *; exact ⟨hD, rfl⟩
  | succ j ih =>
    intro X hX h2 hD
    rw [show 2 * (j + 1) + n = 2 * j + n + 1 + 1 by omega, dn_succ, dn_succ] at hD ⊢
    obtain ⟨hD', _⟩ := (visit_step _ hD).1 _ (sweep_visit X _ hX)
    obtain ⟨hE, hs⟩ := ih (X + 6) (by omega) (by omega) hD'
    rw [show X + 6 + 6 * j = X + 6 * (j + 1) by omega] at hE hs
    refine ⟨hE, ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, X = 2 * (x + 1) := ⟨X / 2 - 1, by omega⟩
    have h1 : steps (4 * x + 36) (V (2 * (x + 1) :: 4 :: 1 :: 1 :: dn (2 * j + n) l)) =
        some (V ((2 * (x + 1) + 6) :: 4 :: dn (2 * j + n) l)) := by
      exact sweep_any x _
    refine steps_congr trans ?_ (steps_seq trans h1 hs)
    cases j with
    | zero => simp; omega
    | succ i =>
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega

/-! ## The run -/

/-- One visit, or a whole row of sweeps. -/
def mv : P → Option P
  | (0, (x, 0) :: (4, m + 2) :: l) => some (0, (x + 6 * (m / 2 + 1), 0) :: (4, m % 2) :: l)
  | p => vis p

theorem D_head {x : Nat} {l : List Nat} (h : D (x :: l)) : x % 2 = 0 ∧ 2 ≤ x := by
  obtain ⟨_, y, t, e, hy, h⟩ := h
  cases e
  rcases h with h | ⟨t', e⟩
  · exact ⟨hy, by omega⟩
  · cases e; exact ⟨hy, by omega⟩

theorem mv_reach (p q : P) (hD : D p.l) (h : mv p = some q) : D q.l ∧ Reach (V p.l) (V q.l) := by
  unfold mv at h
  split at h
  · rename_i x m l
    cases h
    obtain ⟨h1, h2⟩ := D_head (l := 4 :: dn (m + 2) l) hD
    have e : m + 2 = 2 * (m / 2 + 1) + m % 2 := by omega
    have hD' : D (x :: 4 :: dn (2 * (m / 2 + 1) + m % 2) l) := by rw [← e]; exact hD
    obtain ⟨h3, h4⟩ := sweeps (m % 2) l (m / 2 + 1) x h1 h2 hD'
    rw [← e] at h4
    exact ⟨h3, _, h4⟩
  · have hv : visit p.l = some q.l := by rw [← vis_l, h]; rfl
    obtain ⟨h1, n, _, h2⟩ := (visit_step _ hD).1 _ hv
    exact ⟨h1, n, h2⟩

/-- `K` times `mv`. -/
def run : Nat → P → Option P
  | 0, p => some p
  | K + 1, p => match mv p with
    | none => none
    | some q => run K q

theorem run_reach : ∀ (K : Nat) (p q : P), D p.l → run K p = some q → D q.l ∧ Reach (V p.l) (V q.l) := by
  intro K
  induction K with
  | zero => intro p q hD h; cases h; exact ⟨hD, 0, rfl⟩
  | succ K ih =>
    intro p q hD h
    simp only [run] at h
    cases e : mv p with
    | none => rw [e] at h; cases h
    | some p₁ =>
      rw [e] at h
      obtain ⟨h1, h2⟩ := mv_reach p p₁ hD e
      obtain ⟨h3, h4⟩ := ih p₁ q h1 h
      exact ⟨h3, h2.trans h4⟩

/-- The steps of the row of sweeps at `p`, 0 if there is none. -/
def row : P → Nat
  | (0, (x, 0) :: (4, m) :: _) => m / 2 * (2 * x + 32) + 6 * (m / 2 * (m / 2 - 1))
  | _ => 0

theorem row_steps (p : P) (hD : D p.l) : ∃ c, steps (row p) (V p.l) = some c := by
  unfold row
  split
  · rename_i x m l
    obtain ⟨h1, h2⟩ := D_head (l := 4 :: dn m l) hD
    have e : m = 2 * (m / 2) + m % 2 := by omega
    have hD' : D (x :: 4 :: dn (2 * (m / 2) + m % 2) l) := by rw [← e]; exact hD
    have h4 := (sweeps (m % 2) l (m / 2) x h1 h2 hD').2
    rw [← e] at h4
    exact ⟨_, h4⟩
  · exact ⟨_, rfl⟩

/-- Whether the map does not stop within `K` times `mv` and is then at a row of sweeps of at least `N` steps. -/
def runs (K N : Nat) : Bool :=
  match run K (0, [(12, 9)]) with
  | none => false
  | some p => decide (N ≤ row p)

/-- **Bounded run.** If `runs K N` evaluates to `true`, the machine makes `N` steps from blank tape without halting. -/
theorem runs_ok {K N : Nat} (h : runs K N = true) : ∃ c, steps N init = some c := by
  unfold runs at h
  split at h
  · cases h
  · rename_i p e
    obtain ⟨hD, n, hn⟩ := run_reach K (0, [(12, 9)]) p D_l0 e
    obtain ⟨c, hc⟩ := row_steps p hD
    have h2 := steps_seq trans (steps_seq trans blank_to_V hn) hc
    have hN := of_decide_eq_true h
    rw [show 423 + n + row p = N + (423 + n + row p - N) by omega] at h2
    exact steps_le trans h2

/-- No halt in the first 10^2361 steps, checked by the kernel. -/
theorem no_halt_kernel : ∃ c, steps (10 ^ 2361) init = some c := runs_ok (K := 20000) (by decide +kernel)

end H175628
