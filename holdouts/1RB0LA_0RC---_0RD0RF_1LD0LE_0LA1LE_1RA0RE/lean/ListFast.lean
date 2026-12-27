import ListMap

/-!
# 1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE: the list map, run far with proved step counts

The left list is mostly 1s, so it is kept as a number of 1s, then an entry followed by a number of 1s, and so on
(`dn` is the list it stands for).  `mv` is one or many moves of the map at once: a row of gliders (two entries 1 on the left
and one move each), a sweep through a whole block, or a single move.  It also returns a number of steps, exact for a row of
gliders and 0 otherwise, so `run` gives a proved lower bound on the steps of the machine (`runs_ok`).  Nearly all steps are
spent on gliders.
-/

namespace H25624

open TM

/-- `m` entries 1, then for each pair `(e, k)` the entry `e` and `k` entries 1. -/
def dn : Nat → List (Nat × Nat) → List Nat
  | m, [] => List.replicate m 1
  | m, (e, k) :: l => List.replicate m 1 ++ e :: dn k l

theorem dn_succ (m : Nat) (l : List (Nat × Nat)) : dn (m + 1) l = 1 :: dn m l := by
  cases l <;> rfl

/-- States: `m` and `l` stand for the left list `dn m l`. -/
inductive F where
  | E (m : Nat) (l : List (Nat × Nat)) (b : List Nat)
  | C (x m : Nat) (l : List (Nat × Nat)) (b : List Nat)
  deriving DecidableEq, Repr

def F.s : F → S
  | .E m l b => .E (dn m l) b
  | .C x m l b => .C x (dn m l) b

/-- The first entry. -/
def pv : Nat → List (Nat × Nat) → Nat
  | _ + 1, _ => 1
  | 0, [] => 0
  | 0, (e, _) :: _ => e

/-- The number of 1s and the pairs without the first entry. -/
def pm : Nat → List (Nat × Nat) → Nat
  | m + 1, _ => m
  | 0, [] => 0
  | 0, (_, k) :: _ => k

def pl : Nat → List (Nat × Nat) → List (Nat × Nat)
  | _ + 1, l => l
  | 0, [] => []
  | 0, _ :: l => l

theorem hd_dn (m : Nat) (l : List (Nat × Nat)) : hd (dn m l) = pv m l := by
  cases m with
  | succ m => rw [dn_succ]; rfl
  | zero => cases l <;> rfl

theorem tl_dn (m : Nat) (l : List (Nat × Nat)) : tl (dn m l) = dn (pm m l) (pl m l) := by
  cases m with
  | succ m => rw [dn_succ]; rfl
  | zero => cases l <;> rfl

/-- A new first entry. -/
def ph (F' : Nat → List (Nat × Nat) → F) (v m : Nat) (l : List (Nat × Nat)) : F :=
  if v = 1 then F' (m + 1) l else F' 0 ((v, m) :: l)

theorem ph_E (v m : Nat) (l : List (Nat × Nat)) (b : List Nat) : (ph (fun m l => .E m l b) v m l).s = .E (v :: dn m l) b := by
  unfold ph; split
  · rename_i h; subst h; simp only [F.s, dn_succ]
  · rfl

/-- The entry `v`, then an entry 0 before it. -/
def ph0 (x v m : Nat) (l : List (Nat × Nat)) (b : List Nat) : F :=
  if v = 1 then .C x 0 ((0, m + 1) :: l) b else .C x 0 ((0, 0) :: (v, m) :: l) b

theorem ph0_s (x v m : Nat) (l : List (Nat × Nat)) (b : List Nat) : (ph0 x v m l b).s = .C x (0 :: v :: dn m l) b := by
  unfold ph0; split
  · rename_i h; subst h
    show S.C x (0 :: dn (m + 1) l) b = _
    rw [dn_succ]
  · rfl

/-- The entry `v`, then `j` entries 1 before it. -/
def ph1 (v j m : Nat) (l : List (Nat × Nat)) (b : List Nat) : F :=
  if v = 1 then .C 0 (m + 1 + j) l b else .C 0 j ((v, m) :: l) b

/-- One move of the map. -/
def one : F → Option F
  | .E m l b =>
    let k := pv (pm m l) (pl m l)
    let m' := pm (pm m l) (pl m l)
    let l' := pl (pm m l) (pl m l)
    match pv m l with
    | 0 => some (.C k m' l' b)
    | 1 => some (.E m' l' ((k + hd b) :: add3 (tl b)))
    | 2 => some (.E m' l' (k :: add3 b))
    | j + 3 => some (.E m' l' (k :: 3 :: (List.replicate j 0 ++ b)))
  | .C x m l b =>
    match hd b with
    | 0 => some (.E m l ((x + hd (tl b)) :: add3 (tl (tl b))))
    | 1 => match hd (tl b) with
      | a + 1 => some (ph (fun m l => .E m l (a :: add3 (tl (tl b)))) (x + 1) m l)
      | 0 => if hd (tl (tl b)) = 0 then some (ph0 1 (x + 1) m l (tl (tl (tl b)))) else none
    | 2 => some (ph0 0 (x + 1) m l (tl b))
    | r + 3 => some (ph (fun m l => .C 0 m l ((r + 1) :: tl b)) (x + 1) m l)

theorem ph_C (v m : Nat) (l : List (Nat × Nat)) (b : List Nat) : (ph (fun m l => .C 0 m l b) v m l).s = .C 0 (v :: dn m l) b := by
  unfold ph; split
  · rename_i h; subst h; simp only [F.s, dn_succ]
  · rfl

theorem one_next (a a' : F) (h : one a = some a') : next a.s = some a'.s := by
  cases a with
  | E m l b =>
    show some (ret (hd (tl (dn m l))) (tl (tl (dn m l))) b (hd (dn m l))) = _
    rw [hd_dn, tl_dn, hd_dn, tl_dn]
    simp only [one] at h
    split at h <;> (cases h; rename_i e; rw [e]; rfl)
  | C x m l b =>
    show sweep' x (dn m l) (tl b) (hd b) = _
    simp only [one] at h
    split at h
    · cases h; rename_i e; rw [e]; rfl
    · rename_i e; rw [e]
      split at h
      · rename_i e2; cases h; rw [sweep_stop _ _ _ e2, ph_E]
      · rename_i e2
        split at h
        · rename_i e3; cases h; rw [sweep_edge _ _ _ e2 e3, ph0_s]
        · cases h
    · cases h; rename_i e; rw [e, ph0_s]; rfl
    · cases h; rename_i e; rw [e, ph_C]; rfl

/-- One move takes at least one step. -/
theorem one_steps (a a' : F) (h : one a = some a') : ∃ t, 1 ≤ t ∧ steps t (cfg a.s) = some (cfg a'.s) := by
  have := lands a.s
  rw [one_next a a' h] at this
  obtain ⟨c, ⟨n, hp⟩, rfl⟩ := this
  exact ⟨n + 1, by omega, hp⟩

/-! ## A row of gliders -/

theorem glider_steps (m : Nat) (l : List (Nat × Nat)) (x : Nat) (b : List Nat) :
    steps (6 * x + 10) (cfg (F.E (m + 2) l (x :: b)).s) = some (cfg (F.E m l ((x + 1) :: add3 b)).s) := by
  have e : ∀ n, cfg (F.E (m + 2) l (n :: b)).s = ⟨cons true (cons false (rep 1 [true] (cons false (tp (dn m l))))),
      cons false (rep n [true] (cons false (tp b))), .E⟩ := by
    intro n; simp only [F.s, dn_succ]; rfl
  have f : ∀ n, tp (n :: add3 b) = rep n [true] (cons false (cons true (cons true (cons true (tp b))))) := by
    intro n; show rep n [true] (cons false (tp (add3 b))) = _; rw [tp_add3]
  rw [e]
  have g : cfg (F.E m l ((x + 1) :: add3 b)).s = ⟨tp (dn m l), cons false (tp ((x + 1) :: add3 b)), .E⟩ := rfl
  rw [g, f]
  match x with
  | 0 => exact mPop0S 0 (tp (dn m l)) (tp b)
  | 1 => exact mPopPZ 1 (tp (dn m l)) (tp b)
  | a + 2 => exact steps_congr trans (by omega) (mPopPS a 1 (tp (dn m l)) (tp b))

/-- `j` gliders, with their exact number of steps. -/
theorem row_steps (l : List (Nat × Nat)) (b : List Nat) : ∀ (j m x y : Nat),
    steps (j * (6 * x + 10) + 3 * (j * (j - 1))) (cfg (F.E (m + 2 * j) l (x :: y :: b)).s) =
      some (cfg (F.E m l ((x + j) :: (y + 3 * j) :: b)).s) := by
  intro j
  induction j with
  | zero => intro m x y; simp [steps]
  | succ j ih =>
    intro m x y
    have h1 := glider_steps (m + 2 * j) l x (y :: b)
    have h2 := ih m (x + 1) (y + 3)
    rw [show x + 1 + j = x + (j + 1) by omega, show y + 3 + 3 * j = y + 3 * (j + 1) by omega] at h2
    refine steps_congr trans ?_ (steps_seq trans h1 h2)
    cases j with
    | zero => simp
    | succ i =>
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega

/-! ## A sweep through a block -/

theorem block_steps (l : List (Nat × Nat)) (b : List Nat) (r : Nat) : ∀ (j m : Nat),
    ∃ t, steps t (cfg (F.C 0 m l ((r + 1 + 2 * j) :: b)).s) = some (cfg (F.C 0 (m + j) l ((r + 1) :: b)).s) := by
  intro j
  induction j with
  | zero => intro m; exact ⟨0, rfl⟩
  | succ j ih =>
    intro m
    obtain ⟨t, _, ht⟩ := one_steps (.C 0 m l ((r + 1 + 2 * (j + 1)) :: b)) (.C 0 (m + 1) l ((r + 1 + 2 * j) :: b)) (by
      rw [show r + 1 + 2 * (j + 1) = (r + 2 * j) + 3 by omega, show r + 1 + 2 * j = r + 2 * j + 1 by omega]
      rfl)
    obtain ⟨u, hu⟩ := ih (m + 1)
    rw [show m + 1 + j = m + (j + 1) by omega] at hu
    exact ⟨t + u, steps_seq trans ht hu⟩

/-! ## The run -/

/-- One or many moves. -/
def mv : F → Option F
  | .E (m + 2) l (x :: y :: b) => some (.E (m % 2) l ((x + (m / 2 + 1)) :: (y + 3 * (m / 2 + 1)) :: b))
  | .C 0 m l ((r + 3) :: b) => some (.C 0 (m + (r / 2 + 1)) l ((r % 2 + 1) :: b))
  | a => one a

/-- A lower bound for its number of steps. -/
def cost : F → Nat
  | .E (m + 2) _ (x :: _ :: _) => (m / 2 + 1) * (6 * x + 10) + 3 * ((m / 2 + 1) * (m / 2 + 1 - 1))
  | _ => 0

theorem mv_steps (a a' : F) (h : mv a = some a') : ∃ t, cost a ≤ t ∧ steps t (cfg a.s) = some (cfg a'.s) := by
  unfold mv at h
  split at h
  · rename_i m l x y b
    cases h
    have := row_steps l b (m / 2 + 1) (m % 2) x y
    rw [show m % 2 + 2 * (m / 2 + 1) = m + 2 by omega] at this
    exact ⟨_, Nat.le_refl _, this⟩
  · rename_i m l r b
    cases h
    obtain ⟨t, ht⟩ := block_steps l b (r % 2) (r / 2 + 1) m
    rw [show r % 2 + 1 + 2 * (r / 2 + 1) = r + 3 by omega] at ht
    exact ⟨t, Nat.zero_le _, ht⟩
  · rename_i h1 h2
    obtain ⟨t, _, ht⟩ := one_steps a a' h
    refine ⟨t, ?_, ht⟩
    unfold cost
    split
    · exact absurd rfl (h1 _ _ _ _ _)
    · exact Nat.zero_le _

def large : Nat := 1000000000000000000

/-- `K` times `mv`, adding up the costs in `lo`, which is emptied into `hi` when it gets large. -/
def run : Nat → F → Nat → Nat → Option (F × Nat)
  | 0, a, hi, lo => some (a, hi + lo)
  | K + 1, a, hi, lo =>
    match mv a with
    | none => none
    | some a' => if lo < large then run K a' hi (lo + cost a) else run K a' (hi + lo) (cost a)

theorem run_reach : ∀ (K : Nat) (a a' : F) (hi lo c : Nat), run K a hi lo = some (a', c) →
    ∃ t, c ≤ hi + lo + t ∧ steps t (cfg a.s) = some (cfg a'.s) := by
  intro K
  induction K with
  | zero => intro a a' hi lo c h; cases h; exact ⟨0, Nat.le_refl _, rfl⟩
  | succ K ih =>
    intro a a' hi lo c h
    simp only [run] at h
    cases e : mv a with
    | none => rw [e] at h; cases h
    | some a₁ =>
      rw [e] at h
      obtain ⟨t, ht, hs⟩ := mv_steps a a₁ e
      dsimp only at h
      split at h
      · obtain ⟨u, hu, hv⟩ := ih a₁ a' _ _ c h
        exact ⟨t + u, by omega, steps_seq trans hs hv⟩
      · obtain ⟨u, hu, hv⟩ := ih a₁ a' _ _ c h
        exact ⟨t + u, by omega, steps_seq trans hs hv⟩

/-- Whether the map does not stop within `K` times `mv`, which cost at least `N` steps. -/
def runs (K N : Nat) : Bool :=
  match run K (.E 0 [] [3, 3]) 0 33 with
  | none => false
  | some (_, c) => decide (N ≤ c)

/-- **Bounded run.** If `runs K N` evaluates to `true`, the machine makes `N` steps from blank tape without halting. -/
theorem runs_ok {K N : Nat} (h : runs K N = true) : ∃ c, steps N init = some c := by
  unfold runs at h
  split at h
  · cases h
  · rename_i a c e
    obtain ⟨t, ht, hs⟩ := run_reach K _ a 0 33 c e
    have h2 := steps_seq trans start33 hs
    have hN := of_decide_eq_true h
    rw [show 33 + t = N + (33 + t - N) by omega] at h2
    exact steps_le trans h2

theorem no_halt_kernel : ∃ c, steps (10 ^ 10) init = some c := runs_ok (K := 20000) (by decide +kernel)

end H25624
