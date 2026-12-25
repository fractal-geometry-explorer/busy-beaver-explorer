import CycleRules
import RoundRun

/-! # One cycle of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC on a list of blocks of any length -/

namespace H29687

open TM

/-! ## Shapes -/

/-- The block `(011)^(2h) 0111` (nearest cell first) in front of `X`. -/
def blk (h : Nat) (X : Tape) : Tape := rep h [false, true, true, false, true, true] (app [false, true, true, true] X)

/-- Blocks of sizes `2h`, nearest first, in front of `X`. -/
def blks : List Nat → Tape → Tape
  | [], X => X
  | h :: H, X => blk h (blks H X)

/-- The block of size `2x + 2` without its first `011`, which has become the `1 1` at the boundary. -/
def half (x : Nat) (X : Tape) : Tape :=
  rep x [false, true, true, false, true, true] (app [false, true, true, false, true, true, true] X)

/-- The counter `(001)^m`, with nothing after it. -/
def ctr (m : Nat) : Tape := rep m [false, false, true] blank

/-- The terminator `0 1` and the counter. -/
def term (m : Nat) : Tape := cons false (cons true (ctr m))

theorem blk_half (x : Nat) (X : Tape) : blk (x + 1) X = app [false, true, true] (half x X) := by
  unfold blk half
  show rep (x + 1) _ _ = cons false (cons true (cons true (rep x _ _)))
  rw [rot011, ← rep_app_comm]; rfl

/-- The start of a cycle. -/
def startC (N : Nat) (L : Tape) : Config := ⟨cons true (cons true (cons true L)), term N, .B⟩

/-! ## One block goes over to the right -/

theorem round_term (E : List Nat) (u v m : Nat) (L : Tape) (h : lastOk v E) :
    steps (roundSteps u v E) (bound u v L (entries E (term (m + 1)))) =
      some (onLeft L (ent u (ent v (entries E (term m)))) .C) := round E u v L (ctr m) h

theorem open_step : ∀ (x u v : Nat) (L X : Tape),
    steps (24 * x + 12 * u + 52) (onLeft (half x (app [false, true, true] L)) (ent (u + 1) (ent v X)) .C) =
      some (bound (u + 1) v (rep (x + 1) [false, true, true, false, true, true] (app [false, true, true, false, false, true, true] L)) X)
  | 0, u, v, L, X => by
    have h := open_block_0 u L (rep v [false, false, true, false, false, true] X)
    unfold ent
    rw [← rot001 v X]
    refine (Eq.trans ?_ h).trans ?_
    · rw [show 24 * 0 + 12 * u + 52 = 12 * u + 52 by omega]; rfl
    · unfold bound
      simp only [rot001, rep_succ, app_cons, app_nil, rep_zero]
  | x + 1, u, v, L, X => by
    have h := open_block x u L (rep v [false, false, true, false, false, true] X)
    unfold ent half
    rw [← rot001 v X]
    refine (Eq.trans ?_ h).trans ?_
    · rw [show 24 * (x + 1) + 12 * u + 52 = 24 * x + 12 * u + 76 by omega]
      refine congrArg (steps _) ?_
      show onLeft (rep (x + 1) _ (cons false (cons true (cons true _)))) _ _ = _
      rw [← rot011]; rfl
    · unfold bound
      simp only [rot001, rot01, rep_succ, app_cons, app_nil]
      simp only [rot011]

theorem move_step (x u v : Nat) (L X : Tape) :
    steps (18 * x + 36) (onLeft (rep (x + 1) [false, true, true, false, true, true] (app [false, true, true, false, false, true, true] L))
        (ent u (ent v X)) .C) = some (bound (x + 2) u L (ent v X)) := by
  have h := move_block x L (rep u [false, false, true, false, false, true] (ent v X))
  unfold ent at h ⊢
  rw [← rot001 u]
  refine (Eq.trans ?_ h).trans ?_
  · refine congrArg (steps _) ?_
    show onLeft (rep (x + 1) _ (cons false (cons true (cons true _)))) _ _ = _
    rw [← rot011]; rfl
  · unfold bound
    simp only [rot001, rot0, rep_succ, app_cons, app_nil]

/-- The boundary shape with the runs `l`: the first two at the boundary, the others as entries. -/
def boundL : List Nat → Tape → Tape → Config
  | u :: v :: E, L, X => bound u v L (entries E X)
  | _, L, X => ⟨L, X, .D⟩

theorem lastOk_of_pos : ∀ (E : List Nat) (v : Nat), 0 < v → (∀ e ∈ E, 0 < e) → lastOk v E
  | [], _, h, _ => h
  | e :: E, _, _, h => lastOk_of_pos E e (h e List.mem_cons_self) fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- **One block goes over to the right**, for two units of the counter: the block of size `2x+2` at the boundary
becomes the first run `(001)^(2x+4)`, and the next block takes its place at the boundary. -/
theorem conv (x j u v m : Nat) (E : List Nat) (L : Tape) (h : lastOk v E) :
    steps (roundSteps (u + 1) v E + (24 * x + 12 * u + 52) + roundSteps (u + 1) v E + (18 * x + 36))
      (bound (u + 1) v (half x (blk (j + 1) L)) (entries E (term (m + 2)))) =
      some (bound (x + 2) (u + 1) (half j L) (entries (v :: E) (term m))) := by
  have h1 := round_term E (u + 1) v (m + 1) (half x (blk (j + 1) L)) h
  rw [blk_half] at h1 ⊢
  have h2 := open_step x u v (half j L) (entries E (term (m + 1)))
  have h3 := round_term E (u + 1) v m (rep (x + 1) [false, true, true, false, true, true]
    (app [false, true, true, false, false, true, true] (half j L))) h
  have h4 := move_step x (u + 1) v (half j L) (entries E (term m))
  exact steps_seq trans (steps_seq trans (steps_seq trans h1 h2) h3) h4

theorem ReachGe.of {n k : Nat} {c d : Config} (h : steps k c = some d) (hn : n ≤ k) : ReachGe trans c d n := ⟨k, hn, h⟩

/-- Each number times the number of those after it. -/
def later : List Nat → Nat
  | [] => 0
  | a :: l => a * l.length + later l

theorem roundSteps_sum (E : List Nat) (u v : Nat) : 12 * (u :: v :: E).sum ≤ roundSteps u v E := by
  rw [roundSteps_eq]; simp only [List.sum_cons]; omega

/-- All blocks of a list go over but the last one. The number of steps is at least 24 times the sum, over the blocks
that go over, of the runs that are on the right at that time. -/
theorem convs (p : Nat) (L : Tape) (m : Nat) : ∀ (js : List Nat) (x : Nat) (l : List Nat), 2 ≤ l.length → (∀ e ∈ l, 0 < e) →
    ReachGe trans (boundL l (half x (blks (js.map (· + 1)) (blk (p + 1) L))) (term (m + 2 * (js.length + 1))))
      (boundL (((x :: js).map (· + 2)).reverse ++ l) (half p L) (term m))
      (24 * ((js.length + 1) * l.sum + later ((x :: js).map (· + 2))))
  | [], x, u :: v :: E, _, hp => by
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by have := hp u List.mem_cons_self; omega⟩
    have hs := roundSteps_sum E (u' + 1) v
    refine ReachGe.of (conv x p u' v m E L (lastOk_of_pos E v (hp v (by simp)) fun e he => hp e (by simp [he]))) ?_
    simp only [List.map_cons, List.map_nil, later, List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.one_mul]
    omega
  | j :: js, x, u :: v :: E, hl, hp => by
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by have := hp u List.mem_cons_self; omega⟩
    have hs := roundSteps_sum E (u' + 1) v
    have h1 := conv x j u' v (m + 2 * (js.length + 1)) E (blks (js.map (· + 1)) (blk (p + 1) L))
      (lastOk_of_pos E v (hp v (by simp)) fun e he => hp e (by simp [he]))
    have h2 := convs p L m js j ((x + 2) :: (u' + 1) :: v :: E) (by simp) (by
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · omega
      · exact hp e he)
    have h3 := ReachGe.trans trans (ReachGe.of (n := 24 * ((u' + 1) :: v :: E).sum) h1 (by omega)) h2
    rw [show m + 2 * ((j :: js).length + 1) = m + 2 * (js.length + 1) + 2 by simp only [List.length_cons]; omega]
    have e : 24 * (((j :: js).length + 1) * ((u' + 1) :: v :: E).sum + later ((x :: j :: js).map (· + 2))) =
        24 * ((u' + 1) :: v :: E).sum + 24 * ((js.length + 1) * ((x + 2) :: (u' + 1) :: v :: E).sum + later ((j :: js).map (· + 2))) := by
      rw [← Nat.mul_add]
      congr 1
      rw [List.map_cons (a := x), later, List.sum_cons (a := x + 2)]
      simp only [List.length_cons, List.length_map]
      generalize ((u' + 1) :: v :: E).sum = S
      generalize later _ = P
      rw [Nat.mul_add (js.length + 1), Nat.mul_comm (x + 2), Nat.add_mul (js.length + 1) 1 S]
      omega
    rw [e]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at h3 ⊢
    exact h3
  | _, _, [], h, _ => by simp at h
  | _, _, [_], h, _ => by simp at h

/-- The start of a cycle, up to the first boundary shape: three blocks are on the right. -/
theorem start_bound (a b c j n : Nat) (L : Tape) :
    ReachGe trans (startC (2 * n + 5) (blk (a + 2) (blk (b + 1) (blk (c + 1) (blk (j + 1) L)))))
      (boundL [c + 2, b + 2, a + 3] (half j L) (term (2 * n + 5))) (24 * (2 * (a + 2) + (b + 1))) := by
  have ec : ctr (2 * n + 5) = rep (n + 2) [false, false, true, false, false, true] (cons false (cons false (cons true blank))) := by
    unfold ctr
    rw [show 2 * n + 5 = 2 * (n + 2) + 1 by omega, rep_add, rep_double_word]; rfl
  have h1 := startup_trip c j b n a L
  have h2 := first_bound c (half j L) (rep (b + 2) [false, false, true, false, false, true]
    (ent (a + 3) (term (2 * n + 5))))
  have e1 : startC (2 * n + 5) (blk (a + 2) (blk (b + 1) (blk (c + 1) (blk (j + 1) L)))) =
      ⟨app [true, true, true, false, true, true, false, true, true]
        (rep (a + 1) [false, true, true, false, true, true] (app [false, true, true, true]
        (rep (b + 1) [false, true, true, false, true, true] (app [false, true, true, true]
        (rep (c + 1) [false, true, true, false, true, true] (app [false, true, true, true]
        (rep (j + 1) [false, true, true, false, true, true] (app [false, true, true, true] L)))))))),
       cons false (cons true (rep (n + 2) [false, false, true, false, false, true] (cons false (cons false (cons true blank))))), .B⟩ := by
    unfold startC term
    rw [ec]
    simp only [blk, rep_succ, app_cons, app_nil]
  have e2 : tripStart (c + 1) (b + 1) (a + 2) [] (app [false, true, true] (rep j [false, true, true, false, true, true] (app [false, true, true, true] L)))
        (rep (n + 2) [false, false, true, false, false, true] (cons false (cons false (cons true blank)))) =
      ⟨cons true (cons true (half j L)), cons false (cons true (rep (c + 1) [false, false, true, false, false, true]
        (cons false (cons false (cons true (cons false (cons false (cons false (cons true
          (rep (b + 2) [false, false, true, false, false, true] (ent (a + 3) (term (2 * n + 5))))))))))))), .B⟩ := by
    unfold tripStart half ent term
    rw [ec]
    simp only [fE, sq_nil, rot001, rot011, rep_succ, app_cons, app_nil]
  rw [e1]
  rw [e2] at h1
  refine ReachGe.trans trans (b := 0) (ReachGe.of (n := 24 * (2 * (a + 2) + (b + 1))) h1 (by omega)) (ReachGe.of (k := 12 * c + 26) (h2.trans ?_) (Nat.zero_le _))
  unfold boundL bound entries entries
  simp only [rot001, rep_succ, app_cons, app_nil]

theorem later_mono : ∀ (l : List Nat), later (l.map (· + 1)) ≤ later (l.map (· + 2))
  | [] => Nat.le_refl _
  | a :: l => by
    have h := later_mono l
    have h2 : (a + 1) * l.length ≤ (a + 2) * l.length := Nat.mul_le_mul_right _ (by omega)
    simp only [List.map_cons, later, List.length_map]
    omega

/-- **From the start of a cycle to the block `p`**: every block before it is on the right, two `001` longer. -/
theorem arrive (a b c m : Nat) (js : List Nat) (x p : Nat) (L : Tape) (hm : m % 2 = 1) (h3 : 3 ≤ m + 2 * js.length) :
    ReachGe trans (startC (m + 2 * (js.length + 1)) (blks ((a + 2) :: (b + 1) :: (c + 1) :: (x + 1) :: js.map (· + 1)) (blk (p + 1) L)))
      (boundL (((x :: js).map (· + 2)).reverse ++ [c + 2, b + 2, a + 3]) (half p L) (term m))
      (24 * later ((a + 2) :: (b + 1) :: (c + 1) :: (x + 1) :: js.map (· + 1))) := by
  obtain ⟨n, hn⟩ : ∃ n, m + 2 * (js.length + 1) = 2 * n + 5 := ⟨(m + 2 * js.length - 3) / 2, by omega⟩
  have h1 := start_bound a b c x n (blks (js.map (· + 1)) (blk (p + 1) L))
  rw [← hn] at h1
  have h2 := convs p L m js x [c + 2, b + 2, a + 3] (by simp) (by simp)
  refine ReachGe.mono trans (ReachGe.trans trans h1 h2) ?_
  rw [← Nat.mul_add]
  refine Nat.mul_le_mul_left 24 ?_
  have hl : later ((x + 1) :: js.map (· + 1)) ≤ later ((x :: js).map (· + 2)) := later_mono (x :: js)
  generalize later ((x :: js).map (· + 2)) = P at hl ⊢
  simp only [later, List.length_cons, List.length_map, List.sum_cons, List.sum_nil] at hl ⊢
  generalize js.length = k at hl ⊢
  generalize (x + 1) * k + later (js.map (· + 1)) = Q at hl ⊢
  have e1 : (k + 1) * (c + 2 + (b + 2 + (a + 3 + 0))) = (k + 1) * (c + 1) + (k + 1) * (b + 1) + (k + 1) * (a + 2) + 3 * (k + 1) := by
    simp only [Nat.mul_add, Nat.add_mul]; omega
  have e2 : (a + 2) * (k + 1 + 1 + 1) = (k + 1) * (a + 2) + 2 * (a + 2) := by
    rw [Nat.mul_comm (a + 2), Nat.add_assoc (k + 1), Nat.add_mul]
  have e3 : (b + 1) * (k + 1 + 1) = (k + 1) * (b + 1) + (b + 1) := by
    rw [Nat.mul_comm (b + 1), Nat.add_mul (k + 1), Nat.one_mul]
  have e4 : (c + 1) * (k + 1) = (k + 1) * (c + 1) := Nat.mul_comm _ _
  rw [e1, e2, e3, e4]
  omega

/-! ## The end of a cycle -/

/-- **The round that finds the counter empty**: like `round`, and the terminator is gone. -/
theorem round_zero : ∀ (E : List Nat) (u v : Nat) (L : Tape), lastOk v E →
    ∃ k, 0 < k ∧ steps k (bound u v L (entries E (term 0))) = some (onLeft L (ent u (ent v (entries E blank))) .C)
  | [], u, 0, L, h => absurd h (Nat.lt_irrefl 0)
  | [], u, v + 1, L, _ => by
    have h1 := term_empty_gen u v L
    refine ⟨12 * u + 24 * v + 36 + 1, by omega, steps_seq trans h1 ?_⟩
    rfl
  | w :: E, u, v, L, h => by
    have h1 := shift_gen u v w L (entries E (term 0))
    obtain ⟨k, hk, h2⟩ := round_zero E v w (rep u [false, true, true, false, true, true] (app [false, true, true, true] L)) h
    exact ⟨_, by omega, steps_seq trans (steps_seq trans h1 h2) (leftC_entry u L _)⟩

/-- **The end of a cycle**: with neither terminator nor counter behind the list, all runs but the last two become
blocks on the left, and the last two the new counter. -/
theorem finishC (y z : Nat) : ∀ (l : List Nat) (L : Tape),
    ReachGe trans (boundL (l ++ [y, z + 1]) L blank) (startC (8 * y + 2 * z + 5) (blks l.reverse L)) 1
  | [], L => by
    obtain ⟨n, hn, h⟩ := transfer_end_gen y z L
    exact ReachGe.of h hn
  | [u], L => by
    have h1 := shift_gen u y (z + 1) L blank
    obtain ⟨n, hn, h2⟩ := transfer_end_gen y z (blk u L)
    exact ⟨_, by omega, steps_seq trans h1 h2⟩
  | u :: v :: l, L => by
    obtain ⟨w, E, hE⟩ : ∃ w E, l ++ [y, z + 1] = w :: E := by cases l <;> exact ⟨_, _, rfl⟩
    have h1 := shift_gen u v w L (entries E blank)
    have h2 := finishC y z (v :: l) (blk u L)
    simp only [List.cons_append, hE] at h2 ⊢
    have h3 := ReachGe.trans trans (ReachGe.of h1 (Nat.zero_le _)) h2
    have e : blks (v :: l).reverse (blk u L) = blks (u :: v :: l).reverse L := by
      rw [List.reverse_cons (a := u)]
      generalize (v :: l).reverse = r
      induction r with
      | nil => rfl
      | cons a r ih => show blk a _ = blk a _; rw [ih]; rfl
    rw [e] at h3
    exact ReachGe.mono trans h3 (by omega)

end H29687

#print axioms H29687.arrive
#print axioms H29687.finishC
