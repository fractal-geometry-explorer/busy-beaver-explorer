import Count
import Formula

/-!
# The counted pass map, fast

`passesC` (`Count.lean`) takes one step for each word `0 1 1`, so a pass costs as much as the tape is wide.  Here the words to the
right are kept run by run (`WR`: a number of copies and the word), and the loop over the words `0 1 1` (`tail_iter` in
`Formula.lean`) is done in one step with its exact step count (`tail_iterC`).  A pass then takes a handful of steps however long
the blocks are: `run_sound` turns one evaluation into "the machine makes `N` steps from blank tape".  Kernel only, except for the
evaluation itself (`FastRun.lean`).
-/

namespace BB6c

open TM

/-! ## Words run by run -/

/-- Words to the right: how many copies, of which word. -/
abbrev WR := List (Nat × Nat)

def wd : WR → List Nat
  | [] => []
  | (m, v) :: W => List.replicate m v ++ wd W

theorem repl_add (a b v : Nat) : List.replicate (a + b) v = List.replicate a v ++ List.replicate b v :=
  List.replicate_append_replicate.symm

/-- `m` words `v` in front. -/
def pushm (m v : Nat) : WR → WR
  | (m', v') :: W => if v = v' then (m + m', v) :: W else (m, v) :: (m', v') :: W
  | [] => [(m, v)]

theorem wd_pushm (m v : Nat) (W : WR) : wd (pushm m v W) = List.replicate m v ++ wd W := by
  unfold pushm
  split
  · split
    · rename_i h; subst h; simp only [wd, repl_add, List.append_assoc]
    · rfl
  · rfl

theorem wd_push (v : Nat) (W : WR) : wd (pushm 1 v W) = v :: wd W := wd_pushm 1 v W

/-- The words of `tw a j k` in front of `W`. -/
def twR (a j k : Nat) (W : WR) : WR := if j = 0 then pushm 1 (a + k) W else pushm 1 a (pushm (j - 1) 2 (pushm 1 (2 + k) W))

theorem tw_two_app (k : Nat) (V : List Nat) : ∀ j, tw 2 j k ++ V = List.replicate j 2 ++ (2 + k) :: V
  | 0 => rfl
  | j + 1 => by show 2 :: (tw 2 j k ++ V) = _; rw [tw_two_app k V j]; rfl

theorem wd_twR (a j k : Nat) (W : WR) : wd (twR a j k W) = tw a j k ++ wd W := by
  unfold twR
  cases j with
  | zero => simp only [ite_true, wd_push]; rfl
  | succ j =>
    rw [ite_eq_right (by omega), wd_push, wd_pushm, wd_push, Nat.add_sub_cancel]
    show _ = a :: (tw 2 j k ++ wd W); rw [tw_two_app]

/-- The first word and the rest. -/
def pop : WR → Option (Nat × WR)
  | (m + 1, v) :: W => some (v, if m = 0 then W else (m, v) :: W)
  | _ => none

theorem wd_pop {W W' : WR} {k : Nat} (h : pop W = some (k, W')) : wd W = k :: wd W' := by
  unfold pop at h
  split at h
  · rename_i m v W₀; cases h
    split
    · rename_i h; subst h; rfl
    · rfl
  · cases h

/-! ## The loop over the words `0 1 1`, counted -/

theorem tail_twoC (a b : Nat) (M W : List Nat) :
    steps (10 * a + 18) (enc ⟨.A, 0, a :: b :: M, 2 :: 2 :: W⟩) = some (enc ⟨.A, 0, (a + 4) :: (b + 2) :: M, W⟩) := by
  have h₁ := c_a_tok 1 (a :: b :: M) (2 :: W)
  have h₂ := c_b_one 0 0 2 (a :: b :: M) W
  have h₃ := c_b_zero a 0 (b :: M) (tw 1 0 2 ++ W)
  have h₄ := c_c_move 3 (b :: M) W a
  have h₅ : steps 4 (enc ⟨.C, 0, 0 :: b :: M, 1 :: (3 + a) :: W⟩) = some (enc ⟨.F, 0, 0 :: (b + 2) :: M, (3 + a) :: W⟩) :=
    astepC'_sound (o := .go _) rfl
  have h₆ := c_f_tok (3 + a) 0 ((b + 2) :: M) W
  rw [show 0 + (3 + a) + 1 = a + 4 by omega] at h₆
  exact steps_congr trans (by omega) (steps_seq trans h₁ (steps_seq trans h₂ (steps_seq trans h₃ (steps_seq trans h₄
    (steps_seq trans h₅ h₆)))))

/-- `i` rounds of the loop. -/
theorem tail_iterC (M W : List Nat) : ∀ (i a b : Nat),
    steps (18 * i + 10 * (a * i) + 20 * (i * (i - 1))) (enc ⟨.A, 0, a :: b :: M, twos (2 * i) ++ W⟩) =
      some (enc ⟨.A, 0, (a + 4 * i) :: (b + 2 * i) :: M, W⟩)
  | 0, a, b => by simp only [Nat.mul_zero, Nat.zero_mul]; rfl
  | i + 1, a, b => by
    have h := steps_seq trans (tail_twoC a b M (twos (2 * i) ++ W)) (tail_iterC M W i (a + 4) (b + 2))
    rw [show a + 4 + 4 * i = a + 4 * (i + 1) by omega, show b + 2 + 2 * i = b + 2 * (i + 1) by omega] at h
    have e : twos (2 * (i + 1)) ++ W = 2 :: 2 :: (twos (2 * i) ++ W) := by
      simp [twos, show 2 * (i + 1) = 2 * i + 1 + 1 by omega, List.replicate_succ]
    rw [e]
    refine steps_congr trans ?_ h
    cases i with
    | zero => omega
    | succ i => simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul]; omega

/-! ## One step -/

structure RCfg where
  q : St
  h : Nat
  L : List Nat
  W : WR

inductive ROut
  | go (c : RCfg)
  | pass (ls : List Nat) (n : Nat)
  | halt

def RCfg.den (c : RCfg) : ACfg := ⟨c.q, c.h, c.L, wd c.W⟩

def ROut.den : ROut → Out
  | .go c => .go c.den
  | .pass ls n => .pass ls n
  | .halt => .halt

/-- `bstepC` on runs of words. -/
def rB (n c d : Nat) (M : List Nat) (k : Nat) (W : WR) : ROut × Nat :=
  if n % 3 = 1 then (.go ⟨.B, 0, c :: d :: M, pushm 1 0 (twR 1 (n / 3) k W)⟩, 7 * (n / 3) + 2)
  else if n = 2 then (.go ⟨.E, k + 1, (c + 3) :: d :: M, W⟩, 6)
  else if n % 3 = 2 then (.go ⟨.E, 1, (c + 3) :: d :: M, twR 2 (n / 3 - 1) k W⟩, 7 * (n / 3 - 1) + 13)
  else if k = 0 then (.go ⟨.C, 0, c :: d :: M, twR 1 (n / 3) 0 W⟩, 7 * (n / 3) + 1)
  else if n = 0 then (.go ⟨.C, 0, c :: d :: M, pushm 1 (k + 1) W⟩, 1)
  else if n = 3 then (.go ⟨.A, k + 1, (c + 2) :: (d + 2) :: M, W⟩, 10 * c + 7 * 0 + 14)
  else (.go ⟨.A, 1, (c + 2) :: (d + 2) :: M, twR 2 (n / 3 - 2) k W⟩, 10 * c + 7 * (n / 3 - 2 + 1) + 14)

theorem rB_eq (n c d : Nat) (M : List Nat) (k : Nat) (W : WR) :
    bstepC n c d M k (wd W) = some ((rB n c d M k W).1.den, (rB n c d M k W).2) := by
  unfold bstepC rB
  split
  · simp only [ROut.den, RCfg.den, wd_push, wd_twR]
  split
  · rfl
  split
  · simp only [ROut.den, RCfg.den, wd_twR]
  split
  · simp only [ROut.den, RCfg.den, wd_twR]
  split
  · simp only [ROut.den, RCfg.den, wd_push]
  split
  · rfl
  · simp only [ROut.den, RCfg.den, wd_twR]

/-- The states D (`e = 0`) and E (`e = 1`) at a word. -/
def rDE (e a : Nat) (M : List Nat) (k : Nat) (W : WR) : Option (ROut × Nat) :=
  match k with
  | 0 => none
  | 1 => some (.go ⟨.D, 0, (a + 2 + e) :: M, W⟩, 2 + e)
  | 2 => some (.go ⟨.F, 0, 0 :: (a + 2 + e) :: M, W⟩, 3 + e)
  | k + 3 => some (.go ⟨.B, 0, 1 :: zs k ((a + 2 + e) :: M), W⟩, 3 * k + 4 + e)

/-- The state C at a word. -/
def rC (c d : Nat) (M : List Nat) (k : Nat) (W : WR) : Option (ROut × Nat) :=
  match c with
  | 0 =>
    match k with
    | 0 => none
    | 1 => some (.go ⟨.F, 0, 0 :: (d + 2) :: M, W⟩, 4)
    | k + 2 => some (.go ⟨.B, 0, 1 :: zs k ((d + 2) :: M), W⟩, 3 * k + 5)
  | c + 1 =>
    if k = 1 then
      match pop W with
      | some (k', W') => some (.go ⟨.C, 0, 0 :: d :: M, pushm 1 1 (pushm 1 (k' + c + 1) W')⟩, 9 * (c + 1))
      | none => none
    else some (.go ⟨.B, 0, 1 :: zs k (c :: d :: M), W⟩, 3 * k + 3)

theorem rC_sound {c d k s : Nat} {M : List Nat} {W : WR} {r : ROut} (e : rC c d M k W = some (r, s)) :
    LeadsIn (enc ⟨.C, 0, c :: d :: M, k :: wd W⟩) s r.den := by
  unfold rC at e
  split at e
  · split at e
    · cases e
    · cases e; exact astepC'_sound rfl
    · cases e; exact astepC'_sound rfl
  · split at e
    · rename_i hk; subst hk
      split at e
      · rename_i h; cases e; rw [wd_pop h]
        refine astepC'_sound ?_
        simp only [ROut.den, RCfg.den, wd_push]; rfl
      · cases e
    · cases e; exact c_c_tok _ _ _ _

/-- One step, for at least four blocks. -/
def rstep' : St → Nat → List Nat → WR → Option (ROut × Nat)
  | .A, h + 1, a :: M, W => some (.go ⟨.A, 0, (a + h + 1) :: M, W⟩, h + 1)
  | .A, 0, (n + 1) :: M, [] => some (.pass M n, 3)
  | .A, 0, a :: b :: M, (m, v) :: W =>
    if v = 2 ∧ 2 ≤ m then
      let i := m / 2
      some (.go ⟨.A, 0, (a + 4 * i) :: (b + 2 * i) :: M, if m % 2 = 0 then W else (1, 2) :: W⟩,
        18 * i + 10 * (a * i) + 20 * (i * (i - 1)))
    else match pop ((m, v) :: W) with
      | some (k + 1, W') => some (.go ⟨.B, 0, 1 :: zs k (a :: b :: M), W'⟩, 3 * k + 4)
      | _ => none
  | .D, 0, _, [] => some (.halt, 1)
  | .D, 0, a :: M, w :: W =>
    match pop (w :: W) with
    | some (k, W') => rDE 0 a M k W'
    | none => none
  | .E, 1, _, [] => some (.halt, 2)
  | .E, 1, a :: M, w :: W =>
    match pop (w :: W) with
    | some (k, W') => rDE 1 a M k W'
    | none => none
  | .F, 0, a :: M, [] => some (.pass M a, 1 + 3)
  | .F, 0, a :: M, w :: W =>
    match pop (w :: W) with
    | some (k, W') => some (.go ⟨.A, 0, (a + k + 1) :: M, W'⟩, k + 1)
    | none => none
  | .C, 0, c :: d :: M, W =>
    match pop W with
    | none => none
    | some (k, W') => rC c d M k W'
  | .B, 0, 1 :: 0 :: y :: x :: M, [] => some (.pass ((x + 2) :: M) (y + 1), 10 * y + 12)
  | .B, 0, n :: c :: d :: M, W =>
    match pop W with
    | some (k, W') => some (rB n c d M k W')
    | none => none
  | _, _, _, _ => none

theorem rDE_ok0 {a k s : Nat} {M : List Nat} {W : WR} {r : ROut} (e : rDE 0 a M k W = some (r, s)) :
    astepC' .D 0 (a :: M) (k :: wd W) = some (r.den, s) := by
  unfold rDE at e; split at e <;> cases e <;> rfl

theorem rDE_ok1 {a k s : Nat} {M : List Nat} {W : WR} {r : ROut} (e : rDE 1 a M k W = some (r, s)) :
    astepC' .E 1 (a :: M) (k :: wd W) = some (r.den, s) := by
  unfold rDE at e; split at e <;> cases e <;> rfl

theorem rstep'_sound {q : St} {h : Nat} {L : List Nat} {W : WR} {r : ROut} {s : Nat} (e : rstep' q h L W = some (r, s)) :
    LeadsIn (enc ⟨q, h, L, wd W⟩) s r.den := by
  unfold rstep' at e
  split at e
  · cases e; exact astepC'_sound rfl
  · cases e; exact astepC'_sound rfl
  · rename_i a b M m v W
    split at e
    · rename_i hv; obtain ⟨rfl, _⟩ := hv; cases e
      have h := tail_iterC M (wd (if m % 2 = 0 then W else (1, 2) :: W)) (m / 2) a b
      have e₂ : wd ((m, 2) :: W) = twos (2 * (m / 2)) ++ wd (if m % 2 = 0 then W else (1, 2) :: W) := by
        split
        · rw [show 2 * (m / 2) = m by omega]; rfl
        · have : m = 2 * (m / 2) + 1 := by omega
          show List.replicate m 2 ++ wd W = _
          rw [this, repl_add, List.append_assoc]
          rw [show 2 * ((2 * (m / 2) + 1) / 2) = 2 * (m / 2) by omega]; rfl
      rw [e₂]; exact h
    · split at e
      · rename_i h; cases e; rw [wd_pop h]; exact astepC'_sound (by cases a <;> rfl)
      · cases e
  · cases e; exact astepC'_sound rfl
  · split at e
    · rename_i h; rw [wd_pop h]; exact astepC'_sound (rDE_ok0 e)
    · cases e
  · cases e; exact astepC'_sound rfl
  · split at e
    · rename_i h; rw [wd_pop h]; exact astepC'_sound (rDE_ok1 e)
    · cases e
  · cases e; exact astepC'_sound rfl
  · split at e
    · rename_i h; cases e; rw [wd_pop h]; exact astepC'_sound rfl
    · cases e
  · split at e
    · cases e
    rename_i h; rw [wd_pop h]; exact rC_sound e
  · cases e; exact astepC'_sound rfl
  · split at e
    · rename_i h
      rw [wd_pop h]; refine bstepC_sound ((rB_eq ..).trans ?_)
      rw [Option.some.inj e]
    · cases e
  · cases e

/-! ## Whole passes -/

/-- At least four blocks. -/
def p4 : List Nat → List Nat
  | a :: b :: c :: d :: M => a :: b :: c :: d :: M
  | L => pad 4 L

theorem lt_p4 (L : List Nat) : lt (p4 L) = lt L := by
  unfold p4; split
  · rfl
  · exact lt_pad 4 _

/-- The block machine to the end of the pass, `s` steps already counted. -/
def rrun : Nat → St → Nat → List Nat → WR → Nat → Option (List Nat × Nat × Nat)
  | 0, _, _, _, _, _ => none
  | f + 1, q, h, L, W, s =>
    match rstep' q h (p4 L) W with
    | some (.go ⟨q', h', L', W'⟩, t) => rrun f q' h' L' W' (s + t)
    | some (.pass ls n, t) => some (ls, n, s + t)
    | _ => none

theorem rrun_sound {x : Config} : ∀ (f : Nat) {q : St} {h : Nat} {L : List Nat} {W : WR} {s : Nat} {ls : List Nat} {n s' : Nat},
    steps s x = some (enc ⟨q, h, L, wd W⟩) → rrun f q h L W s = some (ls, n, s') → steps s' x = some (K ls n)
  | 0, _, _, _, _, _, _, _, _, _, e => by cases e
  | f + 1, q, h, L, W, s, ls, n, s', hx, e => by
    have e₀ : enc ⟨q, h, L, wd W⟩ = enc ⟨q, h, p4 L, wd W⟩ := by unfold enc; rw [lt_p4]
    rw [e₀] at hx
    unfold rrun at e
    split at e
    · rename_i h₁; exact rrun_sound f (steps_seq trans hx (rstep'_sound h₁)) e
    · rename_i h₁; cases e; exact steps_seq trans hx (rstep'_sound h₁)
    · cases e

/-- `aph` in closed form. -/
def aphF (t y : Nat) : Nat := t * (10 * y + 18) + 20 * (t * (t - 1))

theorem aph_eq : ∀ t y, aph t y = aphF t y
  | 0, y => by simp only [aph, aphF, Nat.zero_mul]
  | t + 1, y => by
    rw [aph, aph_eq t]
    cases t with
    | zero => simp only [aphF]; omega
    | succ t => simp only [aphF, Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul]; omega

def kdF (c t : Nat) : Nat :=
  if t = 0 then 10 * c + 24 + (10 * (c + 3) + 15)
  else 10 * c + 14 * t + 24 + (10 * (c + 3) + 21) + aphF (t - 1) (c + 7) + (10 * (c + 7 + 4 * (t - 1)) + 12)

theorem kd_eq (c : Nat) : ∀ t, kdCost c t = kdF c t
  | 0 => rfl
  | t + 1 => by rw [kdCost, kdF, ite_eq_right (by omega), aph_eq]; rfl

/-- One pass, `S` steps already counted: `nextC` with the closed forms, or the block machine on runs of words. -/
def passF (ls : List Nat) (n S : Nat) : Option (List Nat × Nat × Nat) :=
  let r := n % 6
  if n = 0 then none
  else if n = 3 then some ((ls.headD 0 + 6) :: ls.tail, 0, S + 19)
  else if r = 3 then
    let t := (n - 9) / 6
    some ((ls.headD 0 + 2 * t + 8) :: ls.tail, 4 * t + 4, S + (14 * t + 32 + aphF t 3 + (7 + (10 * (3 + 4 * t) + 12))))
  else if r = 0 then
    let t := (n - 6) / 6
    some ((ls.headD 0 + 2 * t + 6) :: ls.tail, 4 * t + 2, S + (14 * t + 24 + 1 + aphF t 3 + 3))
  else if r = 1 then
    let t := n / 6
    let x := ls.headD 0
    some ((ls.tail.headD 0 + 2 * t + 2) :: ls.tail.tail, x + 4 * t + 2, S + (10 * x + 14 * t + 12 + 1 + aphF t (x + 3) + 3))
  else if r = 4 then
    let t := n / 6
    let x := ls.headD 0
    some ((ls.tail.headD 0 + 2 * t + 4) :: ls.tail.tail, x + 4 * t + 4, S + kdF x t)
  else rrun 1000000 .B 0 (pad 1 ls) [(1, 0), (1, 1), (n / 3 + 1, 2)] (S + (7 * (n / 3) + 7))

theorem passF_sound {x : Config} {ls ls' : List Nat} {n n' S S' : Nat} (hx : steps S x = some (K ls n))
    (e : passF ls n S = some (ls', n', S')) : steps S' x = some (K ls' n') := by
  have key : ∀ {l : List Nat} {m s : Nat}, nextC ls n = some (l, m, s) → some (l, m, S + s) = some (ls', n', S') →
      steps S' x = some (K ls' n') := by
    intro l m s h h'; cases h'; exact steps_seq trans hx (nextC_sound h)
  unfold passF at e
  dsimp only at e
  split at e
  · cases e
  split at e
  · rename_i h; refine key ?_ e; simp only [nextC, h, ite_true]
  split at e
  · rename_i h₀ h₁ h; refine key ?_ e; simp only [nextC, h₁, h, ite_true, ite_false, aph_eq]
  split at e
  · rename_i h₀ h₁ _ h; refine key ?_ e
    simp only [nextC, h₁, h, Nat.pos_of_ne_zero h₀, true_and, ite_true, ite_false, aph_eq]; rfl
  split at e
  · rename_i h₀ h₁ _ _ h; refine key ?_ e; simp only [nextC, h₁, h, ite_true, ite_false, aph_eq]; rfl
  split at e
  · rename_i h₀ h₁ _ _ _ h; refine key ?_ e; simp only [nextC, h₁, h, ite_true, ite_false, kd_eq]; rfl
  · obtain ⟨j, rfl⟩ : ∃ j, n = 3 * j + 2 := ⟨n / 3, by omega⟩
    rw [show (3 * j + 2) / 3 = j by omega] at e
    refine rrun_sound _ (steps_seq trans hx ?_) e
    rw [K_pad1]
    have h := c_k_start (ls.headD 0) j ls.tail
    rw [tw_two] at h
    have : wd [(1, 0), (1, 1), (j + 1, 2)] = 0 :: 1 :: twos (j + 1) := by
      show [0] ++ ([1] ++ (List.replicate (j + 1) 2 ++ [])) = _; rw [List.append_nil]; rfl
    rw [this]; exact h

/-- `p` passes. -/
def runF : Nat → List Nat → Nat → Nat → Option (List Nat × Nat × Nat)
  | 0, ls, n, S => some (ls, n, S)
  | p + 1, ls, n, S =>
    match passF ls n S with
    | some (ls', n', S') => runF p ls' n' S'
    | none => none

theorem runF_sound {x : Config} : ∀ (p : Nat) {ls ls' : List Nat} {n n' S S' : Nat}, steps S x = some (K ls n) →
    runF p ls n S = some (ls', n', S') → steps S' x = some (K ls' n')
  | 0, _, _, _, _, _, _, hx, e => by cases e; exact hx
  | p + 1, _, _, _, _, _, _, hx, e => by
    unfold runF at e
    split at e
    · rename_i h; exact runF_sound p (passF_sound hx h) e
    · cases e

/-- `p` passes from the fourth pass start take the run from blank tape past step `N`. -/
def farF (p N : Nat) : Bool :=
  match runF p [10] 2 186 with
  | some (_, _, S) => decide (N ≤ S)
  | none => false

/-- **One evaluation gives a run from blank tape.** -/
theorem farF_sound {p N : Nat} (h : farF p N = true) : ∃ c, steps N init = some c := by
  unfold farF at h
  split at h
  · rename_i S e
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (of_decide_eq_true h)
    exact steps_le trans (runF_sound p blank_passesC e)
  · cases h

end BB6c
