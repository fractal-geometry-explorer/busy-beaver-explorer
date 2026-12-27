import Era

/-!
# 1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB: running the counter by whole periods of its low bits

The definitions and lemmas behind `Bound.lean` (which has the overview): a floor on the steps of each tick
(`tick_ge`, `era_reach_ge`, `tb_eq`), the counter split into low and high bits (`iter_split`, `lowrun_split`), and
the periods of the low bits (`per`, `per_sound`). In a module of its own so that `check_bound.sh` can compile it
for the long evaluation in `Bound.lean`.
-/

namespace H6741

open TM

/-! ## Reaching with a floor on the number of steps -/

/-- `c` reaches `c'` in at least `m` steps (and does not halt on the way). -/
def ReachGe (c c' : Config) (m : Nat) : Prop := ∃ n, m ≤ n ∧ steps n c = some c'

theorem ReachGe.trans {c c' c'' : Config} {a b : Nat} (h₁ : ReachGe c c' a) (h₂ : ReachGe c' c'' b) :
    ReachGe c c'' (a + b) := by
  obtain ⟨n, hn, h⟩ := h₁
  obtain ⟨n', hn', h'⟩ := h₂
  exact ⟨n + n', by omega, steps_seq H6741.trans h h'⟩

theorem ReachGe.of_reach {c c' : Config} (h : Reach c c') : ReachGe c c' 0 := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, Nat.zero_le _, h⟩

theorem ReachGe.of_steps {n : Nat} {c c' : Config} (h : steps n c = some c') : ReachGe c c' n := ⟨n, Nat.le_refl _, h⟩

theorem ReachGe.mono {c c' : Config} {a b : Nat} (h : ReachGe c c' a) (hb : b ≤ a) : ReachGe c c' b := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, by omega, h⟩

/-- The first turn of a tick runs back over the block of ones: at least `6n` steps. -/
theorem turn_odd_in_ge (n : Nat) (W : Tape) : ReachGe (TA W (6 * n + 1)) (arrive W (Mid n) .F) (6 * n) := by
  have e1 : ones (6 * n + 1) (cons false W) = cons true (rep (3 * n) [true, true] (cons false W)) := by
    rw [rep2_ones, show 6 * n + 1 = 2 * (3 * n) + 1 by omega, ones_succ]
  have s1 : steps 1 (TA W (6 * n + 1)) =
      some ⟨rep (3 * n) [true, true] (cons false W), app [true] (cons true blank), .A⟩ := by
    unfold TA; rw [e1]; rfl
  have s2 := run_left_A (3 * n) (cons false W) (cons true blank)
  have s3 : steps 2 ⟨cons false W, app [true] (rep (3 * n) [true, true] (cons true blank)), .A⟩ =
      some (arrive W (Mid n) .F) := rfl
  exact ((ReachGe.of_steps s1).trans ((ReachGe.of_steps s2).trans (ReachGe.of_steps s3))).mono (by omega)

/-- One tick from the turnaround with `6n + 1` ones takes at least `6n` steps. -/
theorem tick_ge (n : Nat) (ws ws' : List Bool) (h : wtr ws .F = (ws', none)) :
    ReachGe (TA (wt ws blank) (6 * n + 1)) (TA (wt ws' blank) (6 * (n + 1) + 1)) (6 * n) := by
  have h1 := turn_odd_in_ge n (wt ws blank)
  have h2 := word_signal ws .F blank (Mid n)
  rw [h] at h2
  have h3 := turn_odd_out n (wt ws' blank)
  have h4 := turn_even n (wt ws' blank)
  rw [show 6 * (n + 1) + 1 = 6 * n + 7 by omega]
  exact (h1.trans (ReachGe.of_reach (h2.trans (h3.trans h4)))).mono (by omega)

/-- The floor for `k` ticks from the turnaround with `6n + 1` ones. -/
def tb : Nat → Nat → Nat
  | _, 0 => 0
  | n, k + 1 => 6 * n + tb (n + 1) k

theorem tb_eq : ∀ k n, tb n k + 3 * k = 6 * n * k + 3 * k * k := by
  intro k
  induction k with
  | zero => intro n; simp [tb]
  | succ k ih =>
    intro n
    have := ih (n + 1)
    simp only [tb]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at this ⊢
    omega

/-- `era_reach` with the floor on the steps. -/
theorem era_reach_ge (k : Nat) : ∀ (n : Nat) (ws ws' : List Bool), iter k ws = some ws' →
    ReachGe (TA (wt ws blank) (6 * n + 1)) (TA (wt ws' blank) (6 * (n + k) + 1)) (tb n k) := by
  induction k with
  | zero => intro n ws ws' h; simp [iter] at h; subst h; exact ⟨0, Nat.le_refl _, rfl⟩
  | succ k ih =>
    intro n ws ws' h
    simp only [iter] at h
    cases hw : wtr ws .F with
    | mk w₁ o =>
      rw [hw] at h
      cases o with
      | some _ => cases h
      | none =>
        have := (tick_ge n ws w₁ hw).trans (ih (n + 1) w₁ ws' h)
        rwa [show n + 1 + k = n + (k + 1) by omega] at this

attribute [irreducible] tb

/-- The era starts after exactly 1,081,420 steps. -/
theorem era_start_ge : ReachGe init (TA (wt era0 blank) (6 * 1 + 1)) 1081420 := by
  have h := blank_reaches trans era_start_f
  refine ⟨1081420, Nat.le_refl _, ?_⟩
  show TM.steps trans 1081420 (blankCfg St.A) = _
  rw [h]
  unfold TA FCfg.toCfg
  rw [ones_eq, wt_eq]
  rfl

/-! ## Splitting the counter into low and high bits -/

/-- Signals fed into a word one after the other; `none` if one leaves its top. -/
def feed : List Bool → List Sig → Option (List Bool)
  | ws, [] => some ws
  | ws, s :: u =>
    match wtr ws s with
    | (ws', none) => feed ws' u
    | (_, some _) => none

/-- Signals fed into a word, collecting the ones that leave its top. -/
def feedC : List Bool → List Sig → List Bool × List Sig
  | ws, [] => (ws, [])
  | ws, s :: u => ((feedC (wtr ws s).1 u).1, (wtr ws s).2.toList ++ (feedC (wtr ws s).1 u).2)

/-- The same with an accumulator (the form that is run). -/
def feedAcc : List Bool → List Sig → List Sig → List Bool × List Sig
  | ws, [], acc => (ws, acc.reverse)
  | ws, s :: u, acc =>
    match wtr ws s with
    | (ws', none) => feedAcc ws' u acc
    | (ws', some o) => feedAcc ws' u (o :: acc)

theorem feedAcc_eq : ∀ (u : List Sig) (ws : List Bool) (acc : List Sig),
    feedAcc ws u acc = ((feedC ws u).1, acc.reverse ++ (feedC ws u).2) := by
  intro u
  induction u with
  | nil => intro ws acc; simp [feedAcc, feedC]
  | cons s u ih =>
    intro ws acc
    simp only [feedAcc, feedC]
    cases hw : wtr ws s with
    | mk ws' o =>
      cases o with
      | none => simp [ih]
      | some o => simp [ih]

/-- The low bits on their own: `k` ticks, and the signals that leave their top. -/
def lowrun : Nat → List Bool → List Bool × List Sig
  | 0, lo => (lo, [])
  | k + 1, lo => ((lowrun k (wtr lo .F).1).1, (wtr lo .F).2.toList ++ (lowrun k (wtr lo .F).1).2)

theorem wtr_append (lo hi : List Bool) (s : Sig) :
    wtr (lo ++ hi) s = match wtr lo s with
      | (lo', none) => (lo' ++ hi, none)
      | (lo', some s') => (lo' ++ (wtr hi s').1, (wtr hi s').2) := by
  induction lo generalizing s with
  | nil => simp [wtr]
  | cons b lo ih =>
    simp only [List.cons_append, wtr]
    cases hb : blk b s with
    | mk b' o =>
      cases o with
      | none => rfl
      | some s₁ =>
        dsimp only
        rw [ih s₁]
        cases wtr lo s₁ with
        | mk lo' o' => cases o' <;> rfl

theorem feed_append : ∀ (u v : List Sig) (ws : List Bool), feed ws (u ++ v) = (feed ws u).bind (fun w => feed w v) := by
  intro u
  induction u with
  | nil => intro v ws; rfl
  | cons s u ih =>
    intro v ws
    simp only [List.cons_append, feed]
    cases wtr ws s with
    | mk ws' o => cases o <;> simp [ih]

theorem feedC_append : ∀ (u v : List Sig) (ws : List Bool),
    feedC ws (u ++ v) = ((feedC (feedC ws u).1 v).1, (feedC ws u).2 ++ (feedC (feedC ws u).1 v).2) := by
  intro u
  induction u with
  | nil => intro v ws; simp [feedC]
  | cons s u ih => intro v ws; simp [feedC, ih]

/-- **The counter splits**: run the low bits alone, and feed what leaves them into the high bits. -/
theorem iter_split : ∀ (k : Nat) (lo hi : List Bool),
    iter k (lo ++ hi) = (feed hi (lowrun k lo).2).map (fun h => (lowrun k lo).1 ++ h) := by
  intro k
  induction k with
  | zero => intro lo hi; rfl
  | succ k ih =>
    intro lo hi
    simp only [iter, lowrun]
    rw [wtr_append]
    cases hw : wtr lo .F with
    | mk lo' o =>
      cases o with
      | none => simp [ih]
      | some s' =>
        simp only [Option.toList, List.cons_append, List.nil_append, feed]
        cases hh : wtr hi s' with
        | mk hi' o' =>
          cases o' with
          | none => simp [ih]
          | some _ => rfl

theorem lowrun_add : ∀ (a b : Nat) (lo : List Bool),
    lowrun (a + b) lo = ((lowrun b (lowrun a lo).1).1, (lowrun a lo).2 ++ (lowrun b (lowrun a lo).1).2) := by
  intro a
  induction a with
  | zero => intro b lo; simp [lowrun]
  | succ a ih =>
    intro b lo
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp [lowrun, ih]

/-- Low bits under lower bits: the lower ones run alone and feed the ones above. -/
theorem lowrun_split : ∀ (k : Nat) (lo hi : List Bool),
    lowrun k (lo ++ hi) = ((lowrun k lo).1 ++ (feedC hi (lowrun k lo).2).1, (feedC hi (lowrun k lo).2).2) := by
  intro k
  induction k with
  | zero => intro lo hi; simp [lowrun, feedC]
  | succ k ih =>
    intro lo hi
    simp only [lowrun]
    rw [wtr_append]
    cases hw : wtr lo .F with
    | mk lo' o =>
      cases o with
      | none => simp [ih, feedC]
      | some s' => simp [ih, feedC]

/-! ## Periods -/

/-- `true` if the stream holds an odd number of F's. -/
def fpar : List Sig → Bool
  | [] => false
  | .F :: u => !fpar u
  | _ :: u => fpar u

/-- A single bit changes exactly on each F. -/
theorem par_feed : ∀ (u : List Sig) (b : Bool), (feedC [b] u).1 = [b ^^ fpar u] := by
  intro u
  induction u with
  | nil => intro b; simp [feedC, fpar]
  | cons s u ih =>
    intro b
    cases s <;> cases b <;> simp [feedC, wtr, blk, fpar, ih]

def zeros (k : Nat) : List Bool := List.replicate k false

/-- The period of the lowest `k` bits started at 0: `2^m` ticks, and the stream they send out in one period. -/
def per : Nat → Nat × List Sig
  | 0 => (0, [.F])
  | k + 1 =>
    let p := per k
    let q := feedAcc [false] p.2 []
    if q.1 = [false] then (p.1, q.2) else (p.1 + 1, q.2 ++ (feedAcc [true] p.2 []).2)

/-- **The low bits come back to 0** after `2^m` ticks, having sent out the stream `u` (every `k`). -/
theorem per_sound : ∀ k, lowrun (2 ^ (per k).1) (zeros k) = (zeros k, (per k).2) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have hz : zeros (k + 1) = zeros k ++ [false] := List.replicate_succ' ..
    simp only [per, feedAcc_eq, List.reverse_nil, List.nil_append]
    rw [hz]
    have hp := par_feed (per k).2 false
    split
    · next h =>
      rw [lowrun_split, ih]
      simp [h]
    · next h =>
      rw [Nat.pow_succ, Nat.mul_two, lowrun_add, lowrun_split, ih]
      have h1 : (feedC [false] (per k).2).1 = [true] := by
        rw [hp] at h ⊢; cases hf : fpar (per k).2 <;> simp_all
      simp only [h1]
      rw [lowrun_split, ih]
      have h2 := par_feed (per k).2 true
      have h3 : (feedC [true] (per k).2).1 = [false] := by
        rw [h2]; rw [hp] at h1; cases hf : fpar (per k).2 <;> simp_all
      simp [h3]

/-- `j` copies of a stream. -/
def rep : Nat → List Sig → List Sig
  | 0, _ => []
  | j + 1, u => u ++ rep j u

theorem lowrun_rep {P : Nat} {lo : List Bool} {u : List Sig} (h : lowrun P lo = (lo, u)) :
    ∀ j, lowrun (j * P) lo = (lo, rep j u) := by
  intro j
  induction j with
  | zero => simp [lowrun, rep]
  | succ j ih => rw [Nat.succ_mul, Nat.add_comm, lowrun_add, h]; simp [ih, rep]

/-- `j` periods fed into the high bits, one after the other (the form that is run). -/
def feedJ : Nat → List Bool → List Sig → Option (List Bool)
  | 0, ws, _ => some ws
  | j + 1, ws, u =>
    match feed ws u with
    | none => none
    | some ws' => feedJ j ws' u

theorem feed_rep : ∀ (j : Nat) (ws : List Bool) (u : List Sig), feed ws (rep j u) = feedJ j ws u := by
  intro j
  induction j with
  | zero => intro ws u; rfl
  | succ j ih =>
    intro ws u
    simp only [rep, feedJ, feed_append]
    cases feed ws u with
    | none => rfl
    | some w => simp [ih]

/-! ## The jump -/

/-- The upper 451 bits at the start of the era. -/
def hi0 : List Bool := List.replicate 423 false ++ topBits

theorem era0_split : era0 = zeros 89 ++ hi0 := by
  rfl

end H6741
