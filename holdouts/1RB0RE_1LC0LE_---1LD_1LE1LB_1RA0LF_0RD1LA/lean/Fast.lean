import Lists

/-!
# A fast checked run on lists of runs

The lists of `Lists.lean` are stored as runs `(v, n)`, the block size `v` repeated `n` times, where v and n are
`c + a sum of variables`.  `mstep` is a rule of `Lists.lean`, or the crossing of a whole run, with the exact number of
machine steps; it holds for all values of the variables (`mstep_sound`).  `jump` replaces the large numbers of a tape by
variables, replays a round once, and repeats it K times at once when it only adds constants to them (`jump_sound`).
`drive` looks for repeats and uses `jump`; what it looks for need not be trusted.
-/

namespace H39050.Fast

open TM H39050.Lists

/-! ## Exact step counts for the rules -/

/-- `c'` is `c` after `n` machine steps. -/
def Go (c : Conf) (n : Nat) (c' : Conf) : Prop := steps n (cfg c) = some (cfg c')

theorem Go.refl (c : Conf) : Go c 0 c := rfl
theorem Go.trans {c d e : Conf} {m n : Nat} (h : Go c m d) (k : Go d n e) : Go c (m + n) e := steps_seq H39050.trans h k
theorem Go.of_eq {c c' d d' : Conf} {m n : Nat} (h : Go c m d) (hc : c = c') (hm : m = n) (hd : d = d') : Go c' n d' :=
  hc ▸ hm ▸ hd ▸ h

/-- The machine steps of a rule. -/
def cost : Conf → Nat
  | (.A, _, r) => 5 * (hd r - 1) + 2
  | (.C, l, _) => match hd l with
    | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 6 | 4 => 7 | 5 => 7 | 6 => 22 | _ => 32
  | (.E, l, _) => match hd l with
    | 0 => 1 | 1 => 4 | 2 => 4 | _ => 7

theorem shift5 (a : Nat) : ∀ L R, steps (a * 5) ⟨cons false L, rep a [true] R, .E⟩ = some ⟨cons false (rep a [true] L), R, .E⟩ :=
  TM.cross_r trans (u := [false]) (w := [true]) (v := [true]) (fun _ _ => rfl) a

theorem next_go {c c' : Conf} (h : next c = some c') : Go c (cost c) c' := by
  obtain ⟨q, l, r⟩ := c
  cases q <;> simp only [next] at h
  · split at h
    · rename_i a ha
      cases h
      simp only [Go, cfg, T, T_bump, cost]
      rw [T_split r, ha, show 5 * (a + 1 - 1) + 2 = 1 + (a * 5 + 1) by omega]
      exact steps_seq trans (a := 1) rfl (steps_seq trans (shift5 a (T l) _) rfl)
    · rename_i h0
      split at h <;> rename_i h1 <;> cases h <;> simp only [Go, cfg, T, T_bump, cost, h0] <;>
        rw [T_split r, h0, T_split r.tail, h1] <;> rfl
  all_goals
    split at h <;> rename_i h0 <;> cases h <;> simp only [Go, cfg, T, T_bump, cost, h0] <;> rw [T_split l, h0] <;> rfl

/-! ## Numbers with variables, and runs -/

/-- `c` plus the sum of the variables listed. -/
abbrev Num := Nat × List Nat
abbrev Env := Nat → Nat

def sum (ρ : Env) : List Nat → Nat
  | [] => 0
  | i :: s => ρ i + sum ρ s

def val (ρ : Env) (a : Num) : Nat := a.1 + sum ρ a.2

theorem sum_append (ρ : Env) (s t : List Nat) : sum ρ (s ++ t) = sum ρ s + sum ρ t := by
  induction s with
  | nil => simp [sum]
  | cons i s ih => simp [sum, ih, Nat.add_assoc]

def add (a b : Num) : Num := (a.1 + b.1, a.2 ++ b.2)

theorem val_add (ρ : Env) (a b : Num) : val ρ (add a b) = val ρ a + val ρ b := by
  simp only [val, add, sum_append]; omega

/-- The block size, and how many times. -/
abbrev Runs := List (Num × Num)

def den (ρ : Env) : Runs → List Nat
  | [] => []
  | (v, n) :: s => List.replicate (val ρ n) (val ρ v) ++ den ρ s

abbrev num (k : Nat) : Num := (k, [])

def push (v n : Num) : Runs → Runs
  | [] => [(v, n)]
  | (w, m) :: s => if w = v then (v, add m n) :: s else (v, n) :: (w, m) :: s

theorem den_push (ρ : Env) (v n : Num) (s : Runs) :
    den ρ (push v n s) = List.replicate (val ρ n) (val ρ v) ++ den ρ s := by
  unfold push
  split
  · rfl
  · split
    · rename_i h; subst h
      simp only [den, val_add, ← List.append_assoc, List.replicate_append_replicate, Nat.add_comm]
    · rfl

/-- The first block; none when it is not known whether the first run is empty. -/
def pop : Runs → Option (Num × Runs)
  | [] => some (num 0, [])
  | (v, n) :: s =>
    match n with
    | (0, _) => none
    | (1, []) => some (v, s)
    | (k + 1, vs) => some (v, (v, (k, vs)) :: s)

theorem pop_sound (ρ : Env) {s s' : Runs} {v : Num} (h : pop s = some (v, s')) :
    hd (den ρ s) = val ρ v ∧ (den ρ s).tail = den ρ s' := by
  unfold pop at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · split at h
    · cases h
    · cases h; exact ⟨rfl, rfl⟩
    · rename_i k vs _
      cases h
      simp only [den, val]
      rw [show k + 1 + sum ρ vs = (k + sum ρ vs) + 1 by omega, List.replicate_succ]
      exact ⟨rfl, rfl⟩

def one : Num := (1, [])

def bumpS (k : Num) (s : Runs) : Option Runs := (pop s).map fun p => push (add k p.1) one p.2

theorem bumpS_sound (ρ : Env) {k : Num} {s s' : Runs} (h : bumpS k s = some s') : den ρ s' = bump (val ρ k) (den ρ s) := by
  unfold bumpS at h
  cases hp : pop s with
  | none => simp [hp] at h
  | some p =>
    simp only [hp, Option.map_some, Option.some.injEq] at h
    subst h
    have ⟨h1, h2⟩ := pop_sound ρ (v := p.1) (s' := p.2) hp
    simp [den_push, bump, h1, h2, val_add, show val ρ one = 1 from rfl]

/-! ## Costs -/

/-- `c` plus a sum of multiples of variables. -/
abbrev Cost := Nat × List (Nat × Nat)

def sumC (ρ : Env) : List (Nat × Nat) → Nat
  | [] => 0
  | (a, i) :: s => a * ρ i + sumC ρ s

def valC (ρ : Env) (a : Cost) : Nat := a.1 + sumC ρ a.2

theorem sumC_append (ρ : Env) (s t : List (Nat × Nat)) : sumC ρ (s ++ t) = sumC ρ s + sumC ρ t := by
  induction s with
  | nil => simp [sumC]
  | cons i s ih => simp [sumC, ih, Nat.add_assoc]

def addC (a b : Cost) : Cost := (a.1 + b.1, a.2 ++ b.2)

theorem valC_add (ρ : Env) (a b : Cost) : valC ρ (addC a b) = valC ρ a + valC ρ b := by
  simp only [valC, addC, sumC_append]; omega

/-- `a * n + b`. -/
def scale (a : Nat) (n : Num) (b : Nat) : Cost := (a * n.1 + b, n.2.map fun i => (a, i))

theorem valC_scale (ρ : Env) (a : Nat) (n : Num) (b : Nat) : valC ρ (scale a n b) = a * val ρ n + b := by
  have : ∀ s : List Nat, sumC ρ (s.map fun i => (a, i)) = a * sum ρ s := by
    intro s; induction s with
    | nil => rfl
    | cons i s ih => simp [sumC, sum, ih, Nat.mul_add]
  simp only [valC, scale, val, this, Nat.mul_add]; omega

/-! ## One rule on runs -/

abbrev St := S × Runs × Runs

def denS (ρ : Env) (s : St) : Conf := (s.1, den ρ s.2.1, den ρ s.2.2)

/-- `n` blocks of size `v ≥ 1` cost `n (5 v - 3)` steps; one of the two has to be a known number. -/
def costRun (v n : Num) : Option Cost :=
  match n.2, v.2 with
  | [], _ => some (scale (5 * n.1) (v.1 - 1, v.2) (2 * n.1))
  | _, [] => some (scale (5 * (v.1 - 1) + 2) n 0)
  | _, _ => none

def stepA (l r : Runs) : Option (St × Cost) :=
  (pop r).bind fun (a, r1) =>
  match a with
  | (0, []) =>
    (pop r1).bind fun (b, r2) =>
    (bumpS one l).bind fun l1 =>
    match b with
    | (0, []) => (bumpS one r2).map fun r3 => ((.C, l1, r3), (2, []))
    | (0, _) => none
    | (k + 1, vs) => some ((.E, l1, push (num 0) one (push (k, vs) one r2)), (2, []))
  | (0, _) => none
  | (k + 1, vs) =>
    match l, r with
    | ((1, []), n) :: l', (v, m) :: r' =>
      if v = a then
        (pop (((1, []), n) :: l')).bind fun (_, l1) => (costRun v m).map fun c => ((.A, push one one (push v m l1), r'), c)
      else none
    | l, _ => (bumpS (k, vs) l).map fun l1 => ((.A, push one one l1, r1), scale 5 (k, vs) 2)

def full : Runs → Bool
  | (_, (_ + 1, _)) :: _ => true
  | _ => false

def stepC (l r : Runs) : Option (St × Cost) :=
  (pop l).bind fun (m, l1) =>
  match m with
  | (1, []) => (bumpS (num 2) r).map fun r1 => ((.E, l1, r1), (2, []))
  | (2, []) => (bumpS (num 3) r).map fun r1 => ((.C, l1, r1), (3, []))
  | (3, []) =>
    match l1 with
    | ((4, []), n) :: l2 =>
      if full r then some ((.C, push (num 3) one l2, push (num 4) n r), scale 35 n 0) else none
    | _ => (bumpS one r).bind fun r1 => (bumpS (num 2) l1).map fun l2 => ((.E, l2, push (num 0) one r1), (6, []))
  | (4, []) => (bumpS (num 2) r).bind fun r1 => (bumpS one l1).map fun l2 => ((.A, l2, push one one r1), (7, []))
  | (5, []) =>
    match l1, r with
    | ((6, []), n) :: l2, ((4, []), k) :: r' =>
      (pop (((4, []), k) :: r')).map fun (_, r1) => ((.C, push (num 5) one l2, push (num 4) one (push (num 6) n r1)), scale 21 n 0)
    | _, _ => (bumpS (num 2) r).bind fun r1 => (bumpS one l1).map fun l2 => ((.E, l2, push (num 0) (num 3) r1), (7, []))
  | (6, []) => (bumpS one r).bind fun r1 => (bumpS one l1).map fun l2 => ((.E, l2, push (num 0) (num 5) r1), (22, []))
  | (k + 7, []) =>
    (bumpS one r).map fun r1 =>
      let q := k / 6
      ((.C, push (num (k % 6 + 1)) one l1, push (num 4) one (if q = 0 then r1 else push (num 5) (num q) r1)), (32 * (q + 1), []))
  | _ => none

def stepE (l r : Runs) : Option (St × Cost) :=
  (pop l).bind fun (m, l1) =>
  match m with
  | (0, []) => (bumpS one l1).map fun l2 => ((.A, l2, r), (1, []))
  | (1, []) => (bumpS one r).bind fun r1 => (bumpS one l1).map fun l2 => ((.A, l2, r1), (4, []))
  | (2, []) => (bumpS one l1).map fun l2 => ((.E, l2, push (num 0) (num 2) r), (4, []))
  | (k + 3, vs) => some ((.A, push (k + 1, vs) one l1, push one one r), (7, []))
  | _ => none

def mstep : St → Option (St × Cost)
  | (.A, l, r) => stepA l r
  | (.C, l, r) => stepC l r
  | (.E, l, r) => stepE l r

/-! ## Soundness -/

theorem one_go {q : S} {l r : List Nat} {c' : Conf} {n : Nat} (h : next (q, l, r) = some c') (hn : cost (q, l, r) = n) :
    Go (q, l, r) n c' := hn ▸ next_go h

theorem cross_go (a : Nat) : ∀ (n : Nat) (l r : List Nat),
    Go (.A, 1 :: l, List.replicate n (a + 1) ++ r) (n * (5 * a + 2)) (.A, 1 :: (List.replicate n (a + 1) ++ l), r)
  | 0, _, _ => by simpa using Go.refl _
  | n + 1, l, r => by
    have h1 : Go (.A, 1 :: l, (a + 1) :: (List.replicate n (a + 1) ++ r)) (5 * a + 2)
        (.A, 1 :: (a + 1) :: l, List.replicate n (a + 1) ++ r) := one_go rfl rfl
    refine (h1.trans (cross_go a n ((a + 1) :: l) r)).of_eq rfl (by rw [Nat.succ_mul n]; omega) ?_
    rw [show (a + 1) :: l = [a + 1] ++ l from rfl, ← List.append_assoc, ← List.replicate_succ']

theorem cross5_go : ∀ (n : Nat) (l r : List Nat),
    Go (.C, 5 :: (List.replicate n 6 ++ l), 4 :: r) (21 * n) (.C, 5 :: l, 4 :: (List.replicate n 6 ++ r))
  | 0, _, _ => Go.refl _
  | n + 1, l, r => by
    have h1 : Go (.C, 5 :: 6 :: (List.replicate n 6 ++ l), 4 :: r) 21 (.C, 5 :: (List.replicate n 6 ++ l), 4 :: 6 :: r) :=
      .trans (m := 7) (one_go rfl rfl) (.trans (m := 7) (one_go rfl rfl) (.trans (m := 2) (one_go rfl rfl)
        (.trans (m := 2) (one_go rfl rfl) (one_go (n := 3) rfl rfl))))
    refine (h1.trans (cross5_go n l (6 :: r))).of_eq rfl (by omega) ?_
    rw [show 6 :: r = [6] ++ r from rfl, ← List.append_assoc, ← List.replicate_succ']

theorem cross3_go : ∀ (n : Nat) (l r : List Nat), r ≠ [] →
    Go (.C, 3 :: (List.replicate n 4 ++ l), r) (35 * n) (.C, 3 :: l, List.replicate n 4 ++ r)
  | 0, _, _, _ => Go.refl _
  | _ + 1, _, [], h => absurd rfl h
  | n + 1, l, b :: r, _ => by
    have h0 : next (.C, 3 :: 4 :: (List.replicate n 4 ++ l), b :: r) = some (.E, 6 :: (List.replicate n 4 ++ l), 0 :: (b + 1) :: r) :=
      congrArg (fun k => some (S.E, 6 :: (List.replicate n 4 ++ l), 0 :: k :: r)) (Nat.add_comm 1 b)
    have h1 : Go (.C, 3 :: 4 :: (List.replicate n 4 ++ l), b :: r) 35 (.C, 3 :: (List.replicate n 4 ++ l), 4 :: b :: r) :=
      .trans (m := 6) (one_go h0 rfl) (.trans (m := 7) (one_go rfl rfl) (.trans (m := 2) (one_go rfl rfl)
        (.trans (m := 2) (one_go rfl rfl) (.trans (m := 4) (one_go rfl rfl) (.trans (m := 7) (one_go rfl rfl)
        (.trans (m := 2) (one_go rfl rfl) (.trans (m := 2) (one_go rfl rfl) (one_go (n := 3) rfl rfl))))))))
    refine (h1.trans (cross3_go n l (4 :: b :: r) (by simp))).of_eq rfl (by omega) ?_
    rw [show 4 :: b :: r = [4] ++ (b :: r) from rfl, ← List.append_assoc, ← List.replicate_succ']

theorem crossC_go (m : Nat) (l : List Nat) : ∀ (q : Nat) (r : List Nat),
    Go (.C, (m + 1 + 6 * (q + 1)) :: l, r) (32 * (q + 1)) (.C, (m + 1) :: l, 4 :: (List.replicate q 5 ++ bump 1 r))
  | 0, _ => one_go rfl rfl
  | q + 1, r => by
    have e : m + 1 + 6 * (q + 1 + 1) = m + 6 * (q + 1) + 7 := by omega
    have h : next (.C, (m + 1 + 6 * (q + 1 + 1)) :: l, r) = some (.C, (m + 1 + 6 * (q + 1)) :: l, 4 :: bump 1 r) := by
      rw [e]; exact congrArg (fun k => some (S.C, k :: l, 4 :: bump 1 r)) (by omega)
    have h1 := one_go (n := 32) h (by rw [e]; rfl)
    refine (h1.trans (crossC_go m l q (4 :: bump 1 r))).of_eq rfl (by omega) ?_
    rw [List.replicate_succ', List.append_assoc]
    rfl

/-! ## Soundness of `mstep` -/

theorem cons_of_hd {s : List Nat} {k : Nat} (h : hd s = k + 1) : s = (k + 1) :: s.tail := by
  cases s with
  | nil => cases h
  | cons a s => cases h; rfl

theorem val_num (ρ : Env) (k : Nat) : val ρ (k, []) = k := rfl
theorem val_one (ρ : Env) : val ρ one = 1 := rfl
theorem valC_num (ρ : Env) (k : Nat) : valC ρ (k, []) = k := rfl

theorem val_succ (ρ : Env) (k : Nat) (vs : List Nat) : val ρ (k + 1, vs) = val ρ (k, vs) + 1 := by
  simp only [val]; omega

theorem costRun_sound (ρ : Env) {k : Nat} {vs : List Nat} {n : Num} {c : Cost} (h : costRun (k + 1, vs) n = some c) :
    valC ρ c = val ρ n * (5 * val ρ (k, vs) + 2) := by
  obtain ⟨n, ns⟩ := n
  unfold costRun at h
  split at h
  · rename_i h1
    simp only at h1; subst h1
    cases h
    simp only [valC_scale, val_num, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm n 5, Nat.mul_comm 2 n]
  · rename_i h1 _
    simp only at h1; subst h1
    cases h
    simp only [valC_scale, val_num, Nat.add_sub_cancel, Nat.add_zero, Nat.mul_comm]
  · cases h

theorem stepA_sound (ρ : Env) {l r : Runs} {s' : St} {c : Cost} (h : stepA l r = some (s', c)) :
    Go (.A, den ρ l, den ρ r) (valC ρ c) (denS ρ s') := by
  unfold stepA at h
  obtain ⟨⟨a, r1⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
  have ⟨h1, h2⟩ := pop_sound ρ ha
  simp only at h
  split at h
  · obtain ⟨⟨b, r2⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l1, hl, h⟩ := Option.bind_eq_some_iff.1 h
    have ⟨h3, h4⟩ := pop_sound ρ hb
    have h5 := bumpS_sound ρ hl
    have e : cost (.A, den ρ l, den ρ r) = 2 := by simp only [cost, h1, val_num]
    simp only at h
    split at h
    · obtain ⟨r3, hr, h⟩ := Option.map_eq_some_iff.1 h
      have h6 := bumpS_sound ρ hr
      cases h
      refine one_go ?_ e
      simp only [next, h1, h2, h3, h4, val_num, denS, h5, h6, val_one]
    · cases h
    · rename_i k vs
      cases h
      refine one_go ?_ e
      simp only [next, h1, h2, h3, h4, val_num, denS, h5, val_one, den_push, val_succ]
      rfl
  · cases h
  · rename_i k vs
    split at h
    · rename_i n l' v m r' _
      split at h
      · rename_i hv
        subst hv
        obtain ⟨⟨w, l1⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨c', hc, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        have hw : w = (1, []) := by
          unfold pop at hl
          split at hl
          · rename_i e; cases e
          · rename_i e; cases e
            split at hl
            · cases hl
            · cases hl; rfl
            · cases hl; rfl
        subst hw
        have ⟨h3, h4⟩ := pop_sound ρ hl
        have e := cons_of_hd (k := 0) h3
        rw [h4] at e
        rw [e, costRun_sound ρ hc]
        have := cross_go (val ρ (k, vs)) (val ρ m) (den ρ l1) (den ρ r')
        simpa only [den, denS, den_push, val_one, val_succ, Nat.zero_add, List.replicate_one, List.singleton_append,
          List.cons_append, List.nil_append] using this
      · cases h
    · obtain ⟨l1, hl, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      have h5 := bumpS_sound ρ hl
      refine one_go ?_ ?_
      · simp only [next, h1, h2, val_succ, denS, h5, den_push, val_one]; rfl
      · simp only [cost, h1, val_succ, valC_scale, Nat.add_sub_cancel]

theorem full_sound (ρ : Env) {r : Runs} (h : full r = true) : den ρ r ≠ [] := by
  unfold full at h
  split at h
  · rename_i v k vs s
    simp [den, val_succ, List.replicate_succ]
  · cases h

/-- Splitting `stepC` and `stepE`: the rule is found by the first number. -/
macro "onerule" h1:ident h2:ident "[" hs:ident,* "]" : tactic =>
  `(tactic| (refine one_go ?_ ?_
             · simp only [next, $h1:ident, $h2:ident, val_num, denS, den_push, val_one, val_succ, $[$hs:ident],*]; try rfl
             · simp only [cost, $h1:ident, val_num, val_succ]; try rfl))

theorem stepC_sound (ρ : Env) {l r : Runs} {s' : St} {c : Cost} (h : stepC l r = some (s', c)) :
    Go (.C, den ρ l, den ρ r) (valC ρ c) (denS ρ s') := by
  unfold stepC at h
  obtain ⟨⟨m, l1⟩, hm, h⟩ := Option.bind_eq_some_iff.1 h
  have ⟨h1, h2⟩ := pop_sound ρ hm
  simp only at h
  split at h
  · obtain ⟨r1, hr, h⟩ := Option.map_eq_some_iff.1 h
    cases h; have h3 := bumpS_sound ρ hr
    onerule h1 h2 [h3]
  · obtain ⟨r1, hr, h⟩ := Option.map_eq_some_iff.1 h
    cases h; have h3 := bumpS_sound ρ hr
    onerule h1 h2 [h3]
  · split at h
    · split at h
      · rename_i n l2 hf
        cases h
        have e := cons_of_hd (k := 2) h1
        rw [h2] at e
        rw [e]
        have := cross3_go (val ρ n) (den ρ l2) (den ρ r) (full_sound ρ hf)
        simpa only [den, denS, den_push, val_one, val_num, valC_scale, Nat.add_zero, Nat.zero_add, List.replicate_one, List.singleton_append,
          List.cons_append, List.nil_append] using this
      · cases h
    · obtain ⟨r1, hr, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨l2, hl, h⟩ := Option.map_eq_some_iff.1 h
      cases h; have h3 := bumpS_sound ρ hr; have h4 := bumpS_sound ρ hl
      onerule h1 h2 [h3, h4]
  · obtain ⟨r1, hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l2, hl, h⟩ := Option.map_eq_some_iff.1 h
    cases h; have h3 := bumpS_sound ρ hr; have h4 := bumpS_sound ρ hl
    onerule h1 h2 [h3, h4]
  · split at h
    · rename_i n l2 k r' _
      obtain ⟨⟨w, r1⟩, hr, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      have hw : w = (4, []) := by
        unfold pop at hr
        split at hr
        · rename_i e; cases e
        · rename_i e; cases e
          split at hr
          · cases hr
          · cases hr; rfl
          · cases hr; rfl
      subst hw
      have ⟨h3, h4⟩ := pop_sound ρ hr
      have e := cons_of_hd (k := 4) h1
      rw [h2] at e
      have e' := cons_of_hd (k := 3) h3
      rw [h4] at e'
      rw [e, e']
      have := cross5_go (val ρ n) (den ρ l2) (den ρ r1)
      simpa only [den, denS, den_push, val_one, val_num, valC_scale, Nat.add_zero, Nat.zero_add, List.replicate_one, List.singleton_append,
          List.cons_append, List.nil_append] using this
    · obtain ⟨r1, hr, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨l2, hl, h⟩ := Option.map_eq_some_iff.1 h
      cases h; have h3 := bumpS_sound ρ hr; have h4 := bumpS_sound ρ hl
      onerule h1 h2 [h3, h4]
  · obtain ⟨r1, hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l2, hl, h⟩ := Option.map_eq_some_iff.1 h
    cases h; have h3 := bumpS_sound ρ hr; have h4 := bumpS_sound ρ hl
    onerule h1 h2 [h3, h4]
  · rename_i k
    obtain ⟨r1, hr, h⟩ := Option.map_eq_some_iff.1 h
    cases h; have h3 := bumpS_sound ρ hr
    have e := cons_of_hd (k := k + 6) h1
    rw [h2] at e
    rw [e]
    refine (crossC_go (k % 6) (den ρ l1) (k / 6) (den ρ r)).of_eq ?_ rfl ?_
    · rw [show k % 6 + 1 + 6 * (k / 6 + 1) = k + 6 + 1 by omega]
    · simp only [denS, den_push, val_one, val_num]
      split
      · rename_i h0; rw [h0, h3]; rfl
      · simp only [den_push, h3, val_num]; rfl
  · cases h

theorem stepE_sound (ρ : Env) {l r : Runs} {s' : St} {c : Cost} (h : stepE l r = some (s', c)) :
    Go (.E, den ρ l, den ρ r) (valC ρ c) (denS ρ s') := by
  unfold stepE at h
  obtain ⟨⟨m, l1⟩, hm, h⟩ := Option.bind_eq_some_iff.1 h
  have ⟨h1, h2⟩ := pop_sound ρ hm
  simp only at h
  split at h
  · obtain ⟨l2, hl, h⟩ := Option.map_eq_some_iff.1 h
    cases h; have h4 := bumpS_sound ρ hl
    onerule h1 h2 [h4]
  · obtain ⟨r1, hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l2, hl, h⟩ := Option.map_eq_some_iff.1 h
    cases h; have h3 := bumpS_sound ρ hr; have h4 := bumpS_sound ρ hl
    onerule h1 h2 [h3, h4]
  · obtain ⟨l2, hl, h⟩ := Option.map_eq_some_iff.1 h
    cases h; have h4 := bumpS_sound ρ hl
    onerule h1 h2 [h4]
  · rename_i k vs
    cases h
    have h1 : hd (den ρ l) = val ρ (k, vs) + 3 := by rw [h1]; simp only [val]; omega
    onerule h1 h2 [h1]
  · cases h

theorem mstep_sound (ρ : Env) {s s' : St} {c : Cost} (h : mstep s = some (s', c)) :
    Go (denS ρ s) (valC ρ c) (denS ρ s') := by
  obtain ⟨q, l, r⟩ := s
  cases q
  · exact stepA_sound ρ h
  · exact stepC_sound ρ h
  · exact stepE_sound ρ h

/-! ## A round, and K rounds at once -/

/-- `P` rules. -/
def mrun : Nat → St → Cost → Option (St × Cost)
  | 0, s, c => some (s, c)
  | P + 1, s, c =>
    match mstep s with
    | none => none
    | some (s', c') => mrun P s' (addC c' c)

theorem mrun_sound (ρ : Env) : ∀ (P : Nat) {s s' : St} {c c' : Cost}, mrun P s c = some (s', c') →
    ∃ n, Go (denS ρ s) n (denS ρ s') ∧ valC ρ c' = valC ρ c + n
  | 0, _, _, _, _, h => by cases h; exact ⟨0, rfl, rfl⟩
  | P + 1, s, s', c, c', h => by
    unfold mrun at h
    split at h
    · cases h
    · rename_i s1 c1 h1
      have ⟨n, h2, h3⟩ := mrun_sound ρ P h
      refine ⟨_, (mstep_sound ρ h1).trans h2, ?_⟩
      rw [h3, valC_add]; omega

/-- The change of the variables in a round: variable i goes up by `up i` and down by `dn i`.  After j of K rounds its
value is `base i + up i * j + dn i * (K - j)`. -/
structure Drift where
  base : List Nat
  up : List Nat
  dn : List Nat

def get (s : List Nat) (i : Nat) : Nat := s.getD i 0

def Drift.env (d : Drift) (K j : Nat) : Env := fun i => get d.base i + get d.up i * j + get d.dn i * (K - j)

/-- `a` after a round is `b` before the next one. -/
def okNum (d : Drift) (a b : Num) : Bool :=
  match a.2, b.2 with
  | [], [] => a.1 == b.1
  | [i], [j] => i == j && a.1 + get d.dn i == b.1 + get d.up i
  | _, _ => false

def okRuns (d : Drift) : Runs → Runs → Bool
  | [], [] => true
  | (a, m) :: s, (b, n) :: t => okNum d a b && okNum d m n && okRuns d s t
  | _, _ => false

theorem okNum_sound {d : Drift} {a b : Num} (h : okNum d a b = true) {K j : Nat} (hj : j < K) :
    val (d.env K j) a = val (d.env K (j + 1)) b := by
  obtain ⟨a, as⟩ := a
  obtain ⟨b, bs⟩ := b
  unfold okNum at h
  split at h
  · rename_i h1 h2
    simp only at h1 h2; subst h1; subst h2
    simpa [val, sum] using h
  · rename_i i j' h1 h2
    simp only at h1 h2; subst h1; subst h2
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [val, sum, Drift.env, Nat.mul_succ]
    rw [show K - j = K - (j + 1) + 1 by omega, Nat.mul_succ]
    omega
  · cases h

theorem okRuns_sound {d : Drift} {K j : Nat} (hj : j < K) : ∀ {s t : Runs}, okRuns d s t = true →
    den (d.env K j) s = den (d.env K (j + 1)) t
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (a, m) :: s, (b, n) :: t, h => by
    simp only [okRuns, Bool.and_eq_true] at h
    simp only [den, okNum_sound h.1.1 hj, okNum_sound h.1.2 hj, okRuns_sound hj h.2]

/-- `0 + 1 + … + (K - 1)`. -/
def tri (K : Nat) : Nat := K * (K - 1) / 2

theorem tri_succ (K : Nat) : tri (K + 1) = tri K + K := by
  unfold tri
  cases K with
  | zero => rfl
  | succ k =>
    have : (k + 1 + 1) * (k + 1 + 1 - 1) = (k + 1) * (k + 1 - 1) + 2 * (k + 1) := by
      simp only [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_succ]; omega
    rw [this]; omega

/-- The sum of a cost over the first j rounds of K. -/
def total (d : Drift) (K : Nat) (c : Cost) : Nat → Nat
  | 0 => 0
  | j + 1 => total d K c j + valC (d.env K j) c

/-- The same for all K rounds, in closed form. -/
def closed (d : Drift) (K : Nat) (c : Cost) : Nat :=
  K * valC (get d.base) c + tri K * sumC (get d.up) c.2 + tri (K + 1) * sumC (get d.dn) c.2

theorem sumC_env (d : Drift) (K j : Nat) : ∀ s, sumC (d.env K j) s =
    sumC (get d.base) s + j * sumC (get d.up) s + (K - j) * sumC (get d.dn) s
  | [] => by simp [sumC]
  | (a, i) :: s => by
    simp only [sumC, sumC_env d K j s, Drift.env, Nat.mul_add]
    rw [show a * (get d.up i * j) = j * (a * get d.up i) by rw [← Nat.mul_assoc, Nat.mul_comm],
      show a * (get d.dn i * (K - j)) = (K - j) * (a * get d.dn i) by rw [← Nat.mul_assoc, Nat.mul_comm]]
    omega

theorem total_eq (d : Drift) (K : Nat) (c : Cost) : ∀ j, j ≤ K →
    total d K c j + tri j * sumC (get d.dn) c.2 =
      j * valC (get d.base) c + tri j * sumC (get d.up) c.2 + j * (K * sumC (get d.dn) c.2)
  | 0, _ => by simp [total, tri]
  | j + 1, h => by
    have ih := total_eq d K c j (by omega)
    simp only [total, tri_succ, valC, sumC_env, Nat.add_mul, Nat.succ_mul, Nat.mul_add] at ih ⊢
    have : (K - j) * sumC (get d.dn) c.2 + j * sumC (get d.dn) c.2 = K * sumC (get d.dn) c.2 := by
      rw [← Nat.add_mul]; congr 1; omega
    omega

theorem total_closed (d : Drift) (K : Nat) (c : Cost) : total d K c K = closed d K c := by
  have h := total_eq d K c K (Nat.le_refl _)
  have h2 : K * K = tri K + tri (K + 1) := by
    have : ∀ n, n * n = tri n + tri (n + 1) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [tri_succ (n + 1), tri_succ n] at *; simp only [Nat.succ_mul, Nat.mul_succ]; omega
    exact this K
  rw [← Nat.mul_assoc, h2, Nat.add_mul] at h
  unfold closed
  omega

/-- The runs with numbers put in for the variables. -/
def inst (ρ : Env) : Runs → Runs
  | [] => []
  | (v, n) :: s =>
    match val ρ n with
    | 0 => inst ρ s
    | k + 1 => push (num (val ρ v)) (num (k + 1)) (inst ρ s)

theorem den_inst (ρ ρ' : Env) : ∀ s, den ρ' (inst ρ s) = den ρ s
  | [] => rfl
  | (v, n) :: s => by
    unfold inst
    split
    · rename_i h; simp [den, h, den_inst ρ ρ' s]
    · rename_i k h; simp only [den_push, den, h, val_num, den_inst ρ ρ' s]

/-- K rounds. -/
theorem rounds_go {d : Drift} {K : Nat} {s s' : St} {c : Cost} (h1 : ∀ ρ, Go (denS ρ s) (valC ρ c) (denS ρ s'))
    (hq : s'.1 = s.1) (hl : okRuns d s'.2.1 s.2.1 = true) (hr : okRuns d s'.2.2 s.2.2 = true) :
    ∀ j, j ≤ K → Go (denS (d.env K 0) s) (total d K c j) (denS (d.env K j) s)
  | 0, _ => rfl
  | j + 1, h => by
    refine ((rounds_go h1 hq hl hr j (by omega)).trans (h1 _)).of_eq rfl rfl ?_
    simp only [denS, hq, okRuns_sound (show j < K by omega) hl, okRuns_sound (show j < K by omega) hr]

/-- K rounds from `s`, where `t` is `s` with variables, `d` the drift: everything is checked here. -/
def leap (P K : Nat) (d : Drift) (t s : St) : Option (St × Nat) :=
  match mrun P t (0, []) with
  | none => none
  | some (t', c) =>
    if t'.1 = t.1 ∧ okRuns d t'.2.1 t.2.1 = true ∧ okRuns d t'.2.2 t.2.2 = true ∧
        t.1 = s.1 ∧ inst (d.env K 0) t.2.1 = s.2.1 ∧ inst (d.env K 0) t.2.2 = s.2.2 then
      some ((t.1, inst (d.env K K) t.2.1, inst (d.env K K) t.2.2), closed d K c)
    else none

theorem leap_sound {ρ : Env} {P K n : Nat} {d : Drift} {t s s' : St} (h : leap P K d t s = some (s', n)) :
    Go (denS ρ s) n (denS ρ s') := by
  unfold leap at h
  split at h
  · cases h
  · rename_i t' c hm
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
      cases h
      have hr : ∀ ρ, Go (denS ρ t) (valC ρ c) (denS ρ t') := by
        intro ρ
        have ⟨n, h7, h8⟩ := mrun_sound ρ P hm
        have : valC ρ c = n := by rw [h8, valC_num]; omega
        rw [this]; exact h7
      refine (rounds_go hr h1 h2 h3 K (Nat.le_refl _)).of_eq ?_ (total_closed d K c) ?_
      · simp only [denS]; rw [h4, ← h5, ← h6, den_inst, den_inst]
      · simp only [denS, den_inst]
    · cases h

/-! ## The driver: how it finds a round is not trusted -/

/-- Counts from 8 on and sizes from 40 on become variables, with 5 and 30 left as known parts. -/
def cutN (big keep i a : Nat) : Num × List Nat × Nat :=
  if big ≤ a then ((keep, [i]), [a - keep], i + 1) else ((a, []), [], i)

def cutS : Runs → Nat → Runs × List Nat × Nat
  | [], i => ([], [], i)
  | ((v, _), (n, _)) :: s, i =>
    let (v', b1, i1) := cutN 40 30 i v
    let (n', b2, i2) := cutN 8 5 i1 n
    let (s', b3, i3) := cutS s i2
    ((v', n') :: s', b1 ++ (b2 ++ b3), i3)

/-- The changes of the numbers with a variable: up and down. -/
def driftN (a b : Num) (r : List Nat × List Nat) : List Nat × List Nat :=
  match a.2 with
  | [] => r
  | _ => ((b.1 - a.1) :: r.1, (a.1 - b.1) :: r.2)

def driftS : Runs → Runs → List Nat × List Nat → List Nat × List Nat
  | (v, n) :: s, (v', n') :: s', r => driftN v v' (driftN n n' (driftS s s' r))
  | _, _, r => r

/-- The most rounds that keep every variable at 0 or more. -/
def most : List Nat → List Nat → Option Nat
  | b :: bs, d :: ds =>
    match d, most bs ds with
    | 0, k => k
    | d + 1, none => some (b / (d + 1))
    | d + 1, some k => some (min k (b / (d + 1)))
  | _, _ => none

def lower (K : Nat) : List Nat → List Nat → List Nat
  | b :: bs, d :: ds => (if d = 0 then b else b - d * K) :: lower K bs ds
  | bs, _ => bs

def jump (P : Nat) (s : St) : Option (St × Nat) :=
  let (l, b1, i) := cutS s.2.1 0
  let (r, b2, _) := cutS s.2.2 i
  let t : St := (s.1, l, r)
  match mrun P t (0, []) with
  | none => none
  | some (t', _) =>
    if t'.1 = t.1 ∧ t'.2.1.length = l.length ∧ t'.2.2.length = r.length then
      let (up, dn) := driftS l t'.2.1 (driftS r t'.2.2 ([], []))
      match most (b1 ++ b2) dn with
      | none => none
      | some K => if K < 2 then none else leap P K ⟨lower K (b1 ++ b2) dn, up, dn⟩ t s
    else none

theorem jump_sound {ρ : Env} {P n : Nat} {s s' : St} (h : jump P s = some (s', n)) : Go (denS ρ s) n (denS ρ s') := by
  unfold jump at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · exact leap_sound h
    · cases h

/-- A code of the tape with its large numbers left out. -/
def shapeS : Runs → Nat → Nat
  | [], t => t
  | ((v, _), (n, _)) :: s, t => shapeS s ((((t * 1009 + min v 40) % 1000000007) * 1009 + min n 8) % 1000000007)

def shape : St → Option Nat
  | (.A, ((1, []), n) :: l, ((0, []), m) :: r) => some (shapeS l (shapeS r (n.1 * 100 + m.1)))
  | _ => none

def look (a : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (b, n) :: h => if a = b then some n else look a h

/-- Up to `f` rules or jumps; `h` holds the k last shapes and when they were seen. Gives the tape and the steps made.
The steps are `a + b`, with small numbers collected in b. -/
def drive : Nat → Nat → List (Nat × Nat) → St → Nat → Nat → St × Nat
  | 0, _, _, s, a, b => (s, a + b)
  | f + 1, k, h, s, a, b =>
    let sh := shape s
    let j := match sh with
      | none => none
      | some x => match look x h with
        | none => none
        | some g => jump (g - f) s
    match j with
    | some (s', n) => drive f 0 [] s' (a + n) b
    | none =>
      match mstep s with
      | none => (s, a + b)
      | some (s', c) =>
        let (k', h') := match sh with
          | none => (k, h)
          | some x => if k < 150 then (k + 1, (x, f) :: h) else (1, [(x, f)])
        let n := valC (fun _ => 0) c
        if n < 1000000 then drive f k' h' s' a (b + n) else drive f k' h' s' (a + n) b

theorem drive_sound {c0 : Conf} : ∀ (f k : Nat) (h : List (Nat × Nat)) (s : St) (a b : Nat),
    Go c0 (a + b) (denS (fun _ => 0) s) → Go c0 (drive f k h s a b).2 (denS (fun _ => 0) (drive f k h s a b).1)
  | 0, _, _, _, _, _, h => h
  | f + 1, k, h, s, a, b, hs => by
    unfold drive
    dsimp only
    split
    · rename_i s' n hj
      split at hj
      · cases hj
      · split at hj
        · cases hj
        · exact drive_sound f _ _ _ _ _ ((hs.trans (jump_sound hj)).of_eq rfl (by omega) rfl)
    · split
      · exact hs
      · rename_i s' c hm
        have h1 := hs.trans (mstep_sound _ hm)
        split
        · exact drive_sound f _ _ _ _ _ (h1.of_eq rfl (by omega) rfl)
        · exact drive_sound f _ _ _ _ _ (h1.of_eq rfl (by omega) rfl)

/-- The run from blank tape: `f` rules or jumps. -/
def fast (f : Nat) : St × Nat := drive f 0 [] (.A, [], []) 0 0

theorem fast_sound (f : Nat) : ∃ c, steps (fast f).2 init = some c :=
  ⟨_, drive_sound f 0 [] (.A, [], []) 0 0 (Go.refl _)⟩

/-- No halt in the first N steps, when the fast run makes at least N. -/
theorem runs_of_fast {f N : Nat} (h : N ≤ (fast f).2) : ∃ c, steps N init = some c := by
  have ⟨c, hc⟩ := fast_sound f
  exact steps_le H39050.trans (b := (fast f).2 - N) (by rw [Nat.add_sub_cancel' h]; exact hc)

end H39050.Fast
