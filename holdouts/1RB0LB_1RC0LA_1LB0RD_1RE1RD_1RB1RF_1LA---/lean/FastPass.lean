import GapPass

/-!
# Very many passes in a few arithmetic operations

* `Go n d z c z'`: `d` passes of kind S over the gaps `z`, together at least `n` steps, give `c` gaps 3 to the front and leave `z'`.
* `layer`: three passes over `1, 1, 3^m, z` are one pass over `z` and use up one of the `m` gaps 3.
* A `Rule` is a whole cycle of the front part of the list: while the part behind a long run of gaps 3 takes `p` passes, the front
  part `k` comes back to itself and the run gains `g` gaps.  `checkRule` proves a rule by running the cycle once with a *hole* in place
  of the unknown part (`Seq`), and `leap` then uses it for as many cycles at once as the part behind allows.

Everything works on run-length coded lists.  `no_halt_of_run` turns a computed chain of leaps into a number of steps without a halt.
-/

set_option autoImplicit false

namespace H104106

open TM

/-! ## Passes of kind S -/

inductive Go : Nat → Nat → List Nat → Nat → List Nat → Prop
  | nil (z : List Nat) : Go 0 0 z 0 z
  | three {n d c : Nat} {z z' : List Nat} : Go n d z c z' → Go n d (3 :: z) (c + 1) z'
  | pass {n m d c : Nat} {z y z' : List Nat} : P m z false y → Go n d y c z' → Go (m + n) (d + 1) z c z'

theorem Go.trans {n₁ n₂ d₁ d₂ c₁ c₂ : Nat} {x y z : List Nat} (h : Go n₁ d₁ x c₁ y) (k : Go n₂ d₂ y c₂ z) :
    Go (n₁ + n₂) (d₁ + d₂) x (c₁ + c₂) z := by
  induction h with
  | nil => simpa using k
  | three _ ih => rw [show ∀ c, c + 1 + c₂ = c + c₂ + 1 by omega]; exact .three (ih k)
  | pass p _ ih => rw [show ∀ d, d + 1 + d₂ = d + d₂ + 1 by omega, Nat.add_assoc]; exact .pass p (ih k)

theorem Go.one {n : Nat} {z z' : List Nat} (h : P n z false z') : Go n 1 z 0 z' := .pass h (.nil _)

theorem Go.threes (k : Nat) {n d c : Nat} {z z' : List Nat} (h : Go n d z c z') : Go n d (List.replicate k 3 ++ z) (c + k) z' := by
  induction k with
  | zero => exact h
  | succ k ih => rw [List.replicate_succ]; exact .three ih

theorem P.threes (j : Nat) {n : Nat} {z z' : List Nat} {k : Bool} (h : P n z k z') :
    P (n + j) (List.replicate j 3 ++ z) k (List.replicate j 3 ++ z') := by
  induction j with
  | zero => exact h
  | succ j ih => rw [List.replicate_succ]; exact .three ih

/-- **One layer of the counter**: `d` passes over `z` are `3 d` passes over `1, 1, 3^m, z`. -/
theorem layer {n d c : Nat} {z z' : List Nat} (h : Go n d z c z') :
    ∀ m, d ≤ m → Go n (3 * d) (1 :: 1 :: (List.replicate m 3 ++ z)) 0 (1 :: 1 :: (List.replicate (m + c - d) 3 ++ z')) := by
  induction h with
  | nil z => intro m _; exact .nil _
  | @three n d c z z' _ ih =>
    intro m hm
    have := ih (m + 1) (by omega)
    rw [show m + 1 + c - d = m + (c + 1) - d by omega] at this
    rwa [List.replicate_succ', List.append_assoc] at this
  | @pass n l d c z y z' p _ ih =>
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have := ih k (by omega)
    rw [show k + 1 + c - (d + 1) = k + c - d by omega, show 3 * (d + 1) = 3 * d + 1 + 1 + 1 by omega,
      show l + n = 0 + (l + (0 + n)) by omega]
    exact .pass (.one 0 _) (.pass (.zeroF (.zeroS (.weak (P.threes (k + 1) p) (by omega)))) (.pass (.big 1 _) this))

/-- `d` passes behind `j` gaps 3. -/
theorem run_go {n d c : Nat} {z z' : List Nat} (h : Go n d z c z') : ∀ j,
    Run n (rec (List.replicate j 3 ++ z)) (rec (List.replicate (j + d + c) 3 ++ z')) := by
  induction h with
  | nil z => intro j; exact .refl _
  | @three n d c z z' _ ih =>
    intro j
    rw [show List.replicate j 3 ++ 3 :: z = List.replicate (j + 1) 3 ++ z by rw [List.replicate_succ', List.append_assoc]; rfl,
      show j + d + (c + 1) = j + 1 + d + c by omega]
    exact ih (j + 1)
  | @pass n m d c z y z' p _ ih =>
    intro j
    rw [show j + (d + 1) + c = j + 1 + d + c by omega]
    exact ((rec_pass (P.threes j p)).trans (ih (j + 1))).weaken (by omega)

/-! ## The unknown part of the list -/

/-- `y 0, y 1, …, y B`: each is one pass of kind S after the one before; `V` adds up their steps. -/
def Seq (B : Nat) (y : Nat → List Nat) (V : Nat → Nat) : Prop :=
  ∀ i, i < B → ∃ n, V (i + 1) ≤ n + V i ∧ P n (y i) false (y (i + 1))

theorem Go.seq {n d c : Nat} {z z' : List Nat} (h : Go n d z c z') :
    ∃ y V, Seq d y V ∧ y 0 = z ∧ y d = List.replicate c 3 ++ z' ∧ V 0 = 0 ∧ V d = n := by
  induction h with
  | nil z => exact ⟨fun _ => z, fun _ => 0, fun i h => absurd h (Nat.not_lt_zero i), rfl, rfl, rfl, rfl⟩
  | @three n d c z z' _ ih =>
    obtain ⟨y, V, hs, h0, h1, h2, h3⟩ := ih
    refine ⟨fun i => 3 :: y i, V, fun i hi => ?_, by simp only [h0], by simp only [h1, List.replicate_succ, List.cons_append], h2, h3⟩
    obtain ⟨m, hm, p⟩ := hs i hi
    exact ⟨m + 1, by omega, .three p⟩
  | @pass n m d c z y₁ z' p _ ih =>
    obtain ⟨y, V, hs, h0, h1, h2, h3⟩ := ih
    refine ⟨fun i => match i with | 0 => z | i + 1 => y i, fun i => match i with | 0 => 0 | i + 1 => m + V i, fun i hi => ?_, rfl, h1, rfl,
      by simp only [h3]⟩
    cases i with
    | zero => exact ⟨m, by simp only [h2]; omega, by simp only [h0]; exact p⟩
    | succ i =>
      obtain ⟨l, hl, q⟩ := hs i (by omega)
      exact ⟨l, by simp only; omega, q⟩

theorem Seq.go {B : Nat} {y : Nat → List Nat} {V : Nat → Nat} (h : Seq B y V) (i : Nat) :
    ∀ d, i + d ≤ B → ∃ n, V (i + d) ≤ n + V i ∧ Go n d (y i) 0 (y (i + d))
  | 0, _ => ⟨0, by simp, .nil _⟩
  | d + 1, hd => by
    obtain ⟨n, hn, g⟩ := h.go i d (by omega)
    obtain ⟨m, hm, p⟩ := h (i + d) (by omega)
    exact ⟨n + m, by rw [← Nat.add_assoc]; omega, g.trans (.one p)⟩

theorem Seq.shift {B : Nat} {y : Nat → List Nat} {V : Nat → Nat} (h : Seq B y V) (j : Nat) {B' : Nat} (hB : j + B' ≤ B) :
    Seq B' (fun i => y (j + i)) (fun i => V (j + i)) :=
  fun i hi => h (j + i) (by omega)

/-- What stands behind the list: nothing (`h = false`), or a hole that takes up to `B` passes. -/
def Ok (h : Bool) (B : Nat) (y : Nat → List Nat) (V : Nat → Nat) : Prop :=
  (h = false → ∀ i, y i = []) ∧ (h = true → Seq B y V)

/-! ## Run-length coded lists -/

/-- Runs `(gap, how many)`, nearest first. -/
abbrev R := List (Nat × Nat)

def flat : R → List Nat
  | [] => []
  | (v, c) :: L => List.replicate c v ++ flat L

def push (v c : Nat) (L : R) : R :=
  if c = 0 then L else
  match L with
  | [] => [(v, c)]
  | (w, k) :: L' => if v = w then (v, c + k) :: L' else (v, c) :: L

theorem flat_push (v c : Nat) (L : R) : flat (push v c L) = List.replicate c v ++ flat L := by
  unfold push
  split
  · subst_vars; rfl
  · split
    · rfl
    · split
      · subst_vars; simp only [flat]; rw [← List.append_assoc, List.replicate_append_replicate]
      · rfl

theorem flat_append (K L : R) : flat (K ++ L) = flat K ++ flat L := by
  induction K with
  | nil => rfl
  | cons a K ih => obtain ⟨v, c⟩ := a; simp only [List.cons_append, flat, ih, List.append_assoc]

/-- The list without its first gap. -/
def less (v c : Nat) (L : R) : R := if c = 0 then L else (v, c) :: L

theorem flat_less (v c : Nat) (L : R) : flat ((v, c + 1) :: L) = v :: flat (less v c L) := by
  unfold less
  split
  · subst_vars; rfl
  · rfl

/-- The first gap and the rest. -/
def pop : R → Option (Nat × R)
  | [] => none
  | (_, 0) :: L => pop L
  | (v, c + 1) :: L => some (v, less v c L)

theorem pop_none : ∀ {L : R}, pop L = none → flat L = []
  | [], _ => rfl
  | (_, 0) :: L, h => pop_none (L := L) h
  | (_, _ + 1) :: _, h => by cases h

theorem pop_some : ∀ {L L' : R} {v : Nat}, pop L = some (v, L') → flat L = v :: flat L'
  | (_, 0) :: L, _, _, h => pop_some (L := L) h
  | (w, c + 1) :: L, _, _, h => by
    simp only [pop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact flat_less _ _ _

/-- The gaps of a list with the part behind it after `i` passes. -/
def All (y : Nat → List Nat) (L : R) (i : Nat) : List Nat := flat L ++ y i

/-- One pass; `i` counts the passes over the hole. -/
def one (h : Bool) (B : Nat) : Nat → R → Nat → Option (Bool × R × Nat)
  | 0, _, _ => none
  | _ + 1, [], i => if h then (if i < B then some (false, [], i + 1) else none) else some (false, [(1, 1)], i)
  | f + 1, (_, 0) :: L, i => one h B f L i
  | f + 1, (3, c + 1) :: L, i => (one h B f L i).map fun r => (r.1, push 3 (c + 1) r.2.1, r.2.2)
  | f + 1, (0, c + 1) :: L, i =>
    match one h B f ((0, c) :: L) i with
    | none => none
    | some (true, L', j) => some (false, L', j)
    | some (false, L', j) =>
      match pop L' with
      | some (s, A) => some (true, push (s + 2) 1 A, j)
      | none => if h then none else some (true, [], j)
  | _ + 1, (1, c + 1) :: L, i =>
    match pop (less 1 c L) with
    | none => if h then none else some (false, [(0, 1)], i)
    | some (0, _) => none
    | some (s + 1, A) => some (false, push 0 1 (push s 1 A), i)
  | _ + 1, (2, c + 1) :: L, i =>
    match pop (less 2 c L) with
    | none => if h then none else some (false, [], i)
    | some (s, A) => some (false, push (s + 1) 1 A, i)
  | _ + 1, (v + 4, c + 1) :: L, i => some (false, push 1 1 (push v 1 (less (v + 4) c L)), i)

section
variable {h : Bool} {B : Nat} {y : Nat → List Nat} {V : Nat → Nat}

theorem one_good (ok : Ok h B y V) : ∀ (f : Nat) (L : R) (i : Nat) (k : Bool) (L' : R) (j : Nat), one h B f L i = some (k, L', j) →
    ∃ n, V j ≤ n + V i ∧ P n (All y L i) k (All y L' j)
  | 0, _, _, _, _, _, e => by cases e
  | f + 1, [], i, k, L', j, e => by
    unfold one at e
    split at e
    · next hh =>
      split at e
      · next hi => cases e; exact ok.2 hh i hi
      · cases e
    · next hh =>
      cases e
      have := ok.1 (by simpa using hh)
      exact ⟨0, by omega, by simp only [All, this]; exact .nil⟩
  | f + 1, (v, 0) :: L, i, k, L', j, e => by unfold one at e; exact one_good ok f L i k L' j e
  | f + 1, (3, c + 1) :: L, i, k, L', j, e => by
    unfold one at e
    cases e1 : one h B f L i with
    | none => rw [e1] at e; cases e
    | some r =>
      rw [e1] at e; cases e
      obtain ⟨n, hn, p⟩ := one_good ok f L i _ _ _ e1
      refine ⟨n, hn, ?_⟩
      simp only [All, flat_push, flat, List.append_assoc]
      exact .weak (p.threes (c + 1)) (by omega)
  | f + 1, (0, c + 1) :: L, i, k, L', j, e => by
    unfold one at e
    have hz : All y ((0, c + 1) :: L) i = 0 :: All y ((0, c) :: L) i := rfl
    rw [hz]
    split at e
    · cases e
    · next L₁ j₁ e1 =>
      cases e
      obtain ⟨n, hn, p⟩ := one_good ok f _ i _ _ _ e1
      exact ⟨n, hn, .zeroF p⟩
    · next L₁ j₁ e1 =>
      obtain ⟨n, hn, p⟩ := one_good ok f _ i _ _ _ e1
      split at e
      · next s A e2 =>
        cases e
        refine ⟨n, hn, ?_⟩
        simp only [All, pop_some e2, List.cons_append] at p
        simp only [All, flat_push]
        exact .zeroS p
      · next e2 =>
        split at e
        · cases e
        · next hh =>
          cases e
          have := ok.1 (by simpa using hh)
          refine ⟨n, hn, ?_⟩
          rw [show All y L₁ _ = [] by simp only [All, pop_none e2, this]; rfl] at p
          rw [show All y [] _ = [] by simp only [All, this]; rfl]
          exact .zeroS_nil p
  | f + 1, (1, c + 1) :: L, i, k, L', j, e => by
    unfold one at e
    refine ⟨0, ?_⟩
    simp only [All, flat_less]
    split at e
    · next e1 =>
      split at e
      · cases e
      · next hh =>
        cases e
        have := ok.1 (by simpa using hh)
        rw [pop_none e1, this]
        exact ⟨by omega, .one_nil⟩
    · cases e
    · next s A e1 =>
      cases e
      rw [pop_some e1]
      simp only [flat_push]
      exact ⟨by omega, .one _ _⟩
  | f + 1, (2, c + 1) :: L, i, k, L', j, e => by
    unfold one at e
    refine ⟨0, ?_⟩
    simp only [All, flat_less]
    split at e
    · next e1 =>
      split at e
      · cases e
      · next hh =>
        cases e
        have := ok.1 (by simpa using hh)
        rw [pop_none e1, this]
        exact ⟨by omega, .two_nil⟩
    · next s A e1 =>
      cases e
      rw [pop_some e1]
      simp only [flat_push]
      exact ⟨by omega, .two _ _⟩
  | f + 1, (v + 4, c + 1) :: L, i, k, L', j, e => by
    unfold one at e
    cases e
    refine ⟨0, by omega, ?_⟩
    simp only [All, flat_less, flat_push]
    exact .big _ _

end

/-! ## The passes, by layers -/

structure Adv where
  /-- passes -/
  d : Nat
  /-- gaps 3 given to the front -/
  c : Nat
  L : R
  /-- passes over the hole -/
  i : Nat
  /-- the next pass is of kind F (only a hint) -/
  last : Bool

/-- Up to `N` passes of kind S. -/
def adv (h : Bool) (B : Nat) : Nat → Nat → Nat → Nat → R → Nat → Adv
  | 0, _, d, c, L, i => ⟨d, c, L, i, false⟩
  | f + 1, N, d, c, L, i =>
    let single := fun _ : Unit =>
      if N = 0 then ⟨d, c, L, i, false⟩ else
      match one h B (2 ^ 62) L i with
      | some (false, L', j) => adv h B f (N - 1) (d + 1) c L' j
      | some (true, _) => ⟨d, c, L, i, true⟩
      | none => ⟨d, c, L, i, false⟩
    match L with
    | [] => if h then ⟨d + min N (B - i), c, [], i + min N (B - i), false⟩ else single ()
    | (3, k) :: L' => adv h B f N d (c + k) L' i
    | (1, 2) :: (3, m) :: L' =>
      let r := adv h B f (min m (N / 3)) 0 0 L' i
      if r.d ≤ m && (r.last || 0 < r.d) then
        let L'' := (1, 2) :: push 3 (m + r.c - r.d) r.L
        if r.last then
          match one h B (2 ^ 62) L'' r.i with
          | some (false, A, j) => ⟨d + 3 * r.d + 1, c, A, j, true⟩
          | _ => ⟨d + 3 * r.d, c, L'', r.i, false⟩
        else adv h B f (N - 3 * r.d) (d + 3 * r.d) c L'' r.i
      else single ()
    | _ => single ()

section
variable {h : Bool} {B : Nat} {y : Nat → List Nat} {V : Nat → Nat}

/-- What `adv` returns is right. -/
def Good (y : Nat → List Nat) (V : Nat → Nat) (d c : Nat) (L : R) (i : Nat) (r : Adv) : Prop :=
  ∃ a b n, r.d = d + a ∧ r.c = c + b ∧ V r.i ≤ n + V i ∧ Go n a (All y L i) b (All y r.L r.i)

theorem Good.refl (d c : Nat) (L : R) (i : Nat) (b : Bool) : Good y V d c L i ⟨d, c, L, i, b⟩ :=
  ⟨0, 0, 0, rfl, rfl, by simp, .nil _⟩

theorem Good.go {d c a b n i j : Nat} {L L' : R} {r : Adv} (g : Go n a (All y L i) b (All y L' j)) (hn : V j ≤ n + V i)
    (k : Good y V (d + a) (c + b) L' j r) : Good y V d c L i r := by
  obtain ⟨a', b', n', h1, h2, h3, h4⟩ := k
  exact ⟨a + a', b + b', n + n', by omega, by omega, by omega, g.trans h4⟩

theorem Good.pass (ok : Ok h B y V) {d c f i j : Nat} {L L' : R} {r : Adv} (e : one h B f L i = some (false, L', j))
    (k : Good y V (d + 1) c L' j r) : Good y V d c L i r := by
  obtain ⟨n, hn, p⟩ := one_good ok _ _ _ _ _ _ e
  exact .go (.one p) hn k

/-- A layer, on run-length coded lists. -/
theorem layer_flat {n a b m i j : Nat} {L L' : R} (g : Go n a (All y L i) b (All y L' j)) (hm : a ≤ m) :
    Go n (3 * a) (All y ((1, 2) :: (3, m) :: L) i) 0 (All y ((1, 2) :: push 3 (m + b - a) L') j) := by
  simp only [All, flat, flat_push, List.append_assoc]
  exact layer g m hm

theorem adv_good (ok : Ok h B y V) : ∀ (f N d c : Nat) (L : R) (i : Nat), Good y V d c L i (adv h B f N d c L i)
  | 0, _, d, c, L, i => .refl d c L i false
  | f + 1, N, d, c, L, i => by
    have hsingle : Good y V d c L i (if N = 0 then ⟨d, c, L, i, false⟩ else
        match one h B (2 ^ 62) L i with
        | some (false, L', j) => adv h B f (N - 1) (d + 1) c L' j
        | some (true, _) => ⟨d, c, L, i, true⟩
        | none => ⟨d, c, L, i, false⟩) := by
      split
      · exact .refl _ _ _ _ _
      · split
        · next e => exact .pass ok e (adv_good ok f _ _ _ _ _)
        · exact .refl _ _ _ _ _
        · exact .refl _ _ _ _ _
    unfold adv
    simp only
    split
    · split
      · next hh =>
        generalize hq : min N (B - i) = q
        by_cases hi : i ≤ B
        · obtain ⟨n, hn, g⟩ := (ok.2 hh).go i q (by omega)
          exact ⟨q, 0, n, rfl, rfl, hn, g⟩
        · obtain rfl : q = 0 := by omega
          exact .refl _ _ _ _ _
      · exact hsingle
    · next k L' =>
      refine .go (a := 0) (b := k) (n := 0) (L' := L') (j := i) ?_ (by omega) (adv_good ok f _ _ _ _ _)
      have := (Go.nil (All y L' i)).threes k
      rw [Nat.zero_add] at this
      simpa only [All, flat, List.append_assoc] using this
    · next m L' =>
      have hr := adv_good ok f (min m (N / 3)) 0 0 L' i
      generalize adv h B f (min m (N / 3)) 0 0 L' i = r at hr
      split
      · next hm =>
        obtain ⟨a, b, n, h1, h2, h3, h4⟩ := hr
        rw [Nat.zero_add] at h1 h2
        have hm : r.d ≤ m := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1
        have g := layer_flat h4 (m := m) (by omega)
        rw [← h1, ← h2] at g
        refine .go g h3 ?_
        split
        · split
          · next e => exact .pass ok e (.refl _ _ _ _ _)
          · exact .refl _ _ _ _ _
        · exact adv_good ok f _ _ _ _ _
      · exact hsingle
    · exact hsingle

end

/-! ## Jumps -/

/-- A lower bound for the steps so far, the list, and the passes over the hole so far. -/
abbrev S := Nat × R × Nat

/-- One jump: all passes of kind S up to the next one of kind F, and that one. -/
def jump (h : Bool) (B : Nat) (x : S) : S :=
  let r := adv h B (2 ^ 62) (2 ^ (4 * x.2.1.length + 60)) 0 0 x.2.1 x.2.2
  let L := push 3 (r.d + r.c) r.L
  match one h B (2 ^ 62) L r.i with
  | some (true, L', j) => (x.1, push 1 2 L', j)
  | some (false, L', j) => (x.1, push 3 1 L', j)
  | none => (x.1, L, r.i)

/-- From the start `c` the machine reaches the visit `x`. -/
def At (y : Nat → List Nat) (V : Nat → Nat) (c : Config) (x : S) : Prop :=
  ∃ n, x.1 + V x.2.2 ≤ n + V 0 ∧ Run n c (rec (All y x.2.1 x.2.2))

section
variable {h : Bool} {B : Nat} {y : Nat → List Nat} {V : Nat → Nat} {c : Config}

theorem jump_at (ok : Ok h B y V) {x : S} (hx : At y V c x) : At y V c (jump h B x) := by
  unfold jump
  simp only
  obtain ⟨a, b, n, h1, h2, h3, h4⟩ := adv_good ok (2 ^ 62) (2 ^ (4 * x.2.1.length + 60)) 0 0 x.2.1 x.2.2
  generalize adv h B (2 ^ 62) (2 ^ (4 * x.2.1.length + 60)) 0 0 x.2.1 x.2.2 = r at *
  obtain ⟨l, hl, hr⟩ := hx
  have q := run_go h4 0
  rw [show 0 + a + b = r.d + r.c by omega] at q
  have q : Run (l + n) c (rec (All y (push 3 (r.d + r.c) r.L) r.i)) := by
    simp only [All, flat_push, List.append_assoc]; exact hr.trans q
  split
  · next L' j e =>
    obtain ⟨m, hm, p⟩ := one_good ok _ _ _ _ _ _ e
    refine ⟨l + n + m, by simp only; omega, ?_⟩
    simp only [All, flat_push, List.append_assoc]
    exact (q.trans (rec_pass p)).weaken (by omega)
  · next L' j e =>
    obtain ⟨m, hm, p⟩ := one_good ok _ _ _ _ _ _ e
    refine ⟨l + n + m, by simp only; omega, ?_⟩
    simp only [All, flat_push, List.append_assoc]
    exact (q.trans (rec_pass p)).weaken (by omega)
  · exact ⟨l + n, by simp only; omega, q⟩

end

/-! ## Whole cycles of the front part -/

/-- The front part `k`, before at least `M` gaps 3, comes back after `p` passes over the rest; the run of gaps 3 gains `g`. -/
structure Rule where
  k : R
  M : Nat
  p : Nat
  g : Nat

/-- The list `k, 3^N, z`. -/
def front (k : R) (N : Nat) (z : List Nat) : List Nat := flat k ++ (List.replicate N 3 ++ z)

def Valid (r : Rule) : Prop := 1 ≤ r.g ∧ ∀ (N a : Nat) (y : Nat → List Nat) (V : Nat → Nat), r.M + a ≤ N → Seq r.p y V →
  ∃ t, a + V r.p ≤ t + V 0 ∧ Run t (rec (front r.k N (y 0))) (rec (front r.k (N + r.g) (y r.p)))

/-- `q` cycles at once. -/
theorem Valid.iter {r : Rule} (v : Valid r) : ∀ (q N a : Nat) (y : Nat → List Nat) (V : Nat → Nat), r.M + a ≤ N → Seq (q * r.p) y V →
    ∃ t, q * (2 * a + q) + 2 * V (q * r.p) ≤ 2 * t + q + 2 * V 0 ∧
      Run t (rec (front r.k N (y 0))) (rec (front r.k (N + q * r.g) (y (q * r.p))))
  | 0, N, a, y, V, _, _ => ⟨0, by simp, by simpa using .refl _⟩
  | q + 1, N, a, y, V, hN, s => by
    have hp : (q + 1) * r.p = r.p + q * r.p := by rw [Nat.succ_mul, Nat.add_comm]
    have hg : (q + 1) * r.g = r.g + q * r.g := by rw [Nat.succ_mul, Nat.add_comm]
    rw [hp] at s
    have s0 : Seq r.p y V := fun i hi => s i (by omega)
    obtain ⟨t, ht, h1⟩ := v.2 N a y V hN s0
    have hg1 := v.1
    obtain ⟨u, hu, h2⟩ := v.iter q (N + r.g) (a + 1) _ _ (by omega) (s.shift r.p (Nat.le_refl _))
    simp only [Nat.add_zero] at hu h2
    refine ⟨t + u, ?_, ?_⟩
    · rw [hp]
      have e1 : q * (2 * (a + 1) + q) = q * (2 * a + q) + 2 * q := by
        rw [show 2 * (a + 1) + q = 2 * a + q + 2 by omega, Nat.mul_add, Nat.mul_comm q 2]
      have e2 : (q + 1) * (2 * a + (q + 1)) = q * (2 * a + q) + q + (2 * a + q + 1) := by
        rw [Nat.succ_mul, show 2 * a + (q + 1) = 2 * a + q + 1 by omega, Nat.mul_succ]
      omega
    · rw [hp, hg, ← Nat.add_assoc]; exact h1.trans h2

/-- The rest of `L` behind the front part `k`. -/
def strip : R → R → Option R
  | [], L => some L
  | a :: k, b :: L => if a = b then strip k L else none
  | _ :: _, [] => none

theorem strip_some : ∀ {k L A : R}, strip k L = some A → L = k ++ A
  | [], L, A, e => by cases e; rfl
  | a :: k, b :: L, A, e => by
    unfold strip at e
    split at e
    · subst_vars; rw [strip_some e]; rfl
    · cases e

/-- As many cycles of the rule at once as the part behind allows. -/
def useRule (h : Bool) (B : Nat) (r : Rule) (x : S) : Option S :=
  match strip r.k x.2.1 with
  | some ((3, N) :: v :: L) =>
    if N < r.M then none else
    let q := (adv h B (2 ^ 62) (2 ^ (4 * L.length + 60)) 0 0 (v :: L) x.2.2).d / r.p
    if q < 2 then none else
    let u := adv h B (2 ^ 62) (q * r.p) 0 0 (v :: L) x.2.2
    if u.d = q * r.p then some (x.1 + q * (q - 1) / 2, r.k ++ push 3 (N + q * r.g + u.c) u.L, u.i) else none
  | _ => none

def firstRule (h : Bool) (B : Nat) (x : S) : List Rule → Option S
  | [] => none
  | r :: rs => match useRule h B r x with
    | some x' => some x'
    | none => firstRule h B x rs

/-- One leap of the fast run: many cycles of a rule, or one jump. -/
def leap (rs : List Rule) (h : Bool) (B : Nat) (x : S) : S := (firstRule h B x rs).getD (jump h B x)

section
variable {h : Bool} {B : Nat} {y : Nat → List Nat} {V : Nat → Nat} {c : Config}

theorem useRule_at (ok : Ok h B y V) {r : Rule} (v : Valid r) {x x' : S} (e : useRule h B r x = some x') (hx : At y V c x) :
    At y V c x' := by
  unfold useRule at e
  split at e
  · next N w L e1 =>
    split at e
    · cases e
    · next hN =>
      simp only at e
      split at e
      · cases e
      · generalize (adv h B (2 ^ 62) (2 ^ (4 * L.length + 60)) 0 0 (w :: L) x.2.2).d / r.p = q at e
        obtain ⟨a, b, n, h1, h2, h3, h4⟩ := adv_good ok (2 ^ 62) (q * r.p) 0 0 (w :: L) x.2.2
        generalize adv h B (2 ^ 62) (q * r.p) 0 0 (w :: L) x.2.2 = u at *
        split at e
        · next hd =>
          cases e
          obtain ⟨l, hl, hr⟩ := hx
          obtain ⟨y', V', s, y0, y1, V0, V1⟩ := h4.seq
          obtain rfl : a = q * r.p := by omega
          obtain rfl : b = u.c := by omega
          obtain ⟨t, ht, hs⟩ := v.iter q N 0 y' V' (by omega) s
          rw [y0, y1] at hs
          refine ⟨l + t, ?_, ?_⟩
          · simp only
            have : q * (q - 1) + q = q * (2 * 0 + q) := by
              cases q with
              | zero => rfl
              | succ m => rw [show 2 * 0 + (m + 1) = m + 1 by omega, Nat.add_sub_cancel, Nat.mul_succ]
            omega
          · refine hr.trans ?_
            have e2 : All y x.2.1 x.2.2 = front r.k N (All y (w :: L) x.2.2) := by
              simp only [All, front, strip_some e1, flat_append, List.append_assoc]
              rw [show flat ((3, N) :: w :: L) = List.replicate N 3 ++ flat (w :: L) from rfl, List.append_assoc]
            have e3 : All y (r.k ++ push 3 (N + q * r.g + u.c) u.L) u.i =
                front r.k (N + q * r.g) (List.replicate u.c 3 ++ All y u.L u.i) := by
              simp only [All, front, flat_append, flat_push, List.append_assoc]
              rw [← List.append_assoc (List.replicate (N + q * r.g) 3), List.replicate_append_replicate]
            simp only [e2, e3]
            exact hs
        · cases e
  · cases e

theorem firstRule_at (ok : Ok h B y V) {x x' : S} (hx : At y V c x) : ∀ {rs : List Rule}, (∀ r ∈ rs, Valid r) →
    firstRule h B x rs = some x' → At y V c x'
  | [], _, e => by cases e
  | r :: rs, v, e => by
    unfold firstRule at e
    split at e
    · next e1 => cases e; exact useRule_at ok (v r (List.mem_cons_self ..)) e1 hx
    · exact firstRule_at ok hx (fun r hr => v r (List.mem_cons_of_mem _ hr)) e

theorem leap_at (ok : Ok h B y V) {rs : List Rule} (v : ∀ r ∈ rs, Valid r) {x : S} (hx : At y V c x) : At y V c (leap rs h B x) := by
  unfold leap
  cases e : firstRule h B x rs with
  | none => exact jump_at ok hx
  | some x' => exact firstRule_at ok hx v e

end

/-! ## The proof of a rule: one cycle with a hole behind it -/

/-- Does the run from `x` reach `goal` within `n` steps? -/
def reaches (rs : List Rule) (B : Nat) (goal : R × Nat) : Nat → S → Bool
  | 0, _ => false
  | n + 1, x => let x' := leap rs true B x; if x'.2 = goal then true else reaches rs B goal n x'

def checkRule (rs : List Rule) (n : Nat) (r : Rule) : Bool :=
  1 ≤ r.p && 1 ≤ r.g && reaches rs r.p (r.k ++ [(3, r.M + r.g)], r.p) n (0, r.k ++ [(3, r.M)], 0)

theorem reaches_at {rs : List Rule} {B : Nat} {y : Nat → List Nat} {V : Nat → Nat} {c : Config} (ok : Ok true B y V)
    (v : ∀ r ∈ rs, Valid r) {goal : R × Nat} : ∀ (n : Nat) {x : S}, reaches rs B goal n x = true → At y V c x → At y V c (0, goal)
  | 0, _, e, _ => by cases e
  | n + 1, x, e, hx => by
    unfold reaches at e
    have h1 := leap_at ok v hx
    simp only at e
    split at e
    · next hg =>
      obtain ⟨l, hl, hr⟩ := h1
      rw [hg] at hl hr
      exact ⟨l, by simp only; omega, hr⟩
    · exact reaches_at ok v n e h1

theorem checkRule_valid {rs : List Rule} {n : Nat} {r : Rule} (v : ∀ r ∈ rs, Valid r) (e : checkRule rs n r = true) : Valid r := by
  simp only [checkRule, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨hp, hg⟩, e⟩ := e
  refine ⟨hg, fun N a y V hN s => ?_⟩
  have ok : Ok true r.p (fun i => List.replicate (N - r.M) 3 ++ y i) (fun i => V i + i * a) := by
    refine ⟨(by intro h; cases h), fun _ i hi => ?_⟩
    obtain ⟨m, hm, p⟩ := s i hi
    exact ⟨m + (N - r.M), by simp only [Nat.succ_mul]; omega, p.threes _⟩
  have fr : ∀ K, All (fun i => List.replicate (N - r.M) 3 ++ y i) (r.k ++ [(3, r.M + K)]) = fun i => front r.k (N + K) (y i) := by
    intro K; funext i
    simp only [All, front, flat_append, flat, List.append_nil, List.append_assoc]
    rw [← List.append_assoc (List.replicate (r.M + K) 3), List.replicate_append_replicate, show r.M + K + (N - r.M) = N + K by omega]
  have h0 := congrFun (fr 0) 0
  simp only [Nat.add_zero] at h0
  obtain ⟨t, ht, hr⟩ := reaches_at (c := rec (front r.k N (y 0))) ok v n e ⟨0, by simp, by simp only [h0]; exact .refl _⟩
  simp only [fr] at hr
  refine ⟨t, ?_, hr⟩
  simp only at ht
  have : a ≤ r.p * a := Nat.le_mul_of_pos_left a hp
  omega

/-- Each rule is checked with the ones before it; the list holds the last one first. -/
def checkRules (n : Nat) : List Rule → Bool
  | [] => true
  | r :: rs => checkRules n rs && checkRule rs n r

theorem checkRules_valid {n : Nat} : ∀ {rs : List Rule}, checkRules n rs = true → ∀ r ∈ rs, Valid r
  | [], _, _, h => by cases h
  | r :: rs, e, r', h => by
    simp only [checkRules, Bool.and_eq_true] at e
    have v := checkRules_valid e.1
    cases h with
    | head => exact checkRule_valid v e.2
    | tail _ h => exact v r' h

/-! ## Runs from blank tape -/

def run (rs : List Rule) : Nat → S → S
  | 0, x => x
  | n + 1, x => run rs n (leap rs false 0 x)

theorem no_halt_of_run {rs : List Rule} {m N n : Nat} {c : Config} {L : R} (h : Run 0 c (rec (flat L)))
    (hr : checkRules m rs = true) (hN : N ≤ (run rs n (0, L, 0)).1) : ∃ d, steps N c = some d := by
  have ok : Ok false 0 (fun _ => []) (fun _ => 0) := ⟨fun _ _ => rfl, fun h => by cases h⟩
  have v := checkRules_valid hr
  have key : ∀ n x, At (fun _ => []) (fun _ => 0) c x → At (fun _ => []) (fun _ => 0) c (run rs n x) := by
    intro n
    induction n with
    | zero => exact fun _ h => h
    | succ n ih => exact fun x hx => ih _ (leap_at ok v hx)
  obtain ⟨t, ht, k, hk, hs⟩ := key n (0, L, 0) ⟨0, Nat.le_refl _, by simpa [All] using h⟩
  obtain ⟨i, rfl⟩ : ∃ i, k = N + i := ⟨k - N, by simp only at ht; omega⟩
  exact steps_le trans hs

end H104106
