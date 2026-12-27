import GapPass

/-!
# Very many passes in a few arithmetic operations

* `Go d z c e z'`: `d` passes of kind S over the gaps `z` give `c` gaps 3 to the gaps in front and leave `z'`.
  `e` is the number of gaps 3 that a layer in front of `z` needs to pay for them.
* `layer`: three passes over `1, 3^m, z` are one pass over `z`; they use up one of the `m` gaps 3 and give one to the front.
* `zero_layer`: three passes over `1, 0, 1, 3^m, z` turn one of the `m` gaps 3 into one for the front and leave `z` alone.

`adv` uses this at every depth, on run-length coded lists, so that the passes from one pass of kind F to the next cost about as many
operations as the list has entries.  `no_halt_of_jumps` turns a computed chain of such jumps into a number of steps without a halt.
-/

set_option autoImplicit false

namespace H49413

open TM

/-! ## Passes of kind S -/

inductive Go : Nat → List Nat → Nat → Nat → List Nat → Prop
  | nil (z : List Nat) : Go 0 z 0 0 z
  | three {d c e : Nat} {z z' : List Nat} : Go d z c e z' → Go d (3 :: z) (c + 1) (e - 1) z'
  | pass {d c e : Nat} {z y z' : List Nat} : P z false y → Go d y c e z' → Go (d + 1) z c (e + 1) z'
  | weak {d c e e' : Nat} {z z' : List Nat} : Go d z c e z' → e ≤ e' → Go d z c e' z'

theorem Go.trans {d₁ d₂ c₁ c₂ e₁ e₂ : Nat} {x y z : List Nat} (h : Go d₁ x c₁ e₁ y) (k : Go d₂ y c₂ e₂ z) :
    Go (d₁ + d₂) x (c₁ + c₂) (max e₁ (e₂ + d₁ - c₁)) z := by
  induction h with
  | nil => simpa using k
  | @three d c e z z' _ ih =>
    rw [show c + 1 + c₂ = c + c₂ + 1 by omega]
    exact .weak (.three (ih k)) (by omega)
  | @pass d c e z y z' p _ ih =>
    rw [show d + 1 + d₂ = d + d₂ + 1 by omega]
    exact .weak (.pass p (ih k)) (by omega)
  | weak _ h ih => exact .weak (ih k) (by omega)

theorem Go.threes (k : Nat) {d c e : Nat} {z z' : List Nat} (h : Go d z c e z') : Go d (List.replicate k 3 ++ z) (c + k) (e - k) z' := by
  induction k with
  | zero => exact h
  | succ k ih => rw [List.replicate_succ]; exact .weak (.three ih) (by omega)

theorem P.threes (n : Nat) {z z' : List Nat} {k : Bool} (h : P z k z') : P (List.replicate n 3 ++ z) k (List.replicate n 3 ++ z') := by
  induction n with
  | zero => exact h
  | succ n ih => rw [List.replicate_succ]; exact .three ih

theorem P.fives (n : Nat) {z z' : List Nat} {k : Bool} (h : P z k z') : P (List.replicate n 5 ++ z) k (List.replicate (3 * n) 1 ++ z') := by
  induction n with
  | zero => exact h
  | succ n ih => rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by omega]; exact .five ih

/-- **One layer of the counter**: `d` passes over `z` are `3 d` passes over `1, 3^m, z`. -/
theorem layer {d c e : Nat} {z z' : List Nat} (h : Go d z c e z') :
    ∀ m, e ≤ m → Go (3 * d) (1 :: (List.replicate m 3 ++ z)) d (2 * d + 1) (1 :: (List.replicate (m + c - d) 3 ++ z')) := by
  induction h with
  | nil z => intro m _; exact .weak (.nil _) (by omega)
  | @three d c e z z' _ ih =>
    intro m hm
    have := ih (m + 1) (by omega)
    rw [show m + 1 + c - d = m + (c + 1) - d by omega] at this
    rwa [List.replicate_succ', List.append_assoc] at this
  | @pass d c e z y z' p _ ih =>
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have := ih k (by omega)
    rw [show k + 1 + c - (d + 1) = k + c - d by omega, show 3 * (d + 1) = 3 * d + 1 + 1 + 1 by omega]
    exact .weak (.pass (.one 3 _) (.pass (.five (.threes k p)) (.pass (.one 1 _) (.three this)))) (by omega)
  | weak _ h ih => intro m hm; exact ih m (by omega)

/-- **The layer `1, 0, 1, 3^m`**: in three passes one of its gaps 3 goes to the front. -/
theorem zero_layer (q k : Nat) (z : List Nat) :
    Go (3 * q) (1 :: 0 :: 1 :: (List.replicate (k + q) 3 ++ z)) q (2 * q) (1 :: 0 :: 1 :: (List.replicate k 3 ++ z)) := by
  induction q with
  | zero => exact .nil _
  | succ q ih =>
    rw [show 3 * (q + 1) = 3 * q + 1 + 1 + 1 by omega]
    refine .weak (.pass (.one 0 _) (.pass (.two _) (.three (.pass ?_ ih)))) (by omega)
    exact .zero 1 _

/-! ## On the machine -/

theorem lead_threes (z : List Nat) : ∀ n, n ≤ lead (List.replicate n 3 ++ z)
  | 0 => Nat.zero_le _
  | n + 1 => by rw [List.replicate_succ, List.cons_append, lead]; exact Nat.succ_le_succ (lead_threes z n)

/-- `d` passes behind `n` gaps 3 take at least `d (d - 1) / 2` steps. -/
theorem run_go {d c e : Nat} {z z' : List Nat} (h : Go d z c e z') : ∀ n, ∃ k, d * (2 * n + d) ≤ 2 * k + d ∧
    steps k (rec (List.replicate n 3 ++ z)) = some (rec (List.replicate (n + d + c) 3 ++ z')) := by
  induction h with
  | nil z => intro n; exact ⟨0, by simp, rfl⟩
  | @three d c e z z' _ ih =>
    intro n
    obtain ⟨k, hk, hs⟩ := ih (n + 1)
    refine ⟨k, Nat.le_trans (Nat.mul_le_mul_left d (by omega)) hk, ?_⟩
    rw [show List.replicate n 3 ++ 3 :: z = List.replicate (n + 1) 3 ++ z by rw [List.replicate_succ', List.append_assoc]; rfl, hs,
      show n + 1 + d + c = n + d + (c + 1) by omega]
  | @pass d c e z y z' p _ ih =>
    intro n
    obtain ⟨k, hk, hs⟩ := ih (n + 1)
    obtain ⟨j, hj, hr⟩ := rec_pass (P.threes n p)
    have := lead_threes z n
    refine ⟨j + k, ?_, ?_⟩
    · have e1 : d * (2 * (n + 1) + d) = d * (2 * n + d) + 2 * d := by
        rw [show 2 * (n + 1) + d = 2 * n + d + 2 by omega, Nat.mul_add, Nat.mul_comm d 2]
      have e2 : (d + 1) * (2 * n + (d + 1)) = d * (2 * n + d) + d + (2 * n + d + 1) := by
        rw [Nat.succ_mul, show 2 * n + (d + 1) = 2 * n + d + 1 by omega, Nat.mul_succ]
      omega
    · refine steps_seq H49413.trans hr ?_
      rw [show n + (d + 1) + c = n + 1 + d + c by omega]; exact hs
  | weak _ _ ih => exact ih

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

theorem flat_push1 (v : Nat) (L : R) : flat (push v 1 L) = v :: flat L := flat_push v 1 L

/-- The first gap and the rest. -/
def pop : R → Option (Nat × R)
  | [] => none
  | (_, 0) :: L => pop L
  | (v, c + 1) :: L => some (v, if c = 0 then L else (v, c) :: L)

theorem pop_none : ∀ {L : R}, pop L = none → flat L = []
  | [], _ => rfl
  | (_, 0) :: L, h => pop_none (L := L) h
  | (_, _ + 1) :: _, h => by cases h

theorem pop_some : ∀ {L L' : R} {v : Nat}, pop L = some (v, L') → flat L = v :: flat L'
  | (_, 0) :: L, _, _, h => pop_some (L := L) h
  | (w, c + 1) :: L, _, _, h => by
    simp only [pop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    split
    · subst_vars; rfl
    · rfl

/-- One pass. -/
def one : Nat → R → Option (Bool × R)
  | 0, _ => none
  | f + 1, (3, c) :: L => (one f L).map fun r => (r.1, push 3 c r.2)
  | f + 1, (5, c) :: L => (one f L).map fun r => (r.1, push 1 (3 * c) r.2)
  | f + 1, L =>
    match pop L with
    | none => some (true, [(1, 1), (0, 1)])
    | some (v, L₁) =>
      match v, pop L₁ with
      | 1, none => some (false, [])
      | 1, some (s, L₂) => some (false, push (s + 2) 1 L₂)
      | 0, none => some (false, [(1, 1), (0, 1)])
      | 0, some (s + 2, L₂) => some (false, push 1 1 (push 0 1 (push s 1 L₂)))
      | 0, some (1, L₂) => (one f L₂).map swap
      | 0, some (0, L₂) =>
        match pop L₂ with
        | some (s + 1, L₃) => (one f (push s 1 L₃)).map swap
        | _ => none
      | 2, none => some (false, [(5, 1), (1, 1), (0, 1)])
      | 2, some (1, L₂) => some (false, push 3 1 (push 0 1 L₂))
      | 2, some (3, L₂) =>
        (one f L₂).map fun r => (false, if r.1 then push 5 1 (push 3 1 r.2) else push 3 1 (push 0 1 (push 1 1 r.2)))
      | 2, some (0, L₂) =>
        match pop L₂ with
        | none => some (true, [(3, 1), (0, 1)])
        | some (1, L₃) => (one f L₃).map fun r => (r.1, push 5 1 r.2)
        | _ => none
      | 2, some (2, L₂) =>
        match pop L₂ with
        | none => some (false, [(3, 1), (0, 1), (3, 1), (1, 1), (0, 1)])
        | some _ => none
      | 4, none => some (true, [(1, 4), (0, 1)])
      | 4, some (s + 1, L₂) => (one f (push s 1 L₂)).map fun r => (r.1, push 1 3 r.2)
      | v + 6, _ => some (true, push 1 1 (push 0 1 (push v 1 L₁)))
      | _, _ => none
where
  swap (r : Bool × R) : Bool × R := (!r.1, if r.1 then push 1 3 r.2 else r.2)

theorem swap_good {z : List Nat} {L L' : R} {k : Bool} {o : Option (Bool × R)}
    (hS : ∀ z', P (flat L) false z' → P z true z') (hF : ∀ z', P (flat L) true z' → P z false (1 :: 1 :: 1 :: z'))
    (ih : ∀ k L', o = some (k, L') → P (flat L) k (flat L')) (h : o.map one.swap = some (k, L')) : P z k (flat L') := by
  cases o with
  | none => cases h
  | some r =>
    obtain ⟨b, M⟩ := r
    have p := ih b M rfl
    cases b <;> cases h
    · exact hS _ p
    · simp only [ite_true, flat_push]; exact hF _ p

theorem one_good : ∀ (f : Nat) (L L' : R) (k : Bool), one f L = some (k, L') → P (flat L) k (flat L')
  | 0, _, _, _, h => by cases h
  | f + 1, L, L', k, h => by
    unfold one at h
    split at h
    · cases h
    · next f' c L₀ e =>
      cases e
      cases e1 : one f L₀ with
      | none => rw [e1] at h; cases h
      | some r => rw [e1] at h; cases h; rw [flat_push]; exact (one_good f L₀ _ _ e1).threes c
    · next f' c L₀ e =>
      cases e
      cases e1 : one f L₀ with
      | none => rw [e1] at h; cases h
      | some r => rw [e1] at h; cases h; rw [flat_push]; exact (one_good f L₀ _ _ e1).fives c
    · next f' e _ _ =>
      cases e
      split at h
      · next e0 => cases h; rw [pop_none e0]; exact .nil
      · next v L₁ e0 =>
        rw [pop_some e0]
        split at h
        · next e1 => cases h; rw [pop_none e1]; exact .one_nil
        · next s L₂ e1 => cases h; rw [pop_some e1, flat_push1]; exact .one _ _
        · next e1 => cases h; rw [pop_none e1]; exact .zero_nil
        · next s L₂ e1 => cases h; rw [pop_some e1]; simp only [flat_push1]; exact .zero _ _
        · next L₂ e1 =>
          rw [pop_some e1]
          exact swap_good (fun _ p => .swapS p) (fun _ p => .swapF p) (fun k L' h => one_good f _ _ _ h) h
        · next L₂ e1 =>
          rw [pop_some e1]
          split at h
          · next s L₃ e2 =>
            rw [pop_some e2]
            refine swap_good (L := push s 1 L₃) ?_ ?_ (fun k L' h => one_good f _ _ _ h) h
            · intro z' p; rw [flat_push1] at p; exact .zerosS p
            · intro z' p; rw [flat_push1] at p; exact .zerosF p
          · cases h
        · next e1 => cases h; rw [pop_none e1]; exact .two_nil
        · next L₂ e1 => cases h; rw [pop_some e1]; simp only [flat_push1]; exact .two _
        · next L₂ e1 =>
          rw [pop_some e1]
          cases e2 : one f L₂ with
          | none => rw [e2] at h; cases h
          | some r =>
            rw [e2] at h
            have p := one_good f L₂ _ _ e2
            obtain ⟨b, M⟩ := r
            cases b <;> cases h
            · simp only [flat_push1, Bool.false_eq_true, ite_false]; exact .twoThreeS p
            · simp only [flat_push1, ite_true]; exact .twoThreeF p
        · next L₂ e1 =>
          rw [pop_some e1]
          split at h
          · next e2 => cases h; rw [pop_none e2]; exact .two_zero
          · next L₃ e2 =>
            rw [pop_some e2]
            cases e3 : one f L₃ with
            | none => rw [e3] at h; cases h
            | some r => rw [e3] at h; cases h; rw [flat_push1]; exact .twoOne (one_good f _ _ _ e3)
          · cases h
        · next L₂ e1 =>
          rw [pop_some e1]
          split at h
          · next e2 => cases h; rw [pop_none e2]; exact .two_two
          · cases h
        · next e1 => cases h; rw [pop_none e1]; exact .four_nil
        · next s L₂ e1 =>
          rw [pop_some e1]
          cases e2 : one f (push s 1 L₂) with
          | none => rw [e2] at h; cases h
          | some r =>
            rw [e2] at h; cases h
            have p := one_good f _ _ _ e2
            rw [flat_push1] at p
            rw [flat_push]; exact .four p
        · cases h; simp only [flat_push1]; exact .big _ _
        · cases h

/-! ## The passes, by layers -/

structure Adv where
  /-- passes -/
  d : Nat
  /-- gaps 3 given to the front -/
  c : Nat
  /-- gaps 3 needed in front -/
  e : Nat
  L : R
  /-- the next pass is of kind F (only a hint) -/
  last : Bool

/-- One of the three phases of the layer `1, 0, 1, 3^m`. -/
def zeroPhase : R → Bool
  | (1, 1) :: (0, 1) :: (1, 1) :: (3, m) :: _ => 4 ≤ m
  | (2, 1) :: (1, 1) :: (3, m) :: _ => 4 ≤ m
  | (0, 1) :: (3, m) :: _ => 4 ≤ m
  | _ => false

/-- As long as this holds, every third pass gives a gap 3 to the front. -/
def regular : R → Bool
  | (1, 1) :: (3, m) :: L => 2 ≤ m || zeroPhase ((1, 1) :: (3, m) :: L)
  | (5, 1) :: (3, _) :: _ => true
  | (1, 3) :: _ => true
  | L => zeroPhase L

/-- Up to `N` passes of kind S.  With `reg` it stops where the passes could give less than one gap 3 in three passes. -/
def adv : Nat → Bool → Nat → Nat → Nat → Nat → R → Adv
  | 0, _, _, d, c, e, L => ⟨d, c, e, L, false⟩
  | f + 1, reg, N, d, c, e, L =>
    let single := fun _ : Unit =>
      if N = 0 || reg && !regular L then ⟨d, c, e, L, false⟩ else
      match one (2 ^ 62) L with
      | some (false, L') => adv f reg (N - 1) (d + 1) c (max e (1 + d - c)) L'
      | some (true, _) => ⟨d, c, e, L, true⟩
      | none => ⟨d, c, e, L, false⟩
    match L with
    | (3, k) :: L' => adv f reg N d (c + k) e L'
    | (1, 1) :: (3, m) :: L' =>
      if m < 2 || N < 3 then single () else
      let r₁ := adv f true (min (3 * (m - 2) / 2 + 1) (N / 3)) 0 0 0 L'
      let r := if r₁.d = 0 && !r₁.last then adv f false (min (m - 1) (N / 3)) 0 0 0 L' else r₁
      if r.e ≤ m then
        let L'' := (1, 1) :: push 3 (m + r.c - r.d) r.L
        if r.last then
          match one (2 ^ 62) L'' with
          | some (false, A) => ⟨d + 3 * r.d + 1, c + r.d, max e (2 * r.d + 1 + d - c), A, true⟩
          | _ => ⟨d + 3 * r.d, c + r.d, max e (2 * r.d + 1 + d - c), L'', false⟩
        else if r.d = 0 then single ()
        else adv f reg (N - 3 * r.d) (d + 3 * r.d) (c + r.d) (max e (2 * r.d + 1 + d - c)) L''
      else ⟨d, c, e, L, false⟩
    | (1, 1) :: (0, 1) :: (1, 1) :: (3, m) :: L' =>
      let q := min (m - 2) (N / 3)
      if q = 0 then single () else
      adv f reg (N - 3 * q) (d + 3 * q) (c + q) (max e (2 * q + d - c)) ((1, 1) :: (0, 1) :: (1, 1) :: (3, m - q) :: L')
    | _ => single ()

/-- What `adv` returns is right. -/
def Good (d c e : Nat) (L : R) (r : Adv) : Prop :=
  ∃ a b s, r.d = d + a ∧ r.c = c + b ∧ e ≤ r.e ∧ s + d ≤ r.e + c ∧ Go a (flat L) b s (flat r.L)

theorem Good.refl (d c e : Nat) (L : R) (b : Bool) (h : d ≤ e + c) : Good d c e L ⟨d, c, e, L, b⟩ :=
  ⟨0, 0, 0, rfl, rfl, Nat.le_refl _, by simpa using h, .nil _⟩

theorem Good.go {d c e e' a b s : Nat} {L L' : R} {r : Adv} (g : Go a (flat L) b s (flat L')) (he : e ≤ e') (hs : s + d ≤ e' + c)
    (h : Good (d + a) (c + b) e' L' r) : Good d c e L r := by
  obtain ⟨a', b', s', h1, h2, h3, h4, h5⟩ := h
  exact ⟨a + a', b + b', max s (s' + a - b), by omega, by omega, by omega, by omega, g.trans h5⟩

theorem Good.pass {d c e : Nat} {L L' : R} {n : Nat} {r : Adv} (hi : d ≤ e + c) (h : one n L = some (false, L'))
    (k : d + 1 ≤ max e (1 + d - c) + c → Good (d + 1) c (max e (1 + d - c)) L' r) : Good d c e L r :=
  .go (a := 1) (b := 0) (s := 1) (.pass (one_good n _ _ _ h) (.nil _)) (by omega) (by omega) (k (by omega))

/-- A layer, on run-length coded lists. -/
theorem layer_flat {a b s m : Nat} {L L' : R} (g : Go a (flat L) b s (flat L')) (h : s ≤ m) :
    Go (3 * a) (flat ((1, 1) :: (3, m) :: L)) a (2 * a + 1) (flat ((1, 1) :: push 3 (m + b - a) L')) := by
  simp only [flat, flat_push]
  exact layer g m h

theorem adv_good : ∀ (f : Nat) (reg : Bool) (N d c e : Nat) (L : R), d ≤ e + c → Good d c e L (adv f reg N d c e L)
  | 0, _, _, d, c, e, L, hi => .refl d c e L false hi
  | f + 1, reg, N, d, c, e, L, hi => by
    have hsingle : Good d c e L (if (N = 0 || reg && !regular L) = true then ⟨d, c, e, L, false⟩ else
        match one (2 ^ 62) L with
        | some (false, L') => adv f reg (N - 1) (d + 1) c (max e (1 + d - c)) L'
        | some (true, _) => ⟨d, c, e, L, true⟩
        | none => ⟨d, c, e, L, false⟩) := by
      split
      · exact .refl _ _ _ _ _ hi
      · split
        · next L' h => exact .pass hi h (adv_good f _ _ _ _ _ _)
        · exact .refl _ _ _ _ _ hi
        · exact .refl _ _ _ _ _ hi
    unfold adv
    simp only
    split
    · next k L' =>
      refine .go (a := 0) (b := k) (s := 0) (L' := L') (e' := e) ?_ (Nat.le_refl _) (by omega) (adv_good f _ _ _ _ _ _ (by omega))
      have := (Go.nil (flat L')).threes k
      rwa [Nat.zero_add, Nat.zero_sub] at this
    · next m L' =>
      split
      · exact hsingle
      · generalize hr : (if ((adv f true (min (3 * (m - 2) / 2 + 1) (N / 3)) 0 0 0 L').d = 0 &&
            !(adv f true (min (3 * (m - 2) / 2 + 1) (N / 3)) 0 0 0 L').last) = true
          then adv f false (min (m - 1) (N / 3)) 0 0 0 L' else adv f true (min (3 * (m - 2) / 2 + 1) (N / 3)) 0 0 0 L') = r
        have hg : Good 0 0 0 L' r := by
          rw [← hr]
          split
          · exact adv_good f _ _ _ _ _ _ (Nat.zero_le _)
          · exact adv_good f _ _ _ _ _ _ (Nat.zero_le _)
        obtain ⟨a, b, s, h1, h2, _, h4, h5⟩ := hg
        rw [Nat.zero_add] at h1 h2
        split
        · next hm =>
          have g := layer_flat h5 (m := m) (by omega)
          rw [← h1, ← h2] at g
          split
          · split
            · next A hA =>
              exact .go g (e' := max e (2 * r.d + 1 + d - c)) (by omega) (by omega)
                (.go (a := 1) (b := 0) (s := 1) (.pass (one_good _ _ _ _ hA) (.nil _)) (Nat.le_refl _) (by omega)
                  (.refl _ _ _ _ _ (by omega)))
            · exact .go g (e' := max e (2 * r.d + 1 + d - c)) (by omega) (by omega) (.refl _ _ _ _ _ (by omega))
          · split
            · exact hsingle
            · exact .go g (e' := max e (2 * r.d + 1 + d - c)) (by omega) (by omega) (adv_good f _ _ _ _ _ _ (by omega))
        · exact .refl _ _ _ _ _ hi
    · next m L' =>
      split
      · exact hsingle
      · generalize hq : min (m - 2) (N / 3) = q
        have g := zero_layer q (m - q) (flat L')
        rw [show m - q + q = m by omega] at g
        exact .go (L' := (1, 1) :: (0, 1) :: (1, 1) :: (3, m - q) :: L') g (e' := max e (2 * q + d - c)) (by omega) (by omega)
          (adv_good f _ _ _ _ _ _ (by omega))
    · exact hsingle

/-! ## Jumps -/

/-- One jump: all passes of kind S up to the next one of kind F, and that one.  The number is a lower bound for the steps so far. -/
def jump (x : Nat × R) : Nat × R :=
  let r := adv (2 ^ 62) false (2 ^ (4 * x.2.length + 60)) 0 0 0 x.2
  let L := push 3 (r.d + r.c) r.L
  let t := x.1 + r.d * (r.d - 1) / 2
  match one (2 ^ 62) L with
  | some (true, L') => (t, push 1 3 L')
  | some (false, L') => (t, push 3 1 L')
  | none => (t, L)

def jumps : Nat → Nat × R → Nat × R
  | 0, x => x
  | n + 1, x => jumps n (jump x)

/-- From the start `c` the machine reaches the visit `x.2` after at least `x.1` steps. -/
def At (c : Config) (x : Nat × R) : Prop := Run x.1 c (rec (flat x.2))

theorem jump_at {c : Config} {x : Nat × R} (h : At c x) : At c (jump x) := by
  unfold jump
  simp only
  obtain ⟨a, b, s, h1, h2, _, _, g⟩ := adv_good (2 ^ 62) false (2 ^ (4 * x.2.length + 60)) 0 0 0 x.2 (Nat.zero_le _)
  generalize adv (2 ^ 62) false (2 ^ (4 * x.2.length + 60)) 0 0 0 x.2 = r at *
  rw [Nat.zero_add] at h1 h2
  obtain ⟨k, hk, hs⟩ := run_go g 0
  rw [Nat.zero_add, ← h1, ← h2] at hs
  have ha : r.d * (r.d - 1) / 2 ≤ k := by
    rw [← h1] at hk
    have : r.d * (r.d - 1) + r.d = r.d * (2 * 0 + r.d) := by
      cases r.d with
      | zero => rfl
      | succ n => rw [show 2 * 0 + (n + 1) = n + 1 by omega, Nat.add_sub_cancel, Nat.mul_succ]
    omega
  have h0 : Run (x.1 + r.d * (r.d - 1) / 2) c (rec (flat (push 3 (r.d + r.c) r.L))) := by
    rw [flat_push]; exact h.trans ⟨k, ha, hs⟩
  split
  · next L' e =>
    refine (h0.trans (rec_pass (one_good _ _ _ _ e))).weaken (m := x.1 + r.d * (r.d - 1) / 2) (by omega) |> fun q => ?_
    show Run _ c (rec (flat (push 1 3 L')))
    rw [flat_push]; exact q
  · next L' e =>
    refine (h0.trans (rec_pass (one_good _ _ _ _ e))).weaken (m := x.1 + r.d * (r.d - 1) / 2) (by omega) |> fun q => ?_
    show Run _ c (rec (flat (push 3 1 L')))
    rw [flat_push]; exact q
  · exact h0

theorem jumps_at {c : Config} : ∀ (n : Nat) {x : Nat × R}, At c x → At c (jumps n x)
  | 0, _, h => h
  | n + 1, _, h => jumps_at n (jump_at h)

theorem no_halt_of_jumps {N n : Nat} {c : Config} {L : R} (h : At c (0, L)) (hN : N ≤ (jumps n (0, L)).1) : ∃ d, steps N c = some d := by
  obtain ⟨k, hk, hs⟩ := jumps_at n h
  obtain ⟨i, rfl⟩ : ∃ i, k = N + i := ⟨k - N, by omega⟩
  exact steps_le trans hs

/-! ## The four runs of this table, one for each machine -/

/-- The first visits from blank tape in state A (this machine), C, D and E (the three machines with the same table). -/
def startA : R := [(3, 1), (1, 1), (0, 1)]
def startC : R := [(1, 1), (0, 1)]
def startD : R := [(1, 4), (0, 1)]
def startE : R := [(1, 1), (0, 1), (1, 2), (0, 1)]

theorem at_A : At init (0, startA) := ⟨48, Nat.zero_le _, rfl⟩
theorem at_C : At (TM.blankCfg .C) (0, startC) := ⟨24, Nat.zero_le _, rfl⟩
theorem at_D : At (TM.blankCfg .D) (0, startD) := ⟨58, Nat.zero_le _, rfl⟩
theorem at_E : At (TM.blankCfg .E) (0, startE) := ⟨55, Nat.zero_le _, rfl⟩


/-- 150 jumps from each start, by the kernel alone. -/
theorem short_run_A : ∃ c, steps (2 ^ 60) init = some c := no_halt_of_jumps (n := 150) at_A (by decide +kernel)
theorem short_run_C : ∃ c, steps (2 ^ 60) (TM.blankCfg .C : Config) = some c := no_halt_of_jumps (n := 150) at_C (by decide +kernel)
theorem short_run_D : ∃ c, steps (2 ^ 60) (TM.blankCfg .D : Config) = some c := no_halt_of_jumps (n := 150) at_D (by decide +kernel)
theorem short_run_E : ∃ c, steps (2 ^ 60) (TM.blankCfg .E : Config) = some c := no_halt_of_jumps (n := 150) at_E (by decide +kernel)

end H49413

#print axioms H49413.rec_pass
#print axioms H49413.short_run_A
#print axioms H49413.short_run_E
