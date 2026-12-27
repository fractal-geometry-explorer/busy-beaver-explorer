import Cycle

/-!
# One overflow cycle in a few arithmetic operations

A round of the list map (`RoundLaw.lean`) adds one 2 at the front and makes one *pass* (`scanF`) over the rest, up to the first odd run.
A cycle, from one overflow to the next, has about `2^V` rounds, but its passes nest:

* `Go d z c z'`: after `d` passes over the runs `z` (which give `c` runs 2 to the runs in front of them) `z` has become `z'`;
* `layer`: four passes over `1, 2^m, z` are one pass over `z` and use up one of the `m` runs 2.  So `4 d` passes there are `d` passes over `z`.

`adv` uses this at every depth, on run-length coded lists.  A whole cycle then costs about as many operations as there are timers.
`no_halt_of_jumps`: a computed chain of such jumps to a tape of more than `N` cells means no halt in the first `N` steps.
-/

set_option autoImplicit false

namespace H99198

open TM

/-! ## Passes -/

theorem scanF_twos (n : Nat) (z : List Nat) :
    scanF (List.replicate n 2 ++ z) = (scanF z).map (fun y => List.replicate n 2 ++ y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, scanF, ih]
    cases scanF z <;> simp [List.replicate_succ]

inductive Go : Nat → List Nat → Nat → List Nat → Prop
  | nil (z : List Nat) : Go 0 z 0 z
  | two {d c : Nat} {z z' : List Nat} : Go d z c z' → Go d (2 :: z) (c + 1) z'
  | pass {d c : Nat} {z y z' : List Nat} : scanF z = some y → Go d y c z' → Go (d + 1) z c z'

theorem Go.trans {d₁ d₂ c₁ c₂ : Nat} {x y z : List Nat} (h : Go d₁ x c₁ y) (k : Go d₂ y c₂ z) : Go (d₁ + d₂) x (c₁ + c₂) z := by
  induction h with
  | nil => simpa using k
  | two _ ih => rw [show ∀ c : Nat, c + 1 + c₂ = c + c₂ + 1 by omega]; exact .two (ih k)
  | pass e _ ih => rw [show ∀ d : Nat, d + 1 + d₂ = d + d₂ + 1 by omega]; exact .pass e (ih k)

theorem Go.twos (k : Nat) {d c : Nat} {z z' : List Nat} (h : Go d z c z') : Go d (List.replicate k 2 ++ z) (c + k) z' := by
  induction k with
  | zero => exact h
  | succ k ih => rw [List.replicate_succ]; exact .two ih

/-- Four passes over `1, 2^(m+2), z` are one pass over `z`. -/
theorem four (m : Nat) (z y : List Nat) (h : scanF z = some y) :
    Go 4 (1 :: (List.replicate (m + 2) 2 ++ z)) 0 (1 :: (List.replicate (m + 1) 2 ++ y)) := by
  refine .pass (y := 3 :: (List.replicate (m + 1) 2 ++ z)) (by simp [scanF, tailF, List.replicate_succ]) ?_
  refine .pass (y := 1 :: 3 :: (List.replicate m 2 ++ z)) (by simp [scanF, tailF, List.replicate_succ]) ?_
  refine .pass (y := 4 :: (List.replicate m 2 ++ z)) (by simp [scanF, tailF]) ?_
  refine .pass (y := 1 :: (List.replicate (m + 1) 2 ++ y)) ?_ (.nil _)
  rw [scanF, scanF_twos, h]
  simp [List.replicate_succ]

/-- **One layer of the counter**: `d` passes over `z` are `4 d` passes over `1, 2^m, z`, as long as `d < m`. -/
theorem layer {d c : Nat} {z z' : List Nat} (h : Go d z c z') :
    ∀ m, d < m → Go (4 * d) (1 :: (List.replicate m 2 ++ z)) 0 (1 :: (List.replicate (m + c - d) 2 ++ z')) := by
  induction h with
  | nil z => intro m _; exact .nil _
  | @two d c z z' _ ih =>
    intro m hm
    have := ih (m + 1) (by omega)
    rw [show m + 1 + c - d = m + (c + 1) - d by omega] at this
    rwa [List.replicate_succ', List.append_assoc] at this
  | @pass d c z y z' e _ ih =>
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have := (four k z y e).trans (ih (k + 1) (by omega))
    rwa [show 4 + 4 * d = 4 * (d + 1) by omega, show k + 1 + c - d = k + 2 + c - (d + 1) by omega] at this

/-! ## On the machine -/

/-- The machine goes from the left-end visit `x` to the left-end visit `y`. -/
def Reach (x y : List Nat) : Prop := Pos y ∧ ∃ n, steps n (lv x) = some (lv y)

theorem Reach.trans {x y z : List Nat} (h : Reach x y) (k : Reach y z) : Reach x z := by
  obtain ⟨_, n, hn⟩ := h
  obtain ⟨hz, m, hm⟩ := k
  exact ⟨hz, n + m, steps_seq H99198.trans hn hm⟩

theorem reach_go {d c : Nat} {z z' : List Nat} (h : Go d z c z') :
    ∀ n, Pos (List.replicate n 2 ++ z) → Reach (List.replicate n 2 ++ z) (List.replicate (n + d + c) 2 ++ z') := by
  induction h with
  | nil z => intro n hp; exact ⟨hp, 0, rfl⟩
  | @two d c z z' _ ih =>
    intro n hp
    have e : List.replicate n 2 ++ 2 :: z = List.replicate (n + 1) 2 ++ z := by rw [List.replicate_succ', List.append_assoc]; rfl
    rw [e] at hp ⊢
    have := ih (n + 1) hp
    rwa [show n + 1 + d + c = n + d + (c + 1) by omega] at this
  | @pass d c z y z' e _ ih =>
    intro n hp
    have hs : scanF (List.replicate n 2 ++ z) = some (List.replicate n 2 ++ y) := by rw [scanF_twos, e]; rfl
    have hp' : Pos (List.replicate (n + 1) 2 ++ y) := by
      intro r hr
      rw [List.replicate_succ, List.cons_append, List.mem_cons] at hr
      rcases hr with rfl | hr
      · decide
      · exact pos_scanF _ _ hp hs r hr
    obtain ⟨k, hk⟩ := round_law _ _ hp hs
    have := ih (n + 1) hp'
    rw [show n + 1 + d + c = n + (d + 1) + c by omega] at this
    exact Reach.trans ⟨hp', k + 1, hk⟩ this

/-! ## Run-length coded lists -/

abbrev R := List (Nat × Nat)

def flat : R → List Nat
  | [] => []
  | (v, c) :: L => List.replicate c v ++ flat L

/-- `c` runs `v` in front. -/
def push (v c : Nat) (L : R) : R :=
  match L with
  | [] => if c = 0 then [] else [(v, c)]
  | (w, k) :: L' => if c = 0 then L else if v = w then (v, c + k) :: L' else (v, c) :: L

theorem flat_push (v c : Nat) (L : R) : flat (push v c L) = List.replicate c v ++ flat L := by
  unfold push
  split
  · split
    · subst_vars; rfl
    · rfl
  · split
    · subst_vars; rfl
    · split
      · subst_vars; simp only [flat]; rw [← List.append_assoc, List.replicate_append_replicate]
      · rfl

def bump : R → R
  | [] => [(1, 1)]
  | (_, 0) :: L => bump L
  | (v, c + 1) :: L => push (v + 1) 1 (push v c L)

theorem flat_bump : ∀ L : R, flat (bump L) = tailF (flat L)
  | [] => rfl
  | (v, 0) :: L => by simp only [bump, flat, flat_bump L]; rfl
  | (v, c + 1) :: L => by simp only [bump, flat, flat_push, List.replicate_succ]; rfl

/-- What `c` even runs `v` become in a pass. -/
def opened (v : Nat) : Nat → R → R
  | 0, L => L
  | c + 1, L => push 1 ((v - 2) / 2) (push 2 1 (opened v c L))

def scanR : R → Option R
  | [] => none
  | (_, 0) :: L => scanR L
  | (v, c + 1) :: L =>
    if v % 2 = 0 then
      match scanR L with
      | none => none
      | some L' => some (if v = 2 then push 2 (c + 1) L' else opened v (c + 1) L')
    else some (push 1 (v / 2) (bump (push v c L)))

theorem scanF_even (v : Nat) (hv : v % 2 = 0) (z : List Nat) (L' : R) (h : scanF z = some (flat L')) :
    ∀ c, scanF (List.replicate c v ++ z) = some (flat (opened v c L'))
  | 0 => h
  | c + 1 => by
    rw [List.replicate_succ, List.cons_append, scanF, ite_eq_left hv, scanF_even v hv z L' h c]
    simp only [opened, flat_push, Option.map_some]; rfl

theorem scanF_evens_none (v : Nat) (hv : v % 2 = 0) (z : List Nat) (h : scanF z = none) :
    ∀ c, scanF (List.replicate c v ++ z) = none
  | 0 => h
  | c + 1 => by rw [List.replicate_succ, List.cons_append, scanF, ite_eq_left hv, scanF_evens_none v hv z h c]; rfl

theorem scanR_eq : ∀ L : R, scanF (flat L) = (scanR L).map flat
  | [] => rfl
  | (_, 0) :: L => scanR_eq L
  | (v, c + 1) :: L => by
    have ih := scanR_eq L
    unfold scanR
    by_cases hv : v % 2 = 0
    · rw [ite_eq_left hv]
      cases e : scanR L with
      | none =>
        rw [e] at ih
        exact scanF_evens_none v hv _ ih (c + 1)
      | some L' =>
        rw [e] at ih
        by_cases h2 : v = 2
        · subst h2
          simp only [ite_true, Option.map_some, flat_push, flat, scanF_twos, ih]
        · simp only [ite_eq_right h2, Option.map_some]
          exact scanF_even v hv _ L' ih (c + 1)
    · rw [ite_eq_right hv]
      simp only [flat, List.replicate_succ, List.cons_append, scanF, ite_eq_right hv, Option.map_some, flat_push, flat_bump]

/-! ## The passes, by layers -/

/-- Up to `N` passes over `L`; `d` and `c` count the passes and the runs 2 given to the front.  The last value says that no odd run is
left (only a hint: it saves looking for one again in every layer). -/
def adv : Nat → Nat → Nat → Nat → R → Nat × Nat × R × Bool
  | 0, _, d, c, L => (d, c, L, false)
  | fuel + 1, N, d, c, L =>
    let single := fun _ : Unit =>
      if N = 0 then (d, c, L, false) else
      match scanR L with
      | none => (d, c, L, true)
      | some L' => adv fuel (N - 1) (d + 1) c L'
    match L with
    | (2, k) :: L' => adv fuel N d (c + k) L'
    | (1, 1) :: (2, m) :: L' =>
      let q := min (m - 1) (N / 4)
      if q = 0 then single () else
      let r := adv fuel q 0 0 L'
      if r.1 < m then
        let L'' := (1, 1) :: push 2 (m + r.2.1 - r.1) r.2.2.1
        if r.1 = 0 ∨ r.2.2.2 = true then
          -- three more passes, and the layer is even too
          match scanR L'' with
          | none => (d + 4 * r.1, c, L'', false)
          | some A => match scanR A with
            | none => (d + 4 * r.1 + 1, c, A, false)
            | some B => match scanR B with
              | none => (d + 4 * r.1 + 2, c, B, false)
              | some C => (d + 4 * r.1 + 3, c, C, r.2.2.2)
        else adv fuel (N - 4 * r.1) (d + 4 * r.1) c L''
      else (d, c, L, false)
    | _ => single ()

/-- What `adv` returns is right. -/
def Good (d c : Nat) (L : R) (r : Nat × Nat × R × Bool) : Prop :=
  ∃ e f, r.1 = d + e ∧ r.2.1 = c + f ∧ Go e (flat L) f (flat r.2.2.1)

theorem Good.refl (d c : Nat) (L : R) (b : Bool) : Good d c L (d, c, L, b) := ⟨0, 0, rfl, rfl, .nil _⟩

theorem Good.pass {d c : Nat} {L L' : R} {r : Nat × Nat × R × Bool} (e : scanR L = some L') (h : Good (d + 1) c L' r) : Good d c L r := by
  obtain ⟨a, f, h1, h2, h3⟩ := h
  exact ⟨a + 1, f, by omega, h2, .pass (by rw [scanR_eq, e]; rfl) h3⟩

theorem Good.go {d e c f : Nat} {L L' : R} {r : Nat × Nat × R × Bool} (g : Go e (flat L) f (flat L')) (h : Good (d + e) (c + f) L' r) :
    Good d c L r := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  exact ⟨e + a, f + b, by omega, by omega, g.trans h3⟩

theorem adv_good : ∀ (fuel N d c : Nat) (L : R), Good d c L (adv fuel N d c L)
  | 0, _, d, c, L => .refl d c L false
  | fuel + 1, N, d, c, L => by
    have hsingle : Good d c L (if N = 0 then (d, c, L, false) else
        match scanR L with
        | none => (d, c, L, true)
        | some L' => adv fuel (N - 1) (d + 1) c L') := by
      split
      · exact .refl ..
      · split
        · exact .refl ..
        · next L' e => exact .pass e (adv_good fuel _ _ _ _)
    unfold adv
    simp only
    split
    · next k L' =>
      refine Good.go (e := 0) (f := k) (L' := L') ?_ (adv_good fuel _ _ _ _)
      have := (Go.nil (flat L')).twos k
      rwa [Nat.zero_add] at this
    · next m L' =>
      split
      · exact hsingle
      · obtain ⟨a, f, h1, h2, h3⟩ := adv_good fuel (min (m - 1) (N / 4)) 0 0 L'
        rw [Nat.zero_add] at h1 h2
        split
        · next hm =>
          have g : Go (4 * (adv fuel (min (m - 1) (N / 4)) 0 0 L').1) (flat ((1, 1) :: (2, m) :: L')) 0
              (flat ((1, 1) :: push 2 (m + (adv fuel (min (m - 1) (N / 4)) 0 0 L').2.1 - (adv fuel (min (m - 1) (N / 4)) 0 0 L').1)
                (adv fuel (min (m - 1) (N / 4)) 0 0 L').2.2.1)) := by
            simp only [flat, flat_push]
            rw [h1] at hm ⊢
            rw [h2]
            exact layer h3 m hm
          split
          · split
            · exact .go g (.refl ..)
            · next A eA =>
              split
              · exact .go g (.pass eA (.refl ..))
              · next B eB =>
                split
                · exact .go g (.pass eA (.pass eB (.refl ..)))
                · next C eC => exact .go g (.pass eA (.pass eB (.pass eC (.refl ..))))
          · exact .go g (adv_good fuel _ _ _ _)
        · exact .refl ..
    · exact hsingle

/-! ## The overflow -/

def shapeR : R → Nat × List Nat → Nat × List Nat
  | [], s => s
  | (v, c) :: L, (a, ws) => if v = 2 then shapeR L (a + c, ws) else shapeR L (fours c a ws)
where
  fours : Nat → Nat → List Nat → Nat × List Nat
    | 0, a, ws => (a, ws)
    | c + 1, a, ws => fours c 0 (a :: ws)

theorem shape_twos (z : List Nat) : ∀ (c a : Nat) (ws : List Nat), ovfShape (List.replicate c 2 ++ z) (a, ws) = ovfShape z (a + c, ws)
  | 0, _, _ => rfl
  | c + 1, a, ws => by
    rw [List.replicate_succ, List.cons_append, ovfShape, ite_eq_left rfl, shape_twos z c, show a + 1 + c = a + (c + 1) by omega]

theorem shape_fours (v : Nat) (hv : v ≠ 2) (z : List Nat) : ∀ (c a : Nat) (ws : List Nat),
    ovfShape (List.replicate c v ++ z) (a, ws) = ovfShape z (shapeR.fours c a ws)
  | 0, _, _ => rfl
  | c + 1, a, ws => by
    rw [List.replicate_succ, List.cons_append, ovfShape, ite_eq_right hv, shape_fours v hv z c]; rfl

theorem shapeR_eq : ∀ (L : R) (s : Nat × List Nat), ovfShape (flat L) s = shapeR L s
  | [], _ => rfl
  | (v, c) :: L, (a, ws) => by
    unfold shapeR
    split
    · next h => subst h; rw [flat, shape_twos, shapeR_eq L]
    · next h => rw [flat, shape_fours v h, shapeR_eq L]

def midR (w : Nat) (L : R) : R := push 2 w (push 1 2 (bump L))

theorem flat_midR (w : Nat) (L : R) : flat (midR w L) = midOutL w (flat L) := by
  simp only [midR, flat_push, flat_bump, midOutL, List.append_assoc]; rfl

def sweepR : Nat → List Nat → R → R
  | w, [], L => push 1 2 (bump (midR w L))
  | w, v :: vs, L => sweepR v vs (midR w L)

theorem flat_sweepR : ∀ (vs : List Nat) (w : Nat) (L : R), flat (sweepR w vs L) = sweepOutL w vs (flat L)
  | [], w, L => by simp only [sweepR, flat_push, flat_bump, flat_midR]; rfl
  | v :: vs, w, L => by rw [sweepR, flat_sweepR vs, flat_midR]; rfl

def ovfR (L : R) : R :=
  match shapeR L (0, []) with
  | (0, []) => [(1, 1), (2, 1), (1, 1)]
  | (a + 1, []) => push 1 2 (bump (push 2 a [(1, 2)]))
  | (0, [w]) => push 1 2 (bump (push 2 w [(1, 1), (2, 1), (1, 1)]))
  | (0, w :: v :: vs) => sweepR v vs (push 2 w [(1, 1), (2, 1), (1, 1)])
  | (a + 1, w :: vs) => sweepR w vs (push 2 a [(1, 2)])

theorem flat_ovfR (L : R) : flat (ovfR L) = ovfF (flat L) := by
  unfold ovfR ovfF
  rw [shapeR_eq]
  split <;> next e => simp only [e, ovfL, flat_push, flat_bump, flat_sweepR]; rfl

/-! ## Jumps -/

def even24 (L : R) : Bool := L.all (fun p => p.1 == 2 || p.1 == 4)

/-- An overflow, or all rounds up to the next one (`B`: a bound for the binary logarithm of their number). -/
def jump (B : Nat) (L : R) : R :=
  if even24 L then ovfR L else
  let r := adv (2 ^ B) (2 ^ B) 0 0 L
  push 2 (r.1 + r.2.1) r.2.2.1

theorem mem_flat : ∀ (L : R) (r : Nat), r ∈ flat L → ∃ p ∈ L, p.1 = r
  | [], _, h => by cases h
  | (v, c) :: L, r, h => by
    simp only [flat, List.mem_append, List.mem_replicate] at h
    rcases h with ⟨_, rfl⟩ | h
    · exact ⟨_, .head _, rfl⟩
    · obtain ⟨p, hp, e⟩ := mem_flat L r h
      exact ⟨p, .tail _ hp, e⟩

theorem jump_reach (B : Nat) (L : R) (hp : Pos (flat L)) : Reach (flat L) (flat (jump B L)) := by
  unfold jump
  split
  · next h =>
    have h24 : ∀ r ∈ flat L, r = 2 ∨ r = 4 := by
      intro r hr
      obtain ⟨p, hpL, rfl⟩ := mem_flat L r hr
      simpa using List.all_eq_true.mp h p hpL
    obtain ⟨n, hn⟩ := overflow_law_runs (flat L) h24
    rw [flat_ovfR]
    refine ⟨?_, n + 1, hn⟩
    exact pos_ovfF _
  · obtain ⟨e, f, h1, h2, h3⟩ := adv_good (2 ^ B) (2 ^ B) 0 0 L
    have := reach_go h3 0 hp
    simp only [flat_push]
    rw [h1, h2]
    simpa using this
where
  pos_ovfF (x : List Nat) : Pos (ovfF x) := by
    unfold ovfF
    generalize (ovfShape x (0, [])).1 = a
    generalize (ovfShape x (0, [])).2 = ws
    have p11 : Pos [1, 1] := pos_lit _ (by decide)
    have p121 : Pos [1, 2, 1] := pos_lit _ (by decide)
    have two (n : Nat) (l : List Nat) (h : Pos l) : Pos (List.replicate n 2 ++ l) := pos_append _ _ (pos_rep _ _ (by decide)) h
    match a, ws with
    | 0, [] => exact p121
    | a + 1, [] => exact pos_append _ _ p11 (pos_tailF _ (two _ _ p11))
    | 0, [w] => exact pos_append _ _ p11 (pos_tailF _ (two _ _ p121))
    | 0, w :: v :: vs => exact pos_sweepOutL _ _ _ (two _ _ p121)
    | a + 1, w :: vs => exact pos_sweepOutL _ _ _ (two _ _ p11)

/-- `n` jumps; the bound for the rounds grows with the number of timers. -/
def jumps : Nat → R → R
  | 0, L => L
  | n + 1, L => jumps n (jump (2 * L.length + 60) L)

theorem jumps_reach : ∀ (n : Nat) (L : R), Pos (flat L) → Reach (flat L) (flat (jumps n L))
  | 0, _, hp => ⟨hp, 0, rfl⟩
  | n + 1, L, hp => (jump_reach _ L hp).trans (jumps_reach n _ (jump_reach _ L hp).1)

/-! ## A long tape needs many steps -/

/-- After `n` steps nothing is written further than `n` cells away. -/
theorem far_blank (n : Nat) : ∀ (k : Nat) (c d : Config), (∀ m, k ≤ m → c.l m = false) → (∀ m, k + 1 ≤ m → c.r m = false) →
    steps n c = some d → ∀ m, k + n + 1 ≤ m → d.r m = false := by
  induction n with
  | zero => intro k c d _ hr h m hm; cases h; exact hr m hm
  | succ n ih =>
    intro k c d hl hr h m hm
    simp only [steps, TM.steps] at h
    split at h
    · cases h
    · next c' e =>
      refine ih (k + 1) c' d ?_ ?_ h m (by omega)
      · intro m hm
        simp only [TM.step] at e
        split at e
        · cases e
        · cases e
          cases m with
          | zero => omega
          | succ m => exact hl m (by omega)
        · cases e; exact hl (m + 1) (by omega)
      · intro m hm
        simp only [TM.step] at e
        split at e
        · cases e
        · cases e; exact hr (m + 1) (by omega)
        · cases e
          match m, hm with
          | m + 2, hm => exact hr (m + 1) (by omega)

theorem run_at (T : Tape) (m : Nat) : ∀ r, run r T (r + 1 + m) = T m
  | 0 => by rw [show 0 + 1 + m = m + 1 by omega]; rfl
  | r + 1 => by rw [show r + 1 + 1 + m = (r + 1 + m) + 1 by omega]; exact run_at T m r

/-- The last run ends beyond cell `2 * length - 2`. -/
theorem runs_far : ∀ (x : List Nat), Pos x → x ≠ [] → ∃ m, 2 * x.length ≤ m + 2 ∧ runs x m = true
  | [], _, h => absurd rfl h
  | [r], hp, _ => by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by have := hp r (by simp); omega⟩
    exact ⟨0, by simp, rfl⟩
  | r :: s :: x, hp, _ => by
    obtain ⟨m, hm, h⟩ := runs_far (s :: x) (fun a ha => hp a (.tail _ ha)) (by simp)
    have := hp r (by simp)
    refine ⟨r + 1 + m, by simp only [List.length_cons] at hm ⊢; omega, ?_⟩
    show run r (runs (s :: x)) (r + 1 + m) = true
    rw [run_at]; exact h

/-- The first entry is a block of at least `N` runs. -/
def wide (N : Nat) : R → Bool
  | (_, c) :: _ => decide (N + 2 ≤ c)
  | [] => false

theorem no_halt_of_jumps {N n k : Nat} {q : St} {L : R} (h0 : steps k (TM.blankCfg q : Config) = some (lv (flat L)))
    (hp : Pos (flat L)) (h : wide N (jumps n L) = true) : ∃ c, steps (2 * N) (TM.blankCfg q : Config) = some c := by
  obtain ⟨hy, m, hm⟩ := jumps_reach n L hp
  have h1 := steps_seq trans h0 hm
  have hlen : N + 2 ≤ (flat (jumps n L)).length := by
    revert h
    cases jumps n L with
    | nil => simp [wide]
    | cons p L' => intro h; simp only [wide, decide_eq_true_eq] at h; simp [flat]; omega
  obtain ⟨j, hj, ht⟩ := runs_far _ hy (by intro e; rw [e] at hlen; simp at hlen)
  have hN : 2 * N ≤ k + m := by
    apply Classical.byContradiction
    intro hlt
    have := far_blank (k + m) 0 _ _ (fun _ _ => rfl) (fun _ _ => rfl) h1 (j + 1) (by omega)
    rw [show (lv (flat (jumps n L))).r (j + 1) = runs (flat (jumps n L)) j from rfl, ht] at this
    cases this
  obtain ⟨i, hi⟩ : ∃ i, k + m = 2 * N + i := ⟨k + m - 2 * N, by omega⟩
  rw [hi] at h1
  exact steps_le trans h1

/-- The first left-end visit from blank tape. -/
def startA : R := [(1, 1), (2, 1), (1, 1)]
/-- The first left-end visit from blank tape in state B (the twin's question). -/
def startB : R := [(1, 2)]

theorem no_halt_A {N n : Nat} (h : wide N (jumps n startA) = true) : ∃ c, steps (2 * N) init = some c :=
  no_halt_of_jumps (L := startA) blank_lv (pos_lit _ (by decide)) h

theorem no_halt_B {N n : Nat} (h : wide N (jumps n startB) = true) : ∃ c, steps (2 * N) (TM.blankCfg .B : Config) = some c :=
  no_halt_of_jumps (L := startB) blankB_lv (pos_lit _ (by decide)) h

/-- 150 cycles, by the kernel alone. -/
theorem short_run_A : ∃ c, steps (2 * 2 ^ 75) init = some c := no_halt_A (n := 301) (by decide +kernel)

theorem short_run_B : ∃ c, steps (2 * 2 ^ 60) (TM.blankCfg .B : Config) = some c := no_halt_B (n := 301) (by decide +kernel)

end H99198

#print axioms H99198.short_run_A
#print axioms H99198.short_run_B
