import Phase

/-!
# The machine halts, if a long evaluation succeeds

One phase needs only z mod 4 and the stack (`Phase.lean`): 4h more 0s at its start give 6h more at its end.  So
`2^(n+1) h` more 0s give `2 * 3^n h` more after n phases (`Lead`), with the same stack.  `leaps` doubles: to make n
phases it cuts z into `y + 2^(n+1) q`, works on y, and gives back `2 * 3^n q` (`cutz`; large products are computed in
parallel by `Task.spawn`).  `many` puts leaps of different lengths together, and `go` makes the phases of the smallest
leaps one by one.

The two usual phase ends are rules (`top3`, `top1`); the others are walked cell by cell (`act`).  The stack is a list
of runs (`Stk`).  Only its near part is kept: the tape below it is any tape, `trim` forgets runs, and a phase that
would need them fails.  `last` checks that the next phase halts.

`halts_of`: if the evaluated check `run` succeeds, the machine halts from blank tape.  `HaltRun.lean` evaluates it.
-/

namespace H55074

open TM

/-! ## One phase on the near cells -/

/-- `trans`, written out where it is used, which makes the walks faster. -/
@[inline] def tr : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .R, .A)
  | .B, false => some (true, .L, .C)
  | .B, true => some (false, .R, .B)
  | .C, false => some (true, .L, .D)
  | .C, true => some (false, .L, .B)
  | .D, false => some (true, .R, .A)
  | .D, true => some (false, .L, .E)
  | .E, false => none
  | .E, true => some (true, .L, .F)
  | .F, false => some (true, .L, .B)
  | .F, true => some (false, .L, .A)

theorem tr_eq (q : St) (a : Bool) : tr q a = trans q a := by cases q <;> cases a <;> rfl

/-- Run until the word `u` right of the head is used up.  Fails if the machine halts or needs cells beyond `l`. -/
def walk : Nat → List Bool → List Bool → St → Option (List Bool × St)
  | 0, _, _, _ => none
  | _ + 1, l, [], q => some (l, q)
  | f + 1, l, a :: r, q =>
    match tr q a with
    | none => none
    | some (w, .R, q') => walk f (w :: l) r q'
    | some (w, .L, q') =>
      match l with
      | [] => none
      | b :: l' => walk f l' (b :: w :: r) q'

theorem walk_spec : ∀ (f : Nat) (l u : List Bool) (q : St) (l' : List Bool) (s : St), walk f l u q = some (l', s) →
    ∀ L R : Tape, ∃ n, steps n ⟨app l L, app u R, q⟩ = some ⟨app l' L, R, s⟩
  | 0, _, _, _, _, _, h => by simp [walk] at h
  | _ + 1, l, [], q, _, _, h => by
    simp only [walk, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact fun _ _ => ⟨0, rfl⟩
  | f + 1, l, a :: r, q, l', s, h => by
    intro L R
    simp only [walk, tr_eq] at h
    split at h
    · cases h
    · rename_i w q' e
      obtain ⟨n, hn⟩ := walk_spec f _ _ _ _ _ h L R
      refine ⟨1 + n, steps_seq trans (a := 1) ?_ hn⟩
      simp [TM.steps, TM.step, e]
    · rename_i w q' e
      split at h
      · cases h
      · rename_i b t
        obtain ⟨n, hn⟩ := walk_spec f _ _ _ _ _ h L R
        refine ⟨1 + n, steps_seq trans (a := 1) ?_ hn⟩
        simp [TM.steps, TM.step, e]

/-- The end of a phase, as `drive`: `l` and `u` are the cells left and right of the head, then comes `1^(6k+c)`. -/
def drv : Nat → List Bool → List Bool → St → Nat → Option (List Bool × Nat)
  | 0, _, _, _, _ => none
  | f + 1, l, u, q, c =>
    match walk FUEL l u q with
    | some (l', .B) => some (l', c)
    | some (l', .A) =>
      match lead1 l' with
      | (e, l₂) =>
        if 6 ≤ c + e then
          drv f (if (c + e) % 2 = 1 then true :: l₂ else l₂) [true, true, false] .F (2 * ((c + e) / 2) - 1)
        else none
    | _ => none

/-- `k2_ok` over any tape. -/
theorem k2_any (k h e : Nat) (hh : 3 ≤ h) (T : Tape) :
    steps (24 * k + (8 + 8 * (h - 2))) ⟨rep (6 * k + (2 * h + e)) [true] T, blank, .A⟩ =
      some ⟨app (List.replicate e true) T, app [true, true, false] (rep (6 * k + (2 * h - 1)) [true] blank), .F⟩ := by
  have e1 : rep (6 * k + (2 * h + e)) [true] T = rep ((3 * k + h - 3) + 3) [true, true] (rep e [true] T) := by
    rw [rep2, rep_rep]; exact rep_congr (by omega) _ _
  have hs := steps_seq trans (lead (3 * k + h - 3) (rep e [true] T))
    (fcross (3 * k + h - 3) (rep e [true] T) _)
  rw [tail_ones] at hs
  rw [e1, app_replicate, show 6 * k + (2 * h - 1) = 2 * (3 * k + h - 3) + 5 by omega]
  exact steps_congr trans (a := 8 + (3 * k + h - 3 + 1) * 8) (by omega) hs

theorem drv_any (k : Nat) (T : Tape) : ∀ (f : Nat) (l u : List Bool) (q : St) (c : Nat) (l' : List Bool) (c' : Nat),
    drv f l u q c = some (l', c') →
    ∃ n, steps n ⟨app l T, app u (rep (6 * k + c) [true] blank), q⟩ =
      some ⟨rep (6 * k + c') [false] (app l' T), blank, .B⟩
  | 0, _, _, _, _, _, _, h => by simp [drv] at h
  | f + 1, l, u, q, c, l', c', h => by
    unfold drv at h
    split at h
    · rename_i l₁ e
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨n, hn⟩ := walk_spec _ _ _ _ _ _ e T (rep (6 * k + c) [true] blank)
      exact ⟨_, steps_seq trans hn (bcross _ _)⟩
    · rename_i l₁ e
      obtain ⟨n, hn⟩ := walk_spec _ _ _ _ _ _ e T (rep (6 * k + c) [true] blank)
      have hl := app_lead1 l₁ T
      split at h
      rename_i e₁ l₂ he
      rw [he] at hl
      split at h
      · obtain ⟨m, hm⟩ := drv_any k T f _ _ _ _ _ _ h
        have h2 := k2_any k ((c + e₁) / 2) ((c + e₁) % 2) (by omega) (app l₂ T)
        rw [show 6 * k + (2 * ((c + e₁) / 2) + (c + e₁) % 2) = 6 * k + c + e₁ by omega, ← rep_rep,
          ← hl] at h2
        have e3 : app (List.replicate ((c + e₁) % 2) true) (app l₂ T) =
            app (if (c + e₁) % 2 = 1 then true :: l₂ else l₂) T := by
          rcases Nat.mod_two_eq_zero_or_one (c + e₁) with e0 | e0 <;> rw [e0] <;> rfl
        rw [e3] at h2
        exact ⟨_, steps_seq trans hn (steps_seq trans (across _ _) (steps_seq trans h2 hm))⟩
      · cases h
    · cases h

/-- A phase with z = 4k + 11 (`r3`) or 4k + 13 on the near cells: the next ones and the constant of z' = 6k + c. -/
def act (r3 : Bool) : List Bool → Option (List Bool × Nat)
  | [] => none
  | a :: l =>
    match drv DF l (a :: W r3) (Q r3) 19 with
    | some (l', c) =>
      match lead0 l' with
      | (t, l₂) => some (l₂, c + t)
    | none => none

theorem act_any {r3 : Bool} {l l' : List Bool} {c : Nat} (h : act r3 l = some (l', c)) (k : Nat) (T : Tape) :
    ∃ n, steps n ⟨rep (4 * k + if r3 then 11 else 13) [false] (app l T), blank, .B⟩ =
      some ⟨rep (6 * k + c) [false] (app l' T), blank, .B⟩ := by
  cases l with
  | nil => cases h
  | cons a l =>
    simp only [act] at h
    split at h
    · rename_i l₁ c₁ hd
      cases h
      obtain ⟨n, hn⟩ := drv_any k T _ _ _ _ _ _ _ hd
      have h1 : steps (entryCost r3 k) ⟨rep (4 * k + if r3 then 11 else 13) [false] (cons a (app l T)), blank, .B⟩ =
          some ⟨app l T, app (a :: W r3) (rep (6 * k + 19) [true] blank), Q r3⟩ := by
        cases r3
        · exact entry1 k a (app l T)
        · exact entry3 k a (app l T)
      rw [app_lead0 l₁ T, rep_rep, Nat.add_assoc] at hn
      exact ⟨_, steps_seq trans h1 hn⟩
    · cases h

theorem zeros_blank (n : Nat) : app (List.replicate n false) blank = blank := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, app_cons, ih, cons_false_blank]

/-! ## The two usual phase ends

With `1^k 0^m` at the near end of the stack, k even and both at least 4, the walk never passes the four nearest 0s. -/

/-- One pass over the block `1^i`: state B takes two 1s from its end. -/
theorem eat (i a : Nat) (L R : Tape) :
    steps 8 ⟨cons false (rep (i + 4) [true] L), cons false (rep a [true] (cons false R)), .B⟩ =
      some ⟨cons false (rep (i + 2) [true] L), cons false (rep (a + 2) [true] (cons false R)), .B⟩ := by
  rw [show i + 2 = i + 1 + 1 by omega]
  rfl

theorem eats (i : Nat) (L R : Tape) : ∀ j a : Nat, ∃ n,
    steps n ⟨cons false (rep (i + 2 + 2 * j) [true] L), cons false (rep a [true] (cons false R)), .B⟩ =
      some ⟨cons false (rep (i + 2) [true] L), cons false (rep (a + 2 * j) [true] (cons false R)), .B⟩
  | 0, _ => ⟨0, rfl⟩
  | j + 1, a => by
    obtain ⟨n, hn⟩ := eats i L R j (a + 2)
    have h := eat (i + 2 * j) a L R
    rw [show i + 2 * j + 4 = i + 2 + 2 * (j + 1) by omega, show i + 2 * j + 2 = i + 2 + 2 * j by omega] at h
    rw [show a + 2 + 2 * j = a + 2 * (j + 1) by omega] at hn
    exact ⟨_, steps_seq trans h hn⟩

theorem over (q : St) (y : Bool) (h : ∀ L R : Tape, steps 1 ⟨L, cons true R, q⟩ = some ⟨cons y L, R, q⟩) (a : Nat)
    (L R : Tape) : steps a ⟨L, rep a [true] R, q⟩ = some ⟨rep a [y] L, R, q⟩ := by
  have := cross_r trans (s := 1) (u := []) (w := [true]) (v := [y]) (q := q) h a L R
  simpa using this

/-- z = 4x + 11: `1^k 0^(m+4)` becomes `1^(k+8) 0^m`. -/
theorem top3 (j x : Nat) (L : Tape) :
    ∃ n, steps n ⟨rep (4 * x + 11) [false] (rep (2 * j + 4) [true] (rep 4 [false] L)), blank, .B⟩ =
      some ⟨rep (6 * x + 19) [false] (rep (2 * j + 12) [true] L), blank, .B⟩ := by
  have h0 := entry3 x true (rep (2 * j + 3) [true] (rep 4 [false] L))
  have h1 : steps 1 ⟨rep (2 * j + 3) [true] (rep 4 [false] L),
      cons true (app [false, true, true, false] (rep (6 * x + 19) [true] blank)), .B⟩ =
      some ⟨cons false (rep (1 + 2 + 2 * j) [true] (rep 4 [false] L)),
        cons false (rep 2 [true] (cons false (rep (6 * x + 19) [true] blank))), .B⟩ := by
    rw [show 1 + 2 + 2 * j = 2 * j + 3 by omega]; rfl
  obtain ⟨n, h2⟩ := eats 1 (rep 4 [false] L) (rep (6 * x + 19) [true] blank) j 2
  have h3 : ∀ X : Tape, steps 19 ⟨cons false (rep (1 + 2) [true] (rep 4 [false] L)), cons false X, .B⟩ =
      some ⟨rep 5 [true] L, rep 4 [true] X, .A⟩ := fun _ => rfl
  have h4 := over .A true (fun _ _ => rfl) (4 + (2 + 2 * j)) (rep 5 [true] L)
    (cons false (rep (6 * x + 19) [true] blank))
  rw [← rep_rep] at h4
  have h5 : ∀ M X : Tape, steps 1 ⟨M, cons false X, .A⟩ = some ⟨rep 1 [true] M, X, .B⟩ := fun _ _ => rfl
  have h := steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans (h3 _)
    (steps_seq trans h4 (steps_seq trans (h5 _ _) (bcross _ _))))))
  rw [rep_rep, rep_rep, show 1 + (4 + (2 + 2 * j)) + 5 = 2 * j + 12 by omega] at h
  exact ⟨_, h⟩

/-- z = 4x + 13: `1^k 0^(m+4)` becomes `1^6 0^(k-2) 1^6 0^m`. -/
theorem top1 (j x : Nat) (L : Tape) :
    ∃ n, steps n ⟨rep (4 * x + 13) [false] (rep (2 * j + 4) [true] (rep 4 [false] L)), blank, .B⟩ =
      some ⟨rep (6 * x + 19) [false] (rep 6 [true] (rep (2 * j + 2) [false] (rep 6 [true] L))), blank, .B⟩ := by
  have h0 := entry1 x true (rep (2 * j + 3) [true] (rep 4 [false] L))
  have h1 : steps 6 ⟨rep (2 * j + 3) [true] (rep 4 [false] L),
      cons true (app [true, true, false, true, true, false] (rep (6 * x + 19) [true] blank)), .D⟩ =
      some ⟨cons false (rep (0 + 2 + 2 * j) [true] (rep 4 [false] L)), cons false (rep 2 [true] (cons false
        (app [true, true, false] (rep (6 * x + 19) [true] blank)))), .B⟩ := by
    rw [show 0 + 2 + 2 * j = 2 * j + 2 by omega]; rfl
  obtain ⟨n, h2⟩ := eats 0 (rep 4 [false] L) (app [true, true, false] (rep (6 * x + 19) [true] blank)) j 2
  have h3 : ∀ X : Tape, steps 15 ⟨cons false (rep (0 + 2) [true] (rep 4 [false] L)), cons false X, .B⟩ =
      some ⟨rep 2 [false] (rep 6 [true] L), X, .B⟩ := fun _ => rfl
  have h4 := over .B false (fun _ _ => rfl) (2 + 2 * j) (rep 2 [false] (rep 6 [true] L))
    (cons false (app [true, true, false] (rep (6 * x + 19) [true] blank)))
  have h5 : ∀ M X : Tape, steps 8 ⟨rep 2 [false] M, cons false (app [true, true, false] X), .B⟩ =
      some ⟨rep 6 [true] M, X, .B⟩ := fun _ _ => rfl
  rw [rep_rep, show 2 + 2 * j + 2 = 2 + (2 * j + 2) by omega, ← rep_rep false 2 (2 * j + 2)] at h4
  exact ⟨_, steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans (h3 _)
    (steps_seq trans h4 (steps_seq trans (h5 _ _) (bcross _ _))))))⟩

/-! ## Stacks as runs -/

/-- Runs `1^k 0^m`, the nearest first. -/
inductive Stk where
  | nil
  | cons (k m : Nat) (r : Stk)

def Stk.den : Stk → Tape → Tape
  | .nil, T => T
  | .cons k m r, T => rep k [true] (rep m [false] (r.den T))

/-- One more cell at the near end. -/
def Stk.push : Bool → Stk → Stk
  | true, .cons k m r => .cons (k + 1) m r
  | true, .nil => .cons 1 0 .nil
  | false, .cons 0 m r => .cons 0 (m + 1) r
  | false, r => .cons 0 1 r

theorem push_den (b : Bool) (r : Stk) (T : Tape) : (r.push b).den T = cons b (r.den T) := by
  unfold Stk.push
  split <;> rfl

def Stk.pushes : List Bool → Stk → Stk
  | [], r => r
  | b :: l, r => (r.pushes l).push b

theorem pushes_den (l : List Bool) (r : Stk) (T : Tape) : (r.pushes l).den T = app l (r.den T) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [Stk.pushes, push_den, ih, app_cons]

/-- The nearest `j` pairs of runs as cells, and the rest. -/
def Stk.pop : Nat → Stk → List Bool × Stk
  | j + 1, .cons k m r =>
    match r.pop j with
    | (l, r') => (List.replicate k true ++ (List.replicate m false ++ l), r')
  | _, r => ([], r)

theorem pop_den (T : Tape) : ∀ (j : Nat) (r : Stk), app (r.pop j).1 ((r.pop j).2.den T) = r.den T
  | 0, .nil => rfl
  | 0, .cons _ _ _ => rfl
  | _ + 1, .nil => rfl
  | j + 1, .cons k m r => by
    simp only [Stk.pop, Stk.den]
    rw [← app_app, ← app_app, app_replicate, app_replicate, pop_den T j r]

/-- Forget all but the nearest `j` pairs. -/
def Stk.trim : Nat → Stk → Stk
  | j + 1, .cons k m r => .cons k m (r.trim j)
  | _, _ => .nil

theorem trim_den (T : Tape) : ∀ (j : Nat) (r : Stk), ∃ T', (r.trim j).den T' = r.den T
  | 0, .nil => ⟨T, rfl⟩
  | 0, .cons k m r => ⟨(Stk.cons k m r).den T, rfl⟩
  | _ + 1, .nil => ⟨T, rfl⟩
  | j + 1, .cons k m r => by
    obtain ⟨T', h⟩ := trim_den T j r
    exact ⟨T', by simp only [Stk.trim, Stk.den, h]⟩

/-! ## One phase -/

/-- A phase start `.. r 0^m 1^k 0^z B>` with unknown tape below r. -/
structure At where
  z : Nat
  k : Nat
  m : Nat
  r : Stk

def At.cfg (s : At) (more : Nat) (T : Tape) : Config :=
  ⟨rep (s.z + more) [false] (rep s.k [true] (rep s.m [false] (s.r.den T))), blank, .B⟩

/-- `n` phases lead from `s` to `s'`, also with `2^(n+1) h` more 0s, whatever lies below the stack. -/
def Lead (n : Nat) (s s' : At) : Prop :=
  ∀ h T, ∃ t T', steps t (s.cfg (2 ^ (n + 1) * h) T) = some (s'.cfg (2 * 3 ^ n * h) T')

/-- A phase cell by cell, on the nearest `j` further pairs of runs. -/
def slow (j : Nat) (s : At) : Option At :=
  let r3 := s.z % 4 == 3
  match s.r.pop j with
  | (l, r) =>
    match act r3 (List.replicate s.k true ++ (List.replicate s.m false ++ l)) with
    | some (l', c) =>
      match r.pushes l' with
      | .cons k m r' => some ⟨6 * ((s.z - if r3 then 11 else 13) / 4) + c, k, m, r'⟩
      | .nil => none
    | none => none

/-- One phase. -/
@[inline] def phase1 (s : At) : Option At :=
  if s.z % 2 = 1 ∧ 11 ≤ s.z then
    if s.k % 2 = 0 ∧ 4 ≤ s.k ∧ 4 ≤ s.m then
      if s.z % 4 = 3 then
        if s.m = 4 then
          match s.r with
          | .cons p m r => some ⟨(3 * s.z + 5) / 2, s.k + 8 + p, m, r⟩
          | .nil => none
        else some ⟨(3 * s.z + 5) / 2, s.k + 8, s.m - 4, s.r⟩
      else
        if s.m = 4 then
          match s.r with
          | .cons p m r => some ⟨(3 * s.z - 1) / 2, 6, s.k - 2, .cons (6 + p) m r⟩
          | .nil => none
        else some ⟨(3 * s.z - 1) / 2, 6, s.k - 2, .cons 6 (s.m - 4) s.r⟩
    else
      match slow 4 s with
      | some s' => some s'
      | none => slow 200 s
  else none

theorem slow_spec {j : Nat} {s s' : At} (hz : s.z % 2 = 1 ∧ 11 ≤ s.z) (h : slow j s = some s') : Lead 1 s s' := by
  intro m T
  have hp := pop_den T j s.r
  unfold slow at h
  dsimp only at h
  split at h
  · rename_i l' c ha
    split at h
    · rename_i k₁ m₁ r₁ e₁
      cases h
      obtain ⟨n, hn⟩ := act_any ha ((s.z - if (s.z % 4 == 3) then 11 else 13) / 4 + m) ((s.r.pop j).2.den T)
      have hq := pushes_den l' (s.r.pop j).2 T
      rw [e₁] at hq
      rw [← app_app, ← app_app, app_replicate, app_replicate, hp, ← hq] at hn
      refine ⟨n, T, ?_⟩
      simp only [At.cfg]
      have e2 : s.z + 2 ^ (1 + 1) * m =
          4 * ((s.z - if (s.z % 4 == 3) then 11 else 13) / 4 + m) + if (s.z % 4 == 3) then 11 else 13 := by
        by_cases h3 : s.z % 4 = 3 <;> simp [h3] <;> omega
      rw [e2, hn, show 6 * ((s.z - if (s.z % 4 == 3) then 11 else 13) / 4 + m) + c =
        6 * ((s.z - if (s.z % 4 == 3) then 11 else 13) / 4) + c + 2 * 3 ^ 1 * m by omega]
      rfl
    · cases h
  · cases h

theorem phase1_spec {s s' : At} (h : phase1 s = some s') : Lead 1 s s' := by
  unfold phase1 at h
  split at h
  · rename_i hz
    split at h
    · rename_i hc
      have ek : s.k = 2 * ((s.k - 4) / 2) + 4 := by omega
      have e4 : ∀ X : Tape, rep s.m [false] X = rep 4 [false] (rep (s.m - 4) [false] X) := fun X => by
        rw [rep_rep]; exact rep_congr (by omega) _ _
      intro n T
      split at h
      · rename_i h3
        obtain ⟨t, ht⟩ := top3 ((s.k - 4) / 2) ((s.z - 11) / 4 + n) (rep (s.m - 4) [false] (s.r.den T))
        rw [← ek, ← e4, show 2 * ((s.k - 4) / 2) + 12 = s.k + 8 by omega,
          show 6 * ((s.z - 11) / 4 + n) + 19 = (3 * s.z + 5) / 2 + 2 * 3 ^ 1 * n by omega,
          show 4 * ((s.z - 11) / 4 + n) + 11 = s.z + 2 ^ (1 + 1) * n by omega] at ht
        refine ⟨t, T, ht.trans ?_⟩
        split at h
        · rename_i h4
          split at h
          · rename_i p m r e
            cases h
            rw [e, h4]
            simp only [At.cfg, Stk.den, ← rep_rep]
            rfl
          · cases h
        · cases h
          rfl
      · rename_i h3
        obtain ⟨t, ht⟩ := top1 ((s.k - 4) / 2) ((s.z - 13) / 4 + n) (rep (s.m - 4) [false] (s.r.den T))
        rw [← ek, ← e4, show 2 * ((s.k - 4) / 2) + 2 = s.k - 2 by omega,
          show 6 * ((s.z - 13) / 4 + n) + 19 = (3 * s.z - 1) / 2 + 2 * 3 ^ 1 * n by omega,
          show 4 * ((s.z - 13) / 4 + n) + 13 = s.z + 2 ^ (1 + 1) * n by omega] at ht
        refine ⟨t, T, ht.trans ?_⟩
        split at h
        · rename_i h4
          split at h
          · rename_i p m r e
            cases h
            rw [e, h4]
            simp only [At.cfg, Stk.den, ← rep_rep]
            rfl
          · cases h
        · cases h
          rfl
    · split at h
      · rename_i e
        cases h
        exact slow_spec hz e
      · exact slow_spec hz h
  · cases h

theorem lead_add {n m : Nat} {a b c : At} (h₁ : Lead n a b) (h₂ : Lead m b c) : Lead (n + m) a c := by
  intro h T
  obtain ⟨t, T₁, ht⟩ := h₁ (2 ^ m * h) T
  obtain ⟨u, T₂, hu⟩ := h₂ (3 ^ n * h) T₁
  rw [show 2 ^ (n + 1) * (2 ^ m * h) = 2 ^ (n + m + 1) * h by
    rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega] at ht
  rw [show 2 ^ (m + 1) * (3 ^ n * h) = 2 * 3 ^ n * (2 ^ m * h) by rw [Nat.pow_succ]; ac_rfl,
    show 2 * 3 ^ m * (3 ^ n * h) = 2 * 3 ^ (n + m) * h by rw [Nat.pow_add]; ac_rfl] at hu
  exact ⟨_, T₂, steps_seq trans ht hu⟩

theorem lead_zero (s : At) : Lead 0 s s := fun h T => ⟨0, T, by simp⟩

/-! ## Many phases -/

/-- `n` phases, one by one. -/
def go : Nat → At → Option At
  | 0, s => some s
  | n + 1, s =>
    match phase1 s with
    | some s' => go n s'
    | none => none

theorem go_spec : ∀ (n : Nat) {s s' : At}, go n s = some s' → Lead n s s'
  | 0, s, _, h => by cases h; exact lead_zero s
  | n + 1, s, s', h => by
    simp only [go] at h
    split at h
    · rename_i s₁ e
      rw [Nat.add_comm]
      exact lead_add (phase1_spec e) (go_spec n h)
    · cases h

/-- Shifts in two halves: Lean's runtime refuses shifts by 2^32 or more. -/
def shr (x n : Nat) : Nat := x >>> (n / 2) >>> (n - n / 2)
def shl (x n : Nat) : Nat := x <<< (n / 2) <<< (n - n / 2)

theorem shr_eq (x n : Nat) : shr x n = x >>> n := by
  rw [shr, ← Nat.shiftRight_add, Nat.add_sub_cancel' (Nat.div_le_self _ _)]

theorem shl_eq (x n : Nat) : shl x n = x <<< n := by
  rw [shl, ← Nat.shiftLeft_add, Nat.add_sub_cancel' (Nat.div_le_self _ _)]

/-- Add the product to z.  A function of its own, so that the compiler starts the product before the phases. -/
@[noinline] def give (pq : Task Nat) : Option At → Option At
  | some r => some ⟨r.z + pq.get, r.k, r.m, r.r⟩
  | none => none

/-- `f` on y with z = y + 2^(n+1) q, and `p * q` 0s given back.  At least 64 are left in y.  Large products are
computed beside `f`. -/
def cutz (n p : Nat) (f : At → Option At) (s : At) : Option At :=
  if n < 200000 then
    let q := (s.z - 64) >>> (n + 1)
    if q = 0 then f s
    else
      match f ⟨s.z - q <<< (n + 1), s.k, s.m, s.r⟩ with
      | some r => some ⟨r.z + p * q, r.k, r.m, r.r⟩
      | none => none
  else
    let q := shr (s.z - 64) (n + 1)
    if q = 0 then f s
    else
      let y := s.z - shl q (n + 1)
      let pq := Task.spawn fun _ => p * q
      give pq (f ⟨y, s.k, s.m, s.r⟩)

theorem cutz_spec {n p : Nat} (hp : p = 2 * 3 ^ n) {f : At → Option At} (hf : ∀ s s', f s = some s' → Lead n s s')
    (s s' : At) (h : cutz n p f s = some s') : Lead n s s' := by
  have key : ∀ r, f ⟨s.z - (s.z - 64) >>> (n + 1) <<< (n + 1), s.k, s.m, s.r⟩ = some r →
      Lead n s ⟨r.z + p * ((s.z - 64) >>> (n + 1)), r.k, r.m, r.r⟩ := by
    intro r hr m T
    obtain ⟨t, T', ht⟩ := hf _ _ hr ((s.z - 64) >>> (n + 1) + m) T
    refine ⟨t, T', ?_⟩
    have hle : (s.z - 64) >>> (n + 1) <<< (n + 1) ≤ s.z := by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)
    simp only [At.cfg] at ht ⊢
    rw [Nat.shiftLeft_eq] at ht hle
    rw [show s.z - (s.z - 64) >>> (n + 1) * 2 ^ (n + 1) + 2 ^ (n + 1) * ((s.z - 64) >>> (n + 1) + m) =
      s.z + 2 ^ (n + 1) * m by rw [Nat.mul_add, Nat.mul_comm (2 ^ (n + 1)) (_ >>> _)]; omega] at ht
    rw [ht, hp, Nat.add_assoc, ← Nat.mul_add]
  unfold cutz at h
  dsimp only [Task.spawn, give] at h
  rw [shr_eq, shl_eq] at h
  split at h <;>
  · split at h
    · exact hf _ _ h
    · split at h
      · rename_i r hr
        cases h
        exact key r hr
      · cases h

/-- `2 * 3^(32 * 2^(d-1))`, ..., `2 * 3^32`. -/
def pows : Nat → List Nat
  | 0 => []
  | d + 1 =>
    match pows d with
    | [] => [2 * 3 ^ 32]
    | p :: ps => p * p / 2 :: p :: ps

theorem pows_succ (d : Nat) : pows (d + 1) = 2 * 3 ^ (32 * 2 ^ d) :: pows d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h : pows (d + 1 + 1) = match pows (d + 1) with
      | [] => [2 * 3 ^ 32]
      | p :: ps => p * p / 2 :: p :: ps := rfl
    rw [h, ih]
    simp only
    congr 1
    rw [show 2 * 3 ^ (32 * 2 ^ d) * (2 * 3 ^ (32 * 2 ^ d)) = 2 * (2 * (3 ^ (32 * 2 ^ d) * 3 ^ (32 * 2 ^ d))) by ac_rfl,
      Nat.mul_div_cancel_left _ (by decide), ← Nat.pow_add,
      show 32 * 2 ^ d + 32 * 2 ^ d = 32 * 2 ^ (d + 1) by rw [Nat.pow_succ]; omega]

/-- Keep 100,000 pairs of runs. -/
def At.trim (s : At) : At := ⟨s.z, s.k, s.m, s.r.trim 100000⟩

theorem trim_lead {n : Nat} {s s' : At} (h : Lead n s.trim s') : Lead n s s' := by
  intro m T
  obtain ⟨T₁, e⟩ := trim_den T 100000 s.r
  obtain ⟨t, T₂, ht⟩ := h m T₁
  refine ⟨t, T₂, ?_⟩
  simp only [At.cfg, At.trim, e] at ht ⊢
  exact ht

/-- `32 * 2^d` phases, with `pows d` given. -/
def leaps : Nat → List Nat → At → Option At
  | 0, _, s => go 32 s
  | _ + 1, [], _ => none
  | d + 1, p :: ps, s =>
    match cutz (32 * 2 ^ d) p (leaps d ps) (if d = 14 then s.trim else s) with
    | some s₁ => cutz (32 * 2 ^ d) p (leaps d ps) s₁
    | none => none

theorem leaps_spec : ∀ (d : Nat) (s s' : At), leaps d (pows d) s = some s' → Lead (32 * 2 ^ d) s s' := by
  intro d
  induction d with
  | zero => intro s s' h; exact go_spec 32 h
  | succ d ih =>
    intro s s' h
    rw [pows_succ] at h
    simp only [leaps] at h
    split at h
    · rename_i s₁ h1
      have a := cutz_spec rfl ih _ _ h1
      have b := cutz_spec rfl ih _ _ h
      have a' : Lead (32 * 2 ^ d) s s₁ := by
        split at a
        · exact trim_lead a
        · exact a
      rw [show 32 * 2 ^ (d + 1) = 32 * 2 ^ d + 32 * 2 ^ d by rw [Nat.pow_succ]; omega]
      exact lead_add a' b
    · cases h

/-- `32 * n` phases for `n < 2^d`, by the binary digits of `n`, with `pows d` given. -/
def many : Nat → List Nat → Nat → At → Option At
  | 0, _, _, s => some s
  | _ + 1, [], _, _ => none
  | d + 1, p :: ps, n, s =>
    if n.testBit d then
      match cutz (32 * 2 ^ d) p (leaps d ps) s with
      | some s₁ => many d ps n s₁
      | none => none
    else many d ps n s

theorem many_spec : ∀ (d n : Nat) (s s' : At), many d (pows d) n s = some s' → ∃ j, Lead j s s'
  | 0, _, s, _, h => by cases h; exact ⟨0, lead_zero s⟩
  | d + 1, n, s, s', h => by
    rw [pows_succ] at h
    simp only [many] at h
    split at h
    · split at h
      · rename_i s₁ h1
        obtain ⟨j, hj⟩ := many_spec d n _ _ h
        exact ⟨_, lead_add (cutz_spec rfl (leaps_spec d) _ _ h1) hj⟩
      · cases h
    · exact many_spec d n _ _ h

/-! ## The halt -/

/-- The walk reaches a halt before `u` is used up. -/
def dies : Nat → List Bool → List Bool → St → Bool
  | 0, _, _, _ => false
  | _ + 1, _, [], _ => false
  | f + 1, l, a :: r, q =>
    match trans q a with
    | none => true
    | some (w, .R, q') => dies f (w :: l) r q'
    | some (w, .L, q') =>
      match l with
      | [] => false
      | b :: l' => dies f l' (b :: w :: r) q'

theorem dies_spec : ∀ (f : Nat) (l u : List Bool) (q : St), dies f l u q = true →
    ∀ L R : Tape, ∃ n c, steps n ⟨app l L, app u R, q⟩ = some c ∧ step c = none
  | 0, _, _, _, h => by simp [dies] at h
  | _ + 1, _, [], _, h => by simp [dies] at h
  | f + 1, l, a :: r, q, h => by
    intro L R
    simp only [dies] at h
    split at h
    · rename_i e
      refine ⟨0, _, rfl, ?_⟩
      show TM.step trans _ = _
      simp [TM.step, e]
    · rename_i w q' e
      obtain ⟨n, c, hn, hc⟩ := dies_spec f _ _ _ h L R
      refine ⟨1 + n, c, steps_seq trans (a := 1) ?_ hn, hc⟩
      simp [TM.steps, TM.step, e]
    · rename_i w q' e
      split at h
      · cases h
      · rename_i b t
        obtain ⟨n, c, hn, hc⟩ := dies_spec f _ _ _ h L R
        refine ⟨1 + n, c, steps_seq trans (a := 1) ?_ hn, hc⟩
        simp [TM.steps, TM.step, e]

/-- A walk of the phase end halts; the moves between walks are those of `drv`. -/
def ends : Nat → List Bool → List Bool → St → Nat → Bool
  | 0, _, _, _, _ => false
  | f + 1, l, u, q, c =>
    dies FUEL l u q ||
    match walk FUEL l u q with
    | some (l', .A) =>
      decide (6 ≤ c + (lead1 l').1) &&
        ends f (if (c + (lead1 l').1) % 2 = 1 then true :: (lead1 l').2 else (lead1 l').2) [true, true, false] .F
          (2 * ((c + (lead1 l').1) / 2) - 1)
    | _ => false

theorem ends_spec (k : Nat) (T : Tape) : ∀ (f : Nat) (l u : List Bool) (q : St) (c : Nat), ends f l u q c = true →
    ∃ n e, steps n ⟨app l T, app u (rep (6 * k + c) [true] blank), q⟩ = some e ∧ step e = none
  | 0, _, _, _, _, h => by simp [ends] at h
  | f + 1, l, u, q, c, h => by
    unfold ends at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact dies_spec _ _ _ _ h _ _
    · split at h
      · rename_i l₁ e
        rw [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨n, hn⟩ := walk_spec _ _ _ _ _ _ e T (rep (6 * k + c) [true] blank)
        obtain ⟨m, r, hm, hr⟩ := ends_spec k T f _ _ _ _ h.2
        have h2 := k2_any k ((c + (lead1 l₁).1) / 2) ((c + (lead1 l₁).1) % 2) (by omega) (app (lead1 l₁).2 T)
        rw [show 6 * k + (2 * ((c + (lead1 l₁).1) / 2) + (c + (lead1 l₁).1) % 2) = 6 * k + c + (lead1 l₁).1 by omega,
          ← rep_rep, ← app_lead1 l₁ T] at h2
        have e3 : app (List.replicate ((c + (lead1 l₁).1) % 2) true) (app (lead1 l₁).2 T) =
            app (if (c + (lead1 l₁).1) % 2 = 1 then true :: (lead1 l₁).2 else (lead1 l₁).2) T := by
          rcases Nat.mod_two_eq_zero_or_one (c + (lead1 l₁).1) with e0 | e0 <;> rw [e0] <;> rfl
        rw [e3] at h2
        exact ⟨_, r, steps_seq trans hn (steps_seq trans (across _ _) (steps_seq trans h2 hm)), hr⟩
      · cases h

/-- The phase from `s` (z = 1 mod 4) halts. -/
def last (s : At) : Bool :=
  s.z % 4 == 1 && decide (13 ≤ s.z) &&
    match s.r.pop 12 with
    | (l, _) =>
      match List.replicate s.k true ++ (List.replicate s.m false ++ l) with
      | [] => false
      | a :: l => ends 1000 l (a :: W false) (Q false) 19

theorem last_spec {s : At} (h : last s = true) (T : Tape) : ∃ n c, steps n (s.cfg 0 T) = some c ∧ step c = none := by
  unfold last at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hp := pop_den T 12 s.r
  split at h3
  · cases h3
  · rename_i a l₁ e₁
    obtain ⟨n, c, hn, hc⟩ := ends_spec ((s.z - 13) / 4) ((s.r.pop 12).2.den T) _ _ _ _ _ h3
    have h0 := entry1 ((s.z - 13) / 4) a (app l₁ ((s.r.pop 12).2.den T))
    rw [show 4 * ((s.z - 13) / 4) + 13 = s.z + 0 by omega, ← app_cons, ← e₁, ← app_app, ← app_app, app_replicate,
      app_replicate, hp] at h0
    exact ⟨_, c, steps_seq trans h0 hn, hc⟩

/-- The evaluated check: `32 * (2^d + n) + i` phases from blank tape succeed (n < 2^d), and the next one halts. -/
def run (d n i : Nat) : Bool :=
  let ps := pows d
  match leaps d ps ⟨11, 14, 2000, .nil⟩ with
  | none => false
  | some s₀ =>
    match many d ps n s₀ with
    | none => false
    | some s₁ =>
      match go i s₁ with
      | none => false
      | some s₂ => last s₂

theorem halts_of {d n i : Nat} (h : run d n i = true) : HaltsFromBlank := by
  unfold run at h
  dsimp only at h
  split at h
  · cases h
  · rename_i s₀ h0
    split at h
    · cases h
    · rename_i s₁ h1
      split at h
      · cases h
      · rename_i s₂ h2
        obtain ⟨j, hj⟩ := many_spec d n _ _ h1
        have hl := lead_add (leaps_spec d _ _ h0) (lead_add hj (go_spec i h2))
        obtain ⟨t, T, ht⟩ := hl 0 blank
        obtain ⟨u, c, hu, hc⟩ := last_spec h T
        have hi := init_ok
        have e : pc (List.replicate 14 true) 11 =
            (⟨11, 14, 2000, .nil⟩ : At).cfg (2 ^ (32 * 2 ^ d + (j + i) + 1) * 0) blank := by
          simp only [pc, At.cfg, Stk.den, Nat.mul_zero, Nat.add_zero]
          rw [app_replicate, ← app_replicate 2000, zeros_blank]
        rw [e] at hi
        exact ⟨_, c, steps_seq trans hi (steps_seq trans ht hu), hc⟩

end H55074
