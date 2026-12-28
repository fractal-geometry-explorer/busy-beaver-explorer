import EventMap

/-!
# The event map with step counts

`EventMap.lean` follows one visit of the left end in one step.  Here every visit also gets a lower bound for its number of machine steps.  A block
of about 3j ones is dealt in j deals, and these take at least `6 j^2` steps (`deals`); all other steps are left out.

* `visitC l w`: the map `visit`, which adds the bound to `w`; `visitC_sound` proves it.
* `runC n l w` does n visits, and `no_halt_of`: if it ends with a list and the number `N`, the machine does not halt in its first `N` steps.
* `no_halt_12` (kernel): 10^12 steps, in 17,000 visits.  `Long.lean` (compiled code) goes on.
-/

set_option autoImplicit false

namespace H68273

open TM

/-- The machine goes from `c` to `d` in at least `w` steps. -/
def Takes (w : Nat) (c d : Config) : Prop := ∃ n, w ≤ n ∧ steps n c = some d

theorem Takes.trans {w v : Nat} {a b c : Config} (h : Takes w a b) (k : Takes v b c) : Takes (w + v) a c := by
  obtain ⟨n, hn, h⟩ := h
  obtain ⟨m, hm, k⟩ := k
  exact ⟨n + m, by omega, steps_seq H68273.trans h k⟩

theorem Takes.cast {w v : Nat} {c c' d d' : Config} (h : Takes w c d) (e₁ : c' = c) (e₂ : d = d') (e : v ≤ w) : Takes v c' d' := by
  subst e₁ e₂
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, by omega, h⟩

theorem _root_.TM.Star.takes {c d : Config} (h : Star H68273.trans c d) : Takes 0 c d := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, Nat.zero_le _, h⟩

theorem _root_.TM.Plus.takes {c d : Config} (h : Plus H68273.trans c d) : Takes 0 c d := h.star.takes

/-- j deals. -/
theorem F_cost (s : List Nat) (k n j m : Nat) (R : Tape) :
    Takes (6 * (j * j)) (Fcfg s k (n + 1 + 3 * j) m R) (Fcfg s (k + j) (n + 1) (m + 2 * j) R) :=
  ⟨_, by rw [Nat.mul_assoc 6 j j]; omega, deals n j (cons false (stk s)) R k m⟩

/-- An entry, j deals and an end. -/
theorem Takes.three {j : Nat} {a b b' c c' d : Config} (h₁ : Plus H68273.trans a b) (h₂ : Takes (6 * (j * j)) b' c) (h₃ : Plus H68273.trans c' d)
    (e : b = b') (e' : c = c') : Takes (6 * (j * j)) a d := by
  subst e e'
  exact ((h₁.takes.trans h₂).trans h₃.takes).cast rfl rfl (by omega)

theorem C_r1c (a : Nat) (s : List Nat) (i m : Nat) (R : Tape) :
    Takes (6 * (i * i)) (Ccfg (a :: s) (3 * i + 5) (cons false (rep m [true] R))) (Ccfg ((i + 2) :: a :: s) (m + 2 * i + 2) R) :=
  .three ((C_four a s (3 * i + 1) m R).cast (by tp) rfl) (F_cost (a :: s) 0 2 i (m + 2) R)
    ((F_end1 (a :: s) (0 + i) (m + 2 + 2 * i) R).cast rfl (by tp)) (by tp) (by tp)

theorem C_r2c (a : Nat) (s : List Nat) (i m : Nat) (R : Tape) :
    Takes (6 * ((i + 1) * (i + 1))) (Ccfg (a :: s) (3 * i + 6) (cons false (rep m [true] R)))
      (Dcfg (a :: s) (rep (i + 1) [true] (cons false (rep (m + 2 * i + 9) [true] R)))) :=
  .three ((C_four a s (3 * i + 2) m R).cast (by tp) rfl) (F_cost (a :: s) 0 0 (i + 1) (m + 2) R)
    ((F_end2 (a :: s) i (m + 2 + 2 * (i + 1)) R).cast rfl (by tp)) (by tp) (by tp)

theorem C_r0c (a : Nat) (s : List Nat) (i m p : Nat) (R : Tape) :
    Takes (6 * (i * i)) (Ccfg (a :: s) (3 * i + 4) (cons false (rep m [true] (cons false (rep p [true] R)))))
      (Dcfg ((i + 1) :: a :: s) (rep (m + 2 * i + 4) [true] (cons false (rep (p + 2) [true] R)))) :=
  .three ((C_four a s (3 * i) m (cons false (rep p [true] R))).cast (by tp) rfl) (F_cost (a :: s) 0 1 i (m + 2) (cons false (rep p [true] R)))
    ((F_end0 (a :: s) (0 + i) (m + 2 + 2 * i) p R).cast rfl (by tp)) (by tp) (by tp)

theorem A_r1c (i m : Nat) (R : Tape) : Takes (6 * (i * i)) (L0 (3 * i + 4) m R) (Ccfg [i + 2] (m + 2 * i) R) :=
  .three ((L_enter (3 * i + 3) m R).cast (by tp) rfl) (F_cost [] 0 2 i m R) ((F_end1 [] (0 + i) (m + 2 * i) R).cast rfl (by tp)) (by tp) (by tp)

theorem A_r2c (i m : Nat) (R : Tape) :
    Takes (6 * ((i + 1) * (i + 1))) (L0 (3 * i + 5) m R) (Dcfg [] (rep (i + 1) [true] (cons false (rep (m + 2 * i + 7) [true] R)))) :=
  .three ((L_enter (3 * i + 4) m R).cast (by tp) rfl) (F_cost [] 0 0 (i + 1) m R)
    ((F_end2 [] i (m + 2 * (i + 1)) R).cast rfl (by tp)) (by tp) (by tp)

theorem A_r0c (i m p : Nat) (R : Tape) :
    Takes (6 * (i * i)) (L0 (3 * i + 3) m (cons false (rep p [true] R)))
      (Dcfg [i + 1] (rep (m + 2 * i + 2) [true] (cons false (rep (p + 2) [true] R)))) :=
  .three ((L_enter (3 * i + 2) m (cons false (rep p [true] R))).cast (by tp) rfl) (F_cost [] 0 1 i m (cons false (rep p [true] R)))
    ((F_end0 [] (0 + i) (m + 2 * i) p R).cast rfl (by tp)) (by tp) (by tp)

/-! ## The map with its bound -/

/-- The bound for a block whose third is `j`. -/
def cost (j : Nat) : Nat := let i := j - 2; 6 * (i * i)

theorem cost_le {j i : Nat} (h : j ≤ i + 2) : cost j ≤ 6 * (i * i) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul (by omega) (by omega))

/-- `later` with the bound added to `w`. -/
def laterC : Nat → List Nat → Nat → List Nat → Nat → Option (List Nat × Nat)
  | 0, _, _, _, _ => none
  | f + 1, s, cur, rest, w =>
    if cur = 4 then laterC f (1 :: s) (hd rest + 2) rest.tail w
    else if cur < 6 then none
    else
      let j := cur / 3
      let r := cur % 3
      let w := w + cost j
      if r = 1 then laterC f (j :: s) (hd rest + 2 * j) rest.tail w
      else if r = 2 then some (unstack s ((j - 1) :: (hd rest + 2 * j + 5) :: rest.tail), w)
      else some (unstack ((j - 1) :: s) ((hd rest + 2 * j) :: (hd rest.tail + 2) :: rest.tail.tail), w)

/-- `visit` with the bound added to `w`; at most 60 blocks are dealt. -/
def visitC (l : List Nat) (w : Nat) : Option (List Nat × Nat) :=
  match l with
  | [] => none
  | l0 :: rest =>
    if l0 = 0 then none
    else if l0 = 1 then (if hd rest < 2 then none else laterC 60 [1] (hd rest) rest.tail w)
    else if l0 = 2 then some ((hd rest + 5) :: (hd rest.tail + 2) :: rest.tail.tail, w)
    else
      let j := l0 / 3
      let r := l0 % 3
      let w := w + cost j
      if r = 1 then laterC 60 [j + 1] (hd rest + 2 * j) rest.tail w
      else if r = 2 then some (j :: (hd rest + 2 * j + 5) :: rest.tail, w)
      else some ((j + 1) :: (hd rest + 2 * j) :: (hd rest.tail + 2) :: rest.tail.tail, w)

theorem laterC_sound : ∀ (f a : Nat) (s : List Nat) (cur : Nat) (rest : List Nat) (w : Nat) (out : List Nat) (v : Nat), Pos (a :: s) →
    laterC f (a :: s) cur rest w = some (out, v) →
    ∃ u, v = w + u ∧ Takes u (Ccfg (a :: s) (cur - 2) (cons false (blk rest))) (Lcfg out) := by
  intro f
  induction f with
  | zero => intro a s cur rest w out v _ h; simp [laterC] at h
  | succ f ih =>
    intro a s cur rest w out v hp h
    rw [blk_eq rest]
    simp only [laterC] at h
    split at h
    · rename_i h4
      subst h4
      obtain ⟨u, e, t⟩ := ih 1 (a :: s) (hd rest + 2) rest.tail w out v ⟨by omega, hp⟩ h
      exact ⟨u, e, ((C_two a s (hd rest) _).takes.trans (t.cast (by tp) rfl (Nat.le_refl _))).cast rfl rfl (by omega)⟩
    · split at h
      · cases h
      · split at h
        · rename_i h4 h6 h1
          obtain ⟨u, e, t⟩ := ih (cur / 3) (a :: s) (hd rest + 2 * (cur / 3)) rest.tail _ out v ⟨by omega, hp⟩ h
          exact ⟨cost (cur / 3) + u, by omega, ((C_r1c a s (cur / 3 - 2) (hd rest) _).cast (by tp) rfl (cost_le (by omega))).trans
            (t.cast (by tp) rfl (Nat.le_refl _))⟩
        · split at h
          · rename_i h4 h6 h1 h2
            cases h
            exact ⟨_, rfl, (((C_r2c a s (cur / 3 - 2) (hd rest) _).cast (by tp) rfl (cost_le (by omega))).trans
              ((sweep_all (a :: s) _ hp).cast (by tp) rfl).takes)⟩
          · rename_i h4 h6 h1 h2
            cases h
            rw [blk_eq rest.tail]
            exact ⟨_, rfl, (((C_r0c a s (cur / 3 - 2) (hd rest) (hd rest.tail) _).cast (by tp) rfl (cost_le (by omega))).trans
              ((sweep_all ((cur / 3 - 1) :: a :: s) _ ⟨by omega, hp⟩).cast (by tp) rfl).takes)⟩

/-- **A visit takes at least the steps that `visitC` adds.** -/
theorem visitC_sound {l out : List Nat} {w v : Nat} (h : visitC l w = some (out, v)) : ∃ u, v = w + u ∧ Takes u (Lcfg l) (Lcfg out) := by
  cases l with
  | nil => simp [visitC] at h
  | cons l0 rest =>
    rw [Lcfg_eq]
    simp only [visitC] at h
    split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · rename_i h0 h1 h2
          subst h1
          obtain ⟨u, e, t⟩ := laterC_sound 60 1 [] (hd rest) rest.tail w out v ⟨by omega, trivial⟩ h
          exact ⟨u, e, (((L_one (hd rest - 2) _).cast (by tp) rfl).takes.trans t).cast rfl rfl (by omega)⟩
      · split at h
        · rename_i h0 h1 h2
          subst h2
          cases h
          rw [blk_eq rest.tail]
          exact ⟨0, rfl, ((A_two (hd rest) (hd rest.tail) _).cast rfl (by tp)).takes⟩
        · split at h
          · rename_i h0 h1 h2 h3
            obtain ⟨u, e, t⟩ := laterC_sound 60 (l0 / 3 + 1) [] (hd rest + 2 * (l0 / 3)) rest.tail _ out v ⟨by omega, trivial⟩ h
            exact ⟨cost (l0 / 3) + u, by omega, ((A_r1c (l0 / 3 - 1) (hd rest) _).cast (by tp) rfl (cost_le (by omega))).trans
              (t.cast (by tp) rfl (Nat.le_refl _))⟩
          · split at h
            · rename_i h0 h1 h2 h3 h4
              cases h
              refine ⟨_, rfl, (A_r2c (l0 / 3 - 1) (hd rest) _).cast (by tp) (by tp) ?_⟩
              exact cost_le (by omega)
            · rename_i h0 h1 h2 h3 h4
              cases h
              rw [blk_eq rest.tail]
              exact ⟨_, rfl, (((A_r0c (l0 / 3 - 1) (hd rest) (hd rest.tail) _).cast (by tp) rfl (cost_le (by omega))).trans
                ((sweep_all [l0 / 3] _ ⟨by omega, trivial⟩).cast (by tp) rfl).takes)⟩

/-- `n` visits, with the bound added up. -/
def runC : Nat → List Nat → Nat → Option (List Nat × Nat)
  | 0, l, w => some (l, w)
  | n + 1, l, w => match visitC l w with
    | none => none
    | some (l, w) => runC n l w

theorem runC_sound : ∀ (n : Nat) {l out : List Nat} {w v : Nat}, runC n l w = some (out, v) → ∃ u, v = w + u ∧ Takes u (Lcfg l) (Lcfg out)
  | 0, l, out, w, v, h => by cases h; exact ⟨0, rfl, 0, Nat.le_refl _, rfl⟩
  | n + 1, l, out, w, v, h => by
    simp only [runC] at h
    split at h
    · cases h
    · rename_i l' w' e
      obtain ⟨u, rfl, t⟩ := visitC_sound e
      obtain ⟨u', rfl, t'⟩ := runC_sound n h
      exact ⟨u + u', by omega, t.trans t'⟩

/-- The run of `n` visits from `l` ends with a bound of at least `N`. -/
def reaches (n : Nat) (l : List Nat) (N : Nat) : Bool := match runC n l 0 with
  | none => false
  | some (_, v) => decide (N ≤ v)

/-- **No halt in the first `N` steps**, from a computed run of the map. -/
theorem no_halt_of {n N : Nat} (h : reaches n [7, 2] N = true) : ∃ c, steps N init = some c := by
  unfold reaches at h
  split at h
  · cases h
  · rename_i l v e
    obtain ⟨u, rfl, k, hk, s⟩ := runC_sound n e
    have hN : N ≤ 0 + u := of_decide_eq_true h
    obtain ⟨i, hi⟩ : ∃ i, 66 + k = N + i := ⟨66 + k - N, by omega⟩
    have := steps_seq H68273.trans start s
    rw [hi] at this
    exact steps_le H68273.trans this

/-- **No halt in the first 10^12 steps**, by the kernel alone, in 17,000 visits. -/
theorem no_halt_12 : ∃ c, steps (10 ^ 12) init = some c := no_halt_of (n := 17000) (by decide +kernel)

#print axioms no_halt_12
#print axioms runC_sound
#eval (runC 17000 [7, 2] 0).map (·.2)

end H68273
