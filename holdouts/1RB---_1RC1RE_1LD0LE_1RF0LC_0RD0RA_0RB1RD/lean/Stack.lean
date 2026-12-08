import StackRules
import TM.MapOrbit

/-!
# The stack map, for every regular event

The table of `Table.lean` (that of 1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---, the same as this holdout's with the
states renamed).  Whenever the head is in state C at the right end of the tape, the tape is a *stack of levels*

    0^inf [1^n_k (01)^m_k 0] ... [1^n_2 (01)^m_2 0] 1^n_1 (01)^m_1 C> 0^inf

written `SC s` with `s = [(n_1, m_1), (n_2, m_2), ...]` (`encL`, nearest level first).  `phi` is the map to the next
such moment, defined for these *regular* events:

* `n_1 >= 3`: trips, each turning three ones into five more units (`s_trip`, `trips`), until 0, 1 or 2 ones are left;
  a level 1 left with one 1 is the same tape as level 2 with more units (`bump`);
* `n_1 = 0`, `m_1 >= 4`: level 1 is rebuilt as 2 m_1 + 6 ones and three units, joined to level 2 (`s_zero`, `glue`);
* `n_1 = 2`, `m_1 >= 7`: a *carry*.  The head runs left (`s_start1`, then `s_desc` once per level) over every level
  whose run is two ones, leaving a region behind for each, and stops at the first other run (`descend`): three or
  more ones make a trip of that level (`s_botT`), no ones rebuild it from its units (`s_botZ`; the end of the stack
  counts as an empty level).  It then returns right (`retAll`): each level of two ones that it passed becomes a
  level of 2m - 10 ones and six units (2m - 6 for the deepest one when the bottom made a trip) (`s_ret`), and level 1
  becomes 2 m_1 - 8 ones and three units (2 m_1 - 4 if level 2 itself made a trip) (`s_fin`, `s_fin0`).
  This holds for every depth.  It needs every level of two ones that is passed to have at least six units (five
  for the deepest one before a trip) and at least one unit to be passed at all.

Every other stack is *not covered* (`phi = none`): a level-1 count below the bounds above, a level of two ones with
fewer units, or a level with one 1 under the descent.  `phi_sound`: each step of `phi` is a run of the machine of
at least one step.  `not_halts_from`: if the orbit of `phi` from a stack the machine reaches is defined for ever, the
machine does not halt.
-/

namespace H47099

open TM

/-- A level: its count of ones and its count of units `01`. -/
abbrev Lv := Nat × Nat

/-- The tape left of the head for a stack of levels, nearest cell first. -/
def encL : List Lv → Tape
  | [] => blank
  | (n, m) :: s => rep m [true, false] (rep n [true] (cons false (encL s)))

/-- The head in state C at the right end of the stack `s`. -/
def SC (s : List Lv) : Config := ⟨encL s, blank, .C⟩

/-! ## Tape identities -/

/-- `k` ones and `u` units written after the stack `s` (no 0 between), as a stack. -/
def glue (k u : Nat) : List Lv → List Lv
  | [] => [(k, u)]
  | (n, 0) :: a => (k + n, u) :: a
  | (n, m + 1) :: a => (k + 1, u) :: (n, m) :: a

theorem glue_spec (k u : Nat) (s : List Lv) : rep u [true, false] (rep k [true] (encL s)) = encL (glue k u s) := by
  match s with
  | [] =>
    show rep u [true, false] (rep k [true] blank) = rep u [true, false] (rep k [true] (cons false blank))
    rw [cons_false_blank]
  | (n, 0) :: a =>
    show rep u [true, false] (rep k [true] (rep n [true] (cons false (encL a)))) =
      rep u [true, false] (rep (k + n) [true] (cons false (encL a)))
    rw [ones_ones]
  | (n, m + 1) :: a =>
    show rep u [true, false] (rep k [true] (cons true (cons false (rep m [true, false] (rep n [true] (cons false (encL a))))))) =
      rep u [true, false] (rep (k + 1) [true] (cons false (rep m [true, false] (rep n [true] (cons false (encL a))))))
    rw [ones_snoc]

/-- A level `(n, c)` above `s`, where a level with one 1 is merged into the next one as units. -/
def bump (n c : Nat) (s : List Lv) : List Lv :=
  match n, s with
  | 1, [] => [(0, c + 1)]
  | 1, (n', m') :: a => (n', m' + c + 1) :: a
  | n, a => (n, c) :: a

theorem bump_spec (n c : Nat) (s : List Lv) : encL (bump n c s) = encL ((n, c) :: s) := by
  unfold bump
  split
  · show rep (c + 1) [true, false] (cons false blank) = rep c [true, false] (app [true, false] blank)
    rw [cons_false_blank, rep_app_comm]
  · rename_i n' m' a
    show rep (m' + c + 1) [true, false] (rep n' [true] (cons false (encL a))) =
      rep c [true, false] (app [true, false] (rep m' [true, false] (rep n' [true] (cons false (encL a)))))
    rw [rep_app_comm, ← rep_add]
    congr 1
    omega
  · rfl

theorem ones_plus (k j : Nat) (Y : Tape) : rep (2 * k + j) [true] Y = rep j [true] (rep k [true, true] Y) := by
  rw [ones_two, ones_ones]
  congr 1
  omega

theorem tf_seven (c : Nat) (Y : Tape) :
    rep (c + 7) [true, false] Y = app [true, false, true, false, true, false, true, false, true, false, true, false]
      (rep c [true, false] (cons true (cons false Y))) := by
  rw [show cons true (cons false Y) = app [true, false] Y from rfl, rep_app_comm]
  rfl

/-! ## The descent -/

/-- The run of a level, `1^n 0` and the levels `s` beyond it. -/
def runT (n : Nat) (s : List Lv) : Tape := rep n [true] (cons false (encL s))

/-- A region left on the right by the descent. -/
def reg (b : Nat) (Q : Tape) : Tape :=
  cons true (cons false (cons true (cons false (cons false (rep b [true, false] Q)))))

/-- Regions, nearest (deepest) first. -/
def regs : List Nat → Tape → Tape
  | [], Q => Q
  | r :: rs, Q => reg r (regs rs Q)

/-- What `s_start1` leaves right of level 1's units. -/
def Q0 : Tape := cons true (cons false (cons true (cons false (cons true (cons false (cons true blank))))))

/-- The descent: the head in state A at the units of a level, the run left of them is `L`. -/
def dcfg (L : Tape) (m : Nat) (Q : Tape) : Config := ⟨cons false L, cons true (rep m [true, false] Q), .A⟩

/-- Where the descent stops: a run of n + 3 ones (`trip n c s`) or an empty run (`zero c s`), with c units, the
levels s beyond. -/
inductive Bot where
  | trip (n c : Nat) (s : List Lv)
  | zero (c : Nat) (s : List Lv)

def botCfg : Bot → Tape → Config
  | .trip n c s, Q => dcfg (runT (n + 3) s) c Q
  | .zero c s, Q => dcfg (runT 0 s) c Q

/-- The descent from a run of two ones with `m` units shifted to the right and the levels `s` beyond: where it
stops, and the regions left behind (deepest first, `rs` already there). -/
def descend : Nat → List Lv → List Nat → Option (Bot × List Nat)
  | 0, _, _ => none
  | b + 1, [], rs => some (.zero 0 [], b :: rs)
  | b + 1, (n, c) :: s, rs =>
    if n = 2 then (if c = 0 then none else descend c s (b :: rs))
    else if n = 0 then some (.zero c s, b :: rs)
    else if 3 ≤ n then some (.trip (n - 3) c s, b :: rs)
    else none

theorem desc_step (n c b : Nat) (s : List Lv) (Q : Tape) :
    Plus trans (dcfg (runT 2 ((n, c) :: s)) (b + 1) Q) (dcfg (runT n s) c (reg b Q)) :=
  plus_of (s_desc b c (runT n s) Q) rfl rfl

theorem descend_sound : ∀ (s : List Lv) (m : Nat) (rs : List Nat) (bt : Bot) (rs' : List Nat),
    descend m s rs = some (bt, rs') → Plus trans (dcfg (runT 2 s) m (regs rs Q0)) (botCfg bt (regs rs' Q0)) := by
  intro s
  induction s with
  | nil =>
    intro m rs bt rs' h
    match m, h with
    | b + 1, h =>
      simp only [descend, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have e : runT 2 [] = runT 2 [(0, 0)] :=
        congrArg (fun x => rep 2 [true] (cons false x)) cons_false_blank.symm
      rw [e]
      exact plus_of (s_desc b 0 (runT 0 []) (regs rs Q0)) rfl rfl
  | cons l s ih =>
    intro m rs bt rs' h
    obtain ⟨n, c⟩ := l
    match m, h with
    | b + 1, h =>
      simp only [descend] at h
      by_cases h2 : n = 2
      · subst h2
        by_cases hc : c = 0
        · simp [hc] at h
        · simp only [ite_true, hc, ite_false] at h
          obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
          exact (desc_step 2 (c' + 1) b s (regs rs Q0)).trans (ih (c' + 1) (b :: rs) bt rs' h)
      · by_cases h0 : n = 0
        · subst h0
          simp only [show (0 : Nat) ≠ 2 by decide, ite_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact desc_step 0 c b s (regs rs Q0)
        · by_cases h3 : 3 ≤ n
          · simp only [h2, h0, h3, ite_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
            rw [show k + 3 - 3 = k by omega]
            exact desc_step (k + 3) c b s (regs rs Q0)
          · simp [h2, h0, h3] at h

/-! ## The bottom and the return -/

/-- The return: the head in state B at the regions, the levels `done` finished, `2i + 1` ones of the next one
written. -/
def rcfg (done : List Lv) (i : Nat) (Q : Tape) : Config :=
  ⟨cons true (rep i [true, true] (cons false (encL done))), Q, .B⟩

/-- The bottom move: the levels finished, the ones written, the regions left. -/
def bot : Bot → List Nat → Option (List Lv × Nat × List Nat)
  | .trip n c s, r :: rs => if 4 ≤ r then some (bump n (c + 7) s, r - 3, rs) else none
  | .zero c s, r :: rs => if 5 ≤ r then some (glue (2 * c + 4) 6 s, r - 5, rs) else none
  | _, [] => none

theorem bot_sound (bt : Bot) (rs : List Nat) (done : List Lv) (i : Nat) (rs' : List Nat)
    (h : bot bt rs = some (done, i, rs')) : Plus trans (botCfg bt (regs rs Q0)) (rcfg done i (regs rs' Q0)) := by
  match bt, rs, h with
  | .trip n c s, r :: rs, h =>
    simp only [bot] at h
    by_cases hr : 4 ≤ r
    · simp only [hr, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨b, rfl⟩ : ∃ b, r = b + 4 := ⟨r - 4, by omega⟩
      refine plus_of (s_botT b c n (encL s) (regs rs Q0)) rfl ?_
      show _ = (⟨cons true (rep (b + 4 - 3) [true, true] (cons false (encL (bump n (c + 7) s)))), _, .B⟩ : Config)
      rw [bump_spec, show b + 4 - 3 = b + 1 by omega]
      show _ = (⟨cons true (rep (b + 1) [true, true] (cons false (rep (c + 7) [true, false] (rep n [true]
        (cons false (encL s)))))), _, .B⟩ : Config)
      rw [tf_seven]
      rfl
    · simp [hr] at h
  | .zero c s, r :: rs, h =>
    simp only [bot] at h
    by_cases hr : 5 ≤ r
    · simp only [hr, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨b, rfl⟩ : ∃ b, r = b + 5 := ⟨r - 5, by omega⟩
      refine plus_of (s_botZ b c (encL s) (regs rs Q0)) rfl ?_
      show _ = (⟨cons true (rep (b + 5 - 5) [true, true] (cons false (encL (glue (2 * c + 4) 6 s)))), _, .B⟩ : Config)
      rw [← glue_spec, show b + 5 - 5 = b by omega, ones_plus]
      rfl
    · simp [hr] at h

/-- The return over the regions, deepest first; the last is level 1's. -/
def retAll : List Lv → Nat → List Nat → Option (List Lv)
  | done, i, [] => some ((2 * i + 6, 3) :: done)
  | done, i, [r] => if 5 ≤ r then some ((2 * (r - 5) + 6, 3) :: (2 * i + 2, 6) :: done) else none
  | done, i, r :: r' :: rs => if 5 ≤ r then retAll ((2 * i + 2, 6) :: done) (r - 5) (r' :: rs) else none

theorem two_more (i : Nat) (Y : Tape) : cons true (cons true (rep i [true, true] Y)) = rep (2 * i + 2) [true] Y := by
  rw [ones_two]; rfl

theorem retAll_sound : ∀ (rs : List Nat) (done : List Lv) (i : Nat) (s' : List Lv),
    retAll done i rs = some s' → Plus trans (rcfg done i (regs rs Q0)) (SC s') := by
  intro rs
  induction rs with
  | nil =>
    intro done i s' h
    simp only [retAll, Option.some.injEq] at h
    subst h
    refine plus_of (s_fin0 (rep i [true, true] (cons false (encL done)))) rfl ?_
    show _ = (⟨rep 3 [true, false] (rep (2 * i + 6) [true] (cons false (encL done))), blank, .C⟩ : Config)
    rw [ones_plus]
    rfl
  | cons r rs ih =>
    intro done i s' h
    match rs, h with
    | [], h =>
      simp only [retAll] at h
      by_cases hr : 5 ≤ r
      · simp only [hr, ite_true, Option.some.injEq] at h
        subst h
        obtain ⟨b, rfl⟩ : ∃ b, r = b + 5 := ⟨r - 5, by omega⟩
        refine plus_of (s_fin b (rep i [true, true] (cons false (encL done)))) rfl ?_
        show _ = (⟨rep 3 [true, false] (rep (2 * (b + 5 - 5) + 6) [true] (cons false (rep 6 [true, false]
          (rep (2 * i + 2) [true] (cons false (encL done)))))), blank, .C⟩ : Config)
        rw [show b + 5 - 5 = b by omega, ones_plus, ← two_more]
        rfl
      · simp [hr] at h
    | r' :: rs, h =>
      simp only [retAll] at h
      by_cases hr : 5 ≤ r
      · simp only [hr, ite_true] at h
        obtain ⟨b, rfl⟩ : ∃ b, r = b + 5 := ⟨r - 5, by omega⟩
        have h1 : Plus trans (rcfg done i (regs ((b + 5) :: r' :: rs) Q0))
            (rcfg ((2 * i + 2, 6) :: done) b (regs (r' :: rs) Q0)) := by
          refine plus_of (s_ret b (rep i [true, true] (cons false (encL done))) (regs (r' :: rs) Q0)) rfl ?_
          show _ = (⟨cons true (rep b [true, true] (cons false (rep 6 [true, false] (rep (2 * i + 2) [true]
            (cons false (encL done)))))), _, .B⟩ : Config)
          rw [← two_more]
          rfl
        rw [show b + 5 - 5 = b by omega] at h
        exact h1.trans (ih ((2 * i + 2, 6) :: done) b s' h)
      · simp [hr] at h

/-! ## The map -/

/-- A carry from level 1 = (2, a + 7) and the levels `s` beyond. -/
def carry (a : Nat) (s : List Lv) : Option (List Lv) :=
  match descend (a + 6) s [] with
  | none => none
  | some (bt, rs) =>
    match bot bt rs with
    | none => none
    | some (done, i, rs') => retAll done i rs'

/-- The stack map on regular stacks; `none` means *not covered* (not *halts*). -/
def phi : List Lv → Option (List Lv)
  | (n + 3, m + 1) :: s => some (bump (n % 3) (m + 6 + 5 * (n / 3)) s)
  | (0, m + 4) :: s => some (glue (2 * m + 14) 3 s)
  | (2, a + 7) :: s => carry a s
  | _ => none

theorem carry_sound (a : Nat) (s s' : List Lv) (h : carry a s = some s') : Plus trans (SC ((2, a + 7) :: s)) (SC s') := by
  unfold carry at h
  split at h
  · cases h
  · rename_i bt rs hd
    split at h
    · cases h
    · rename_i done i rs' hb
      have h0 : Plus trans (SC ((2, a + 7) :: s)) (dcfg (runT 2 s) (a + 6) (regs [] Q0)) :=
        plus_of (s_start1 a (encL s)) rfl rfl
      exact h0.trans ((descend_sound s (a + 6) [] bt rs hd).trans ((bot_sound bt rs done i rs' hb).trans
        (retAll_sound rs' done i s' h)))

/-- `k + 1` trips of level 1 at once. -/
theorem trips (k : Nat) : ∀ (n m : Nat) (s : List Lv),
    Plus trans (SC ((3 * k + n + 3, m + 1) :: s)) (SC ((n, m + 6 + 5 * k) :: s)) := by
  induction k with
  | zero =>
    intro n m s
    exact plus_of (s_trip m (rep n [true] (cons false (encL s)))) (by rw [show 3 * 0 + n + 3 = n + 3 by omega]; rfl) rfl
  | succ k ih =>
    intro n m s
    have h1 := ih (n + 3) m s
    rw [show 3 * k + (n + 3) + 3 = 3 * (k + 1) + n + 3 by omega] at h1
    have h2 : Plus trans (SC ((n + 3, m + 5 + 5 * k + 1) :: s)) (SC ((n, m + 6 + 5 * (k + 1)) :: s)) :=
      plus_of (s_trip (m + 5 + 5 * k) (rep n [true] (cons false (encL s)))) rfl
        (by rw [show m + 6 + 5 * (k + 1) = m + 5 + 5 * k + 6 by omega]; rfl)
    rw [show m + 6 + 5 * k = m + 5 + 5 * k + 1 by omega] at h1
    exact h1.trans h2

theorem phi_sound (s s' : List Lv) (h : phi s = some s') : Plus trans (SC s) (SC s') := by
  unfold phi at h
  split at h
  · rename_i n m s
    simp only [Option.some.injEq] at h
    subst h
    have ht := trips (n / 3) (n % 3) m s
    rw [show 3 * (n / 3) + n % 3 + 3 = n + 3 by omega] at ht
    show Plus trans (SC _) (⟨encL (bump (n % 3) (m + 6 + 5 * (n / 3)) s), blank, .C⟩ : Config)
    rw [bump_spec]
    exact ht
  · rename_i m s
    simp only [Option.some.injEq] at h
    subst h
    refine plus_of (s_zero m (encL s)) rfl ?_
    show _ = (⟨encL (glue (2 * m + 14) 3 s), blank, .C⟩ : Config)
    rw [← glue_spec, show 2 * m + 14 = 2 * (m + 4) + 6 by omega, ones_plus,
      show rep (m + 4) [true, true] (encL s) = rep (m + 3) [true, true] (app [true, true] (encL s)) from
        (rep_app_comm _ _ _).symm]
    rfl
  · rename_i a s
    exact carry_sound a s s' h
  · cases h

/-- **The conditional reduction**: if a configuration reaches a stack whose orbit under `phi` is defined for ever,
the machine does not halt from it. -/
theorem not_halts_from {c₀ : Config} {t : Nat} {s₀ : List Lv} (h₀ : steps t c₀ = some (SC s₀))
    (h : ∀ n, ∃ s, orbit phi s₀ n = some s) : ¬ TM.Halts trans c₀ := by
  have reach : ∀ n s, orbit phi s₀ n = some s → ∃ t', n ≤ t' ∧ steps t' c₀ = some (SC s) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      cases hs
      exact ⟨t, Nat.zero_le _, h₀⟩
    | succ n ih =>
      intro s hs
      simp only [orbit] at hs
      cases e : orbit phi s₀ n with
      | none => rw [e] at hs; cases hs
      | some s₁ =>
        rw [e] at hs
        simp only [Option.bind] at hs
        obtain ⟨t', ht, hc⟩ := ih s₁ e
        obtain ⟨u, hu⟩ := phi_sound s₁ s hs
        exact ⟨t' + (u + 1), by omega, steps_seq trans hc hu⟩
  apply not_halts_of_forall trans
  apply forall_of_unbounded trans (fun t => ∃ c, steps t c₀ = some c)
  · intro N
    obtain ⟨s, hs⟩ := h N
    obtain ⟨t', ht, hc⟩ := reach N s hs
    exact ⟨t', ht, _, hc⟩
  · intro t ht
    exact ht

end H47099
