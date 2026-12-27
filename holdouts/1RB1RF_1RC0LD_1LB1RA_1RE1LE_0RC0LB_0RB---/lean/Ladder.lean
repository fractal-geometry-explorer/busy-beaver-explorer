import Stage

/-! # The ladder of 1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---, and a condition under which it never halts

`Stage.lean` describes one stage for any prefix.  Here the prefixes are lists of blocks (`pre`, the block next to the
main block first).  A `Ladder` is a sequence of prefixes `P 0 = [], P 1, P 2, ...`, each reached from the one before by its
chain of visits, and such that a prefix without its first block is again one of them.  On (rung, main block) a stage
is then the map `Ladder.next`:

    M = 0 mod 3:   i -> the rung of P i without its first block L,  M -> 4M/3 + L + 5
    M = 1 mod 3:   i -> i + 1,                                      M -> (4M + 19 + c i) / 3
    M = 2 mod 3:   i -> i + 1,                                      M -> (4M + 15 + c i) / 3

`not_halts_of_safe`: if at every stage of the orbit the main block is at least as long as the chain of visits of the
present rung needs (`Ladder.Safe`), the machine never halts from that stage.  `not_halts_blank`: the same from blank
tape, which reaches the stage of rung 1 with main block 27 after 387 steps; `not_halts_sister1`, `not_halts_sister2`:
the two other holdouts with this table.  `not_halts_two`: one and the same condition settles this machine and the
second of them.  `rung0` to `rung7` are the chains of visits of the first eight rungs, with their constants.

What is not proved, and is an open question of Collatz type: that a ladder exists (no visit of any rung halts, and
the prefixes without their first block are rungs) and that the orbit is `Safe` (a run of remainders 1 and 2 may be too
long for the main block).  Both hold as far as `py/ladder.py` has computed.

Kernel only, except `rung5` to `rung7`, `sister1_start` and `sister2_start` (`native_decide`). -/

namespace H65352

open TM TM.Sync

/-! ## Prefixes as lists of blocks -/

/-- The prefix with the blocks `P`, the block next to the main block first. -/
def pre : List Nat → Tape
  | [] => blank
  | a :: P => ones a (cons false (pre P))

theorem pre_split (P : List Nat) : pre P = ones (P.headD 0) (cons false (pre P.tail)) := by
  cases P with
  | nil => exact cons_false_blank.symm
  | cons a P => rfl

/-! ## A checker for visits -/

/-- The cells of a prefix, each block followed by its 0. -/
def cells : List Nat → List Bool
  | [] => []
  | a :: P => List.replicate a true ++ false :: cells P

/-- Drop the 0s at the end. -/
def trim (l : List Bool) : List Bool := (l.reverse.dropWhile (· == false)).reverse

theorem app_append (v w : List Bool) (X : Tape) : app (v ++ w) X = app v (app w X) := (app_app v w X).symm

theorem app_zeros (l : List Bool) (h : ∀ b ∈ l, b = false) : app l blank = blank := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [app_cons, ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), h a List.mem_cons_self, cons_false_blank]

theorem zeros_takeWhile (l : List Bool) : ∀ b ∈ l.takeWhile (· == false), b = false := by
  induction l with
  | nil => intro b hb; cases hb
  | cons a l ih =>
    cases a with
    | false =>
      intro b hb
      rw [List.takeWhile_cons, ite_eq_left (by rfl)] at hb
      rcases List.mem_cons.mp hb with h | h
      · exact h
      · exact ih b h
    | true => intro b hb; simp at hb

theorem app_trim (l : List Bool) : app (trim l) blank = app l blank := by
  have h : l = trim l ++ (l.reverse.takeWhile (· == false)).reverse := by
    have := congrArg List.reverse (List.takeWhile_append_dropWhile (p := (· == false)) (l := l.reverse))
    rw [List.reverse_append, List.reverse_reverse] at this
    exact this.symm
  have z : app (l.reverse.takeWhile (· == false)).reverse blank = blank := by
    refine app_zeros _ (fun b hb => ?_)
    exact zeros_takeWhile _ b (List.mem_reverse.mp hb)
  conv => rhs; rw [h, app_append, z]

theorem app_replicate (n : Nat) (X : Tape) : app (List.replicate n true) X = ones n X := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, app_cons, ih]; rfl

theorem app_cells (P : List Nat) : app (cells P) blank = pre P := by
  induction P with
  | nil => rfl
  | cons a P ih => rw [cells, app_append, app_replicate, app_cons, ih]; rfl

/-- `c` triples `010`. -/
def trips : Nat → List Bool
  | 0 => []
  | c + 1 => false :: true :: false :: trips c

theorem app_trips (c : Nat) (T : Tape) : app (trips c) T = rep c [false, true, false] T := by
  induction c with
  | zero => rfl
  | succ c ih => simp only [trips, app_cons, ih, rep_succ, app_nil]

/-- The visit takes `n` steps and needs `p` blank cells left of the prefix. -/
def visitB (n p : Nat) (P : List Nat) (c : Nat) (Q : List Nat) (r : Nat) : Bool :=
  match wrun trans n ⟨cells P ++ List.replicate p false, false :: trips c, .B⟩ with
  | .ok ⟨l, [], .B⟩ => trim l == trim (List.replicate r true ++ false :: cells Q)
  | _ => false

theorem visit_of {n p : Nat} {P : List Nat} {c : Nat} {Q : List Nat} {r : Nat} (h : visitB n p P c Q r = true) :
    Visit (pre P) c (pre Q) r := by
  intro T
  simp only [visitB] at h
  split at h
  · rename_i l hr
    have h1 := wrun_ok trans n hr blank T
    have hl : app l blank = ones r (cons false (pre Q)) := by
      rw [← app_trim, eq_of_beq h, app_trim, app_append, app_replicate, app_cons, app_cells]
    refine ⟨n, ?_⟩
    simp only [emb, app_append, app_cons, app_trips, app_nil] at h1
    rw [app_zeros _ (fun b hb => List.eq_of_mem_replicate hb), app_cells, hl] at h1
    exact h1
  · cases h

/-! ## The map on (rung, main block) -/

/-- A ladder of prefixes with the constants of its chains of visits. -/
structure Ladder where
  /-- the rungs -/
  P : Nat → List Nat
  /-- the rung left when the first block is removed -/
  d : Nat → Nat
  /-- a chain needs this main block -/
  K : Nat → Nat
  /-- the block that the chain leaves in front of the next rung, and what it adds and takes -/
  a : Nat → Nat
  g : Nat → Nat
  l : Nat → Nat
  up : ∀ i, Climb (pre (P i)) 2 (pre (a i :: P (i + 1))) (K i) (g i) (l i)
  down : ∀ i, (P i).tail = P (d i)

/-- One stage, on (rung, main block). -/
def Ladder.next (Λ : Ladder) : Nat × Nat → Nat × Nat
  | (i, M) =>
    if M % 3 = 0 then (Λ.d i, 4 * M / 3 + (Λ.P i).headD 0 + 5)
    else (i + 1, (4 * M + 15 + 3 * Λ.a i + (if M % 3 = 1 then Λ.g i + 4 else Λ.g i) - Λ.l i) / 3)

/-- The main block is long enough for the stage. -/
def Ladder.Safe (Λ : Ladder) : Nat × Nat → Prop
  | (i, M) => if M % 3 = 0 then 12 ≤ M else if M % 3 = 1 then Λ.K i + 5 ≤ M else Λ.K i ≤ M

/-- `n` stages. -/
def Ladder.orbit (Λ : Ladder) (s : Nat × Nat) : Nat → Nat × Nat
  | 0 => s
  | n + 1 => Λ.next (Λ.orbit s n)

/-- The stage of a pair. -/
def Ladder.cfg (Λ : Ladder) (s : Nat × Nat) (e : Bool) : Config := stage (pre (Λ.P s.1)) s.2 e

/-- **A stage follows the map** whenever the main block is long enough. -/
theorem Ladder.next_run (Λ : Ladder) (s : Nat × Nat) (e : Bool) (h : Λ.Safe s) :
    ∃ (e' : Bool) (t : Nat), 0 < t ∧ steps t (Λ.cfg s e) = some (Λ.cfg (Λ.next s) e') := by
  obtain ⟨i, M⟩ := s
  simp only [Safe] at h
  by_cases h0 : M % 3 = 0
  · rw [ite_eq_left h0] at h
    obtain ⟨e', t, ht, hr⟩ := stage_drop (pre (Λ.P i).tail) ((Λ.P i).headD 0) e h0 h
    refine ⟨e', t, ht, ?_⟩
    simp only [cfg, next, ite_eq_left h0, ← Λ.down i]
    rw [pre_split (Λ.P i)]; exact hr
  · rw [ite_eq_right h0] at h
    by_cases h1 : M % 3 = 1
    · rw [ite_eq_left h1] at h
      obtain ⟨M', e', t, ht, hm, hr⟩ := stage_run (.idle (Λ.up i)) e h1 h
      refine ⟨e', t, ht, ?_⟩
      simp only [cfg, next, ite_eq_right h0, ite_eq_left h1]
      rw [hr, show M' = (4 * M + 15 + 3 * Λ.a i + (Λ.g i + 4) - Λ.l i) / 3 by omega]
    · rw [ite_eq_right h1] at h
      obtain ⟨M', e', t, ht, hm, hr⟩ := stage_run (Λ.up i) e (show M % 3 = 2 by omega) h
      refine ⟨e', t, ht, ?_⟩
      simp only [cfg, next, ite_eq_right h0, ite_eq_right h1]
      rw [hr, show M' = (4 * M + 15 + 3 * Λ.a i + Λ.g i - Λ.l i) / 3 by omega]

/-- **If the main block is long enough at every stage of the orbit, the machine never halts.** -/
theorem not_halts_of_safe (Λ : Ladder) (s : Nat × Nat) (e : Bool) (h : ∀ n, Λ.Safe (Λ.orbit s n)) :
    ¬ TM.Halts trans (Λ.cfg s e) := by
  have H : ∀ n, ∃ t e', n ≤ t ∧ steps t (Λ.cfg s e) = some (Λ.cfg (Λ.orbit s n) e') := by
    intro n
    induction n with
    | zero => exact ⟨0, e, Nat.le_refl _, rfl⟩
    | succ n ih =>
      obtain ⟨t, e1, ht, hr⟩ := ih
      obtain ⟨e2, u, hu, hr2⟩ := Λ.next_run (Λ.orbit s n) e1 (h n)
      exact ⟨t + u, e2, by omega, steps_seq trans hr hr2⟩
  refine not_halts_of_forall trans (forall_of_unbounded trans (fun m => ∃ c', steps m (Λ.cfg s e) = some c') ?_
    (fun _ h => h))
  intro n
  obtain ⟨t, e', ht, hr⟩ := H n
  exact ⟨t, ht, _, hr⟩

/-! ## The first rungs -/

/-- One visit of the table of the first rungs: steps, blank cells used, triples, the prefix after it. -/
abbrev Row := Nat × Nat × Nat × List Nat × Nat

/-- A chain of visits from `P`, checked: the result with `K`, `g`, `l`. -/
def chain : List Nat → List Row → Option (List Nat × Nat × Nat × Nat)
  | _, [] => none
  | P, (n, p, c, Q, r) :: rows =>
    if visitB n p P c Q r then
      if r % 3 = 0 then some (Q, 12 + 3 * c + 5, 4 + 4 * r, 12 * c)
      else
        match chain Q rows with
        | none => none
        | some (Z, K, g, l) =>
          if r % 3 = 1 then some (Z, K + 5 + 3 * c + 5, g + 4 + 4 + 4 * r, l + 12 * c)
          else some (Z, K + 3 * c + 5, g + 4 + 4 * r, l + 12 * c)
    else none

theorem chain_ok : ∀ (rows : List Row) (P Z : List Nat) (K g l : Nat), chain P rows = some (Z, K, g, l) →
    Climb (pre P) 2 (pre Z) K g l := by
  intro rows
  induction rows with
  | nil => intro P Z K g l h; cases h
  | cons row rows ih =>
    obtain ⟨n, p, c, Q, r⟩ := row
    intro P Z K g l h
    simp only [chain] at h
    split at h
    · rename_i hv
      split at h
      · rename_i h0
        cases h
        have := Climb.visit (visit_of hv) (by rw [h0]; exact .done _)
        simpa using this
      · rename_i h0
        split at h
        · cases h
        · rename_i Z' K' g' l' hc
          have hC := ih _ _ _ _ _ hc
          split at h
          · rename_i h1
            cases h
            exact Climb.visit (visit_of hv) (by rw [h1]; exact .idle hC)
          · rename_i h1
            cases h
            exact Climb.visit (visit_of hv) (by rw [show r % 3 = 2 by omega]; exact hC)
    · cases h

theorem rung0 : Climb (pre []) 2 (pre [2, 1]) 20 4 12 :=
  chain_ok [(8, 1, 1, [2, 1], 0)] _ _ _ _ _
    (by decide +kernel)

theorem rung1 : Climb (pre [1]) 2 (pre [2, 39, 1]) 61 16 156 :=
  chain_ok [(60, 1, 3, [10], 2), (675, 3, 10, [2, 39, 1], 0)] _ _ _ _ _
    (by decide +kernel)

theorem rung2 : Climb (pre [39, 1]) 2 (pre [2, 73]) 58 16 144 :=
  chain_ok [(626, 0, 5, [54], 2), (1136, 0, 7, [2, 73], 0)] _ _ _ _ _
    (by decide +kernel)

theorem rung3 : Climb (pre [73]) 2 (pre [2, 138]) 83 4 264 :=
  chain_ok [(6019, 1, 22, [2, 138], 0)] _ _ _ _ _
    (by decide +kernel)

theorem rung4 : Climb (pre [138]) 2 (pre [2, 578]) 465 28 1752 :=
  chain_ok [(6753, 0, 16, [185], 2), (60124, 7, 81, [432, 1], 2), (63464, 0, 49, [2, 578], 0)] _ _ _ _ _
    (by decide +kernel)

theorem rung5 : Climb (pre [578]) 2 (pre [2, 1379, 1]) 826 16 3216 :=
  chain_ok [(113426, 1, 65, [771, 1], 2), (562524, 1, 203, [2, 1379, 1], 0)] _ _ _ _ _
    (by native_decide)

theorem rung6 : Climb (pre [1379, 1]) 2 (pre [2, 1795, 39, 1]) 470 4 1812 :=
  chain_ok [(612208, 5, 151, [2, 1795, 39, 1], 0)] _ _ _ _ _
    (by native_decide)

theorem rung7 : Climb (pre [1795, 39, 1]) 2 (pre [2, 2355, 73]) 611 4 2376 :=
  chain_ok [(1054821, 0, 198, [2, 2355, 73], 0)] _ _ _ _ _
    (by native_decide)

/-! ## From blank tape -/

/-- The run of `n` steps from blank tape in state `q` ends in this stage. -/
def startB (q : St) (n : Nat) (P : List Nat) (M : Nat) (e : Bool) : Bool :=
  match fsteps n (FCfg.blank q) with
  | some ⟨l, r, .C⟩ => trim l == trim (cells ((if e then 3 else 0) :: M :: P)) && trim r == []
  | _ => false

theorem start_of {q : St} {n : Nat} {P : List Nat} {M : Nat} {e : Bool} (h : startB q n P M e = true) :
    steps n (blankCfg q) = some (stage (pre P) M e) := by
  simp only [startB] at h
  split at h
  · rename_i l r hr
    rw [Bool.and_eq_true] at h
    refine (blank_reaches trans hr).trans ?_
    have hl : app l blank = pre ((if e then 3 else 0) :: M :: P) := by
      rw [← app_trim, eq_of_beq h.1, app_trim, app_cells]
    have hr' : app r blank = blank := by rw [← app_trim, eq_of_beq h.2]; rfl
    show some (⟨app l blank, app r blank, .C⟩ : Config) = _
    rw [hl, hr']
    cases e <;> rfl
  · cases h

theorem not_halts_back {n : Nat} {c c' : Config} (h : steps n c = some c') (hc : ¬ TM.Halts trans c') :
    ¬ TM.Halts trans c := fun hh => hc ((TM.halts_iff_of_steps' trans h).mp hh)

/-- 12021 steps from blank tape: rung 1, main block 167, last block 0. -/
theorem blank_later : steps 12021 init = some (stage (pre [1]) 167 false) := start_of (by decide +kernel)

/-- 387 steps from blank tape: rung 1, main block 27, last block 3. -/
theorem blank_start : steps 387 init = some (stage (pre [1]) 27 true) := start_of (by decide +kernel)

/-- **From blank tape.**  If the main block is long enough at every stage after rung 1, main block 27, the machine never
halts. -/
theorem not_halts_blank (Λ : Ladder) {i : Nat} (hi : Λ.P i = [1]) (h : ∀ n, Λ.Safe (Λ.orbit (i, 27) n)) :
    ¬ HaltsFromBlank :=
  not_halts_back blank_start (by have := not_halts_of_safe Λ (i, 27) true h; rwa [Ladder.cfg, hi] at this)

/-! ## The two other holdouts with this table

`1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---` is this table with other names of the states, started in our state D;
`1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---` is its mirror image, started in our state C. -/

/-- The table of 1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---. -/
def sis2 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (true, .L, .B)
  | .B, false => some (false, .R, .C) | .B, true => some (false, .L, .D)
  | .C, false => some (true, .L, .D) | .C, true => some (true, .R, .E)
  | .D, false => some (true, .R, .C) | .D, true => some (false, .L, .A)
  | .E, false => some (true, .R, .D) | .E, true => some (true, .R, .F)
  | .F, false => some (false, .R, .D) | .F, true => none

/-- The table of 1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---. -/
def sis1 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (true, .L, .C)
  | .B, false => some (true, .L, .A) | .B, true => some (false, .R, .D)
  | .C, false => some (true, .L, .B) | .C, true => some (true, .L, .F)
  | .D, false => some (true, .L, .E) | .D, true => some (true, .R, .E)
  | .E, false => some (false, .L, .A) | .E, true => some (false, .R, .B)
  | .F, false => some (false, .L, .B) | .F, true => none

/-- Our name of a state of `sis2`. -/
def nm2 : St → St
  | .A => .D | .B => .E | .C => .C | .D => .B | .E => .A | .F => .F

/-- Our name of a state of `sis1`. -/
def nm1 : St → St
  | .A => .C | .B => .B | .C => .A | .D => .D | .E => .E | .F => .F

/-- Two machines whose steps correspond under a map of the configurations halt together. -/
theorem not_halts_map {δ : St → Bool → Option (Bool × Dir × St)} (f : Config → Config)
    (hf : ∀ c, step (f c) = (TM.step δ c).map f) {c : Config} (h : ¬ TM.Halts trans (f c)) : ¬ TM.Halts δ c := by
  rintro ⟨n, d, hn, hd⟩
  refine h ⟨n, f d, ?_, by show step (f d) = none; rw [hf, hd]; rfl⟩
  clear h hd
  induction n generalizing c with
  | zero => cases hn; rfl
  | succ n ih =>
    cases hs : TM.step δ c with
    | none => simp [TM.steps, hs] at hn
    | some c1 =>
      have h1 : TM.steps δ n c1 = some d := by simpa [TM.steps, hs] using hn
      exact (steps_succ_of_step trans n (show TM.step trans (f c) = some (f c1) by
        rw [show TM.step trans (f c) = _ from hf c, hs]; rfl)).trans (ih h1)

theorem cons_head_tail' (s : Tape) : cons (s 0) (tail s) = s := funext fun n => by cases n <;> rfl

/-- The other names. -/
def ren (c : Config) : Config := ⟨c.l, c.r, nm2 c.st⟩

/-- The mirror image, with the other names: the cell under the head is the first cell of `r`. -/
def mir (c : Config) : Config := ⟨tail c.r, cons (c.r 0) c.l, nm1 c.st⟩

theorem ren_step (c : Config) : step (ren c) = (TM.step sis2 c).map ren := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases h : r 0 <;> simp [step, TM.step, ren, nm2, trans, sis2, h]

theorem mir_step (c : Config) : step (mir c) = (TM.step sis1 c).map mir := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases h : r 0 <;> simp [step, TM.step, mir, nm1, trans, sis1, h, cons_head_tail']

theorem sister2_start : steps 20026 (blankCfg .D) = some (stage (pre [1]) 167 true) := start_of (by native_decide)

theorem sister1_start : steps 718109 (blankCfg .C) = some (stage (pre []) 1034 true) := start_of (by native_decide)

/-- The same for 1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---: rung 1, main block 167. -/
theorem not_halts_sister2 (Λ : Ladder) {i : Nat} (hi : Λ.P i = [1]) (h : ∀ n, Λ.Safe (Λ.orbit (i, 167) n)) :
    ¬ TM.Halts sis2 (blankCfg .A) :=
  not_halts_map ren ren_step
    (not_halts_back sister2_start (by have := not_halts_of_safe Λ (i, 167) true h; rwa [Ladder.cfg, hi] at this))

/-- **One condition for two holdouts.**  Both runs reach rung 1 with main block 167, one with last block 0 and one with
last block 3, and the condition does not depend on the last block. -/
theorem not_halts_two (Λ : Ladder) {i : Nat} (hi : Λ.P i = [1]) (h : ∀ n, Λ.Safe (Λ.orbit (i, 167) n)) :
    ¬ HaltsFromBlank ∧ ¬ TM.Halts sis2 (blankCfg .A) :=
  ⟨not_halts_back blank_later (by have := not_halts_of_safe Λ (i, 167) false h; rwa [Ladder.cfg, hi] at this),
    not_halts_sister2 Λ hi h⟩

/-- The same for 1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---: rung 0, main block 1034. -/
theorem not_halts_sister1 (Λ : Ladder) {i : Nat} (hi : Λ.P i = []) (h : ∀ n, Λ.Safe (Λ.orbit (i, 1034) n)) :
    ¬ TM.Halts sis1 (blankCfg .A) := by
  refine not_halts_map mir mir_step ?_
  have e : mir (blankCfg .A) = blankCfg .C := by
    show (⟨tail blank, cons false blank, .C⟩ : Config) = _
    rw [cons_false_blank]; rfl
  rw [e]
  exact not_halts_back sister1_start
    (by have := not_halts_of_safe Λ (i, 1034) true h; rwa [Ladder.cfg, hi] at this)

end H65352
