import Walls

/-! # One pass of 1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD as a map on wall lists

The tape at a *record* (the head in state B at the right end, on blank tape) is

    Λ w^{n_K} W_{s_K} ... w^{n_1} W_{s_1} w^{n_0} 010111 B> 0^∞,       w = 0101111,

with each wall `W_s` one of ten short words (`wlit s`, a digit `s` in 0..9) and the left end `Λ` one of
1101, 111111, 111101111 (`lamL 0/1/2`).  `record lam n0 ws` is this configuration; `ws` lists the walls nearest the
head first, each with the run on its left: `[(s_1, n_1), ..., (s_K, n_K)]`.

One pass (record to record): the head bounces at the right end (the tape grows by one cell) and runs left.  Each
wall it reaches advances `s ↦ s + 1 mod 10`; walls in states 0, 3, 5 let the head through, the others send it back
right.  `mpass` is this map on (left end, walls) when every wall reached has a long enough run on its left (and the
left end, if reached, is 1101 or 111101111); `pass_spec` proves that the machine performs it, step for step.
`mpass` returning `none` (a short run, i.e. two walls about to merge, or the left end 111111, where a new wall is
born) is where this model stops and the machine has to be followed by other means.
-/

namespace H66058

open TM

/-- w = 0101111 on the left tape (nearest first). -/
def wL : List Bool := [true, true, true, true, false, true, false]
/-- the converted word c = 0111110 on the right tape (reading order). -/
def cR : List Bool := [false, true, true, true, true, true, false]
/-- 010111, the end of the tape left of the head at a record (nearest first). -/
def t6 : List Bool := [true, true, true, false, true, false]

/-- The ten walls on the left tape (nearest first): 01011, 01111, 0101101, 11, 01, 1111, 0101, 011111, 1, 011. -/
def wlit : Nat → List Bool
  | 0 => [true, true, false, true, false]
  | 1 => [true, true, true, true, false]
  | 2 => [true, false, true, true, false, true, false]
  | 3 => [true, true]
  | 4 => [true, false]
  | 5 => [true, true, true, true]
  | 6 => [true, false, true, false]
  | 7 => [true, true, true, true, true, false]
  | 8 => [true]
  | _ => [true, true, false]

/-- A transmitting wall after the left-mover passed it, on the right tape: 01110, 011111110, 01111111110. -/
def xlit : Nat → List Bool
  | 0 => [false, true, true, true, false]
  | 3 => [false, true, true, true, true, true, true, true, false]
  | _ => [false, true, true, true, true, true, true, true, true, true, false]

/-- The left ends 1101, 111111, 111101111 (nearest first). -/
def lamL : Nat → List Bool
  | 0 => [true, false, true, true]
  | 1 => [true, true, true, true, true, true]
  | _ => [true, true, true, true, false, true, true, true, true]

def isT : Nat → Bool
  | 0 => true | 3 => true | 5 => true | _ => false
/-- blocks of the run on its left that a wall event uses -/
def need : Nat → Nat
  | 1 => 1 | 3 => 1 | 5 => 1 | 8 => 1 | 9 => 1 | _ => 0
/-- blocks of w the event puts right of the wall -/
def dout : Nat → Nat
  | 1 => 1 | 3 => 1 | 5 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | _ => 0
/-- blocks given back to the left run by a reflecting event -/
def lup : Nat → Nat
  | 2 => 1 | _ => 0
def stR : Nat → Nat
  | 1 => 32 | 2 => 18 | 4 => 18 | 6 => 18 | 7 => 30 | 8 => 30 | _ => 26
def stT : Nat → Nat
  | 0 => 5 | 3 => 9 | _ => 11
def stX : Nat → Nat
  | 0 => 22 | 3 => 30 | _ => 34
def nxt (s : Nat) : Nat := (s + 1) % 10

/-- The tape left of the walls' runs: walls nearest first, each followed (to its left) by its run. -/
def walls : List (Nat × Nat) → Tape → Tape
  | [], Y => Y
  | (s, n) :: ws, Y => app (wlit s) (rep n wL (walls ws Y))

/-- The record configuration `Λ w^{n_K} W_{s_K} ... W_{s_1} w^{n0} 010111 B> 0^∞`. -/
def record (lam n0 : Nat) (ws : List (Nat × Nat)) : Config :=
  ⟨app t6 (rep n0 wL (walls ws (app (lamL lam) blank))), blank, .B⟩

/-- The return trip of one pass from the walls `ws`: (new left end, blocks right of the first wall, new walls,
steps), or `none` outside the model. -/
def mpass (lam : Nat) : List (Nat × Nat) → Option (Nat × Nat × List (Nat × Nat) × Nat)
  | [] => if lam = 0 then some (1, 0, [], 18) else if lam = 2 then some (0, 1, [], 32) else none
  | (s, n) :: ws =>
    if isT s then
      if need s + 1 ≤ n then
        match mpass lam ws with
        | some (lam', o, ws', S) =>
          some (lam', dout s, (nxt s, n - need s - 1 + o + 1) :: ws',
            7 * (n - need s) + stT s + S + 13 * (n - need s - 1) + stX s)
        | none => none
      else none
    else if need s ≤ n then some (lam, dout s, (nxt s, n - need s + lup s) :: ws, stR s)
    else none

/-- A whole pass, record to record: (new left end, new n0, new walls, steps). -/
def pass (lam n0 : Nat) (ws : List (Nat × Nat)) : Option (Nat × Nat × List (Nat × Nat) × Nat) :=
  match mpass lam ws with
  | some (lam', o, ws', S) => some (lam', n0 + o, ws', 10 + 7 * n0 + S + 13 * n0)
  | none => none

/-! ## The events in this notation -/

theorem evT (s : Nat) (hT : isT s = true) (a : Nat) (L R : Tape) :
    steps (7 * a + stT s) ⟨app (wlit s) (rep (a + need s) wL L), cons false (app cR R), .F⟩ =
      some ⟨L, cons false (rep a cR (app (xlit s) (app cR R))), .F⟩ := by
  match s, hT with
  | 0, _ => exact wall_s0 a L R
  | 3, _ => exact wall_s3 a L R
  | 5, _ => exact wall_s5 a L R

theorem evR (s : Nat) (hs : s < 10) (hT : isT s = false) (a : Nat) (L R : Tape) :
    steps (stR s) ⟨app (wlit s) (rep (a + need s) wL L), cons false (app cR R), .F⟩ =
      some ⟨app t6 (rep (dout s) wL (app (wlit (nxt s)) (rep (a + lup s) wL L))), R, .B⟩ := by
  match s, hs, hT with
  | 1, _, _ => exact wall_s1 a L R
  | 2, _, _ => exact wall_s2 a L R
  | 4, _, _ => exact wall_s4 a L R
  | 6, _, _ => exact wall_s6 a L R
  | 7, _, _ => exact wall_s7 a L R
  | 8, _, _ => exact wall_s8 a L R
  | 9, _, _ => exact wall_s9 a L R

theorem evX (s : Nat) (hT : isT s = true) (L R : Tape) :
    steps (stX s) ⟨app t6 L, app (xlit s) (app cR R), .B⟩ =
      some ⟨app t6 (rep (dout s) wL (app (wlit (nxt s)) (rep 1 wL L))), R, .B⟩ := by
  match s, hT with
  | 0, _ => exact xcross_s0 L R
  | 3, _ => exact xcross_s3 L R
  | 5, _ => exact xcross_s5 L R

theorem rm (n : Nat) (L R : Tape) :
    steps (13 * n) ⟨app t6 L, rep n cR R, .B⟩ = some ⟨app t6 (rep n wL L), R, .B⟩ := by
  have h : steps (13 * n) ⟨app t6 L, rep n cR R, .B⟩ =
      some ⟨rep n [true, true, true, false, true, false, true] (app t6 L), R, .B⟩ := rm_cross n L R
  rw [← rep_rotate n t6 wL [true, true, true, false, true, false, true] rfl L] at h
  exact h

theorem lm (n : Nat) (L R : Tape) :
    steps (7 * n) ⟨rep n wL L, cons false R, .F⟩ = some ⟨L, cons false (rep n cR R), .F⟩ :=
  lm_cross n L R

/-- The machine performs `mpass`: the left-mover at the first wall (one converted block to its right) comes back as a
right-mover at the same place, with the walls updated. -/
theorem mpass_spec : ∀ (ws : List (Nat × Nat)) (lam lam' o : Nat) (ws' : List (Nat × Nat)) (S : Nat),
    (∀ p ∈ ws, p.1 < 10) → mpass lam ws = some (lam', o, ws', S) → ∀ R : Tape,
    steps S ⟨walls ws (app (lamL lam) blank), cons false (app cR R), .F⟩ =
      some ⟨app t6 (rep o wL (walls ws' (app (lamL lam') blank))), R, .B⟩ := by
  intro ws
  induction ws with
  | nil =>
    intro lam lam' o ws' S _ h R
    simp only [mpass] at h
    by_cases h0 : lam = 0
    · subst h0
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact lam_1101 R
    · simp only [h0, ↓reduceIte] at h
      by_cases h2 : lam = 2
      · subst h2
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact lam_111101111 R
      · simp only [h2, ↓reduceIte] at h
        cases h
  | cons p ws ih =>
    intro lam lam' o ws' S hlt h R
    obtain ⟨s, n⟩ := p
    have hs : s < 10 := hlt (s, n) (List.mem_cons_self ..)
    have hlt' : ∀ p ∈ ws, p.1 < 10 := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    simp only [mpass] at h
    cases hT : isT s
    · -- reflecting wall
      rw [hT] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hn : need s ≤ n
      · simp only [hn, ↓reduceIte] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨a, rfl⟩ : ∃ a, n = a + need s := ⟨n - need s, by omega⟩
        have e : a + need s - need s = a := by omega
        rw [e]
        exact evR s hs hT a _ R
      · simp only [hn, ↓reduceIte] at h
        cases h
    · -- transmitting wall
      rw [hT] at h
      simp only [↓reduceIte] at h
      by_cases hn : need s + 1 ≤ n
      · simp only [hn, ↓reduceIte] at h
        cases hm : mpass lam ws with
        | none => rw [hm] at h; cases h
        | some q =>
          obtain ⟨lam2, o2, ws2, S2⟩ := q
          rw [hm] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 + need s := ⟨n - need s - 1, by omega⟩
          have e1 : a + 1 + need s - need s = a + 1 := by omega
          have e2 : a + 1 - 1 = a := by omega
          rw [e1, e2]
          -- the T event
          have h1 := evT s hT (a + 1) (walls ws (app (lamL lam) blank)) R
          -- the rest of the walls
          have h2 := ih lam lam2 o2 ws2 S2 hlt' hm (rep a cR (app (xlit s) (app cR R)))
          -- back over the a converted blocks, then over the converted wall
          have h3 := rm a (rep o2 wL (walls ws2 (app (lamL lam2) blank))) (app (xlit s) (app cR R))
          have h4 := evX s hT (rep a wL (rep o2 wL (walls ws2 (app (lamL lam2) blank)))) R
          have h12 := steps_seq trans h1 h2
          have h123 := steps_seq trans h12 h3
          have h1234 := steps_seq trans h123 h4
          have e3 : rep 1 wL (rep a wL (rep o2 wL (walls ws2 (app (lamL lam2) blank)))) =
              rep (a + o2 + 1) wL (walls ws2 (app (lamL lam2) blank)) := by
            rw [← rep_add, ← rep_add]; congr 1; omega
          rw [e3] at h1234
          exact h1234
      · simp only [hn, ↓reduceIte] at h
        cases h

/-- **One pass.** If `pass lam n0 ws = some (lam', n0', ws', S)` then the record configuration reaches the next
record configuration in exactly `S` steps. -/
theorem pass_spec (lam n0 : Nat) (ws : List (Nat × Nat)) (lam' n0' : Nat) (ws' : List (Nat × Nat)) (S : Nat)
    (hlt : ∀ p ∈ ws, p.1 < 10) (h : pass lam n0 ws = some (lam', n0', ws', S)) :
    steps S (record lam n0 ws) = some (record lam' n0' ws') := by
  unfold pass at h
  split at h
  · rename_i lam2 o ws2 S2 hm
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have h0 := right_end (rep n0 wL (walls ws (app (lamL lam) blank)))
    have h1 := lm n0 (walls ws (app (lamL lam) blank)) (app cR blank)
    have e : rep n0 cR (app cR blank) = app cR (rep n0 cR blank) := by
      rw [rep_app_comm]; rfl
    rw [e] at h1
    have h2 := mpass_spec ws lam lam2 o ws2 S2 hlt hm (rep n0 cR blank)
    have h3 := rm n0 (rep o wL (walls ws2 (app (lamL lam2) blank))) blank
    have h := steps_seq trans (steps_seq trans (steps_seq trans h0 h1) h2) h3
    rw [← rep_add] at h
    unfold record
    exact h
  · cases h

end H66058

namespace H66058

open TM

/-! ## Several passes, and the tape as a list -/

/-- `k` passes in a row (none if one of them leaves the model). -/
def passN : Nat → Nat → Nat → List (Nat × Nat) → Option (Nat × Nat × List (Nat × Nat) × Nat)
  | 0, lam, n0, ws => some (lam, n0, ws, 0)
  | k + 1, lam, n0, ws =>
    if ws.all (fun p => decide (p.1 < 10)) then
      match pass lam n0 ws with
      | some (l1, m1, ws1, S1) =>
        match passN k l1 m1 ws1 with
        | some (l2, m2, ws2, S2) => some (l2, m2, ws2, S1 + S2)
        | none => none
      | none => none
    else none

theorem passN_spec : ∀ (k lam n0 : Nat) (ws : List (Nat × Nat)) (lam' n0' : Nat) (ws' : List (Nat × Nat)) (S : Nat),
    passN k lam n0 ws = some (lam', n0', ws', S) → steps S (record lam n0 ws) = some (record lam' n0' ws') := by
  intro k
  induction k with
  | zero =>
    intro lam n0 ws lam' n0' ws' S h
    simp only [passN, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  | succ k ih =>
    intro lam n0 ws lam' n0' ws' S h
    simp only [passN] at h
    by_cases hok : ws.all (fun p => decide (p.1 < 10)) = true
    · simp only [hok, ↓reduceIte] at h
      have hlt : ∀ p ∈ ws, p.1 < 10 := by
        intro p hp
        have := List.all_eq_true.mp hok p hp
        simpa using this
      cases hp : pass lam n0 ws with
      | none => rw [hp] at h; cases h
      | some q =>
        obtain ⟨l1, m1, ws1, S1⟩ := q
        rw [hp] at h
        dsimp only at h
        cases hq : passN k l1 m1 ws1 with
        | none => rw [hq] at h; cases h
        | some q2 =>
          obtain ⟨l2, m2, ws2, S2⟩ := q2
          rw [hq] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          exact steps_seq trans (pass_spec lam n0 ws l1 m1 ws1 S1 hlt hp) (ih l1 m1 ws1 l2 m2 ws2 S2 hq)
    · simp only [hok] at h
      cases h

/-- The cells of a record left of the head, as a list (nearest first). -/
def wallsList : List (Nat × Nat) → List Bool
  | [] => []
  | (s, n) :: ws => wlit s ++ (List.replicate n wL).flatten ++ wallsList ws

def recordList (lam n0 : Nat) (ws : List (Nat × Nat)) : List Bool :=
  t6 ++ (List.replicate n0 wL).flatten ++ wallsList ws ++ lamL lam

theorem rep_eq (n : Nat) (w : List Bool) (s : Tape) : rep n w s = app (List.replicate n w).flatten s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih, List.replicate_succ, List.flatten_cons, app_app]

theorem walls_eq (ws : List (Nat × Nat)) (Y : Tape) : walls ws Y = app (wallsList ws) Y := by
  induction ws with
  | nil => rfl
  | cons p ws ih =>
    obtain ⟨s, n⟩ := p
    simp only [walls, wallsList, ih, rep_eq, app_app, List.append_assoc]

theorem record_eq (lam n0 : Nat) (ws : List (Nat × Nat)) :
    record lam n0 ws = (FCfg.mk (recordList lam n0 ws) [] St.B).toCfg := by
  simp only [record, FCfg.toCfg, recordList, rep_eq, walls_eq, app_app, List.append_assoc]
  rfl

end H66058

namespace H66058

open TM

/-! ## The halting patterns

E reads a 0 only right after D wrote 1 on a 0 and moved right.  `D> 0 1 1` turns into `1 0 D> 0` in 4 steps
(D0, E1, A1, F1), so `D> 0 (11)^k 0` halts after `4k + 2` steps (bbchallenge count): these are the only halting
precursors that start in D on a 0. -/

theorem d_pair (L R : Tape) :
    steps 4 ⟨L, cons false (cons true (cons true R)), .D⟩ = some ⟨cons false (cons true L), cons false R, .D⟩ := rfl

theorem d_pairs (k : Nat) : ∀ (L R : Tape),
    steps (4 * k) ⟨L, cons false (rep k [true, true] R), .D⟩ =
      some ⟨rep k [false, true] L, cons false R, .D⟩ := by
  induction k with
  | zero => intro L R; rfl
  | succ k ih =>
    intro L R
    have h := steps_seq trans (d_pair L (rep k [true, true] R)) (ih (cons false (cons true L)) R)
    have e : rep k [false, true] (cons false (cons true L)) = rep (k + 1) [false, true] L := by
      rw [← rep_app_comm]; rfl
    rw [e] at h
    exact steps_congr trans (by omega) h

/-- `D> 0 (11)^k 0` halts: after `4k + 1` steps E reads a 0. -/
theorem halt_pattern (k : Nat) (L R : Tape) :
    Halts trans ⟨L, cons false (rep k [true, true] (cons false R)), .D⟩ := by
  refine ⟨4 * k + 1, ⟨cons true (rep k [false, true] L), cons false R, .E⟩, ?_, rfl⟩
  exact steps_seq trans (d_pairs k L (cons false R)) rfl

end H66058
