import LeftEnd

/-!
# 1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB: the counter is a chain of two-state transducers

Read the word left of the block of ones in 3-cell blocks `0 1 1` (bit 0) and `1 1 1` (bit 1). A leftward sweep
that reaches a block is a *signal*: the head steps onto the block's rightmost cell in state A, D or F. Each
block answers a signal by itself (`blk_absorb`, `blk_emit`): it either swallows it and sends the head back right
in state E, or it changes to its new bit and passes one signal on to the next block, and when the head later
comes back in state E it crosses the block unchanged (`blk_cross`). As a transducer (`blk`):

| bit | A | D | F |
|---|---|---|---|
| 0 | swallowed | passes F | becomes 1, passes A |
| 1 | passes D | passes A | becomes 0, passes F |

Read as a binary number (nearest block = lowest bit), F is a carry. `word_signal` composes the blocks over a whole
word. The ends: every other turn sends an F into the word (`turn_odd`), the turn between sends nothing
(`turn_even`), and a D or F that leaves the top of the word onto blank tape halts the machine (`top_F`,
`top_D`).

Assembled (`tick`, `era_reach`, `era_halts`): from the turnaround `W 0 1^(6n+1) C>0`, one tick is two turns,
and it adds an F to the word. So within an era the machine *is* the counter `wtr`, step for step: it does not
halt while the counter has not overflowed, and it halts as soon as a D or F overflows the top.
-/

namespace H6741

open TM

/-! ## Reachability -/

/-- `c` reaches `c'` in some number of steps (and so does not halt on the way). -/
def Reach (c c' : Config) : Prop := ∃ n, steps n c = some c'

theorem Reach.refl (c : Config) : Reach c c := ⟨0, rfl⟩

theorem Reach.trans {c c' c'' : Config} (h₁ : Reach c c') (h₂ : Reach c' c'') : Reach c c'' := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exact ⟨a + b, steps_seq H6741.trans ha hb⟩

theorem Reach.of_steps {n : Nat} {c c' : Config} (h : steps n c = some c') : Reach c c' := ⟨n, h⟩

/-- A configuration that reaches a halting configuration halts. -/
theorem halts_of_reach {c c' : Config} (h : Reach c c') (hc : step c' = none) : TM.Halts trans c := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, c', hn, hc⟩

/-! ## Signals and blocks -/

/-- A signal: the state in which a leftward sweep enters a block. -/
inductive Sig where
  | A | D | F
  deriving DecidableEq, Repr

/-- The machine state of a signal. -/
def Sig.st : Sig → St
  | .A => .A
  | .D => .D
  | .F => .F

/-- A block's cells, nearest first (as they sit left of the head): `0 1 1` for bit 0, `1 1 1` for bit 1. -/
def enc : Bool → List Bool
  | false => [true, true, false]
  | true => [true, true, true]

/-- A block's cells in reading order (as they sit right of the head). -/
def cells : Bool → List Bool
  | false => [false, true, true]
  | true => [true, true, true]

/-- The head steps left onto the first cell of `T` in state `s`, with `R` to its right. -/
def arrive (T R : Tape) (s : St) : Config := ⟨tail T, cons (T 0) R, s⟩

/-- The block transducer: new bit, and the signal passed on (if any). -/
def blk : Bool → Sig → Bool × Option Sig
  | false, .A => (false, none)
  | false, .D => (false, some .F)
  | false, .F => (true, some .A)
  | true, .A => (true, some .D)
  | true, .D => (true, some .A)
  | true, .F => (false, some .F)

/-- A swallowed signal: the head comes back out on the right in state E. -/
theorem blk_absorb (b b' : Bool) (s : Sig) (h : blk b s = (b', none)) (L R : Tape) :
    Reach (arrive (app (enc b) L) R s.st) ⟨app (enc b') L, R, .E⟩ := by
  cases b <;> cases s <;> simp [blk] at h
  subst h
  exact Reach.of_steps (n := 7) rfl

/-- A passed signal: the block takes its new value and the head steps left in the new signal's state. -/
theorem blk_emit (b b' : Bool) (s s' : Sig) (h : blk b s = (b', some s')) (L R : Tape) :
    Reach (arrive (app (enc b) L) R s.st) (arrive L (app (cells b') R) s'.st) := by
  cases b <;> cases s <;> simp [blk] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact Reach.of_steps (n := 3) rfl
  · exact Reach.of_steps (n := 7) rfl
  · exact Reach.of_steps (n := 3) rfl
  · exact Reach.of_steps (n := 3) rfl
  · exact Reach.of_steps (n := 7) rfl

/-- Coming back in state E, the head crosses a block to the right in five steps and leaves it as it is. -/
theorem blk_cross (b : Bool) (L R : Tape) :
    steps 5 ⟨L, app (cells b) R, .E⟩ = some ⟨app (enc b) L, R, .E⟩ := by
  cases b <;> rfl

/-! ## Words -/

/-- A word of blocks left of the head, nearest (lowest) bit first. -/
def wt : List Bool → Tape → Tape
  | [], L => L
  | b :: ws, L => app (enc b) (wt ws L)

/-- The same word right of the head, in reading order. -/
def wr : List Bool → Tape → Tape
  | [], R => R
  | b :: ws, R => wr ws (app (cells b) R)

/-- The word transducer: the new word, and the signal leaving its top (if any). -/
def wtr : List Bool → Sig → List Bool × Option Sig
  | [], s => ([], some s)
  | b :: ws, s =>
    match blk b s with
    | (b', none) => (b' :: ws, none)
    | (b', some s') => ((b' :: (wtr ws s').1), (wtr ws s').2)

theorem wtr_length (ws : List Bool) (s : Sig) : (wtr ws s).1.length = ws.length := by
  induction ws generalizing s with
  | nil => rfl
  | cons b ws ih =>
    simp only [wtr]
    split <;> simp [ih]

/-- Coming back in state E, the head crosses a whole word to the right. -/
theorem word_cross (ws : List Bool) (L R : Tape) : Reach ⟨L, wr ws R, .E⟩ ⟨wt ws L, R, .E⟩ := by
  induction ws generalizing R with
  | nil => exact Reach.refl _
  | cons b ws ih => exact (ih (app (cells b) R)).trans (Reach.of_steps (blk_cross b (wt ws L) R))

/-- A signal sent into a word: swallowed (head back out on the right in E) or passed out of the top. -/
theorem word_signal (ws : List Bool) (s : Sig) (L R : Tape) :
    match wtr ws s with
    | (ws', none) => Reach (arrive (wt ws L) R s.st) ⟨wt ws' L, R, .E⟩
    | (ws', some s') => Reach (arrive (wt ws L) R s.st) (arrive L (wr ws' R) s'.st) := by
  induction ws generalizing s R with
  | nil => exact Reach.refl _
  | cons b ws ih =>
    simp only [wtr]
    cases hb : blk b s with
    | mk b' o =>
      cases o with
      | none => dsimp only; exact blk_absorb b b' s hb (wt ws L) R
      | some s₁ =>
        dsimp only
        have h1 := blk_emit b b' s s₁ hb (wt ws L) R
        have h2 := ih s₁ (app (cells b') R)
        cases hw : wtr ws s₁ with
        | mk ws'' o' =>
          rw [hw] at h2
          dsimp only
          cases o' with
          | none =>
            exact h1.trans (h2.trans (Reach.of_steps (blk_cross b' (wt ws'' L) R)))
          | some s₂ => exact h1.trans h2

/-! ## The top of the word: a D or F that leaves it onto blank tape halts the machine -/

theorem top_F (R : Tape) : step (arrive blank R .F) = none := rfl

theorem top_D (R : Tape) : TM.Halts trans (arrive blank R .D) :=
  halts_of_reach (Reach.of_steps (n := 1) rfl) (c' := ⟨blank, cons false (cons false R), .F⟩) rfl

/-! ## The two turns

At a turnaround the tape is `W 0 1^N C>0` with blank tape to the right (`TA`). `N` is 1 mod 3 all era long. -/

/-- `k` ones in front of `X`. -/
def ones (k : Nat) (X : Tape) : Tape := rep k [true] X

theorem ones_add (a b : Nat) (X : Tape) : ones (a + b) X = ones a (ones b X) := rep_add a b [true] X

theorem ones_succ (k : Nat) (X : Tape) : ones (k + 1) X = cons true (ones k X) := rfl

theorem rep2_ones (k : Nat) (X : Tape) : rep k [true, true] X = ones (2 * k) X := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rep_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, ones_succ, ones_succ]; rfl

theorem rep3_ones (k : Nat) (X : Tape) : rep k [true, true, true] X = ones (3 * k) X := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rep_succ, ih, show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega, ones_succ, ones_succ, ones_succ]; rfl

/-- The turnaround: `W 0 1^N C>0`, blank to the right. -/
def TA (W : Tape) (N : Nat) : Config := ⟨ones N (cons false W), blank, .C⟩

/-- Going left, the head runs across pairs of ones in states A and D. -/
theorem run_left_A (k : Nat) (L R : Tape) :
    steps (k * 2) ⟨rep k [true, true] L, app [true] R, .A⟩ = some ⟨L, app [true] (rep k [true, true] R), .A⟩ :=
  cross_l trans (u := [true]) (w := [true, true]) (v := [true, true]) (fun _ _ => rfl) k L R

/-- Going right, the head runs across triples of ones in state C, five steps each. -/
theorem run_right_C (k : Nat) (L R : Tape) :
    steps (k * 5) ⟨L, rep k [true, true, true] R, .C⟩ = some ⟨rep k [true, true, true] L, R, .C⟩ :=
  cross_r trans (u := []) (w := [true, true, true]) (v := [true, true, true]) (fun _ _ => rfl) k L R

/-- The turn with `N = 6n + 4` does not reach the word: the block of ones grows by 3. -/
theorem turn_even (n : Nat) (W : Tape) : Reach (TA W (6 * n + 4)) (TA W (6 * n + 7)) := by
  have e1 : ones (6 * n + 4) (cons false W) = cons true (rep (3 * n + 1) [true, true] (cons true (cons false W))) := by
    rw [rep2_ones, show 6 * n + 4 = (2 * (3 * n + 1) + 1) + 1 by omega, ones_succ, ones_add]; rfl
  have s1 : steps 1 (TA W (6 * n + 4)) =
      some ⟨rep (3 * n + 1) [true, true] (cons true (cons false W)), app [true] (cons true blank), .A⟩ := by
    unfold TA; rw [e1]; rfl
  have s2 := run_left_A (3 * n + 1) (cons true (cons false W)) (cons true blank)
  have s3 : steps 6 ⟨cons true (cons false W), app [true] (rep (3 * n + 1) [true, true] (cons true blank)), .A⟩ =
      some ⟨cons true (cons false W), app [true] (rep (3 * n + 1) [true, true] (cons true blank)), .C⟩ := rfl
  have e4 : app [true] (rep (3 * n + 1) [true, true] (cons true blank)) =
      rep (2 * n + 1) [true, true, true] (cons true blank) := by
    rw [rep2_ones, rep3_ones, show 3 * (2 * n + 1) = 1 + 2 * (3 * n + 1) by omega, ones_add]; rfl
  have s4 := run_right_C (2 * n + 1) (cons true (cons false W)) (cons true blank)
  have s5 : steps 3 ⟨rep (2 * n + 1) [true, true, true] (cons true (cons false W)), cons true blank, .C⟩ =
      some ⟨cons true (cons true (cons true (rep (2 * n + 1) [true, true, true] (cons true (cons false W))))),
        blank, .C⟩ := rfl
  have e6 : cons true (cons true (cons true (rep (2 * n + 1) [true, true, true] (cons true (cons false W))))) =
      ones (6 * n + 7) (cons false W) := by
    rw [rep3_ones, show 6 * n + 7 = 3 + (3 * (2 * n + 1) + 1) by omega, ones_add, ones_add]; rfl
  rw [e4] at s2 s3
  refine (Reach.of_steps s1).trans ((Reach.of_steps s2).trans ((Reach.of_steps s3).trans
    ((Reach.of_steps s4).trans ?_)))
  unfold TA; rw [← e6]; exact Reach.of_steps s5

/-- The right side of the tape while the turn with `N = 6n + 1` is inside the word: `0 1^(6n+2)`. -/
def Mid (n : Nat) : Tape := cons false (app [true] (rep (3 * n) [true, true] (cons true blank)))

/-- The turn with `N = 6n + 1` sends an F into the word. -/
theorem turn_odd_in (n : Nat) (W : Tape) : Reach (TA W (6 * n + 1)) (arrive W (Mid n) .F) := by
  have e1 : ones (6 * n + 1) (cons false W) = cons true (rep (3 * n) [true, true] (cons false W)) := by
    rw [rep2_ones, show 6 * n + 1 = 2 * (3 * n) + 1 by omega, ones_succ]
  have s1 : steps 1 (TA W (6 * n + 1)) =
      some ⟨rep (3 * n) [true, true] (cons false W), app [true] (cons true blank), .A⟩ := by
    unfold TA; rw [e1]; rfl
  have s2 := run_left_A (3 * n) (cons false W) (cons true blank)
  have s3 : steps 2 ⟨cons false W, app [true] (rep (3 * n) [true, true] (cons true blank)), .A⟩ =
      some (arrive W (Mid n) .F) := rfl
  exact (Reach.of_steps s1).trans ((Reach.of_steps s2).trans (Reach.of_steps s3))

/-- When the head comes back out of the word in state E, the turn ends with `N = 6n + 4`. -/
theorem turn_odd_out (n : Nat) (W : Tape) : Reach ⟨W, Mid n, .E⟩ (TA W (6 * n + 4)) := by
  have s1 : steps 4 ⟨W, Mid n, .E⟩ =
      some ⟨cons true (cons false W), rep (3 * n) [true, true] (cons true blank), .C⟩ := rfl
  have e2 : rep (3 * n) [true, true] (cons true blank) = rep (2 * n) [true, true, true] (cons true blank) := by
    rw [rep2_ones, rep3_ones, show 2 * (3 * n) = 3 * (2 * n) by omega]
  rw [e2] at s1
  have s2 := run_right_C (2 * n) (cons true (cons false W)) (cons true blank)
  have s3 : steps 3 ⟨rep (2 * n) [true, true, true] (cons true (cons false W)), cons true blank, .C⟩ =
      some ⟨cons true (cons true (cons true (rep (2 * n) [true, true, true] (cons true (cons false W))))),
        blank, .C⟩ := rfl
  have e4 : cons true (cons true (cons true (rep (2 * n) [true, true, true] (cons true (cons false W))))) =
      ones (6 * n + 4) (cons false W) := by
    rw [rep3_ones, show 6 * n + 4 = 3 + (3 * (2 * n) + 1) by omega, ones_add, ones_add]; rfl
  refine (Reach.of_steps s1).trans ((Reach.of_steps s2).trans ?_)
  unfold TA; rw [← e4]; exact Reach.of_steps s3

/-! ## Ticks: two turns add an F to the counter -/

/-- The counter after `k` ticks, or `none` if a signal leaves its top on the way. -/
def iter : Nat → List Bool → Option (List Bool)
  | 0, ws => some ws
  | k + 1, ws =>
    match wtr ws .F with
    | (ws', none) => iter k ws'
    | (_, some _) => none

/-- One tick that the word swallows: the machine goes from one odd turnaround to the next. -/
theorem tick (n : Nat) (ws ws' : List Bool) (h : wtr ws .F = (ws', none)) :
    Reach (TA (wt ws blank) (6 * n + 1)) (TA (wt ws' blank) (6 * (n + 1) + 1)) := by
  have h1 := turn_odd_in n (wt ws blank)
  have h2 := word_signal ws .F blank (Mid n)
  rw [h] at h2
  have h3 := turn_odd_out n (wt ws' blank)
  have h4 := turn_even n (wt ws' blank)
  rw [show 6 * (n + 1) + 1 = 6 * n + 7 by omega]
  exact h1.trans (h2.trans (h3.trans h4))

/-- While the counter does not overflow, the machine follows it tick by tick (and does not halt). -/
theorem era_reach (k : Nat) : ∀ (n : Nat) (ws ws' : List Bool), iter k ws = some ws' →
    Reach (TA (wt ws blank) (6 * n + 1)) (TA (wt ws' blank) (6 * (n + k) + 1)) := by
  induction k with
  | zero => intro n ws ws' h; simp [iter] at h; subst h; exact Reach.refl _
  | succ k ih =>
    intro n ws ws' h
    simp only [iter] at h
    cases hw : wtr ws .F with
    | mk w₁ o =>
      rw [hw] at h
      cases o with
      | some _ => cases h
      | none =>
        have := (tick n ws w₁ hw).trans (ih (n + 1) w₁ ws' h)
        rwa [show n + 1 + k = n + (k + 1) by omega] at this

/-- When a D or an F overflows the top of the counter, the machine halts. -/
theorem era_halts (k n : Nat) (ws ws' : List Bool) (h : iter k ws = some ws')
    (hx : (wtr ws' .F).2 = some .F ∨ (wtr ws' .F).2 = some .D) : TM.Halts trans (TA (wt ws blank) (6 * n + 1)) := by
  have r1 := era_reach k n ws ws' h
  have r2 := turn_odd_in (n + k) (wt ws' blank)
  have r3 := word_signal ws' .F blank (Mid (n + k))
  cases hw : wtr ws' .F with
  | mk w₂ o =>
    rw [hw] at r3 hx
    rcases hx with hx | hx <;> simp at hx <;> subst hx <;> dsimp only at r3
    · exact halts_of_reach (r1.trans (r2.trans r3)) (top_F _)
    · obtain ⟨m, c', hm, hc⟩ := top_D (wr w₂ (Mid (n + k)))
      obtain ⟨a, ha⟩ := r1.trans (r2.trans r3)
      exact ⟨a + m, c', steps_seq trans ha hm, hc⟩

end H6741
