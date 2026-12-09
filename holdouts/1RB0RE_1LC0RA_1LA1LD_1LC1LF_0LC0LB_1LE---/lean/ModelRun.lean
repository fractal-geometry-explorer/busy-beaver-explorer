import Map
import ModelRules

/-!
# The local run as a block model, proved to end (9 December 2026)

`localEnd` of `MapG.lean` runs the end of a phase with two ones left over cell by cell (`TM.MR.lrun`) inside a
finite window, and can `fail` (out of fuel, or out of the window).  Here the same run is computed on blocks:

* An **event** `(q, t, l, Y)` is the head in state `q` on `1^l enc Y`, with a token of `t` cells (`1 0` or `1 0 1`,
  `tokL t X`) on its left; it lasts until the head is back on the token's first cell (`Ok`).  The whole run is
  one event `(B, 2, 2, T)` and three events on the wall's `1 0` tokens.
* `ev fuel q t l Y` computes the outcome of an event with eleven block rules and three recursive rules (each one an
  inner event on the tail after the first block, then an event on what it leaves); `ev_sound`: every outcome it
  returns is right, for every tape on the left (each rule is a machine lemma of `ModelRules.lean`).
* `ev_total`: with fuel `4 * (2 + ysz T) + 4` the event `(B, 2, 2, T)` always has an outcome, and it is a halt or an
  exit in C, D, E or F of a known form (`O2`).  The proof is one induction on the fuel: the recursive rules
  decrease `4 * size + rank`, and the outcomes of each kind of event (`O1`, `O2`, `OE`) bound the size of what they
  leave, so the next event is again smaller or one of the eleven block rules.
* `localEndM`: the local run computed this way.  `localEndM_ok` is `localEnd_ok` for it, and `localEndM_ne_fail`:
  it never fails (for `k ≥ 3`).

Kernel only; nothing is evaluated.
-/

namespace H103424

open TM

/-! ## Events -/

/-- A token of `t` cells, nearest cell first: `1^(t-1) 0 1`, then `X`. -/
def tokL (t : Nat) (X : Tape) : Tape := rep (t - 1) [true] (cons false (cons true X))

/-- The outcome of an event: an exit (state, ones, blocks) or a halt. -/
inductive Res where
  | ex (q : St) (l : Nat) (Y : List Nat)
  | halt

/-- The first block and the rest (an empty tail reads as an empty block). -/
def hd : List Nat → Nat × List Nat
  | [] => (0, [])
  | u :: Y => (u, Y)

theorem enc_hd (Y : List Nat) : enc Y = cons false (rep (hd Y).1 [true] (enc (hd Y).2)) := by
  cases Y with
  | nil => exact cons_false_blank.symm
  | cons u Y => rfl

/-- From `p X` on the left and the head on `1^l enc Y` in state `q`, every `X`: the outcome `r`, with `X` left. -/
def Ok (p : Tape → Tape) (q : St) (l : Nat) (Y : List Nat) : Res → Prop
  | .ex q' l' Y' => ∀ X, Reach ⟨p X, rep l [true] (enc Y), q⟩ ⟨X, rep l' [true] (enc Y'), q'⟩
  | .halt => ∀ X, Halts trans ⟨p X, rep l [true] (enc Y), q⟩

def bindR (o : Option Res) (f : St → Nat → List Nat → Option Res) : Option Res :=
  match o with
  | some (.ex q l Y) => f q l Y
  | some .halt => some .halt
  | none => none

theorem halts_of_reach {c c' : Config} (h : Reach c c') (h' : Halts trans c') : Halts trans c := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨m, d, h1, h2⟩ := h'
  exact ⟨s + m, d, steps_seq trans hs h1, h2⟩

theorem Ok.bind {p₁ p₂ : Tape → Tape} {q : St} {l : Nat} {Y : List Nat} {o : Option Res}
    {f : St → Nat → List Nat → Option Res} (h₁ : ∀ r, o = some r → Ok p₁ q l Y r)
    (h₂ : ∀ q' l' Y' r, f q' l' Y' = some r → Ok p₂ q' l' Y' r) :
    ∀ r, bindR o f = some r → Ok (fun X => p₁ (p₂ X)) q l Y r := by
  intro r h
  cases o with
  | none => cases h
  | some r₁ =>
    have o₁ := h₁ r₁ rfl
    cases r₁ with
    | halt =>
      cases h
      intro X
      exact o₁ (p₂ X)
    | ex q₁ l₁ Y₁ =>
      have o₂ := h₂ q₁ l₁ Y₁ r h
      cases r with
      | halt => intro X; exact halts_of_reach (o₁ (p₂ X)) (o₂ X)
      | ex q' l' Y' => intro X; exact reach_trans (o₁ (p₂ X)) (o₂ X)

theorem Ok.pre {p p' : Tape → Tape} {q q' : St} {l l' : Nat} {Y Y' : List Nat} {r : Res}
    (G : ∀ X, Reach ⟨p X, rep l [true] (enc Y), q⟩ ⟨p' X, rep l' [true] (enc Y'), q'⟩) (h : Ok p' q' l' Y' r) :
    Ok p q l Y r := by
  cases r with
  | halt => intro X; exact halts_of_reach (G X) (h X)
  | ex q'' l'' Y'' => intro X; exact reach_trans (G X) (h X)

/-! ## The model -/

/-- One cell left of a finished event: the head on the cell before the token. -/
def glue : St → Nat → List Nat → Option Res
  | .C, l + 1, Y => some (.ex .D (l + 2) Y)
  | .D, l + 1, Y => some (.ex .F (l + 2) Y)
  | .E, l + 1, Y => some (.ex .B 1 (l :: Y))
  | .A, l + 2, Y => some (.ex .C 2 (l :: Y))
  | .A, 1, Y => some (.ex .A 2 Y)
  | .F, _ + 1, _ => some .halt
  | _, _, _ => none

/-- The outcome of the event `(q, t, l, Y)`, with `fuel` levels of recursion; `none` if not decided. -/
def ev : Nat → St → Nat → Nat → List Nat → Option Res
  | 0, _, _, _, _ => none
  | n + 1, q, t, l, Y =>
    match q, t, l with
    | .F, 1, _ + 1 => some .halt
    | .F, 2, _ + 1 => some .halt
    | .D, 2, _ + 1 => some .halt
    | .C, 1, l + 1 => some (.ex .C (l + 3) Y)
    | .C, 2, l + 1 => some (.ex .E (l + 4) Y)
    | .D, 1, l + 1 => some (.ex .E (l + 3) Y)
    | .E, 1, l + 1 => some (.ex .C 2 (l :: Y))
    | .E, 2, l + 7 => some (.ex .D 3 (1 :: 1 :: 1 :: l :: Y))
    | .E, 2, 5 => bindR (ev n .B 2 1 Y) fun q l Y => bindR (ev n q 1 l Y) fun q l Y => bindR (glue q l Y) glue
    | .A, 1, l + 2 => some (.ex .A 3 (l :: Y))
    | .A, 2, 1 => some (.ex .A 3 (0 :: Y))
    | .A, 2, l + 2 => some (.ex .C 4 (l :: Y))
    | .B, 1, l + 6 => some (.ex .D 3 (1 :: 1 :: l :: Y))
    | .B, 2, l + 3 => some (.ex .A 3 (1 :: l :: Y))
    | .B, 2, 0 => some (.ex .C ((hd Y).1 + 4) (hd Y).2)
    | .B, 2, 1 => bindR (ev n .B 2 (hd Y).1 (hd Y).2) fun q l Y => ev n q 1 l Y
    | .B, 2, 2 => bindR (ev n .B 2 (hd Y).1 (hd Y).2) fun q l Y => ev n q 2 l Y
    | _, _, _ => none

/-! ## Soundness -/

/-- The tape after the first block, as the rules write it. -/
abbrev rest (Y : List Nat) : Tape := rep (hd Y).1 [true] (enc (hd Y).2)

theorem ok_gC (l : Nat) (Y : List Nat) : Ok (cons true) .C (l + 1) Y (.ex .D (l + 2) Y) := fun X => ⟨_, gC X _⟩
theorem ok_gD (l : Nat) (Y : List Nat) : Ok (cons true) .D (l + 1) Y (.ex .F (l + 2) Y) := fun X => ⟨_, gD X _⟩
theorem ok_gE (l : Nat) (Y : List Nat) : Ok (cons true) .E (l + 1) Y (.ex .B 1 (l :: Y)) := by
  intro X; have g := gE l X (rest Y); rw [← enc_hd] at g; exact ⟨_, g⟩
theorem ok_gA2 (l : Nat) (Y : List Nat) : Ok (cons true) .A (l + 2) Y (.ex .C 2 (l :: Y)) := by
  intro X; have g := gA2 l X (rest Y); rw [← enc_hd] at g; exact ⟨_, g⟩
theorem ok_gA1 (Y : List Nat) : Ok (cons true) .A 1 Y (.ex .A 2 Y) := by
  intro X; have g := gA1 X (rest Y); rw [← enc_hd] at g; exact ⟨_, g⟩
theorem ok_gF (l : Nat) (Y : List Nat) : Ok (cons true) .F (l + 1) Y .halt := fun _ => ⟨0, _, rfl, rfl⟩

theorem glue_ok : ∀ q l Y r, glue q l Y = some r → Ok (cons true) q l Y r := by
  intro q l Y r h
  unfold glue at h
  split at h <;> cases h
  · exact ok_gC _ _
  · exact ok_gD _ _
  · exact ok_gE _ _
  · exact ok_gA2 _ _
  · exact ok_gA1 _
  · exact ok_gF _ _

/-! The block rules as outcomes of events. -/

theorem ok_F1 (l : Nat) (Y : List Nat) : Ok (tokL 1) .F (l + 1) Y .halt := fun _ => ⟨0, _, rfl, rfl⟩
theorem ok_F2 (l : Nat) (Y : List Nat) : Ok (tokL 2) .F (l + 1) Y .halt := fun _ => ⟨0, _, rfl, rfl⟩
theorem ok_D2 (l : Nat) (Y : List Nat) : Ok (tokL 2) .D (l + 1) Y .halt := fun _ => ⟨1, _, rfl, rfl⟩
theorem ok_C1 (l : Nat) (Y : List Nat) : Ok (tokL 1) .C (l + 1) Y (.ex .C (l + 3) Y) := by
  intro X; have g := evC1 l X (rest Y); rw [← enc_hd] at g; exact ⟨_, g⟩
theorem ok_C2 (l : Nat) (Y : List Nat) : Ok (tokL 2) .C (l + 1) Y (.ex .E (l + 4) Y) := by
  intro X; have g := evC2 l X (rest Y); rw [← enc_hd] at g; exact ⟨_, g⟩
theorem ok_D1 (l : Nat) (Y : List Nat) : Ok (tokL 1) .D (l + 1) Y (.ex .E (l + 3) Y) := by
  intro X; have g := evD1 l X (rest Y); rw [← enc_hd] at g; exact ⟨_, g⟩
theorem ok_E1 (l : Nat) (Y : List Nat) : Ok (tokL 1) .E (l + 1) Y (.ex .C 2 (l :: Y)) := by
  intro X; have g := evE1 l X (rest Y); rw [← enc_hd] at g; exact ⟨_, g⟩
theorem ok_E2 (l : Nat) (Y : List Nat) : Ok (tokL 2) .E (l + 7) Y (.ex .D 3 (1 :: 1 :: 1 :: l :: Y)) := by
  intro X; have g := evE2 l X (rest Y); rw [← enc_hd] at g; exact ⟨_, g⟩
theorem ok_A1 (l : Nat) (Y : List Nat) : Ok (tokL 1) .A (l + 2) Y (.ex .A 3 (l :: Y)) := by
  intro X; have g := evA1 l X (rest Y); rw [← enc_hd] at g; exact ⟨_, g⟩
theorem ok_A2one (Y : List Nat) : Ok (tokL 2) .A 1 Y (.ex .A 3 (0 :: Y)) := by
  intro X; have g := evA2one X (rest Y); rw [← enc_hd] at g; exact ⟨_, g⟩
theorem ok_A2 (l : Nat) (Y : List Nat) : Ok (tokL 2) .A (l + 2) Y (.ex .C 4 (l :: Y)) := by
  intro X; have g := evA2 l X (rest Y); rw [← enc_hd] at g; exact ⟨_, g⟩
theorem ok_B1 (l : Nat) (Y : List Nat) : Ok (tokL 1) .B (l + 6) Y (.ex .D 3 (1 :: 1 :: l :: Y)) := by
  intro X; have g := evB1 l X (rest Y); rw [← enc_hd] at g; exact ⟨_, g⟩
theorem ok_B2 (l : Nat) (Y : List Nat) : Ok (tokL 2) .B (l + 3) Y (.ex .A 3 (1 :: l :: Y)) := by
  intro X; have g := evB2 l X (rest Y); rw [← enc_hd] at g; exact ⟨_, g⟩
theorem ok_B20 (Y : List Nat) : Ok (tokL 2) .B 0 Y (.ex .C ((hd Y).1 + 4) (hd Y).2) := by
  intro X; have g := evB20 X (rest Y); rw [← enc_hd] at g; exact ⟨_, g⟩

/-! The first steps of the recursive rules, to the start of the inner event. -/

theorem pre_B21 (Y : List Nat) (X : Tape) :
    Reach ⟨tokL 2 X, rep 1 [true] (enc Y), .B⟩ ⟨tokL 2 (tokL 1 X), rep (hd Y).1 [true] (enc (hd Y).2), .B⟩ := by
  have g := glueB21 X (rest Y); rw [← enc_hd] at g; exact ⟨_, g⟩
theorem pre_B22 (Y : List Nat) (X : Tape) :
    Reach ⟨tokL 2 X, rep 2 [true] (enc Y), .B⟩ ⟨tokL 2 (tokL 2 X), rep (hd Y).1 [true] (enc (hd Y).2), .B⟩ := by
  have g := glueB22 X (rest Y); rw [← enc_hd] at g; exact ⟨_, g⟩
theorem pre_E25 (Y : List Nat) (X : Tape) :
    Reach ⟨tokL 2 X, rep 5 [true] (enc Y), .E⟩ ⟨tokL 2 (tokL 1 (cons true (cons true X))), rep 1 [true] (enc Y), .B⟩ := by
  have g := glueE25 X (rest Y); rw [← enc_hd] at g; exact ⟨_, g⟩

theorem ev_sound : ∀ n q t l Y r, ev n q t l Y = some r → Ok (tokL t) q l Y r := by
  intro n
  induction n with
  | zero => intro q t l Y r h; cases h
  | succ n ih =>
    intro q t l Y r h
    unfold ev at h
    split at h
    · cases h; exact ok_F1 _ _
    · cases h; exact ok_F2 _ _
    · cases h; exact ok_D2 _ _
    · cases h; exact ok_C1 _ _
    · cases h; exact ok_C2 _ _
    · cases h; exact ok_D1 _ _
    · cases h; exact ok_E1 _ _
    · cases h; exact ok_E2 _ _
    · exact Ok.pre (p' := fun X => tokL 2 (tokL 1 (cons true (cons true X)))) (pre_E25 Y)
        (Ok.bind (p₁ := tokL 2) (p₂ := fun X => tokL 1 (cons true (cons true X))) (ih _ _ _ _)
          (fun q l Y => Ok.bind (p₁ := tokL 1) (p₂ := fun X => cons true (cons true X)) (ih q 1 l Y)
            (fun q l Y => Ok.bind (p₁ := cons true) (p₂ := cons true) (glue_ok q l Y) glue_ok)) r h)
    · cases h; exact ok_A1 _ _
    · cases h; exact ok_A2one _
    · cases h; exact ok_A2 _ _
    · cases h; exact ok_B1 _ _
    · cases h; exact ok_B2 _ _
    · cases h; exact ok_B20 _
    · exact Ok.pre (p' := fun X => tokL 2 (tokL 1 X)) (pre_B21 Y)
        (Ok.bind (p₁ := tokL 2) (p₂ := tokL 1) (ih _ _ _ _) (fun q l Y => ih q 1 l Y) r h)
    · exact Ok.pre (p' := fun X => tokL 2 (tokL 2 X)) (pre_B22 Y)
        (Ok.bind (p₁ := tokL 2) (p₂ := tokL 2) (ih _ _ _ _) (fun q l Y => ih q 2 l Y) r h)
    · cases h

/-! ## Termination -/

/-- The size of a tail: its cells up to the last block. -/
def ysz : List Nat → Nat
  | [] => 0
  | u :: Y => u + 1 + ysz Y

theorem ysz_hd (Y : List Nat) : (hd Y).1 + ysz (hd Y).2 ≤ ysz Y := by
  cases Y with
  | nil => exact Nat.le_refl 0
  | cons u Y => show u + ysz Y ≤ u + 1 + ysz Y; omega

/-- Outcomes of the events `(B, 2, l)` for `l ≠ 2` on a tail of size `s` (with the ones): halt, or an exit in
A with 3 ones, in C with 2 or at least 4 ones, or in E with 5 ones, of size at most `s` plus 3 or 5. -/
def O1 (s : Nat) : Res → Prop
  | .halt => True
  | .ex q l Y => (q = .A ∧ l = 3 ∧ l + ysz Y ≤ s + 3) ∨ (q = .C ∧ (l = 2 ∨ 4 ≤ l) ∧ l + ysz Y ≤ s + 5) ∨
      (q = .E ∧ l = 5 ∧ l + ysz Y ≤ s + 5)

/-- `O1` without the exits in E. -/
def O1' (s : Nat) : Res → Prop
  | .halt => True
  | .ex q l Y => (q = .A ∧ l = 3 ∧ l + ysz Y ≤ s + 3) ∨ (q = .C ∧ (l = 2 ∨ 4 ≤ l) ∧ l + ysz Y ≤ s + 5)

/-- Outcomes of the event `(B, 2, 2)`: halt, or an exit in C (2 or at least 4 ones), D (3 ones), E (5 or at least
7 ones) or F. -/
def O2 (s : Nat) : Res → Prop
  | .halt => True
  | .ex q l Y => (q = .C ∧ (l = 2 ∨ 4 ≤ l) ∧ l + ysz Y ≤ s + 5) ∨ (q = .D ∧ l = 3 ∧ l + ysz Y ≤ s + 5) ∨
      (q = .E ∧ (l = 5 ∨ 7 ≤ l) ∧ l + ysz Y ≤ s + 5) ∨ (q = .F ∧ 1 ≤ l ∧ l + ysz Y ≤ s + 7)

/-- Outcomes of the event `(E, 2, 5)`: halt, or an exit in D (3 ones) or F. -/
def OE (s : Nat) : Res → Prop
  | .halt => True
  | .ex q l Y => (q = .D ∧ l = 3 ∧ l + ysz Y ≤ s + 3) ∨ (q = .F ∧ 1 ≤ l ∧ l + ysz Y ≤ s + 5)

theorem bindR_assoc (o : Option Res) (f g : St → Nat → List Nat → Option Res) :
    bindR (bindR o f) g = bindR o (fun q l Y => bindR (f q l Y) g) := by
  rcases o with _ | _ | _ <;> rfl

macro "fin_out" : tactic =>
  `(tactic| (simp only [O1, O1', O2, OE, ysz, hd, reduceCtorEq, true_and, false_and, false_or, or_false, and_true, true_or, or_true, true_and] <;> omega))

theorem pos_of (l : Nat) (h : 1 ≤ l) : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩

/-- An event on a wall token after an outcome of `(B, 2, l)`. -/
theorem c1 (n s : Nat) (r : Res) (h : O1 s r ∨ O2 s r) :
    ∃ r', bindR (some r) (fun q l Y => ev (n + 1) q 1 l Y) = some r' ∧ O1 (s + 2) r' := by
  cases r with
  | halt => exact ⟨_, rfl, trivial⟩
  | ex q l Y =>
    simp only [O1, O2] at h
    rcases h with (⟨rfl, rfl, hs⟩ | ⟨rfl, hl, hs⟩ | ⟨rfl, rfl, hs⟩) |
      (⟨rfl, hl, hs⟩ | ⟨rfl, rfl, hs⟩ | ⟨rfl, hl, hs⟩ | ⟨rfl, hl, hs⟩)
    · exact ⟨_, rfl, by fin_out⟩
    · obtain ⟨l, rfl⟩ := pos_of l (by omega); exact ⟨_, rfl, by fin_out⟩
    · exact ⟨_, rfl, by fin_out⟩
    · obtain ⟨l, rfl⟩ := pos_of l (by omega); exact ⟨_, rfl, by fin_out⟩
    · exact ⟨_, rfl, by fin_out⟩
    · obtain ⟨l, rfl⟩ := pos_of l (by omega); exact ⟨_, rfl, by fin_out⟩
    · obtain ⟨l, rfl⟩ := pos_of l (by omega); exact ⟨_, rfl, trivial⟩

/-- The same after an outcome in `O1`: no exit in E. -/
theorem c1' (n s : Nat) (r : Res) (h : O1 s r) :
    ∃ r', bindR (some r) (fun q l Y => ev (n + 1) q 1 l Y) = some r' ∧ O1' (s + 2) r' := by
  cases r with
  | halt => exact ⟨_, rfl, trivial⟩
  | ex q l Y =>
    simp only [O1] at h
    rcases h with ⟨rfl, rfl, hs⟩ | ⟨rfl, hl, hs⟩ | ⟨rfl, rfl, hs⟩
    · exact ⟨_, rfl, by fin_out⟩
    · obtain ⟨l, rfl⟩ := pos_of l (by omega); exact ⟨_, rfl, by fin_out⟩
    · exact ⟨_, rfl, by fin_out⟩

/-- The event on the outer token of `(B, 2, 2)` after the inner event. -/
theorem c2 (n s : Nat) (r : Res) (h : O1 s r ∨ O2 s r)
    (hE : ∀ Y, ysz Y ≤ s → ∃ r, ev (n + 1) .E 2 5 Y = some r ∧ OE (5 + ysz Y) r) :
    ∃ r', bindR (some r) (fun q l Y => ev (n + 1) q 2 l Y) = some r' ∧ O2 (s + 3) r' := by
  cases r with
  | halt => exact ⟨_, rfl, trivial⟩
  | ex q l Y =>
    simp only [O1, O2] at h
    rcases h with (⟨rfl, rfl, hs⟩ | ⟨rfl, hl, hs⟩ | ⟨rfl, rfl, hs⟩) |
      (⟨rfl, hl, hs⟩ | ⟨rfl, rfl, hs⟩ | ⟨rfl, hl, hs⟩ | ⟨rfl, hl, hs⟩)
    · exact ⟨_, rfl, by fin_out⟩
    · obtain ⟨l, rfl⟩ := pos_of l (by omega); exact ⟨_, rfl, by fin_out⟩
    · obtain ⟨r, hr, ho⟩ := hE Y (by omega)
      refine ⟨r, hr, ?_⟩
      cases r with
      | halt => trivial
      | ex q l Y' => simp only [OE] at ho; rcases ho with ⟨rfl, rfl, hs'⟩ | ⟨rfl, hl', hs'⟩ <;> fin_out
    · obtain ⟨l, rfl⟩ := pos_of l (by omega); exact ⟨_, rfl, by fin_out⟩
    · exact ⟨_, rfl, trivial⟩
    · rcases hl with rfl | hl
      · obtain ⟨r, hr, ho⟩ := hE Y (by omega)
        refine ⟨r, hr, ?_⟩
        cases r with
        | halt => trivial
        | ex q l Y' => simp only [OE] at ho; rcases ho with ⟨rfl, rfl, hs'⟩ | ⟨rfl, hl', hs'⟩ <;> fin_out
      · obtain ⟨l, rfl⟩ : ∃ l', l = l' + 7 := ⟨l - 7, by omega⟩; exact ⟨_, rfl, by fin_out⟩
    · obtain ⟨l, rfl⟩ := pos_of l (by omega); exact ⟨_, rfl, trivial⟩

/-- The two cells after the wall-token event inside `(E, 2, 5)`. -/
theorem gg (s : Nat) (r : Res) (h : O1' s r) :
    ∃ r', bindR (some r) (fun q l Y => bindR (glue q l Y) glue) = some r' ∧ OE (s + 2) r' := by
  cases r with
  | halt => exact ⟨_, rfl, trivial⟩
  | ex q l Y =>
    simp only [O1'] at h
    rcases h with ⟨rfl, rfl, hs⟩ | ⟨rfl, hl, hs⟩
    · exact ⟨_, rfl, by fin_out⟩
    · obtain ⟨l, rfl⟩ := pos_of l (by omega); exact ⟨_, rfl, by fin_out⟩

/-- **Every event of the local run ends**: with fuel `4 * size + rank` the events `(B, 2, 1)`, `(B, 2, 2)` and
`(E, 2, 5)` have an outcome, in `O1`, `O2` and `OE`. -/
theorem ev_total : ∀ n,
    (∀ Y, 4 * (1 + ysz Y) + 2 ≤ n → ∃ r, ev n .B 2 1 Y = some r ∧ O1 (1 + ysz Y) r) ∧
    (∀ Y, 4 * (2 + ysz Y) + 4 ≤ n → ∃ r, ev n .B 2 2 Y = some r ∧ O2 (2 + ysz Y) r) ∧
    (∀ Y, 4 * (1 + ysz Y) + 3 ≤ n → ∃ r, ev n .E 2 5 Y = some r ∧ OE (5 + ysz Y) r) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨ih1, ih2, ihE⟩ := ih
    -- the inner event (B, 2, u) on the rest of the tail
    have inner : ∀ u Y', 4 * (u + ysz Y') + 4 ≤ n → 1 ≤ n →
        ∃ r, ev n .B 2 u Y' = some r ∧ (O1 (u + ysz Y') r ∨ O2 (u + ysz Y') r) := by
      intro u Y' h h1
      obtain ⟨n', rfl⟩ := pos_of n h1
      match u with
      | 0 =>
        refine ⟨_, rfl, Or.inl ?_⟩
        have := ysz_hd Y'
        simp only [O1, reduceCtorEq, false_and, false_or, true_and]
        omega
      | 1 =>
        obtain ⟨r, hr, ho⟩ := ih1 Y' (by omega)
        exact ⟨r, hr, Or.inl ho⟩
      | 2 =>
        obtain ⟨r, hr, ho⟩ := ih2 Y' (by omega)
        exact ⟨r, hr, Or.inr ho⟩
      | u + 3 =>
        refine ⟨_, rfl, Or.inl ?_⟩
        fin_out
    refine ⟨fun Y h => ?_, fun Y h => ?_, fun Y h => ?_⟩
    · -- (B, 2, 1)
      obtain ⟨n', rfl⟩ := pos_of n (by omega)
      cases Y with
      | nil => exact ⟨_, rfl, by fin_out⟩
      | cons u Y' =>
        obtain ⟨r₁, h₁, o₁⟩ := inner u Y' (by simp only [ysz] at h; omega) (by omega)
        obtain ⟨r, hr, o⟩ := c1 n' _ r₁ o₁
        refine ⟨r, ?_, ?_⟩
        · show bindR (ev (n' + 1) .B 2 u Y') (fun q l Y => ev (n' + 1) q 1 l Y) = some r
          rw [h₁]; exact hr
        · have e : 1 + ysz (u :: Y') = u + ysz Y' + 2 := by simp only [ysz]; omega
          rw [e]; exact o
    · -- (B, 2, 2)
      obtain ⟨n', rfl⟩ := pos_of n (by omega)
      cases Y with
      | nil => exact ⟨_, rfl, by fin_out⟩
      | cons u Y' =>
        obtain ⟨r₁, h₁, o₁⟩ := inner u Y' (by simp only [ysz] at h; omega) (by omega)
        obtain ⟨r, hr, o⟩ := c2 n' _ r₁ o₁ (fun Y₁ h₁ => ihE Y₁ (by simp only [ysz] at h; omega))
        refine ⟨r, ?_, ?_⟩
        · show bindR (ev (n' + 1) .B 2 u Y') (fun q l Y => ev (n' + 1) q 2 l Y) = some r
          rw [h₁]; exact hr
        · have e : 2 + ysz (u :: Y') = u + ysz Y' + 3 := by simp only [ysz]; omega
          rw [e]; exact o
    · -- (E, 2, 5)
      obtain ⟨n', rfl⟩ := pos_of n (by omega)
      obtain ⟨r₁, h₁, o₁⟩ := ih1 Y (by omega)
      obtain ⟨r₂, h₂, o₂⟩ := c1' n' _ r₁ o₁
      obtain ⟨r, hr, o⟩ := gg _ r₂ o₂
      refine ⟨r, ?_, ?_⟩
      · show bindR (ev (n' + 1) .B 2 1 Y)
          (fun q l Y => bindR (ev (n' + 1) q 1 l Y) fun q l Y => bindR (glue q l Y) glue) = some r
        rw [h₁, ← bindR_assoc, ← h₁, h₁, h₂]; exact hr
      · have e : 5 + ysz Y = 1 + ysz Y + 2 + 2 := by omega
        rw [e]; exact o

/-! ## The wall events -/

/-- An event on a wall token `1 0` after the outcome `o`. -/
def wall1 (o : Option Res) : Option Res := bindR o fun q l Y => ev 1 q 1 l Y

/-- Fuel for the first event of the local run on the tail `T`. -/
def FUELM (T : List Nat) : Nat := 4 * (2 + ysz T) + 4

theorem wall_ok {T : List Nat} : ∀ r, wall1 (wall1 (wall1 (ev (FUELM T) .B 2 2 T))) = some r →
    Ok (fun X => tokL 2 (tokL 1 (tokL 1 (tokL 1 X)))) .B 2 T r :=
  Ok.bind (p₂ := tokL 1) (Ok.bind (p₂ := tokL 1) (Ok.bind (p₂ := tokL 1) (ev_sound _ .B 2 2 T)
    (fun q l Y => ev_sound 1 q 1 l Y)) (fun q l Y => ev_sound 1 q 1 l Y)) (fun q l Y => ev_sound 1 q 1 l Y)

/-- After an outcome in `O2`, the three wall events end in C or halt. -/
theorem wall3 (s : Nat) (r : Res) (h : O2 s r) :
    wall1 (wall1 (wall1 (some r))) = some .halt ∨ ∃ l Y, wall1 (wall1 (wall1 (some r))) = some (.ex .C (l + 1) Y) := by
  cases r with
  | halt => exact Or.inl rfl
  | ex q l Y =>
    simp only [O2] at h
    rcases h with ⟨rfl, hl, hs⟩ | ⟨rfl, rfl, hs⟩ | ⟨rfl, hl, hs⟩ | ⟨rfl, hl, hs⟩
    · obtain ⟨l, rfl⟩ := pos_of l (by omega); exact Or.inr ⟨_, _, rfl⟩
    · exact Or.inr ⟨_, _, rfl⟩
    · obtain ⟨l, rfl⟩ := pos_of l (by omega); exact Or.inr ⟨_, _, rfl⟩
    · obtain ⟨l, rfl⟩ := pos_of l (by omega); exact Or.inl rfl

end H103424
