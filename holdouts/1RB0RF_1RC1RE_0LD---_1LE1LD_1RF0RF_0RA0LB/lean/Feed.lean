import Rules

/-!
# Feeding the right side of 1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB

The left side is a block of ones that only grows, so the head enters the right side of the tape again and again in the
same way.  One visit is one of two tokens: `a` (enter in state A, leave in D) or `e` (enter in F, then once or twice
more, leave in D).  `DiesN n R W` says that feeding the word `W` to the right side `R` halts the machine within `n`
tokens.  A pair of cells `1 0` or `1 1` in front of `R` turns the word it gets into the word `R` gets by a running
parity (`O0`, `O1`), so a halt further right is a halt here (`H_pair`).
-/

namespace H143478

open TM

abbrev HaltsC (c : Config) : Prop := TM.Halts trans c

def Reach (c c' : Config) : Prop := ∃ n, steps n c = some c'

theorem Reach.of (n : Nat) {c c' : Config} (h : steps n c = some c') : Reach c c' := ⟨n, h⟩

theorem Reach.trans {a b c : Config} (h₁ : Reach a b) (h₂ : Reach b c) : Reach a c := by
  obtain ⟨n, h₁⟩ := h₁
  obtain ⟨m, h₂⟩ := h₂
  exact ⟨n + m, steps_seq _ h₁ h₂⟩

theorem Reach.halts {a b : Config} (h₁ : Reach a b) (h₂ : HaltsC b) : HaltsC a := by
  obtain ⟨n, h₁⟩ := h₁
  obtain ⟨m, c, h₂, h₃⟩ := h₂
  exact ⟨n + m, c, steps_seq _ h₁ h₂, h₃⟩

/-- Entered in state `q`, the right side `R` becomes `R'` and the head leaves it in state `q'`. -/
def Ret (R : Tape) (q : St) (R' : Tape) (q' : St) : Prop :=
  ∀ a L, Reach ⟨cons a L, R, q⟩ ⟨L, cons a R', q'⟩

/-- Entered in state `q`, the right side `R` halts the machine. -/
def HR (R : Tape) (q : St) : Prop := ∀ a L, HaltsC ⟨cons a L, R, q⟩

/-- One token: `true` is `a`, `false` is `e`. -/
inductive Tok : Bool → Tape → Tape → Prop
  | a {R R'} : Ret R .A R' .D → Tok true R R'
  | e1 {R R1 R'} : Ret R .F R1 .B → Ret R1 .E R' .D → Tok false R R'
  | e2 {R R1 R2 R'} : Ret R .F R1 .E → Ret R1 .F R2 .B → Ret R2 .C R' .D → Tok false R R'

/-- A token during which the machine halts. -/
inductive Die : Bool → Tape → Prop
  | a {R} : HR R .A → Die true R
  | e0 {R} : HR R .F → Die false R
  | e1 {R R1} : Ret R .F R1 .B → HR R1 .E → Die false R
  | e2 {R R1} : Ret R .F R1 .E → HR R1 .F → Die false R
  | e3 {R R1 R2} : Ret R .F R1 .E → Ret R1 .F R2 .B → HR R2 .C → Die false R

abbrev Word := Nat → Bool

/-- Feeding the word `W` to `R` halts the machine within `n` tokens. -/
def DiesN : Nat → Tape → Word → Prop
  | 0, _, _ => False
  | n + 1, R, W => Die (W 0) R ∨ ∃ R', Tok (W 0) R R' ∧ DiesN n R' (fun t => W (t + 1))

def H (R : Tape) (W : Word) : Prop := ∃ n, DiesN n R W

/-- The parity of the number of `a` among the first `t` letters. -/
def par (W : Word) : Nat → Bool
  | 0 => false
  | t + 1 => (par W t).xor (W t)

def O0 (W : Word) : Word := fun t => !(par W t)
def O1 (W : Word) : Word := fun t => par W (t + 1)

theorem par_succ' (W : Word) (t : Nat) : par W (t + 1) = (W 0).xor (par (fun t => W (t + 1)) t) := by
  induction t with
  | zero => simp [par]
  | succ t ih => rw [par, ih, par]; simp

/-! ## A pair of cells in front -/

abbrev P0 (Y : Tape) : Tape := cons true (cons false Y)
abbrev P1 (Y : Tape) : Tape := cons true (cons true Y)

/-- From inside the pair: enter `Y` in state `q`. -/
theorem Ret.go {Y Y' : Tape} {q q' : St} (h : Ret Y q Y' q') {c : Config} {a : Bool} {L : Tape} (n : Nat)
    (h₁ : steps n c = some ⟨cons a L, Y, q⟩) : Reach c ⟨L, cons a Y', q'⟩ :=
  (Reach.of n h₁).trans (h a L)

theorem HR.go {Y : Tape} {q : St} (h : HR Y q) {c : Config} {a : Bool} {L : Tape} (n : Nat)
    (h₁ : steps n c = some ⟨cons a L, Y, q⟩) : HaltsC c :=
  (Reach.of n h₁).halts (h a L)

theorem p1_F (Y : Tape) : Ret (P1 Y) .F (cons false (cons true Y)) .B := fun _ _ => .of 1 rfl
theorem p0_F (Y : Tape) : Ret (P0 Y) .F (cons false (cons false Y)) .B := fun _ _ => .of 1 rfl

/-- `1 1` passes `a` to nobody and becomes `1 0`. -/
theorem p1_a (Y : Tape) : Tok true (P1 Y) (P0 Y) := by
  refine .a fun x L => ?_
  first
    | exact .of 6 rfl
    | exact .of 4 rfl
    | exact .of 5 rfl
    | exact .of 7 rfl
    | exact .of 8 rfl
    | exact .of 9 rfl
    | exact .of 10 rfl

/-- `1 1` passes `e` on. -/
theorem p1_e {Y Y' : Tape} (h : Tok false Y Y') : Tok false (P1 Y) (P1 Y') := by
  cases h with
  | e1 h1 h2 =>
    refine .e1 (p1_F Y) fun x L => ?_
    refine (h1.go (a := true) (L := cons true (cons x L)) 4 rfl).trans ?_
    refine (h2.go (a := true) (L := cons true (cons x L)) 1 rfl).trans ?_
    exact .of 2 rfl
  | e2 h1 h2 h3 =>
    refine .e1 (p1_F Y) fun x L => ?_
    refine (h1.go (a := true) (L := cons true (cons x L)) 4 rfl).trans ?_
    refine (h2.go (a := false) (L := cons true (cons x L)) 1 rfl).trans ?_
    refine (h3.go (a := true) (L := cons true (cons x L)) 1 rfl).trans ?_
    exact .of 2 rfl

theorem p1_die {Y : Tape} (h : Die false Y) : Die false (P1 Y) := by
  refine .e1 (p1_F Y) fun x L => ?_
  cases h with
  | e0 h => exact h.go (a := true) (L := cons true (cons x L)) 4 rfl
  | e1 h1 h2 =>
    refine (h1.go (a := true) (L := cons true (cons x L)) 4 rfl).halts ?_
    exact h2.go (a := true) (L := cons true (cons x L)) 1 rfl
  | e2 h1 h2 =>
    refine (h1.go (a := true) (L := cons true (cons x L)) 4 rfl).halts ?_
    exact h2.go (a := false) (L := cons true (cons x L)) 1 rfl
  | e3 h1 h2 h3 =>
    refine (h1.go (a := true) (L := cons true (cons x L)) 4 rfl).halts ?_
    refine (h2.go (a := false) (L := cons true (cons x L)) 1 rfl).halts ?_
    exact h3.go (a := true) (L := cons true (cons x L)) 1 rfl

/-- `1 0` answers `e` by passing `a` on. -/
theorem p0_e {Y Y' : Tape} (h : Tok true Y Y') : Tok false (P0 Y) (P0 Y') := by
  cases h with
  | a h =>
    refine .e1 (p0_F Y) fun x L => ?_
    refine (h.go (a := false) (L := cons true (cons x L)) 2 rfl).trans ?_
    exact .of 6 rfl

theorem p0_e_die {Y : Tape} (h : Die true Y) : Die false (P0 Y) := by
  cases h with
  | a h => exact .e1 (p0_F Y) fun x L => h.go (a := false) (L := cons true (cons x L)) 2 rfl

/-- `1 0` answers `a` by passing `a e` on and becomes `1 1`. -/
theorem p0_a {Y Y1 Y2 : Tape} (h : Tok true Y Y1) (h' : Tok false Y1 Y2) : Tok true (P0 Y) (P1 Y2) := by
  cases h with
  | a h =>
    refine .a fun x L => ?_
    refine (h.go (a := false) (L := cons false (cons x L)) 2 rfl).trans ?_
    cases h' with
    | e1 h1 h2 =>
      refine (h1.go (a := true) (L := cons true (cons x L)) 5 rfl).trans ?_
      refine (h2.go (a := true) (L := cons true (cons x L)) 1 rfl).trans ?_
      exact .of 2 rfl
    | e2 h1 h2 h3 =>
      refine (h1.go (a := true) (L := cons true (cons x L)) 5 rfl).trans ?_
      refine (h2.go (a := false) (L := cons true (cons x L)) 1 rfl).trans ?_
      refine (h3.go (a := true) (L := cons true (cons x L)) 1 rfl).trans ?_
      exact .of 2 rfl

theorem p0_a_die {Y : Tape} (h : Die true Y) : Die true (P0 Y) := by
  cases h with
  | a h => exact .a fun x L => h.go (a := false) (L := cons false (cons x L)) 2 rfl

theorem p0_a_die' {Y Y1 : Tape} (h : Tok true Y Y1) (h' : Die false Y1) : Die true (P0 Y) := by
  cases h with
  | a h =>
    refine .a fun x L => ?_
    refine (h.go (a := false) (L := cons false (cons x L)) 2 rfl).halts ?_
    cases h' with
    | e0 h => exact h.go (a := true) (L := cons true (cons x L)) 5 rfl
    | e1 h1 h2 =>
      refine (h1.go (a := true) (L := cons true (cons x L)) 5 rfl).halts ?_
      exact h2.go (a := true) (L := cons true (cons x L)) 1 rfl
    | e2 h1 h2 =>
      refine (h1.go (a := true) (L := cons true (cons x L)) 5 rfl).halts ?_
      exact h2.go (a := false) (L := cons true (cons x L)) 1 rfl
    | e3 h1 h2 h3 =>
      refine (h1.go (a := true) (L := cons true (cons x L)) 5 rfl).halts ?_
      refine (h2.go (a := false) (L := cons true (cons x L)) 1 rfl).halts ?_
      exact h3.go (a := true) (L := cons true (cons x L)) 1 rfl

/-! ## The word passed on -/

theorem O0_a {W : Word} (h : W 0 = true) : (fun t => O0 W (t + 2)) = O1 (fun t => W (t + 1)) := by
  funext t; simp only [O0, O1]; rw [par_succ', h]; simp
theorem O0_a1 {W : Word} (h : W 0 = true) : O0 W 1 = false := by simp [O0, par, h]
theorem O0_0 (W : Word) : O0 W 0 = true := rfl
theorem O0_e {W : Word} (h : W 0 = false) : (fun t => O0 W (t + 1)) = O0 (fun t => W (t + 1)) := by
  funext t; simp only [O0]; rw [par_succ', h]; simp
theorem O1_a {W : Word} (h : W 0 = true) : O1 W = O0 (fun t => W (t + 1)) := by
  funext t; simp only [O0, O1]; rw [par_succ', h]; simp
theorem O1_0 {W : Word} (h : W 0 = false) : O1 W 0 = false := by simp [O1, par, h]
theorem O1_e {W : Word} (h : W 0 = false) : (fun t => O1 W (t + 1)) = O1 (fun t => W (t + 1)) := by
  funext t; simp only [O1]; rw [par_succ', h]; simp

theorem H.next {R R' : Tape} {W : Word} (h : Tok (W 0) R R') (h' : H R' (fun t => W (t + 1))) : H R W := by
  obtain ⟨n, h'⟩ := h'
  exact ⟨n + 1, .inr ⟨R', h, h'⟩⟩

theorem H.now {R : Tape} {W : Word} (h : Die (W 0) R) : H R W := ⟨1, .inl h⟩

theorem H_pairN (n : Nat) :
    (∀ Y W, DiesN n Y (O0 W) → H (P0 Y) W) ∧ (∀ Y W, DiesN n Y (O1 W) → H (P1 Y) W) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have A : ∀ Y W, DiesN n Y (O0 W) → H (P0 Y) W := by
      intro Y W h
      match n, ih, h with
      | n + 1, ih, h =>
        cases hw : W 0 with
        | false =>
          rcases h with h | ⟨Y', h, h'⟩
          · exact .now (hw ▸ p0_e_die h)
          · rw [O0_e hw] at h'
            exact .next (hw ▸ p0_e h) ((ih n (by omega)).1 _ _ h')
        | true =>
          rcases h with h | ⟨Y', h, h'⟩
          · exact .now (hw ▸ p0_a_die h)
          · match n, ih, h' with
            | n + 1, ih, h' =>
              rcases h' with h' | ⟨Y'', h', h''⟩
              · have h' : Die (O0 W 1) Y' := h'
                rw [O0_a1 hw] at h'
                exact .now (hw ▸ p0_a_die' h h')
              · have h' : Tok (O0 W 1) Y' Y'' := h'
                rw [O0_a1 hw] at h'
                have h'' : DiesN n Y'' (fun t => O0 W (t + 2)) := h''
                rw [O0_a hw] at h''
                exact .next (hw ▸ p0_a h h') ((ih n (by omega)).2 _ _ h'')
    refine ⟨A, ?_⟩
    intro Y W h
    cases hw : W 0 with
    | true =>
      rw [O1_a hw] at h
      exact .next (hw ▸ p1_a Y) (A _ _ h)
    | false =>
      match n, ih, h with
      | n + 1, ih, h =>
        rcases h with h | ⟨Y', h, h'⟩
        · rw [O1_0 hw] at h
          exact .now (hw ▸ p1_die h)
        · rw [O1_0 hw] at h
          rw [O1_e hw] at h'
          exact .next (hw ▸ p1_e h) ((ih n (by omega)).2 _ _ h')

theorem H_p0 {Y : Tape} {W : Word} (h : H Y (O0 W)) : H (P0 Y) W := let ⟨n, h⟩ := h; (H_pairN n).1 _ _ h
theorem H_p1 {Y : Tape} {W : Word} (h : H Y (O1 W)) : H (P1 Y) W := let ⟨n, h⟩ := h; (H_pairN n).2 _ _ h

/-! ## The left side -/

/-- After a token the head, in state D, crosses the block of ones, adds three (one of them is the cell it left the
right side by) and comes back in state F. -/
theorem left_round (k : Nat) (R : Tape) :
    Reach ⟨rep k [true] blank, cons true R, .D⟩ ⟨cons true (cons true (rep (k + 1) [true] blank)), R, .F⟩ := by
  refine (Reach.of k (d_ones k blank R)).trans ?_
  refine (Reach.of 3 (c' := ⟨cons true blank, rep (k + 2) [true] R, .F⟩) rfl).trans ?_
  exact Reach.of _ (f_ones (k + 2) blank R)

theorem feed_e (n : Nat) : ∀ (R : Tape) (k : Nat), DiesN n R (fun _ => false) →
    HaltsC ⟨rep (k + 1) [true] blank, R, .F⟩ := by
  induction n with
  | zero => intro _ _ h; exact h.elim
  | succ n ih =>
    intro R k h
    rcases h with h | ⟨R', h, h'⟩
    · cases h with
      | e0 h => exact h true (rep k [true] blank)
      | e1 h1 h2 => exact (h1 true (rep k [true] blank)).halts (h2.go (a := true) (L := rep k [true] blank) 1 rfl)
      | e2 h1 h2 => exact (h1 true (rep k [true] blank)).halts (h2.go (a := false) (L := rep k [true] blank) 1 rfl)
      | e3 h1 h2 h3 =>
        refine (h1 true (rep k [true] blank)).halts ?_
        refine (h2.go (a := false) (L := rep k [true] blank) 1 rfl).halts ?_
        exact h3.go (a := true) (L := rep k [true] blank) 1 rfl
    · have key : Reach ⟨rep (k + 1) [true] blank, R, .F⟩ ⟨rep k [true] blank, cons true R', .D⟩ := by
        cases h with
        | e1 h1 h2 => exact (h1 true (rep k [true] blank)).trans (h2.go (a := true) (L := rep k [true] blank) 1 rfl)
        | e2 h1 h2 h3 =>
          refine (h1 true (rep k [true] blank)).trans ?_
          refine (h2.go (a := false) (L := rep k [true] blank) 1 rfl).trans ?_
          exact h3.go (a := true) (L := rep k [true] blank) 1 rfl
      exact (key.trans (left_round k R')).halts (ih R' (k + 2) h')

/-- If the right side `1 0 0 0 …` halts under `e e e …`, the machine halts from blank tape. -/
theorem halts_of_H (h : H (P0 blank) (fun _ => false)) : HaltsFromBlank := by
  obtain ⟨n, h⟩ := h
  refine Reach.halts (b := ⟨rep 3 [true] blank, P0 blank, .F⟩) ⟨13, ?_⟩ (feed_e n _ 2 h)
  have := blank_reaches (δ := trans) (q := .A) (n := 13) (c := ⟨[true, true, true], [true, false], .F⟩) (by decide)
  simpa [FCfg.toCfg, P0, cons_false_blank] using this

end H143478
