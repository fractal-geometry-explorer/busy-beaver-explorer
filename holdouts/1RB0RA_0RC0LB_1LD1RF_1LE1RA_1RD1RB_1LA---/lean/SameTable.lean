import Rounds

/-!
# The three machines

`1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---` and `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` are the table of
`1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---` with left and right exchanged and the states renamed, started in its state
C and D.  So the theorem of `Rounds.lean` is a theorem about all three.
-/

namespace H97509
open TM

/-- the table of 1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD--- -/
def trans1 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .L, .F)
  | .B, false => some (true, .R, .C)
  | .B, true => some (true, .L, .D)
  | .C, false => some (true, .L, .B)
  | .C, true => some (true, .L, .E)
  | .D, false => some (true, .L, .E)
  | .D, true => some (false, .L, .D)
  | .E, false => some (false, .L, .A)
  | .E, true => some (false, .R, .E)
  | .F, false => some (true, .R, .D)
  | .F, true => none

/-- the table of 1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC--- -/
def trans2 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .L, .C)
  | .B, false => some (true, .L, .A)
  | .B, true => some (true, .L, .D)
  | .C, false => some (true, .L, .D)
  | .C, true => some (false, .L, .C)
  | .D, false => some (false, .L, .E)
  | .D, true => some (false, .R, .D)
  | .E, false => some (true, .R, .A)
  | .E, true => some (true, .L, .F)
  | .F, false => some (true, .R, .C)
  | .F, true => none

def flip : Dir → Dir
  | .L => .R
  | .R => .L

/-- the state of this table that plays the part of a state of machine 1, 2 -/
def ren1 : St → St
  | .A => .C | .B => .D | .C => .E | .D => .A | .E => .B | .F => .F
def ren2 : St → St
  | .A => .D | .B => .E | .C => .A | .D => .B | .E => .C | .F => .F

/-- the mirror image of a configuration, states renamed -/
def mir (φ : St → St) (c : Config) : Config := ⟨tail c.r, cons (c.r 0) c.l, φ c.st⟩

theorem cons_tail (s : Tape) : cons (s 0) (tail s) = s := by funext n; cases n <;> rfl

theorem mir_step {δ : St → Bool → Option (Bool × Dir × St)} {φ : St → St}
    (h : ∀ q b, H97509.trans (φ q) b = (δ q b).map fun x => (x.1, flip x.2.1, φ x.2.2)) (c : Config) :
    TM.step H97509.trans (mir φ c) = (TM.step δ c).map (mir φ) := by
  obtain ⟨l, r, q⟩ := c
  have h' := h q (r 0)
  simp only [TM.step, mir, cons_zero]
  rw [h']
  cases hd : δ q (r 0) with
  | none => rfl
  | some x =>
    obtain ⟨w, d, s⟩ := x
    cases d with
    | R => rfl
    | L =>
      simp only [Option.map, flip, tail_cons, cons_zero, mir]
      rw [cons_tail]

theorem mir_steps {δ : St → Bool → Option (Bool × Dir × St)} {φ : St → St}
    (h : ∀ q b, H97509.trans (φ q) b = (δ q b).map fun x => (x.1, flip x.2.1, φ x.2.2)) (n : Nat) (c : Config) :
    TM.steps H97509.trans n (mir φ c) = (TM.steps δ n c).map (mir φ) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have hs := mir_step h c
    cases hc : TM.step δ c with
    | none => simp [TM.steps, hs, hc]
    | some d =>
      rw [hc] at hs
      rw [steps_succ_of_step _ _ hs, steps_succ_of_step _ _ hc]
      exact ih d

theorem mir_halts {δ : St → Bool → Option (Bool × Dir × St)} {φ : St → St}
    (h : ∀ q b, H97509.trans (φ q) b = (δ q b).map fun x => (x.1, flip x.2.1, φ x.2.2)) (c : Config)
    (hh : Halts δ c) : Halts H97509.trans (mir φ c) := by
  obtain ⟨n, c', h1, h2⟩ := hh
  exact ⟨n, mir φ c', by rw [mir_steps h, h1]; rfl, by rw [mir_step h, h2]; rfl⟩

theorem ren1_ok : ∀ q b, H97509.trans (ren1 q) b = (trans1 q b).map fun x => (x.1, flip x.2.1, ren1 x.2.2) := by
  intro q b; cases q <;> cases b <;> rfl
theorem ren2_ok : ∀ q b, H97509.trans (ren2 q) b = (trans2 q b).map fun x => (x.1, flip x.2.1, ren2 x.2.2) := by
  intro q b; cases q <;> cases b <;> rfl

theorem mir_blank (φ : St → St) (q : St) : mir φ (blankCfg q) = blankCfg (φ q) := by
  show (⟨tail blank, cons false blank, φ q⟩ : Config) = _
  rw [cons_false_blank]; rfl

theorem halts_after {c d : Config} {n : Nat} (h : steps n c = some d) (hh : Halts H97509.trans c) :
    Halts H97509.trans d := by
  obtain ⟨k, c', h1, h2⟩ := hh
  by_cases hk : n ≤ k
  · obtain ⟨b, rfl⟩ : ∃ b, k = n + b := ⟨k - n, by omega⟩
    exact ⟨b, c', steps_split h h1, h2⟩
  · obtain ⟨b, rfl⟩ : ∃ b, n = k + (b + 1) := ⟨n - k - 1, by omega⟩
    rw [H97509.steps, steps_halt H97509.trans h1 h2 b] at h; cases h

/-- **All three machines.**  If the run from blank tape comes to a round start `s` (in the orientation of this table)
and halts, then rounds of `Next` lead from `s` to a hard round. -/
theorem halts0 {s : Nums} {n : Nat} (g : Good s) (h : steps n (blankCfg .A) = some s.cfg)
    (hh : Halts H97509.trans (blankCfg .A)) : ∃ t, Nexts s t ∧ Good t ∧ Hard t :=
  halts_hard g (halts_after h hh)

theorem halts1 {s : Nums} {n : Nat} (g : Good s) (h : steps n (blankCfg .C) = some s.cfg)
    (hh : Halts trans1 (blankCfg .A)) : ∃ t, Nexts s t ∧ Good t ∧ Hard t :=
  halts_hard g (halts_after h (mir_blank ren1 .A ▸ mir_halts ren1_ok _ hh))

theorem halts2 {s : Nums} {n : Nat} (g : Good s) (h : steps n (blankCfg .D) = some s.cfg)
    (hh : Halts trans2 (blankCfg .A)) : ∃ t, Nexts s t ∧ Good t ∧ Hard t :=
  halts_hard g (halts_after h (mir_blank ren2 .A ▸ mir_halts ren2_ok _ hh))

/-! First round starts of the three runs, read off a direct simulation (steps 40,585,669; 9,636,175; 735,198,450).
That the runs reach them: `Reach.lean`. -/

def start0 : Nums := ⟨1, 11, [4, 12, 26, 49, 287, 387], 779⟩
def start1 : Nums := ⟨1, 9, [4, 12, 26, 49, 96], 565⟩
def start2 : Nums := ⟨1, 7, [4, 6, 12, 28, 53, 309, 417, 832], 4977⟩

theorem good0 : Good start0 := ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem good1 : Good start1 := ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem good2 : Good start2 := ⟨by decide, by decide, by decide, .inl (by decide)⟩

#print axioms halts0
#print axioms halts1
#print axioms halts2
#print axioms Good.run

end H97509
