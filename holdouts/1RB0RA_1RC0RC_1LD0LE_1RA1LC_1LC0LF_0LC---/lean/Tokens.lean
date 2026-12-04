import Machine

/-! The token transducer of the round map (`py/roundmap.py`): one call into one token, for every rule the run
uses.  A token is a short word of cells read from the head outwards (V = 1100, K = 00, Q = 10 and the forms
they take during a round); the left side `L` and the caller's side `r` are arbitrary.  A *C-call* enters the
left side in state C and comes back in state A or B; a *D-unit* enters in state D with a 1 as the caller's
cell, may bounce off that cell (C on 1 goes on as E, C on 0 as D), and comes back in state A with the cell 1
again.  `Side cs L L'` says that the left side answers the calls `cs` in order and becomes `L'`.  Written by
`py/gen_tokens.py`; every piece of a rule is checked by `rfl`. -/

namespace H130046

open TM

/-- A C-call into the left side `l`, answered in state `t`; the left side becomes `l'`. -/
def CallC (t : St) (l l' : Tape) : Prop :=
  ∀ r : Tape, ∃ k, steps k ⟨TM.tail l, cons (l 0) r, .C⟩ = some ⟨l', r, t⟩

/-- A D-unit into the left side `l` (the caller's cell is 1 and turns the head back when it comes in state C). -/
def CallD (l l' : Tape) : Prop :=
  ∀ r : Tape, ∃ k, steps k ⟨TM.tail l, cons (l 0) (cons true r), .D⟩ = some ⟨l', cons true r, .A⟩

/-- The kinds of call: a C-call answered A, a C-call answered B, a D-unit. -/
inductive Call where
  | ca | cb | d
  deriving DecidableEq, Repr

/-- What a call means. -/
def Call.holds : Call → Tape → Tape → Prop
  | .ca, l, l' => CallC .A l l'
  | .cb, l, l' => CallC .B l l'
  | .d, l, l' => CallD l l'

/-- The left side answers the calls in order. -/
def Side : List Call → Tape → Tape → Prop
  | [], l, l' => l' = l
  | c :: cs, l, l'' => ∃ l', c.holds l l' ∧ Side cs l' l''

theorem Side.append {cs ds : List Call} {l l' l'' : Tape} (h₁ : Side cs l l') (h₂ : Side ds l' l'') :
    Side (cs ++ ds) l l'' := by
  induction cs generalizing l with
  | nil => simp [Side] at h₁; subst h₁; exact h₂
  | cons c cs ih => obtain ⟨m, hm, hr⟩ := h₁; exact ⟨m, hm, ih hr⟩

theorem Side.split {cs ds : List Call} {l l'' : Tape} (h : Side (cs ++ ds) l l'') :
    ∃ l', Side cs l l' ∧ Side ds l' l'' := by
  induction cs generalizing l with
  | nil => exact ⟨l, rfl, h⟩
  | cons c cs ih =>
    obtain ⟨m, hm, hr⟩ := h
    obtain ⟨l', h1, h2⟩ := ih hr
    exact ⟨l', ⟨m, hm, h1⟩, h2⟩

/-- K_c: 00 C-call → 01, answers A, sends nothing. -/
theorem tok_K_c (L0 : Tape)  :
    CallC .A (app [false, false] L0) (app [false, true] L0) := by
  intro r
  have p0 : steps 3 ⟨TM.tail (app [false, false] L0), cons (app [false, false] L0 0) r, .C⟩ =
      some ⟨(app [false, true] L0), r, .A⟩ := rfl
  exact ⟨_, p0⟩

/-- Kp_cA: 01 C-call → 00, answers A, sends ca. -/
theorem tok_Kp_cA (L0 M : Tape) (h : Side [.ca] L0 M) :
    CallC .A (app [false, true] L0) (app [false, false] M) := by
  intro r
  obtain ⟨Mx, h1, hf⟩ := h
  subst hf
  have p0 : steps 2 ⟨TM.tail (app [false, true] L0), cons (app [false, true] L0 0) r, .C⟩ =
      some ⟨TM.tail L0, cons (L0 0) (app [true, true] r), .C⟩ := rfl
  have p1 : steps 2 ⟨M, (app [true, true] r), .A⟩ =
      some ⟨(app [false, false] M), r, .A⟩ := rfl
  obtain ⟨k1, e1⟩ := h1 (app [true, true] r)
  exact ⟨_, steps_seq trans p0 (steps_seq trans e1 (p1))⟩

/-- Kp_cB: 01 C-call → 01, answers A, sends cb cb. -/
theorem tok_Kp_cB (L0 M : Tape) (h : Side [.cb, .cb] L0 M) :
    CallC .A (app [false, true] L0) (app [false, true] M) := by
  intro r
  obtain ⟨L1, h1, Mx, h2, hf⟩ := h
  subst hf
  have p0 : steps 2 ⟨TM.tail (app [false, true] L0), cons (app [false, true] L0 0) r, .C⟩ =
      some ⟨TM.tail L0, cons (L0 0) (app [true, true] r), .C⟩ := rfl
  have p1 : steps 3 ⟨L1, (app [true, true] r), .B⟩ =
      some ⟨TM.tail L1, cons (L1 0) (app [true, false] r), .C⟩ := rfl
  have p2 : steps 4 ⟨M, (app [true, false] r), .B⟩ =
      some ⟨(app [false, true] M), r, .A⟩ := rfl
  obtain ⟨k1, e1⟩ := h1 (app [true, true] r)
  obtain ⟨k2, e2⟩ := h2 (app [true, false] r)
  exact ⟨_, steps_seq trans p0 (steps_seq trans e1 (steps_seq trans p1 (steps_seq trans e2 (p2))))⟩

/-- Q_cA: 10 C-call → 10, answers B, sends ca. -/
theorem tok_Q_cA (L0 M : Tape) (h : Side [.ca] L0 M) :
    CallC .B (app [true, false] L0) (app [true, false] M) := by
  intro r
  obtain ⟨Mx, h1, hf⟩ := h
  subst hf
  have p0 : steps 2 ⟨TM.tail (app [true, false] L0), cons (app [true, false] L0 0) r, .C⟩ =
      some ⟨TM.tail L0, cons (L0 0) (app [true, false] r), .C⟩ := rfl
  have p1 : steps 2 ⟨M, (app [true, false] r), .A⟩ =
      some ⟨(app [true, false] M), r, .B⟩ := rfl
  obtain ⟨k1, e1⟩ := h1 (app [true, false] r)
  exact ⟨_, steps_seq trans p0 (steps_seq trans e1 (p1))⟩

/-- Q_cB: 10 C-call → 01, answers A, sends cb. -/
theorem tok_Q_cB (L0 M : Tape) (h : Side [.cb] L0 M) :
    CallC .A (app [true, false] L0) (app [false, true] M) := by
  intro r
  obtain ⟨Mx, h1, hf⟩ := h
  subst hf
  have p0 : steps 2 ⟨TM.tail (app [true, false] L0), cons (app [true, false] L0 0) r, .C⟩ =
      some ⟨TM.tail L0, cons (L0 0) (app [true, false] r), .C⟩ := rfl
  have p1 : steps 4 ⟨M, (app [true, false] r), .B⟩ =
      some ⟨(app [false, true] M), r, .A⟩ := rfl
  obtain ⟨k1, e1⟩ := h1 (app [true, false] r)
  exact ⟨_, steps_seq trans p0 (steps_seq trans e1 (p1))⟩

/-- V_cA: 1100 C-call → 0110, answers A, sends d ca ca. -/
theorem tok_V_cA (L0 M : Tape) (h : Side [.d, .ca, .ca] L0 M) :
    CallC .A (app [true, true, false, false] L0) (app [false, true, true, false] M) := by
  intro r
  obtain ⟨L1, h1, L2, h2, Mx, h3, hf⟩ := h
  subst hf
  have p0 : steps 4 ⟨TM.tail (app [true, true, false, false] L0), cons (app [true, true, false, false] L0 0) r, .C⟩ =
      some ⟨TM.tail L0, cons (L0 0) (app [true, false, false, false] r), .D⟩ := rfl
  have p1 : steps 7 ⟨L1, (app [true, false, false, false] r), .A⟩ =
      some ⟨TM.tail L1, cons (L1 0) (app [true, false, true, true] r), .C⟩ := rfl
  have p2 : steps 7 ⟨L2, (app [true, false, true, true] r), .A⟩ =
      some ⟨TM.tail L2, cons (L2 0) (app [true, false, true, false] r), .C⟩ := rfl
  have p3 : steps 6 ⟨M, (app [true, false, true, false] r), .A⟩ =
      some ⟨(app [false, true, true, false] M), r, .A⟩ := rfl
  obtain ⟨k1, e1⟩ := h1 (app [false, false, false] r)
  obtain ⟨k2, e2⟩ := h2 (app [true, false, true, true] r)
  obtain ⟨k3, e3⟩ := h3 (app [true, false, true, false] r)
  exact ⟨_, steps_seq trans p0 (steps_seq trans e1 (steps_seq trans p1 (steps_seq trans e2 (steps_seq trans p2 (steps_seq trans e3 (p3))))))⟩

/-- V_cB: 1100 C-call → 0001, answers A, sends d cb. -/
theorem tok_V_cB (L0 M : Tape) (h : Side [.d, .cb] L0 M) :
    CallC .A (app [true, true, false, false] L0) (app [false, false, false, true] M) := by
  intro r
  obtain ⟨L1, h1, Mx, h2, hf⟩ := h
  subst hf
  have p0 : steps 4 ⟨TM.tail (app [true, true, false, false] L0), cons (app [true, true, false, false] L0 0) r, .C⟩ =
      some ⟨TM.tail L0, cons (L0 0) (app [true, false, false, false] r), .D⟩ := rfl
  have p1 : steps 7 ⟨L1, (app [true, false, false, false] r), .A⟩ =
      some ⟨TM.tail L1, cons (L1 0) (app [true, false, true, true] r), .C⟩ := rfl
  have p2 : steps 6 ⟨M, (app [true, false, true, true] r), .B⟩ =
      some ⟨(app [false, false, false, true] M), r, .A⟩ := rfl
  obtain ⟨k1, e1⟩ := h1 (app [false, false, false] r)
  obtain ⟨k2, e2⟩ := h2 (app [true, false, true, true] r)
  exact ⟨_, steps_seq trans p0 (steps_seq trans e1 (steps_seq trans p1 (steps_seq trans e2 (p2))))⟩

/-- Vp_cA: 0110 C-call → 0110, answers A, sends ca ca. -/
theorem tok_Vp_cA (L0 M : Tape) (h : Side [.ca, .ca] L0 M) :
    CallC .A (app [false, true, true, false] L0) (app [false, true, true, false] M) := by
  intro r
  obtain ⟨L1, h1, Mx, h2, hf⟩ := h
  subst hf
  have p0 : steps 4 ⟨TM.tail (app [false, true, true, false] L0), cons (app [false, true, true, false] L0 0) r, .C⟩ =
      some ⟨TM.tail L0, cons (L0 0) (app [true, false, true, true] r), .C⟩ := rfl
  have p1 : steps 7 ⟨L1, (app [true, false, true, true] r), .A⟩ =
      some ⟨TM.tail L1, cons (L1 0) (app [true, false, true, false] r), .C⟩ := rfl
  have p2 : steps 6 ⟨M, (app [true, false, true, false] r), .A⟩ =
      some ⟨(app [false, true, true, false] M), r, .A⟩ := rfl
  obtain ⟨k1, e1⟩ := h1 (app [true, false, true, true] r)
  obtain ⟨k2, e2⟩ := h2 (app [true, false, true, false] r)
  exact ⟨_, steps_seq trans p0 (steps_seq trans e1 (steps_seq trans p1 (steps_seq trans e2 (p2))))⟩

/-- W_c: 0001 C-call → 0101, answers A, sends nothing. -/
theorem tok_W_c (L0 : Tape)  :
    CallC .A (app [false, false, false, true] L0) (app [false, true, false, true] L0) := by
  intro r
  have p0 : steps 3 ⟨TM.tail (app [false, false, false, true] L0), cons (app [false, false, false, true] L0 0) r, .C⟩ =
      some ⟨(app [false, true, false, true] L0), r, .A⟩ := rfl
  exact ⟨_, p0⟩

/-- Wp_cB: 0101 C-call → 0001, answers A, sends cb cb. -/
theorem tok_Wp_cB (L0 M : Tape) (h : Side [.cb, .cb] L0 M) :
    CallC .A (app [false, true, false, true] L0) (app [false, false, false, true] M) := by
  intro r
  obtain ⟨L1, h1, Mx, h2, hf⟩ := h
  subst hf
  have p0 : steps 4 ⟨TM.tail (app [false, true, false, true] L0), cons (app [false, true, false, true] L0 0) r, .C⟩ =
      some ⟨TM.tail L0, cons (L0 0) (app [true, true, true, true] r), .C⟩ := rfl
  have p1 : steps 3 ⟨L1, (app [true, true, true, true] r), .B⟩ =
      some ⟨TM.tail L1, cons (L1 0) (app [true, false, true, true] r), .C⟩ := rfl
  have p2 : steps 6 ⟨M, (app [true, false, true, true] r), .B⟩ =
      some ⟨(app [false, false, false, true] M), r, .A⟩ := rfl
  obtain ⟨k1, e1⟩ := h1 (app [true, true, true, true] r)
  obtain ⟨k2, e2⟩ := h2 (app [true, false, true, true] r)
  exact ⟨_, steps_seq trans p0 (steps_seq trans e1 (steps_seq trans p1 (steps_seq trans e2 (p2))))⟩

/-- K_d: 00 D-unit → 10, answers A, sends nothing. -/
theorem tok_K_d (L0 : Tape)  :
    CallD (app [false, false] L0) (app [true, false] L0) := by
  intro r
  have p0 : steps 1 ⟨TM.tail (app [false, false] L0), cons (app [false, false] L0 0) (cons true r), .D⟩ =
      some ⟨(app [true, false] L0), cons true r, .A⟩ := rfl
  exact ⟨_, p0⟩

/-- Q_d: 10 D-unit → 00, answers A, sends d. -/
theorem tok_Q_d (L0 M : Tape) (h : Side [.d] L0 M) :
    CallD (app [true, false] L0) (app [false, false] M) := by
  intro r
  obtain ⟨Mx, h1, hf⟩ := h
  subst hf
  have p0 : steps 2 ⟨TM.tail (app [true, false] L0), cons (app [true, false] L0 0) (cons true r), .D⟩ =
      some ⟨TM.tail L0, cons (L0 0) (app [true, true] (cons true r)), .D⟩ := rfl
  have p1 : steps 2 ⟨M, (app [true, true] (cons true r)), .A⟩ =
      some ⟨(app [false, false] M), cons true r, .A⟩ := rfl
  obtain ⟨k1, e1⟩ := h1 (app [true] (cons true r))
  exact ⟨_, steps_seq trans p0 (steps_seq trans e1 (p1))⟩

/-- V_d: 1100 D-unit → 1100, answers A, sends d d. -/
theorem tok_V_d (L0 M : Tape) (h : Side [.d, .d] L0 M) :
    CallD (app [true, true, false, false] L0) (app [true, true, false, false] M) := by
  intro r
  obtain ⟨L1, h1, Mx, h2, hf⟩ := h
  subst hf
  have p0 : steps 4 ⟨TM.tail (app [true, true, false, false] L0), cons (app [true, true, false, false] L0 0) (cons true r), .D⟩ =
      some ⟨TM.tail L0, cons (L0 0) (app [true, true, false, true] (cons true r)), .D⟩ := rfl
  have p1 : steps 9 ⟨L1, (app [true, true, false, true] (cons true r)), .A⟩ =
      some ⟨TM.tail L1, cons (L1 0) (app [true, true, false, true] (cons false r)), .D⟩ := rfl
  have p2 : steps 6 ⟨M, (app [true, true, false, true] (cons false r)), .A⟩ =
      some ⟨(app [true, true, false, false] M), cons true r, .A⟩ := rfl
  obtain ⟨k1, e1⟩ := h1 (app [true, false, true] (cons true r))
  obtain ⟨k2, e2⟩ := h2 (app [true, false, true] (cons false r))
  exact ⟨_, steps_seq trans p0 (steps_seq trans e1 (steps_seq trans p1 (steps_seq trans e2 (p2))))⟩

end H130046
