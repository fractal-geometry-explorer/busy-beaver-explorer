import BlockMap

/-!
# The moves of the block map are moves of the machine

`step_ok`: for all values of the large numbers.  Kernel only.
-/

namespace H180047.BlockMap

open TM

local notation "O" => false
local notation "I" => true

/-- The machine comes from `a` to `b`. -/
def Reach (a b : Config) : Prop := ∃ n, steps n a = some b

theorem Reach.refl (a) : Reach a a := ⟨0, rfl⟩
theorem Reach.trans {a b c} : Reach a b → Reach b c → Reach a c
  | ⟨_, h⟩, ⟨_, k⟩ => ⟨_, steps_seq H180047.trans h k⟩
theorem Reach.of_eq {a b} (h : a = b) : Reach a b := h ▸ .refl a

/-! ## Tapes -/

/-- `f` applied `n` times. -/
def itr : Nat → (Tape → Tape) → Tape → Tape
  | 0, _, s => s
  | n + 1, f, s => f (itr n f s)

theorem itr_add (f) (s) : ∀ m n, itr (m + n) f s = itr m f (itr n f s)
  | 0, n => by rw [Nat.zero_add]; rfl
  | m + 1, n => by rw [Nat.succ_add]; exact congrArg f (itr_add f s m n)
theorem itr_comm (f) (s) : ∀ n, itr n f (f s) = f (itr n f s)
  | 0 => rfl
  | n + 1 => congrArg f (itr_comm f s n)

/-- `0 1^(a+1)`, read towards the left. -/
def bl (a : Nat) (s : Tape) : Tape := cons O (rep (a + 1) [I] s)
/-- `0^z 1^(c+3)`. -/
def cr (z c : Nat) (s : Tape) : Tape := rep z [O] (rep (c + 3) [I] s)

/-- The configuration with `1^b` at the head, the tape `l` left of it and `r` right of the head. -/
def conf : M → Nat → Tape → Tape → Config
  | .D, b, r, l => ⟨rep b [I] l, r, .D⟩
  | .C, b, r, l => ⟨cons O (rep b [I] l), r, .C⟩
  | .F, b, r, l => ⟨tail (rep b [I] l), cons (rep b [I] l 0) r, .F⟩
  | .L, b, r, l => ⟨tail (rep b [I] l), cons (rep b [I] l 0) r, .C⟩

theorem ones_comm (n : Nat) (s : Tape) : rep n [I] (cons I s) = cons I (rep n [I] s) := rep_app_comm n [I] s
theorem rep_app_comm' (n : Nat) (s : Tape) : rep (n + 1) [I] s = rep n [I] (cons I s) := (ones_comm n s).symm

macro "goes" : tactic => `(tactic| first
  | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨8, rfl⟩
  | exact ⟨9, rfl⟩ | exact ⟨10, rfl⟩ | exact ⟨11, rfl⟩ | exact ⟨12, rfl⟩ | exact ⟨13, rfl⟩ | exact ⟨14, rfl⟩ | exact ⟨15, rfl⟩ | exact ⟨16, rfl⟩)

theorem ones_C (l s : Tape) : ∀ n b, Reach (conf .C b (rep n [I] s) l) (conf .C (b + n) s l)
  | 0, b => .refl _
  | n + 1, b => .trans (b := conf .C (b + 1) (rep n [I] s) l) (by goes) (by rw [show b + (n + 1) = b + 1 + n by omega]; exact ones_C l s n (b + 1))

theorem rC0 (b c r l) : Reach (conf .C b (cr 0 c r) l) (conf .C (b + (c + 3)) r l) := ones_C l r (c + 3) b
theorem rCz (b r l) : Reach (conf .C (b + 1) (cons O r) l) (conf .D 1 r (bl b l)) := by goes
theorem rD0 (b c r l) : Reach (conf .D b (cr 0 c r) l) (conf .C (b + (c + 2)) r l) := by
  refine .trans (b := conf .C (b + 2) (rep c [I] r) l) ?_ (by rw [show b + (c + 2) = b + 2 + c by omega]; exact ones_C l r c (b + 2))
  goes
theorem rD1 (b c r l) : Reach (conf .D b (cr 1 (c + 1) r) l) (conf .L (b + 1) (cr 1 c r) l) := by goes
theorem rD2 (b c r l) : Reach (conf .D b (cr 2 c r) l) (conf .F (b + 1) (cr 0 (c + 1) r) l) := by goes
theorem rDp (a r l) : Reach (conf .D 1 (cons O (cons O (cons O r))) (bl a l)) (conf .F (a + 1) (cr 0 1 (cons O r)) l) := by goes
theorem rF3 (b c r l) : Reach (conf .F (b + 3) (cr 0 c r) l) (conf .L b (cr 1 (c + 2) r) l) := by goes
theorem rF2 (a c r l) : Reach (conf .F 2 (cr 0 c r) (bl a l)) (conf .F (a + 1) (cr 0 (c + 3) r) l) := by goes
theorem rF1 (a c r l) : Reach (conf .F 1 (cr 0 c r) (bl a l)) (conf .C (a + 1) (cr 0 (c + 1) r) l) := by goes
theorem rL3 (b z c r l) : Reach (conf .L (b + 3) (cr (z + 1) c r) l) (conf .C (b + 1) (cr (z + 2) c r) l) := by goes
theorem rL2 (a z c r l) : Reach (conf .L 2 (cr (z + 1) c r) (bl a l)) (conf .L (a + 2) (cr (z + 3) c r) l) := by goes
theorem rL1 (a z c r l) : Reach (conf .L 1 (cr (z + 1) c r) (bl a l)) (conf .C (a + 2) (cr (z + 1) c r) l) := by goes
theorem rL0 (a z c r l) : Reach (conf .L 0 (cr (z + 1) c r) (bl a l)) (conf .D (a + 2) (cr (z + 1) c r) l) := by goes
theorem rF1n (c r) : Reach (conf .F 1 (cr 0 c r) blank) (conf .C 1 (cr 0 c r) blank) := by goes
theorem rL2n (z c r) : Reach (conf .L 2 (cr (z + 1) c r) blank) (conf .L 1 (cr (z + 3) c r) blank) := by goes
theorem rL1n (z c r) : Reach (conf .L 1 (cr (z + 1) c r) blank) (conf .C 1 (cr (z + 1) c r) blank) := by goes
theorem rL0n (z c r) : Reach (conf .L 0 (cr (z + 1) c r) blank) (conf .D 1 (cr (z + 1) c r) blank) := by goes

theorem xD (c r) : ∀ n l, Reach (conf .D 1 (cr 0 c (itr n (cr 1 c) r)) l) (conf .D 1 (cr 0 c r) (itr n (bl (c + 2)) l))
  | 0, l => .refl _
  | n + 1, l => by
    refine .trans (rD0 1 c _ l) (.trans (b := conf .D 1 (cr 0 c (itr n (cr 1 c) r)) (bl (c + 2) l)) ?_ ?_)
    · rw [show 1 + (c + 2) = c + 2 + 1 by omega]; exact rCz (c + 2) _ l
    · refine (xD c r n _).trans (.of_eq ?_)
      rw [itr_comm]; rfl

theorem xF1 (r l) : Reach (conf .F 5 (cr 0 1 r) (bl 5 l)) (conf .F 5 (cr 0 1 (cr 1 3 r)) l) :=
  (rF3 2 1 r _).trans <| (rL2 5 0 3 r l).trans <| (rL3 4 2 3 r l).trans <| (rCz 4 _ l).trans (rDp 4 _ l)

theorem xF (l) : ∀ n r, Reach (conf .F 5 (cr 0 1 r) (itr n (bl 5) l)) (conf .F 5 (cr 0 1 (itr n (cr 1 3) r)) l)
  | 0, r => .refl _
  | n + 1, r => by
    refine (xF1 r _).trans ((xF l n _).trans (.of_eq ?_))
    rw [itr_comm]; rfl

/-! ## The tape of a state -/

variable (v : Nat → Nat)

/-- The value of a number, and the tapes of the two sides. -/
def ev (n : Num) : Nat := n.c + v n.i

def dL : List (Num × Num) → Tape
  | [] => blank
  | (a, n) :: t => itr (ev v n) (bl (ev v a)) (dL t)

def dR : List (Nat × Num × Num) → Tape
  | [] => blank
  | (z, c, n) :: t => itr (ev v n) (cr (z + 1) (ev v c)) (dR t)

def dC : Option (Nat × Num) → Tape → Tape
  | none, _ => blank
  | some (z, c), r => cr z (ev v c) r

/-- The configuration of a state, for the numbers `v`. -/
def den (s : S) : Config := conf s.m (ev v s.b) (dC v s.cur (dR v s.R)) (dL v s.L)

variable {v} (h0 : v 0 = 0)
include h0

theorem ev_k (c) : ev v (.k c) = c := by simp [ev, Num.k, h0]
theorem ev_c (c) : ev v ⟨c, 0⟩ = c := by simp [ev, h0]
omit h0 in
theorem ev_up (n k) : ev v (n.up k) = ev v n + k := by simp only [ev, Num.up]; omega
omit h0 in
theorem ev_s (x k i) : ev v ⟨x + k, i⟩ = ev v ⟨x, i⟩ + k := by simp only [ev]; omega

theorem add_ok {x y s} (h : Num.add? x y = some s) : ev v s = ev v x + ev v y := by
  unfold Num.add? at h
  split at h
  · next e => cases h; simp only [ev, e, h0]; omega
  · split at h
    · next e => cases h; simp only [ev, e, h0]; omega
    · cases h

theorem pushL_ok (a n t) : dL v (pushL a n t) = itr (ev v n) (bl (ev v a)) (dL v t) := by
  unfold pushL
  split
  · rfl
  · split
    · next e =>
      subst e
      split
      · next e => simp only [dL]; rw [add_ok h0 e, itr_add]
      · rfl
    · rfl

theorem pushR_ok (z c n t) : dR v (pushR z c n t) = itr (ev v n) (cr (z + 1) (ev v c)) (dR v t) := by
  unfold pushR
  split
  · rfl
  · split
    · next e =>
      obtain ⟨rfl, rfl⟩ := e
      split
      · next e => simp only [dR]; rw [add_ok h0 e, itr_add]
      · rfl
    · rfl

theorem popL_none : ∀ {l}, popL l = some none → dL v l = blank
  | [], _ => rfl
  | (a, n) :: t, h => by
    unfold popL at h
    split at h <;> simp_all
    · next e => 
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      simp only [dL, ev_c h0]; exact popL_none h

theorem popL_some : ∀ {l a t}, popL l = some (some (a, t)) → dL v l = bl (ev v a) (dL v t)
  | [], _, _, h => by simp [popL] at h
  | (a, n) :: t, a', t', h => by
    unfold popL at h
    split at h
    · simp at h
    · next e => cases e; simp only [dL, ev_c h0]; exact popL_some h
    · next e => cases e; cases h; simp only [dL, ev_c h0]; rfl
    · next e => cases e; cases h; simp only [dL, Nat.succ_eq_add_one, ev_s]; rfl
    · simp at h

theorem popR_none : ∀ {l}, popR l = some none → dR v l = blank
  | [], _ => rfl
  | (z, a, n) :: t, h => by
    unfold popR at h
    split at h
    · next e => cases e
    · next e => cases e; simp only [dR, ev_c h0]; exact popR_none h
    · simp at h
    · simp at h
    · simp at h

theorem popR_some : ∀ {l z a t}, popR l = some (some ((z, a), t)) → dR v l = cr (z + 1) (ev v a) (dR v t)
  | [], _, _, _, h => by simp [popR] at h
  | (z, a, n) :: t, z', a', t', h => by
    unfold popR at h
    split at h
    · simp at h
    · next e => cases e; simp only [dR, ev_c h0]; exact popR_some h
    · next e => cases e; cases h; simp only [dR, ev_c h0]; rfl
    · next e => cases e; cases h; simp only [dR, Nat.succ_eq_add_one, ev_s]; rfl
    · simp at h

theorem pull_ok {m b L R s} (h : pull m b L R = some s) : den v s = conf m (ev v b) (dR v R) (dL v L) := by
  unfold pull at h
  split at h
  · cases h
  · next e => cases h; simp only [den, dC, popR_none h0 e]
  · next e => cases h; simp only [den, dC, popR_some h0 e]

theorem slowD {b c L R s} (h : (match b.add? (Num.up c 2) with | some b => pull .C b L R | none => none) = some s) :
    Reach (conf .D (ev v b) (cr 0 (ev v c) (dR v R)) (dL v L)) (den v s) := by
  split at h
  · next e => rw [pull_ok h0 h, add_ok h0 e, ev_up]; exact rD0 _ _ _ _
  · cases h

/-- Every move is right for all numbers. -/
theorem step_ok {s s' : S} (h : step s = some s') : Reach (den v s) (den v s') := by
  obtain ⟨m, b, cur, L, R⟩ := s
  unfold step at h
  split at h
  · -- C
    next e =>
    cases e
    split at h
    · split at h
      · next e => rw [pull_ok h0 h, add_ok h0 e, ev_up]; exact rC0 _ _ _ _
      · cases h
    · split at h
      · cases h
        simp only [den, dC, Nat.succ_eq_add_one, ev_s, ev_k h0, pushL_ok h0]
        exact rCz _ _ _
      · cases h
    · split at h
      · cases h
        simp only [den, dC, Nat.succ_eq_add_one, ev_s, ev_k h0, pushL_ok h0]
        have := fun b => rCz b blank (dL v L)
        simp only [cons_false_blank] at this
        exact this _
      · cases h
  · -- D
    next e =>
    cases e
    split at h
    · split at h
      · split at h
        · next hh =>
          obtain ⟨rfl, rfl⟩ := hh
          cases h
          simp only [den, dC, dR, ev_k h0, pushL_ok h0, ev_up]
          exact xD _ _ _ _
        · exact slowD h0 h
      · exact slowD h0 h
    · split at h
      · cases h; simp only [den, dC, Nat.succ_eq_add_one, ev_s, ev_up]; exact rD1 _ _ _ _
      · cases h
    · cases h; simp only [den, dC, ev_up]; exact rD2 _ _ _ _
    · split at h
      · next hb =>
        subst hb
        split at h
        · next e => cases h; simp only [den, dC, ev_k h0, ev_up, pushR_ok h0, popL_some h0 e]; exact rDp _ _ _
        · cases h
      · cases h
    · split at h
      · next hb =>
        subst hb
        split at h
        · next e =>
          cases h; simp only [den, dC, ev_k h0, ev_up, popL_some h0 e]
          have := fun a l => rDp a blank l
          simp only [cons_false_blank] at this
          exact this _ _
        · cases h
      · cases h
  · -- F
    next e =>
    cases e
    split at h
    · next c =>
      have slow : ∀ {s'}, (match b with
        | ⟨x + 3, i⟩ => some (⟨.L, ⟨x, i⟩, some (1, Num.up c 2), L, R⟩ : S)
        | ⟨2, 0⟩ => match popL L with
          | some (some (a, L)) => some ⟨.F, a.up 1, some (0, c.up 3), L, R⟩
          | _ => none
        | ⟨1, 0⟩ => match popL L with
          | some (some (a, L)) => some ⟨.C, a.up 1, some (0, c.up 1), L, R⟩
          | some none => some ⟨.C, .k 1, some (0, c), [], R⟩
          | none => none
        | _ => none) = some s' → Reach (den v ⟨.F, b, some (0, c), L, R⟩) (den v s') := by
        intro s' h
        split at h
        · cases h; simp only [den, dC, Nat.succ_eq_add_one, ev_s, ev_up]; exact rF3 _ _ _ _
        · split at h
          · next e => cases h; simp only [den, dC, ev_c h0, ev_up, popL_some h0 e]; exact rF2 _ _ _ _
          · cases h
        · split at h
          · next e => cases h; simp only [den, dC, ev_c h0, ev_up, popL_some h0 e]; exact rF1 _ _ _ _
          · next e => cases h; simp only [den, dC, ev_c h0, ev_k h0, popL_none h0 e]; exact rF1n _ _
          · cases h
        · cases h
      dsimp only at h
      split at h
      · split at h
        · next hh =>
          obtain ⟨rfl, rfl, rfl⟩ := hh
          cases h
          simp only [den, dC, dL, ev_k h0, pushR_ok h0]
          exact xF _ _ _
        · exact slow h
      · exact slow h
    · cases h
  · -- L
    next e =>
    cases e
    split at h
    · split at h
      · cases h; simp only [den, dC, Nat.succ_eq_add_one, ev_s]; exact rL3 _ _ _ _ _
      · split at h
        · next e => cases h; simp only [den, dC, ev_c h0, ev_up, popL_some h0 e]; exact rL2 _ _ _ _ _
        · next e => cases h; simp only [den, dC, ev_c h0, ev_k h0, popL_none h0 e]; exact rL2n _ _ _
        · cases h
      · split at h
        · next e => cases h; simp only [den, dC, ev_c h0, ev_up, popL_some h0 e]; exact rL1 _ _ _ _ _
        · next e => cases h; simp only [den, dC, ev_c h0, ev_k h0, popL_none h0 e]; exact rL1n _ _ _
        · cases h
      · split at h
        · next e => cases h; simp only [den, dC, ev_c h0, ev_up, popL_some h0 e]; exact rL0 _ _ _ _ _
        · next e => cases h; simp only [den, dC, ev_c h0, ev_k h0, popL_none h0 e]; exact rL0n _ _ _
        · cases h
      · cases h
    · cases h

theorem runN_ok : ∀ {n s s'}, runN n s = some s' → Reach (den v s) (den v s')
  | 0, s, s', h => by cases h; exact .refl _
  | n + 1, s, s', h => by
    unfold runN at h
    split at h
    · cases h
    · next e => exact (step_ok h0 e).trans (runN_ok h)

theorem sym_ok : ∀ {f p s s'}, sym f p s = some s' → Reach (den v s) (den v s')
  | 0, _, _, _, h => by simp [sym] at h
  | f + 1, 0, s, s', h => by simp only [sym, Option.some.injEq] at h; subst h; exact .refl _
  | f + 1, p + 1, s, s', h => by
    unfold sym at h
    split at h
    · cases h
    · next e =>
      split at h
      · exact (step_ok h0 e).trans (sym_ok h)
      · exact (step_ok h0 e).trans (sym_ok h)

end H180047.BlockMap
