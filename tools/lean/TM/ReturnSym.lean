import TM.Fin

/-!
# Returns of the head, and symbolic passes

The table of `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF` (its halt after about 10^380 returns is proved in busycoq's
`Return436.v`) and, mirrored and with renamed states, of `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB`.

The head enters the tape on the right from `01010` in state A and comes back in state A from `101`: one *return*
(`Ret`), a map on right half tapes that does not depend on the left one.  `Pw n s t`: `n` returns turn `s` into `t`.
So the same map can be used on a tail of the tape, and that makes the recursion of `TM/ReturnWords.lean` possible.

`SW` are words with unknown numbers of blocks, unknown tails and unknown middle parts; `ssingle` runs one return on
such a word, and `ssingle_ok` says that the result holds for all values of the unknowns.  With it the rules that the
evaluator needs are checked by `decide` (`TM/ReturnRules.lean`).  Kernel only.
-/

namespace TM.ReturnWalk

open TM

inductive St where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr
open St

def tm : St → Bool → Option (Bool × Dir × St)
  | A, false => some (true, .R, B) | A, true => some (false, .L, F)
  | B, false => some (false, .R, C) | B, true => some (false, .R, B)
  | C, false => some (true, .L, C) | C, true => some (true, .L, D)
  | D, false => some (true, .R, E) | D, true => some (false, .R, D)
  | E, false => none | E, true => some (false, .R, A)
  | F, false => some (true, .L, A) | F, true => some (false, .L, F)

abbrev Config := Cfg St

/-- `c` runs to `c'`. -/
def Rch (c c' : Config) : Prop := ∃ n, steps tm n c = some c'

theorem Rch.refl (c : Config) : Rch c c := ⟨0, rfl⟩
theorem Rch.trans {a b c : Config} : Rch a b → Rch b c → Rch a c
  | ⟨n, h⟩, ⟨m, k⟩ => ⟨n + m, steps_seq tm h k⟩
theorem Rch.of_eq {a b : Config} (h : a = b) : Rch a b := h ▸ Rch.refl a
theorem Rch.halts {a b : Config} : Rch a b → Halts tm b → Halts tm a
  | ⟨n, h⟩, ⟨m, d, k, e⟩ => ⟨n + m, d, steps_seq tm h k, e⟩

/-- The head on the first cell of the right half tape. -/
abbrev RH (q : St) (l r : Tape) : Config := ⟨l, r, q⟩
/-- The head on the first cell of the left half tape. -/
abbrev LH (q : St) (l r : Tape) : Config := ⟨tail l, cons (l 0) r, q⟩

/-- `n` times `01`. -/
abbrev xs (n : Nat) (s : Tape) : Tape := rep n [false, true] s
/-- `n` times `0111`. -/
abbrev ds (n : Nat) (s : Tape) : Tape := rep n [false, true, true, true] s

theorem step1 (q : St) (l : Tape) (s : Bool) (r : Tape) (w : Bool) (d : Dir) (q' : St) (h : tm q s = some (w, d, q')) :
    Rch (RH q l (cons s r)) (match d with | .R => RH q' (cons w l) r | .L => LH q' l (cons w r)) := by
  refine ⟨1, ?_⟩
  cases d <;> simp [steps, step, h]

theorem crossA (l r : Tape) : Rch (RH A l (xs 1 r)) (RH B (xs 1 l) r) := ⟨2, rfl⟩
theorem crossB (l r : Tape) : Rch (RH B l (xs 1 r)) (RH A (xs 1 l) r) := ⟨4, rfl⟩
theorem crossF1 (l r : Tape) : Rch (LH F (xs 1 l) r) (LH F l (xs 1 r)) := ⟨2, rfl⟩

/-- The state after crossing `n` blocks `01`. -/
def sw : Bool → St → St
  | true, A => B
  | true, B => A
  | _, q => q

theorem xs_comm (n : Nat) (s : Tape) : xs n (xs 1 s) = xs (n + 1) s := rep_app_comm n _ s

theorem crossAB (n : Nat) : ∀ (q : St), q = A ∨ q = B → ∀ l r : Tape,
    Rch (RH q l (xs n r)) (RH (sw (n % 2 == 1) q) (xs n l) r) := by
  induction n with
  | zero => intro q _ l r; exact Rch.of_eq (by cases q <;> rfl)
  | succ n ih =>
    intro q hq l r
    have e : ∀ q, q = A ∨ q = B → sw (n % 2 == 1) (sw true q) = sw ((n + 1) % 2 == 1) q := by
      intro q hq
      have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases h with h | h
      · have h' : (n + 1) % 2 = 1 := by omega
        rcases hq with rfl | rfl <;> simp [h, h', sw]
      · have h' : (n + 1) % 2 = 0 := by omega
        rcases hq with rfl | rfl <;> simp [h, h', sw]
    rw [← e q hq, ← xs_comm n l]
    rcases hq with rfl | rfl
    · exact (crossA l (xs n r)).trans (ih B (.inr rfl) _ r)
    · exact (crossB l (xs n r)).trans (ih A (.inl rfl) _ r)

theorem crossF (n : Nat) : ∀ l r : Tape, Rch (LH F (xs n l) r) (LH F l (xs n r)) := by
  induction n with
  | zero => intro l r; exact Rch.refl _
  | succ n ih => intro l r; rw [← xs_comm n r]; exact (crossF1 (xs n l) r).trans (ih l _)

/-! ## Returns -/

/-- One return: `s` becomes `t`, whatever is on the left. -/
def Ret (s t : Tape) : Prop :=
  ∀ l, Rch (RH A (xs 2 (cons false l)) s) (LH A l (cons true (xs 1 t)))

/-- `n` returns. -/
inductive Pw : Nat → Tape → Tape → Prop
  | zero (s) : Pw 0 s s
  | succ {n s u t} : Ret s u → Pw n u t → Pw (n + 1) s t

theorem Pw.add {m n s u t} (h : Pw m s u) (k : Pw n u t) : Pw (m + n) s t := by
  induction h with
  | zero => rwa [Nat.zero_add]
  | succ r _ ih => rw [Nat.succ_add]; exact .succ r (ih k)

theorem Pw.congr {n s t n' s' t'} (h : Pw n s t) (hn : n = n') (hs : s = s') (ht : t = t') : Pw n' s' t' := by
  subst hn hs ht; exact h

theorem Pw.split : ∀ {m n s t}, Pw (m + n) s t → ∃ u, Pw m s u ∧ Pw n u t
  | 0, n, s, t, h => ⟨s, .zero s, by rwa [Nat.zero_add] at h⟩
  | m + 1, n, s, t, h => by
    rw [Nat.succ_add] at h
    cases h with
    | succ r h => obtain ⟨u, a, b⟩ := Pw.split h; exact ⟨u, .succ r a, b⟩

theorem Pw.two {s t} (h : Pw 2 s t) : ∃ u, Ret s u ∧ Ret u t := by
  cases h with | succ a h => cases h with | succ b h => cases h; exact ⟨_, a, b⟩

/-- On a blank left side a return is followed by the next one. -/
theorem restore (r : Tape) : Rch (LH A blank (cons true (xs 1 r))) (RH A (xs 2 (cons false blank)) r) := by
  have h : Rch (LH A (cons false (cons false blank)) (cons true (xs 1 r))) (RH A (xs 2 (cons false blank)) r) :=
    ⟨6, rfl⟩
  simpa only [cons_false_blank] using h

theorem Pw.run {n s t} (h : Pw n s t) :
    Rch (RH A (xs 2 (cons false blank)) s) (RH A (xs 2 (cons false blank)) t) := by
  induction h with
  | zero => exact Rch.refl _
  | succ r _ ih => exact ((r blank).trans (restore _)).trans ih

/-! ## Symbolic words -/

/-- A linear form: `cs[0]*ρ 0 + cs[1]*ρ 1 + ... + c`. -/
structure SN where
  cs : List Nat
  c : Nat
  deriving DecidableEq, Repr

def lin : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | a :: r, ρ => a * ρ 0 + lin r (fun i => ρ (i + 1))
def SN.val (ρ : Nat → Nat) (n : SN) : Nat := lin n.cs ρ + n.c

def cadd : List Nat → List Nat → List Nat
  | [], b => b
  | a, [] => a
  | a :: r, b :: s => (a + b) :: cadd r s
theorem lin_cadd : ∀ a b ρ, lin (cadd a b) ρ = lin a ρ + lin b ρ
  | [], b, ρ => by simp [cadd, lin]
  | a :: r, [], ρ => by simp [cadd, lin]
  | a :: r, b :: s, ρ => by simp only [cadd, lin, lin_cadd r s, Nat.add_mul]; omega

def SN.add (a b : SN) : SN := ⟨cadd a.cs b.cs, a.c + b.c⟩
theorem SN.add_val (a b : SN) (ρ) : (a.add b).val ρ = a.val ρ + b.val ρ := by
  simp only [SN.add, SN.val, lin_cadd]; omega

def SN.isZero (a : SN) : Bool := a.cs.all (· == 0) && a.c == 0
theorem lin_zero : ∀ cs ρ, cs.all (· == 0) = true → lin cs ρ = 0
  | [], _, _ => rfl
  | a :: r, ρ, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [lin, h.1, lin_zero r _ h.2]
theorem SN.isZero_ok {a : SN} (h : a.isZero = true) (ρ) : a.val ρ = 0 := by
  simp only [SN.isZero, Bool.and_eq_true, beq_iff_eq] at h
  simp [SN.val, lin_zero _ ρ h.1, h.2]

/-- Odd or even, if all the coefficients are even. -/
def SN.odd (a : SN) : Option Bool := if a.cs.all (· % 2 == 0) then some (a.c % 2 == 1) else none
theorem lin_even : ∀ cs ρ, cs.all (· % 2 == 0) = true → lin cs ρ % 2 = 0
  | [], _, _ => rfl
  | a :: r, ρ, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have := lin_even r (fun i => ρ (i + 1)) h.2
    simp [lin, Nat.add_mod, Nat.mul_mod, h.1, this]
theorem SN.odd_ok {a : SN} {b : Bool} (h : a.odd = some b) (ρ) : (a.val ρ % 2 == 1) = b := by
  unfold SN.odd at h
  split at h
  · rename_i e
    cases h
    have := lin_even a.cs ρ e
    have e2 : a.val ρ % 2 = a.c % 2 := by simp only [SN.val]; omega
    rw [e2]
  · cases h

/-- Words on a half tape: a bit, `n` times `01`, `n` times `0111`, a middle part, an unknown tail, the left wall. -/
inductive SW where
  | wall
  | tl (i : Nat)
  | b (c : Bool) (t : SW)
  | x (n : SN) (t : SW)
  | d (n : SN) (t : SW)
  | u (t : SW)
  deriving DecidableEq, Repr

/-- Values for the unknowns. -/
structure Env where
  ρ : Nat → Nat
  T : Nat → Tape
  UR : Tape → Tape
  UL : Tape → Tape

/-- The half tape a word stands for on the right (`false`) or on the left (`true`) of the head. -/
def SW.ev (e : Env) (side : Bool) (L : Tape) : SW → Tape
  | .wall => if side then L else blank
  | .tl i => e.T i
  | .b c t => cons c (t.ev e side L)
  | .x n t => xs (n.val e.ρ) (t.ev e side L)
  | .d n t => ds (n.val e.ρ) (t.ev e side L)
  | .u t => (if side then e.UL else e.UR) (t.ev e side L)

/-- The tails `T 0 .. T k` are one return apart, and the middle part lets the head through. -/
structure Env.Ok (e : Env) (k : Nat) : Prop where
  tl : ∀ i, i < k → Ret (e.T i) (e.T (i + 1))
  ur : ∀ l r, Rch (RH A l (e.UR r)) (RH A (e.UL l) r)
  ul : ∀ l r, Rch (LH F (e.UL l) r) (LH F l (e.UR r))

def SW.cx (n : SN) (w : SW) : SW :=
  if n.isZero then w else match w with
    | .x k t => .x (n.add k) t
    | w => .x n w
def SW.cd (n : SN) (w : SW) : SW :=
  if n.isZero then w else match w with
    | .d k t => .d (n.add k) t
    | w => .d n w
theorem SW.cx_ok (e s L n w) : (SW.cx n w).ev e s L = xs (n.val e.ρ) (w.ev e s L) := by
  unfold SW.cx
  split
  · rename_i h; rw [SN.isZero_ok h]; rfl
  · split
    · simp only [SW.ev, SN.add_val]; exact rep_add ..
    · rfl
theorem SW.cd_ok (e s L n w) : (SW.cd n w).ev e s L = ds (n.val e.ρ) (w.ev e s L) := by
  unfold SW.cd
  split
  · rename_i h; rw [SN.isZero_ok h]; rfl
  · split
    · simp only [SW.ev, SN.add_val]; exact rep_add ..
    · rfl

def SW.push (c : Bool) (w : SW) : SW := match c, w with
  | false, .b true (.b true (.b true t)) => .cd ⟨[], 1⟩ t
  | false, .b true t => .cx ⟨[], 1⟩ t
  | c, w => .b c w
theorem SW.push_ok (e s L c w) : (SW.push c w).ev e s L = cons c (w.ev e s L) := by
  unfold SW.push
  split
  · rw [SW.cd_ok]; rfl
  · rw [SW.cx_ok]; rfl
  · rfl

/-- The first cell and the rest. -/
def SW.pop : SW → Option (Bool × SW)
  | .b c t => some (c, t)
  | .x ⟨cs, c + 1⟩ t => some (false, .b true (.cx ⟨cs, c⟩ t))
  | .d ⟨cs, c + 1⟩ t => some (false, .b true (.b true (.b true (.cd ⟨cs, c⟩ t))))
  | _ => none
theorem SW.pop_ok {w c t} (h : SW.pop w = some (c, t)) (e s L) : w.ev e s L = cons c (t.ev e s L) := by
  unfold SW.pop at h
  split at h <;> cases h
  · rfl
  · simp only [SW.ev, SW.cx_ok, SN.val]; rfl
  · simp only [SW.ev, SW.cd_ok, SN.val]; rfl

/-- The configurations: head to the right or to the left of the cut, state, left word, right word. -/
structure SC where
  right : Bool
  q : St
  l : SW
  r : SW
  deriving DecidableEq, Repr

def SC.ev (e : Env) (L : Tape) (c : SC) : Config :=
  if c.right then RH c.q (c.l.ev e true L) (c.r.ev e false L) else LH c.q (c.l.ev e true L) (c.r.ev e false L)

def turn (q : St) (c : Bool) (l r : SW) : Option SC := match tm q c with
  | none => none
  | some (w, .R, q') => some ⟨true, q', .push w l, r⟩
  | some (w, .L, q') => some ⟨false, q', l, .push w r⟩

/-- One symbolic move; the first `k` tails may be entered. -/
def smove (k : Nat) : SC → Option SC
  | ⟨true, .A, l, .x n t⟩ => n.odd.map fun o => ⟨true, sw o .A, .cx n l, t⟩
  | ⟨true, .B, l, .x n t⟩ => n.odd.map fun o => ⟨true, sw o .B, .cx n l, t⟩
  | ⟨true, .A, l, .u t⟩ => some ⟨true, .A, .u l, t⟩
  | ⟨true, .A, .x ⟨[], 2⟩ (.b false l), .tl i⟩ =>
    if i < k then some ⟨false, .A, l, .b true (.x ⟨[], 1⟩ (.tl (i + 1)))⟩ else none
  | ⟨true, .A, .x ⟨cs, n + 3⟩ l, .tl i⟩ =>
    if i < k then some ⟨false, .A, .b true (.cx ⟨cs, n⟩ l), .b true (.x ⟨[], 1⟩ (.tl (i + 1)))⟩ else none
  | ⟨true, q, l, r⟩ => match r.pop with
    | none => none
    | some (c, t) => turn q c l t
  | ⟨false, .F, .x n l, r⟩ => some ⟨false, .F, l, .cx n r⟩
  | ⟨false, .F, .u l, r⟩ => some ⟨false, .F, l, .u r⟩
  | ⟨false, q, l, r⟩ => match l.pop with
    | none => none
    | some (c, t) => turn q c t r

theorem turn_ok {q c l r c'} (h : turn q c l r = some c') (e L) :
    Rch (RH q (l.ev e true L) (cons c (r.ev e false L))) (c'.ev e L) := by
  unfold turn at h
  split at h
  · cases h
  · rename_i w q' hh
    cases h
    simpa [SC.ev, SW.push_ok] using step1 q (l.ev e true L) c (r.ev e false L) w .R q' hh
  · rename_i w q' hh
    cases h
    simpa [SC.ev, SW.push_ok] using step1 q (l.ev e true L) c (r.ev e false L) w .L q' hh

theorem smove_ok {k c c'} (h : smove k c = some c') {e} (he : Env.Ok e k) (L) : Rch (c.ev e L) (c'.ev e L) := by
  unfold smove at h
  split at h
  · rename_i l n t
    rw [Option.map_eq_some_iff] at h
    obtain ⟨o, h1, rfl⟩ := h
    simpa [SC.ev, SW.cx_ok, SW.ev, SN.odd_ok h1 e.ρ] using crossAB (n.val e.ρ) .A (.inl rfl) (l.ev e true L) (t.ev e false L)
  · rename_i l n t
    rw [Option.map_eq_some_iff] at h
    obtain ⟨o, h1, rfl⟩ := h
    simpa [SC.ev, SW.cx_ok, SW.ev, SN.odd_ok h1 e.ρ] using crossAB (n.val e.ρ) .B (.inr rfl) (l.ev e true L) (t.ev e false L)
  · rename_i l t
    cases h
    simpa [SC.ev, SW.ev] using he.ur (l.ev e true L) (t.ev e false L)
  · split at h
    · rename_i l i hi
      cases h
      simpa [SC.ev, SW.ev, SN.val, lin] using he.tl i hi (l.ev e true L)
    · cases h
  · split at h
    · rename_i cs n l i hi
      cases h
      have := he.tl i hi (cons true (xs (lin cs e.ρ + n) (l.ev e true L)))
      simpa [SC.ev, SW.ev, SN.val, lin, SW.cx_ok, ← Nat.add_assoc] using this
    · cases h
  · rename_i q l r _ _ _ _ _
    split at h
    · cases h
    · rename_i c t hp
      simpa [SC.ev, SW.pop_ok hp] using turn_ok h e L
  · rename_i n l r
    cases h
    simpa [SC.ev, SW.cx_ok, SW.ev] using crossF (n.val e.ρ) (l.ev e true L) (r.ev e false L)
  · rename_i l r
    cases h
    simpa [SC.ev, SW.ev] using he.ul (l.ev e true L) (r.ev e false L)
  · split at h
    · cases h
    · rename_i c t hp
      have := turn_ok h e L
      have e1 : ∀ (q : St) (s : Bool) (l r : Tape), LH q (cons s l) r = RH q l (cons s r) := fun _ _ _ _ => rfl
      rw [← e1] at this
      simpa [SC.ev, SW.pop_ok hp] using this

/-- Moves until the head is back at the left wall in state A. -/
def srun (k : Nat) : Nat → SC → Option SW
  | 0, _ => none
  | f + 1, c => match c with
    | ⟨false, .A, .wall, .b true (.x ⟨cs, n + 1⟩ t)⟩ => some (.cx ⟨cs, n⟩ t)
    | c => match smove k c with
      | none => none
      | some c' => srun k f c'

theorem srun_ok {k f c t} (h : srun k f c = some t) {e} (he : Env.Ok e k) (L) :
    Rch (c.ev e L) (LH A L (cons true (xs 1 (t.ev e false L)))) := by
  induction f generalizing c with
  | zero => cases h
  | succ f ih =>
    unfold srun at h
    split at h
    · cases h
      apply Rch.of_eq
      simp [SC.ev, SW.ev, SW.cx_ok, SN.val, ← Nat.add_assoc]
    · split at h
      · cases h
      · rename_i hm
        exact (smove_ok hm he L).trans (ih h)

/-- One return of a word, on the left side only the wall. -/
def ssingle (k : Nat) (w : SW) : Option SW := srun k 300 ⟨true, .A, .x ⟨[], 2⟩ (.b false .wall), w⟩

/-- On the right the value of a word does not depend on the left side. -/
theorem ev_right (e w) (L L') : SW.ev e false L w = SW.ev e false L' w := by
  induction w <;> simp_all [SW.ev]

theorem ssingle_ok {k w t} (h : ssingle k w = some t) {e} (he : Env.Ok e k) :
    Ret (w.ev e false blank) (t.ev e false blank) := by
  intro l
  have := srun_ok h he l
  rw [ev_right e w blank l, ev_right e t blank l]
  exact this

/-- `n` returns give the word `t`. -/
def sret (k : Nat) : Nat → SW → SW → Bool
  | 0, w, t => w == t
  | n + 1, w, t => match ssingle k w with
    | none => false
    | some v => sret k n v t

theorem sret_ok {k n w t} (h : sret k n w t = true) {e} (he : Env.Ok e k) :
    Pw n (w.ev e false blank) (t.ev e false blank) := by
  induction n generalizing w with
  | zero => simp [sret] at h; subst h; exact .zero _
  | succ n ih =>
    unfold sret at h
    split at h
    · cases h
    · rename_i hs
      exact .succ (ssingle_ok hs he) (ih h)

end TM.ReturnWalk
