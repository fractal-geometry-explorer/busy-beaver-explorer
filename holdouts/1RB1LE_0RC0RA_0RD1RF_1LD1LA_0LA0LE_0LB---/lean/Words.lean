import Counter

/-!
# Whole rounds of 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB--- as a transducer

Written by hand.  A round starts at `0^inf 1 [B>] W` and ends when the machine is back in that shape with a new word.  `c/omega.cpp` and
`c/omegafast.cpp` compute the new word letter by letter with elements `F(a, d)`, `N(s, d)`; this file proves that they are right.

* `Out` : one open block (`F a`) or an open run (`N s`) on a run of `m` ones reads `R` and leaves `W` for the block below.  The lemmas
  `out_*` are the rules, for all lengths and tapes.
* `X` : an element with the bits it has read and not used, and `d = m - 2 - z`, `z` the number of zeros written before they are due.
  `act` is one bit of the program, `act_ok` its proof; writing zeros early is safe because every rule ends with zeros.
* `feedX` runs an element on a list of bits; `round_ok` and `round_halts` carry it to the machine.
-/

namespace H103399

open TM

/-! ## Runs -/

/-- `d` is reached from `c`. -/
def Rch (c d : Config) : Prop := ∃ n, steps n c = some d

theorem Rch.refl (c : Config) : Rch c c := ⟨0, rfl⟩
theorem Rch.trans {c d e : Config} : Rch c d → Rch d e → Rch c e := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, steps_seq _ h k⟩
theorem Rch.halts {c d : Config} (h : Rch c d) (k : Halts H103399.trans d) : Halts H103399.trans c := by
  obtain ⟨n, h⟩ := h; exact (halts_of_meet h (n := 0) rfl).2 k

/-! ## The rules -/

/-- A fresh block `(a, 1)` on top of the open run, or the open run itself with `(0 1)^s` after it. -/
inductive E | F (a : Nat) | N (s : Nat)
  deriving DecidableEq, Repr

def place : E → Tape → Tape → Config
  | .F a, M, R => S a M R
  | .N s, M, R => ⟨rep s [true, false] M, R, .B⟩

/-- The block `(y, m)` below is reached again, and `W` is what it reads. -/
def resume : Nat → Tape → Tape → Config
  | y + 1, L, W => S y (cons true L) W
  | 0, L, W => ⟨cons true L, cons false W, .B⟩

theorem close (y m : Nat) (L R : Tape) : Rch (enter y m L R) (resume y L (rep m [false] (cons true R))) := by
  cases y with
  | zero => exact ⟨_, enter_zero m L R⟩
  | succ y => exact ⟨_, enter_succ y m L R⟩

/-- What is below the open run: anything, or (`al`) nothing at all. -/
def Ctx (al : Bool) (y : Nat) (L : Tape) : Prop := al = true → y = 0 ∧ L = blank

def Out (al : Bool) (e : E) (m : Nat) (R W : Tape) : Prop :=
  ∀ y L, Ctx al y L → Rch (place e (blk y m L) R) (resume y L W)

def OutH (al : Bool) (e : E) (m : Nat) (R : Tape) : Prop :=
  ∀ y L, Ctx al y L → Halts trans (place e (blk y m L) R)

/-- The block `(a, _)` read again, on a run of `m` ones. -/
def OutR (al : Bool) : Nat → Nat → Tape → Tape → Prop
  | a + 1, m, V, W => Out al (.F a) m V W
  | 0, m, V, W => Out al (.N 0) m (cons false V) W

def OutRH (al : Bool) : Nat → Nat → Tape → Prop
  | a + 1, m, V => OutH al (.F a) m V
  | 0, m, V => OutH al (.N 0) m (cons false V)

theorem Out.weak {al : Bool} {e m R W} (h : Out false e m R W) : Out al e m R W := fun y L _ => h y L (by simp [Ctx])
theorem OutH.weak {al : Bool} {e m R} (h : OutH false e m R) : OutH al e m R := fun y L _ => h y L (by simp [Ctx])

/-- `e` on `m` ones reading `R` goes on as `e'` on `m'` ones reading `R'`. -/
def Go (e : E) (m : Nat) (R : Tape) (e' : E) (m' : Nat) (R' : Tape) : Prop :=
  ∀ y L, Rch (place e (blk y m L) R) (place e' (blk y m' L) R')

theorem Go.out {al e m R e' m' R' W} (g : Go e m R e' m' R') (h : Out al e' m' R' W) : Out al e m R W :=
  fun y L c => (g y L).trans (h y L c)
theorem Go.outH {al e m R e' m' R'} (g : Go e m R e' m' R') (h : OutH al e' m' R') : OutH al e m R :=
  fun y L c => (g y L).halts (h y L c)

theorem go_F10 (a m : Nat) (R : Tape) : Go (.F a) m (app [true, false] R) (.F (a + 1)) m R := fun _ _ => ⟨_, read_10 a _ R⟩
theorem go_F001 (a m : Nat) (R : Tape) : Go (.F a) m (app [false, false, true] R) (.F (a + 1)) m (cons true R) :=
  fun _ _ => ⟨_, read_001 a _ R⟩
theorem go_F11 (a m : Nat) (R : Tape) : Go (.F a) m (app [true, true] R) (.F a) (m + 1) (cons true R) :=
  fun _ _ => ⟨_, read_11 a _ R⟩
theorem go_N10 (s m : Nat) (R : Tape) : Go (.N s) m (app [true, false] R) (.N (s + 1)) m R := fun _ _ => ⟨2, rfl⟩
theorem go_N001 (s m : Nat) (R : Tape) : Go (.N s) m (app [false, false, true] R) (.N (s + 1)) m (cons true R) :=
  fun _ _ => ⟨4, rfl⟩
theorem go_N010 (m : Nat) (R : Tape) : Go (.N 0) m (app [false, true, false] R) (.F 0) m R := fun _ _ => ⟨5, rfl⟩
theorem go_N1000 (m : Nat) (R : Tape) :
    Go (.N 1) m (app [false, false, false] R) (.N 0) (m + 1) (app [true, true, true, true] R) := fun _ _ => ⟨7, rfl⟩

theorem out_F010 {al a m R V W} (h : Out false (.F 0) 1 R V) (k : OutR al a (m + 1) V W) :
    Out al (.F a) m (app [false, true, false] R) W := by
  intro y L c
  refine Rch.trans ⟨5, read_010 (blk a 1 (blk y m L)) R⟩ ((h a (blk y m L) (by simp [Ctx])).trans ?_)
  cases a with
  | zero => exact k y L c
  | succ a => exact k y L c

theorem outH_F010 {al a m R V} (h : Out false (.F 0) 1 R V) (k : OutRH al a (m + 1) V) :
    OutH al (.F a) m (app [false, true, false] R) := by
  intro y L c
  refine Rch.halts (Rch.trans ⟨5, read_010 (blk a 1 (blk y m L)) R⟩ (h a (blk y m L) (by simp [Ctx]))) ?_
  cases a with
  | zero => exact k y L c
  | succ a => exact k y L c

theorem outH_F010' {al a m R} (h : OutH false (.F 0) 1 R) : OutH al (.F a) m (app [false, true, false] R) :=
  fun y L _ => Rch.halts ⟨5, read_010 (blk a 1 (blk y m L)) R⟩ (h a (blk y m L) (by simp [Ctx]))

theorem out_push {al a m R V W} (h : Out false (.F 0) 3 (cons true R) V) (k : OutR al a (m + 2) V W) :
    Out al (.F (a + 2)) m (app [false, false, false] R) W := by
  intro y L c
  refine Rch.trans ⟨_, push a (blk y m L) R⟩ ((h a (cons true (blk y m L)) (by simp [Ctx])).trans ?_)
  cases a with
  | zero => exact k y L c
  | succ a => exact k y L c

theorem outH_push {al a m R V} (h : Out false (.F 0) 3 (cons true R) V) (k : OutRH al a (m + 2) V) :
    OutH al (.F (a + 2)) m (app [false, false, false] R) := by
  intro y L c
  refine Rch.halts (Rch.trans ⟨_, push a (blk y m L) R⟩ (h a (cons true (blk y m L)) (by simp [Ctx]))) ?_
  cases a with
  | zero => exact k y L c
  | succ a => exact k y L c

theorem outH_push' {al a m R} (h : OutH false (.F 0) 3 (cons true R)) : OutH al (.F (a + 2)) m (app [false, false, false] R) :=
  fun y L _ => Rch.halts ⟨_, push a (blk y m L) R⟩ (h a (cons true (blk y m L)) (by simp [Ctx]))

theorem out_F1 (al : Bool) (m : Nat) (R : Tape) :
    Out al (.F 1) m (app [false, false, false] R) (rep m [false] (app [true, false, true, false, true, false, true, true] R)) :=
  fun y L _ => Rch.trans (d := enter y m L (app [false, true, false, true, false, true, true] R)) ⟨27, rfl⟩ (close y m L _)

theorem out_F0 (al : Bool) (m : Nat) (R : Tape) :
    Out al (.F 0) (m + 1) (app [false, false, false] R) (rep m [false] (app [true, false, true, false, true, true, true] R)) :=
  fun y L _ => Rch.trans (d := enter y m L (app [false, true, false, true, true, true] R)) ⟨12, rfl⟩ (close y m L _)

theorem out_N0 (al : Bool) (m : Nat) (R : Tape) :
    Out al (.N 0) (m + 2) (app [false, false, false] R) (rep m [false] (app [true, true, true, true, true] R)) :=
  fun y L _ => Rch.trans (d := enter y m L (app [true, true, true, true] R)) ⟨6, rfl⟩ (close y m L _)

theorem cross_01 (s y m : Nat) (L R : Tape) :
    Rch ⟨tail (rep s [true, false] (blk y (m + 1) L)), cons true R, .A⟩ (enter y m L (rep s [false, true] R)) := by
  induction s generalizing R with
  | zero => exact Rch.refl _
  | succ s ih =>
    have e : rep (s + 1) [false, true] R = rep s [false, true] (app [false, true] R) := (rep_app_comm s [false, true] R).symm
    rw [e]
    refine Rch.trans ⟨2, ?_⟩ (ih _)
    cases s <;> rfl

theorem out_N11 (al : Bool) (s m : Nat) (R : Tape) :
    Out al (.N s) (m + 1) (app [true, true] R) (rep m [false] (cons true (rep (s + 1) [false, true] R))) := by
  intro y L _
  have e : rep (s + 1) [false, true] R = rep s [false, true] (app [false, true] R) := (rep_app_comm s [false, true] R).symm
  rw [e]
  refine (Rch.trans ⟨3, ?_⟩ (cross_01 s y m L (app [false, true] R))).trans (close y m L _)
  cases s <;> rfl

/-- With nothing below, the fresh block `(0, 1)` on `0 0 0` stays and writes `1 1 1 1`. -/
theorem alone (R : Tape) (y : Nat) (L : Tape) (c : Ctx true y L) :
    Rch (place (.F 0) (blk y 0 L) (app [false, false, false] R)) (place (.F 0) (blk y 0 L) (app [true, true, true, true] R)) := by
  obtain ⟨rfl, rfl⟩ := c rfl
  have b : cons false blank = blank := by funext n; cases n <;> rfl
  have e : ∀ X : Tape, place (.F 0) (blk 0 0 blank) X = ⟨cons true blank, X, .B⟩ := by
    intro X; simp only [place, S, blk, rep_zero, rep_succ, app_cons, app_nil, b]
  rw [e, e]
  exact ⟨7, rfl⟩

/-! ## Elements that write zeros early -/

/-- An element: the open block or run, `d = m - 2 - z`, the bits read and not used, and whether it is the last one. -/
structure X where
  e : E
  d : Int
  p : List Bool := []
  al : Bool := false
  deriving DecidableEq, Repr

/-- Numbers of ones and of zeros already written that fit `d`; the last element has no ones below it yet. -/
def Fits (x : X) (m z : Nat) : Prop := (m : Int) = x.d + 2 + z ∧ (x.al = true → m = 0)

/-- `x` reads `R` and writes `W` (after the zeros it has written before). -/
def XOut (x : X) (R W : Tape) : Prop :=
  ∀ m z, Fits x m z → Out x.al x.e m (app x.p R) (rep z [false] W)

def XH (x : X) (R : Tape) : Prop := ∀ m z, Fits x m z → OutH x.al x.e m (app x.p R)

def zs (k : Nat) : List Bool := List.replicate k false

theorem app_zs' (k : Nat) (R : Tape) : app (zs k) R = rep k [false] R := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [zs, List.replicate_succ, app_cons, rep_succ, app_nil] at *; rw [ih]

/-- Zeros may be written before they are due. -/
theorem early {x : X} {k : Nat} {R W : Tape} (h : XOut { x with d := x.d - k } R W) : XOut x R (app (zs k) W) := by
  intro m z f
  have := h m (z + k) ⟨by have := f.1; simp; omega, f.2⟩
  rw [app_zs', ← rep_add]; exact this

theorem earlyH {x : X} {k : Nat} {R : Tape} (h : XH { x with d := x.d - k } R) : XH x R :=
  fun m z f => h m (z + k) ⟨by have := f.1; simp; omega, f.2⟩

/-- `d` never falls below this before the element ends, so all zeros above it can go out. -/
def low (x : X) : Int :=
  match x.e with
  | .N _ => 0
  | .F a => -2 - 2 * (a / 3 : Nat) + (if a % 3 = 0 then 1 else 0) - (if x.p = [true] ∧ a % 3 ≠ 1 then 1 else 0)

def due (x : X) : Nat := (x.d - low x).toNat
def norm (x : X) : X := { x with d := x.d - due x }

/-- What one bit does: go on as `x`, end with `z` zeros and a word, open the block `x` above `y`, halt, or no rule. -/
inductive Act | put (x : X) | done (z : Int) (w : List Bool) | push (x y : X) | halt | bad

/-- The block `(a, _)` below a new one. -/
def below (d : Int) : Nat → X
  | a + 1 => ⟨.F a, d, [], false⟩
  | 0 => ⟨.N 0, d, [false], false⟩

def act : X → Bool → Act
  | ⟨e, d, [], al⟩, b => .put ⟨e, d, [b], al⟩
  | ⟨e, d, [false], al⟩, b => .put ⟨e, d, [false, b], al⟩
  | ⟨.F a, d, [true], al⟩, false => .put ⟨.F (a + 1), d, [], al⟩
  | ⟨.N s, d, [true], al⟩, false => .put ⟨.N (s + 1), d, [], al⟩
  | ⟨.F a, d, [true], _⟩, true => .put ⟨.F a, d + 1, [true], false⟩
  | ⟨.N s, d, [true], _⟩, true => .done (d + 1) (true :: (List.replicate (s + 1) [false, true]).flatten)
  | ⟨.F a, d, [false, false], al⟩, true => .put ⟨.F (a + 1), d, [true], al⟩
  | ⟨.N s, d, [false, false], al⟩, true => .put ⟨.N (s + 1), d, [true], al⟩
  | ⟨_, _, [false, true], _⟩, true => .halt
  | ⟨.F a, d, [false, true], _⟩, false => .push ⟨.F 0, -1, [], false⟩ (below (d + 1) a)
  | ⟨.N 0, d, [false, true], _⟩, false => .put ⟨.F 0, d, [], false⟩
  | ⟨.F 0, d, [false, false], true⟩, false => .put ⟨.F 0, d + 3, [true], false⟩
  | ⟨.F 0, d, [false, false], false⟩, false => .done (d + 1) [true, false, true, false, true, true, true]
  | ⟨.F 1, d, [false, false], _⟩, false => .done (d + 2) [true, false, true, false, true, false, true, true]
  | ⟨.F (a + 2), d, [false, false], _⟩, false => .push ⟨.F 0, 1, [true], false⟩ (below (d + 2) a)
  | ⟨.N 0, d, [false, false], _⟩, false => .done d [true, true, true, true, true]
  | ⟨.N 1, d, [false, false], _⟩, false => .done (d + 2) [true, false, true, true, true]
  | _, _ => .bad

theorem app_flat (n : Nat) (w : List Bool) (R : Tape) : app (List.replicate n w).flatten R = rep n w R := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, ← app_app, ih]; rfl

/-- What `act` promises. -/
def Sound (x : X) (b : Bool) : Act → Prop
  | .put x' => (∀ R W, XOut x' R W → XOut x (cons b R) W) ∧ ∀ R, XH x' R → XH x (cons b R)
  | .done z w => 0 ≤ z → ∀ R, XOut x (cons b R) (app (zs z.toNat) (app w R))
  | .push x' y => (∀ R V W, XOut x' R V → XOut y V W → XOut x (cons b R) W) ∧ (∀ R, XH x' R → XH x (cons b R)) ∧
      ∀ R V, XOut x' R V → XH y V → XH x (cons b R)
  | .halt => ∀ R, XH x (cons b R)
  | .bad => True

theorem good_of_go {e e' : E} {d d' : Int} {p p' : List Bool} {al al' : Bool} {b : Bool} {j : Nat} (hd : d' = d + j)
    (ha : al' = false ∨ (al' = al ∧ j = 0)) (g : ∀ m R, Go e m (app p (cons b R)) e' (m + j) (app p' R)) :
    Sound ⟨e, d, p, al⟩ b (.put ⟨e', d', p', al'⟩) := by
  have key : ∀ m z, Fits ⟨e, d, p, al⟩ m z → Fits ⟨e', d', p', al'⟩ (m + j) z := by
    intro m z ⟨f1, f2⟩
    refine ⟨by simp only at *; omega, fun h => ?_⟩
    rcases ha with ha | ⟨ha, hj⟩
    · simp only at h; rw [ha] at h; cases h
    · simp only at *; rw [f2 (ha ▸ h), hj]
  constructor
  · intro R W h m z f
    have k := h _ z (key m z f)
    refine (g m R).out ?_
    rcases ha with ha | ⟨ha, _⟩
    · subst ha; exact k.weak
    · subst ha; exact k
  · intro R h m z f
    have k := h _ z (key m z f)
    refine (g m R).outH ?_
    rcases ha with ha | ⟨ha, _⟩
    · subst ha; exact k.weak
    · subst ha; exact k

theorem Go.refl (e : E) (m : Nat) (R : Tape) : Go e m R e m R := fun _ _ => Rch.refl _
theorem Go.trans {e m R e' m' R' e'' m'' R''} (g : Go e m R e' m' R') (h : Go e' m' R' e'' m'' R'') : Go e m R e'' m'' R'' :=
  fun y L => (g y L).trans (h y L)

theorem out_done {al : Bool} {e : E} {d : Int} {p : List Bool} {b : Bool} {t : Int} {w : List Bool}
    (h : ∀ (m n : Nat) (R : Tape), (m : Int) + t = n + 2 → Out al e m (app p (cons b R)) (rep n [false] (app w R))) :
    Sound ⟨e, d, p, al⟩ b (.done (d + t) w) := by
  intro hz R m z ⟨f1, _⟩
  rw [app_zs', ← rep_add]
  exact h m _ R (by simp only at *; omega)

theorem below_out {al a} {d : Int} {m z : Nat} {V W : Tape} (h : XOut (below d a) V W) (hm : (m : Int) = d + 2 + z) :
    OutR al a m V (rep z [false] W) := by
  cases a with
  | zero => exact (h m z ⟨hm, by simp [below]⟩).weak
  | succ a => exact (h m z ⟨hm, by simp [below]⟩).weak

theorem below_outH {al a} {d : Int} {m z : Nat} {V : Tape} (h : XH (below d a) V) (hm : (m : Int) = d + 2 + z) :
    OutRH al a m V := by
  cases a with
  | zero => exact (h m z ⟨hm, by simp [below]⟩).weak
  | succ a => exact (h m z ⟨hm, by simp [below]⟩).weak

theorem act_ok (x : X) (b : Bool) : Sound x b (act x b) := by
  unfold act
  split
  · exact good_of_go (j := 0) (by simp) (.inr ⟨rfl, rfl⟩) fun m R => Go.refl _ _ _
  · exact good_of_go (j := 0) (by simp) (.inr ⟨rfl, rfl⟩) fun m R => Go.refl _ _ _
  · exact good_of_go (j := 0) (by simp) (.inr ⟨rfl, rfl⟩) fun m R => go_F10 _ m R
  · exact good_of_go (j := 0) (by simp) (.inr ⟨rfl, rfl⟩) fun m R => go_N10 _ m R
  · exact good_of_go (j := 1) (by simp) (.inl rfl) fun m R => go_F11 _ m R
  · refine out_done fun m n R h => ?_
    obtain rfl : m = n + 1 := by omega
    show Out _ _ _ _ (rep n [false] (cons true (app _ R)))
    rw [app_flat]
    exact out_N11 _ _ n R
  · exact good_of_go (j := 0) (by simp) (.inr ⟨rfl, rfl⟩) fun m R => go_F001 _ m R
  · exact good_of_go (j := 0) (by simp) (.inr ⟨rfl, rfl⟩) fun m R => go_N001 _ m R
  · rename_i e _ _
    intro R m z _ y L _
    cases e <;> exact halt_011 _ R
  · rename_i a d al
    refine ⟨fun R V W h k m z f => ?_, fun R h m z f => ?_, fun R V h k m z f => ?_⟩
    · exact out_F010 (h 1 0 ⟨rfl, by simp⟩) (below_out k (by have := f.1; simp only at *; omega))
    · exact outH_F010' (h 1 0 ⟨rfl, by simp⟩)
    · exact outH_F010 (h 1 0 ⟨rfl, by simp⟩) (below_outH (z := z) k (by have := f.1; simp only at *; omega))
  · exact good_of_go (j := 0) (by simp) (.inl rfl) fun m R => go_N010 m R
  · rename_i d
    constructor
    · intro R W h m z f
      obtain rfl := f.2 rfl
      have k := (((go_F11 0 0 _).trans (go_F11 0 1 _)).trans (go_F11 0 2 _)).out (al := true)
        (h 3 z ⟨by have := f.1; simp only at *; omega, by simp⟩).weak
      exact fun y L c => (alone R y L c).trans (k y L c)
    · intro R h m z f
      obtain rfl := f.2 rfl
      have k := (((go_F11 0 0 _).trans (go_F11 0 1 _)).trans (go_F11 0 2 _)).outH (al := true)
        (h 3 z ⟨by have := f.1; simp only at *; omega, by simp⟩).weak
      exact fun y L c => (alone R y L c).halts (k y L c)
  · refine out_done fun m n R h => ?_
    obtain rfl : m = n + 1 := by omega
    exact out_F0 _ n R
  · refine out_done fun m n R h => ?_
    obtain rfl : m = n := by omega
    exact out_F1 _ m R
  · rename_i a d al
    refine ⟨fun R V W h k m z f => ?_, fun R h m z f => ?_, fun R V h k m z f => ?_⟩
    · exact out_push (h 3 0 ⟨rfl, by simp⟩) (below_out k (by have := f.1; simp only at *; omega))
    · exact outH_push' (h 3 0 ⟨rfl, by simp⟩)
    · exact outH_push (h 3 0 ⟨rfl, by simp⟩) (below_outH (z := z) k (by have := f.1; simp only at *; omega))
  · rename_i d al
    have k : Sound ⟨.N 0, d, [false, false], al⟩ false (.done (d + 0) [true, true, true, true, true]) :=
      out_done fun m n R h => by
        obtain rfl : m = n + 2 := by omega
        exact out_N0 _ n R
    rwa [Int.add_zero] at k
  · refine out_done fun m n R h => ?_
    obtain rfl : m = n := by omega
    exact (go_N1000 m R).out (out_N11 _ 0 m _)
  · trivial

/-! ## Reading words -/

/-- A chain of elements, the first one reads first. -/
def COut : List X → Tape → Tape → Prop
  | [], R, W => R = W
  | x :: c, R, W => ∃ V, XOut x R V ∧ COut c V W

theorem COut.append {c c' : List X} {R W : Tape} (h : COut (c ++ c') R W) : ∃ V, COut c R V ∧ COut c' V W := by
  induction c generalizing R with
  | nil => exact ⟨R, rfl, h⟩
  | cons x c ih => obtain ⟨V, h1, h2⟩ := h; obtain ⟨U, h3, h4⟩ := ih h2; exact ⟨U, ⟨V, h1, h3⟩, h4⟩

/-- The result of reading a word: what was written and the elements that are left, or a halt. -/
inductive Res | ok (o : List Bool) (c : List X) | halt | bad
  deriving DecidableEq, Repr

/-- `x` reads the bits `u`.  A halt counts only when everything above has ended. -/
def feedX : Nat → X → List Bool → Res
  | _, x, [] => .ok [] [x]
  | 0, _, _ => .bad
  | f + 1, x, b :: u =>
    match act x b with
    | .put x' =>
      match feedX f (norm x') u with
      | .ok o c => .ok (zs (due x') ++ o) c
      | r => r
    | .done z w => if 0 ≤ z then .ok (zs z.toNat ++ (w ++ u)) [] else .bad
    | .halt => .halt
    | .bad => .bad
    | .push x' y =>
      match feedX f (norm x') u with
      | .halt => .halt
      | .bad => .bad
      | .ok v c =>
        match feedX f (norm y) (zs (due x') ++ v) with
        | .ok o c' => .ok (zs (due y) ++ o) (c ++ c')
        | .halt => if c.isEmpty then .halt else .bad
        | .bad => .bad

theorem norm_out {x : X} {R W : Tape} (h : XOut (norm x) R W) : XOut x R (app (zs (due x)) W) := early h
theorem norm_H {x : X} {R : Tape} (h : XH (norm x) R) : XH x R := earlyH h

/-- What `feedX` promises. -/
def Fed (x : X) (u : List Bool) : Res → Prop
  | .ok o c => ∀ R W, COut c R W → XOut x (app u R) (app o W)
  | .halt => ∀ R, XH x (app u R)
  | .bad => True

theorem feed_ok (f : Nat) : ∀ (x : X) (u : List Bool), Fed x u (feedX f x u) := by
  have nil : ∀ x : X, Fed x [] (.ok [] [x]) := by
    rintro x R W ⟨V, h, rfl⟩; exact h
  induction f with
  | zero =>
    intro x u
    cases u with
    | nil => exact nil x
    | cons b u => trivial
  | succ f ih =>
    intro x u
    cases u with
    | nil => exact nil x
    | cons b u =>
      have ha := act_ok x b
      unfold feedX
      split
      · rename_i x' e; rw [e] at ha
        have h1 := ih (norm x') u
        split
        · rename_i o c e1; rw [e1] at h1
          intro R W h
          rw [← app_app]
          exact ha.1 _ _ (norm_out (h1 R W h))
        · cases hr : feedX f (norm x') u with
          | ok o c => rename_i hh; exact absurd hr (hh o c)
          | halt => rw [hr] at h1; exact fun R => ha.2 _ (norm_H (h1 R))
          | bad => trivial
      · rename_i z w e; rw [e] at ha
        split
        · rename_i hz
          rintro R W rfl
          rw [← app_app, ← app_app]
          exact ha hz _
        · trivial
      · rename_i e; rw [e] at ha; exact fun R => ha _
      · trivial
      · rename_i x' y e; rw [e] at ha
        have h1 := ih (norm x') u
        split
        · rename_i e1; rw [e1] at h1; exact fun R => ha.2.1 _ (norm_H (h1 R))
        · trivial
        · rename_i v c e1; rw [e1] at h1
          have h2 := ih (norm y) (zs (due x') ++ v)
          split
          · rename_i o c' e2; rw [e2] at h2
            intro R W h
            obtain ⟨V, h3, h4⟩ := h.append
            rw [← app_app]
            refine ha.1 _ _ _ (norm_out (h1 R V h3)) (norm_out ?_)
            have := h2 V W h4
            rwa [← app_app] at this
          · rename_i e2; rw [e2] at h2
            split
            · rename_i hc
              obtain rfl : c = [] := by simpa using hc
              intro R
              refine ha.2.2 _ _ (norm_out (h1 R R rfl)) (norm_H ?_)
              have := h2 R
              rwa [← app_app] at this
            · trivial
          · trivial

/-! ## Rounds of the machine -/

/-- The start of a round. -/
def Start (W : Tape) : Config := ⟨cons true blank, W, .B⟩
def x0 : X := ⟨.F 0, -2, [], true⟩

theorem place_start (W : Tape) : place (.F 0) (blk 0 0 blank) W = Start W := by
  have b : cons false blank = blank := by funext n; cases n <;> rfl
  simp only [place, S, blk, rep_zero, rep_succ, app_cons, app_nil, b, Start]

/-- **One round.**  If `x0` reads `u` and ends with `o`, the machine goes from the word `u R` to the word `0 o R`. -/
theorem round_ok {f : Nat} {u o : List Bool} (h : feedX f x0 u = .ok o []) (R : Tape) :
    Rch (Start (app u R)) (Start (cons false (app o R))) := by
  have k := feed_ok f x0 u
  rw [h] at k
  have := k R R rfl 0 0 ⟨rfl, fun _ => rfl⟩ 0 blank fun _ => ⟨rfl, rfl⟩
  rw [← place_start]; exact this

theorem round_halts {f : Nat} {u : List Bool} (h : feedX f x0 u = .halt) (R : Tape) : Halts trans (Start (app u R)) := by
  have k := feed_ok f x0 u
  rw [h] at k
  have := k R 0 0 ⟨rfl, fun _ => rfl⟩ 0 blank fun _ => ⟨rfl, rfl⟩
  rw [← place_start]; exact this

end H103399
