import TM

/-!
# A long block of digits only counts the visits

For the three machines with the common table `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` (see `../README.md`). The head
visits the tape right of the seam from the left. A block of base-3 digits, lowest digit on the left, may start there, and
some tape `X` follows it. This file proves, for a block of any length `m` and any `X`:

* `nblock`: digits `1001 1000 1011`, visits in state `E`. If the block shows the number `v`, then `K` visits leave the
  number `(v + K) % 3^m`, and `X` has been visited exactly `(v + K) / 3^m` times, also in `E`.
* `pblock`: the same for the digits `0110 0010 1110` and visits in state `A`.
* `nblock_scale`, `pblock_scale`: so two blocks of different lengths have the same effect on `X` if the two quotients agree.
  This is why a filling of a block far too long to simulate can be studied on a short block.

For the first system `X` has to start with a digit: the top digit of the block. `top_look`, `top_zero` and `top_one` say
what a visit does to a top digit 2, in terms of the answers of the tape behind it.
-/

namespace Trio

open TM

inductive St where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- The common table. -/
def trans : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .R, .F)
  | .B, false => some (true, .L, .C)
  | .B, true => some (false, .L, .B)
  | .C, false => some (true, .R, .E)
  | .C, true => some (true, .L, .D)
  | .D, false => some (true, .R, .E)
  | .D, true => some (false, .L, .B)
  | .E, false => some (true, .R, .A)
  | .E, true => some (false, .R, .E)
  | .F, false => none
  | .F, true => some (false, .R, .C)

abbrev steps := TM.steps trans

/-- The head has just left `T` to the left, in state `q`: it stands on the nearest cell of `L`. -/
def onL (L T : Tape) (q : St) : Cfg St := ⟨tail L, cons (L 0) T, q⟩

/-- A visit: the head enters `X` in state `s` and leaves it to the left in state `q`, and `X` has become `Y`. -/
def Visit (s : St) (X Y : Tape) (q : St) : Prop := ∀ L, ∃ k, steps k ⟨L, X, s⟩ = some (onL L Y q)

/-- `n` steps of a relation. -/
inductive Iter (S : Tape → Tape → Prop) : Nat → Tape → Tape → Prop where
  | zero (X) : Iter S 0 X X
  | succ {n X Y Z} : Iter S n X Y → S Y Z → Iter S (n + 1) X Z

/-! ## The digits `1001 1000 1011`, visited in `E` -/

def nd : Nat → List Bool
  | 0 => [true, false, false, true]
  | 1 => [true, false, false, false]
  | _ => [true, false, true, true]

/-- `m` digits showing `v`, lowest first, in front of `X`. -/
def nblk : Nat → Nat → Tape → Tape
  | 0, _, X => X
  | m + 1, v, X => app (nd (v % 3)) (nblk m (v / 3) X)

/-- The tape starts with a digit. -/
def Digit (X : Tape) : Prop := ∃ d Z, X = app (nd d) Z

/-- One counting visit: into a tape that starts with a digit, in `E`, back in `C`. -/
def NSend (X Y : Tape) : Prop := Digit X ∧ Visit .E X Y .C

/-- A visit in `C` to a digit changes nothing and comes back in `D`. -/
theorem look {X : Tape} (h : Digit X) (L : Tape) : steps 1 ⟨L, X, .C⟩ = some (onL L X .D) := by
  obtain ⟨d, Z, rfl⟩ := h
  match d with
  | 0 => rfl
  | 1 => rfl
  | d + 2 => rfl

theorem n_zero (Z : Tape) : Visit .E (app (nd 0) Z) (app (nd 1) Z) .C := fun _ => ⟨7, rfl⟩
theorem n_one (Z : Tape) : Visit .E (app (nd 1) Z) (app (nd 2) Z) .C := fun _ => ⟨7, rfl⟩

/-- Top digit 2, and the tape behind it answers the visit in `C` with `B`: the digit stays 2. -/
theorem top_look {Z Y : Tape} (h : Visit .C Z Y .B) : Visit .E (app (nd 2) Z) (app (nd 2) Y) .C := by
  intro L
  obtain ⟨k, hk⟩ := h (app [false, true, true, false] L)
  have h1 : steps 4 ⟨L, app (nd 2) Z, .E⟩ = some ⟨app [false, true, true, false] L, Z, .C⟩ := rfl
  have h2 : steps 4 (onL (app [false, true, true, false] L) Y .B) = some (onL L (app (nd 2) Y) .C) := rfl
  exact ⟨_, steps_seq trans h1 (steps_seq trans hk h2)⟩

/-- Top digit 2, the visit in `C` is answered with `D`, and the visit in `E` that follows with `C`: the digit becomes 0. -/
theorem top_zero {Z Y W : Tape} (h : Visit .C Z Y .D) (h' : Visit .E Y W .C) :
    Visit .E (app (nd 2) Z) (app (nd 0) W) .C := by
  intro L
  obtain ⟨k, hk⟩ := h (app [false, true, true, false] L)
  obtain ⟨j, hj⟩ := h' (app [true, true, true, false] L)
  have h1 : steps 4 ⟨L, app (nd 2) Z, .E⟩ = some ⟨app [false, true, true, false] L, Z, .C⟩ := rfl
  have h2 : steps 1 (onL (app [false, true, true, false] L) Y .D) = some ⟨app [true, true, true, false] L, Y, .E⟩ := rfl
  have h3 : steps 4 (onL (app [true, true, true, false] L) W .C) = some (onL L (app (nd 0) W) .C) := rfl
  exact ⟨_, steps_seq trans h1 (steps_seq trans hk (steps_seq trans h2 (steps_seq trans hj h3)))⟩

/-- As `top_zero`, but the visit in `E` is answered with `B` or `D`: the digit becomes 1. -/
theorem top_one {Z Y W : Tape} {q : St} (hq : q = .B ∨ q = .D) (h : Visit .C Z Y .D) (h' : Visit .E Y W q) :
    Visit .E (app (nd 2) Z) (app (nd 1) W) .C := by
  intro L
  obtain ⟨k, hk⟩ := h (app [false, true, true, false] L)
  obtain ⟨j, hj⟩ := h' (app [true, true, true, false] L)
  have h1 : steps 4 ⟨L, app (nd 2) Z, .E⟩ = some ⟨app [false, true, true, false] L, Z, .C⟩ := rfl
  have h2 : steps 1 (onL (app [false, true, true, false] L) Y .D) = some ⟨app [true, true, true, false] L, Y, .E⟩ := rfl
  have h3 : steps 4 (onL (app [true, true, true, false] L) W q) = some (onL L (app (nd 1) W) .C) := by
    rcases hq with rfl | rfl <;> rfl
  exact ⟨_, steps_seq trans h1 (steps_seq trans hk (steps_seq trans h2 (steps_seq trans hj h3)))⟩

/-- One visit to a block that is not full adds 1. -/
theorem nblk_inc (m : Nat) : ∀ (v : Nat) (X : Tape), v + 1 < 3 ^ m → NSend (nblk m v X) (nblk m (v + 1) X) := by
  induction m with
  | zero => intro v X h; simp at h
  | succ m ih =>
    intro v X h
    have hp : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨⟨_, _, rfl⟩, ?_⟩
    show Visit .E (app (nd (v % 3)) (nblk m (v / 3) X)) (app (nd ((v + 1) % 3)) (nblk m ((v + 1) / 3) X)) .C
    rcases (by omega : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2) with h0 | h0 | h0
    · rw [h0, (by omega : (v + 1) % 3 = 1), (by omega : (v + 1) / 3 = v / 3)]; exact n_zero _
    · rw [h0, (by omega : (v + 1) % 3 = 2), (by omega : (v + 1) / 3 = v / 3)]; exact n_one _
    · rw [h0, (by omega : (v + 1) % 3 = 0), (by omega : (v + 1) / 3 = v / 3 + 1)]
      obtain ⟨hd, hv⟩ := ih (v / 3) X (by omega)
      exact top_zero (fun L => ⟨1, look hd L⟩) hv

/-- One visit to a full block of any length sets all its digits to 0 and visits the tape behind it once. -/
theorem nblk_full (m : Nat) : ∀ (v : Nat) (X Y : Tape), v + 1 = 3 ^ m → NSend X Y → NSend (nblk m v X) (nblk m 0 Y) := by
  induction m with
  | zero => intro v X Y _ h; exact h
  | succ m ih =>
    intro v X Y hv h
    have hp : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨⟨_, _, rfl⟩, ?_⟩
    show Visit .E (app (nd (v % 3)) (nblk m (v / 3) X)) (app (nd 0) (nblk m 0 Y)) .C
    obtain ⟨hd, hr⟩ := ih (v / 3) X Y (by omega) h
    rw [(by omega : v % 3 = 2)]
    exact top_zero (fun L => ⟨1, look hd L⟩) hr

/-! ## The digits `0110 0010 1110`, visited in `A` -/

def pd : Nat → List Bool
  | 0 => [false, true, true, false]
  | 1 => [false, false, true, false]
  | _ => [true, true, true, false]

def pblk : Nat → Nat → Tape → Tape
  | 0, _, X => X
  | m + 1, v, X => app (pd (v % 3)) (pblk m (v / 3) X)

/-- One counting visit: in state `A`, back in `B` or `D`. -/
def PSend (X Y : Tape) : Prop := ∀ L, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, X, .A⟩ = some (onL L Y q)

/-- A digit 2 lets the visit through and becomes 0. -/
theorem p_two {X Y : Tape} (h : PSend X Y) : PSend (app (pd 2) X) (app (pd 0) Y) := by
  intro L
  obtain ⟨k, q, hq, hk⟩ := h (app [true, false, true, true] L)
  have h1 : steps 6 ⟨L, app (pd 2) X, .A⟩ = some ⟨app [true, false, true, true] L, X, .A⟩ := rfl
  have h2 : steps 4 (onL (app [true, false, true, true] L) Y q) = some (onL L (app (pd 0) Y) .B) := by
    rcases hq with rfl | rfl <;> rfl
  exact ⟨_, .B, Or.inl rfl, steps_seq trans h1 (steps_seq trans hk h2)⟩

theorem pblk_inc (m : Nat) : ∀ (v : Nat) (X : Tape), v + 1 < 3 ^ m → PSend (pblk m v X) (pblk m (v + 1) X) := by
  induction m with
  | zero => intro v X h; simp at h
  | succ m ih =>
    intro v X h
    have hp : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    show PSend (app (pd (v % 3)) (pblk m (v / 3) X)) (app (pd ((v + 1) % 3)) (pblk m ((v + 1) / 3) X))
    rcases (by omega : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2) with h0 | h0 | h0
    · rw [h0, (by omega : (v + 1) % 3 = 1), (by omega : (v + 1) / 3 = v / 3)]; exact fun _ => ⟨3, .B, Or.inl rfl, rfl⟩
    · rw [h0, (by omega : (v + 1) % 3 = 2), (by omega : (v + 1) / 3 = v / 3)]; exact fun _ => ⟨3, .D, Or.inr rfl, rfl⟩
    · rw [h0, (by omega : (v + 1) % 3 = 0), (by omega : (v + 1) / 3 = v / 3 + 1)]; exact p_two (ih (v / 3) X (by omega))

theorem pblk_full (m : Nat) : ∀ (v : Nat) (X Y : Tape), v + 1 = 3 ^ m → PSend X Y → PSend (pblk m v X) (pblk m 0 Y) := by
  induction m with
  | zero => intro v X Y _ h; exact h
  | succ m ih =>
    intro v X Y hv h
    have hp : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    show PSend (app (pd (v % 3)) (pblk m (v / 3) X)) (app (pd 0) (pblk m 0 Y))
    rw [(by omega : v % 3 = 2)]
    exact p_two (ih (v / 3) X Y (by omega) h)

/-! ## Many visits -/

/-- Any block that adds 1 when it is not full, and when full turns to 0 with one visit to the tape behind it. -/
theorem many {S : Tape → Tape → Prop} {b : Nat → Tape → Tape} {M : Nat} (hM : 0 < M)
    (inc : ∀ v X, v + 1 < M → S (b v X) (b (v + 1) X))
    (full : ∀ v X Y, v + 1 = M → S X Y → S (b v X) (b 0 Y)) {v : Nat} (hv : v < M) :
    ∀ (K : Nat) (X Y : Tape), Iter S ((v + K) / M) X Y → Iter S K (b v X) (b ((v + K) % M) Y) := by
  intro K
  induction K with
  | zero =>
    intro X Y h
    rw [Nat.add_zero, Nat.div_eq_of_lt hv] at h
    cases h
    rw [Nat.add_zero, Nat.mod_eq_of_lt hv]; exact .zero _
  | succ K ih =>
    intro X Y h
    have hlt := Nat.mod_lt (v + K) hM
    have hdm := Nat.div_add_mod (v + K) M
    by_cases hc : (v + K) % M + 1 < M
    · have hq : (v + (K + 1)) / M = (v + K) / M := by
        rw [Nat.div_eq_iff hM]; constructor
        · have := Nat.mul_comm M ((v + K) / M); omega
        · have := Nat.mul_comm M ((v + K) / M); omega
      have hr : (v + (K + 1)) % M = (v + K) % M + 1 := by
        have := Nat.div_add_mod (v + (K + 1)) M; rw [hq] at this; omega
      rw [hq] at h; rw [hr]
      exact .succ (ih X Y h) (inc _ _ hc)
    · have hf : (v + K) % M + 1 = M := by omega
      have e : v + (K + 1) = M * ((v + K) / M + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      have hq : (v + (K + 1)) / M = (v + K) / M + 1 := by rw [e, Nat.mul_div_cancel_left _ hM]
      have hr : (v + (K + 1)) % M = 0 := by rw [e, Nat.mul_mod_right]
      rw [hq] at h; rw [hr]
      cases h with
      | succ h1 h2 => exact .succ (ih X _ h1) (full _ _ _ hf h2)

/-- **A block of `m` digits that shows `v`, after `K` visits**: it shows `(v + K) % 3^m`, and the tape behind it, which starts
with a digit, has had `(v + K) / 3^m` visits of the same kind. -/
theorem nblock {m v : Nat} (hv : v < 3 ^ m) (K : Nat) (X Y : Tape) (h : Iter NSend ((v + K) / 3 ^ m) X Y) :
    Iter NSend K (nblk m v X) (nblk m ((v + K) % 3 ^ m) Y) :=
  many (b := nblk m) (Nat.pow_pos (by decide)) (nblk_inc m) (nblk_full m) hv K X Y h

/-- The same for the other digits; here any tape may follow the block. -/
theorem pblock {m v : Nat} (hv : v < 3 ^ m) (K : Nat) (X Y : Tape) (h : Iter PSend ((v + K) / 3 ^ m) X Y) :
    Iter PSend K (pblk m v X) (pblk m ((v + K) % 3 ^ m) Y) :=
  many (b := pblk m) (Nat.pow_pos (by decide)) (pblk_inc m) (pblk_full m) hv K X Y h

/-- **Only the quotient matters**: a long and a short block have the same effect on the tape behind them. -/
theorem nblock_scale {m v K m' v' K' : Nat} (hv : v < 3 ^ m) (hv' : v' < 3 ^ m')
    (hq : (v + K) / 3 ^ m = (v' + K') / 3 ^ m') (X Y : Tape) (h : Iter NSend ((v' + K') / 3 ^ m') X Y) :
    Iter NSend K (nblk m v X) (nblk m ((v + K) % 3 ^ m) Y) ∧
    Iter NSend K' (nblk m' v' X) (nblk m' ((v' + K') % 3 ^ m') Y) :=
  ⟨nblock hv K X Y (hq ▸ h), nblock hv' K' X Y h⟩

theorem pblock_scale {m v K m' v' K' : Nat} (hv : v < 3 ^ m) (hv' : v' < 3 ^ m')
    (hq : (v + K) / 3 ^ m = (v' + K') / 3 ^ m') (X Y : Tape) (h : Iter PSend ((v' + K') / 3 ^ m') X Y) :
    Iter PSend K (pblk m v X) (pblk m ((v + K) % 3 ^ m) Y) ∧
    Iter PSend K' (pblk m' v' X) (pblk m' ((v' + K') % 3 ^ m') Y) :=
  ⟨pblock hv K X Y (hq ▸ h), pblock hv' K' X Y h⟩

/-! ## The three machines

Each machine is the common table with its states renamed, so every run above is a run of each of them. -/

/-- The table of a machine whose state `f q` acts as the state `q` of the common table. -/
def Renames (δ : St → Bool → Option (Bool × Dir × St)) (f : St → St) : Prop :=
  ∀ q b, δ (f q) b = (trans q b).map fun (w, d, s) => (w, d, f s)

def ren (f : St → St) (c : Cfg St) : Cfg St := ⟨c.l, c.r, f c.st⟩

theorem renamed_steps {δ : St → Bool → Option (Bool × Dir × St)} {f : St → St} (h : Renames δ f) (n : Nat) :
    ∀ c, TM.steps δ n (ren f c) = (steps n c).map (ren f) := by
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
    intro c
    have h1 : TM.step δ (ren f c) = (TM.step trans c).map (ren f) := by
      have e : δ (ren f c).st ((ren f c).r 0) = (trans c.st (c.r 0)).map fun (w, d, s) => (w, d, f s) := h c.st (c.r 0)
      unfold TM.step
      rw [e]
      rcases trans c.st (c.r 0) with _ | ⟨w, d, s⟩
      · rfl
      · cases d <;> rfl
    simp only [TM.steps]
    rw [h1]
    cases TM.step trans c with
    | none => rfl
    | some d => exact ih d

/-- `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` -/
def trans1 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .D)
  | .B, false => some (true, .R, .C)
  | .B, true => some (false, .R, .B)
  | .C, false => some (true, .R, .D)
  | .C, true => some (true, .R, .F)
  | .D, false => some (true, .L, .E)
  | .D, true => some (false, .L, .D)
  | .E, false => some (true, .R, .B)
  | .E, true => some (true, .L, .A)
  | .F, false => none
  | .F, true => some (false, .R, .E)

/-- `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` -/
def trans2 : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .R, .A)
  | .B, false => some (true, .R, .C)
  | .B, true => some (true, .R, .F)
  | .C, false => some (true, .L, .D)
  | .C, true => some (false, .L, .C)
  | .D, false => some (true, .R, .A)
  | .D, true => some (true, .L, .E)
  | .E, false => some (true, .R, .A)
  | .E, true => some (false, .L, .C)
  | .F, false => none
  | .F, true => some (false, .R, .D)

def names1 : St → St
  | .A => .C | .B => .D | .C => .E | .D => .A | .E => .B | .F => .F

def names2 : St → St
  | .A => .B | .B => .C | .C => .D | .D => .E | .E => .A | .F => .F

theorem renames1 : Renames trans1 names1 := by intro q b; cases q <;> cases b <;> rfl
theorem renames2 : Renames trans2 names2 := by intro q b; cases q <;> cases b <;> rfl

end Trio
