import TM.Basic

/-!
# Two odometers whose digits multiply, with jumps

For the twins 1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC--- and 1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---.  Google DeepMind
(google-deepmind/cryptids, OdometerReduction) showed that their run is one of a *word* on the right of the head and a
*stack* of tokens on its left.  `Rules` lists the step rules with exact step counts; each machine's own file proves them.

A **visit** to a stack `l` (`Visit l l' c`) starts with the head in state C at the top token and ends to the right of the
stack, which is then `l'`, after `c` steps, with the word unchanged.  `Vn n l l' c` is `n` visits one after the other.

* `digits_z`, `digits_o`: the tokens `z` and `o` are a binary digit; two visits to it pass one visit on.
* `block`: **m tokens `d` above a `z` stay as they are, and one visit to them passes `K m` visits on** (2, 7, 24, 82, ...).
* `vis`: a program that makes `n` visits at once by these rules, and `vis_sound`, that it is right.
* `follow`: follows the machine with them; `follow_sound`: if it says so, the machine makes at least `N` steps.
* `not_halts_of_visits`: **a halt needs a visit that empties the stack on a word that begins 011.**
-/

namespace TM.Multiplier

variable {Q : Type}

/-- The tokens. In DeepMind's names `z o d q` are L0, L1, L2 and L4. -/
inductive Tok where
  | z | o | d | q
  deriving DecidableEq, Repr

open Tok

/-- A token in front of the tape on the left of the head, nearest cell first. -/
def put : Tok → Tape → Tape
  | z => app [false, false, true, false]
  | o => app [true, false, true, false]
  | d => app [true, true, false]
  | q => app [false, true, false]

/-- The stack, top token first, ends with a 1 on blank tape. -/
def toks : List Tok → Tape
  | [] => cons true blank
  | t :: s => put t (toks s)

/-- The head at the first cell of the word, `1 0` and the stack on its left. -/
def rd (q : Q) (l w : Tape) : Cfg Q := ⟨app [true, false] l, w, q⟩

/-- The head at the first cell of the stack, the word on its right. -/
def vt (q : Q) (l w : Tape) : Cfg Q := ⟨tail l, cons (l 0) w, q⟩

variable (δ : Q → Bool → Option (Bool × Dir × Q))

/-- The step rules both twins have; `B` reads the word, `C` visits the stack. -/
structure Rules (B C : Q) : Prop where
  r0 : ∀ l w, steps δ 5 (rd B l (app [false] w)) = some (vt C l (app [true, false, true] w))
  r11 : ∀ l w, steps δ 7 (rd B l (app [true, true] w)) = some (vt C l (app [true, false, false, false] w))
  r100 : ∀ l w, steps δ 7 (rd B l (app [true, false, false] w)) = some (rd B (put d l) w)
  r1010 : ∀ l w, steps δ 4 (rd B l (app [true, false, true, false] w)) = some (rd B (put z l) w)
  end_ : ∀ w, steps δ 7 (vt C (cons true blank) w) = some (rd B (cons true blank) w)
  z10 : ∀ l w, steps δ 3 (vt C (put z l) (app [true, false] w)) = some (rd B (put o l) w)
  z00 : ∀ l w, steps δ 9 (vt C (put z l) (app [false, false] w)) = some (rd B (put o l) w)
  o1 : ∀ l w, steps δ 8 (vt C (put o l) (app [true, false] w)) = some (vt C l (app [true, false, true, false, true, false] w))
  o0 : ∀ l w, steps δ 3 (vt C (put o l) (app [false] w)) = some (rd B l (app [false, false, false] w))
  d_ : ∀ l w, steps δ 3 (vt C (put d l) w) = some (vt C l (app [false, false, false] w))
  q10 : ∀ l w, steps δ 3 (vt C (put q l) (app [true, false] w)) = some (rd B (put d l) w)
  q00 : ∀ l w, steps δ 9 (vt C (put q l) (app [false, false] w)) = some (rd B (put d l) w)
  q01 : ∀ l w, steps δ 2 (vt C (put q l) (app [false, true] w)) = some (rd B l (app [true, false, true] w))

variable (B C : Q)

/-- One visit turns the stack `l` into `l'` in `c` steps and leaves the word alone. -/
def Visit (l l' : Tape) (c : Nat) : Prop := ∀ w, steps δ c (vt C l (app [true, false] w)) = some (rd B l' w)

/-- `n` visits, `c` steps in all of them together. -/
inductive Vn : Nat → Tape → Tape → Nat → Prop
  | zero (l : Tape) : Vn 0 l l 0
  | succ {n : Nat} {l l₁ l₂ : Tape} {a b : Nat} : Visit δ B C l l₁ a → Vn n l₁ l₂ b → Vn (n + 1) l l₂ (a + b)

variable {δ} {B C}

theorem Vn.cast {n n' : Nat} {l l' : Tape} {c c' : Nat} (h : Vn δ B C n l l' c) (hn : n = n') (hc : c = c') :
    Vn δ B C n' l l' c' := by subst hn; subst hc; exact h

theorem Visit.cast {l l' : Tape} {c c' : Nat} (h : Visit δ B C l l' c) (hc : c = c') : Visit δ B C l l' c' := by
  subst hc; exact h

theorem Vn.one {l l' : Tape} {c : Nat} : Vn δ B C 1 l l' c ↔ Visit δ B C l l' c := by
  constructor
  · intro h
    cases h with
    | succ h t => cases t; exact h
  · exact fun h => .succ h (.zero _)

theorem Vn.add {n m : Nat} {l l₁ l₂ : Tape} {a b : Nat} (h : Vn δ B C n l l₁ a) (h' : Vn δ B C m l₁ l₂ b) :
    Vn δ B C (n + m) l l₂ (a + b) := by
  induction h with
  | zero => exact h'.cast (by omega) (by omega)
  | succ v _ ih => exact (Vn.succ v (ih h')).cast (by omega) (by omega)

theorem Vn.split {m : Nat} {l₂ : Tape} : ∀ (n : Nat) {l : Tape} {c : Nat}, Vn δ B C (n + m) l l₂ c →
    ∃ l₁ a b, Vn δ B C n l l₁ a ∧ Vn δ B C m l₁ l₂ b ∧ c = a + b
  | 0, l, c, h => ⟨l, 0, c, .zero l, h.cast (by omega) rfl, by omega⟩
  | n + 1, l, c, h => by
    have h := h.cast (show n + 1 + m = (n + m) + 1 by omega) rfl
    cases h with
    | succ v t =>
      obtain ⟨l₁, a, b, h₁, h₂, e⟩ := Vn.split n t
      exact ⟨l₁, _, b, .succ v h₁, h₂, by omega⟩

/-! ## One token -/

theorem visit_z (R : Rules δ B C) (l : Tape) : Visit δ B C (put z l) (put o l) 3 := R.z10 l

theorem visit_q (R : Rules δ B C) (l : Tape) : Visit δ B C (put q l) (put d l) 3 := R.q10 l

theorem visit_o (R : Rules δ B C) {l l' : Tape} {c : Nat} (h : Visit δ B C l l' c) :
    Visit δ B C (put o l) (put z l') (12 + c) := fun w =>
  steps_congr δ (by omega) (steps_seq δ (R.o1 l w) (steps_seq δ (h (app [true, false, true, false] w)) (R.r1010 l' w)))

/-- An even number of visits to the digit 0. -/
theorem pairs (R : Rules δ B C) : ∀ (n : Nat) {l l' : Tape} {c : Nat}, Vn δ B C n l l' c →
    Vn δ B C (2 * n) (put z l) (put z l') (15 * n + c)
  | 0, _, _, _, h => by cases h; exact .zero _
  | n + 1, _, _, _, h => by
    cases h with
    | succ v t => exact (Vn.succ (visit_z R _) (Vn.succ (visit_o R v) (pairs R n t))).cast (by omega) (by omega)

/-- The digit a count `n` leaves in a digit. -/
def dig (n : Nat) : Tok := if n % 2 = 1 then o else z

/-- **`n` visits to the digit 0** pass `n / 2` on. -/
theorem digits_z (R : Rules δ B C) (n : Nat) {l l' : Tape} {c : Nat} (h : Vn δ B C (n / 2) l l' c) :
    Vn δ B C n (put z l) (put (dig n) l') (12 * (n / 2) + 3 * (n - n / 2) + c) := by
  have p := pairs R _ h
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · simp only [dig, e]
    exact p.cast (by omega) (by omega)
  · simp only [dig, e]
    exact (p.add (Vn.one.2 (visit_z R l'))).cast (by omega) (by omega)

/-- **`n` visits to the digit 1** pass `(n + 1) / 2` on. -/
theorem digits_o (R : Rules δ B C) (n : Nat) {l l' : Tape} {c : Nat} (h : Vn δ B C ((n + 1) / 2) l l' c) :
    Vn δ B C n (put o l) (put (dig (n + 1)) l') (12 * ((n + 1) / 2) + 3 * (n - (n + 1) / 2) + c) := by
  cases n with
  | zero => cases h; exact .zero _
  | succ n =>
    have h := h.cast (show (n + 1 + 1) / 2 = n / 2 + 1 by omega) rfl
    cases h with
    | succ v t =>
      have p := digits_z R n t
      have e : dig (n + 1 + 1) = dig n := by simp only [dig, show (n + 1 + 1) % 2 = n % 2 by omega]
      rw [e]
      exact (Vn.succ (visit_o R v) p).cast rfl (by omega)

/-! ## A row of `d` -/

/-- `m` tokens `d` on top. -/
def ds : Nat → Tape → Tape
  | 0, l => l
  | m + 1, l => put d (ds m l)

/-- `0^n 1 0` in front of the word. -/
def zs : Nat → Tape → Tape
  | 0, w => app [true, false] w
  | n + 1, w => cons false (zs n w)

theorem zs3 (n : Nat) (w : Tape) : app [false, false, false] (zs n w) = zs (n + 3) w := rfl

/-- The head goes down through the row. -/
theorem pass (R : Rules δ B C) (l w : Tape) : ∀ (m n : Nat),
    steps δ (3 * m) (vt C (ds m l) (zs n w)) = some (vt C l (zs (3 * m + n) w))
  | 0, n => by simp [ds]
  | m + 1, n => by
    have h := steps_seq δ (R.d_ (ds m l) (zs n w)) (pass R l w m (n + 3))
    rw [show 3 * (m + 1) + n = 3 * m + (n + 3) by omega]
    exact steps_congr δ (by omega) h

/-- Reading `0^(3 k + 1) 1 0` turns the stack `s` into `t`. -/
def Climb (δ : Q → Bool → Option (Bool × Dir × Q)) (B : Q) (k : Nat) (s t : Tape) (c : Nat) : Prop :=
  ∀ w, steps δ c (rd B s (zs (3 * k + 1) w)) = some (rd B t w)

theorem climb_base (R : Rules δ B C) {s s₁ s₂ s₃ : Tape} {a b c : Nat} (h₁ : Visit δ B C s s₁ a)
    (h₂ : Visit δ B C s₁ s₂ b) (h₃ : Visit δ B C s₂ s₃ c) : Climb δ B 0 s (put d s₃) (24 + a + b + c) := fun w =>
  steps_congr δ (by omega)
    (steps_seq δ (R.r0 s (app [true, false] w)) (steps_seq δ (h₁ (app [true, true, false] w))
      (steps_seq δ (R.r11 s₁ (app [false] w)) (steps_seq δ (h₂ (app [false, false, false] w))
        (steps_seq δ (R.r0 s₂ (app [false, false] w)) (steps_seq δ (h₃ (app [true, false, false] w)) (R.r100 s₃ w)))))))

theorem climb_step (R : Rules δ B C) {k : Nat} {s s₁ t : Tape} {a b : Nat} (h : Visit δ B C s s₁ a)
    (h' : Climb δ B k (put d s₁) t b) : Climb δ B (k + 1) s t (12 + a + b) := fun w =>
  steps_congr δ (by omega)
    (steps_seq δ (R.r0 s (zs (3 * k + 3) w)) (steps_seq δ (h (app [true] (zs (3 * k + 3) w)))
      (steps_seq δ (R.r100 s₁ (zs (3 * k + 1) w)) (h' w))))

/-- Reading `0^(3 k + 2) 1 0` turns the stack `s` into `t`. -/
def ClimbO (δ : Q → Bool → Option (Bool × Dir × Q)) (B : Q) (k : Nat) (s t : Tape) (c : Nat) : Prop :=
  ∀ w, steps δ c (rd B s (zs (3 * k + 2) w)) = some (rd B t w)

theorem climbO_base (R : Rules δ B C) {s s₁ : Tape} {a : Nat} (h : Visit δ B C s s₁ a) :
    ClimbO δ B 0 s (put z s₁) (9 + a) := fun w =>
  steps_congr δ (by omega)
    (steps_seq δ (R.r0 s (zs 1 w)) (steps_seq δ (h (app [true] (zs 1 w))) (R.r1010 s₁ w)))

theorem climbO_step (R : Rules δ B C) {k : Nat} {s s₁ t : Tape} {a b : Nat} (h : Visit δ B C s s₁ a)
    (h' : ClimbO δ B k (put d s₁) t b) : ClimbO δ B (k + 1) s t (12 + a + b) := fun w =>
  steps_congr δ (by omega)
    (steps_seq δ (R.r0 s (zs (3 * k + 4) w)) (steps_seq δ (h (app [true] (zs (3 * k + 4) w)))
      (steps_seq δ (R.r100 s₁ (zs (3 * k + 2) w)) (h' w))))

theorem visit_dz (R : Rules δ B C) {m : Nat} {l t : Tape} {c : Nat} (h : Climb δ B m (put o l) t c) :
    Visit δ B C (ds (m + 1) (put z l)) t (3 * m + 12 + c) := fun w =>
  steps_congr δ (by omega)
    (steps_seq δ (pass R (put z l) w (m + 1) 0) (steps_seq δ (R.z00 l (zs (3 * m + 1) w)) (h w)))

theorem visit_dq (R : Rules δ B C) {m : Nat} {l t : Tape} {c : Nat} (h : Climb δ B m (put d l) t c) :
    Visit δ B C (ds (m + 1) (put q l)) t (3 * m + 12 + c) := fun w =>
  steps_congr δ (by omega)
    (steps_seq δ (pass R (put q l) w (m + 1) 0) (steps_seq δ (R.q00 l (zs (3 * m + 1) w)) (h w)))

theorem visit_do (R : Rules δ B C) {m : Nat} {l t : Tape} {c : Nat} (h : ClimbO δ B (m + 1) l t c) :
    Visit δ B C (ds (m + 1) (put o l)) t (3 * m + 6 + c) := fun w =>
  steps_congr δ (by omega)
    (steps_seq δ (pass R (put o l) w (m + 1) 0) (steps_seq δ (R.o0 l (zs (3 * m + 2) w)) (h w)))

/-- For a row of `m + 1` tokens `d` above a `z`: the visits one visit passes on, its own steps, and the sums of both
over the shorter rows. -/
structure Row where
  k : Nat
  s : Nat
  ks : Nat
  ss : Nat

def row : Nat → Row
  | 0 => ⟨2, 63, 0, 0⟩
  | m + 1 => let r := row m; ⟨1 + r.ks + 3 * r.k, 3 * m + 63 + r.ss + 3 * r.s, r.ks + r.k, r.ss + (12 + r.s)⟩

/-- Visits passed on by a row of `m + 1`. -/
abbrev K (m : Nat) : Nat := (row m).k
/-- Steps of the row itself. -/
abbrev S (m : Nat) : Nat := (row m).s

example : (List.range 5).map K = [2, 7, 24, 82, 280] := by decide

/-- What the row law says for one length. -/
def Block (δ : Q → Bool → Option (Bool × Dir × Q)) (B C : Q) (m : Nat) : Prop := ∀ {l l' : Tape} {c : Nat},
  Vn δ B C (K m) l l' c → Visit δ B C (ds (m + 1) (put z l)) (ds (m + 1) (put z l')) (c + S m)

theorem climb_blocks (R : Rules δ B C) : ∀ (k j : Nat), (∀ i, i ≤ j + k → Block δ B C i) →
    ∀ {n x : Nat} {l l' : Tape} {c : Nat}, n + (row j).ks = (row (j + k)).ks + 3 * K (j + k) →
      x + (row j).ss = (row (j + k)).ss + 24 + 3 * S (j + k) → Vn δ B C n l l' c →
      Climb δ B k (ds (j + 1) (put z l)) (ds (j + k + 2) (put z l')) (c + x)
  | 0, j, H, n, x, l, l', c, hn, hx, h => by
    simp only [Nat.add_zero] at hn hx H ⊢
    obtain ⟨l₁, a, _, h₁, h', rfl⟩ := Vn.split (K j) (m := K j + K j) (h.cast (by omega) rfl)
    obtain ⟨l₂, b, e, h₂, h₃, rfl⟩ := Vn.split (K j) h'
    have t := climb_base R (H j (Nat.le_refl _) h₁) (H j (Nat.le_refl _) h₂) (H j (Nat.le_refl _) h₃)
    intro w
    exact steps_congr δ (by omega) (t w)
  | k + 1, j, H, n, x, l, l', c, hn, hx, h => by
    have mono : ∀ (i d : Nat), (row i).ks ≤ (row (i + d)).ks ∧ (row i).ss ≤ (row (i + d)).ss := by
      intro i d
      induction d with
      | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | succ d ih =>
        have e1 : (row (i + (d + 1))).ks = (row (i + d)).ks + (row (i + d)).k := rfl
        have e2 : (row (i + (d + 1))).ss = (row (i + d)).ss + (12 + (row (i + d)).s) := rfl
        omega
    have e1 : (row (j + 1)).ks = (row j).ks + (row j).k := rfl
    have e2 : (row (j + 1)).ss = (row j).ss + (12 + (row j).s) := rfl
    have e3 : j + (k + 1) = j + 1 + k := by omega
    have m := mono (j + 1) k
    rw [e3] at hn hx H ⊢
    obtain ⟨n', rfl⟩ : ∃ n', n = K j + n' := ⟨n - K j, by simp only [K] at *; omega⟩
    obtain ⟨x', rfl⟩ : ∃ x', x = 12 + S j + x' := ⟨x - (12 + S j), by simp only [S] at *; omega⟩
    obtain ⟨l₁, a, b, h₁, h₂, rfl⟩ := Vn.split (K j) h
    have t := climb_step R (H j (by omega) h₁)
      (climb_blocks R k (j + 1) H (n := n') (x := x') (by simp only [K] at *; omega) (by simp only [S] at *; omega) h₂)
    intro w
    exact steps_congr δ (by omega) (t w)

/-- **The row law**: `m + 1` tokens `d` above a `z` stay as they are, and one visit passes `K m` visits on. -/
theorem block (R : Rules δ B C) (m : Nat) : Block δ B C m := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro l l' c h
    match m, ih, h with
    | 0, _, h =>
      obtain ⟨l₁, a, b, h₁, h₂, rfl⟩ := Vn.split 1 (m := 1) h
      have t := climb_base R (visit_o R (Vn.one.1 h₁)) (visit_z R l₁) (visit_o R (Vn.one.1 h₂))
      exact (visit_dz R t).cast (by simp only [S, row]; omega)
    | m + 1, ih, h =>
      have e : K (m + 1) = 1 + ((row m).ks + 3 * K m) := by simp only [K, row]; omega
      obtain ⟨l₁, a, b, h₁, h₂, rfl⟩ := Vn.split 1 (h.cast e rfl)
      have t := climb_blocks R m 0 (fun i hi => ih i (by omega)) (n := (row m).ks + 3 * K m)
        (x := (row m).ss + 24 + 3 * S m) (by simp [row]) (by simp [row]) h₂
      simp only [Nat.zero_add] at t
      exact (visit_dz R (climb_step R (visit_o R (Vn.one.1 h₁)) t)).cast (by simp only [S, row]; omega)

/-- `n` visits to a row. -/
theorem blocks (R : Rules δ B C) (m : Nat) : ∀ (n : Nat) {l l' : Tape} {c : Nat}, Vn δ B C (n * K m) l l' c →
    Vn δ B C n (ds (m + 1) (put z l)) (ds (m + 1) (put z l')) (n * S m + c)
  | 0, _, _, _, h => by
    have h := h.cast (Nat.zero_mul _) rfl
    cases h
    exact (Vn.zero _).cast rfl (by simp)
  | n + 1, _, _, _, h => by
    obtain ⟨l₁, a, b, h₁, h₂, rfl⟩ := Vn.split (K m) (h.cast (show _ = K m + n * K m by rw [Nat.succ_mul]; omega) rfl)
    exact (Vn.succ (block R m h₁) (blocks R m n h₂)).cast rfl (by rw [Nat.succ_mul]; omega)

/-! ## The program -/

/-- The row of `d` on top of a stack: its length and the rest. -/
def cut : List Tok → Nat × List Tok
  | d :: s => let (m, r) := cut s; (m + 1, r)
  | s => (0, s)

def dl : Nat → List Tok → List Tok
  | 0, s => s
  | m + 1, s => d :: dl m s

theorem toks_dl (s : List Tok) : ∀ m, toks (dl m s) = ds m (toks s)
  | 0 => rfl
  | m + 1 => by simp only [dl, ds, toks, toks_dl s m]

theorem cut_eq : ∀ s : List Tok, s = dl (cut s).1 (cut s).2
  | [] => rfl
  | z :: _ => rfl
  | o :: _ => rfl
  | q :: _ => rfl
  | d :: s => by
    show d :: s = d :: dl (cut s).1 (cut s).2
    rw [← cut_eq s]

/-- `Climb` as a program; `v` makes one visit. -/
def climb (v : List Tok → Option (List Tok × Nat)) : Nat → List Tok → Option (List Tok × Nat)
  | 0, s =>
    match v s with
    | none => none
    | some (s₁, a) =>
      match v s₁ with
      | none => none
      | some (s₂, b) =>
        match v s₂ with
        | none => none
        | some (s₃, c) => some (d :: s₃, 24 + a + b + c)
  | k + 1, s =>
    match v s with
    | none => none
    | some (s₁, a) =>
      match climb v k (d :: s₁) with
      | none => none
      | some (t, b) => some (t, 12 + a + b)

/-- `ClimbO` as a program. -/
def climbO (v : List Tok → Option (List Tok × Nat)) : Nat → List Tok → Option (List Tok × Nat)
  | 0, s =>
    match v s with
    | none => none
    | some (s₁, a) => some (z :: s₁, 9 + a)
  | k + 1, s =>
    match v s with
    | none => none
    | some (s₁, a) =>
      match climbO v k (d :: s₁) with
      | none => none
      | some (t, b) => some (t, 12 + a + b)

/-- `n` visits at once: the new stack and the steps; `none` if one runs off the left end (or the fuel is used up). -/
def vis : Nat → Nat → List Tok → Option (List Tok × Nat)
  | 0, _, _ => none
  | f + 1, n, s =>
    if n = 0 then some (s, 0) else
    match s with
    | [] => none
    | z :: l =>
      match vis f (n / 2) l with
      | none => none
      | some (l', c) => some (dig n :: l', 12 * (n / 2) + 3 * (n - n / 2) + c)
    | o :: l =>
      match vis f ((n + 1) / 2) l with
      | none => none
      | some (l', c) => some (dig (n + 1) :: l', 12 * ((n + 1) / 2) + 3 * (n - (n + 1) / 2) + c)
    | q :: l =>
      match vis f (n - 1) (d :: l) with
      | none => none
      | some (l', c) => some (l', 3 + c)
    | d :: l =>
      match cut l with
      | (m, z :: r) =>
        let w := row m
        match vis f (n * w.k) r with
        | none => none
        | some (r', c) => some (dl (m + 1) (z :: r'), n * w.s + c)
      | (m, o :: r) =>
        match climbO (vis f 1) (m + 1) r with
        | none => none
        | some (t, a) =>
          match vis f (n - 1) t with
          | none => none
          | some (t', c) => some (t', 3 * m + 6 + a + c)
      | (m, q :: r) =>
        match climb (vis f 1) m (d :: r) with
        | none => none
        | some (t, a) =>
          match vis f (n - 1) t with
          | none => none
          | some (t', c) => some (t', 3 * m + 12 + a + c)
      | _ => none

theorem climb_sound (R : Rules δ B C) {v : List Tok → Option (List Tok × Nat)}
    (hv : ∀ {s t c}, v s = some (t, c) → Visit δ B C (toks s) (toks t) c) :
    ∀ (k : Nat) {s t : List Tok} {c : Nat}, climb v k s = some (t, c) → Climb δ B k (toks s) (toks t) c
  | 0, s, t, c, h => by
    simp only [climb] at h
    split at h; · cases h
    next s₁ a e₁ =>
    split at h; · cases h
    next s₂ b e₂ =>
    split at h; · cases h
    next s₃ c e₃ =>
    cases h
    exact climb_base R (hv e₁) (hv e₂) (hv e₃)
  | k + 1, s, t, c, h => by
    simp only [climb] at h
    split at h; · cases h
    next s₁ a e₁ =>
    split at h; · cases h
    next t b e₂ =>
    cases h
    exact climb_step R (hv e₁) (climb_sound R hv k e₂)

theorem climbO_sound (R : Rules δ B C) {v : List Tok → Option (List Tok × Nat)}
    (hv : ∀ {s t c}, v s = some (t, c) → Visit δ B C (toks s) (toks t) c) :
    ∀ (k : Nat) {s t : List Tok} {c : Nat}, climbO v k s = some (t, c) → ClimbO δ B k (toks s) (toks t) c
  | 0, s, t, c, h => by
    simp only [climbO] at h
    split at h; · cases h
    next s₁ a e₁ =>
    cases h
    exact climbO_base R (hv e₁)
  | k + 1, s, t, c, h => by
    simp only [climbO] at h
    split at h; · cases h
    next s₁ a e₁ =>
    split at h; · cases h
    next t b e₂ =>
    cases h
    exact climbO_step R (hv e₁) (climbO_sound R hv k e₂)

/-- **The program is right.** -/
theorem vis_sound (R : Rules δ B C) : ∀ (f : Nat) {n : Nat} {s t : List Tok} {c : Nat}, vis f n s = some (t, c) →
    Vn δ B C n (toks s) (toks t) c := by
  intro f
  induction f with
  | zero => intro n s t c h; cases h
  | succ f ih =>
    intro n s t c h
    have v1 : ∀ {s t c}, vis f 1 s = some (t, c) → Visit δ B C (toks s) (toks t) c := fun h => Vn.one.1 (ih h)
    simp only [vis] at h
    split at h
    · next e => cases h; subst e; exact .zero _
    next hn =>
    split at h
    · cases h
    · split at h; · cases h
      next l' c e =>
      cases h
      exact digits_z R n (ih e)
    · split at h; · cases h
      next l' c e =>
      cases h
      exact digits_o R n (ih e)
    · split at h; · cases h
      next l' c e =>
      cases h
      exact (Vn.succ (visit_q R _) (ih e)).cast (by omega) rfl
    · next l =>
      have hl := cut_eq l
      split at h
      · next m r e =>
        rw [e] at hl
        split at h; · cases h
        next r' c e' =>
        cases h
        have := blocks R m n (ih e')
        rw [hl]
        show Vn δ B C n (put d (toks (dl m (z :: r)))) _ _
        rw [toks_dl, toks_dl]
        exact this
      · next m r e =>
        rw [e] at hl
        split at h; · cases h
        next t a e₁ =>
        split at h; · cases h
        next t' c e₂ =>
        cases h
        rw [hl]
        show Vn δ B C n (put d (toks (dl m (o :: r)))) _ _
        rw [toks_dl]
        exact (Vn.succ (visit_do R (climbO_sound R v1 _ e₁)) (ih e₂)).cast (by omega) rfl
      · next m r e =>
        rw [e] at hl
        split at h; · cases h
        next t a e₁ =>
        split at h; · cases h
        next t' c e₂ =>
        cases h
        rw [hl]
        show Vn δ B C n (put d (toks (dl m (q :: r)))) _ _
        rw [toks_dl]
        exact (Vn.succ (visit_dq R (climb_sound R v1 _ e₁)) (ih e₂)).cast (by omega) rfl
      · cases h

/-! ## The whole run -/

/-- What the head is doing: reading the word, visiting the stack, or (one twin only) reading in its second mode. -/
inductive Mode where
  | rd | vt | alt
  deriving DecidableEq, Repr

structure State where
  mode : Mode
  stack : List Tok
  word : List Bool

/-- The configuration a state stands for. -/
def State.cfg (B C D : Q) (s : State) : Cfg Q :=
  match s.mode with
  | .rd => Multiplier.rd B (toks s.stack) (app s.word blank)
  | .vt => Multiplier.vt C (toks s.stack) (app s.word blank)
  | .alt => Multiplier.rd D (toks s.stack) (app s.word blank)

/-- What happens on the word `1011`, where the twins differ. -/
inductive Twin (δ : Q → Bool → Option (Bool × Dir × Q)) (B D : Q) : Bool → Prop
  | alt (h1 : ∀ l w, steps δ 4 (rd B l (app [true, false, true, true] w)) = some (rd D (put z l) w))
      (h00 : ∀ l w, steps δ 2 (rd D l (app [false, false] w)) = some (rd B l (app [false, false] w)))
      (h010 : ∀ l w, steps δ 3 (rd D l (app [false, true, false] w)) = some (rd B (put q l) w))
      (h011 : ∀ l w, steps δ 3 (rd D l (app [false, true, true] w)) = some (rd D (put q l) w)) : Twin δ B D true
  | push (h : ∀ l w, steps δ 12 (rd B l (app [true, false, true, true, false] w)) =
      some (rd B (put o l) (app [false] w))) : Twin δ B D false

/-- One visit if it can be made at once, otherwise its first part. -/
def enter (f : Nat) (s : List Tok) (w : List Bool) (c : Nat) : State × Nat :=
  match vis f 1 s with
  | some (s', b) => (⟨.rd, s', w⟩, c + b)
  | none => (⟨.vt, s, true :: false :: w⟩, c)

/-- One rule or jump; `none` when none fits (the machine may halt there). -/
def next (tw : Bool) (f : Nat) : State → Option (State × Nat)
  | ⟨.rd, s, false :: w⟩ => some (enter f s (true :: w) 5)
  | ⟨.rd, s, true :: true :: w⟩ => some (enter f s (false :: false :: w) 7)
  | ⟨.rd, s, true :: false :: false :: w⟩ => some (⟨.rd, d :: s, w⟩, 7)
  | ⟨.rd, s, true :: false :: true :: false :: w⟩ => some (⟨.rd, z :: s, w⟩, 4)
  | ⟨.rd, s, true :: false :: true :: true :: w⟩ =>
    if tw then some (⟨.alt, z :: s, w⟩, 4) else
      match w with
      | false :: w => some (⟨.rd, o :: s, false :: w⟩, 12)
      | _ => none
  | ⟨.alt, s, false :: false :: w⟩ => if tw then some (⟨.rd, s, false :: false :: w⟩, 2) else none
  | ⟨.alt, s, false :: true :: false :: w⟩ => if tw then some (⟨.rd, q :: s, w⟩, 3) else none
  | ⟨.alt, s, false :: true :: true :: w⟩ => if tw then some (⟨.alt, q :: s, w⟩, 3) else none
  | ⟨.vt, [], w⟩ => some (⟨.rd, [], w⟩, 7)
  | ⟨.vt, d :: s, w⟩ => some (⟨.vt, s, false :: false :: false :: w⟩, 3)
  | ⟨.vt, z :: s, true :: false :: w⟩ => some (⟨.rd, o :: s, w⟩, 3)
  | ⟨.vt, z :: s, false :: false :: w⟩ => some (⟨.rd, o :: s, w⟩, 9)
  | ⟨.vt, o :: s, true :: false :: w⟩ => some (⟨.vt, s, true :: false :: true :: false :: true :: false :: w⟩, 8)
  | ⟨.vt, o :: s, false :: w⟩ => some (⟨.rd, s, false :: false :: false :: w⟩, 3)
  | ⟨.vt, q :: s, true :: false :: w⟩ => some (⟨.rd, d :: s, w⟩, 3)
  | ⟨.vt, q :: s, false :: false :: w⟩ => some (⟨.rd, d :: s, w⟩, 9)
  | ⟨.vt, q :: s, false :: true :: w⟩ => some (⟨.rd, s, true :: false :: true :: w⟩, 2)
  | _ => none

theorem enter_sound (R : Rules δ B C) {D : Q} {f c : Nat} {s : List Tok} {w : List Bool} {x : Cfg Q}
    (h : steps δ c x = some (vt C (toks s) (app (true :: false :: w) blank))) :
    steps δ (enter f s w c).2 x = some ((enter f s w c).1.cfg B C D) := by
  unfold enter
  split
  · next s' b e => exact steps_seq δ h (Vn.one.1 (vis_sound R f e) (app w blank))
  · exact h

theorem next_sound (R : Rules δ B C) {D : Q} {tw : Bool} (T : Twin δ B D tw) {f : Nat} {s s' : State} {c : Nat}
    (h : next tw f s = some (s', c)) : steps δ c (s.cfg B C D) = some (s'.cfg B C D) := by
  unfold next at h
  split at h
  case h_1 s w =>
    have e := enter_sound (f := f) (c := 5) (w := true :: w) (D := D) R (R.r0 (toks s) (app w blank))
    rw [Option.some.inj h] at e; exact e
  case h_2 s w =>
    have e := enter_sound (f := f) (c := 7) (w := false :: false :: w) (D := D) R (R.r11 (toks s) (app w blank))
    rw [Option.some.inj h] at e; exact e
  case h_3 => cases h; exact R.r100 _ _
  case h_4 => cases h; exact R.r1010 _ _
  case h_5 =>
    cases T with
    | alt h1 _ _ _ => cases h; exact h1 _ _
    | push h' =>
      simp only [Bool.false_eq_true, ite_false] at h
      split at h
      · cases h; exact h' _ _
      · cases h
  case h_6 => cases T with
    | alt _ h' _ _ => cases h; exact h' _ _
    | push _ => cases h
  case h_7 => cases T with
    | alt _ _ h' _ => cases h; exact h' _ _
    | push _ => cases h
  case h_8 => cases T with
    | alt _ _ _ h' => cases h; exact h' _ _
    | push _ => cases h
  case h_9 => cases h; exact R.end_ _
  case h_10 => cases h; exact R.d_ _ _
  case h_11 => cases h; exact R.z10 _ _
  case h_12 => cases h; exact R.z00 _ _
  case h_13 => cases h; exact R.o1 _ _
  case h_14 => cases h; exact R.o0 _ _
  case h_15 => cases h; exact R.q10 _ _
  case h_16 => cases h; exact R.q00 _ _
  case h_17 => cases h; exact R.q01 _ _
  case h_18 => cases h

/-- Blank cells at the end of a short word, so that a rule can read them. -/
def pad (w : List Bool) : List Bool :=
  match w with
  | _ :: _ :: _ :: _ :: _ :: _ => w
  | _ => w ++ [false, false, false, false, false]

theorem app_pad (w : List Bool) : app (pad w) blank = app w blank := by
  have h : app [false, false, false, false, false] blank = blank := by
    simp only [app_cons, app_nil, cons_false_blank]
  unfold pad
  split
  · rfl
  · rw [← app_app, h]

/-- At most `g` rules, until `N` steps are made; the answer is whether they are. -/
def follow (tw : Bool) (f N : Nat) : Nat → State → Nat → Bool
  | 0, _, n => decide (N ≤ n)
  | g + 1, s, n =>
    if N ≤ n then true else
      match next tw f ⟨s.mode, s.stack, pad s.word⟩ with
      | none => false
      | some (s', c) => follow tw f N g s' (n + c)

/-- **If `follow` says so, the machine makes `N` steps without a halt.** -/
theorem follow_sound (R : Rules δ B C) {D : Q} {tw : Bool} (T : Twin δ B D tw) {f N : Nat} {x : Cfg Q} :
    ∀ (g : Nat) {s : State} {n : Nat}, steps δ n x = some (s.cfg B C D) → follow tw f N g s n = true →
      ∃ y, steps δ N x = some y := by
  have fin : ∀ {n : Nat} {y : Cfg Q}, steps δ n x = some y → N ≤ n → ∃ y, steps δ N x = some y := by
    intro n y h hN
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hN
    exact steps_le δ h
  intro g
  induction g with
  | zero => intro s n h hr; exact fin h (of_decide_eq_true hr)
  | succ g ih =>
    intro s n h hr
    simp only [follow] at hr
    split at hr
    · next hN => exact fin h hN
    · split at hr
      · cases hr
      · next s' c e =>
        have p : (⟨s.mode, s.stack, pad s.word⟩ : State).cfg B C D = s.cfg B C D := by
          simp only [State.cfg, app_pad]
        have e := next_sound R T e
        rw [p] at e
        exact ih (steps_seq δ h e) hr

/-! ## What a halt needs -/

/-- No three 1s in a row. -/
def N3 (w : Tape) : Prop := ∀ n, ¬ (w n = true ∧ w (n + 1) = true ∧ w (n + 2) = true)

theorem N3.tail {w : Tape} (h : N3 w) : N3 (tail w) := fun n => h (n + 1)

theorem N3.zero {w : Tape} (h : N3 w) : N3 (cons false w) := by
  intro n
  cases n with
  | zero => simp
  | succ n => exact h n

theorem N3.one {w : Tape} (h : N3 w) (e : ¬ (w 0 = true ∧ w 1 = true)) : N3 (cons true w) := by
  intro n
  cases n with
  | zero => exact fun ⟨_, a, b⟩ => e ⟨a, b⟩
  | succ n => exact h n

theorem N3.ten {w : Tape} (h : N3 w) : N3 (cons true (cons false w)) := h.zero.one (by simp)

theorem eta (w : Tape) : w = cons (w 0) (tail w) := by funext n; cases n <;> rfl

theorem eta_of {w : Tape} {b : Bool} (e : w 0 = b) : w = cons b (tail w) := by subst e; exact eta w

/-- The configurations a run stays in as long as every visit to a word `0 1 1 ...` comes back out of the stack:
behind its first cell the word has no `1 1 1`. -/
inductive Good (B C D : Q) (tw : Bool) : Cfg Q → Prop
  | rd (s : List Tok) {w : Tape} (h : N3 (tail w)) : Good B C D tw (rd B (toks s) w)
  | vt (s : List Tok) {w : Tape} (h : N3 w) (e : w 1 = false) : Good B C D tw (vt C (toks s) w)
  | alt (ht : tw = true) (s : List Tok) {w : Tape} (h : N3 w) (e : w 0 = false) : Good B C D tw (Multiplier.rd D (toks s) w)

theorem good_vt (R : Rules δ B C) (D : Q) (tw : Bool) (s : List Tok) {w : Tape} (h : N3 w) (e : w 1 = false) :
    ∃ n c, steps δ (n + 1) (vt C (toks s) w) = some c ∧ Good B C D tw c := by
  have e0 := eta w
  have e1 : tail w = cons false (tail (tail w)) := eta_of e
  have h2 : N3 (tail (tail w)) := h.tail.tail
  generalize tail (tail w) = v at *
  rw [e1] at e0
  match s with
  | [] => exact ⟨6, _, R.end_ w, .rd [] h.tail⟩
  | d :: s => exact ⟨2, _, R.d_ (toks s) w, .vt s h.zero.zero.zero rfl⟩
  | z :: s =>
    cases a : w 0 <;> rw [a] at e0 <;> subst e0
    · exact ⟨8, _, R.z00 (toks s) v, .rd (o :: s) h2.tail⟩
    · exact ⟨2, _, R.z10 (toks s) v, .rd (o :: s) h2.tail⟩
  | o :: s =>
    cases a : w 0 <;> rw [a] at e0 <;> subst e0
    · exact ⟨2, _, R.o0 (toks s) (cons false v), .rd s h2.zero.zero.zero⟩
    · exact ⟨7, _, R.o1 (toks s) v, .vt s h2.ten.ten.ten rfl⟩
  | q :: s =>
    cases a : w 0 <;> rw [a] at e0 <;> subst e0
    · exact ⟨8, _, R.q00 (toks s) v, .rd (d :: s) h2.tail⟩
    · exact ⟨2, _, R.q10 (toks s) v, .rd (d :: s) h2.tail⟩

theorem good_alt {D : Q} {tw : Bool} (T : Twin δ B D tw) (ht : tw = true) (s : List Tok) {w : Tape} (h : N3 w)
    (e : w 0 = false) : ∃ n c, steps δ (n + 1) (Multiplier.rd D (toks s) w) = some c ∧ Good B C D tw c := by
  cases T with
  | push _ => cases ht
  | alt _ h00 h010 h011 =>
    obtain ⟨v, rfl⟩ : ∃ v, w = cons false v := ⟨_, eta_of e⟩
    cases a : v 0
    · obtain ⟨v, rfl⟩ : ∃ u, v = cons false u := ⟨_, eta_of a⟩
      exact ⟨1, _, h00 (toks s) v, .rd s h.tail⟩
    · obtain ⟨v, rfl⟩ : ∃ u, v = cons true u := ⟨_, eta_of a⟩
      cases b : v 0
      · obtain ⟨v, rfl⟩ : ∃ u, v = cons false u := ⟨_, eta_of b⟩
        exact ⟨2, _, h010 (toks s) v, .rd (q :: s) h.tail.tail.tail.tail⟩
      · obtain ⟨v, rfl⟩ : ∃ u, v = cons true u := ⟨_, eta_of b⟩
        refine ⟨2, _, h011 (toks s) v, .alt rfl (q :: s) h.tail.tail.tail ?_⟩
        cases c : v 0
        · rfl
        · exact absurd ⟨rfl, rfl, c⟩ (h 1)

theorem good_rd (R : Rules δ B C) {D : Q} {tw : Bool} (T : Twin δ B D tw) (s : List Tok) {w : Tape} (h : N3 (tail w))
    (H : ∀ v, w = app [false, true, true] v → ∃ s' c, Visit δ B C (toks s) (toks s') c) :
    ∃ n c, steps δ (n + 1) (rd B (toks s) w) = some c ∧ Good B C D tw c := by
  cases a : w 0
  · obtain ⟨v, rfl⟩ : ∃ v, w = cons false v := ⟨_, eta_of a⟩
    by_cases b : v 0 = true ∧ v 1 = true
    · have e : v = cons true (cons true (tail (tail v))) := by
        rw [← eta_of (w := tail v) b.2, ← eta_of b.1]
      obtain ⟨s', c, hv⟩ := H (tail (tail v)) (by rw [show app [false, true, true] (tail (tail v)) =
        cons false (cons true (cons true (tail (tail v)))) from rfl, ← e])
      exact ⟨4 + c, _, steps_congr δ (by omega) (steps_seq δ (R.r0 (toks s) v) (hv (cons true v))), .rd s' h⟩
    · exact ⟨4, _, R.r0 (toks s) v, .vt s (N3.one h b).ten rfl⟩
  · obtain ⟨v, rfl⟩ : ∃ v, w = cons true v := ⟨_, eta_of a⟩
    cases b : v 0
    · obtain ⟨v, rfl⟩ : ∃ u, v = cons false u := ⟨_, eta_of b⟩
      cases c : v 0
      · obtain ⟨v, rfl⟩ : ∃ u, v = cons false u := ⟨_, eta_of c⟩
        exact ⟨6, _, R.r100 (toks s) v, .rd (d :: s) h.tail.tail.tail⟩
      · obtain ⟨v, rfl⟩ : ∃ u, v = cons true u := ⟨_, eta_of c⟩
        cases e : v 0
        · obtain ⟨v, rfl⟩ : ∃ u, v = cons false u := ⟨_, eta_of e⟩
          exact ⟨3, _, R.r1010 (toks s) v, .rd (z :: s) h.tail.tail.tail.tail⟩
        · obtain ⟨v, rfl⟩ : ∃ u, v = cons true u := ⟨_, eta_of e⟩
          have f : v 0 = false := by
            cases f : v 0
            · rfl
            · exact absurd ⟨rfl, rfl, f⟩ (h 1)
          cases T with
          | alt h1 _ _ _ => exact ⟨3, _, h1 (toks s) v, .alt rfl (z :: s) h.tail.tail.tail f⟩
          | push h1 =>
            obtain ⟨v, rfl⟩ : ∃ u, v = cons false u := ⟨_, eta_of f⟩
            exact ⟨11, _, h1 (toks s) v, .rd (o :: s) h.tail.tail.tail.tail⟩
    · obtain ⟨v, rfl⟩ : ∃ u, v = cons true u := ⟨_, eta_of b⟩
      exact ⟨6, _, R.r11 (toks s) v, .vt s h.tail.zero.zero.ten rfl⟩

/-- **A halt needs a visit that empties the stack on a word that begins `0 1 1`**: if every visit the run makes there
comes back out of the stack, the machine never halts. -/
theorem not_halts_of_visits (R : Rules δ B C) {D : Q} {tw : Bool} (T : Twin δ B D tw) {x : Cfg Q} {n₀ : Nat}
    {s₀ : List Tok} {w₀ : Tape} (hs : steps δ n₀ x = some (rd B (toks s₀) w₀)) (hw : N3 (tail w₀))
    (H : ∀ n s v, steps δ n x = some (rd B (toks s) (app [false, true, true] v)) →
      ∃ s' c, Visit δ B C (toks s) (toks s') c) : ¬ Halts δ x := by
  have key : ∀ k, ∃ n c, k ≤ n ∧ steps δ n x = some c ∧ Good B C D tw c := by
    intro k
    induction k with
    | zero => exact ⟨n₀, _, Nat.zero_le _, hs, .rd s₀ hw⟩
    | succ k ih =>
      obtain ⟨n, c, hk, hc, hg⟩ := ih
      have next : ∃ m c', steps δ (m + 1) c = some c' ∧ Good B C D tw c' := by
        cases hg with
        | rd s h => exact good_rd R T s h fun v e => H n s v (by rw [hc, e])
        | vt s h e => exact good_vt R D tw s h e
        | alt ht s h e => exact good_alt T ht s h e
      obtain ⟨m, c', hm, hg'⟩ := next
      exact ⟨n + (m + 1), c', by omega, steps_seq δ hc hm, hg'⟩
  refine not_halts_of_forall δ fun m => ?_
  obtain ⟨n, c, hk, hc, _⟩ := key m
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact steps_le δ hc

end TM.Multiplier
