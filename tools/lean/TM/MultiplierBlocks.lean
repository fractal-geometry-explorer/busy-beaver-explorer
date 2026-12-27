import TM.Multiplier

/-!
# Two odometers whose digits multiply: a run on blocks

For the machines of `TM.Multiplier`.  The stack is kept as blocks: `dg L v` is a block of `L` digits with the value `v` (lowest
digit on top), `dd m` is a row of `m + 1` tokens `d`.  A visit to a block of digits is then one addition, whatever its length.

* `dgs_vn`: **`n` visits add `n` to a block of digits** and pass the carries out of its top digit on.
* `visB`, `visB_sound`: `n` visits at once on blocks.
* `phase`: the whole run while a long row of `d` is on top, on two numbers.
* `rows_jump`: **reading `0^(3 i)` with a row of `d` over a digit 0 on top** makes the row `i` longer, and the
  digits below get all the visits of the rows on the way in one go.
* `followB`, `followB_sound`: follows the machine with these; if it says so, the machine makes at least `N` steps.

The numbers of steps are lower bounds here, which is enough for a statement that the machine has not halted yet.
-/

namespace TM.Multiplier

variable {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {B C : Q}

open Tok

/-- A block of `L` digits with value `v` (modulo `2^L`). -/
def dgs : Nat → Nat → Tape → Tape
  | 0, _, l => l
  | L + 1, v, l => put (dig v) (dgs L (v / 2) l)

theorem dig_even {v : Nat} (h : v % 2 = 0) : dig v = z := by simp [dig, h]
theorem dig_odd {v : Nat} (h : v % 2 = 1) : dig v = o := by simp [dig, h]
theorem dig_congr {v w : Nat} (h : v % 2 = w % 2) : dig v = dig w := by simp [dig, h]

theorem dgs_mod (l : Tape) : ∀ (L v : Nat), dgs L (v % 2 ^ L) l = dgs L v l
  | 0, _ => rfl
  | L + 1, v => by
    have e : v % 2 ^ (L + 1) = v % 2 + 2 * (v / 2 % 2 ^ L) := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul]
    have h1 : dig (v % 2 ^ (L + 1)) = dig v := dig_congr (by omega)
    have h2 : v % 2 ^ (L + 1) / 2 = v / 2 % 2 ^ L := by omega
    simp only [dgs, h1, h2, dgs_mod l L (v / 2)]

theorem half (a b L : Nat) : a / 2 ^ (L + 1) - b / 2 ^ (L + 1) = a / 2 / 2 ^ L - b / 2 / 2 ^ L := by
  rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]

/-- **`n` visits add `n` to a block of digits**; what is carried out of the top digit goes on to the stack below. -/
theorem dgs_vn (R : Rules δ B C) {l l' : Tape} {c : Nat} : ∀ (L v n : Nat),
    Vn δ B C ((v + n) / 2 ^ L - v / 2 ^ L) l l' c →
      ∃ c', c ≤ c' ∧ (0 < L → c + n ≤ c') ∧ Vn δ B C n (dgs L v l) (dgs L (v + n) l') c'
  | 0, v, n, h => ⟨c, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _), h.cast (by simp) rfl⟩
  | L + 1, v, n, h => by
    rw [half] at h
    rcases Nat.mod_two_eq_zero_or_one v with e | e
    · have h := h.cast (show _ = (v / 2 + n / 2) / 2 ^ L - v / 2 / 2 ^ L by
        rw [show (v + n) / 2 = v / 2 + n / 2 by omega]) rfl
      obtain ⟨c', h1, -, h2⟩ := dgs_vn R L (v / 2) (n / 2) h
      have t := digits_z R n h2
      have e1 : dgs (L + 1) v l = put z (dgs L (v / 2) l) := by simp only [dgs, dig_even e]
      have e2 : dgs (L + 1) (v + n) l' = put (dig n) (dgs L (v / 2 + n / 2) l') := by
        simp only [dgs, show (v + n) / 2 = v / 2 + n / 2 by omega, dig_congr (show (v + n) % 2 = n % 2 by omega)]
      rw [e1, e2]
      exact ⟨_, by omega, fun _ => by omega, t⟩
    · have h := h.cast (show _ = (v / 2 + (n + 1) / 2) / 2 ^ L - v / 2 / 2 ^ L by
        rw [show (v + n) / 2 = v / 2 + (n + 1) / 2 by omega]) rfl
      obtain ⟨c', h1, -, h2⟩ := dgs_vn R L (v / 2) ((n + 1) / 2) h
      have t := digits_o R n h2
      have e1 : dgs (L + 1) v l = put o (dgs L (v / 2) l) := by simp only [dgs, dig_odd e]
      have e2 : dgs (L + 1) (v + n) l' = put (dig (n + 1)) (dgs L (v / 2 + (n + 1) / 2) l') := by
        simp only [dgs, show (v + n) / 2 = v / 2 + (n + 1) / 2 by omega,
          dig_congr (show (v + n) % 2 = (n + 1) % 2 by omega)]
      rw [e1, e2]
      exact ⟨_, by omega, fun _ => by omega, t⟩

/-! ## The stack as blocks -/

inductive Seg where
  | dg (L v : Nat)
  | dd (m : Nat)
  | q
  deriving DecidableEq, Repr

open Seg

def st : List Seg → Tape
  | [] => toks []
  | dg L v :: s => dgs L v (st s)
  | dd m :: s => ds (m + 1) (st s)
  | Seg.q :: s => put Tok.q (st s)

/-- A block of digits in front, unless it is empty. -/
def mk (L v : Nat) (s : List Seg) : List Seg := if L = 0 then s else dg L v :: s

theorem st_mk (L v : Nat) (s : List Seg) : st (mk L v s) = dgs L v (st s) := by
  unfold mk; split
  · next h => subst h; rfl
  · rfl

def pushD : List Seg → List Seg
  | dd m :: s => dd (m + 1) :: s
  | s => dd 0 :: s

theorem st_pushD (s : List Seg) : st (pushD s) = put d (st s) := by
  unfold pushD; split <;> rfl

/-- A digit `b` (0 or 1) in front. -/
def pushB (b : Nat) : List Seg → List Seg
  | dg L v :: s => dg (L + 1) (2 * v + b) :: s
  | s => dg 1 b :: s

theorem st_pushZ (s : List Seg) : st (pushB 0 s) = put z (st s) := by
  unfold pushB; split
  · next L v s => simp only [st, dgs, dig_even (show (2 * v + 0) % 2 = 0 by omega), show (2 * v + 0) / 2 = v by omega]
  · rfl

theorem st_pushO (s : List Seg) : st (pushB 1 s) = put o (st s) := by
  unfold pushB; split
  · next L v s => simp only [st, dgs, dig_odd (show (2 * v + 1) % 2 = 1 by omega), show (2 * v + 1) / 2 = v by omega]
  · rfl

/-- A block of digits in front, joined to a block it meets. -/
def join (L v : Nat) : List Seg → List Seg
  | dg L' v' :: s => dg (L + L') (v % 2 ^ L + 2 ^ L * v') :: s
  | s => dg L v :: s

theorem dgs_add (l : Tape) (L' v' : Nat) : ∀ (L v : Nat), dgs (L + L') (v % 2 ^ L + 2 ^ L * v') l = dgs L v (dgs L' v' l)
  | 0, v => by simp [dgs, Nat.mod_one]
  | L + 1, v => by
    have e : v % 2 ^ (L + 1) = v % 2 + 2 * (v / 2 % 2 ^ L) := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul]
    have e' : 2 ^ (L + 1) * v' = 2 * (2 ^ L * v') := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ L) 2, Nat.mul_assoc]
    rw [show L + 1 + L' = L + L' + 1 by omega]
    simp only [dgs]
    rw [dig_congr (show (v % 2 ^ (L + 1) + 2 ^ (L + 1) * v') % 2 = v % 2 by omega),
      show (v % 2 ^ (L + 1) + 2 ^ (L + 1) * v') / 2 = v / 2 % 2 ^ L + 2 ^ L * v' by omega, dgs_add l L' v' L (v / 2)]

theorem st_join (L v : Nat) (s : List Seg) : st (join L v s) = dgs L v (st s) := by
  unfold join; split
  · exact dgs_add _ _ _ _ _
  · rfl

/-- `Climb` as a program on blocks. -/
def climbB (v : List Seg → Option (List Seg × Nat)) : Nat → List Seg → Option (List Seg × Nat)
  | 0, s =>
    match v s with
    | none => none
    | some (s₁, a) =>
      match v s₁ with
      | none => none
      | some (s₂, b) =>
        match v s₂ with
        | none => none
        | some (s₃, c) => some (pushD s₃, a + b + c)
  | k + 1, s =>
    match v s with
    | none => none
    | some (s₁, a) =>
      match climbB v k (pushD s₁) with
      | none => none
      | some (t, b) => some (t, a + b)

/-- `ClimbO` as a program on blocks. -/
def climbOB (v : List Seg → Option (List Seg × Nat)) : Nat → List Seg → Option (List Seg × Nat)
  | 0, s =>
    match v s with
    | none => none
    | some (s₁, a) => some (pushB 0 s₁, a)
  | k + 1, s =>
    match v s with
    | none => none
    | some (s₁, a) =>
      match climbOB v k (pushD s₁) with
      | none => none
      | some (t, b) => some (t, a + b)

theorem climbB_sound (R : Rules δ B C) {v : List Seg → Option (List Seg × Nat)}
    (hv : ∀ {s t b}, v s = some (t, b) → ∃ c, b ≤ c ∧ Visit δ B C (st s) (st t) c) :
    ∀ (k : Nat) {s t : List Seg} {b : Nat}, climbB v k s = some (t, b) → ∃ c, b ≤ c ∧ Climb δ B k (st s) (st t) c
  | 0, s, t, b, h => by
    simp only [climbB] at h
    split at h; · cases h
    next s₁ a e₁ =>
    split at h; · cases h
    next s₂ b e₂ =>
    split at h; · cases h
    next s₃ c e₃ =>
    cases h
    obtain ⟨a', ha, h₁⟩ := hv e₁
    obtain ⟨b', hb, h₂⟩ := hv e₂
    obtain ⟨c', hc, h₃⟩ := hv e₃
    exact ⟨_, by omega, st_pushD s₃ ▸ climb_base R h₁ h₂ h₃⟩
  | k + 1, s, t, b, h => by
    simp only [climbB] at h
    split at h; · cases h
    next s₁ a e₁ =>
    split at h; · cases h
    next t b e₂ =>
    cases h
    obtain ⟨a', ha, h₁⟩ := hv e₁
    obtain ⟨b', hb, h₂⟩ := climbB_sound R hv k e₂
    rw [st_pushD] at h₂
    exact ⟨_, by omega, climb_step R h₁ h₂⟩

theorem climbOB_sound (R : Rules δ B C) {v : List Seg → Option (List Seg × Nat)}
    (hv : ∀ {s t b}, v s = some (t, b) → ∃ c, b ≤ c ∧ Visit δ B C (st s) (st t) c) :
    ∀ (k : Nat) {s t : List Seg} {b : Nat}, climbOB v k s = some (t, b) → ∃ c, b ≤ c ∧ ClimbO δ B k (st s) (st t) c
  | 0, s, t, b, h => by
    simp only [climbOB] at h
    split at h; · cases h
    next s₁ a e₁ =>
    cases h
    obtain ⟨a', ha, h₁⟩ := hv e₁
    exact ⟨_, by omega, st_pushZ s₁ ▸ climbO_base R h₁⟩
  | k + 1, s, t, b, h => by
    simp only [climbOB] at h
    split at h; · cases h
    next s₁ a e₁ =>
    split at h; · cases h
    next t b e₂ =>
    cases h
    obtain ⟨a', ha, h₁⟩ := hv e₁
    obtain ⟨b', hb, h₂⟩ := climbOB_sound R hv k e₂
    rw [st_pushD] at h₂
    exact ⟨_, by omega, climbO_step R h₁ h₂⟩

/-! ## A table of the row numbers -/

/-- A table is right if its entries are. -/
def Right (T : Array (Nat × Nat)) : Prop :=
  ∀ m (h : m < T.size), T[m] = ((row m).k, (row m).ks)

/-- `n` more entries, the next one being `x`. -/
def fill : Nat → Nat × Nat → Array (Nat × Nat) → Array (Nat × Nat)
  | 0, _, T => T
  | n + 1, x, T => fill n (1 + x.2 + 3 * x.1, x.2 + x.1) (T.push x)

theorem fill_right : ∀ (n : Nat) (x : Nat × Nat) (T : Array (Nat × Nat)), Right T → x = ((row T.size).k, (row T.size).ks) →
    Right (fill n x T)
  | 0, _, _, h, _ => h
  | n + 1, x, T, h, e => by
    refine fill_right n _ _ (fun m hm => ?_) ?_
    · rw [Array.getElem_push]
      split
      · next h' => exact h m h'
      · next h' =>
        have : m = T.size := by rw [Array.size_push] at hm; omega
        subst this; exact e
    · rw [Array.size_push, e]; rfl

/-- The first `N` entries of `row`, once and for all. -/
def table (N : Nat) : Array (Nat × Nat) := fill N (2, 0) #[]

theorem table_right (N : Nat) : Right (table N) :=
  fill_right N _ _ (fun m h => absurd h (Nat.not_lt_zero m)) rfl

def look (T : Array (Nat × Nat)) (m : Nat) : Nat × Nat :=
  if h : m < T.size then T[m] else ((row m).k, (row m).ks)

theorem look_eq {T : Array (Nat × Nat)} (hT : Right T) (m : Nat) :
    look T m = ((row m).k, (row m).ks) := by
  unfold look; split
  · next h => exact hT m h
  · rfl

/-! ## Visits on blocks -/

/-- `n` visits at once: the new stack and a lower bound for the steps; `none` if one runs off the left end. -/
def visB (T : Array (Nat × Nat)) : Nat → Nat → List Seg → Option (List Seg × Nat)
  | 0, _, _ => none
  | f + 1, n, s =>
    if n = 0 then some (s, 0) else
    match s with
    | [] => none
    | dg 0 _ :: l => visB T f n l
    | dg (L + 1) v :: l =>
      let t := v + n
      let k := t >>> (L + 1)
      if k = 0 then some (dg (L + 1) t :: l, n) else
      match visB T f (k - v >>> (L + 1)) l with
      | none => none
      | some (l', b) => some (join (L + 1) (t % 2 ^ (L + 1)) l', b + n)
    | Seg.q :: l => visB T f (n - 1) (pushD l)
    | dd m :: dg (L + 1) v :: r =>
      if v % 2 = 0 then
        match visB T f (n * (look T m).1) (mk L (v / 2) r) with
        | none => none
        | some (r', b) => some (dd m :: pushB 0 r', b + n)
      else
        match climbOB (visB T f 1) (m + 1) (mk L (v / 2) r) with
        | none => none
        | some (t, a) =>
          match visB T f (n - 1) t with
          | none => none
          | some (t', b) => some (t', a + b)
    | dd m :: Seg.q :: r =>
      match climbB (visB T f 1) m (pushD r) with
      | none => none
      | some (t, a) =>
        match visB T f (n - 1) t with
        | none => none
        | some (t', b) => some (t', a + b)
    | _ => none

theorem S_pos : ∀ m, 1 ≤ S m
  | 0 => by decide
  | m + 1 => by show 1 ≤ 3 * m + 63 + _ + 3 * _; omega

/-- **The program on blocks is right.** -/
theorem visB_sound (R : Rules δ B C) {T : Array (Nat × Nat)} (hT : Right T) : ∀ (f : Nat) {n : Nat} {s t : List Seg} {b : Nat},
    visB T f n s = some (t, b) → ∃ c, b ≤ c ∧ Vn δ B C n (st s) (st t) c := by
  intro f
  induction f with
  | zero => intro n s t b h; cases h
  | succ f ih =>
    intro n s t b h
    have v1 : ∀ {s t b}, visB T f 1 s = some (t, b) → ∃ c, b ≤ c ∧ Visit δ B C (st s) (st t) c := fun h => by
      obtain ⟨c, h1, h2⟩ := ih h
      exact ⟨c, h1, Vn.one.1 h2⟩
    simp only [visB] at h
    split at h
    · next e => cases h; subst e; exact ⟨0, Nat.le_refl _, .zero _⟩
    next hn =>
    split at h
    · cases h
    · obtain ⟨c, h1, h2⟩ := ih h
      exact ⟨c, h1, h2⟩
    · next L v l =>
      simp only [Nat.shiftRight_eq_div_pow] at h
      split at h
      · next hk =>
        cases h
        have e : (v + n) / 2 ^ (L + 1) - v / 2 ^ (L + 1) = 0 := by rw [hk, Nat.zero_sub]
        obtain ⟨c', -, h3, h4⟩ := dgs_vn R (L + 1) v n ((Vn.zero (δ := δ) (B := B) (C := C) (st l)).cast e.symm rfl)
        exact ⟨c', by have := h3 (Nat.succ_pos _); omega, h4⟩
      split at h; · cases h
      next l' b e =>
      cases h
      obtain ⟨c, h1, h2⟩ := ih e
      obtain ⟨c', -, h3, h4⟩ := dgs_vn R (L + 1) v n h2
      refine ⟨c', by have := h3 (Nat.succ_pos _); omega, ?_⟩
      rw [st_join, dgs_mod]
      exact h4
    · next l =>
      obtain ⟨c, h1, h2⟩ := ih h
      rw [st_pushD] at h2
      exact ⟨3 + c, by omega, (Vn.succ (visit_q R _) h2).cast (by omega) rfl⟩
    · next m L v r =>
      split at h
      · next e =>
        split at h; · cases h
        next r' b e' =>
        cases h
        rw [look_eq hT] at e'
        obtain ⟨c, h1, h2⟩ := ih e'
        rw [st_mk] at h2
        have t := blocks R m n h2
        have : n * 1 ≤ n * S m := Nat.mul_le_mul_left n (S_pos m)
        show ∃ c, b + n ≤ c ∧
          Vn δ B C n (ds (m + 1) (put (dig v) (dgs L (v / 2) (st r)))) (ds (m + 1) (st (pushB 0 r'))) c
        rw [dig_even e, st_pushZ]
        exact ⟨_, by omega, t⟩
      · next e =>
        split at h; · cases h
        next t a e₁ =>
        split at h; · cases h
        next t' b e₂ =>
        cases h
        obtain ⟨c, h1, h2⟩ := climbOB_sound R v1 _ e₁
        obtain ⟨c', h3, h4⟩ := ih e₂
        rw [st_mk] at h2
        show ∃ c, a + b ≤ c ∧ Vn δ B C n (ds (m + 1) (put (dig v) (dgs L (v / 2) (st r)))) _ c
        rw [dig_odd (by omega)]
        exact ⟨_, by omega, (Vn.succ (visit_do R h2) h4).cast (by omega) rfl⟩
    · next m r =>
      split at h; · cases h
      next t a e₁ =>
      split at h; · cases h
      next t' b e₂ =>
      cases h
      obtain ⟨c, h1, h2⟩ := climbB_sound R v1 _ e₁
      obtain ⟨c', h3, h4⟩ := ih e₂
      rw [st_pushD] at h2
      show ∃ c, a + b ≤ c ∧ Vn δ B C n (ds (m + 1) (put Tok.q (st r))) _ c
      exact ⟨_, by omega, (Vn.succ (visit_dq R h2) h4).cast (by omega) rfl⟩
    · cases h

/-! ## A row that grows -/

/-- `n` cells 0 in front. -/
def z0 : Nat → Tape → Tape
  | 0, w => w
  | n + 1, w => cons false (z0 n w)

theorem ks_mono (j : Nat) : ∀ i, (row j).ks ≤ (row (j + i)).ks
  | 0 => Nat.le_refl _
  | i + 1 => Nat.le_trans (ks_mono j i) (Nat.le_add_right _ _)

/-- **Reading `0^(3 i)` with a row of `j + 1` tokens `d` over a digit 0 on top** makes the row `i` longer; the stack
below the digit gets the visits that the rows on the way pass on, all of them together. -/
theorem rows_jump (R : Rules δ B C) (w : Tape) : ∀ (i j : Nat) {l l' : Tape} {c : Nat},
    Vn δ B C ((row (j + i)).ks - (row j).ks) l l' c →
      ∃ c', c ≤ c' ∧ steps δ c' (rd B (ds (j + 1) (put z l)) (z0 (3 * i) w)) = some (rd B (ds (j + i + 1) (put z l')) w)
  | 0, j, l, l', c, h => by
    have h := h.cast (show _ = 0 by simp) rfl
    cases h
    exact ⟨0, Nat.le_refl _, rfl⟩
  | i + 1, j, l, l', c, h => by
    have e1 : (row (j + 1)).ks = (row j).ks + K j := rfl
    have m := ks_mono (j + 1) i
    have e2 : j + (i + 1) = j + 1 + i := by omega
    rw [e2] at h ⊢
    obtain ⟨l₁, a, b, h₁, h₂, rfl⟩ := Vn.split (K j)
      (m := (row (j + 1 + i)).ks - (row (j + 1)).ks) (h.cast (by omega) rfl)
    obtain ⟨c', hc, t⟩ := rows_jump R w i (j + 1) h₂
    have v := block R j h₁
    have u := steps_seq δ (R.r0 (ds (j + 1) (put z l)) (app [false, false] (z0 (3 * i) w)))
      (steps_seq δ (v (app [true, false, false] (z0 (3 * i) w))) (R.r100 (ds (j + 1) (put z l₁)) (z0 (3 * i) w)))
    exact ⟨_, by omega, steps_seq δ u t⟩

/-! ## Words as gaps -/

theorem z0_blank : ∀ n, z0 n blank = blank
  | 0 => rfl
  | n + 1 => by show cons false (z0 n blank) = blank; rw [z0_blank n, cons_false_blank]

theorem z0_add (w : Tape) (n : Nat) : ∀ m, z0 (m + n) w = z0 m (z0 n w)
  | 0 => by rw [Nat.zero_add]; rfl
  | m + 1 => by rw [Nat.add_right_comm]; show cons false _ = cons false _; rw [z0_add w n m]

/-- A word given by the lengths of its runs of 0: `[g, h, ...]` is `0^g 1 0^h 1 ...` on blank tape. -/
def wd : List Nat → Tape
  | [] => blank
  | g :: w => z0 g (cons true (wd w))

/-- `n` cells 0 in front. -/
def addz (n : Nat) : List Nat → List Nat
  | [] => []
  | g :: w => (n + g) :: w

theorem wd_addz (n : Nat) (w : List Nat) : wd (addz n w) = z0 n (wd w) := by
  cases w with
  | nil => exact (z0_blank n).symm
  | cons g w => exact z0_add _ g n

/-- Takes `n` cells 0 off the front. -/
def strip (n : Nat) : List Nat → Option (List Nat)
  | [] => some []
  | g :: w => if n ≤ g then some ((g - n) :: w) else none

theorem strip_sound {n : Nat} {w w' : List Nat} (h : strip n w = some w') : wd w = z0 n (wd w') := by
  cases w with
  | nil => cases h; exact (z0_blank n).symm
  | cons g w =>
    simp only [strip] at h
    split at h
    · next hn =>
      cases h
      show z0 g _ = z0 n (z0 (g - n) _)
      rw [← z0_add, Nat.add_sub_cancel' hn]
    · cases h

/-! ## A long row on top

As long as the stack is a row of `d` over a digit 0, only two numbers change: the length of the row and the number `p` of
visits passed on to the part below the digit.  `phase` follows these numbers alone, for as long as `p` stays below a bound `room`;
the part below then gets its `p` visits in one go.  Even a visit that this part could not take is followed (`dip`): the head goes down
through the row, turns the digit, makes one visit below it, and the row is built anew. -/

/-- The first part of a visit to a row of `j + 2`, whatever the visit does later. -/
theorem dip (R : Rules δ B C) (j : Nat) {l l' : Tape} {c : Nat} (h : Vn δ B C 1 l l' c) (w : Tape) :
    ∃ c', c ≤ c' ∧ steps δ c' (vt C (ds (j + 2) (put z l)) (app [true, false] w)) =
      some (rd B (ds 1 (put z l')) (z0 (3 * j + 1) (app [true, false] w))) := by
  have z : ∀ n w, zs n w = z0 n (app [true, false] w) := by
    intro n w; induction n with
    | zero => rfl
    | succ n ih => show cons false _ = cons false _; rw [ih]
  have a := pass R (put Tok.z l) w (j + 2) 0
  rw [z, z, show 3 * (j + 2) + 0 = (3 * j + 4) + 2 by omega] at a
  have b := R.z00 l (z0 (3 * j + 4) (app [true, false] w))
  have c := R.r0 (put o l) (z0 (3 * j + 3) (app [true, false] w))
  have d := visit_o R (Vn.one.1 h) (cons true (z0 (3 * j + 3) (app [true, false] w)))
  have e := R.r100 (put Tok.z l') (z0 (3 * j + 1) (app [true, false] w))
  exact ⟨_, by omega, steps_seq δ a (steps_seq δ b (steps_seq δ c (steps_seq δ d e)))⟩

/-- The largest `i` between `lo` and `hi` with `p i`, by halving, if `p lo` holds (a guess: nothing is claimed). -/
def largest (p : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | g + 1, lo, hi =>
    if hi ≤ lo + 1 then lo else
      let m := (lo + hi) / 2
      if p m then largest p g m hi else largest p g lo m

/-- The largest `i ≤ top` with `p i`: a few tries from the top, then by halving (a guess: nothing is claimed). -/
def seek (p : Nat → Bool) : Nat → Nat → Nat
  | 0, top => largest p 64 0 (top + 1)
  | g + 1, top => if p top then top else if top = 0 then 0 else seek p g (top - 1)

/-- How far the row can grow on the cells 0 in front of the word. -/
def grow (T : Array (Nat × Nat)) (room j p : Nat) (w : List Nat) : Nat :=
  let top := match w with
    | [] => T.size - j - 1
    | g :: _ => min (g / 3) (T.size - j - 1)
  if top = 0 then 0 else
    let lim := room + (look T j).2 - p
    seek (fun i => (look T (j + i)).2 ≤ lim) 4 top

structure Ph where
  j : Nat
  p : Nat
  w : List Nat

/-- `dip`, if the part below the row takes one more visit; `x` is the word behind the visit. -/
def dipped (room : Nat) (x : List Nat) : Nat → Nat → Option Ph
  | j + 1, p => if p + 1 ≤ room then some ⟨0, p + 1, (3 * j + 1) :: addz 1 x⟩ else none
  | 0, _ => none

/-- One rule with a long row on top. -/
def one (T : Array (Nat × Nat)) (room : Nat) : Ph → Option Ph
  | ⟨j, p, []⟩ => if p + (look T j).1 ≤ room then none else dipped room [0] j p
  | ⟨j, p, (g + 1) :: w⟩ =>
    if p + (look T j).1 ≤ room then some ⟨j, p + (look T j).1, 0 :: g :: w⟩ else dipped room (0 :: g :: w) j p
  | ⟨j, p, 0 :: 0 :: w⟩ =>
    if p + (look T j).1 ≤ room then some ⟨j, p + (look T j).1, addz 2 w⟩ else dipped room (addz 2 w) j p
  | ⟨j, p, [0]⟩ => some ⟨j + 1, p, []⟩
  | ⟨j, p, 0 :: (g + 2) :: w⟩ => some ⟨j + 1, p, g :: w⟩
  | ⟨_, _, 0 :: 1 :: _⟩ => none

/-- One move with a long row on top; `none` where the part below the row has to be looked at. -/
def move (T : Array (Nat × Nat)) (room : Nat) (s : Ph) : Option Ph :=
  let i := grow T room s.j s.p s.w
  match (if i = 0 then none else strip (3 * i) s.w) with
  | some w' => some ⟨s.j + i, s.p + ((look T (s.j + i)).2 - (look T s.j).2), w'⟩
  | none => one T room s

/-- What a move is worth: with the visits it passes on, the machine gets there. -/
def Leads (δ : Q → Bool → Option (Bool × Dir × Q)) (B C : Q) (s t : Ph) : Prop :=
  s.p ≤ t.p ∧ ∀ {l l' : Tape} {c : Nat}, Vn δ B C (t.p - s.p) l l' c →
    ∃ c', c ≤ c' ∧ steps δ c' (rd B (ds (s.j + 1) (put z l)) (wd s.w)) = some (rd B (ds (t.j + 1) (put z l')) (wd t.w))

theorem Leads.trans {s t u : Ph} (h : Leads δ B C s t) (h' : Leads δ B C t u) : Leads δ B C s u := by
  refine ⟨Nat.le_trans h.1 h'.1, fun {l l' c} v => ?_⟩
  have a := h.1
  have b := h'.1
  obtain ⟨l₁, x, y, h₁, h₂, rfl⟩ := Vn.split (t.p - s.p) (m := u.p - t.p) (v.cast (by omega) rfl)
  obtain ⟨x', hx, e₁⟩ := h.2 h₁
  obtain ⟨y', hy, e₂⟩ := h'.2 h₂
  exact ⟨x' + y', by omega, steps_seq δ e₁ e₂⟩

/-- A visit that starts after `a` steps with `x` behind it. -/
theorem leads_visit (R : Rules δ B C) {T : Array (Nat × Nat)} (hT : Right T) {j p a : Nat} {w x : List Nat}
    (h : ∀ l, steps δ a (rd B l (wd w)) = some (vt C l (app [true, false] (wd x)))) :
    Leads δ B C ⟨j, p, w⟩ ⟨j, p + (look T j).1, x⟩ := by
  refine ⟨Nat.le_add_right _ _, fun {l l' c} v => ?_⟩
  rw [look_eq hT] at v
  have t := block R j (v.cast (show _ = K j by simp only [K]; omega) rfl)
  exact ⟨_, by omega, steps_seq δ (h _) (t (wd x))⟩

theorem leads_dip (R : Rules δ B C) {j p a : Nat} {w x : List Nat}
    (h : ∀ l, steps δ a (rd B l (wd w)) = some (vt C l (app [true, false] (wd x)))) :
    Leads δ B C ⟨j + 1, p, w⟩ ⟨0, p + 1, (3 * j + 1) :: addz 1 x⟩ := by
  refine ⟨Nat.le_add_right _ _, fun {l l' c} v => ?_⟩
  obtain ⟨c', hc, t⟩ := dip R j (v.cast (show _ = 1 by dsimp only; omega) rfl) (wd x)
  refine ⟨a + c', by omega, ?_⟩
  have e : wd ((3 * j + 1) :: addz 1 x) = z0 (3 * j + 1) (app [true, false] (wd x)) := by
    show z0 _ (cons true (wd (addz 1 x))) = _
    rw [wd_addz]; rfl
  show steps δ _ _ = some (rd B (ds 1 (put z l')) (wd ((3 * j + 1) :: addz 1 x)))
  rw [e]
  exact steps_seq δ (h _) t

theorem leads_push (R : Rules δ B C) {j p : Nat} {w x : List Nat} (h : wd w = app [true, false, false] (wd x)) :
    Leads δ B C ⟨j, p, w⟩ ⟨j + 1, p, x⟩ := by
  refine ⟨Nat.le_refl _, fun {l l' c} v => ?_⟩
  have v := v.cast (show _ = 0 by dsimp only; omega) rfl
  cases v
  refine ⟨7, Nat.zero_le _, ?_⟩
  dsimp only
  rw [h]
  exact R.r100 _ _

theorem dipped_sound (R : Rules δ B C) {room j p a : Nat} {w x : List Nat} {t : Ph}
    (hx : ∀ l, steps δ a (rd B l (wd w)) = some (vt C l (app [true, false] (wd x))))
    (h : dipped room x j p = some t) : Leads δ B C ⟨j, p, w⟩ t := by
  unfold dipped at h
  split at h
  · split at h
    · cases h; exact leads_dip R hx
    · cases h
  · cases h

theorem one_sound (R : Rules δ B C) {T : Array (Nat × Nat)} (hT : Right T) {room : Nat} {s t : Ph}
    (h : one T room s = some t) : Leads δ B C s t := by
  unfold one at h
  split at h
  · split at h
    · cases h
    · refine dipped_sound R (a := 5) (fun l => ?_) h
      have := R.r0 l blank
      rwa [show app [false] blank = blank from cons_false_blank] at this
  · next j p g w =>
    have hx : ∀ l, steps δ 5 (rd B l (wd ((g + 1) :: w))) = some (vt C l (app [true, false] (wd (0 :: g :: w)))) :=
      fun l => R.r0 l (wd (g :: w))
    split at h
    · cases h; exact leads_visit R hT hx
    · exact dipped_sound R hx h
  · next j p w =>
    have hx : ∀ l, steps δ 7 (rd B l (wd (0 :: 0 :: w))) = some (vt C l (app [true, false] (wd (addz 2 w)))) := by
      intro l; rw [wd_addz]; exact R.r11 l (wd w)
    split at h
    · cases h; exact leads_visit R hT hx
    · exact dipped_sound R hx h
  · cases h
    refine leads_push R ?_
    show cons true blank = cons true (cons false (cons false blank))
    rw [cons_false_blank, cons_false_blank]
  · cases h; exact leads_push R rfl
  · cases h

theorem move_sound (R : Rules δ B C) {T : Array (Nat × Nat)} (hT : Right T) {room : Nat} {s t : Ph}
    (h : move T room s = some t) : Leads δ B C s t := by
  obtain ⟨j, p, w⟩ := s
  unfold move at h
  dsimp only at h
  generalize grow T room j p w = i at h
  split at h
  · next w' e =>
    cases h
    split at e
    · cases e
    · refine ⟨Nat.le_add_right _ _, fun {l l' c} v => ?_⟩
      rw [look_eq hT, look_eq hT] at v
      dsimp only at v ⊢
      rw [strip_sound e]
      exact rows_jump R (wd w') i j (v.cast (by omega) rfl)
  · exact one_sound R hT h

/-- Moves until none is left, or the fuel is used up. -/
def phase (T : Array (Nat × Nat)) (room : Nat) : Nat → Ph → Ph
  | 0, s => s
  | g + 1, s =>
    match move T room s with
    | none => s
    | some t => phase T room g t

theorem phase_sound (R : Rules δ B C) {T : Array (Nat × Nat)} (hT : Right T) {room : Nat} : ∀ (g : Nat) (s : Ph),
    Leads δ B C s (phase T room g s)
  | 0, s => ⟨Nat.le_refl _, fun {l l' c} v => by
      have v := v.cast (show _ = 0 by simp [phase]) rfl
      cases v; exact ⟨0, Nat.le_refl _, rfl⟩⟩
  | g + 1, s => by
    unfold phase
    split
    · exact phase_sound R hT (room := room) 0 s
    · next t e => exact (move_sound R hT e).trans (phase_sound R hT g t)

/-! ## The whole run on blocks -/

structure StB where
  mode : Mode
  stack : List Seg
  word : List Nat

def StB.cfg (B C D : Q) (s : StB) : Cfg Q :=
  match s.mode with
  | .rd => Multiplier.rd B (st s.stack) (wd s.word)
  | .vt => Multiplier.vt C (st s.stack) (wd s.word)
  | .alt => Multiplier.rd D (st s.stack) (wd s.word)

/-- The number of visits a stack takes, as far as it is easy to see (a guess: nothing is claimed). -/
def room (T : Array (Nat × Nat)) : List Seg → Nat
  | dg L v :: s => (room T s + 1) * 2 ^ L - 1 - v
  | dd m :: dg (L + 1) v :: s =>
    if v % 2 = 0 then ((room T s + 1) * 2 ^ L - 1 - v / 2) / (look T m).1 else 0
  | _ => 0

/-- Everything `phase` does, on a row of at least 6. -/
def jump (T : Array (Nat × Nat)) (f : Nat) : List Seg → List Nat → Option (StB × Nat)
  | dd j :: dg (L + 1) v :: r, w =>
    if 5 ≤ j ∧ v % 2 = 0 then
      let r := mk L (v / 2) r
      let t := phase T (room T r) f ⟨j, 0, w⟩
      if t.p = 0 then none else
        match visB T f t.p r with
        | some (r', b) => some (⟨.rd, dd t.j :: pushB 0 r', t.w⟩, b)
        | none => none
    else none
  | _, _ => none

theorem jump_sound (R : Rules δ B C) {D : Q} {T : Array (Nat × Nat)} (hT : Right T) {f : Nat} {s : List Seg}
    {w : List Nat} {t : StB} {b : Nat} (h : jump T f s w = some (t, b)) :
    ∃ c, b ≤ c ∧ steps δ c (StB.cfg B C D ⟨.rd, s, w⟩) = some (t.cfg B C D) := by
  unfold jump at h
  split at h
  · next j L v r =>
    split at h
    · next ev =>
      dsimp only at h
      have ps := phase_sound R hT (room := room T (mk L (v / 2) r)) f ⟨j, 0, w⟩
      generalize phase T _ f ⟨j, 0, w⟩ = u at h ps
      split at h; · cases h
      split at h
      · next r' b' e1 =>
        cases h
        obtain ⟨c, hc, h2⟩ := visB_sound R hT f e1
        rw [st_mk] at h2
        obtain ⟨c', hc', h3⟩ := ps.2 (h2.cast (show u.p = u.p - 0 by omega) rfl)
        refine ⟨c', by omega, ?_⟩
        show steps δ c' (rd B (ds (j + 1) (put (dig v) (dgs L (v / 2) (st r)))) (wd w)) =
          some (rd B (ds (u.j + 1) (st (pushB 0 r'))) (wd u.w))
        rw [dig_even ev.2, st_pushZ]
        exact h3
      · cases h
    · cases h
  · cases h

/-- One visit if it can be made at once, otherwise its first part. -/
def enterB (T : Array (Nat × Nat)) (f : Nat) (s : List Seg) (w : List Nat) : StB × Nat :=
  match visB T f 1 s with
  | some (s', b) => (⟨.rd, s', w⟩, b)
  | none => (⟨.vt, s, 0 :: addz 1 w⟩, 0)

/-- What the word begins with: `10`, `00`, `01` or something else, and the rest. -/
inductive Two where
  | w10 (w : List Nat) | w00 (w : List Nat) | w01 (w : List Nat) | w11

def two : List Nat → Two
  | [] => .w00 []
  | (g + 2) :: w => .w00 (g :: w)
  | 1 :: w => .w01 w
  | [0] => .w10 []
  | 0 :: (g + 1) :: w => .w10 (g :: w)
  | 0 :: 0 :: _ => .w11

def Two.is : Two → Tape → Prop
  | .w10 v, w => w = app [true, false] (wd v)
  | .w00 v, w => w = app [false, false] (wd v)
  | .w01 v, w => w = app [false, true] (wd v)
  | .w11, _ => True

theorem two_is (w : List Nat) : (two w).is (wd w) := by
  unfold two; split
  · show blank = cons false (cons false blank); rw [cons_false_blank, cons_false_blank]
  · rfl
  · rfl
  · show cons true blank = cons true (cons false blank); rw [cons_false_blank]
  · rfl
  · trivial

/-- One rule; `none` when none fits (the machine may halt there). -/
def ruleB (tw : Bool) (T : Array (Nat × Nat)) (f : Nat) : StB → Option (StB × Nat)
  | ⟨.rd, s, []⟩ => some (enterB T f s [0])
  | ⟨.rd, s, (g + 1) :: w⟩ => some (enterB T f s (0 :: g :: w))
  | ⟨.rd, s, 0 :: 0 :: w⟩ => some (enterB T f s (addz 2 w))
  | ⟨.rd, s, [0]⟩ => some (⟨.rd, pushD s, []⟩, 0)
  | ⟨.rd, s, 0 :: (g + 2) :: w⟩ => some (⟨.rd, pushD s, g :: w⟩, 0)
  | ⟨.rd, s, [0, 1]⟩ => some (⟨.rd, pushB 0 s, []⟩, 0)
  | ⟨.rd, s, 0 :: 1 :: (g + 1) :: w⟩ => some (⟨.rd, pushB 0 s, g :: w⟩, 0)
  | ⟨.rd, s, 0 :: 1 :: 0 :: w⟩ =>
    if tw then some (⟨.alt, pushB 0 s, w⟩, 0) else
      match w with
      | [] => some (⟨.rd, pushB 1 s, []⟩, 0)
      | (g + 1) :: w => some (⟨.rd, pushB 1 s, (g + 1) :: w⟩, 0)
      | _ => none
  | ⟨.alt, s, []⟩ => if tw then some (⟨.rd, s, []⟩, 0) else none
  | ⟨.alt, s, (g + 2) :: w⟩ => if tw then some (⟨.rd, s, (g + 2) :: w⟩, 0) else none
  | ⟨.alt, s, [1]⟩ => if tw then some (⟨.rd, Seg.q :: s, []⟩, 0) else none
  | ⟨.alt, s, 1 :: (g + 1) :: w⟩ => if tw then some (⟨.rd, Seg.q :: s, g :: w⟩, 0) else none
  | ⟨.alt, s, 1 :: 0 :: w⟩ => if tw then some (⟨.alt, Seg.q :: s, w⟩, 0) else none
  | ⟨.vt, [], w⟩ => some (⟨.rd, [], w⟩, 0)
  | ⟨.vt, dd m :: s, w⟩ => some (⟨.vt, s, addz (3 * (m + 1)) w⟩, 0)
  | ⟨.vt, dg 0 _ :: s, w⟩ => some (⟨.vt, s, w⟩, 0)
  | ⟨.vt, dg (L + 1) v :: s, w⟩ =>
    if v % 2 = 0 then
      match two w with
      | .w10 w => some (⟨.rd, dg (L + 1) (v + 1) :: s, w⟩, 0)
      | .w00 w => some (⟨.rd, dg (L + 1) (v + 1) :: s, w⟩, 0)
      | _ => none
    else
      match two w with
      | .w10 w => some (⟨.vt, mk L (v / 2) s, 0 :: 1 :: 1 :: addz 1 w⟩, 0)
      | .w00 w => some (⟨.rd, mk L (v / 2) s, addz 4 w⟩, 0)
      | .w01 w => some (⟨.rd, mk L (v / 2) s, 3 :: w⟩, 0)
      | .w11 => none
  | ⟨.vt, Seg.q :: s, w⟩ =>
    match two w with
    | .w10 w => some (⟨.rd, pushD s, w⟩, 0)
    | .w00 w => some (⟨.rd, pushD s, w⟩, 0)
    | .w01 w => some (⟨.rd, s, 0 :: 1 :: w⟩, 0)
    | .w11 => none
  | _ => none

theorem enterB_sound (R : Rules δ B C) {D : Q} {T : Array (Nat × Nat)} (hT : Right T) {f c : Nat} {s : List Seg}
    {w : List Nat} {x : Cfg Q} (h : steps δ c x = some (vt C (st s) (app [true, false] (wd w)))) :
    ∃ c', (enterB T f s w).2 ≤ c' ∧ steps δ c' x = some ((enterB T f s w).1.cfg B C D) := by
  unfold enterB
  split
  · next s' b e =>
    obtain ⟨c', h1, h2⟩ := visB_sound R hT f e
    exact ⟨c + c', by dsimp only; omega, steps_seq δ h (Vn.one.1 h2 (wd w))⟩
  · refine ⟨c, Nat.zero_le _, ?_⟩
    show _ = some (vt C (st s) (cons true (wd (addz 1 w))))
    rw [wd_addz]; exact h

theorem pass_row (R : Rules δ B C) (l : Tape) : ∀ (m n : Nat) (w : Tape),
    steps δ (3 * m) (vt C (ds m l) (z0 n w)) = some (vt C l (z0 (3 * m + n) w))
  | 0, n, w => by rw [Nat.mul_zero, Nat.zero_add]; rfl
  | m + 1, n, w => by
    have h := steps_seq δ (R.d_ (ds m l) (z0 n w)) (pass_row R l m (n + 3) w)
    rw [show 3 * (m + 1) + n = 3 * m + (n + 3) by omega]
    exact steps_congr δ (by omega) h

theorem succ_odd {v : Nat} (h : v % 2 = 0) (L : Nat) (l : Tape) : dgs (L + 1) (v + 1) l = put o (dgs L (v / 2) l) := by
  simp only [dgs, dig_odd (show (v + 1) % 2 = 1 by omega), show (v + 1) / 2 = v / 2 by omega]

theorem b1 : app [true, false, false] blank = wd [0] := by
  show cons true (cons false (cons false blank)) = cons true blank
  rw [cons_false_blank, cons_false_blank]

theorem b2 : app [true, false, true, false] blank = wd [0, 1] := by
  show cons true (cons false (cons true (cons false blank))) = cons true (cons false (cons true blank))
  rw [cons_false_blank]

theorem b3 : app [true, false, true, true, false] blank = wd [0, 1, 0] := by
  show cons true (cons false (cons true (cons true (cons false blank)))) = cons true (cons false (cons true (cons true blank)))
  rw [cons_false_blank]

theorem ruleB_sound (R : Rules δ B C) {D : Q} {tw : Bool} (W : Twin δ B D tw) {T : Array (Nat × Nat)} (hT : Right T)
    {f : Nat} {s s' : StB} {b : Nat} (h : ruleB tw T f s = some (s', b)) :
    ∃ c, b ≤ c ∧ steps δ c (s.cfg B C D) = some (s'.cfg B C D) := by
  unfold ruleB at h
  split at h
  case h_1 s =>
    have r := R.r0 (st s) blank
    rw [show app [false] blank = blank from cons_false_blank] at r
    have e := enterB_sound (T := T) (f := f) (w := [0]) (D := D) R hT r
    rw [Option.some.inj h] at e; exact e
  case h_2 s g w =>
    have e := enterB_sound (T := T) (f := f) (w := 0 :: g :: w) (D := D) R hT (R.r0 (st s) (wd (g :: w)))
    rw [Option.some.inj h] at e; exact e
  case h_3 s w =>
    have e := enterB_sound (T := T) (f := f) (w := addz 2 w) (D := D) (c := 7) (x := rd B (st s) (wd (0 :: 0 :: w))) R hT
      (by rw [wd_addz]; exact R.r11 (st s) (wd w))
    rw [Option.some.inj h] at e; exact e
  case h_4 s =>
    cases h; refine ⟨7, Nat.zero_le _, ?_⟩
    simp only [StB.cfg, st_pushD]; rw [← b1]; exact R.r100 _ _
  case h_5 s g w =>
    cases h; refine ⟨7, Nat.zero_le _, ?_⟩
    simp only [StB.cfg, st_pushD]; exact R.r100 _ _
  case h_6 s =>
    cases h; refine ⟨4, Nat.zero_le _, ?_⟩
    simp only [StB.cfg, st_pushZ]; rw [← b2]; exact R.r1010 _ _
  case h_7 s g w =>
    cases h; refine ⟨4, Nat.zero_le _, ?_⟩
    simp only [StB.cfg, st_pushZ]; exact R.r1010 _ _
  case h_8 s w =>
    cases W with
    | alt h1 _ _ _ =>
      cases h; refine ⟨4, Nat.zero_le _, ?_⟩
      simp only [StB.cfg, st_pushZ]; exact h1 _ _
    | push h' =>
      simp only [Bool.false_eq_true, ite_false] at h
      split at h
      · cases h; refine ⟨12, Nat.zero_le _, ?_⟩
        have := h' (st s) blank
        rw [b3, show app [false] blank = blank from cons_false_blank] at this
        simp only [StB.cfg, st_pushO]; exact this
      · cases h; refine ⟨12, Nat.zero_le _, ?_⟩
        simp only [StB.cfg, st_pushO]; exact h' _ _
      · cases h
  case h_9 s => cases W with
    | alt _ h' _ _ =>
      cases h; refine ⟨2, Nat.zero_le _, ?_⟩
      have := h' (st s) blank
      rw [show app [false, false] blank = blank by simp only [app_cons, app_nil, cons_false_blank]] at this
      exact this
    | push _ => cases h
  case h_10 => cases W with
    | alt _ h' _ _ => cases h; exact ⟨2, Nat.zero_le _, h' _ _⟩
    | push _ => cases h
  case h_11 s => cases W with
    | alt _ _ h' _ =>
      cases h; refine ⟨3, Nat.zero_le _, ?_⟩
      have := h' (st s) blank
      rw [show app [false, true, false] blank = wd [1] by
        show _ = cons false (cons true blank)
        simp only [app_cons, app_nil, cons_false_blank]] at this
      exact this
    | push _ => cases h
  case h_12 => cases W with
    | alt _ _ h' _ => cases h; exact ⟨3, Nat.zero_le _, h' _ _⟩
    | push _ => cases h
  case h_13 => cases W with
    | alt _ _ _ h' => cases h; exact ⟨3, Nat.zero_le _, h' _ _⟩
    | push _ => cases h
  case h_14 => cases h; exact ⟨7, Nat.zero_le _, R.end_ _⟩
  case h_15 m s w =>
    cases h; refine ⟨3 * (m + 1), Nat.zero_le _, ?_⟩
    simp only [StB.cfg, wd_addz]; exact pass_row R (st s) (m + 1) 0 (wd w)
  case h_16 => cases h; exact ⟨0, Nat.zero_le _, rfl⟩
  case h_17 L v s w =>
    have i := two_is w
    simp only [StB.cfg]
    split at h
    · next e =>
      have a : st (dg (L + 1) v :: s) = put z (dgs L (v / 2) (st s)) := by
        show put (dig v) _ = _; rw [dig_even e]
      split at h
      · next w' t =>
        rw [t] at i; cases h; refine ⟨3, Nat.zero_le _, ?_⟩
        show steps δ 3 (vt C (st (dg (L + 1) v :: s)) (wd w)) = some (rd B (dgs (L + 1) (v + 1) (st s)) (wd w'))
        rw [succ_odd e, a, i]; exact R.z10 _ _
      · next w' t =>
        rw [t] at i; cases h; refine ⟨9, Nat.zero_le _, ?_⟩
        show steps δ 9 (vt C (st (dg (L + 1) v :: s)) (wd w)) = some (rd B (dgs (L + 1) (v + 1) (st s)) (wd w'))
        rw [succ_odd e, a, i]; exact R.z00 _ _
      · cases h
    · next e =>
      have a : st (dg (L + 1) v :: s) = put o (dgs L (v / 2) (st s)) := by
        show put (dig v) _ = _; rw [dig_odd (by omega)]
      split at h
      · next w' t =>
        rw [t] at i; cases h; refine ⟨8, Nat.zero_le _, ?_⟩
        simp only [st_mk]
        rw [a, i, show wd (0 :: 1 :: 1 :: addz 1 w') = app [true, false, true, false, true, false] (wd w') by
          show cons true (cons false (cons true (cons false (cons true (wd (addz 1 w')))))) = _
          rw [wd_addz]; rfl]
        exact R.o1 _ _
      · next w' t =>
        rw [t] at i; cases h; refine ⟨3, Nat.zero_le _, ?_⟩
        simp only [st_mk]
        rw [a, i, wd_addz]; exact R.o0 _ _
      · next w' t =>
        rw [t] at i; cases h; refine ⟨3, Nat.zero_le _, ?_⟩
        simp only [st_mk]
        rw [a, i]; exact R.o0 _ _
      · cases h
  case h_18 s w =>
    have i := two_is w
    simp only [StB.cfg]
    split at h
    · next w' t => rw [t] at i; cases h; rw [i, st_pushD]; exact ⟨3, Nat.zero_le _, R.q10 _ _⟩
    · next w' t => rw [t] at i; cases h; rw [i, st_pushD]; exact ⟨9, Nat.zero_le _, R.q00 _ _⟩
    · next w' t => rw [t] at i; cases h; rw [i]; exact ⟨2, Nat.zero_le _, R.q01 _ _⟩
    · cases h
  case h_19 => cases h

/-- One jump or one rule. -/
def nextB (tw : Bool) (T : Array (Nat × Nat)) (f : Nat) (s : StB) : Option (StB × Nat) :=
  match s with
  | ⟨.rd, l, w⟩ =>
    match jump T f l w with
    | some r => some r
    | none => ruleB tw T f ⟨.rd, l, w⟩
  | s => ruleB tw T f s

theorem nextB_sound (R : Rules δ B C) {D : Q} {tw : Bool} (W : Twin δ B D tw) {T : Array (Nat × Nat)} (hT : Right T)
    {f : Nat} {s s' : StB} {b : Nat} (h : nextB tw T f s = some (s', b)) :
    ∃ c, b ≤ c ∧ steps δ c (s.cfg B C D) = some (s'.cfg B C D) := by
  unfold nextB at h
  split at h
  · next l w =>
    split at h
    · next r e => cases h; exact jump_sound R hT e
    · exact ruleB_sound R W hT h
  · exact ruleB_sound R W hT h

/-- At most `g` rules, until `N` steps are made for sure; the answer is whether they are. -/
def followB (tw : Bool) (T : Array (Nat × Nat)) (f N : Nat) : Nat → StB → Nat → Bool
  | 0, _, n => decide (N ≤ n)
  | g + 1, s, n =>
    if N ≤ n then true else
      match nextB tw T f s with
      | none => false
      | some (s', b) => followB tw T f N g s' (n + b)

/-- **If `followB` says so, the machine makes `N` steps without a halt.** -/
theorem followB_sound (R : Rules δ B C) {D : Q} {tw : Bool} (W : Twin δ B D tw) {T : Array (Nat × Nat)} (hT : Right T)
    {f N : Nat} {x : Cfg Q} : ∀ (g : Nat) {s : StB} {n m : Nat}, n ≤ m → steps δ m x = some (s.cfg B C D) →
      followB tw T f N g s n = true → ∃ y, steps δ N x = some y := by
  have fin : ∀ {n : Nat} {y : Cfg Q}, steps δ n x = some y → N ≤ n → ∃ y, steps δ N x = some y := by
    intro n y h hN
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hN
    exact steps_le δ h
  intro g
  induction g with
  | zero => intro s n m hm h hr; exact fin h (Nat.le_trans (of_decide_eq_true hr) hm)
  | succ g ih =>
    intro s n m hm h hr
    simp only [followB] at hr
    split at hr
    · next hN => exact fin h (Nat.le_trans hN hm)
    · split at hr
      · cases hr
      · next s' b e =>
        obtain ⟨c, hc, e⟩ := nextB_sound R W hT e
        exact ih (Nat.add_le_add hm hc) (steps_seq δ h e) hr

end TM.Multiplier
