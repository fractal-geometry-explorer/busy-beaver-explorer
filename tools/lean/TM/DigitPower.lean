import TM.DigitVisit
import TM.RLE

/-!
# Digit words with repeated pieces, through the events at the last digit

`TM/DigitVisit.lean` makes many visits of a growing end at once on a word of digits, until a hit reaches the last digit.  Such
an event is a run of the machine itself, and it leaves words with long runs of `0` and of `1 0 0`.  This file

* counts repeated pieces of any kind (`PW`), and
* adds *frames*: a hit walks through a long run of a word `w` behind a short word `pre`, and `Frame.ok` checks, once for all
  lengths, what `c` copies of `w` become (`Frame.many`);
* finds rules while it runs, each checked before it is used: for short words (`learn`), for words that live on a long run
  (`eat`, `Eater.many`), and for hits that open many frames one inside the other (`findN`, `Nest.many`);
* tells how many hits are possible when a word has fewer than asked for (`hits`), so that the visit of an overflow is found in
  one pass;
* gives the visits as a jump (`leap`) for the run-length simulator of `TM/RLE.lean`: the cells to the right are read as a word
  of digits (`parse`), the visits are made over the blank cells to the left (all of them blank: as many as the word allows),
  and the word is written back (`render`).

So one run goes from blank tape through the events; `far_run`.
-/

namespace TM.DigitPower

open TM.DigitVisit

/-- `n` copies of `w` in front of a word. -/
def pow : Nat → List Nat → List Nat → List Nat
  | 0, _, T => T
  | n + 1, w, T => w ++ pow n w T

theorem pow_add (a b : Nat) (w T : List Nat) : pow (a + b) w T = pow a w (pow b w T) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [show a + 1 + b = (a + b) + 1 by omega, pow, pow, ih]

theorem units_eq (n : Nat) (T : List Nat) : units n T = pow n [1, 0] T := by
  induction n with
  | zero => rfl
  | succ n ih => rw [units, pow, ih]; rfl

theorem pow_append (n : Nat) (w S T : List Nat) : pow n w S ++ T = pow n w (S ++ T) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow, pow, List.append_assoc, ih]

theorem pow_zero_eq (n : Nat) (T : List Nat) : pow n [0] T = List.replicate n 0 ++ T := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow, ih]; rfl

/-! ## Tail steps and frames -/

section
variable {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {F B : Q} (M : Moves δ F B)
include M

/-- The last of the `k + 1` visits leaves the head of the word: the rest is one more hit. -/
theorem hit_tail {k b e : Nat} {T T₁ V : List Nat} (h : Viss δ F B 0 k ((2 + b) :: T) ((e + 1) :: T₁)) (h' : Hit δ F B 0 T₁ V) :
    Hit δ F B 0 ((k + 1) :: b :: T) (1 :: (List.replicate e 0 ++ V)) := by
  have v : Vis δ F B 0 ((e + 1) :: T₁) (0 :: (List.replicate e 0 ++ V)) := ⟨e + 1, _, _, rfl, rfl, h'⟩
  have g := Hit.pos M (h.add (Chain.one v))
  exact ⟨g.1, fun b L => (g.2 b L).le (by omega)⟩

theorem hit_end {k b d : Nat} {T T₁ V : List Nat} (h : Viss δ F B 0 k ((2 + b) :: T) (0 :: T₁)) (h' : Hit δ F B 0 T₁ (d :: V)) :
    Hit δ F B 0 ((k + 1) :: b :: T) ((d + 1) :: V) := by
  have v : Vis δ F B 0 (0 :: T₁) (d :: V) := ⟨0, _, _, rfl, rfl, h'⟩
  have g := Hit.pos M (h.add (Chain.one v))
  exact ⟨g.1, fun b L => (g.2 b L).le (by omega)⟩

end

/-- One hit of `P` in front of an unknown rest, up to the hit it ends with: the finished digits, the word that takes that hit,
and the hits passed on before. -/
def tailF : List Nat → Option (List Nat × List Nat × Nat)
  | (k + 1) :: b :: P =>
    match feedV (feed 1000) k ((2 + b) :: P) with
    | some ((e + 1) :: P', c) => some (1 :: List.replicate e 0, P', c)
    | _ => none
  | _ => none

/-- `j` of them. -/
def tails : Nat → List Nat → Option (List Nat × List Nat × Nat)
  | 0, P => some ([], P, 0)
  | j + 1, P =>
    match tailF P with
    | none => none
    | some (E, P', c) =>
      match tails j P' with
      | none => none
      | some (E', P'', c') => some (E ++ E', P'', c + c')

/-- A hit of `pre w^c` becomes `E` and a hit of `pre`, after `p` hits on the rest. -/
structure Frame where
  pre : List Nat
  w : List Nat
  j : Nat
  c : Nat
  E : List Nat
  p : Nat

def Frame.ok (r : Frame) : Bool :=
  decide (tails r.j (r.pre ++ pow r.c r.w []) = some (r.E, r.pre, r.p)) && (decide (r.w = [1, 0]) || decide (r.p = 0))

section
variable {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {F B : Q} (M : Moves δ F B)
include M

theorem tails_sound (j : Nat) : ∀ {P E P' : List Nat} {c : Nat}, tails j P = some (E, P', c) → ∀ {T T' V : List Nat},
    Hits δ F B 0 c T T' → Hit δ F B 0 (P' ++ T') V → Hit δ F B 0 (P ++ T) (E ++ V) := by
  induction j with
  | zero =>
    intro P E P' c e T T' V h h'
    simp only [tails, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨_, rfl⟩ := h
    exact h'
  | succ j ih =>
    intro P E P' c e T T' V h h'
    simp only [tails] at e
    split at e
    · cases e
    · rename_i E₁ P₁ c₁ e₁
      split at e
      · cases e
      · rename_i E₂ P₂ c₂ e₂
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        obtain ⟨s₁, s₂, U, _, g₁, g₂⟩ := h.split
        have g := ih e₂ (g₂.le (Nat.zero_le _)) h'
        unfold tailF at e₁
        split at e₁
        · rename_i k b P
          split at e₁
          · rename_i e P₃ c₃ e₃
            simp only [Option.some.injEq, Prod.mk.injEq] at e₁
            obtain ⟨rfl, rfl, rfl⟩ := e₁
            have v := feedV_sound (feed_sound M 1000) _ _ _ _ e₃ _ _ _ (g₁.le (Nat.zero_le _))
            have := hit_tail M v g
            simpa [List.append_assoc] using this
          · cases e₁
        · cases e₁

theorem Frame.many {r : Frame} (ok : r.ok = true) (m : Nat) : ∀ {Y Y' V : List Nat}, Hits δ F B 0 (m * r.p) Y Y' →
    Hit δ F B 0 (r.pre ++ Y') V → Hit δ F B 0 (r.pre ++ pow (m * r.c) r.w Y) (pow m r.E V) := by
  simp only [Frame.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  induction m with
  | zero => intro Y Y' V h h'; rw [Nat.zero_mul] at h ⊢; obtain ⟨_, rfl⟩ := h; exact h'
  | succ m ih =>
    intro Y Y' V h h'
    rw [Nat.succ_mul, Nat.add_comm] at h
    obtain ⟨s₁, s₂, U, _, g₁, g₂⟩ := h.split
    have g := ih (g₂.le (Nat.zero_le _)) h'
    have z : Hits δ F B 0 r.p (pow (m * r.c) r.w Y) (pow (m * r.c) r.w U) := by
      rcases ok.2 with e | e
      · rw [e, ← units_eq, ← units_eq]
        exact (Hits.units M _ g₁).le (Nat.zero_le _)
      · rw [e] at g₁ ⊢
        obtain ⟨_, rfl⟩ := g₁
        exact ⟨rfl, rfl⟩
    have := tails_sound M r.j ok.1 z g
    rw [List.append_assoc, pow_append, List.nil_append, ← pow_add] at this
    rw [Nat.succ_mul, Nat.add_comm (m * r.c)]
    exact this

end

/-! ## Words -/

/-- A hit passes the word. -/
def frozen (w : List Nat) : Bool := decide (feed 1000 w = some (w, 1))

/-- A word of digits with repeated pieces. -/
inductive PW where
  | nil
  | d (a : Nat) (W : PW)
  | p (w : List Nat) (n : Nat) (W : PW)
  deriving Repr

namespace PW

def digits : PW → List Nat
  | nil => []
  | d a W => a :: W.digits
  | p w n W => pow n w W.digits

/-- `n` copies in front, counted with copies that are there. -/
def join (w : List Nat) (n : Nat) (W : PW) : PW :=
  if n = 0 then W else
  match W with
  | p w' m W' => if w' = w then p w (n + m) W' else p w n W
  | W => p w n W

/-- The same, with `(1 0)^n 0 (1 0 0)^m` as `(1 0)^(n - 1) (1 0 0)^(m + 1)`. -/
def pushU (w : List Nat) (n : Nat) (W : PW) : PW :=
  match n, W with
  | n + 1, d 0 (p w' m W') =>
    if w = [1, 0] ∧ w' = [1, 0, 0] then join w n (p w' (m + 1) W')
    else match m, W' with
      | 1, d 0 W'' => if w = [1, 0] ∧ w' = [1, 0] then join w n (join [1, 0, 0] 2 W'') else join w (n + 1) W
      | _, _ => join w (n + 1) W
  | n, W => join w n W

def pushA (a : Nat) (W : PW) : PW :=
  match a, W with
  | 1, d 0 W => pushU [1, 0] 1 W
  | 1, p w (n + 1) W' => if w = [0] then pushU [1, 0] 1 (join w n W') else d 1 W
  | 0, p w n W' => if w = [0] then p w (n + 1) W' else d 0 W
  | a, W => d a W

def raw : List Nat → PW → PW
  | [], W => W
  | a :: l, W => d a (raw l W)

/-- The first digit and the rest. -/
def pop : PW → Option (Nat × PW)
  | nil => none
  | d a W => some (a, W)
  | p _ 0 W => W.pop
  | p [] _ W => W.pop
  | p (a :: w) (n + 1) W => some (a, raw w (if n = 0 then W else p (a :: w) n W))

/-- The rest after the digits `l`, if the word begins with them. -/
def strip : List Nat → PW → Option PW
  | [], W => some W
  | a :: l, W =>
    match W.pop with
    | none => none
    | some (b, W) => if a = b then strip l W else none

/-- The words that are counted from their first digit only. -/
def plainW (w : List Nat) : Bool := w = [0] || w = [1, 0] || w = [1, 0, 0]

/-- Copies in front of `W` one by one. -/
def absorb (w : List Nat) : Nat → Nat → PW → Nat × PW
  | 0, n, W => (n, W)
  | t + 1, n, W =>
    match (match W with
      | p w' m _ => if w' = w ∨ 8 < m then none else strip w W
      | _ => strip w W) with
    | some T => absorb w t (n + 1) T
    | none => (n, W)

/-- `n` copies in front, with the copies there. -/
def pushP (w : List Nat) (n : Nat) (W : PW) : PW :=
  if plainW w then pushU w n W else join w (absorb w 64 n W).1 (absorb w 64 n W).2

/-- A digit in front; `a (w a)^n` is `(a w)^n a` when that may be a word that hits pass. -/
def pushD (a : Nat) : PW → PW
  | p w n W =>
    if plainW w || frozen w || decide (w ≠ w.dropLast ++ [a]) then pushA a (p w n W)
    else pushP (a :: w.dropLast) n (pushD a W)
  | W => pushA a W

def pushL : List Nat → PW → PW
  | [], W => W
  | a :: l, W => (pushL l W).pushD a

def zeros (a : Nat) (W : PW) : PW := if a < 12 then pushL (List.replicate a 0) W else join [0] a W

theorem pow_nil (n : Nat) (T : List Nat) : pow n [] T = T := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow, ih]; rfl

theorem digits_join (w : List Nat) (n : Nat) (W : PW) : (join w n W).digits = pow n w W.digits := by
  unfold join
  split
  · rename_i h; rw [h]; rfl
  · split
    · split
      · rename_i h; rw [digits, digits, h, pow_add]
      · rfl
    · rfl

theorem units_zero (n m : Nat) (T : List Nat) : pow (n + 1) [1, 0] (0 :: pow m [1, 0, 0] T) = pow n [1, 0] (pow (m + 1) [1, 0, 0] T) := by
  rw [pow_add]; rfl

theorem digits_pushU (w : List Nat) (n : Nat) (W : PW) : (pushU w n W).digits = pow n w W.digits := by
  unfold pushU
  split
  · split
    · rename_i h
      obtain ⟨rfl, rfl⟩ := h
      rw [digits_join]; exact (units_zero _ _ _).symm
    · split
      · split
        · rename_i h
          obtain ⟨rfl, rfl⟩ := h
          rw [digits_join, digits_join]; exact (units_zero _ 1 _).symm
        · rw [digits_join]
      · rw [digits_join]
  · rw [digits_join]

theorem digits_pushA (a : Nat) (W : PW) : (W.pushA a).digits = a :: W.digits := by
  unfold pushA
  split
  · rw [digits_pushU]; rfl
  · split
    · rename_i h; rw [digits_pushU, digits_join, h]; rfl
    · rfl
  · split
    · rename_i h; rw [h]; rfl
    · rfl
  · rfl

theorem digits_raw (l : List Nat) (W : PW) : (raw l W).digits = l ++ W.digits := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [raw, digits, ih]; rfl

theorem digits_pop : ∀ {W : PW} {a : Nat} {T : PW}, W.pop = some (a, T) → W.digits = a :: T.digits
  | nil, _, _, h => by cases h
  | d a W, b, T, h => by simp only [pop, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | p _ 0 W, b, T, h => by rw [pop] at h; exact digits_pop (W := W) h
  | p [] (n + 1) W, b, T, h => by rw [pop] at h; rw [digits, pow_nil]; exact digits_pop (W := W) h; simp
  | p (a :: w) (n + 1) W, b, T, h => by
    simp only [pop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [digits_raw]
    by_cases e : n = 0 <;> simp [e, digits, pow]

theorem digits_none {W : PW} (h : W.pop = none) : W.digits = [] := by
  induction W with
  | nil => rfl
  | d a W _ => cases h
  | p w n W ih =>
    match w, n with
    | _, 0 => rw [pop] at h; exact ih h
    | [], n + 1 => rw [pop] at h; rw [digits, pow_nil]; exact ih h; simp
    | a :: w, n + 1 => simp [pop] at h

theorem digits_strip (l : List Nat) : ∀ {W T : PW}, strip l W = some T → W.digits = l ++ T.digits := by
  induction l with
  | nil => intro W T h; simp only [strip, Option.some.injEq] at h; rw [h]; rfl
  | cons a l ih =>
    intro W T h
    simp only [strip] at h
    split at h
    · cases h
    · rename_i b W' e
      split at h
      · rename_i e'; rw [digits_pop e, ih h, e']; rfl
      · cases h

theorem digits_absorb (w : List Nat) (t : Nat) : ∀ (n : Nat) (W : PW), pow (absorb w t n W).1 w (absorb w t n W).2.digits = pow n w W.digits := by
  induction t with
  | zero => intro n W; rfl
  | succ t ih =>
    intro n W
    unfold absorb
    split
    · rename_i T h
      have h : strip w W = some T := by
        split at h
        · split at h
          · cases h
          · exact h
        · exact h
      rw [ih, pow_add, digits_strip _ h]; rfl
    · rfl

theorem digits_pushP (w : List Nat) (n : Nat) (W : PW) : (pushP w n W).digits = pow n w W.digits := by
  unfold pushP
  split
  · exact digits_pushU _ _ _
  · rw [digits_join, digits_absorb]

theorem pow_turn (a : Nat) (v : List Nat) (n : Nat) (T : List Nat) : pow n (a :: v) (a :: T) = a :: pow n (v ++ [a]) T := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow, ih, pow]; simp

theorem digits_pushD (a : Nat) (W : PW) : (W.pushD a).digits = a :: W.digits := by
  induction W with
  | nil => exact digits_pushA a _
  | d b W _ => exact digits_pushA a _
  | p w n W ih =>
    unfold pushD
    split
    · exact digits_pushA a _
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Decidable.not_not] at h
      rw [digits_pushP, ih, pow_turn, ← h.2]; rfl

theorem digits_pushL (l : List Nat) (W : PW) : (pushL l W).digits = l ++ W.digits := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [pushL, digits_pushD, ih]; rfl

theorem digits_zeros (a : Nat) (W : PW) : (zeros a W).digits = List.replicate a 0 ++ W.digits := by
  unfold zeros
  split
  · exact digits_pushL _ _
  · rw [digits_join, pow_zero_eq]

end PW

open PW

section
variable {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {F B : Q}

theorem Hit.to0 {s : Nat} {T T' : List Nat} (h : Hit δ F B s T T') : Hit δ F B 0 T T' :=
  ⟨h.1, fun b L => (h.2 b L).le (Nat.zero_le _)⟩

theorem Hits.one' {s : Nat} {T T' : List Nat} (h : Hits δ F B s 1 T T') : Hit δ F B 0 T T' := by
  obtain ⟨_, _, _, _, h, rfl, rfl⟩ := h
  exact Hit.to0 h

end

/-! ## Eaters: a run of a short word `w` behind another short word that takes many hits -/

/-- A digit, or the run of `w` with `u` copies less than at the start. -/
inductive It where
  | d (a : Nat)
  | h (u : Nat)
  deriving DecidableEq

/-- The digits, for a run of `n` copies and a rest `X`. -/
def conc (w : List Nat) (n : Nat) : List It → List Nat → List Nat
  | [], X => X
  | .d a :: P, X => a :: conc w n P X
  | .h u :: P, X => pow (n - u) w (conc w n P X)

/-- At most this many copies are taken off in one round. -/
def low : Nat := 48

/-- A copy taken off when the run is in front. -/
def unroll (w : List Nat) : List It → List It
  | .h u :: P => if u < low then w.map .d ++ .h (u + 1) :: P else .h u :: P
  | P => P

theorem conc_append (w : List Nat) (n : Nat) (P S : List It) (X : List Nat) : conc w n (P ++ S) X = conc w n P (conc w n S X) := by
  induction P with
  | nil => rfl
  | cons i P ih => cases i <;> simp only [List.cons_append, conc, ih]

theorem conc_digits (w : List Nat) (n : Nat) (l X : List Nat) : conc w n (l.map .d) X = l ++ X := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, conc, ih, List.cons_append]

theorem conc_unroll {w : List Nat} {n : Nat} (hn : low ≤ n) (X : List Nat) : ∀ P : List It, conc w n (unroll w P) X = conc w n P X
  | [] => rfl
  | .d _ :: _ => rfl
  | .h u :: P => by
    show conc w n (if u < low then _ else _) X = _
    by_cases h : u < low
    · rw [ite_eq_left h, conc_append, conc_digits]
      simp only [conc]
      rw [show n - u = (n - (u + 1)) + 1 by omega]; rfl
    · rw [ite_eq_right h]

def walkV (w : List Nat) (H : List It → Option (List It × Nat)) : Nat → List It → Option (List It × Nat)
  | 0, S => some (S, 0)
  | k + 1, S =>
    match unroll w S with
    | .d a :: T =>
      match H T with
      | none => none
      | some (T', c) => (walkV w H k ((List.replicate a 0).map .d ++ T')).map fun x => (x.1, c + x.2)
    | _ => none

/-- One hit, as `feed`; a hit of `3` walks through the run. -/
def walk (w : List Nat) : Nat → List It → Option (List It × Nat)
  | 0, _ => none
  | f + 1, P =>
    match unroll w P with
    | [] => some ([], 1)
    | .d a :: T =>
      match (if a = 3 ∧ w = [1, 0, 0] then T else []) with
      | .h u :: T => (walk w f (.d 3 :: T)).map fun x => (.h u :: x.1, x.2)
      | _ =>
      match unroll w T with
      | .d b :: T =>
        match a with
        | 0 => some (.d (3 + b) :: T, 0)
        | k + 1 =>
          match walkV w (walk w f) (k + 1) (.d (2 + b) :: T) with
          | none => none
          | some (S, c) =>
            match unroll w S with
            | .d e :: S => some (.d (e + 1) :: S, c)
            | _ => none
      | _ => none
    | _ => none

/-- `p` hits. -/
def walks (w : List Nat) : Nat → List It → Option (List It × Nat)
  | 0, P => some (P, 0)
  | k + 1, P =>
    match walk w 1000 P with
    | none => none
    | some (P', c) => (walks w k P').map fun x => (x.1, c + x.2)

/-- After `p` hits `pre w^n post` is `E pre w^(n - u + v + v') post`, and `c` hits have gone on. -/
structure Eater where
  w : List Nat
  pre : List Nat
  post : List Nat
  p : Nat
  E : List Nat
  u : Nat
  v : Nat
  v' : Nat
  c : Nat

def Eater.ok (r : Eater) : Bool :=
  decide (0 < r.p) && (decide (r.E = []) || frozen r.E) &&
  decide (walks r.w r.p (r.pre.map .d ++ .h 0 :: r.post.map .d) =
    some ((r.E ++ (r.pre ++ pow r.v r.w [])).map .d ++ .h r.u :: (pow r.v' r.w r.post).map .d, r.c)) &&
  decide (r.u ≤ low)

section
variable {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {F B : Q} (M : Moves δ F B)

theorem walkV_sound {w : List Nat} {n : Nat} (hn : low ≤ n) {H : List It → Option (List It × Nat)}
    (G : ∀ P P' c, H P = some (P', c) → ∀ X X', Hits δ F B 0 c X X' → Hit δ F B 0 (conc w n P X) (conc w n P' X')) (k : Nat) :
    ∀ P P' c, walkV w H k P = some (P', c) → ∀ X X', Hits δ F B 0 c X X' → Viss δ F B 0 k (conc w n P X) (conc w n P' X') := by
  induction k with
  | zero =>
    intro P P' c e X X' hX
    simp only [walkV, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨_, rfl⟩ := hX
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro P P' c e X X' hX
    simp only [walkV] at e
    split at e
    · rename_i a T e₀
      split at e
      · cases e
      · rename_i T' c₁ e₁
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
        obtain ⟨⟨S, c₂⟩, e₂, rfl, rfl⟩ := e
        obtain ⟨s₁, s₂, U, _, g₁, g₂⟩ := hX.split
        have h₁ := G _ _ _ e₁ _ _ (g₁.le (Nat.zero_le _))
        have h₂ := ih _ _ _ e₂ _ _ (g₂.le (Nat.zero_le _))
        rw [conc_append, conc_digits] at h₂
        rw [← conc_unroll hn, e₀]
        exact ⟨0, 0, _, by omega, ⟨a, _, _, rfl, rfl, h₁⟩, h₂⟩
    · cases e

include M

theorem walk_sound {w : List Nat} {n : Nat} (hn : low ≤ n) (f : Nat) : ∀ P P' c, walk w f P = some (P', c) → ∀ X X', Hits δ F B 0 c X X' →
    Hit δ F B 0 (conc w n P X) (conc w n P' X') := by
  induction f with
  | zero => intro P P' c e; cases e
  | succ f ih =>
    intro P P' c e X X' hX
    rw [← conc_unroll hn]
    simp only [walk] at e
    split at e
    · rename_i e₀
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [e₀]
      exact Hits.one' hX
    · rename_i a T e₀
      rw [e₀]
      split at e
      · rename_i u T' e₂
        split at e₂
        · rename_i hw
          obtain ⟨rfl, rfl⟩ := hw
          subst e₂
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
          obtain ⟨⟨S, c'⟩, e₁, rfl, rfl⟩ := e
          have h := ih _ _ _ e₁ _ _ hX
          have := Frame.many M (r := ⟨[3], [1, 0, 0], 1, 1, [1, 0, 0], 0⟩) (by decide) (n - u) (Y := conc [1, 0, 0] n T' X)
            (Y' := conc [1, 0, 0] n T' X) (V := conc [1, 0, 0] n S X') (by rw [Nat.mul_zero]; exact ⟨rfl, rfl⟩) h
          rw [Nat.mul_one] at this
          exact this
        · cases e₂
      split at e
      · rename_i b T' e₁
        have hT : conc w n T X = b :: conc w n T' X := by rw [← conc_unroll hn, e₁]; rfl
        show Hit δ F B 0 (a :: conc w n T X) _
        rw [hT]
        split at e
        · simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          obtain ⟨_, rfl⟩ := hX
          exact Hit.zero M _ _
        · rename_i k _
          split at e
          · cases e
          · rename_i S c' e₂
            split at e
            · rename_i g S' e₃
              simp only [Option.some.injEq, Prod.mk.injEq] at e
              obtain ⟨rfl, rfl⟩ := e
              have h := walkV_sound hn ih _ _ _ _ e₂ _ _ hX
              rw [← conc_unroll hn X' S, e₃] at h
              have h := Hit.pos M h
              exact ⟨h.1, fun b L => (h.2 b L).le (by omega)⟩
            · cases e
      · cases e
    · cases e

theorem walks_sound {w : List Nat} {n : Nat} (hn : low ≤ n) (k : Nat) : ∀ P P' c, walks w k P = some (P', c) → ∀ X X', Hits δ F B 0 c X X' →
    Hits δ F B 0 k (conc w n P X) (conc w n P' X') := by
  induction k with
  | zero =>
    intro P P' c e X X' hX
    simp only [walks, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨_, rfl⟩ := hX
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro P P' c e X X' hX
    simp only [walks] at e
    split at e
    · cases e
    · rename_i P₁ c₁ e₁
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
      obtain ⟨⟨S, c₂⟩, e₂, rfl, rfl⟩ := e
      obtain ⟨s₁, s₂, U, _, g₁, g₂⟩ := hX.split
      exact ⟨0, 0, _, by omega, walk_sound M hn _ _ _ _ e₁ _ _ (g₁.le (Nat.zero_le _)), ih _ _ _ e₂ _ _ (g₂.le (Nat.zero_le _))⟩

theorem Hits.frozen {w : List Nat} (hw : frozen w = true) (m : Nat) {k : Nat} : ∀ {s : Nat} {T T' : List Nat}, Hits δ F B s k T T' →
    Hits δ F B s k (pow m w T) (pow m w T') := by
  have one : ∀ {s : Nat} {T T' : List Nat}, Hit δ F B s T T' → Hit δ F B s (w ++ T) (w ++ T') := fun h =>
    feed_sound M 1000 _ _ _ (of_decide_eq_true hw) _ _ _ (Chain.one h)
  have all : ∀ {s : Nat} {T T' : List Nat}, Hit δ F B s T T' → Hit δ F B s (pow m w T) (pow m w T') := by
    intro s T T' h
    induction m with
    | zero => exact h
    | succ m ih => exact one ih
  induction k with
  | zero => intro s T T' h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro s T T' h
    obtain ⟨s₁, s₂, U, l, h₁, h₂⟩ := h
    exact ⟨s₁, s₂, _, l, all h₁, ih h₂⟩

/-- `j` rounds. -/
theorem Eater.many {r : Eater} (ok : r.ok = true) (j : Nat) : ∀ {n : Nat} {X X' : List Nat}, low ≤ n →
    low + j * r.u ≤ n + j * (r.v + r.v') → Hits δ F B 0 (j * r.c) X X' →
    Hits δ F B 0 (j * r.p) (r.pre ++ pow n r.w (r.post ++ X))
      (pow j r.E (r.pre ++ pow (n + j * (r.v + r.v') - j * r.u) r.w (r.post ++ X'))) := by
  simp only [Eater.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_, hE⟩, hw⟩, hu⟩ := ok
  induction j with
  | zero =>
    intro n X X' _ _ h
    simp only [Nat.zero_mul] at h ⊢
    obtain ⟨_, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | succ j ih =>
    intro n X X' hn hl h
    rw [Nat.succ_mul, Nat.add_comm] at h
    obtain ⟨s₁, s₂, U, _, g₁, g₂⟩ := h.split
    have h₁ := walks_sound M hn _ _ _ _ hw _ _ (g₁.le (Nat.zero_le _))
    rw [conc_append, conc_append, conc_digits, conc_digits] at h₁
    simp only [conc] at h₁
    rw [conc_digits, conc_digits, Nat.sub_zero, List.append_assoc, List.append_assoc, pow_append, List.nil_append, pow_append,
      ← pow_add, ← pow_add] at h₁
    rw [Nat.succ_mul, Nat.succ_mul] at hl ⊢
    have hj : low ≤ n + (r.v + r.v') - r.u ∧ low + j * r.u ≤ n + (r.v + r.v') - r.u + j * (r.v + r.v') := by
      rcases Nat.le_total r.u (r.v + r.v') with hc | hc
      · have := Nat.mul_le_mul_left j hc
        omega
      · have := Nat.mul_le_mul_left j hc
        omega
    have h₂ := ih hj.1 hj.2 (g₂.le (Nat.zero_le _))
    have h₃ : Hits δ F B 0 (j * r.p) (r.E ++ (r.pre ++ pow (n + (r.v + r.v') - r.u) r.w (r.post ++ U)))
        (pow (j + 1) r.E (r.pre ++ pow (n + (r.v + r.v') - r.u + j * (r.v + r.v') - j * r.u) r.w (r.post ++ X'))) := by
      rcases hE with e | e
      · rw [e] at h₂ ⊢
        rw [PW.pow_nil] at h₂ ⊢
        exact h₂
      · exact Hits.frozen M e 1 h₂
    rw [show r.v + (n - r.u) + r.v' = n + (r.v + r.v') - r.u by omega] at h₁
    have := h₁.add h₃
    rw [Nat.succ_mul, Nat.add_comm (j * r.p)]
    rw [show n + (j * (r.v + r.v') + (r.v + r.v')) - (j * r.u + r.u) = n + (r.v + r.v') - r.u + j * (r.v + r.v') - j * r.u by omega]
    exact this

end

/-! ### Search for an eater -/

/-- The digits in front of the run, the copies taken off, and the items behind it. -/
def cut : List It → Option (List Nat × Nat × List It)
  | [] => none
  | .h u :: P => some ([], u, P)
  | .d a :: P => (cut P).map fun x => (a :: x.1, x.2)

def plain : List It → Option (List Nat)
  | [] => some []
  | .h _ :: _ => none
  | .d a :: P => (plain P).map (a :: ·)

/-- `A` without `l` at its end. -/
def chop (A l : List Nat) : Option (List Nat) :=
  let n := A.length - l.length
  if l.length ≤ A.length ∧ A.drop n = l then some (A.take n) else none

/-- `E` and `v` when `A` is `E pre w^v`, `v < t`. -/
def tail (w pre : List Nat) : Nat → List Nat → Nat → Option (List Nat × Nat)
  | 0, _, _ => none
  | t + 1, A, v =>
    match (chop A pre).filter fun E => E = [] || frozen E with
    | some E => some (E, v)
    | none =>
      match chop A w with
      | some A => tail w pre t A (v + 1)
      | none => none

/-- The eater after `p` hits that made `P`, if `pre` and `post` are there again. -/
def again (w pre post : List Nat) (p : Nat) (P : List It) (c : Nat) : Option Eater :=
  match cut P with
  | none => none
  | some (A, u, S) =>
    match plain S with
    | none => none
    | some S =>
      let v' := (S.length - post.length) / w.length
      if low < u ∨ S ≠ pow v' w post then none else
      (tail w pre 8 A 0).map fun x => ⟨w, pre, post, p, x.1, u, x.2, v', c⟩

/-- Up to `t` hits more; `none` when the rest must be known. -/
def seek (w pre post : List Nat) : Nat → Nat → List It → Nat → Option (Option Eater)
  | 0, _, _, _ => some none
  | t + 1, q, P, c =>
    match walk w 1000 P with
    | none => none
    | some (P, c') =>
      if 300 < P.length then some none else
      match again w pre post (q + 1) P (c + c') with
      | some r => some (some r)
      | none => seek w pre post t (q + 1) P (c + c')

/-- The digits in front of a long run (last one first), its word, its length and what follows. -/
def ahead : PW → List Nat → Option (List Nat × List Nat × Nat × PW)
  | .nil, _ => none
  | .d a W, l => if 12 < a ∨ 24 < l.length then none else ahead W (a :: l)
  | .p w n W, l =>
    if 64 ≤ n then (if l = [] then none else some (l, w, n, W))
    else if 8 < n ∨ 24 < l.length then none else ahead W ((pow n w []).reverse ++ l)

/-- `post` (last digit first) is made longer until the eater shows. -/
def seeks (w pre : List Nat) : Nat → List Nat → PW → Option (Eater × PW)
  | 0, _, _ => none
  | t + 1, post, X =>
    match seek w pre post.reverse 24 0 (pre.map .d ++ .h 0 :: post.reverse.map .d) 0 with
    | some (some r) => some (r, X)
    | some none => none
    | none =>
      match X.pop with
      | none => none
      | some (a, X) => if 12 < a then none else seeks w pre t (a :: post) X

/-- The rounds for `k` hits and `n` copies. -/
def Eater.rounds (r : Eater) (k n : Nat) : Nat :=
  if r.u ≤ r.v + r.v' then k / r.p else min (k / r.p) ((n - low) / (r.u - (r.v + r.v')))

/-- An eater in front of `W`, the length of its run, the rounds for `k` hits, and what follows. -/
def eat (k : Nat) (W : PW) : Option (Eater × Nat × Nat × PW) :=
  if k < 1000 then none else
  match ahead W [] with
  | none => none
  | some (l, w, _, X) =>
    if 3 < w.length ∨ frozen w = true then none else
    match seeks w l.reverse 48 [] X with
    | none => none
    | some (r, _) =>
      match strip r.pre W with
      | some (p w' n T) =>
        match strip r.post T with
        | none => none
        | some X =>
          if w' = r.w ∧ r.ok = true ∧ low ≤ n ∧ low + r.rounds k n * r.u ≤ n + r.rounds k n * (r.v + r.v') ∧
            r.rounds k n * r.p ≤ k ∧ 0 < r.rounds k n then some (r, n, r.rounds k n, X) else none
      | _ => none

theorem eat_spec {k : Nat} {W X : PW} {r : Eater} {n j : Nat} (h : eat k W = some (r, n, j, X)) :
    W.digits = r.pre ++ pow n r.w (r.post ++ X.digits) ∧ r.ok = true ∧ low ≤ n ∧
      low + j * r.u ≤ n + j * (r.v + r.v') ∧ j * r.p ≤ k ∧ 0 < j := by
  unfold eat at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      split at h
      · cases h
      · split at h
        · rename_i e₁
          split at h
          · cases h
          · rename_i e₂
            split at h
            · rename_i hc
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              rw [digits_strip _ e₁, digits, hc.1, digits_strip _ e₂]
              exact ⟨rfl, hc.2⟩
            · cases h
        · cases h

/-! ## Nested frames: a hit of `pre w T` that comes to a hit of `pre T` and goes on with what that leaves -/

/-- The hits that go on to the rest before the inner hit, and those that go on to what it leaves behind `U`; `none` without the
inner hit. -/
abbrev Ev := Nat × Option Nat

def Ev.add : Ev → Ev → Option Ev
  | (c, none), (c', o) => some (c + c', o)
  | (c, some a), (c', none) => some (c, some (a + c'))
  | _, _ => none

def nestV (H : List Nat → Option (List Nat × Ev)) : Nat → List Nat → Option (List Nat × Ev)
  | 0, S => some (S, 0, none)
  | _ + 1, [] => none
  | k + 1, a :: T =>
    match H T with
    | none => none
    | some (T', e) =>
      match nestV H k (List.replicate a 0 ++ T') with
      | none => none
      | some (S, e') => (e.add e').map fun e => (S, e)

/-- One hit, as `feed`, where a hit of `pre` leaves `U`; not at the start (`top`). -/
def nest (pre U : List Nat) : Nat → Bool → List Nat → Option (List Nat × Ev)
  | 0, _, _ => none
  | f + 1, top, P =>
    if top = false ∧ P = pre then some (U, 0, some 0) else
    match P with
    | [] => some ([], 1, none)
    | 0 :: a :: T => some ((3 + a) :: T, 0, none)
    | (k + 1) :: a :: T =>
      match nestV (nest pre U f false) (k + 1) ((2 + a) :: T) with
      | some (b :: T, e) => some ((b + 1) :: T, e)
      | _ => none
    | _ => none

/-- If a hit of `pre T'` leaves `U Y`, a hit of `pre w^m T` leaves `U V^m Y'`: `T` has had `m c` hits and `Y` `m a`. -/
structure Nest where
  pre : List Nat
  w : List Nat
  U : List Nat
  V : List Nat
  c : Nat
  a : Nat

def Nest.ok (r : Nest) : Bool :=
  decide (nest r.pre r.U 1000 true (r.pre ++ r.w) = some (r.U ++ r.V, r.c, some r.a)) &&
  (decide (r.c = 0) || frozen r.w) && (decide (r.a = 0) || frozen r.V)

section
variable {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {F B : Q}

/-- What `Ev` says of the rest. -/
def Goes (δ : Q → Bool → Option (Bool × Dir × Q)) (F B : Q) (pre U : List Nat) : Ev → List Nat → List Nat → Prop
  | (c, none), T, T' => Hits δ F B 0 c T T'
  | (c, some a), T, T' => ∃ T₁ Y, Hits δ F B 0 c T T₁ ∧ Hit δ F B 0 (pre ++ T₁) (U ++ Y) ∧ Hits δ F B 0 a Y T'

theorem Goes.split {pre U : List Nat} {e e' g : Ev} (h : e.add e' = some g) {T T' : List Nat} (hg : Goes δ F B pre U g T T') :
    ∃ S, Goes δ F B pre U e T S ∧ Goes δ F B pre U e' S T' := by
  match e, e', h with
  | (c, none), (c', none), h =>
    simp only [Ev.add, Option.some.injEq] at h
    subst h
    obtain ⟨_, _, S, _, h₁, h₂⟩ := Chain.split hg
    exact ⟨S, h₁.le (Nat.zero_le _), h₂.le (Nat.zero_le _)⟩
  | (c, none), (c', some a), h =>
    simp only [Ev.add, Option.some.injEq] at h
    subst h
    obtain ⟨T₁, Y, h₀, h₃, h₄⟩ := hg
    obtain ⟨_, _, S, _, h₁, h₂⟩ := h₀.split
    exact ⟨S, h₁.le (Nat.zero_le _), T₁, Y, h₂.le (Nat.zero_le _), h₃, h₄⟩
  | (c, some a), (c', none), h =>
    simp only [Ev.add, Option.some.injEq] at h
    subst h
    obtain ⟨T₁, Y, h₀, h₃, h₄⟩ := hg
    obtain ⟨_, _, S, _, h₁, h₂⟩ := h₄.split
    exact ⟨S, ⟨T₁, Y, h₀, h₃, h₁.le (Nat.zero_le _)⟩, h₂.le (Nat.zero_le _)⟩
  | (c, some a), (c', some b), h => cases h

theorem nestV_sound {pre U : List Nat} {H : List Nat → Option (List Nat × Ev)}
    (G : ∀ P P' e, H P = some (P', e) → ∀ T T', Goes δ F B pre U e T T' → Hit δ F B 0 (P ++ T) (P' ++ T')) (k : Nat) :
    ∀ P P' e, nestV H k P = some (P', e) → ∀ T T', Goes δ F B pre U e T T' → Viss δ F B 0 k (P ++ T) (P' ++ T') := by
  induction k with
  | zero =>
    intro P P' e h T T' hT
    simp only [nestV, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨_, rfl⟩ := hT
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro P P' e h T T' hT
    cases P with
    | nil => cases h
    | cons a P =>
      simp only [nestV] at h
      split at h
      · cases h
      · rename_i P₁ e₁ h₁
        split at h
        · cases h
        · rename_i P₂ e₂ h₂
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨g, hg, rfl, rfl⟩ := h
          obtain ⟨S, s₁, s₂⟩ := Goes.split hg hT
          exact ⟨0, 0, _, by omega, ⟨a, P ++ T, P₁ ++ S, rfl, by rw [List.append_assoc], G _ _ _ h₁ _ _ s₁⟩, ih _ _ _ h₂ _ _ s₂⟩

variable (M : Moves δ F B)
include M

theorem nest_sound {pre U : List Nat} (f : Nat) : ∀ top P P' e, nest pre U f top P = some (P', e) → ∀ T T',
    Goes δ F B pre U e T T' → Hit δ F B 0 (P ++ T) (P' ++ T') := by
  induction f with
  | zero => intro top P P' e h; cases h
  | succ f ih =>
    intro top P P' e h T T' hT
    simp only [nest] at h
    split at h
    · rename_i hp
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨T₁, Y, ⟨_, rfl⟩, h₁, _, rfl⟩ := hT
      rw [hp.2]; exact h₁
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Hits.one' hT
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨_, rfl⟩ := hT
        exact Hit.zero M _ _
      · split at h
        · rename_i e₁
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h := Hit.pos M (nestV_sound (ih false) _ _ _ _ e₁ _ _ hT)
          exact ⟨h.1, fun b L => (h.2 b L).le (by omega)⟩
        · cases h
      · cases h

theorem Nest.many {r : Nest} (ok : r.ok = true) (m : Nat) : ∀ {T T' Y Y' : List Nat}, Hits δ F B 0 (m * r.c) T T' →
    Hit δ F B 0 (r.pre ++ T') (r.U ++ Y) → Hits δ F B 0 (m * r.a) Y Y' →
    Hit δ F B 0 (r.pre ++ pow m r.w T) (r.U ++ pow m r.V Y') := by
  simp only [Nest.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  have pass : ∀ {w : List Nat} {c : Nat}, c = 0 ∨ frozen w = true → ∀ (m : Nat) {T T' : List Nat}, Hits δ F B 0 c T T' →
      Hits δ F B 0 c (pow m w T) (pow m w T') := by
    intro w c h m T T' hT
    rcases h with rfl | h
    · obtain ⟨_, rfl⟩ := hT; exact ⟨rfl, rfl⟩
    · exact Hits.frozen M h m hT
  induction m with
  | zero =>
    intro T T' Y Y' h₁ h₂ h₃
    rw [Nat.zero_mul] at h₁ h₃
    obtain ⟨_, rfl⟩ := h₁
    obtain ⟨_, rfl⟩ := h₃
    exact h₂
  | succ m ih =>
    intro T T' Y Y' h₁ h₂ h₃
    rw [Nat.succ_mul, Nat.add_comm] at h₁
    rw [Nat.succ_mul] at h₃
    obtain ⟨_, _, S, _, g₁, g₂⟩ := h₁.split
    obtain ⟨_, _, Z, _, k₁, k₂⟩ := h₃.split
    have g := ih (g₂.le (Nat.zero_le _)) h₂ (k₁.le (Nat.zero_le _))
    have := nest_sound M _ _ _ _ _ ok.1.1 (pow m r.w T) (pow m r.V Y')
      ⟨_, _, pass ok.1.2 m (g₁.le (Nat.zero_le _)), g, pass ok.2 m (k₂.le (Nat.zero_le _))⟩
    rw [List.append_assoc, List.append_assoc] at this
    exact this

end

/-! ### Search for a nested frame -/

/-- The rule for given `U`, if `pre w` shows it. -/
def Nest.of (pre w U : List Nat) : Option Nest :=
  match nest pre U 1000 true (pre ++ w) with
  | some (S, c, some a) => if S.take U.length = U then some ⟨pre, w, U, S.drop U.length, c, a⟩ else none
  | _ => none

/-- How many digits the words have in common. -/
def same : List Nat → List Nat → Nat
  | a :: l, b :: m => if a = b then same l m + 1 else 0
  | _, _ => 0

/-- `U` is found where the hits of `pre w^4 post` and `pre w^5 post` part. -/
def Nest.guess (pre w post : List Nat) : Option (Option Nest) :=
  match feed 1000 (pre ++ pow 4 w post), feed 1000 (pre ++ pow 5 w post) with
  | some (R, _), some (R', _) =>
    if R'.length ≤ R.length then some none else
    let i := R.length - same R.reverse R'.reverse
    some ((List.range (same R R' + 1 - i)).findSome? fun j => (Nest.of pre w (R.take (i + j))).filter Nest.ok)
  | _, _ => none

def Nest.guesses (pre w : List Nat) : Nat → List Nat → PW → Option Nest
  | 0, _, _ => none
  | t + 1, post, X =>
    match Nest.guess pre w post.reverse with
    | some r => r
    | none =>
      match X.pop with
      | none => none
      | some (a, X) => if 40 < a then none else Nest.guesses pre w t (a :: post) X

/-- A nested frame in front of `W`, with the length of its run and what follows. -/
def findN (W : PW) : Option (Nest × Nat × PW) :=
  match ahead W [] with
  | none => none
  | some (l, w, _, X) =>
    let pre := l.reverse
    if w = [1, 0] ∨ pre.head? = some 0 then none else
    match (match (Nest.of pre w []).filter Nest.ok with
      | some r => some r
      | none => Nest.guesses pre w 48 [] X) with
    | none => none
    | some r =>
      match strip r.pre W with
      | some (p w' n T) => if w' = r.w ∧ r.ok = true ∧ 4 ≤ n then some (r, n, T) else none
      | _ => none

theorem findN_spec {W T : PW} {r : Nest} {n : Nat} (h : findN W = some (r, n, T)) :
    W.digits = r.pre ++ pow n r.w T.digits ∧ r.ok = true ∧ 4 ≤ n := by
  unfold findN at h
  split at h
  · cases h
  · simp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i e₁
          split at h
          · rename_i hc
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            rw [digits_strip _ e₁, digits, hc.1]
            exact ⟨rfl, hc.2⟩
          · cases h
        · cases h

/-- The shortest word that `V` is a power of, and the power. -/
def root (V : List Nat) : List Nat × Nat :=
  match (List.range V.length).find? fun i => V = pow (V.length / (i + 1)) (V.take (i + 1)) [] with
  | some i => (V.take (i + 1), V.length / (i + 1))
  | none => (V, 1)

theorem root_spec (V : List Nat) : pow (root V).2 (root V).1 [] = V := by
  unfold root
  split
  · rename_i h
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    exact this.symm
  · simp [pow]

theorem pow_mul (m e : Nat) (v T : List Nat) : pow (m * e) v T = pow m (pow e v []) T := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih => rw [Nat.succ_mul, Nat.add_comm, pow_add, ih, pow, pow_append, List.nil_append]

/-- `m` copies of `V` in front. -/
def pushR (V : List Nat) (m : Nat) (W : PW) : PW := if V = [] then W else pushP (root V).1 (m * (root V).2) W

theorem digits_pushR (V : List Nat) (m : Nat) (W : PW) : (pushR V m W).digits = pow m V W.digits := by
  unfold pushR
  split
  · rename_i h; rw [h, PW.pow_nil]
  · rw [digits_pushP, pow_mul, root_spec]

/-! ## The program -/

/-- One visit given one hit. -/
def visit (H : Nat → PW → Option PW) (S : PW) : Option PW :=
  match S.pop with
  | none => none
  | some (a, T) => (H 1 T).map (zeros a)

/-- `k` visits given the hits; behind `0 0 0` every second one is a hit. -/
def visits (H : Nat → PW → Option PW) : Nat → PW → Option PW
  | 0, S => some S
  | k + 1, S =>
    match (if k = 0 then none else strip [0, 0, 0] S) with
    | some T =>
      match H ((k + 1) / 2) T with
      | none => none
      | some T => if (k + 1) % 2 = 1 then visit H (PW.pushL [0, 0, 0] T) else some (PW.pushL [0, 0, 0] T)
    | none =>
      match visit H S with
      | none => none
      | some S => visits H k S

/-- The first frame that applies, with the number of copies behind it. -/
def findF (W : PW) : List Frame → Option (Frame × Nat × PW)
  | [] => none
  | r :: l =>
    match strip r.pre W with
    | some (p w n X) => if w = r.w ∧ 16 ≤ n ∧ 0 < r.c then some (r, n, X) else findF W l
    | _ => findF W l

/-- One hit given the shorter ones; `none` at the last digit. -/
def hit (frames : List Frame) (H : Nat → PW → Option PW) (W : PW) : Option PW :=
  match findF W frames with
  | some (r, n, X) =>
    let m := (n - 1) / r.c
    match H (m * r.p) X with
    | none => none
    | some X => (H 1 (PW.pushL r.pre (pushP r.w (n - m * r.c) X))).map (pushP r.E m)
  | none =>
    match findN W with
    | some (r, n, T) =>
      match H ((n - 4) * r.c) (pushP r.w 4 T) with
      | none => none
      | some T =>
        match H 1 (PW.pushL r.pre T) with
        | none => none
        | some R =>
          match strip r.U R with
          | none => none
          | some Y => (H ((n - 4) * r.a) Y).map fun Y => PW.pushL r.U (pushR r.V (n - 4) Y)
    | none =>
    match W.pop with
    | none => some (d 2 nil)
    | some (a, T) =>
      match T.pop with
      | none => none
      | some (b, T) =>
        match a with
        | 0 => some (T.pushD (3 + b))
        | k + 1 =>
          match visits H k (T.pushD (2 + b)) with
          | none => none
          | some S =>
            match S.pop with
            | none => none
            | some (0, T) =>
              match H 1 T with
              | none => none
              | some V =>
                match V.pop with
                | none => none
                | some (e, V) => some (V.pushD (e + 1))
            | some (e + 1, T) => (H 1 T).map fun V => (zeros e V).pushD 1

/-- The first rule that applies to at least one cycle. -/
def find (k : Nat) (W : PW) : List Rule → Option (Rule × PW)
  | [] => none
  | r :: l =>
    if r.p ≤ k then
      match strip r.pre W with
      | some T => some (r, T)
      | none => find k W l
    else find k W l

/-- The rule of a short word, if it comes back within `t` more hits; `Q` is what it is after `j` hits, `c` were passed on. -/
def back (P : List Nat) : Nat → Nat → List Nat → Nat → Option Rule
  | 0, _, _, _ => none
  | t + 1, j, Q, c =>
    match feed 1000 Q with
    | none => none
    | some (Q, c') =>
      let u := (Q.length - P.length) / 2
      if 200 < u then none else
      if P.length ≤ Q.length ∧ Q = units u P then some ⟨P, j + 1, u, c + c'⟩ else back P t (j + 1) Q (c + c')

/-- A rule for a word that begins with the digits `P` (last one first), after up to `n` digits more: none of them above 12, and not
after a digit 1, where a unit may begin. -/
def learn : Nat → List Nat → PW → Option Rule
  | 0, _, _ => none
  | n + 1, P, W =>
    match W.pop with
    | none => none
    | some (a, W) =>
      if 12 < a then none else
      if a = 1 then learn n (a :: P) W else
      match back (a :: P).reverse 8 0 (a :: P).reverse 0 with
      | some r => some r
      | none => learn n (a :: P) W

/-- A rule of the list, or for many hits a new one. -/
def findL (k : Nat) (W : PW) (rules : List Rule) : Option (Rule × PW) :=
  match find k W rules with
  | some x => some x
  | none =>
    if k < 16 then none else
    match learn 30 [] W with
    | none => none
    | some r => if r.ok then (strip r.pre W).map fun T => (r, T) else none

theorem find_sound (k : Nat) (W : PW) (l : List Rule) : l.all Rule.ok = true → ∀ r T, find k W l = some (r, T) →
    r.ok = true ∧ W.digits = r.pre ++ T.digits := by
  induction l with
  | nil => intro _ r T e; cases e
  | cons r₀ l il =>
    intro h r T e
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [find] at e
    split at e
    · split at e
      · rename_i U e₁
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨h.1, digits_strip _ e₁⟩
      · exact il h.2 r T e
    · exact il h.2 r T e

/-- The runs of `H` that end early leave what they came to: the word, how many hits, and a lower bound of the steps. -/
abbrev Part := Nat → PW → Option (PW × Nat × Nat)

/-- Only the runs that make all hits. -/
def whole (H : Part) (k : Nat) (W : PW) : Option PW :=
  match H k W with
  | some (W', j, _) => if j = k then some W' else none
  | none => none

/-- `m` rounds of `c` hits, or as many whole rounds as there are. -/
def rounds (H : Part) (m c : Nat) (T : PW) : Option (PW × Nat × Nat) :=
  match H (m * c) T with
  | none => none
  | some (T', j, s) =>
    if j = m * c then some (T', m, s) else
    if j / c * c = j then some (T', j / c, s) else
    match H (j / c * c) T with
    | none => none
    | some (T', i, s) => if i = j / c * c then some (T', j / c, s) else some (T, 0, 0)

/-- One hit, and at most `p` more. -/
def single (frames : List Frame) (H : Bool → Part) (e : Bool) (p k : Nat) (W : PW) : Option (PW × Nat × Nat) :=
  match hit frames (whole (H false)) W with
  | none => some (W, 0, 0)
  | some W' => (H e (min p (k - 1)) W').map fun x => (x.1, 1 + x.2.1, x.2.2)

/-- `k` hits one by one, or fewer where one of them goes more than `f` digits deep. -/
def few (frames : List Frame) : Nat → Part
  | 0, _, W => some (W, 0, 0)
  | f + 1, k, W =>
    if k = 0 then some (W, 0, 0) else
    match W with
    | .p w n T =>
      if w = [1, 0] then (few frames f k T).map fun x => (pushP w n x.1, x.2.1, x.2.2 + x.2.1 * n)
      else if frozen w = true then (few frames f k T).map fun x => (pushP w n x.1, x.2)
      else single frames (fun _ => few frames f) true k k W
    | _ => single frames (fun _ => few frames f) true k k W

/-- `k` hits, with an eater, a rule, or one by one: as many as there are (`e`), or none if there are fewer. -/
def more (rules : List Rule) (frames : List Frame) (H : Bool → Part) (e : Bool) (k : Nat) (W : PW) : Option (PW × Nat × Nat) :=
  match eat k W with
  | some (r, n, j, X) =>
    match rounds (H e) j r.c X with
    | none => none
    | some (X', q, _) =>
      if e = false ∧ q ≠ j then some (W, 0, 0) else
      if q = 0 ∨ n + q * (r.v + r.v') < low + q * r.u then (if r.c = 1 then few frames (r.p + 64) (min (r.p - 1) k) W else single frames H e (r.p - 1) k W) else
      ((if q = j then H e (k - j * r.p) else few frames (r.p + 64) (r.p - 1)) (PW.pushL r.pre (pushP r.w (n + q * (r.v + r.v') - q * r.u)
        (PW.pushL r.post X')))).map fun x => (pushR r.E q x.1, q * r.p + x.2.1, x.2.2)
  | none =>
  match findL k W rules with
  | some (r, T) =>
    match rounds (H e) (k / r.p) r.c T with
    | none => none
    | some (T', q, s) =>
      if e = false ∧ q ≠ k / r.p then some (W, 0, 0) else
      if q = 0 then (if r.c = 1 then few frames (r.p + 64) (min (r.p - 1) k) W else single frames H e (r.p - 1) k W) else
      ((if q = k / r.p then H e (k % r.p) else few frames (r.p + 64) (r.p - 1)) (PW.pushL r.pre T')).map fun x =>
        (pushP [1, 0] (q * r.u) x.1, q * r.p + x.2.1, s + x.2.2)
  | none => single frames H e k k W

/-- `k` hits, or as many as there are before one reaches the last digit (`e`), else maybe fewer. -/
def hits (rules : List Rule) (frames : List Frame) : Nat → Bool → Part
  | 0, _, _, _ => none
  | f + 1, e, k, W =>
    if k = 0 then some (W, 0, 0) else
    match W with
    | .p w n T =>
      if w = [1, 0] then (hits rules frames f e k T).map fun x => (pushP w n x.1, x.2.1, x.2.2 + x.2.1 * n)
      else if frozen w = true then (hits rules frames f e k T).map fun x => (pushP w n x.1, x.2)
      else more rules frames (hits rules frames f) e k W
    | _ => more rules frames (hits rules frames f) e k W

theorem upto {p q m k i : Nat} (hp : 0 < p) (hq : q ≤ m) (hm : m * p ≤ k) (hi : q = m ∧ i ≤ k - m * p ∨ q ≠ m ∧ i ≤ p - 1) :
    q * p + i ≤ k := by
  rcases hi with ⟨h, hi⟩ | ⟨h, hi⟩
  · subst h; omega
  · have := Nat.mul_le_mul_right p (show q + 1 ≤ m by omega)
    rw [Nat.succ_mul] at this
    omega

theorem findL_sound {k : Nat} {W T : PW} {l : List Rule} {r : Rule} (h : l.all Rule.ok = true) (e : findL k W l = some (r, T)) :
    r.ok = true ∧ W.digits = r.pre ++ T.digits := by
  unfold findL at e
  split at e
  · rename_i x e₁
    simp only [Option.some.injEq] at e
    rw [e] at e₁
    exact find_sound k W l h r T e₁
  · split at e
    · cases e
    · split at e
      · cases e
      · split at e
        · rename_i hr
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
          obtain ⟨T', e, rfl, rfl⟩ := e
          exact ⟨hr, digits_strip _ e⟩
        · cases e

section
variable {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {F B : Q} (M : Moves δ F B)

/-- What is asked of the hits given. -/
def Good (δ : Q → Bool → Option (Bool × Dir × Q)) (F B : Q) (H : Nat → PW → Option PW) : Prop :=
  ∀ k W W', H k W = some W' → Hits δ F B 0 k W.digits W'.digits

theorem visit_sound {H : Nat → PW → Option PW} (G : Good δ F B H) {S S' : PW} (e : visit H S = some S') :
    Vis δ F B 0 S.digits S'.digits := by
  simp only [visit] at e
  split at e
  · cases e
  · rename_i a T e₁
    simp only [Option.map_eq_some_iff] at e
    obtain ⟨T', e, rfl⟩ := e
    exact ⟨a, _, _, digits_pop e₁, digits_zeros _ _, Hits.one' (G _ _ _ e)⟩

include M

theorem visits_sound {H : Nat → PW → Option PW} (G : Good δ F B H) (k : Nat) : ∀ S S', visits H k S = some S' →
    Viss δ F B 0 k S.digits S'.digits := by
  induction k with
  | zero => intro S S' e; simp only [visits, Option.some.injEq] at e; exact ⟨rfl, by rw [e]⟩
  | succ k ih =>
    intro S S' e
    simp only [visits] at e
    split at e
    · rename_i T e₁
      split at e₁
      · cases e₁
      · have e₁ := digits_strip _ e₁
        split at e
        · cases e
        · rename_i T' e₂
          have h := viss_top M (G _ _ _ e₂)
          have e₃ : (PW.pushL [0, 0, 0] T').digits = 0 :: 0 :: 0 :: T'.digits := digits_pushL _ _
          rw [e₁]
          split at e
          · have g := h.add (Chain.one (by rw [← e₃]; exact visit_sound G e))
            rw [show 2 * ((k + 1) / 2) + 1 = k + 1 by omega] at g
            exact g
          · simp only [Option.some.injEq] at e
            rw [← e, e₃]
            rw [show 2 * ((k + 1) / 2) = k + 1 by omega] at h
            exact h
    · split at e
      · cases e
      · rename_i S₁ e₁
        exact ⟨0, 0, _, by omega, visit_sound G e₁, ih _ _ e⟩

theorem hit_sound {frames : List Frame} (ok : frames.all Frame.ok = true) {H : Nat → PW → Option PW} (G : Good δ F B H)
    {W W' : PW} (e : hit frames H W = some W') : Hit δ F B 0 W.digits W'.digits := by
  have okf : ∀ l : List Frame, l.all Frame.ok = true → ∀ r n X, findF W l = some (r, n, X) →
      r.ok = true ∧ 0 < r.c ∧ W.digits = r.pre ++ pow n r.w X.digits := by
    intro l
    induction l with
    | nil => intro _ r n X e; cases e
    | cons r₀ l il =>
      intro h r n X e
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [findF] at e
      split at e
      · rename_i w n' X' e₁
        split at e
        · rename_i hw
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          refine ⟨h.1, hw.2.2, ?_⟩
          rw [digits_strip _ e₁, digits, hw.1]
        · exact il h.2 r n X e
      · exact il h.2 r n X e
  simp only [hit] at e
  split at e
  · rename_i r n X e₁
    obtain ⟨hr, hc, hW⟩ := okf _ ok _ _ _ e₁
    split at e
    · cases e
    · rename_i X' e₂
      simp only [Option.map_eq_some_iff] at e
      obtain ⟨V, e, rfl⟩ := e
      have h := Hits.one' (G _ _ _ e)
      rw [digits_pushL, digits_pushP] at h
      have hm : (n - 1) / r.c * r.c ≤ n := Nat.le_trans (Nat.div_mul_le_self _ _) (by omega)
      have hk := hr
      simp only [Frame.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hk
      have z : Hits δ F B 0 ((n - 1) / r.c * r.p) (pow (n - (n - 1) / r.c * r.c) r.w X.digits)
          (pow (n - (n - 1) / r.c * r.c) r.w X'.digits) := by
        have g₁ := G _ _ _ e₂
        rcases hk.2 with e | e
        · rw [e, ← units_eq, ← units_eq]
          exact (Hits.units M _ g₁).le (Nat.zero_le _)
        · rw [e, Nat.mul_zero] at g₁ ⊢
          obtain ⟨_, g₁⟩ := g₁
          rw [g₁]
          exact ⟨rfl, rfl⟩
      have := Frame.many M hr _ z h
      rw [← pow_add, show (n - 1) / r.c * r.c + (n - (n - 1) / r.c * r.c) = n by omega] at this
      rw [hW, digits_pushP]
      exact this
  · split at e
    · rename_i r n T e₁
      obtain ⟨hW, hr, hn⟩ := findN_spec e₁
      split at e
      · cases e
      · rename_i T₁ e₂
        split at e
        · cases e
        · rename_i R e₃
          split at e
          · cases e
          · rename_i Y e₄
            simp only [Option.map_eq_some_iff] at e
            obtain ⟨Y', e₅, rfl⟩ := e
            have h₂ := G _ _ _ e₂
            have h₃ := Hits.one' (G _ _ _ e₃)
            rw [digits_pushP] at h₂
            rw [digits_pushL, digits_strip _ e₄] at h₃
            have := Nest.many M hr (n - 4) h₂ h₃ (G _ _ _ e₅)
            rw [← pow_add, show n - 4 + 4 = n by omega] at this
            rw [hW, digits_pushL, digits_pushR]
            exact this
    split at e
    · rename_i e₁
      simp only [Option.some.injEq] at e
      rw [digits_none e₁, ← e]
      exact Hit.nil M
    · rename_i a T e₁
      split at e
      · cases e
      · rename_i b T e₂
        rw [digits_pop e₁, digits_pop e₂]
        split at e
        · simp only [Option.some.injEq] at e
          rw [← e, digits_pushD]
          exact Hit.zero M _ _
        · split at e
          · cases e
          · rename_i S e₃
            have h := visits_sound M G _ _ _ e₃
            rw [digits_pushD] at h
            split at e
            · cases e
            · rename_i T' e₄
              rw [digits_pop e₄] at h
              split at e
              · cases e
              · rename_i V e₅
                split at e
                · cases e
                · rename_i g V' e₆
                  simp only [Option.some.injEq] at e
                  have h' := Hits.one' (G _ _ _ e₅)
                  rw [digits_pop e₆] at h'
                  rw [← e, digits_pushD]
                  exact hit_end M h h'
            · rename_i g T' e₄
              rw [digits_pop e₄] at h
              simp only [Option.map_eq_some_iff] at e
              obtain ⟨V, e, rfl⟩ := e
              rw [digits_pushD, digits_zeros]
              exact hit_tail M h (Hits.one' (G _ _ _ e))

end

section
variable {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {F B : Q} (M : Moves δ F B)

/-- What is asked of the runs given. -/
def Fair (δ : Q → Bool → Option (Bool × Dir × Q)) (F B : Q) (H : Part) : Prop :=
  ∀ k W W' j s, H k W = some (W', j, s) → j ≤ k ∧ Hits δ F B s j W.digits W'.digits

theorem whole_good {H : Part} (G : Fair δ F B H) : Good δ F B (whole H) := by
  intro k W W' e
  unfold whole at e
  split at e
  · rename_i e₁
    split at e
    · rename_i hj
      simp only [Option.some.injEq] at e
      obtain ⟨_, h⟩ := G _ _ _ _ _ e₁
      rw [← e, ← hj]
      exact h.le (Nat.zero_le _)
    · cases e
  · cases e

theorem rounds_sound {H : Part} (G : Fair δ F B H) {m c q s : Nat} {T T' : PW} (e : rounds H m c T = some (T', q, s)) :
    q ≤ m ∧ Hits δ F B s (q * c) T.digits T'.digits := by
  unfold rounds at e
  split at e
  · cases e
  · rename_i e₁
    obtain ⟨hj, h⟩ := G _ _ _ _ _ e₁
    split at e
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨Nat.le_refl _, hc ▸ h⟩
    · have hq := Nat.div_le_of_le_mul (Nat.mul_comm m c ▸ hj)
      split at e
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨hq, by rw [hc]; exact h⟩
      · split at e
        · cases e
        · rename_i e₂
          split at e
          · rename_i hc
            simp only [Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl⟩ := e
            exact ⟨hq, hc ▸ (G _ _ _ _ _ e₂).2⟩
          · simp only [Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl⟩ := e
            rw [Nat.zero_mul]
            exact ⟨Nat.zero_le _, rfl, rfl⟩

include M

theorem single_sound {frames : List Frame} (ok : frames.all Frame.ok = true) {H : Bool → Part} (G : ∀ b, Fair δ F B (H b)) {b : Bool} {p k j s : Nat}
    {W W' : PW} (hk : k ≠ 0) (e : single frames H b p k W = some (W', j, s)) : j ≤ k ∧ Hits δ F B s j W.digits W'.digits := by
  unfold single at e
  split at e
  · simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨Nat.zero_le _, rfl, rfl⟩
  · rename_i e₁
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨⟨V, i, t⟩, e, rfl, rfl, rfl⟩ := e
    obtain ⟨hi, h⟩ := G _ _ _ _ _ _ e
    have := (Chain.one (hit_sound M ok (whole_good (G _)) e₁)).add h
    rw [Nat.zero_add] at this
    exact ⟨by simp only at hi ⊢; omega, this⟩

theorem fair_units {H : Part} (G : Fair δ F B H) {k n j s : Nat} {T W' : PW}
    (e : ((H k T).map fun x => (pushP [1, 0] n x.1, x.2.1, x.2.2 + x.2.1 * n)) = some (W', j, s)) :
    j ≤ k ∧ Hits δ F B s j (PW.p [1, 0] n T).digits W'.digits := by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨⟨T', i, s'⟩, e, rfl, rfl, rfl⟩ := e
  obtain ⟨hi, h⟩ := G _ _ _ _ _ e
  rw [digits_pushP, digits, ← units_eq, ← units_eq]
  exact ⟨hi, Hits.units M n h⟩

theorem fair_frozen {H : Part} {w : List Nat} (hw : frozen w = true) (G : Fair δ F B H) {k n j s : Nat} {T W' : PW}
    (e : ((H k T).map fun x => (pushP w n x.1, x.2)) = some (W', j, s)) :
    j ≤ k ∧ Hits δ F B s j (PW.p w n T).digits W'.digits := by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨⟨T', i, s'⟩, e, rfl, e'⟩ := e
  obtain ⟨rfl, rfl⟩ := e'
  obtain ⟨hi, h⟩ := G _ _ _ _ _ e
  rw [digits_pushP, digits]
  exact ⟨hi, Hits.frozen M hw n h⟩

theorem few_sound {frames : List Frame} (ok : frames.all Frame.ok = true) (f : Nat) : Fair δ F B (few frames f) := by
  induction f with
  | zero =>
    intro k W W' j s e
    simp only [few, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨Nat.zero_le _, rfl, rfl⟩
  | succ f ih =>
    intro k W W' j s e
    simp only [few] at e
    split at e
    · simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨Nat.zero_le _, rfl, rfl⟩
    · rename_i h0
      split at e
      · rename_i w n T
        split at e
        · rename_i hw
          subst hw
          exact fair_units M ih e
        · split at e
          · rename_i hw
            exact fair_frozen M hw ih e
          · exact single_sound M ok (fun _ => ih) h0 e
      · exact single_sound M ok (fun _ => ih) h0 e

/-- What is left of a rule: the hits that it leaves over, or a few. -/
theorem fair_rest {H : Bool → Part} (G : ∀ b, Fair δ F B (H b)) {frames : List Frame} (ok : frames.all Frame.ok = true)
    {b : Bool} {q m r f p i s : Nat} {W W' : PW} (e : (if q = m then H b r else few frames f p) W = some (W', i, s)) :
    (q = m ∧ i ≤ r ∨ q ≠ m ∧ i ≤ p) ∧ Hits δ F B s i W.digits W'.digits := by
  split at e
  · rename_i h
    obtain ⟨h₁, h₂⟩ := G _ _ _ _ _ _ e
    exact ⟨.inl ⟨h, h₁⟩, h₂⟩
  · rename_i h
    obtain ⟨h₁, h₂⟩ := few_sound M ok _ _ _ _ _ _ e
    exact ⟨.inr ⟨h, h₁⟩, h₂⟩

theorem more_sound {rules : List Rule} {frames : List Frame} (ok : rules.all Rule.ok = true) (ok' : frames.all Frame.ok = true)
    {H : Bool → Part} (G : ∀ b, Fair δ F B (H b)) {b : Bool} {k j s : Nat} {W W' : PW} (hk : k ≠ 0) (e : more rules frames H b k W = some (W', j, s)) :
    j ≤ k ∧ Hits δ F B s j W.digits W'.digits := by
  unfold more at e
  split at e
  · rename_i r n m X e₁
    obtain ⟨hW, hr, h₁, _, h₃, _⟩ := eat_spec e₁
    split at e
    · cases e
    · rename_i X' q s₁ e₂
      obtain ⟨hq, g₀⟩ := rounds_sound (G _) e₂
      split at e
      · simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨Nat.zero_le _, rfl, rfl⟩
      split at e
      · split at e
        · obtain ⟨h₁, h₂⟩ := few_sound M ok' _ _ _ _ _ _ e
          exact ⟨Nat.le_trans h₁ (Nat.min_le_right _ _), h₂⟩
        · exact single_sound M ok' G hk e
      · rename_i hc
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
        obtain ⟨⟨V, i, s₂⟩, e₃, rfl, rfl, rfl⟩ := e
        obtain ⟨hi, g₂⟩ := fair_rest M G ok' e₃
        have g₁ := Eater.many M hr q h₁ (by omega) (g₀.le (Nat.zero_le _))
        rw [digits_pushL, digits_pushP, digits_pushL] at g₂
        have hE : r.E = [] ∨ frozen r.E = true := by
          simp only [Eater.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
          exact hr.1.1.2
        have hp : 0 < r.p := by
          simp only [Eater.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
          exact hr.1.1.1
        have g₃ : Hits δ F B s₂ i (pow q r.E (r.pre ++ pow (n + q * (r.v + r.v') - q * r.u) r.w
            (r.post ++ X'.digits))) (pushR r.E q V).digits := by
          rw [digits_pushR]
          rcases hE with e | e
          · rw [e, PW.pow_nil, PW.pow_nil]; exact g₂
          · exact Hits.frozen M e q g₂
        have := g₁.add g₃
        rw [Nat.zero_add] at this
        rw [hW]
        refine ⟨?_, this⟩
        exact upto hp hq h₃ hi
  · split at e
    · rename_i r T e₁
      obtain ⟨hr, hW⟩ := findL_sound ok e₁
      have hp : 0 < r.p := by
        simp only [Rule.ok, Bool.and_eq_true, decide_eq_true_eq] at hr
        exact hr.1
      split at e
      · cases e
      · rename_i T' q s₁ e₂
        obtain ⟨hq, g₀⟩ := rounds_sound (G _) e₂
        split at e
        · simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          exact ⟨Nat.zero_le _, rfl, rfl⟩
        split at e
        · split at e
          · obtain ⟨h₁, h₂⟩ := few_sound M ok' _ _ _ _ _ _ e
            exact ⟨Nat.le_trans h₁ (Nat.min_le_right _ _), h₂⟩
          · exact single_sound M ok' G hk e
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
          obtain ⟨⟨V, i, s₂⟩, e₃, rfl, rfl, rfl⟩ := e
          obtain ⟨hi, g₂⟩ := fair_rest M G ok' e₃
          have h₁ := Rule.many M hr _ g₀
          have h₂ := Hits.units M (q * r.u) g₂
          rw [digits_pushL] at h₂
          rw [hW, digits_pushP, ← units_eq]
          have h₂ := h₂.le (Nat.le_add_right s₂ (i * (q * r.u)))
          refine ⟨?_, h₁.add h₂⟩
          rw [Nat.mod_eq_sub_mul_div, Nat.mul_comm] at hi
          exact upto hp hq (Nat.div_mul_le_self _ _) hi
    · exact single_sound M ok' G hk e

theorem hits_sound {rules : List Rule} {frames : List Frame} (ok : rules.all Rule.ok = true) (ok' : frames.all Frame.ok = true)
    (f : Nat) : ∀ b, Fair δ F B (hits rules frames f b) := by
  induction f with
  | zero => intro b k W W' j s e; cases e
  | succ f ih =>
    intro b k W W' j s e
    simp only [hits] at e
    split at e
    · simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨Nat.zero_le _, rfl, rfl⟩
    · rename_i h0
      split at e
      · rename_i w n T
        split at e
        · rename_i hw
          subst hw
          exact fair_units M (ih _) e
        · split at e
          · rename_i hw
            exact fair_frozen M hw (ih _) e
          · exact more_sound M ok ok' ih h0 e
      · exact more_sound M ok ok' ih h0 e

end

/-- Short words that come back after a few hits, found by search in the runs of three machines, longest first; `Rule.ok` checks
each. -/
def stock : List Rule := [
  ⟨[0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 3, 1, 0, 0, 3], 4, 2, 1⟩, ⟨[0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩,
  ⟨[0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 3], 4, 2, 1⟩, ⟨[0, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩,
  ⟨[0, 0, 0, 0, 1, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩, ⟨[3, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩,
  ⟨[3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩, ⟨[3, 0, 0, 1, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩,
  ⟨[4, 1, 0, 0, 1, 0, 0, 0, 3, 0, 3, 0, 0, 0], 1, 0, 1⟩, ⟨[0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩,
  ⟨[4, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3], 1, 0, 1⟩, ⟨[0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩,
  ⟨[0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0], 4, 2, 1⟩, ⟨[0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 3, 3], 4, 2, 1⟩,
  ⟨[3, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩, ⟨[4, 0, 3, 1, 0, 0, 1, 0, 0, 0, 0, 0], 1, 0, 1⟩,
  ⟨[4, 1, 0, 0, 0, 3, 0, 3, 1, 0, 0, 3], 1, 0, 1⟩, ⟨[4, 1, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0], 1, 0, 1⟩,
  ⟨[4, 1, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0], 1, 0, 1⟩, ⟨[0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0], 4, 2, 1⟩,
  ⟨[0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 3], 4, 2, 1⟩, ⟨[3, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩,
  ⟨[3, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0], 4, 2, 1⟩, ⟨[3, 0, 0, 1, 0, 0, 0, 3, 0, 3, 3], 4, 2, 1⟩,
  ⟨[4, 1, 0, 0, 0, 3, 0, 3, 0, 0, 0], 1, 0, 1⟩, ⟨[4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3], 1, 0, 1⟩,
  ⟨[0, 0, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩, ⟨[0, 0, 0, 0, 1, 0, 0, 0, 3, 3], 4, 2, 1⟩,
  ⟨[3, 0, 0, 0, 3, 0, 3, 0, 0, 0], 4, 2, 1⟩, ⟨[3, 0, 0, 1, 0, 0, 1, 0, 0, 3], 4, 2, 1⟩,
  ⟨[4, 1, 0, 0, 1, 0, 0, 0, 0, 0], 1, 0, 1⟩, ⟨[4, 1, 0, 0, 1, 0, 0, 0, 3, 3], 1, 0, 1⟩,
  ⟨[0, 0, 0, 0, 0, 3, 0, 0, 0], 4, 2, 1⟩, ⟨[0, 0, 0, 0, 0, 3, 0, 3, 3], 4, 2, 1⟩, ⟨[3, 0, 0, 1, 0, 0, 0, 0, 0], 4, 2, 1⟩,
  ⟨[3, 0, 0, 1, 0, 0, 0, 3, 3], 4, 2, 1⟩, ⟨[4, 0, 3, 1, 0, 0, 0, 0, 0], 1, 0, 1⟩, ⟨[4, 1, 0, 0, 0, 3, 0, 0, 0], 1, 0, 1⟩,
  ⟨[0, 0, 0, 0, 1, 0, 0, 3], 4, 2, 1⟩, ⟨[3, 0, 0, 0, 3, 0, 0, 0], 4, 2, 1⟩, ⟨[3, 0, 0, 0, 3, 0, 3, 3], 4, 2, 1⟩,
  ⟨[4, 1, 0, 0, 1, 0, 0, 3], 1, 0, 1⟩, ⟨[0, 0, 0, 0, 0, 0, 0], 4, 2, 1⟩, ⟨[0, 0, 0, 0, 0, 3, 3], 4, 2, 1⟩,
  ⟨[3, 0, 0, 1, 0, 0, 3], 4, 2, 1⟩, ⟨[4, 0, 3, 1, 0, 0, 3], 1, 0, 1⟩, ⟨[4, 1, 0, 0, 0, 0, 0], 1, 0, 1⟩,
  ⟨[4, 1, 0, 0, 0, 3, 3], 1, 0, 1⟩, ⟨[3, 0, 0, 0, 0, 0], 4, 2, 1⟩, ⟨[3, 0, 0, 0, 3, 3], 4, 2, 1⟩,
  ⟨[4, 0, 3, 0, 0, 0], 1, 0, 1⟩, ⟨[0, 0, 0, 0, 3], 4, 2, 1⟩, ⟨[4, 1, 0, 0, 3], 1, 0, 1⟩, ⟨[3, 0, 0, 3], 4, 2, 1⟩,
  ⟨[4, 0, 0, 0], 1, 0, 1⟩, ⟨[4, 0, 3, 3], 1, 0, 1⟩, ⟨[1, 0], 1, 0, 1⟩, ⟨[4, 3], 1, 0, 1⟩]

/-- Runs of `1 0` and of `1 0 0` that a hit walks through; `Frame.ok` checks each. -/
def stockF : List Frame := [⟨[7, 0], [1, 0], 1, 2, [1, 0, 0], 1⟩, ⟨[3], [1, 0, 0], 1, 1, [1, 0, 0], 0⟩]

/-! ## Cells to words -/

theorem dw_cons (a : Nat) {T : List Nat} (h : T ≠ []) : dw (a :: T) = rep a [true, true] (cons true (cons false (dw T))) := by
  cases T with
  | nil => exact absurd rfl h
  | cons b T => rfl

/-- The word is not empty. -/
def solid : PW → Bool
  | .nil => false
  | .d _ _ => true
  | .p w n W => (!w.isEmpty && decide (n ≠ 0)) || solid W

theorem solid_ne {W : PW} (h : solid W = true) : W.digits ≠ [] := by
  induction W with
  | nil => cases h
  | d a W _ => simp [digits]
  | p w n W ih =>
    match w, n with
    | [], n =>
      simp only [solid, List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_or] at h
      rw [digits, pow_nil]; exact ih h
    | a :: w, 0 =>
      simp only [solid, ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_or] at h
      exact ih h
    | a :: w, n + 1 => simp [digits, pow]

/-- `W` is the word of the cells `s`. -/
def Reads (W : PW) (s : Tape) : Prop := W.digits ≠ [] ∧ dw W.digits = s

/-- `n` pairs `Y` in front. -/
def addY (n : Nat) (W : PW) : Option PW := W.pop.map fun x => x.2.pushD (n + x.1)

theorem addY_reads {n : Nat} {W V : PW} {s : Tape} (h : Reads W s) (e : addY n W = some V) : Reads V (rep n [true, true] s) := by
  simp only [addY, Option.map_eq_some_iff] at e
  obtain ⟨⟨a, T⟩, e, rfl⟩ := e
  obtain ⟨_, h⟩ := h
  refine ⟨by rw [digits_pushD]; simp, ?_⟩
  rw [digits_pushD, dw_add, ← h, digits_pop e]

/-- `n` pairs `X` in front. -/
theorem zeros_reads {n : Nat} {W : PW} {s : Tape} (h : Reads W s) : Reads (zeros n W) (rep n [true, false] s) := by
  refine ⟨by rw [digits_zeros]; simp [h.1], ?_⟩
  rw [digits_zeros, dw_zeros _ h.1, h.2]

/-- The cells of the digits `l` in front of a word that is not empty. -/
def cellsX : List Nat → List Bool
  | [] => []
  | a :: l => List.replicate (2 * a) true ++ (true :: false :: cellsX l)

theorem app_cellsX : ∀ (l : List Nat) {T : List Nat}, T ≠ [] → app (cellsX l) (dw T) = dw (l ++ T)
  | [], T, _ => rfl
  | a :: l, T, h => by
    rw [cellsX, app_pairs, app_cons, app_cons, app_cellsX l h, List.cons_append, dw_cons _ (by simp [h])]

theorem token_reads {l : List Nat} {n : Nat} {W : PW} {s : Tape} (h : Reads W s) : Reads (pushP l n W) (rep n (cellsX l) s) := by
  rw [Reads, digits_pushP]
  induction n with
  | zero => exact h
  | succ n ih => exact ⟨by simp [pow, ih.1], by rw [rep_succ, ← ih.2, pow, app_cellsX l ih.1]⟩

/-- `n` times two cells in front. -/
def pair (a b : Bool) (n : Nat) (W : PW) : Option PW :=
  if n = 0 then some W else
  match a, b with
  | true, true => addY n W
  | true, false => some (zeros n W)
  | false, false => match W with
    | .d 0 .nil => some W
    | _ => none
  | false, true => none

theorem pair_reads {a b : Bool} {n : Nat} {W V : PW} {s : Tape} (h : Reads W s) (e : pair a b n W = some V) :
    Reads V (rep n [a, b] s) := by
  unfold pair at e
  split at e
  · rename_i h0; simp only [Option.some.injEq] at e; rw [h0, ← e]; exact h
  · split at e
    · exact addY_reads h e
    · simp only [Option.some.injEq] at e; rw [← e]; exact zeros_reads h
    · split at e
      · simp only [Option.some.injEq] at e
        rw [← e]
        obtain ⟨h₁, h₂⟩ := h
        have : s = blank := by rw [← h₂]; rfl
        rw [this, rep_blank]
        exact ⟨h₁, rfl⟩
      · cases e
    · cases e

/-- Cells two by two in front. -/
def lits : List Bool → PW → Option PW
  | [], W => some W
  | a :: b :: l, W => (lits l W).bind (pair a b 1)
  | [_], _ => none

theorem lits_reads : ∀ {l : List Bool} {W V : PW} {s : Tape}, Reads W s → lits l W = some V → Reads V (app l s)
  | [], W, V, s, h, e => by simp only [lits, Option.some.injEq] at e; rw [← e]; exact h
  | a :: b :: l, W, V, s, h, e => by
    simp only [lits, Option.bind_eq_some_iff] at e
    obtain ⟨U, e₁, e₂⟩ := e
    exact pair_reads (lits_reads h e₁) e₂
  | [_], _, _, _, _, e => by cases e

/-- The word is `(v v)^n` when it is a square, `v` of even length. -/
def halve (w : List Bool) (n : Nat) : List Bool × Nat :=
  let v := w.take (w.length / 2)
  if v.length % 2 = 0 ∧ v ++ v = w then (v, 2 * n) else (w, n)

theorem halve_rep (w : List Bool) (n : Nat) (s : Tape) : rep (halve w n).2 (halve w n).1 s = rep n w s := by
  unfold halve
  simp only
  split
  · rename_i h; rw [rep_double, h.2]
  · rfl

/-- `w` is the word of cells of the digits `x.1` read from its cell `x.2` on. -/
def turned (w : List Bool) (x : List Nat × Nat) : Bool := decide ((cellsX x.1).drop x.2 ++ (cellsX x.1).take x.2 = w)

/-- The digits of cells that end with a digit. -/
def digitsX : Nat → List Bool → Option (List Nat)
  | 0, [] => some []
  | a, true :: true :: l => digitsX (a + 1) l
  | a, true :: false :: l => (digitsX 0 l).map (a :: ·)
  | _, _ => none

/-- The digits `l` and the number of cells `i` such that `w` is the word of `l` read from its cell `i` on: `1 0`, `1 0 0`, or any
digits, a word that hits pass (`frozen`) if there is one. -/
def phase (w : List Bool) : Option (List Nat × Nat) :=
  match [([1, 0], 0), ([1, 0], 2), ([1, 0], 4), ([1, 0, 0], 0), ([1, 0, 0], 2), ([1, 0, 0], 4), ([1, 0, 0], 6)].find? (turned w) with
  | some x => some x
  | none =>
    if w.length < 8 ∨ 1000 < w.length then none else
    match (List.range 12).findSome? fun b => digitsX 0 (w.drop (w.length - 2 * b) ++ w.take (w.length - 2 * b)) with
    | none => none
    | some l =>
      let v := ((List.range l.length).map fun r => l.drop r ++ l.take r).find? frozen
      let l := v.getD l
      ((List.range (w.length / 2)).map fun i => (l, 2 * i)).find? (turned w)

theorem phase_spec {w : List Bool} {l : List Nat} {i : Nat} (h : phase w = some (l, i)) :
    (cellsX l).drop i ++ (cellsX l).take i = w := by
  unfold phase at h
  split at h
  · rename_i e
    simp only [Option.some.injEq] at h
    rw [h] at e
    have g : turned w (l, i) = true := List.find?_some e
    exact of_decide_eq_true g
  · split at h
    · cases h
    · split at h
      · cases h
      · have g : turned w (l, i) = true := List.find?_some h
        exact of_decide_eq_true g

/-- `n` copies of a word of cells in front, from the first cell of a pair on. -/
def even (w : List Bool) (n : Nat) (W : PW) : Option PW :=
  if n = 0 then some W else
  match phase w with
  | some (l, i) => (lits ((cellsX l).take i) W).bind fun W => lits ((cellsX l).drop i) (pushP l (n - 1) W)
  | none => match w with
    | [a, b] => pair a b n W
    | _ => if n ≤ 8 then lits (List.replicate n w).flatten W else none

theorem app_flatten (n : Nat) (w : List Bool) (s : Tape) : app (List.replicate n w).flatten s = rep n w s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, ← app_app, ih]; rfl

theorem even_reads {w : List Bool} {n : Nat} {W V : PW} {s : Tape} (h : Reads W s) (e : even w n W = some V) :
    Reads V (rep n w s) := by
  unfold even at e
  split at e
  · rename_i h0; simp only [Option.some.injEq] at e; rw [h0, ← e]; exact h
  · rename_i h0
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    split at e
    · rename_i l i hp
      have hw := phase_spec hp
      simp only [Option.bind_eq_some_iff] at e
      obtain ⟨U, e₁, e₂⟩ := e
      have g := lits_reads (token_reads (l := l) (n := m) (lits_reads h e₁)) e₂
      have := rep_rotate m ((cellsX l).drop i) (cellsX l) w
        (by rw [← hw, List.append_assoc, List.take_append_drop]) (app ((cellsX l).take i) s)
      rw [this, app_app, hw, rep_app_comm] at g
      exact g
    · split at e
      · exact pair_reads h e
      · split at e
        · have := lits_reads h e
          rw [app_flatten] at this
          exact this
        · cases e

/-- One run in front; `p` is the cell before it that waits for its partner, `k` reads the rest. -/
def item (p : Option Bool) (w : List Bool) (n : Nat) (k : Option Bool → Option PW) : Option PW :=
  if n = 0 then k p else
  match p, w with
  | none, [c] =>
    if n % 2 = 0 then (k none).bind (pair c c (n / 2)) else (k (some c)).bind (pair c c (n / 2))
  | some b, [c] =>
    if n % 2 = 1 then ((k none).bind (pair c c ((n - 1) / 2))).bind (pair b c 1)
    else ((k (some c)).bind (pair c c ((n - 1) / 2))).bind (pair b c 1)
  | none, w =>
    let x := halve w n
    if x.1.length % 2 = 0 then (k none).bind (even x.1 x.2)
    else if n ≤ 8 then
      let l := (List.replicate n w).flatten
      if l.length % 2 = 0 then (k none).bind (lits l) else match l.getLast? with
        | none => none
        | some c => if l = l.dropLast ++ [c] then (k (some c)).bind (lits l.dropLast) else none
    else none
  | some b, w =>
    let v := b :: w.dropLast
    if w.length % 2 = 0 ∧ v ++ [b] = b :: w then (k (some b)).bind (even (halve v n).1 (halve v n).2)
    else if n ≤ 8 then
      let l := b :: (List.replicate n w).flatten
      if l.length % 2 = 0 then (k none).bind (lits l) else match l.getLast? with
        | none => none
        | some c => if l = l.dropLast ++ [c] then (k (some c)).bind (lits l.dropLast) else none
    else none

theorem lits_part {l : List Bool} {k : Option Bool → Option PW} {s : Tape} {V : PW}
    (K : ∀ p U, k p = some U → Reads U (app p.toList s))
    (e : (if l.length % 2 = 0 then (k none).bind (lits l) else match l.getLast? with
        | none => none
        | some c => if l = l.dropLast ++ [c] then (k (some c)).bind (lits l.dropLast) else none) = some V) :
    Reads V (app l s) := by
  split at e
  · simp only [Option.bind_eq_some_iff] at e
    obtain ⟨U, e₁, e₂⟩ := e
    exact lits_reads (K _ _ e₁) e₂
  · split at e
    · cases e
    · rename_i c _
      split at e
      · rename_i hl
        simp only [Option.bind_eq_some_iff] at e
        obtain ⟨U, e₁, e₂⟩ := e
        have := lits_reads (K _ _ e₁) e₂
        rw [app_app] at this
        rw [hl]; exact this
      · cases e

theorem item_reads {p : Option Bool} {w : List Bool} {n : Nat} {k : Option Bool → Option PW} {s : Tape} {V : PW}
    (K : ∀ p U, k p = some U → Reads U (app p.toList s)) (e : item p w n k = some V) :
    Reads V (app p.toList (rep n w s)) := by
  have one : ∀ (c : Bool) (m : Nat) (s : Tape), rep (2 * m) [c] s = rep m [c, c] s := fun c m s => rep_double m [c] s
  unfold item at e
  split at e
  · rename_i h0; rw [h0]; exact K _ _ e
  · split at e
    · rename_i c
      split at e
      · simp only [Option.bind_eq_some_iff] at e
        obtain ⟨U, e₁, e₂⟩ := e
        have g := pair_reads (K _ _ e₁) e₂
        rw [← one, show 2 * (n / 2) = n by omega] at g
        exact g
      · simp only [Option.bind_eq_some_iff] at e
        obtain ⟨U, e₁, e₂⟩ := e
        have g := pair_reads (K _ _ e₁) e₂
        rw [← one, show app (some c).toList s = app [c] s from rfl, rep_app_comm, show 2 * (n / 2) + 1 = n by omega] at g
        exact g
    · rename_i b c
      split at e
      · simp only [Option.bind_eq_some_iff] at e
        obtain ⟨U', ⟨U, e₁, e₂⟩, e₃⟩ := e
        have g := pair_reads (pair_reads (K _ _ e₁) e₂) e₃
        rw [← one] at g
        have : Reads V (cons b (rep (2 * ((n - 1) / 2) + 1) [c] s)) := g
        rw [show 2 * ((n - 1) / 2) + 1 = n by omega] at this
        exact this
      · simp only [Option.bind_eq_some_iff] at e
        obtain ⟨U', ⟨U, e₁, e₂⟩, e₃⟩ := e
        have g := pair_reads (pair_reads (K _ _ e₁) e₂) e₃
        rw [← one, show app (some c).toList s = app [c] s from rfl, rep_app_comm] at g
        have : Reads V (cons b (rep (2 * ((n - 1) / 2) + 1 + 1) [c] s)) := g
        rw [show 2 * ((n - 1) / 2) + 1 + 1 = n by omega] at this
        exact this
    · simp only at e
      split at e
      · simp only [Option.bind_eq_some_iff] at e
        obtain ⟨U, e₁, e₂⟩ := e
        have g := even_reads (K _ _ e₁) e₂
        rw [halve_rep] at g
        exact g
      · split at e
        · have g := lits_part K e
          rw [app_flatten] at g
          exact g
        · cases e
    · rename_i b _
      simp only at e
      split at e
      · rename_i hv
        simp only [Option.bind_eq_some_iff] at e
        obtain ⟨U, e₁, e₂⟩ := e
        have g := even_reads (K _ _ e₁) e₂
        rw [halve_rep] at g
        have := rep_rotate n [b] w (b :: w.dropLast) (by rw [hv.2]; rfl) s
        rw [show app (some b).toList (rep n w s) = app [b] (rep n w s) from rfl, this]
        exact g
      · split at e
        · have g := lits_part K e
          rw [app_cons, app_flatten] at g
          exact g
        · cases e

theorem rep_same (c : Bool) (m n : Nat) (s : Tape) : rep n (List.replicate m c) s = rep (m * n) [c] s := by
  have one : ∀ (m : Nat) (s : Tape), app (List.replicate m c) s = rep m [c] s := by
    intro m s
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, app_cons, ih]; rfl
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih, one, ← rep_add, Nat.mul_succ, Nat.add_comm]

/-- A run of one cell when all cells of the word are the same. -/
def level (w : List Bool) (n : Nat) : List Bool × Nat :=
  if w = List.replicate w.length (w.headD false) then ([w.headD false], w.length * n) else (w, n)

theorem level_rep (w : List Bool) (n : Nat) (s : Tape) : rep (level w n).2 (level w n).1 s = rep n w s := by
  unfold level
  split
  · rename_i h
    exact (rep_same _ _ _ _).symm.trans (by rw [← h])
  · rfl

/-- The word of a side. -/
def parse : Side → Option Bool → Option PW
  | [], none => some (.d 0 .nil)
  | [], some b => pair b false 1 (.d 0 .nil)
  | (w, n) :: s, b => item b (level w n).1 (level w n).2 (parse s)

theorem parse_reads : ∀ (s : Side) (p : Option Bool) (V : PW), parse s p = some V → Reads V (app p.toList (den s))
  | [], none, V, e => by simp only [parse, Option.some.injEq] at e; rw [← e]; exact ⟨by simp [digits], rfl⟩
  | [], some b, V, e => by
    have g := pair_reads (s := blank) (W := .d 0 .nil) ⟨by simp [digits], rfl⟩ e
    have : app (some b).toList (den []) = rep 1 [b, false] blank := by
      show cons b blank = cons b (cons false blank)
      rw [cons_false_blank]
    rw [this]; exact g
  | (w, n) :: s, _, V, e => by
    rw [den_cons, ← level_rep]
    exact item_reads (parse_reads s) e

/-! ## Words to cells -/

/-- The runs of a word. -/
def render : PW → Side
  | .nil => []
  | .d a W => if solid W then ([true], 2 * a) :: ([true, false], 1) :: render W else ([true], 2 * a) :: []
  | .p w n W => if solid W then (cellsX w, n) :: render W else (cells (pow n w []), 1) :: []

theorem not_solid : ∀ {W : PW}, solid W = false → W.digits = []
  | .nil, _ => rfl
  | .p w n W, h => by
    simp only [solid, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not] at h
    rw [digits, not_solid h.2]
    rcases h.1 with h | h
    · rw [List.isEmpty_iff.1 h, pow_nil]
    · rw [Decidable.not_not.1 h]; rfl

theorem pow_ne (n : Nat) (w : List Nat) {T : List Nat} (h : T ≠ []) : pow n w T ≠ [] := by
  induction n with
  | zero => exact h
  | succ n ih => simp [pow, ih]

theorem ones_two' (a : Nat) (s : Tape) : rep (2 * a) [true] s = rep a [true, true] s := rep_double a [true] s

theorem den_render : ∀ W : PW, den (render W) = dw W.digits
  | .nil => rfl
  | .d a W => by
    rw [render]
    split
    · rename_i h
      rw [den_cons, den_cons, den_render W, ones_two', digits, dw_cons _ (solid_ne h)]; rfl
    · rename_i h
      rw [den_cons, ones_two', digits, not_solid (by simpa using h)]; rfl
  | .p w n W => by
    rw [render]
    split
    · rename_i h
      rw [den_cons, den_render W, digits]
      have g := solid_ne h
      generalize W.digits = T at g
      induction n with
      | zero => rfl
      | succ n ih => rw [rep_succ, ih, app_cellsX _ (pow_ne n w g), pow]
    · rename_i h
      rw [den_cons, rep_one, digits, not_solid (by simpa using h)]
      exact app_cells _

/-! ## The jump -/

/-- Visits, as many as the word allows but at most `m`: `k` at a time, `2^g` times more while that works, and from two on again
where it does not.  The result is the word, how many, and a lower bound of the steps. -/
def many (rules : List Rule) (frames : List Frame) (f g : Nat) : Nat → Nat → Nat → PW → Option (PW × Nat × Nat)
  | 0, _, _, S => some (S, 0, 0)
  | t + 1, k, m, S =>
    let k := min k m
    if k = 0 then some (S, 0, 0) else
    match (if k = 1 then none else strip [0, 0, 0] S) with
    | some T =>
      match hits rules frames f true (k / 2) T with
      | some (T, j, s) =>
        (many rules frames f g t (if j = k / 2 then k <<< g else if j = 0 then 1 else 2) (m - 2 * j) (PW.pushL [0, 0, 0] T)).map
          fun x => (x.1, 2 * j + x.2.1, s + x.2.2)
      | none => some (S, 0, 0)
    | none =>
      match visit (whole (hits rules frames f false)) S with
      | some S => (many rules frames f g t (max k 2) (m - 1) S).map fun x => (x.1, 1 + x.2.1, x.2.2)
      | none => some (S, 0, 0)

/-- The blank cells in front of a side, and what is behind them. -/
def blanks : Side → Nat × Side
  | [] => (0, [])
  | (w, n) :: l => if w = List.replicate w.length false then (w.length * n + (blanks l).1, (blanks l).2) else (0, (w, n) :: l)

/-- The blank cells in front of the left side, as pairs, and what is behind them; `none` for the count when all of it is
blank. -/
def gap (l : Side) : Option Nat × Side :=
  let b := blanks l
  if b.2 = [] then (none, []) else (some (b.1 / 2), rcons [false] (b.1 % 2) b.2)

/-- The numbers of the program: the fuel, the fuel of `many`, the first try, by how many bits a try grows, and a
bound on the visits of one jump. -/
structure Cost where
  f : Nat := 1000000000
  t : Nat := 100000
  k : Nat := 65536
  g : Nat := 20
  m : Nat

/-- `F` on a blank cell with a word of digits behind it and blank pairs in front: all visits that the word allows. -/
def leap {Q : Type} [DecidableEq Q] (F : Q) (rules : List Rule) (frames : List Frame) (x : Cost) (c : RCfg Q) : Option (RCfg Q × Nat) :=
  if c.st = F then
    let g := gap c.l
    let m := g.1.getD x.m
    if m = 0 then none else
    match TM.pop c.r with
    | (true, _) => none
    | (false, r) =>
      match parse r none with
      | none => none
      | some W =>
        match many rules frames x.f x.g x.t x.k m W with
        | none => none
        | some (S, j, s) =>
          if j = 0 then none else
          some (⟨if g.1 = none then [] else rcons [false] (2 * (m - j)) g.2, ([false], 1) :: render S, F⟩, s)
  else none

theorem den_blanks : ∀ l : Side, den l = rep (blanks l).1 [false] (den (blanks l).2)
  | [] => rfl
  | (w, n) :: l => by
    unfold blanks
    split
    · rename_i h
      rw [den_cons, den_blanks l, h, rep_same, rep_add]
      simp only [List.length_replicate]
    · rfl

theorem gap_none {l : Side} (h : (gap l).1 = none) : den l = blank := by
  unfold gap at h
  simp only at h
  split at h
  · rename_i hb
    rw [den_blanks, hb]
    generalize (blanks l).1 = z
    induction z with
    | zero => rfl
    | succ z ih => rw [rep_succ, ih]; exact cons_false_blank
  · cases h

theorem gap_some {l : Side} {n : Nat} (h : (gap l).1 = some n) : den l = rep n [false, false] (den (gap l).2) := by
  unfold gap at h ⊢
  simp only at h ⊢
  split at h
  · cases h
  · rename_i hb
    simp only [Option.some.injEq] at h
    rw [ite_eq_right hb]
    simp only
    rw [den_rcons, den_blanks l, ← h]
    show _ = rep ((blanks l).1 / 2) ([false] ++ [false]) _
    rw [← rep_double_word, ← rep_add, show 2 * ((blanks l).1 / 2) + (blanks l).1 % 2 = (blanks l).1 by omega]

/-! ## Crossings from any phase of a run -/

/-- The cells in front of the first run of at least three copies of a longer word: at most `m` of them. -/
def front : Nat → Side → Option (List Bool × List Bool × Nat × Side)
  | _, [] => none
  | m, (w, n) :: s =>
    if 2 ≤ w.length ∧ 3 ≤ n then some ([], w, n, s)
    else if w.length * n ≤ m then
      match front (m - w.length * n) s with
      | some (y, v, k, t) => some ((List.replicate n w).flatten ++ y, v, k, t)
      | none => none
    else none

theorem front_spec : ∀ {s : Side} {m : Nat} {y w : List Bool} {n : Nat} {t : Side}, front m s = some (y, w, n, t) →
    den s = app y (rep n w (den t))
  | [], _, _, _, _, _, h => by cases h
  | (v, k) :: s, m, y, w, n, t, h => by
    unfold front at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
    · split at h
      · split at h
        · rename_i y' v' k' t' e
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          rw [den_cons, front_spec e, ← app_app, app_flatten]
        · cases h
      · cases h

/-- The same side with that run in front, its word read from the first cell. -/
def rot (s : Side) : Option Side :=
  match front 8 s with
  | none => none
  | some (y, w, n, t) => let v := (y ++ w).take w.length; if y ++ w = v ++ y then some ((v, n) :: pushCells y t) else none

theorem rot_spec {s s' : Side} (h : rot s = some s') : den s = den s' := by
  unfold rot at h
  split at h
  · cases h
  · rename_i y w n t e
    simp only at h
    split at h
    · rename_i hv
      simp only [Option.some.injEq] at h
      rw [← h, den_cons, den_pushCells, front_spec e]
      exact rep_rotate n y w _ hv _
    · cases h

/-- The first of a list of tries that works. -/
def first {α : Type} (f : Nat → Option α) : List Nat → Option α
  | [] => none
  | j :: l => match f j with
    | some x => some x
    | none => first f l

theorem first_spec {α : Type} {f : Nat → Option α} {x : α} : ∀ {l : List Nat}, first f l = some x → ∃ j, f j = some x
  | [], h => by cases h
  | j :: l, h => by
    unfold first at h
    split at h
    · rename_i e; exact ⟨j, by rw [e, h]⟩
    · exact first_spec h

/-- A crossing of the next long run, to the right or to the left, from any phase and with up to `12` cells carried along. -/
def wide {Q : Type} [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q)) (c : RCfg Q) : Option (RCfg Q × Nat) :=
  orL ((rot c.r).bind fun r => first (fun j => crossR δ [] j ⟨c.l, r, c.st⟩) [0, 1, 2, 3, 4, 6, 8, 12]) fun _ =>
  (rot c.l).bind fun l => first (fun j => crossL δ [] j ⟨l, c.r, c.st⟩) [1, 2, 3, 4, 6, 8, 12]

theorem wide_ok {Q : Type} [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q)) : JumpOK δ (wide δ) := by
  intro c c' n h
  refine ReachGe.of_steps δ ?_
  unfold wide at h
  rcases orL_cases h with h | h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨r, e, h⟩ := h
    obtain ⟨j, h⟩ := first_spec h
    have := crossR_spec δ _ _ _ _ _ h
    unfold RCfg.toCfg at this ⊢
    rw [rot_spec e]; exact this
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨l, e, h⟩ := h
    obtain ⟨j, h⟩ := first_spec h
    have := crossL_spec δ _ _ _ _ _ h
    unfold RCfg.toCfg at this ⊢
    rw [rot_spec e]; exact this

/-- The visits, or else a crossing. -/
def jumps {Q : Type} [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q)) (F : Q) (rules : List Rule) (frames : List Frame)
    (x : Cost) (c : RCfg Q) : Option (RCfg Q × Nat) :=
  orL (leap F rules frames x c) fun _ => wide δ c

section
variable {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {F B : Q} (M : Moves δ F B)
include M

theorem many_sound {rules : List Rule} {frames : List Frame} (ok : rules.all Rule.ok = true)
    (ok' : frames.all Frame.ok = true) (f g t : Nat) : ∀ (k m : Nat) (S S' : PW) (j s : Nat),
    many rules frames f g t k m S = some (S', j, s) → j ≤ m ∧ Viss δ F B s j S.digits S'.digits := by
  have G := whole_good (hits_sound M ok ok' f false)
  have z : ∀ {S S' : PW} {j s m : Nat}, some (S, 0, 0) = some (S', j, s) → j ≤ m ∧ Viss δ F B s j S.digits S'.digits := by
    intro S S' j s m e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨Nat.zero_le _, rfl, rfl⟩
  induction t with
  | zero => intro k m S S' j s e; exact z e
  | succ t ih =>
    intro k m S S' j s e
    simp only [many] at e
    split at e
    · exact z e
    · rename_i h0
      split at e
      · rename_i T e₁
        split at e₁
        · cases e₁
        · have e₁ := digits_strip _ e₁
          split at e
          · rename_i T' i s₁ e₂
            simp only [Option.map_eq_some_iff] at e
            obtain ⟨⟨V, j', s'⟩, e, e'⟩ := e
            simp only [Prod.mk.injEq] at e'
            obtain ⟨rfl, rfl, rfl⟩ := e'
            obtain ⟨g₁, g₂⟩ := ih _ _ _ _ _ _ e
            obtain ⟨hi, h⟩ := hits_sound M ok ok' _ _ _ _ _ _ _ e₂
            have h := viss_top M h
            rw [digits_pushL] at g₂
            rw [e₁]
            exact ⟨by omega, h.add g₂⟩
          · exact z e
      · split at e
        · rename_i S₁ e₁
          simp only [Option.map_eq_some_iff] at e
          obtain ⟨⟨V, j', s'⟩, e, e'⟩ := e
          simp only [Prod.mk.injEq] at e'
          obtain ⟨rfl, rfl, rfl⟩ := e'
          obtain ⟨g₁, g₂⟩ := ih _ _ _ _ _ _ e
          exact ⟨by omega, ((Chain.one (visit_sound G e₁)).add g₂).le (by omega)⟩
        · exact z e

theorem leap_ok [DecidableEq Q] {rules : List Rule} {frames : List Frame} (ok : rules.all Rule.ok = true)
    (ok' : frames.all Frame.ok = true) (x : Cost) : JumpOK δ (leap F rules frames x) := by
  intro c c' n e
  unfold leap at e
  split at e
  · rename_i hF
    simp only at e
    split at e
    · cases e
    · split at e
      · cases e
      · rename_i r hr
        split at e
        · cases e
        · rename_i W e₁
          split at e
          · cases e
          · rename_i S j s e₂
            split at e
            · cases e
            · simp only [Option.some.injEq, Prod.mk.injEq] at e
              obtain ⟨rfl, rfl⟩ := e
              obtain ⟨hj, h⟩ := many_sound M ok ok' _ _ _ _ _ _ _ _ _ e₂
              have h₁ := parse_reads _ _ _ e₁
              have run := viss_run M h
              rw [h₁.2] at run
              have hR : den c.r = cons false (den r) := by rw [den_pop c.r, hr]
              have hR' : den (([false], 1) :: render S) = cons false (dw S.digits) := by rw [den_cons, rep_one, den_render]; rfl
              unfold RCfg.toCfg
              rw [hR, hR', hF]
              cases hg : (gap c.l).1 with
              | none =>
                have := run blank
                rw [rep_blank] at this
                rw [gap_none hg]
                exact this
              | some m =>
                rw [hg, Option.getD_some] at hj
                have := run (rep (m - j) [false, false] (den (gap c.l).2))
                rw [← rep_add, show j + (m - j) = m by omega, ← gap_some hg] at this
                simp only [reduceCtorEq, ↓reduceIte, Option.getD_some, den_rcons]
                rw [show rep (2 * (m - j)) [false] (den (gap c.l).2) = rep (m - j) [false, false] (den (gap c.l).2) from
                  rep_double_word _ _ _]
                exact this
  · cases e

/-- No halt in `N` steps from blank tape, by one run. -/
theorem far_run [DecidableEq Q] {rules : List Rule} {frames : List Frame} {ws : List (List Bool)} {x : Cost} {N fuel : Nat}
    (q : Q) (h : (rules.all Rule.ok && frames.all Frame.ok && run δ ws (jumps δ F rules frames x) N fuel ⟨[], [], q⟩ 0) = true) :
    ∃ c, steps δ N (blankCfg q) = some c := by
  simp only [Bool.and_eq_true] at h
  refine run_ok δ ws (fun c c' n e => ?_) h.2
  rcases orL_cases e with e | e
  · exact leap_ok M h.1.1 h.1.2 x c c' n e
  · exact wide_ok δ c c' n e

end

end TM.DigitPower
