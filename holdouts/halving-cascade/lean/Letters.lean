import TM.RLE
import TM.ChunkRun

/-!
# Words of letters through a piece of tape, with a step count

The head comes to a cut of the tape from the left in state `b` or `a` and goes back over it in `f`: one *letter* (as in `Tidy.lean`,
here with a lower bound for the number of steps).  `feed W xs` lets a word `W` of cells answer the letters `xs` and says which letters
it hands on to its right (`feed_sound`).  Four cells `0101` of ground hand on every letter unchanged and cost eight steps for each (`seq_ground`).
So a stretch of ground may stand between two pieces at any length, and each piece can answer many letters before the next one is looked at.
-/

namespace Walls

open TM

variable {Q : Type} [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q)) (b a f : Q)

/-- The state in which a letter comes. -/
def lt (x : Bool) : Q := if x then b else a

/-- The half line `T` answers in at least `k` steps a head that comes in state `x`, and is then `T'`. -/
def Ans (x : Q) (T T' : Tape) (k : Nat) : Prop := ∀ L : Tape, ReachGe δ ⟨L, T, x⟩ ⟨tail L, cons (L 0) T', f⟩ k

/-- It answers a word of letters. -/
inductive Seq : List Bool → Tape → Tape → Nat → Prop
  | nil (T : Tape) : Seq [] T T 0
  | cons {x : Bool} {xs : List Bool} {T T₁ T' : Tape} {j k : Nat} (h : Ans δ f (lt b a x) T T₁ j) (t : Seq xs T₁ T' k) :
      Seq (x :: xs) T T' (j + k)

omit [DecidableEq Q]

theorem Seq.of_eq {xs : List Bool} {T T' : Tape} {j k : Nat} (h : Seq δ b a f xs T T' j) (e : j = k) : Seq δ b a f xs T T' k := e ▸ h

theorem Seq.append {xs ys : List Bool} {T T₁ T' : Tape} {j k : Nat} (h : Seq δ b a f xs T T₁ j) (h' : Seq δ b a f ys T₁ T' k) :
    Seq δ b a f (xs ++ ys) T T' (j + k) := by
  induction h with
  | nil => simpa using h'
  | cons h _ ih => exact (Seq.cons h (ih h')).of_eq _ _ _ _ (by omega)

theorem Seq.split {xs ys : List Bool} {T T' : Tape} {k : Nat} (h : Seq δ b a f (xs ++ ys) T T' k) :
    ∃ T₁ i j, k = i + j ∧ Seq δ b a f xs T T₁ i ∧ Seq δ b a f ys T₁ T' j := by
  induction xs generalizing T k with
  | nil => exact ⟨T, 0, k, by omega, .nil T, h⟩
  | cons x xs ih =>
    cases h with
    | cons h t =>
      obtain ⟨T₁, i, j, e, h₁, h₂⟩ := ih t
      exact ⟨T₁, _, j, by omega, .cons h h₁, h₂⟩

/-! ## A word of cells between unknown neighbours -/

variable [DecidableEq Q]

/-- One letter in a word: `l` the cells left of the head (nearest first), `r` from the head on; `ys` the letters handed on. -/
def go : Nat → List Bool → List Bool → Q → Option (List Bool × List Bool)
  | 0, _, _, _ => none
  | n + 1, l, [], s =>
    match l with
    | [] => none
    | c :: l =>
      if s = b then (go n l [c] f).map fun p => (p.1, true :: p.2)
      else if s = a then (go n l [c] f).map fun p => (p.1, false :: p.2)
      else none
  | n + 1, l, v :: r, s =>
    match δ s v with
    | none => none
    | some (w, .R, q) => go n (w :: l) r q
    | some (w, .L, q) =>
      match l with
      | [] => if q = f then some (w :: r, []) else none
      | c :: l => go n l (c :: w :: r) q

/-- A word of letters. -/
def feed (fuel : Nat) : List Bool → List Bool → Option (List Bool × List Bool)
  | W, [] => some (W, [])
  | W, x :: xs =>
    match go δ b a f fuel [] W (lt b a x) with
    | none => none
    | some (W₁, ys) => (feed fuel W₁ xs).map fun p => (p.1, ys ++ p.2)

variable {δ b a f}

theorem go_sound {n : Nat} : ∀ {l r : List Bool} {s : Q} {r' ys : List Bool}, go δ b a f n l r s = some (r', ys) →
    ∀ {T T' : Tape} {k : Nat}, Seq δ b a f ys T T' k → ∀ L : Tape,
      ReachGe δ ⟨app l L, app r T, s⟩ ⟨tail L, cons (L 0) (app r' T'), f⟩ k := by
  induction n with
  | zero => intro l r s r' ys h; simp [go] at h
  | succ n ih =>
    intro l r s r' ys h T T' k hT L
    cases r with
    | nil =>
      cases l with
      | nil => simp [go] at h
      | cons c l =>
        have key : ∀ x : Bool, s = lt b a x → (go δ b a f n l [c] f).map (fun p => (p.1, x :: p.2)) = some (r', ys) →
            ReachGe δ ⟨app (c :: l) L, app [] T, s⟩ ⟨tail L, cons (L 0) (app r' T'), f⟩ k := by
          intro x hx h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨p, hp, he⟩ := h
          cases he
          cases hT with
          | cons h₁ t =>
            have h₂ := h₁ (app (c :: l) L)
            rw [← hx] at h₂
            exact h₂.trans δ (ih hp t L)
        simp only [go] at h
        split at h
        · next hs => exact key true (by simp [lt, hs]) h
        · split at h
          · next hs => exact key false (by simp [lt, hs]) h
          · cases h
    | cons v r =>
      simp only [go] at h
      cases hδ : δ s v with
      | none => simp [hδ] at h
      | some p =>
        obtain ⟨w, d, q⟩ := p
        cases d with
        | R =>
          simp only [hδ] at h
          have e : steps δ 1 ⟨app l L, app (v :: r) T, s⟩ = some ⟨app (w :: l) L, app r T, q⟩ := by simp [steps, step, app, hδ]
          exact ((ReachGe.of_steps δ e).trans δ (ih h hT L)).mono δ (by omega)
        | L =>
          simp only [hδ] at h
          cases l with
          | nil =>
            simp only at h
            split at h
            · next hq =>
              cases h; subst hq
              cases hT
              exact ⟨1, by omega, by simp [steps, step, app, hδ]⟩
            · cases h
          | cons c l =>
            simp only at h
            have e : steps δ 1 ⟨app (c :: l) L, app (v :: r) T, s⟩ = some ⟨app l L, app (c :: w :: r) T, q⟩ := by
              simp [steps, step, app, hδ]
            exact ((ReachGe.of_steps δ e).trans δ (ih h hT L)).mono δ (by omega)

/-- **What `feed` computes is what the machine does**, whatever stands to the right. -/
theorem feed_sound {fuel : Nat} : ∀ {xs W W' ys : List Bool}, feed δ b a f fuel W xs = some (W', ys) →
    ∀ {T T' : Tape} {k : Nat}, Seq δ b a f ys T T' k → Seq δ b a f xs (app W T) (app W' T') k := by
  intro xs
  induction xs with
  | nil => intro W W' ys h T T' k hT; simp only [feed] at h; cases h; cases hT; exact .nil _
  | cons x xs ih =>
    intro W W' ys h T T' k hT
    simp only [feed] at h
    cases hg : go δ b a f fuel [] W (lt b a x) with
    | none => simp [hg] at h
    | some p =>
      obtain ⟨W₁, zs⟩ := p
      simp only [hg, Option.map_eq_some_iff] at h
      obtain ⟨p, hp, he⟩ := h
      cases he
      obtain ⟨T₁, i, j, e, h₁, h₂⟩ := hT.split
      subst e
      exact .cons (fun L => go_sound hg h₁ L) (ih hp h₂)

/-! ## Ground -/

/-- Four cells of ground. -/
def G : List Bool := [false, true, false, true]

/-- `n` times four cells of ground. -/
def gs (n : Nat) : List Bool := (List.replicate n G).flatten

theorem app_append (u v : List Bool) (T : Tape) : app (u ++ v) T = app u (app v T) := (app_app u v T).symm

theorem app_gs (n : Nat) (T : Tape) : app (gs n) T = rep n G T := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [gs, List.replicate_succ, List.flatten_cons, rep_succ] at *; rw [app_append, ih]

variable (δ b a f)

/-- The moves on ground: those of the core of `Core.lean`, with a fourth state `c`. -/
structure OnGround (c : Q) : Prop where
  b0 : δ b false = some (true, .R, c)
  b1 : δ b true = some (false, .R, b)
  c1 : δ c true = some (false, .R, a)
  a0 : δ a false = some (true, .R, b)
  a1 : δ a true = some (false, .L, f)
  f0 : δ f false = some (true, .L, a)

variable {δ b a f}

omit [DecidableEq Q]

theorem ans_ground {c : Q} (H : OnGround δ b a f c) (x : Bool) {T T' : Tape} {k : Nat} (h : Ans δ f (lt b a x) T T' k) :
    Ans δ f (lt b a x) (app G T) (app G T') (k + 8) := by
  intro L
  have h₁ : steps δ 4 ⟨L, app G T, lt b a x⟩ = some ⟨app [false, true, false, true] L, T, lt b a x⟩ := by
    cases x <;> simp [steps, step, app, G, lt, H.b0, H.b1, H.c1, H.a0]
  have h₂ : steps δ 4 ⟨tail (app [false, true, false, true] L), cons ((app [false, true, false, true] L) 0) T', f⟩ =
      some ⟨tail L, cons (L 0) (app G T'), f⟩ := by
    simp [steps, step, app, G, H.a1, H.f0]
  exact (((ReachGe.of_steps δ h₁).trans δ (h _)).trans δ (ReachGe.of_steps δ h₂)).mono δ (by omega)

theorem ans_rep {c : Q} (H : OnGround δ b a f c) (x : Bool) (n : Nat) {T T' : Tape} {k : Nat} (h : Ans δ f (lt b a x) T T' k) :
    Ans δ f (lt b a x) (rep n G T) (rep n G T') (k + 8 * n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ans_ground H x ih

/-- **Ground hands on a word of letters**, eight steps for four cells and a letter. -/
theorem seq_ground {c : Q} (H : OnGround δ b a f c) (n : Nat) {xs : List Bool} {T T' : Tape} {k : Nat} (h : Seq δ b a f xs T T' k) :
    Seq δ b a f xs (rep n G T) (rep n G T') (k + xs.length * (8 * n)) := by
  induction h with
  | nil => exact (Seq.nil _).of_eq _ _ _ _ (by simp)
  | cons h₁ _ ih =>
    refine (Seq.cons (ans_rep H _ n h₁) ih).of_eq _ _ _ _ ?_
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-! ## Words of letters as numbers -/

/-- The letters of a number: its binary digits after the first 1. -/
def dec (c : Nat) : List Bool := if _h : c < 2 then [] else dec (c / 2) ++ [c % 2 == 1]
termination_by c
decreasing_by omega

/-- The same, faster. -/
def decGo (c : Nat) (l : List Bool) : List Bool := if _h : c < 2 then l else decGo (c / 2) ((c % 2 == 1) :: l)
termination_by c
decreasing_by omega

theorem decGo_eq (c : Nat) (l : List Bool) : decGo c l = dec c ++ l := by
  induction c, l using decGo.induct with
  | case1 c l h => rw [decGo, dite_eq_left h, dec, dite_eq_left h]; rfl
  | case2 c l h ih => rw [decGo, dite_eq_right h, dec, dite_eq_right h, ih]; simp

def decFast (c : Nat) : List Bool := decGo c []

@[csimp] theorem dec_fast : @dec = @decFast := by funext c; simp [decFast, decGo_eq]

/-- The number of a word. -/
def enc (xs : List Bool) : Nat := xs.foldl (fun n x => 2 * n + x.toNat) 1

theorem dec_split (h : Nat) (hh : 0 < h) : ∀ (k y : Nat), y < 2 ^ k → dec (h * 2 ^ k + y) = dec h ++ dec (2 ^ k + y) := by
  intro k
  induction k with
  | zero => intro y hy; have : y = 0 := by simpa using hy
            subst this; simp [show dec 1 = [] by rw [dec]; simp]
  | succ k ih =>
    intro y hy
    have hp : 0 < 2 ^ k := Nat.two_pow_pos k
    have h1 : 1 * 2 ^ k ≤ h * 2 ^ k := Nat.mul_le_mul_right _ hh
    have e : h * 2 ^ (k + 1) = 2 * (h * 2 ^ k) := by rw [Nat.pow_succ]; ac_rfl
    have e' : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ac_rfl
    rw [dec, dite_eq_right (by omega), dec.eq_def (2 ^ (k + 1) + y), dite_eq_right (by omega),
      show (h * 2 ^ (k + 1) + y) / 2 = h * 2 ^ k + y / 2 by omega, show (2 ^ (k + 1) + y) / 2 = 2 ^ k + y / 2 by omega,
      ih (y / 2) (by omega), List.append_assoc,
      show (h * 2 ^ (k + 1) + y) % 2 = (2 ^ (k + 1) + y) % 2 by omega]

theorem dec_length (c : Nat) : (dec c).length = c.log2 := by
  induction c using dec.induct with
  | case1 c h => rw [dec, dite_eq_left h, Nat.log2_def, ite_eq_right (by omega)]; rfl
  | case2 c h ih => rw [dec, dite_eq_right h, Nat.log2_def, ite_eq_left (by omega)]; simp [ih]

end Walls
