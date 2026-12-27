import TM

/-!
# The tidy signal moves a whole row of walls

A sweep comes to a cut of the tape from the left in state `b` or `a` (the two phases) and goes back over it in `f`: that is
one *letter*.  `Ans x T T'`: sent into the half line `T` in state `x`, the head comes back in `f` and leaves `T'`.

`feed` runs the machine on a word `W` whose right neighbour is unknown: each time the head leaves `W` on the right, the state
is noted, and the head is put back on the last cell in `f`.  So `feed W xs = some (W', ys)` says: if the neighbour answers the
letters `ys`, then `W` with its neighbour answers `xs` (`feed_sound`).  This is a finite computation.

The *tidy signal* is `b b b a a a b b b a a a …`; `sig i` is one period of it, begun at its letter `i`.  A *tile* `w` from `i` to `j`
is a word with `feed w (sig i) = (w', sig j)` and `0101 w' = w 0101`: one period moves it four cells to the left, unchanged, and it
hands one period on to its right.  Tiles can be put next to each other in any number (`Row`), and then the same holds for the whole row
(`row_moves`).  If the far end `E` followed by blank tape turns one period into the fixed word `u` in front of `E`, any number of periods
is answered: the row stands where it stood relative to the signal, and only the far end has grown (`tidy`).
-/

namespace Tidy

open TM

variable {Q : Type} [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q)) (b a f : Q)

/-- The half line `T` answers the letter `x` and is then `T'`. -/
def Ans (x : Q) (T T' : Tape) : Prop := ∀ L : Tape, ∃ n, steps δ n ⟨L, T, x⟩ = some ⟨tail L, cons (L 0) T', f⟩

/-- It answers a word of letters. -/
inductive Seq : List Q → Tape → Tape → Prop
  | nil (T : Tape) : Seq [] T T
  | cons {x : Q} {xs : List Q} {T T₁ T' : Tape} (h : Ans δ f x T T₁) (t : Seq xs T₁ T') : Seq (x :: xs) T T'

omit [DecidableEq Q] in
theorem Seq.append {xs ys : List Q} {T T₁ T' : Tape} (h : Seq δ f xs T T₁) (h' : Seq δ f ys T₁ T') : Seq δ f (xs ++ ys) T T' := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h (ih h')

omit [DecidableEq Q] in
theorem Seq.split {xs ys : List Q} {T T' : Tape} (h : Seq δ f (xs ++ ys) T T') : ∃ T₁, Seq δ f xs T T₁ ∧ Seq δ f ys T₁ T' := by
  induction xs generalizing T with
  | nil => exact ⟨T, .nil T, h⟩
  | cons x xs ih =>
    cases h with
    | cons h t => obtain ⟨T₁, h₁, h₂⟩ := ih t; exact ⟨T₁, .cons h h₁, h₂⟩

/-- One letter in a word: `l` the cells left of the head (nearest first), `r` from the head on. -/
def go : Nat → List Bool → List Bool → Q → Option (List Bool × List Q)
  | 0, _, _, _ => none
  | n + 1, l, [], s =>
    match l with
    | [] => none
    | c :: l => (go n l [c] f).map fun p => (p.1, s :: p.2)
  | n + 1, l, v :: r, s =>
    match δ s v with
    | none => none
    | some (w, .R, q) => go n (w :: l) r q
    | some (w, .L, q) =>
      match l with
      | [] => if q = f then some (w :: r, []) else none
      | c :: l => go n l (c :: w :: r) q

/-- A word of letters. -/
def feed (fuel : Nat) : List Bool → List Q → Option (List Bool × List Q)
  | W, [] => some (W, [])
  | W, x :: xs =>
    match go δ f fuel [] W x with
    | none => none
    | some (W₁, ys) => (feed fuel W₁ xs).map fun p => (p.1, ys ++ p.2)

variable {δ f}

theorem go_sound {n : Nat} : ∀ {l r : List Bool} {s : Q} {r' : List Bool} {ys : List Q}, go δ f n l r s = some (r', ys) →
    ∀ {T T' : Tape}, Seq δ f ys T T' → ∀ L : Tape,
      ∃ m, steps δ m ⟨app l L, app r T, s⟩ = some ⟨tail L, cons (L 0) (app r' T'), f⟩ := by
  induction n with
  | zero => intro l r s r' ys h; simp [go] at h
  | succ n ih =>
    intro l r s r' ys h T T' hT L
    cases r with
    | nil =>
      cases l with
      | nil => simp [go] at h
      | cons c l =>
        simp only [go, Option.map_eq_some_iff] at h
        obtain ⟨p, hp, he⟩ := h
        cases he
        cases hT with
        | cons h₁ t =>
          obtain ⟨m, hm⟩ := h₁ (app (c :: l) L)
          obtain ⟨m', hm'⟩ := ih hp t L
          exact ⟨m + m', steps_seq δ (show steps δ m ⟨app (c :: l) L, app [] T, s⟩ = _ from hm) hm'⟩
    | cons v r =>
      simp only [go] at h
      cases hδ : δ s v with
      | none => simp [hδ] at h
      | some p =>
        obtain ⟨w, d, q⟩ := p
        cases d with
        | R =>
          simp only [hδ] at h
          obtain ⟨m, hm⟩ := ih h hT L
          refine ⟨m + 1, ?_⟩
          have e : step δ ⟨app l L, app (v :: r) T, s⟩ = some ⟨app (w :: l) L, app r T, q⟩ := by simp [step, app, hδ]
          rw [steps_succ_of_step δ m e]; exact hm
        | L =>
          simp only [hδ] at h
          cases l with
          | nil =>
            simp only at h
            split at h
            · next hq =>
              cases h; subst hq
              cases hT
              refine ⟨1, ?_⟩
              simp [steps, step, app, hδ]
            · cases h
          | cons c l =>
            simp only at h
            obtain ⟨m, hm⟩ := ih h hT L
            refine ⟨m + 1, ?_⟩
            have e : step δ ⟨app (c :: l) L, app (v :: r) T, s⟩ = some ⟨app l L, app (c :: w :: r) T, q⟩ := by
              simp [step, app, hδ]
            rw [steps_succ_of_step δ m e]; exact hm

/-- **What `feed` computes is what the machine does**, whatever stands to the right. -/
theorem feed_sound {fuel : Nat} : ∀ {xs : List Q} {W W' : List Bool} {ys : List Q}, feed δ f fuel W xs = some (W', ys) →
    ∀ {T T' : Tape}, Seq δ f ys T T' → Seq δ f xs (app W T) (app W' T') := by
  intro xs
  induction xs with
  | nil => intro W W' ys h T T' hT; simp only [feed] at h; cases h; cases hT; exact .nil _
  | cons x xs ih =>
    intro W W' ys h T T' hT
    simp only [feed] at h
    cases hg : go δ f fuel [] W x with
    | none => simp [hg] at h
    | some p =>
      obtain ⟨W₁, zs⟩ := p
      simp only [hg, Option.map_eq_some_iff] at h
      obtain ⟨p, hp, he⟩ := h
      cases he
      obtain ⟨T₁, h₁, h₂⟩ := hT.split
      exact .cons (fun L => go_sound hg h₁ L) (ih hp h₂)

variable (δ f)

/-- One period of the tidy signal, begun at letter `i`. -/
def sig (i : Nat) : List Q := (List.range 6).map fun n => if (n + i) % 6 < 3 then b else a

/-- Two pairs of clean ground. -/
def gr : List Bool := [false, true, false, true]

/-- The word `w` takes one period begun at `i`, moves four cells to the left and hands on a period begun at `j`. -/
def tile (i j : Nat) (w : List Bool) : Bool :=
  match feed δ f 400 w (sig b a i) with
  | some (w', ys) => decide (gr ++ w' = w ++ gr) && decide (ys = sig b a j)
  | none => false

/-- One period begun at `i`, sent into the half line `T`, leaves it four cells further left as `T'`. -/
def Moves (i : Nat) (T T' : Tape) : Prop := ∃ X, Seq δ f (sig b a i) T X ∧ app gr X = T'

/-- Tiles in a row. -/
inductive Row : Nat → Nat → List Bool → Prop
  | nil (i : Nat) : Row i i []
  | cons {i j k : Nat} {w W : List Bool} (h : tile δ b a f i j w = true) (t : Row j k W) : Row i k (w ++ W)

variable {δ b a f}

theorem app_append (u v : List Bool) (T : Tape) : app (u ++ v) T = app u (app v T) := by
  induction u with
  | nil => rfl
  | cons c u ih => simp [app, ih]

theorem tile_moves {i j : Nat} {w : List Bool} (h : tile δ b a f i j w = true) {T T' : Tape} (hT : Moves δ b a f j T T') :
    Moves δ b a f i (app w T) (app w T') := by
  obtain ⟨X, hX, rfl⟩ := hT
  unfold tile at h
  split at h
  · next w' ys hf =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h₁, rfl⟩ := h
    exact ⟨app w' X, feed_sound hf hX, by rw [← app_append, h₁, app_append]⟩
  · cases h

/-- **A row of tiles moves four cells to the left as a whole**, if what follows it takes the period that comes out. -/
theorem row_moves {i j : Nat} {W : List Bool} (h : Row δ b a f i j W) {T T' : Tape} (hT : Moves δ b a f j T T') :
    Moves δ b a f i (app W T) (app W T') := by
  induction h with
  | nil i => exact hT
  | cons h _ ih => rw [app_append, app_append]; exact tile_moves h (ih hT)

variable (δ b a f)

/-- The far end: `E` and blank tape take one period begun at `j` and leave `u` in front of `E`. -/
def endOk (j z : Nat) (u E : List Bool) : Bool :=
  match feed δ f 4000 (E ++ List.replicate (z + u.length) false) (sig b a j) with
  | some (y, ys) => decide (gr ++ y = u ++ E ++ List.replicate (z + 4) false) && decide (ys = [])
  | none => false

/-- Clean ground hands on both letters. -/
def groundOk : Bool := decide (feed δ f 40 gr [b] = some (gr, [b])) && decide (feed δ f 40 gr [a] = some (gr, [a]))

/-- `k` periods. -/
def sigs (i : Nat) : Nat → List Q
  | 0 => []
  | k + 1 => sig b a i ++ sigs i k

variable {δ b a f}

theorem app_blank (n : Nat) : app (List.replicate n false) blank = blank := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, app, ih]; funext i; cases i <;> rfl

theorem end_moves {j z : Nat} {u E : List Bool} (h : endOk δ b a f j z u E = true) :
    Moves δ b a f j (app E blank) (app u (app E blank)) := by
  unfold endOk at h
  split at h
  · next y ys hf =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h₁, rfl⟩ := h
    have h₂ := feed_sound hf (Seq.nil blank)
    rw [app_append, app_blank] at h₂
    exact ⟨_, h₂, by rw [← app_append, h₁, app_append, app_append, app_blank]⟩
  · cases h

theorem ground_seq (hg : groundOk δ b a f = true) {xs : List Q} (hx : ∀ x ∈ xs, x = b ∨ x = a) {T T' : Tape}
    (h : Seq δ f xs T T') : Seq δ f xs (app gr T) (app gr T') := by
  simp only [groundOk, Bool.and_eq_true, decide_eq_true_eq] at hg
  induction h with
  | nil T => exact .nil _
  | cons h _ ih =>
    refine Seq.append δ f (xs := [_]) ?_ (ih fun x hm => hx x (List.mem_cons_of_mem _ hm))
    rcases hx _ List.mem_cons_self with rfl | rfl
    · exact feed_sound hg.1 (.cons h (.nil _))
    · exact feed_sound hg.2 (.cons h (.nil _))

omit [DecidableEq Q] in
theorem sig_letters (i : Nat) : ∀ x ∈ sig b a i, x = b ∨ x = a := by
  intro x hx
  simp only [sig, List.mem_map] at hx
  obtain ⟨n, -, rfl⟩ := hx
  split
  · exact .inl rfl
  · exact .inr rfl

theorem ground_rep (hg : groundOk δ b a f = true) {i : Nat} {T T' : Tape} (h : Seq δ f (sig b a i) T T') (n : Nat) :
    Seq δ f (sig b a i) (rep n gr T) (rep n gr T') := by
  induction n with
  | zero => exact h
  | succ n ih => exact ground_seq hg (sig_letters i) ih

/-- **Any number of periods.**  In front of a row of tiles with a good far end lies clean ground, two pairs for each period to come.  Every letter
is answered, so the machine does not halt while the tidy signal lasts; after `k` periods the row has moved `4 k` cells to the left, unchanged, and the
far end has grown by `k` copies of `u`. -/
theorem tidy (hg : groundOk δ b a f = true) {i j z : Nat} {W u E : List Bool} (hW : Row δ b a f i j W)
    (hu : tile δ b a f j j u = true) (hE : endOk δ b a f j z u E = true) (k : Nat) :
    Seq δ f (sigs b a i k) (rep k gr (app W (app E blank))) (app W (rep k u (app E blank))) := by
  have rows : ∀ m, Moves δ b a f j (rep m u (app E blank)) (rep (m + 1) u (app E blank)) := by
    intro m
    induction m with
    | zero => exact end_moves hE
    | succ m ih => exact tile_moves hu ih
  have main : ∀ k m, Seq δ f (sigs b a i k) (rep k gr (app W (rep m u (app E blank)))) (app W (rep (m + k) u (app E blank))) := by
    intro k
    induction k with
    | zero => intro m; exact .nil _
    | succ k ih =>
      intro m
      obtain ⟨X, hX, hX'⟩ := row_moves hW (rows m)
      have h₁ := ground_rep hg hX (k + 1)
      rw [← rep_app_comm k gr X, hX'] at h₁
      have h₂ := ih (m + 1)
      rw [show m + 1 + k = m + (k + 1) by omega] at h₂
      exact h₁.append δ f h₂
  simpa using main k 0

end Tidy
