import Machine

/-!
# The outer sweep pair for every word

`Rules.lean` proves the sweep pair (as for the sibling 1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---, whose `lean/Sweep.lean` this copies) `11010 w (10)^(k+2) 1 -> 11010 c w (10)^(k+1) 1` for words `w` with up to four
blocks of `c`s.  Here it is proved for every word `w` over the tokens `c = 1101010` and `a = 10`, by induction over
the tokens:

* the rightward pass (state B) crosses each token by its own rule, whatever comes before or after it
  (`c` in 7 steps, leaving `0011001`; `a` in 2 steps, leaving `01`);
* the leftward pass (state B, reading a 0) crosses each image back (`0011001` in 17 steps, `01` in 2 steps),
  leaving the token shifted by three cells: `0101101` for `c`, `01` for `a`;
* the shifted word is the word itself moved by three cells: `010 E(t) = S(t) 010` for both tokens, so
  `010 E(w) = S(w) 010` for every word (`shift`).

The step count is `24 * #c(w) + 4 * #a(w) + 4 * k + 41`, as in `Rules.lean`.  E0 is never read.
-/

namespace H157647

open TM

/-- The two tokens between left-end visits: `c = 1101010`, `a = 10`. -/
inductive Tok where
  | c | a
  deriving DecidableEq, Repr

/-- A token as written on the tape (reading order). -/
def Tok.word : Tok → List Bool
  | .c => [true, true, false, true, false, true, false]
  | .a => [true, false]

/-- What the rightward pass leaves of a token, on the left stack (nearest cell first). -/
def Tok.img : Tok → List Bool
  | .c => [true, false, false, true, true, false, false]
  | .a => [true, false]

/-- A token after the leftward pass: shifted by three cells. -/
def Tok.sh : Tok → List Bool
  | .c => [false, true, false, true, true, false, true]
  | .a => [false, true]

/-- A word of tokens in front of a tape. -/
def enc : List Tok → Tape → Tape
  | [], R => R
  | t :: w, R => app t.word (enc w R)

/-- The shifted word in front of a tape. -/
def encS : List Tok → Tape → Tape
  | [], R => R
  | t :: w, R => app t.sh (encS w R)

/-- The images pushed on the left stack, first token deepest. -/
def push : List Tok → Tape → Tape
  | [], L => L
  | t :: w, L => push w (app t.img L)

/-- Number of `c`s and of `a`s. -/
def nc : List Tok → Nat
  | [] => 0
  | .c :: w => nc w + 1
  | .a :: w => nc w

def na : List Tok → Nat
  | [] => 0
  | .c :: w => na w
  | .a :: w => na w + 1

theorem nc_append (u v : List Tok) : nc (u ++ v) = nc u + nc v := by
  induction u with
  | nil => simp [nc]
  | cons t u ih => cases t <;> simp [nc, ih] <;> omega

theorem na_append (u v : List Tok) : na (u ++ v) = na u + na v := by
  induction u with
  | nil => simp [na]
  | cons t u ih => cases t <;> simp [na, ih] <;> omega

theorem nc_replicate_a (n : Nat) : nc (List.replicate n .a) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, nc, ih]

theorem na_replicate_a (n : Nat) : na (List.replicate n .a) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, na, ih]

theorem enc_append (u v : List Tok) (R : Tape) : enc (u ++ v) R = enc u (enc v R) := by
  induction u with
  | nil => rfl
  | cons t u ih => simp [enc, ih]

theorem enc_replicate_a (n : Nat) (R : Tape) : enc (List.replicate n .a) R = rep n [true, false] R := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, enc, ih, Tok.word]

/-- One token crossed to the right. -/
theorem tok_r (t : Tok) (L R : Tape) :
    steps (match t with | .c => 7 | .a => 2) ⟨L, app t.word R, .B⟩ = some ⟨app t.img L, R, .B⟩ := by
  cases t <;> rfl

/-- One token image crossed back to the left, the head reading a 0. -/
theorem tok_l (t : Tok) (L R : Tape) :
    steps (match t with | .c => 17 | .a => 2) ⟨app t.img L, cons false R, .B⟩ = some ⟨L, cons false (app t.sh R), .B⟩ := by
  cases t <;> rfl

/-- The rightward pass over any word. -/
theorem pass_r (w : List Tok) : ∀ L R : Tape,
    steps (7 * nc w + 2 * na w) ⟨L, enc w R, .B⟩ = some ⟨push w L, R, .B⟩ := by
  induction w with
  | nil => intro L R; rfl
  | cons t w ih =>
    intro L R
    have h := steps_seq trans (tok_r t L (enc w R)) (ih (app t.img L) R)
    cases t <;> exact steps_congr trans (by simp [nc, na]; omega) h

/-- The leftward pass over the images of any word. -/
theorem pass_l (w : List Tok) : ∀ L R : Tape,
    steps (17 * nc w + 2 * na w) ⟨push w L, cons false R, .B⟩ = some ⟨L, cons false (encS w R), .B⟩ := by
  induction w with
  | nil => intro L R; rfl
  | cons t w ih =>
    intro L R
    have h := steps_seq trans (ih (app t.img L) R) (tok_l t L (encS w R))
    cases t <;> exact steps_congr trans (by simp [nc, na]; omega) h

/-- The shifted word is the word moved by three cells. -/
theorem shift (w : List Tok) : ∀ R : Tape,
    app [false, true, false] (enc w R) = encS w (app [false, true, false] R) := by
  induction w with
  | nil => intro R; rfl
  | cons t w ih =>
    intro R
    have e : app [false, true, false] (app t.word (enc w R)) = app t.sh (app [false, true, false] (enc w R)) := by
      cases t <;> rfl
    simp only [enc, encS]
    rw [e, ih]

/-- **The sweep pair, for every word `w` over `c` and `a`.** -/
theorem sweep (w : List Tok) (k : Nat) :
    steps (24 * nc w + 4 * na w + 4 * k + 41)
      ⟨blank, app [true, true, false, true, false] (enc w (rep (k + 2) [true, false] (cons true blank))), .C⟩ =
    some ⟨blank, app [true, true, false, true, false] (enc (.c :: w) (rep (k + 1) [true, false] (cons true blank))), .C⟩ := by
  let P : Tape := app [true, false, false, true, true, false, false, true] blank
  let w' := w ++ List.replicate (k + 2) Tok.a
  have hw : enc w (rep (k + 2) [true, false] (cons true blank)) = enc w' (cons true blank) := by
    simp only [w', enc_append, enc_replicate_a]
  have h0 : ∀ X : Tape, steps 11 ⟨blank, app [true, true, false, true, false] X, .C⟩ = some ⟨P, X, .B⟩ :=
    fun _ => rfl
  have h3 : ∀ L : Tape, steps 4 ⟨L, cons true blank, .B⟩ = some ⟨L, cons false (cons false (cons true blank)), .B⟩ :=
    fun _ => rfl
  have h6 : ∀ Y : Tape, steps 18 ⟨P, cons false Y, .B⟩ =
      some ⟨blank, app [true, true, false, true, false, true, true, false, true] Y, .C⟩ := fun _ => rfl
  have run := steps_seq trans (h0 _) (steps_seq trans (pass_r w' P (cons true blank))
    (steps_seq trans (h3 _) (steps_seq trans (pass_l w' P (cons false (cons true blank))) (h6 _))))
  -- the tape at the end
  have e1 : cons false (cons true blank) = app [false, true, false] blank := by
    show cons false (cons true blank) = cons false (cons true (cons false blank))
    rw [cons_false_blank]
  have e2 : app [true, true, false, true, false, true, true, false, true] (encS w' (cons false (cons true blank))) =
      app [true, true, false, true, false] (enc (.c :: w) (rep (k + 1) [true, false] (cons true blank))) := by
    rw [e1, ← shift w' blank]
    simp only [w', enc, enc_append, enc_replicate_a, List.replicate_succ]
    show app [true, true, false, true, false, true, true, false, true] (app [false, true, false]
        (enc w (rep (k + 2) [true, false] blank))) = _
    rw [show rep (k + 2) [true, false] blank = rep (k + 1) [true, false] (cons true (cons false blank)) from
      (rep_app_comm (k + 1) [true, false] blank).symm, cons_false_blank]
    rfl
  rw [hw, ← e2]
  refine steps_congr trans ?_ run
  simp only [w', nc_append, na_append, nc_replicate_a, na_replicate_a]
  omega

end H157647
