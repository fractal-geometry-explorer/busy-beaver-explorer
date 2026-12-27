import TM.RLE

/-!
# The marker counter `1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB_???---`: a proved run with one operation per visit

Forty holdouts (family F05) run this table, seen in frame A (states renamed, some mirrored); they differ in the cell `D`
writes on a 1, in what `F` does on a 0, and in the state they start in.  Three more run `1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---`
(`OnD.detour`): there `E` on a 1 goes one cell right and comes back, which takes two steps more and halts if that cell is a 1.  The right half of the tape is mostly a list of
blocks `(10)^b 1`, and the machine makes *visits* to it.  A visit to `[b1, ..., bk]` with large enough blocks of the
right parity leaves `[b1 - 5, b2 - 18, b3 - 90, ..., bk + 12·5^(k-2)]` (`visit_closed`; proved before for each machine on
its own in `lean/Family.lean`, here once for every table of the family).

A run that jumps over visits by that rule still has to rewrite the whole list each time.  Here the list is kept
*lazily* (`RL`): a block carries the change that the blocks after it still have to undergo, as a number of units, and the
number of further units that are certainly harmless.  A visit is then one operation on the first block, whatever the
length of the list, and the pending change is handed on by one block whenever a block is used up (`pull`).

* `visit_spec`: a lazy visit is a visit;
* `move_spec`: every move (a visit, one of the rules PUSH, TAIL 1 to 4, POP, a crossing of a run, or one step) is a run
  of the machine;
* `bound`: when `runs v K N m f k (start q)` evaluates to `true`, the first `N` steps from blank tape in state `q`
  make no halt.

A machine's folder carries this over to its own table (`lean/WallRun.lean`, written by `py/gen_wallrun.py` in the
folder of 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---).
-/

namespace TM
namespace WB

inductive St where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- What `D` does on a 1: it writes a cell and goes left in `F`; or, in the table with the detour, it is `0LB`, and then
`E` on a 1 is `1RF`. -/
inductive OnD where
  | wr (b : Bool)
  | detour

instance : Coe Bool OnD := ⟨.wr⟩

/-- What the machines of the family differ in: what `D` does on a 1, and what `F` does on a 0. -/
structure Var where
  d1 : OnD
  f0 : Bool × Dir × St

/-- The table with the detour (`f0` is not used then). -/
def Var.det : Var := ⟨.detour, (false, .L, .D)⟩

/-- The shared table (frame A) `1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB_???---`. -/
def trans (v : Var) : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .L, .C)
  | .B, false => some (false, .R, .C)
  | .B, true => some (false, .R, .B)
  | .C, false => some (true, .L, .D)
  | .C, true => some (false, .R, .E)
  | .D, false => some (false, .L, .E)
  | .D, true => match v.d1 with
    | .wr b => some (b, .L, .F)
    | .detour => some (false, .L, .B)
  | .E, false => some (true, .L, .A)
  | .E, true => match v.d1 with
    | .wr _ => some (false, .L, .B)
    | .detour => some (true, .R, .F)
  | .F, false => match v.d1 with
    | .wr _ => some v.f0
    | .detour => some (false, .L, .D)
  | .F, true => none

variable (v : Var)

abbrev steps := TM.steps (trans v)

variable {v : Var}


/-- The two more steps that `E` on a 1 takes with the detour. -/
def ex (v : Var) : Nat := match v.d1 with
  | .wr _ => 0
  | .detour => 2

/-! ## The seven rules as bbtools.symtm proves them -/

theorem push_raw (k : Nat) (L R : Tape) :
    steps v (6 * k + 15 + ex v) ⟨L, cons false (cons true (cons false (rep (k + 1) [true, false, true, false] (cons true (cons true (cons false (R))))))), .A⟩ = some ⟨rep (k + 1) [false, true, false, false] (cons true (L)), cons false (cons true (cons false (cons true (cons false (R))))), .A⟩ := by
  have hn : 1 + (0 + ((k + 1) * 6 + (8 + ex v))) = 6 * k + 15 + ex v := by omega
  have h0 : steps v 1 ⟨L, cons false (cons true (cons false (rep (k + 1) [true, false, true, false] (cons true (cons true (cons false (R))))))), .A⟩ = some ⟨cons true (L), cons true (cons false (rep (k + 1) [true, false, true, false] (cons true (cons true (cons false (R)))))), .B⟩ := rfl
  have h1 : steps v 0 ⟨cons true (L), cons true (cons false (rep (k + 1) [true, false, true, false] (cons true (cons true (cons false (R)))))), .B⟩ = some ⟨cons true (L), rep (k + 1) [true, false, true, false] (cons true (cons false (cons true (cons true (cons false (R)))))), .B⟩ := by
    simp only [steps_zero, show cons true (cons false (rep (k + 1) [true, false, true, false] (cons true (cons true (cons false (R)))))) = rep (k + 1) [true, false, true, false] (cons true (cons false (cons true (cons true (cons false (R)))))) from
      rep_rotate (k + 1) [true, false] [true, false, true, false] [true, false, true, false] rfl (cons true (cons true (cons false (R))))]
  have c2 : ∀ L R : Tape, steps v 6 ⟨app [] L, app [true, false, true, false] R, .B⟩ = some ⟨app [] (app [false, true, false, false] L), R, .B⟩ := fun _ _ => rfl
  have h2 : steps v ((k + 1) * 6) ⟨cons true (L), rep (k + 1) [true, false, true, false] (cons true (cons false (cons true (cons true (cons false (R)))))), .B⟩ = some ⟨rep (k + 1) [false, true, false, false] (cons true (L)), cons true (cons false (cons true (cons true (cons false (R))))), .B⟩ :=
    cross_r (trans v) c2 (k + 1) (cons true (L)) (cons true (cons false (cons true (cons true (cons false (R))))))
  have h3 : steps v (8 + ex v) ⟨rep (k + 1) [false, true, false, false] (cons true (L)), cons true (cons false (cons true (cons true (cons false (R))))), .B⟩ = some ⟨rep (k + 1) [false, true, false, false] (cons true (L)), cons false (cons true (cons false (cons true (cons false (R))))), .A⟩ := by rcases v with ⟨_ | _, _⟩ <;> rfl
  exact steps_congr (trans v) hn (steps_seq (trans v) h0 (steps_seq (trans v) h1 (steps_seq (trans v) h2 (h3))))

theorem turn_raw (k : Nat) (L : Tape) :
    steps v (10 * k + 14) ⟨L, cons false (cons true (cons false (rep (k) [true, false, true, false] (cons true (blank))))), .A⟩ = some ⟨L, cons true (cons false (cons true (cons false (cons true (rep (k) [false, true, false, true] (cons false (cons true (blank)))))))), .E⟩ := by
  have hn : 1 + (0 + ((k) * 6 + (9 + (0 + ((k) * 4 + (4)))))) = 10 * k + 14 := by omega
  have h0 : steps v 1 ⟨L, cons false (cons true (cons false (rep (k) [true, false, true, false] (cons true (blank))))), .A⟩ = some ⟨cons true (L), cons true (cons false (rep (k) [true, false, true, false] (cons true (blank)))), .B⟩ := rfl
  have h1 : steps v 0 ⟨cons true (L), cons true (cons false (rep (k) [true, false, true, false] (cons true (blank)))), .B⟩ = some ⟨cons true (L), rep (k) [true, false, true, false] (cons true (cons false (cons true (blank)))), .B⟩ := by
    simp only [steps_zero, show cons true (cons false (rep (k) [true, false, true, false] (cons true (blank)))) = rep (k) [true, false, true, false] (cons true (cons false (cons true (blank)))) from
      rep_rotate (k) [true, false] [true, false, true, false] [true, false, true, false] rfl (cons true (blank))]
  have c2 : ∀ L R : Tape, steps v 6 ⟨app [] L, app [true, false, true, false] R, .B⟩ = some ⟨app [] (app [false, true, false, false] L), R, .B⟩ := fun _ _ => rfl
  have h2 : steps v ((k) * 6) ⟨cons true (L), rep (k) [true, false, true, false] (cons true (cons false (cons true (blank)))), .B⟩ = some ⟨rep (k) [false, true, false, false] (cons true (L)), cons true (cons false (cons true (blank))), .B⟩ :=
    cross_r (trans v) c2 (k) (cons true (L)) (cons true (cons false (cons true (blank))))
  have h3 : steps v 9 ⟨rep (k) [false, true, false, false] (cons true (L)), cons true (cons false (cons true (blank))), .B⟩ = some ⟨cons true (cons false (cons false (rep (k) [false, true, false, false] (cons true (L))))), cons false (cons false (cons true (blank))), .E⟩ := rfl
  have h4 : steps v 0 ⟨cons true (cons false (cons false (rep (k) [false, true, false, false] (cons true (L))))), cons false (cons false (cons true (blank))), .E⟩ = some ⟨rep (k) [true, false, false, false] (cons true (cons false (cons false (cons true (L))))), cons false (cons false (cons true (blank))), .E⟩ := by
    simp only [steps_zero, show cons true (cons false (cons false (rep (k) [false, true, false, false] (cons true (L))))) = rep (k) [true, false, false, false] (cons true (cons false (cons false (cons true (L))))) from
      rep_rotate (k) [true, false, false] [false, true, false, false] [true, false, false, false] rfl (cons true (L))]
  have c5 : ∀ L R : Tape, steps v 4 ⟨app [true, false, false, false] L, app [false] R, .E⟩ = some ⟨L, app [false] (app [false, true, false, true] R), .E⟩ := fun _ _ => rfl
  have h5 : steps v ((k) * 4) ⟨rep (k) [true, false, false, false] (cons true (cons false (cons false (cons true (L))))), cons false (cons false (cons true (blank))), .E⟩ = some ⟨cons true (cons false (cons false (cons true (L)))), cons false (rep (k) [false, true, false, true] (cons false (cons true (blank)))), .E⟩ :=
    cross_l (trans v) c5 (k) (cons true (cons false (cons false (cons true (L))))) (cons false (cons true (blank)))
  have h6 : steps v 4 ⟨cons true (cons false (cons false (cons true (L)))), cons false (rep (k) [false, true, false, true] (cons false (cons true (blank)))), .E⟩ = some ⟨L, cons true (cons false (cons true (cons false (cons true (rep (k) [false, true, false, true] (cons false (cons true (blank)))))))), .E⟩ := rfl
  exact steps_congr (trans v) hn (steps_seq (trans v) h0 (steps_seq (trans v) h1 (steps_seq (trans v) h2 (steps_seq (trans v) h3 (steps_seq (trans v) h4 (steps_seq (trans v) h5 (h6)))))))

theorem tail1_raw (q x : Nat) (L R : Tape) :
    steps v (9 + 2 * ex v) ⟨cons false (cons true (rep (q + 1) [false, false, false, true] (cons false (cons false (cons true (L)))))), cons true (cons false (rep (x + 1) [true, false] (cons true (R)))), .E⟩ = some ⟨cons true (rep (q) [false, false, false, true] (cons false (cons false (cons true (L))))), cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (x + 1) [true, false] (cons true (R))))))))), .A⟩ := by
  have hn : 9 + 2 * ex v = 9 + 2 * ex v := by omega
  have h0 : steps v (9 + 2 * ex v) ⟨cons false (cons true (rep (q + 1) [false, false, false, true] (cons false (cons false (cons true (L)))))), cons true (cons false (rep (x + 1) [true, false] (cons true (R)))), .E⟩ = some ⟨cons true (rep (q) [false, false, false, true] (cons false (cons false (cons true (L))))), cons false (cons true (cons false (cons true (cons false (cons true (cons false (rep (x + 1) [true, false] (cons true (R))))))))), .A⟩ := by rcases v with ⟨_ | _, _⟩ <;> rfl
  exact steps_congr (trans v) hn (h0)

theorem tail2_raw (q x : Nat) (L R : Tape) :
    steps v (15 + 2 * ex v) ⟨cons true (rep (q + 1) [false, false, false, true] (cons false (cons false (cons true (L))))), cons true (cons false (rep (x + 1) [true, false] (cons true (R)))), .E⟩ = some ⟨cons true (cons false (cons false (cons true (rep (q) [false, false, false, true] (cons false (cons false (cons true (L)))))))), cons false (cons true (cons false (cons true (cons false (rep (x) [true, false] (cons true (R))))))), .A⟩ := by
  have hn : 15 + 2 * ex v = 15 + 2 * ex v := by omega
  have h0 : steps v (15 + 2 * ex v) ⟨cons true (rep (q + 1) [false, false, false, true] (cons false (cons false (cons true (L))))), cons true (cons false (rep (x + 1) [true, false] (cons true (R)))), .E⟩ = some ⟨cons true (cons false (cons false (cons true (rep (q) [false, false, false, true] (cons false (cons false (cons true (L)))))))), cons false (cons true (cons false (cons true (cons false (rep (x) [true, false] (cons true (R))))))), .A⟩ := by rcases v with ⟨_ | _, _⟩ <;> rfl
  exact steps_congr (trans v) hn (h0)

theorem tail3_raw (q x : Nat) (L R : Tape) :
    steps v (15 + 2 * ex v) ⟨cons true (cons false (cons false (cons true (rep (q) [false, false, false, true] (cons false (cons false (cons true (L)))))))), cons true (cons false (rep (x + 1) [true, false] (cons true (R)))), .E⟩ = some ⟨cons true (cons false (cons true (rep (q) [false, false, false, true] (cons false (cons false (cons true (L))))))), cons false (cons true (cons false (cons true (cons false (rep (x) [true, false] (cons true (R))))))), .A⟩ := by
  have hn : 15 + 2 * ex v = 15 + 2 * ex v := by omega
  have h0 : steps v (15 + 2 * ex v) ⟨cons true (cons false (cons false (cons true (rep (q) [false, false, false, true] (cons false (cons false (cons true (L)))))))), cons true (cons false (rep (x + 1) [true, false] (cons true (R)))), .E⟩ = some ⟨cons true (cons false (cons true (rep (q) [false, false, false, true] (cons false (cons false (cons true (L))))))), cons false (cons true (cons false (cons true (cons false (rep (x) [true, false] (cons true (R))))))), .A⟩ := by rcases v with ⟨_ | _, _⟩ <;> rfl
  exact steps_congr (trans v) hn (h0)

theorem tail4_raw (q x : Nat) (L R : Tape) :
    steps v (15 + 2 * ex v) ⟨cons true (cons false (cons true (rep (q) [false, false, false, true] (cons false (cons false (cons true (L))))))), cons true (cons false (rep (x + 1) [true, false] (cons true (R)))), .E⟩ = some ⟨cons true (cons true (rep (q) [false, false, false, true] (cons false (cons false (cons true (L)))))), cons false (cons true (cons false (cons true (cons false (rep (x) [true, false] (cons true (R))))))), .A⟩ := by
  have hn : 15 + 2 * ex v = 15 + 2 * ex v := by omega
  have h0 : steps v (15 + 2 * ex v) ⟨cons true (cons false (cons true (rep (q) [false, false, false, true] (cons false (cons false (cons true (L))))))), cons true (cons false (rep (x + 1) [true, false] (cons true (R)))), .E⟩ = some ⟨cons true (cons true (rep (q) [false, false, false, true] (cons false (cons false (cons true (L)))))), cons false (cons true (cons false (cons true (cons false (rep (x) [true, false] (cons true (R))))))), .A⟩ := by rcases v with ⟨_ | _, _⟩ <;> rfl
  exact steps_congr (trans v) hn (h0)

theorem pop_raw (q : Nat) (L X : Tape) :
    steps v (4 * q + 9 + ex v) ⟨cons true (cons true (rep (q) [false, false, false, true] (cons false (cons false (cons true (L)))))), cons true (cons false (X)), .E⟩ = some ⟨L, cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (q) [false, true, false, true] (X)))))))), .E⟩ := by
  have hn : 3 + ex v + (0 + ((q) * 4 + (6))) = 4 * q + 9 + ex v := by omega
  have h0 : steps v (3 + ex v) ⟨cons true (cons true (rep (q) [false, false, false, true] (cons false (cons false (cons true (L)))))), cons true (cons false (X)), .E⟩ = some ⟨cons false (cons false (cons true (rep (q) [false, false, false, true] (cons false (cons false (cons true (L))))))), cons false (X), .C⟩ := by rcases v with ⟨_ | _, _⟩ <;> rfl
  have h1 : steps v 0 ⟨cons false (cons false (cons true (rep (q) [false, false, false, true] (cons false (cons false (cons true (L))))))), cons false (X), .C⟩ = some ⟨rep (q) [false, false, true, false] (cons false (cons false (cons true (cons false (cons false (cons true (L))))))), cons false (X), .C⟩ := by
    simp only [steps_zero, show cons false (cons false (cons true (rep (q) [false, false, false, true] (cons false (cons false (cons true (L))))))) = rep (q) [false, false, true, false] (cons false (cons false (cons true (cons false (cons false (cons true (L))))))) from
      rep_rotate (q) [false, false, true] [false, false, false, true] [false, false, true, false] rfl (cons false (cons false (cons true (L))))]
  have c2 : ∀ L R : Tape, steps v 4 ⟨app [false, false, true, false] L, app [false] R, .C⟩ = some ⟨L, app [false] (app [false, true, false, true] R), .C⟩ := fun _ _ => rfl
  have h2 : steps v ((q) * 4) ⟨rep (q) [false, false, true, false] (cons false (cons false (cons true (cons false (cons false (cons true (L))))))), cons false (X), .C⟩ = some ⟨cons false (cons false (cons true (cons false (cons false (cons true (L)))))), cons false (rep (q) [false, true, false, true] (X)), .C⟩ :=
    cross_l (trans v) c2 (q) (cons false (cons false (cons true (cons false (cons false (cons true (L))))))) (X)
  have h3 : steps v 6 ⟨cons false (cons false (cons true (cons false (cons false (cons true (L)))))), cons false (rep (q) [false, true, false, true] (X)), .C⟩ = some ⟨L, cons true (cons false (cons true (cons false (cons true (cons false (cons true (rep (q) [false, true, false, true] (X)))))))), .E⟩ := rfl
  exact steps_congr (trans v) hn (steps_seq (trans v) h0 (steps_seq (trans v) h1 (steps_seq (trans v) h2 (h3))))

/-! ## Tape identities -/

theorem rep_double (n : Nat) (w : List Bool) (s : Tape) : rep (2 * n) w s = rep n (w ++ w) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, rep_succ, rep_succ, ih, app_app, rep_succ]

/-- `(10)^(2k+1) 1 s = 1 (0101)^k 0 1 s`. -/
theorem alt_odd (k : Nat) (s : Tape) :
    rep (2 * k + 1) [true, false] (cons true s) =
      cons true (rep k [false, true, false, true] (cons false (cons true s))) := by
  rw [rep_add, rep_double]
  show rep k [true, false, true, false] (app [true] (app [false, true] s)) = _
  rw [← rep_rotate k [true] [false, true, false, true] [true, false, true, false] rfl]
  rfl

/-- `(0101)^k 0 1 s = 0 1 (0101)^k s`. -/
theorem rot01 (k : Nat) (s : Tape) :
    rep k [false, true, false, true] (cons false (cons true s)) =
      cons false (cons true (rep k [false, true, false, true] s)) :=
  (rep_rotate k [false, true] [false, true, false, true] [false, true, false, true] rfl s).symm

/-! ## Block lists

The right part of the tape holds plain blocks `(10)^b`, each followed by a single 1, then blank tape. The left part
holds *spread* blocks `1 0 0 (1000)^q T_p`, where the tail `T_p` is the phase: T_1 = 10, T_2 = 1, T_3 = 1001,
T_4 = 101, T_5 = 11 (written here nearest cell first). -/

/-- Plain blocks `(10)^b0 1 (10)^b1 1 ... 0^inf`. -/
def enc : List Nat → Tape
  | [] => blank
  | b :: P => rep b [true, false] (cons true (enc P))

/-- The tail of phase p, nearest cell first. -/
def trev : Nat → List Bool
  | 1 => [false, true]
  | 2 => [true]
  | 3 => [true, false, false, true]
  | 4 => [true, false, true]
  | _ => [true, true]

/-- A spread block `1 0 0 (1000)^q T_p` in front of the left context `L`. -/
def ctxL (q p : Nat) (L : Tape) : Tape :=
  app (trev p) (rep q [false, false, false, true] (app [false, false, true] L))

/-! ## The seven rules, in block-list form -/

/-- PUSH: the head crosses the first plain block `(10)^(2k+3)` and leaves it spread, `(1000)^k`, phase 1; the next
block gains one. -/
theorem push (k c : Nat) (L R : Tape) :
    steps v (6 * k + 15 + ex v) ⟨L, cons false (rep (2 * k + 3) [true, false] (cons true (rep (c + 1) [true, false] R))), .A⟩ =
      some ⟨ctxL k 1 L, cons false (rep (c + 2) [true, false] R), .A⟩ := by
  have e1 : rep (2 * k + 3) [true, false] (cons true (rep (c + 1) [true, false] R)) =
      cons true (cons false (rep (k + 1) [true, false, true, false] (cons true (cons true (cons false (rep c [true, false] R)))))) := by
    rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega, rep_succ, rep_double]; rfl
  have e2 : ctxL k 1 L = rep (k + 1) [false, true, false, false] (cons true L) := by
    show app [false, true] (rep k [false, false, false, true] (app [false, false, true] L)) = _
    rw [rep_rotate k [false, true] [false, false, false, true] [false, true, false, false] rfl]
    exact rep_app_comm k [false, true, false, false] (cons true L)
  rw [e1, e2]
  exact push_raw k L (rep c [true, false] R)

/-- TURN: the last block `(10)^(2k+1)` is crossed, the head turns on blank tape and comes back; it is one longer. -/
theorem turn (k : Nat) (L : Tape) :
    steps v (10 * k + 14) ⟨L, cons false (enc [2 * k + 1]), .A⟩ =
      some ⟨L, cons true (cons false (enc [2 * k + 2])), .E⟩ := by
  have e1 : enc [2 * k + 1] = cons true (cons false (rep k [true, false, true, false] (cons true blank))) := by
    show rep (2 * k + 1) [true, false] (cons true blank) = _
    rw [rep_succ, rep_double]; rfl
  have e2 : enc [2 * k + 2] =
      cons true (cons false (cons true (rep k [false, true, false, true] (cons false (cons true blank))))) := by
    show rep (2 * k + 1 + 1) [true, false] (cons true blank) = _
    rw [rep_succ, alt_odd]; rfl
  rw [e1, e2]
  exact turn_raw k L

/-- TAIL 1: back at a spread block of phase 1, one more `1000` is used, the phase becomes 2, the first block gains 3. -/
theorem tail1 (q x : Nat) (L R : Tape) :
    steps v (9 + 2 * ex v) ⟨ctxL (q + 1) 1 L, cons true (cons false (rep (x + 1) [true, false] (cons true R))), .E⟩ =
      some ⟨ctxL q 2 L, cons false (rep (x + 4) [true, false] (cons true R)), .A⟩ :=
  tail1_raw q x L R

/-- TAIL 2: phase 2 to 3, one `1000` used, the first block gains 1. -/
theorem tail2 (q x : Nat) (L R : Tape) :
    steps v (15 + 2 * ex v) ⟨ctxL (q + 1) 2 L, cons true (cons false (rep (x + 1) [true, false] (cons true R))), .E⟩ =
      some ⟨ctxL q 3 L, cons false (rep (x + 2) [true, false] (cons true R)), .A⟩ :=
  tail2_raw q x L R

/-- TAIL 3: phase 3 to 4, the first block gains 1. -/
theorem tail3 (q x : Nat) (L R : Tape) :
    steps v (15 + 2 * ex v) ⟨ctxL q 3 L, cons true (cons false (rep (x + 1) [true, false] (cons true R))), .E⟩ =
      some ⟨ctxL q 4 L, cons false (rep (x + 2) [true, false] (cons true R)), .A⟩ :=
  tail3_raw q x L R

/-- TAIL 4: phase 4 to 5, the first block gains 1. -/
theorem tail4 (q x : Nat) (L R : Tape) :
    steps v (15 + 2 * ex v) ⟨ctxL q 4 L, cons true (cons false (rep (x + 1) [true, false] (cons true R))), .E⟩ =
      some ⟨ctxL q 5 L, cons false (rep (x + 2) [true, false] (cons true R)), .A⟩ :=
  tail4_raw q x L R

/-- POP: at a spread block of phase 5 the head keeps going left; the block becomes plain again, `(10)^(2q+2)`. -/
theorem pop (q : Nat) (L X : Tape) :
    steps v (4 * q + 9 + ex v) ⟨ctxL q 5 L, cons true (cons false X), .E⟩ =
      some ⟨L, cons true (cons false (rep (2 * q + 2) [true, false] (cons true X))), .E⟩ := by
  rw [rep_succ, alt_odd, rot01]
  exact pop_raw q L X

/-! ## The round on a list of blocks, for every depth

`go n l` is what one visit of the head to the plain blocks `l` (the head arriving in A on the 0 left of them, and
leaving in E on the same cell) does to them: the first block is spread (PUSH), the rest of the list gets five rounds
with the spread block as its left context in phases 1..5 (the four TAILs in between), and the spread block becomes
plain again (POP).  For a single block it is TURN.  `n` is fuel (the depth). -/

/-- Add `d` to the first block. -/
def bump (d : Nat) : List Nat → List Nat
  | [] => []
  | x :: X => (x + d) :: X

/-- The blocks after one visit. -/
def go : Nat → List Nat → List Nat
  | _, [] => []
  | _, [b] => [b + 1]
  | 0, b :: c :: bs => b :: c :: bs
  | n + 1, b :: c :: bs =>
    (b - 5) :: go n (bump 1 (go n (bump 1 (go n (bump 1 (go n (bump 3 (go n ((c + 1) :: bs)))))))))

/-- Its step count: exact without the detour, and a lower bound with it. -/
def goT : Nat → List Nat → Nat
  | _, [] => 0
  | _, [b] => 5 * b + 9
  | 0, _ :: _ :: _ => 0
  | n + 1, b :: c :: bs =>
    let l0 := (c + 1) :: bs
    let l1 := bump 3 (go n l0)
    let l2 := bump 1 (go n l1)
    let l3 := bump 1 (go n l2)
    let l4 := bump 1 (go n l3)
    (3 * b + 6) + goT n l0 + 9 + goT n l1 + 15 + goT n l2 + 15 + goT n l3 + 15 + goT n l4 + (2 * b - 5)

/-- The visit is clean: every block the head spreads is odd and at least 7 (so that its five rounds fit), every
block it turns on is odd, and every second block is nonempty. -/
def clean : Nat → List Nat → Prop
  | _, [] => False
  | _, [b] => b % 2 = 1
  | 0, _ :: _ :: _ => False
  | n + 1, b :: c :: bs =>
    let l0 := (c + 1) :: bs
    let l1 := bump 3 (go n l0)
    let l2 := bump 1 (go n l1)
    let l3 := bump 1 (go n l2)
    let l4 := bump 1 (go n l3)
    b % 2 = 1 ∧ 7 ≤ b ∧ 1 ≤ c ∧ clean n l0 ∧ clean n l1 ∧ clean n l2 ∧ clean n l3 ∧ clean n l4

instance : ∀ n l, Decidable (clean n l) := by
  intro n
  induction n with
  | zero => intro l; match l with
    | [] => exact isFalse id
    | [b] => exact inferInstanceAs (Decidable (b % 2 = 1))
    | _ :: _ :: _ => exact isFalse id
  | succ n ih => intro l; match l with
    | [] => exact isFalse id
    | [b] => exact inferInstanceAs (Decidable (b % 2 = 1))
    | b :: c :: bs => unfold clean; exact inferInstance

theorem go_pos : ∀ n l, clean n l → ∃ x X, go n l = (x + 1) :: X := by
  intro n l h
  match n, l, h with
  | 0, [b], _ => exact ⟨b, [], rfl⟩
  | n + 1, [b], _ => exact ⟨b, [], rfl⟩
  | n + 1, b :: c :: bs, h =>
    obtain ⟨_, h7, _⟩ := h
    exact ⟨b - 6, _, by simp only [go]; congr 1; omega⟩

/-- **The round rule for every depth.**  A clean visit to the plain blocks `l` turns them into `go n l` in
`goT n l` steps (or more, with the detour), whatever the tape on the left. -/
theorem go_spec : ∀ n l, clean n l → ∀ L : Tape,
    ReachGe (trans v) ⟨L, cons false (enc l), .A⟩ ⟨L, cons true (cons false (enc (go n l))), .E⟩ (goT n l) := by
  intro n
  induction n with
  | zero =>
    intro l h L
    match l, h with
    | [b], h =>
      have hb : b % 2 = 1 := h
      obtain ⟨k, rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
      have := turn (v := v) k L
      simp only [goT, go]
      rw [show 5 * (2 * k + 1) + 9 = 10 * k + 14 by omega]
      exact .of_steps _ this
  | succ n ih =>
    intro l h L
    match l, h with
    | [b], h =>
      have hb : b % 2 = 1 := h
      obtain ⟨k, rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
      have := turn (v := v) k L
      simp only [goT, go]
      rw [show 5 * (2 * k + 1) + 9 = 10 * k + 14 by omega]
      exact .of_steps _ this
    | b :: c :: bs, h =>
      have h' := h
      obtain ⟨hb, h7, hc, c0, c1, c2, c3, c4⟩ := h'
      obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j + 7 := ⟨(b - 7) / 2, by omega⟩
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      -- the five inner lists
      generalize hl0 : (c' + 1 + 1) :: bs = l0 at c0 c1 c2 c3 c4
      obtain ⟨x0, X0, e0⟩ := go_pos n l0 c0
      generalize hl1 : bump 3 (go n l0) = l1 at c1 c2 c3 c4
      obtain ⟨x1, X1, e1⟩ := go_pos n l1 c1
      generalize hl2 : bump 1 (go n l1) = l2 at c2 c3 c4
      obtain ⟨x2, X2, e2⟩ := go_pos n l2 c2
      generalize hl3 : bump 1 (go n l2) = l3 at c3 c4
      obtain ⟨x3, X3, e3⟩ := go_pos n l3 c3
      generalize hl4 : bump 1 (go n l3) = l4 at c4
      -- the pieces
      have s0 := ReachGe.of_steps _ (push (v := v) (j + 2) c' L (cons true (enc bs)))
      have r0 := ih l0 c0 (ctxL (j + 2) 1 L)
      rw [e0] at r0
      have t1 := ReachGe.of_steps _ (tail1 (v := v) (j + 1) x0 L (enc X0))
      have r1 := ih l1 c1 (ctxL (j + 1) 2 L)
      rw [e1] at r1
      have t2 := ReachGe.of_steps _ (tail2 (v := v) j x1 L (enc X1))
      have r2 := ih l2 c2 (ctxL j 3 L)
      rw [e2] at r2
      have t3 := ReachGe.of_steps _ (tail3 (v := v) j x2 L (enc X2))
      have r3 := ih l3 c3 (ctxL j 4 L)
      rw [e3] at r3
      have t4 := ReachGe.of_steps _ (tail4 (v := v) j x3 L (enc X3))
      have r4 := ih l4 c4 (ctxL j 5 L)
      have p5 := ReachGe.of_steps _ (pop (v := v) j L (enc (go n l4)))
      -- the lists the tails produce
      have f1 : cons false (rep (x0 + 4) [true, false] (cons true (enc X0))) = cons false (enc l1) := by
        rw [← hl1, e0]; rfl
      have f2 : cons false (rep (x1 + 2) [true, false] (cons true (enc X1))) = cons false (enc l2) := by
        rw [← hl2, e1]; rfl
      have f3 : cons false (rep (x2 + 2) [true, false] (cons true (enc X2))) = cons false (enc l3) := by
        rw [← hl3, e2]; rfl
      have f4 : cons false (rep (x3 + 2) [true, false] (cons true (enc X3))) = cons false (enc l4) := by
        rw [← hl4, e3]; rfl
      rw [f1] at t1
      rw [f2] at t2
      rw [f3] at t3
      rw [f4] at t4
      have g0 : cons false (rep (c' + 2) [true, false] (cons true (enc bs))) = cons false (enc l0) := by
        rw [← hl0]; rfl
      rw [g0] at s0
      have hs : rep (2 * (j + 2) + 3) [true, false] (cons true (rep (c' + 1) [true, false] (cons true (enc bs)))) =
          enc ((2 * j + 7) :: (c' + 1) :: bs) := by
        show _ = rep (2 * j + 7) [true, false] (cons true (rep (c' + 1) [true, false] (cons true (enc bs))))
        rw [show 2 * (j + 2) + 3 = 2 * j + 7 by omega]
      rw [hs] at s0
      have hgo : go (n + 1) ((2 * j + 7) :: (c' + 1) :: bs) = (2 * j + 2) :: go n l4 := by
        simp only [go]
        rw [hl0, hl1, hl2, hl3, hl4]
        congr 1
      have hT : goT (n + 1) ((2 * j + 7) :: (c' + 1) :: bs) =
          (6 * (j + 2) + 15) + (goT n l0 + (9 + (goT n l1 + (15 + (goT n l2 + (15 + (goT n l3 + (15 + (goT n l4 + (4 * j + 9)))))))))) := by
        simp only [goT]
        rw [hl0, hl1, hl2, hl3, hl4]
        omega
      rw [hgo, hT]
      have := s0.trans _ (r0.trans _ (t1.trans _ (r1.trans _ (t2.trans _ (r2.trans _ (t3.trans _ (r3.trans _
        (t4.trans _ (r4.trans _ p5)))))))))
      exact this.mono _ (by omega)


/-! ## The closed form -/

/-- The change of the blocks after the first, the i-th of them (from 0) scaled by 5^i: every block but the last
loses 18·5^i, the last gains 12·5^i. -/
def tailEff : Nat → List Nat → List Nat
  | _, [] => []
  | i, [x] => [x + 12 * 5 ^ i]
  | i, x :: y :: r => (x - 18 * 5 ^ i) :: tailEff (i + 1) (y :: r)

/-- The blocks after a clean visit: the first loses 5 (gains 1 if it is alone), the others as `tailEff 0`. -/
def cfl : List Nat → List Nat
  | [] => []
  | [b] => [b + 1]
  | b :: c :: r => (b - 5) :: tailEff 0 (c :: r)

/-- Blocks after the first: even, and every block but the last at least 2 + k·18·5^i (the last at least 2). -/
def bigT (k : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | _, [x] => x % 2 = 0 ∧ 2 ≤ x
  | i, x :: y :: r => x % 2 = 0 ∧ 2 + k * (18 * 5 ^ i) ≤ x ∧ bigT k (i + 1) (y :: r)

/-- A list the closed form applies to. -/
def big : List Nat → Prop
  | [] => False
  | [b] => b % 2 = 1
  | b :: c :: r => b % 2 = 1 ∧ 7 ≤ b ∧ bigT 1 0 (c :: r)

theorem bigT_five (i : Nat) : ∀ r, bigT 5 i r ↔ bigT 1 (i + 1) r := by
  intro r
  induction r generalizing i with
  | nil => simp [bigT]
  | cons x r ih =>
    cases r with
    | nil => simp [bigT]
    | cons y r =>
      simp only [bigT]
      rw [ih (i + 1)]
      rw [Nat.pow_succ]
      generalize 5 ^ i = a
      constructor <;> intro h <;> refine ⟨h.1, ?_, h.2.2⟩ <;> omega

theorem bigT_mono (k i : Nat) : ∀ r, bigT (k + 1) i r → bigT k i r := by
  intro r
  induction r generalizing i with
  | nil => simp [bigT]
  | cons x r ih =>
    cases r with
    | nil => simp [bigT]
    | cons y r =>
      simp only [bigT]
      intro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, ih (i + 1) h3⟩
      generalize 18 * 5 ^ i = a at h2
      rw [Nat.succ_mul] at h2
      omega

theorem tailEff_big (k i : Nat) : ∀ r, bigT (k + 1) i r → bigT k i (tailEff i r) := by
  intro r
  induction r generalizing i with
  | nil => simp [bigT, tailEff]
  | cons x r ih =>
    cases r with
    | nil =>
      simp only [bigT, tailEff]
      intro ⟨h1, h2⟩
      have : (12 * 5 ^ i) % 2 = 0 := by rw [Nat.mul_mod]; simp
      omega
    | cons y r =>
      simp only [bigT, tailEff]
      intro ⟨h1, h2, h3⟩
      cases r with
      | nil =>
        refine ⟨?_, ?_, ih (i + 1) h3⟩
        · have : (18 * 5 ^ i) % 2 = 0 := by rw [Nat.mul_mod]; simp
          generalize 18 * 5 ^ i = a at *
          rw [Nat.succ_mul] at h2
          omega
        · generalize 18 * 5 ^ i = a at *
          rw [Nat.succ_mul] at h2
          omega
      | cons z r =>
        refine ⟨?_, ?_, ih (i + 1) h3⟩
        · have : (18 * 5 ^ i) % 2 = 0 := by rw [Nat.mul_mod]; simp
          generalize 18 * 5 ^ i = a at *
          rw [Nat.succ_mul] at h2
          omega
        · generalize 18 * 5 ^ i = a at *
          rw [Nat.succ_mul] at h2
          omega

theorem tailEff_length (i : Nat) : ∀ r, (tailEff i r).length = r.length := by
  intro r
  induction r generalizing i with
  | nil => rfl
  | cons x r ih =>
    cases r with
    | nil => rfl
    | cons y r => simp only [tailEff, List.length_cons, ih (i + 1)]

theorem tailEff_cc (i x : Nat) (s : List Nat) (h : s ≠ []) :
    tailEff i (x :: s) = (x - 18 * 5 ^ i) :: tailEff (i + 1) s := by
  cases s with
  | nil => exact absurd rfl h
  | cons y r => rfl

theorem tailEff_ne (i : Nat) (s : List Nat) (h : s ≠ []) : tailEff i s ≠ [] := by
  intro e
  have := tailEff_length i s
  rw [e] at this
  cases s with
  | nil => exact h rfl
  | cons _ _ => simp at this

theorem tailEff_five (i : Nat) : ∀ r, bigT 5 i r →
    tailEff i (tailEff i (tailEff i (tailEff i (tailEff i r)))) = tailEff (i + 1) r := by
  intro r
  induction r generalizing i with
  | nil => simp [tailEff]
  | cons x r ih =>
    cases r with
    | nil =>
      intro _
      simp only [tailEff, Nat.pow_succ]
      congr 1
      omega
    | cons y r =>
      simp only [bigT]
      intro ⟨_, h2, h3⟩
      have e := ih (i + 1) h3
      have ne : ∀ s : List Nat, s ≠ [] → tailEff (i + 1) s ≠ [] := fun s h => tailEff_ne (i + 1) s h
      have n0 : (y :: r) ≠ [] := by simp
      rw [tailEff_cc i x _ n0, tailEff_cc i _ _ (ne _ n0), tailEff_cc i _ _ (ne _ (ne _ n0)),
        tailEff_cc i _ _ (ne _ (ne _ (ne _ n0))), tailEff_cc i _ _ (ne _ (ne _ (ne _ (ne _ n0)))), e,
        tailEff_cc (i + 1) x _ n0]
      congr 1
      rw [Nat.pow_succ]
      generalize 5 ^ i = a at *
      omega

theorem bigT_tail (k i x : Nat) (t : List Nat) (h : t ≠ []) (hb : bigT k i (x :: t)) : bigT k (i + 1) t := by
  cases t with
  | nil => exact absurd rfl h
  | cons y r => exact hb.2.2

theorem bigT_head (k i x : Nat) (t : List Nat) (h : t ≠ []) (hb : bigT k i (x :: t)) :
    x % 2 = 0 ∧ 2 + k * (18 * 5 ^ i) ≤ x := by
  cases t with
  | nil => exact absurd rfl h
  | cons y r => exact ⟨hb.1, hb.2.1⟩

theorem cfl_cons (x : Nat) (t : List Nat) (h : t ≠ []) : cfl (x :: t) = (x - 5) :: tailEff 0 t := by
  cases t with
  | nil => exact absurd rfl h
  | cons y r => rfl

theorem big_cons (x : Nat) (t : List Nat) (h : t ≠ []) (h1 : x % 2 = 1) (h2 : 7 ≤ x) (h3 : bigT 1 0 t) :
    big (x :: t) := by
  cases t with
  | nil => exact absurd rfl h
  | cons y r => exact ⟨h1, h2, h3⟩

/-- **The closed form of a visit.**  A `big` list of length at most n+1 is clean at depth n, and its visit ends
with the blocks `cfl l`: the first loses 5 (or gains 1 if alone), block i ≥ 2 of k loses 18·5^(i-2), the last gains
12·5^(k-2). -/
theorem go_closed : ∀ n l, l.length ≤ n + 1 → big l → clean n l ∧ go n l = cfl l := by
  intro n
  induction n with
  | zero =>
    intro l hl hb
    match l, hl, hb with
    | [b], _, hb => exact ⟨hb, rfl⟩
    | _ :: _ :: _, hl, _ => simp at hl
  | succ n ih =>
    intro l hl hb
    match l, hl, hb with
    | [b], _, hb => exact ⟨hb, rfl⟩
    | b :: c :: r, hl, hb =>
      obtain ⟨hb1, hb2, hbt⟩ := hb
      have hlen : ((c + 1) :: r).length ≤ n + 1 := by simp at hl ⊢; omega
      cases r with
      | nil =>
        have hc : c % 2 = 0 := hbt.1
        refine ⟨⟨hb1, hb2, by have := hbt.2; omega, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
          simp only [go, bump, clean, cfl, tailEff, Nat.pow_zero] <;> omega
      | cons y r =>
        have nr : (y :: r) ≠ [] := by simp
        have ⟨hc0, hc1⟩ := bigT_head 1 0 c (y :: r) nr hbt
        have t1 : bigT 1 1 (y :: r) := bigT_tail 1 0 c _ nr hbt
        have t5 : bigT 5 0 (y :: r) := (bigT_five 0 _).2 t1
        have t4 : bigT 4 0 (y :: r) := bigT_mono 4 0 _ t5
        have t3 : bigT 3 0 (y :: r) := bigT_mono 3 0 _ t4
        have t2 : bigT 2 0 (y :: r) := bigT_mono 2 0 _ t3
        have t1' : bigT 1 0 (y :: r) := bigT_mono 1 0 _ t2
        have u1 : bigT 1 0 (tailEff 0 (y :: r)) := tailEff_big 1 0 _ t2
        have u2 : bigT 1 0 (tailEff 0 (tailEff 0 (y :: r))) :=
          tailEff_big 1 0 _ (tailEff_big 2 0 _ t3)
        have u3 : bigT 1 0 (tailEff 0 (tailEff 0 (tailEff 0 (y :: r)))) :=
          tailEff_big 1 0 _ (tailEff_big 2 0 _ (tailEff_big 3 0 _ t4))
        have u4 : bigT 1 0 (tailEff 0 (tailEff 0 (tailEff 0 (tailEff 0 (y :: r))))) :=
          tailEff_big 1 0 _ (tailEff_big 2 0 _ (tailEff_big 3 0 _ (tailEff_big 4 0 _ t5)))
        have n1 := tailEff_ne 0 _ nr
        have n2 := tailEff_ne 0 _ n1
        have n3 := tailEff_ne 0 _ n2
        have n4 := tailEff_ne 0 _ n3
        have L : ∀ x (t : List Nat), t.length = r.length + 1 → ((x :: t).length ≤ n + 1) := by
          intro x t ht; simp at hl ⊢; omega
        have len1 := tailEff_length 0 (y :: r)
        have len2 := tailEff_length 0 (tailEff 0 (y :: r))
        have len3 := tailEff_length 0 (tailEff 0 (tailEff 0 (y :: r)))
        have len4 := tailEff_length 0 (tailEff 0 (tailEff 0 (tailEff 0 (y :: r))))
        simp only [List.length_cons] at len1 len2 len3 len4
        have p : 20 ≤ c := by simp at hc1; omega
        obtain ⟨c0, g0⟩ := ih _ hlen (big_cons _ _ nr (by omega) (by omega) t1')
        rw [cfl_cons _ _ nr] at g0
        have e1 : bump 3 (go n ((c + 1) :: y :: r)) = (c - 1) :: tailEff 0 (y :: r) := by
          rw [g0]; simp only [bump]; congr 1; omega
        obtain ⟨c1, g1⟩ := ih _ (L _ _ (by omega)) (big_cons (c - 1) _ n1 (by omega) (by omega) u1)
        rw [cfl_cons _ _ n1] at g1
        have e2 : bump 1 (go n ((c - 1) :: tailEff 0 (y :: r))) = (c - 5) :: tailEff 0 (tailEff 0 (y :: r)) := by
          rw [g1]; simp only [bump]; congr 1; omega
        obtain ⟨c2, g2⟩ := ih _ (L _ _ (by omega)) (big_cons (c - 5) _ n2 (by omega) (by omega) u2)
        rw [cfl_cons _ _ n2] at g2
        have e3 : bump 1 (go n ((c - 5) :: tailEff 0 (tailEff 0 (y :: r)))) =
            (c - 9) :: tailEff 0 (tailEff 0 (tailEff 0 (y :: r))) := by
          rw [g2]; simp only [bump]; congr 1; omega
        obtain ⟨c3, g3⟩ := ih _ (L _ _ (by omega)) (big_cons (c - 9) _ n3 (by omega) (by omega) u3)
        rw [cfl_cons _ _ n3] at g3
        have e4 : bump 1 (go n ((c - 9) :: tailEff 0 (tailEff 0 (tailEff 0 (y :: r))))) =
            (c - 13) :: tailEff 0 (tailEff 0 (tailEff 0 (tailEff 0 (y :: r)))) := by
          rw [g3]; simp only [bump]; congr 1; omega
        obtain ⟨c4, g4⟩ := ih _ (L _ _ (by omega)) (big_cons (c - 13) _ n4 (by omega) (by omega) u4)
        rw [cfl_cons _ _ n4, tailEff_five 0 _ t5] at g4
        refine ⟨⟨hb1, hb2, by omega, c0, ?_, ?_, ?_, ?_⟩, ?_⟩
        · show clean n (bump 3 (go n ((c + 1) :: y :: r))); rw [e1]; exact c1
        · show clean n (bump 1 (go n (bump 3 (go n ((c + 1) :: y :: r))))); rw [e1, e2]; exact c2
        · show clean n (bump 1 (go n (bump 1 (go n (bump 3 (go n ((c + 1) :: y :: r))))))); rw [e1, e2, e3]; exact c3
        · show clean n (bump 1 (go n (bump 1 (go n (bump 1 (go n (bump 3 (go n ((c + 1) :: y :: r)))))))))
          rw [e1, e2, e3, e4]; exact c4
        · show (b - 5) :: go n (bump 1 (go n (bump 1 (go n (bump 1 (go n (bump 3 (go n ((c + 1) :: y :: r))))))))) =
            cfl (b :: c :: y :: r)
          rw [e1, e2, e3, e4, g4, cfl_cons _ _ (by simp), tailEff_cc 0 c _ nr]
          congr 2

/-- The closed form on the tape: a `big` list of k blocks is visited in `goT k l` steps or more and leaves `cfl l`. -/
theorem visit_closed (l : List Nat) (h : big l) (L : Tape) :
    ReachGe (trans v) ⟨L, cons false (enc l), .A⟩ ⟨L, cons true (cons false (enc (cfl l))), .E⟩ (goT l.length l) := by
  obtain ⟨hc, hg⟩ := go_closed l.length l (Nat.le_succ _) h
  rw [← hg]
  exact go_spec _ l hc L
/-! ## A lower bound for the steps of a visit -/

def lastD : List Nat → Nat
  | [] => 0
  | [b] => b
  | _ :: c :: r => lastD (c :: r)

theorem bump_length (d : Nat) (l : List Nat) : (bump d l).length = l.length := by
  cases l <;> rfl

theorem lastD_bump (d : Nat) (l : List Nat) : lastD l ≤ lastD (bump d l) := by
  match l with
  | [] => exact Nat.le_refl _
  | [b] => show b ≤ b + d; omega
  | _ :: c :: r => exact Nat.le_refl _

theorem go_length : ∀ n l, (go n l).length = l.length := by
  intro n
  induction n with
  | zero => intro l; match l with
    | [] => rfl
    | [b] => rfl
    | _ :: _ :: _ => rfl
  | succ n ih => intro l; match l with
    | [] => rfl
    | [b] => rfl
    | b :: c :: bs =>
      simp only [go, List.length_cons, ih, bump_length]

theorem lastD_cons (x : Nat) (X : List Nat) (h : X ≠ []) : lastD (x :: X) = lastD X := by
  match X, h with
  | c :: r, _ => rfl

theorem go_last : ∀ n l, lastD l ≤ lastD (go n l) := by
  intro n
  induction n with
  | zero => intro l; match l with
    | [] => exact Nat.le_refl _
    | [b] => show b ≤ b + 1; omega
    | _ :: _ :: _ => exact Nat.le_refl _
  | succ n ih => intro l; match l with
    | [] => exact Nat.le_refl _
    | [b] => show b ≤ b + 1; omega
    | b :: c :: bs =>
      simp only [go]
      have hne : go n (bump 1 (go n (bump 1 (go n (bump 1 (go n (bump 3 (go n ((c + 1) :: bs))))))))) ≠ [] := by
        intro h
        have := congrArg List.length h
        simp [go_length, bump_length] at this
      rw [lastD_cons _ _ hne]
      have a0 : lastD (b :: c :: bs) ≤ lastD ((c + 1) :: bs) := by
        show lastD (c :: bs) ≤ lastD ((c + 1) :: bs)
        cases bs with
        | nil => show c ≤ c + 1; omega
        | cons _ _ => exact Nat.le_refl _
      have := ih ((c + 1) :: bs)
      have := lastD_bump 3 (go n ((c + 1) :: bs))
      have := ih (bump 3 (go n ((c + 1) :: bs)))
      have := lastD_bump 1 (go n (bump 3 (go n ((c + 1) :: bs))))
      have := ih (bump 1 (go n (bump 3 (go n ((c + 1) :: bs)))))
      have := lastD_bump 1 (go n (bump 1 (go n (bump 3 (go n ((c + 1) :: bs))))))
      have := ih (bump 1 (go n (bump 1 (go n (bump 3 (go n ((c + 1) :: bs)))))))
      have := lastD_bump 1 (go n (bump 1 (go n (bump 1 (go n (bump 3 (go n ((c + 1) :: bs))))))))
      have := ih (bump 1 (go n (bump 1 (go n (bump 1 (go n (bump 3 (go n ((c + 1) :: bs)))))))))
      omega

/-- The lower bound: `5^(k-1)·(5·b_k + 9)` for k blocks, the last `b_k`. -/
def lbV (l : List Nat) : Nat := 5 ^ (l.length - 1) * (5 * lastD l + 9)

theorem goT_ge : ∀ n l, l ≠ [] → l.length ≤ n + 1 → lbV l ≤ goT n l := by
  intro n
  induction n with
  | zero => intro l hne hl; match l with
    | [b] => simp [lbV, lastD, goT]
    | _ :: _ :: _ => simp at hl
  | succ n ih => intro l hne hl; match l with
    | [b] => simp [lbV, lastD, goT]
    | b :: c :: bs =>
      simp only [lbV] at ih ⊢
      simp only [goT]
      have hlen : ∀ t : List Nat, t.length = bs.length + 1 → t ≠ [] ∧ t.length ≤ n + 1 := by
        intro t ht
        refine ⟨?_, ?_⟩
        · intro h; rw [h] at ht; simp at ht
        · simp at hl; omega
      have L0 : ((c + 1) :: bs).length = bs.length + 1 := rfl
      have L1 : (bump 3 (go n ((c + 1) :: bs))).length = bs.length + 1 := by simp [bump_length, go_length]
      have L2 : (bump 1 (go n (bump 3 (go n ((c + 1) :: bs))))).length = bs.length + 1 := by
        simp [bump_length, go_length]
      have L3 : (bump 1 (go n (bump 1 (go n (bump 3 (go n ((c + 1) :: bs))))))).length = bs.length + 1 := by
        simp [bump_length, go_length]
      have L4 : (bump 1 (go n (bump 1 (go n (bump 1 (go n (bump 3 (go n ((c + 1) :: bs))))))))).length =
          bs.length + 1 := by simp [bump_length, go_length]
      -- last blocks
      have a0 : lastD (b :: c :: bs) ≤ lastD ((c + 1) :: bs) := by
        show lastD (c :: bs) ≤ lastD ((c + 1) :: bs)
        cases bs with
        | nil => show c ≤ c + 1; omega
        | cons _ _ => exact Nat.le_refl _
      have a1 : lastD ((c + 1) :: bs) ≤ lastD (bump 3 (go n ((c + 1) :: bs))) :=
        Nat.le_trans (go_last n _) (lastD_bump 3 _)
      have a2 : lastD (bump 3 (go n ((c + 1) :: bs))) ≤ lastD (bump 1 (go n (bump 3 (go n ((c + 1) :: bs))))) :=
        Nat.le_trans (go_last n _) (lastD_bump 1 _)
      have a3 : lastD (bump 1 (go n (bump 3 (go n ((c + 1) :: bs))))) ≤
          lastD (bump 1 (go n (bump 1 (go n (bump 3 (go n ((c + 1) :: bs))))))) :=
        Nat.le_trans (go_last n _) (lastD_bump 1 _)
      have a4 : lastD (bump 1 (go n (bump 1 (go n (bump 3 (go n ((c + 1) :: bs))))))) ≤
          lastD (bump 1 (go n (bump 1 (go n (bump 1 (go n (bump 3 (go n ((c + 1) :: bs))))))))) :=
        Nat.le_trans (go_last n _) (lastD_bump 1 _)
      have i0 := ih _ (hlen _ L0).1 (hlen _ L0).2
      have i1 := ih _ (hlen _ L1).1 (hlen _ L1).2
      have i2 := ih _ (hlen _ L2).1 (hlen _ L2).2
      have i3 := ih _ (hlen _ L3).1 (hlen _ L3).2
      have i4 := ih _ (hlen _ L4).1 (hlen _ L4).2
      rw [L0] at i0; rw [L1] at i1; rw [L2] at i2; rw [L3] at i3; rw [L4] at i4
      simp only [Nat.add_sub_cancel] at i0 i1 i2 i3 i4
      have hl : (b :: c :: bs).length - 1 = bs.length + 1 := by simp
      rw [hl, Nat.pow_succ]
      generalize 5 ^ bs.length = P at i0 i1 i2 i3 i4 ⊢
      generalize lastD (b :: c :: bs) = x at a0 ⊢
      have m0 := Nat.mul_le_mul_left P (show 5 * x + 9 ≤ 5 * lastD ((c + 1) :: bs) + 9 by omega)
      have m1 := Nat.mul_le_mul_left P (show 5 * x + 9 ≤ 5 * lastD (bump 3 (go n ((c + 1) :: bs))) + 9 by omega)
      have m2 := Nat.mul_le_mul_left P
        (show 5 * x + 9 ≤ 5 * lastD (bump 1 (go n (bump 3 (go n ((c + 1) :: bs))))) + 9 by omega)
      have m3 := Nat.mul_le_mul_left P
        (show 5 * x + 9 ≤ 5 * lastD (bump 1 (go n (bump 1 (go n (bump 3 (go n ((c + 1) :: bs))))))) + 9 by omega)
      have m4 := Nat.mul_le_mul_left P
        (show 5 * x + 9 ≤
          5 * lastD (bump 1 (go n (bump 1 (go n (bump 1 (go n (bump 3 (go n ((c + 1) :: bs))))))))) + 9 by omega)
      rw [Nat.mul_assoc, Nat.mul_comm 5, ← Nat.mul_assoc]
      have : P * (5 * x + 9) * 5 = P * (5 * x + 9) + P * (5 * x + 9) + P * (5 * x + 9) + P * (5 * x + 9) +
        P * (5 * x + 9) := by omega
      omega

/-! ## Lazy block lists

A visit changes every block of the list.  So that a visit costs one operation, a block carries the change that the
blocks after it still have to undergo (`a` units: the next block loses `18·a`, the one after it `18·5·a`, …, the
last gains `12·5^j·a`), and a count `r` of further units that are known to be harmless (`Inv`). -/

/-- Take `u` units off a list. -/
def sub : Nat → List Nat → List Nat
  | _, [] => []
  | u, [x] => [x + 12 * u]
  | u, x :: y :: t => (x - 18 * u) :: sub (5 * u) (y :: t)

/-- `u` units can be taken off by visits: the blocks are even, and large enough except for the last. -/
def Fit : Nat → List Nat → Prop
  | _, [] => True
  | _, [x] => x % 2 = 0 ∧ 2 ≤ x
  | u, x :: y :: t => x % 2 = 0 ∧ 2 + 18 * u ≤ x ∧ Fit (5 * u) (y :: t)

theorem sub_length : ∀ (u : Nat) (l : List Nat), (sub u l).length = l.length
  | _, [] => rfl
  | _, [_] => rfl
  | u, _ :: y :: t => congrArg (· + 1) (sub_length (5 * u) (y :: t))

theorem sub_cons {t : List Nat} (h : t ≠ []) (u x : Nat) : sub u (x :: t) = (x - 18 * u) :: sub (5 * u) t := by
  match t, h with
  | _ :: _, _ => rfl

theorem sub_ne {t : List Nat} (h : t ≠ []) (u : Nat) : sub u t ≠ [] := by
  intro e
  have := sub_length u t
  rw [e] at this
  exact h (List.length_eq_zero_iff.mp this.symm)

theorem sub_sub : ∀ (u w : Nat) (l : List Nat), sub u (sub w l) = sub (w + u) l
  | _, _, [] => rfl
  | u, w, [x] => by simp only [sub]; congr 1; omega
  | u, w, x :: y :: t => by
    have hn : (y :: t) ≠ [] := by simp
    rw [sub_cons hn, sub_cons (sub_ne hn _), sub_cons hn, sub_sub]
    congr 1
    · omega
    · congr 1; omega

theorem sub_zero : ∀ l : List Nat, sub 0 l = l
  | [] => rfl
  | [_] => rfl
  | x :: y :: t => by
    have := sub_zero (y :: t)
    simp only [sub]; rw [show 5 * 0 = 0 from rfl, this]; rfl

theorem Fit.cons {t : List Nat} (h : t ≠ []) {u x : Nat} :
    Fit u (x :: t) ↔ x % 2 = 0 ∧ 2 + 18 * u ≤ x ∧ Fit (5 * u) t := by
  match t, h with
  | _ :: _, _ => exact Iff.rfl

theorem Fit.mono : ∀ {u w : Nat} {l : List Nat}, u ≤ w → Fit w l → Fit u l
  | _, _, [], _, _ => trivial
  | _, _, [_], _, h => h
  | u, w, x :: y :: t, hu, h => ⟨h.1, by have := h.2.1; omega, Fit.mono (by omega) h.2.2⟩

theorem Fit.sub : ∀ {u w : Nat} {l : List Nat}, Fit (w + u) l → Fit u (sub w l)
  | _, _, [], _ => trivial
  | u, w, [x], h => ⟨by have := h.1; omega, by have := h.2; omega⟩
  | u, w, x :: y :: t, h => by
    have hn : (y :: t) ≠ [] := by simp
    rw [sub_cons hn, Fit.cons (sub_ne hn _)]
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨by omega, by omega, Fit.sub ?_⟩
    rw [show 5 * w + 5 * u = 5 * (w + u) by omega]
    exact h3

theorem tailEff_eq : ∀ (i : Nat) (l : List Nat), tailEff i l = sub (5 ^ i) l
  | _, [] => rfl
  | _, [_] => rfl
  | i, x :: y :: t => by
    simp only [tailEff, sub]
    rw [tailEff_eq (i + 1) (y :: t), Nat.pow_succ, Nat.mul_comm (5 ^ i) 5]

theorem Fit.bigT : ∀ (i : Nat) (l : List Nat), Fit (5 ^ i) l → bigT 1 i l
  | _, [], _ => trivial
  | _, [_], h => h
  | i, x :: y :: t, h => by
    refine ⟨h.1, by have := h.2.1; omega, Fit.bigT (i + 1) (y :: t) ?_⟩
    rw [Nat.pow_succ, Nat.mul_comm (5 ^ i) 5]
    exact h.2.2

/-- A block list with the changes still to be made. -/
inductive RL where
  | nil
  | blk (x a r : Nat) (t : RL)

def RL.isNil : RL → Bool
  | .nil => true
  | _ => false

/-- The list it stands for. -/
def lst : RL → List Nat
  | .nil => []
  | .blk x a _ t => x :: sub a (lst t)

def Inv : RL → Prop
  | .nil => True
  | .blk _ a r t => (r = 0 ∨ Fit (a + r) (lst t)) ∧ Inv t

theorem lst_ne {t : RL} (h : t.isNil = false) : lst t ≠ [] := by
  cases t with
  | nil => cases h
  | blk => simp [lst]

theorem lst_nil {t : RL} (h : t.isNil = true) : lst t = [] := by
  cases t with
  | nil => rfl
  | blk => cases h

/-- One block, even and at least 2: any number of units may be taken off. -/
def free : RL → Bool
  | .nil => false
  | .blk y _ _ t => t.isNil && y % 2 == 0 && decide (2 ≤ y)

theorem free_spec {t : RL} (h : free t = true) (u : Nat) : Fit u (lst t) := by
  cases t with
  | nil => cases h
  | blk y a r t =>
    simp [free] at h
    simp only [lst, lst_nil h.1.1, sub]
    exact ⟨h.1.2, h.2⟩

/-- Units that may be taken off `t`, read off its first block (0 when `t` is one block, see `free`). -/
def room : RL → Nat
  | .nil => 0
  | .blk y _ r t =>
    if y % 2 = 0 ∧ 2 ≤ y ∧ t.isNil = false then
      if free t then (y - 2) / 18 else min ((y - 2) / 18) (r / 5)
    else 0

theorem room_spec {t : RL} (h : Inv t) : room t = 0 ∨ Fit (room t) (lst t) := by
  cases t with
  | nil => left; rfl
  | blk y a r t =>
    simp only [room]
    split
    · rename_i hy
      have hn := lst_ne hy.2.2
      split
      · rename_i hf
        right
        simp only [lst]
        rw [Fit.cons (sub_ne hn _)]
        exact ⟨hy.1, by omega, Fit.sub (free_spec hf _)⟩
      · by_cases h0 : min ((y - 2) / 18) (r / 5) = 0
        · left; exact h0
        right
        simp only [lst]
        rw [Fit.cons (sub_ne hn _)]
        have h1 : min ((y - 2) / 18) (r / 5) ≤ (y - 2) / 18 := Nat.min_le_left _ _
        have h2 : min ((y - 2) / 18) (r / 5) ≤ r / 5 := Nat.min_le_right _ _
        refine ⟨hy.1, by omega, ?_⟩
        rcases h.1 with h | h
        · subst h; simp at h0
        · exact Fit.mono (by omega) (Fit.sub h)
    · left; rfl

def mk (x : Nat) (t : RL) : RL := .blk x 0 (room t) t

theorem lst_mk (x : Nat) (t : RL) : lst (mk x t) = x :: lst t := by simp [mk, lst, sub_zero]

theorem inv_mk (x : Nat) {t : RL} (h : Inv t) : Inv (mk x t) := by
  refine ⟨?_, h⟩
  rw [Nat.zero_add]; exact room_spec h

/-- Take `u` units off, lazily. -/
def pull (u : Nat) : RL → RL
  | .nil => .nil
  | .blk y a r t =>
    if t.isNil then .blk (y + 12 * u) 0 0 t else .blk (y - 18 * u) (a + 5 * u) (r - 5 * u) t

theorem lst_pull (u : Nat) (t : RL) : lst (pull u t) = sub u (lst t) := by
  cases t with
  | nil => rfl
  | blk y a r t =>
    simp only [pull]
    split
    · rename_i ht; simp [lst, lst_nil ht, sub]
    · rename_i ht
      simp at ht
      have hn := lst_ne ht
      simp only [lst]
      rw [sub_cons (sub_ne hn _), sub_sub]

theorem inv_pull (u : Nat) {t : RL} (h : Inv t) : Inv (pull u t) := by
  cases t with
  | nil => trivial
  | blk y a r t =>
    simp only [pull]
    split
    · exact ⟨Or.inl rfl, h.2⟩
    · refine ⟨?_, h.2⟩
      by_cases hr : r - 5 * u = 0
      · left; exact hr
      right
      rcases h.1 with h | h
      · omega
      · rw [show a + 5 * u + (r - 5 * u) = a + r by omega]; exact h

/-- One visit, if the list is seen to be `big`. -/
def visit : RL → Option RL
  | .nil => none
  | .blk x a r t =>
    if x % 2 = 1 then
      if t.isNil then some (.blk (x + 1) 0 0 t)
      else if 7 ≤ x ∧ (1 ≤ r ∨ free t) then some (.blk (x - 5) (a + 1) (r - 1) t)
      else none
    else none

theorem visit_spec {s s' : RL} (hs : Inv s) (h : visit s = some s') :
    big (lst s) ∧ lst s' = cfl (lst s) ∧ Inv s' := by
  cases s with
  | nil => cases h
  | blk x a r t =>
    simp only [visit] at h
    split at h
    · rename_i hx
      split at h
      · rename_i ht
        simp at h; subst h
        simp only [lst, lst_nil ht, sub]
        exact ⟨hx, rfl, Or.inl rfl, hs.2⟩
      · rename_i ht
        simp at ht
        have hn := lst_ne ht
        split at h
        · rename_i h7
          simp at h; subst h
          have hf : Fit (a + 1) (lst t) ∧ (r - 1 = 0 ∨ Fit (a + 1 + (r - 1)) (lst t)) := by
            rcases h7.2 with hr | hr
            · have hf : Fit (a + r) (lst t) := by
                rcases hs.1 with h | h
                · omega
                · exact h
              exact ⟨Fit.mono (by omega) hf, Or.inr (by rw [show a + 1 + (r - 1) = a + r by omega]; exact hf)⟩
            · exact ⟨free_spec hr _, Or.inr (free_spec hr _)⟩
          simp only [lst]
          refine ⟨big_cons _ _ (sub_ne hn _) hx h7.1
            (Fit.bigT 0 _ (Fit.sub (by rw [Nat.pow_zero]; exact hf.1))), ?_, hf.2, hs.2⟩
          rw [cfl_cons _ _ (sub_ne hn _), tailEff_eq, sub_sub]
        · cases h
    · cases h

/-! ## The right half of the tape

A few cells and blocks (`0` a blank cell, `n + 1` a block `(10)^n 1`), then a block list. -/

structure RT where
  p : List Nat
  s : RL

def dp : List Nat → Tape → Tape
  | [], T => T
  | 0 :: p, T => cons false (dp p T)
  | (n + 1) :: p, T => rep n [true, false] (cons true (dp p T))

def RT.den (R : RT) : Tape := dp R.p (enc (lst R.s))

def push0 (R : RT) : RT :=
  match R with
  | ⟨[], .nil⟩ => ⟨[], .nil⟩
  | ⟨p, s⟩ => ⟨0 :: p, s⟩

theorem push0_den (R : RT) : (push0 R).den = cons false R.den := by
  obtain ⟨p, s⟩ := R
  cases p with
  | nil => cases s with
    | nil => exact cons_false_blank.symm
    | blk => rfl
  | cons => rfl

theorem push0_inv {R : RT} (h : Inv R.s) : Inv (push0 R).s := by
  obtain ⟨p, s⟩ := R
  cases p with
  | nil => cases s <;> exact h
  | cons => exact h

/-- Put `(10)^m 1` in front. -/
def push1 (m : Nat) (R : RT) : RT :=
  match R with
  | ⟨[], s⟩ => ⟨[], mk m s⟩
  | ⟨[0], .blk x a r t⟩ => ⟨[], .blk (x + m + 1) a r t⟩
  | ⟨0 :: (n + 1) :: p, s⟩ => ⟨(n + m + 2) :: p, s⟩
  | ⟨p, s⟩ => ⟨(m + 1) :: p, s⟩

theorem glue (m n : Nat) (T : Tape) : rep (n + m + 1) [true, false] T =
    rep m [true, false] (cons true (cons false (rep n [true, false] T))) := by
  rw [show n + m + 1 = m + (n + 1) by omega, rep_add]; rfl

theorem push1_den (m : Nat) (R : RT) : (push1 m R).den = rep m [true, false] (cons true R.den) := by
  obtain ⟨p, s⟩ := R
  unfold push1 RT.den
  split
  · rename_i h; cases h
    simp only [dp, lst_mk]; rfl
  · rename_i h; cases h
    simp only [dp, lst, enc]; exact glue _ _ _
  · rename_i h; cases h
    simp only [dp]; exact glue _ _ _
  · rename_i h; cases h
    rfl

theorem push1_inv (m : Nat) {R : RT} (h : Inv R.s) : Inv (push1 m R).s := by
  obtain ⟨p, s⟩ := R
  unfold push1
  split
  · rename_i e; cases e; exact inv_mk _ h
  · rename_i e; cases e; exact h
  · rename_i e; cases e; exact h
  · rename_i e; cases e; exact h

def popR (R : RT) : Bool × RT :=
  match R with
  | ⟨[], .nil⟩ => (false, ⟨[], .nil⟩)
  | ⟨[], .blk 0 a _ t⟩ => (true, ⟨[], pull a t⟩)
  | ⟨[], .blk (x + 1) a r t⟩ => (true, ⟨[0], .blk x a r t⟩)
  | ⟨0 :: p, s⟩ => (false, ⟨p, s⟩)
  | ⟨1 :: p, s⟩ => (true, ⟨p, s⟩)
  | ⟨(n + 2) :: p, s⟩ => (true, ⟨0 :: (n + 1) :: p, s⟩)

theorem popR_den (R : RT) : R.den = cons (popR R).1 (popR R).2.den := by
  obtain ⟨p, s⟩ := R
  match p, s with
  | [], .nil => exact cons_false_blank.symm
  | [], .blk 0 a r t => simp only [popR, RT.den, dp, lst_pull]; rfl
  | [], .blk (x + 1) a r t => rfl
  | 0 :: p, s => rfl
  | 1 :: p, s => rfl
  | (n + 2) :: p, s => rfl

theorem popR_inv {R : RT} (h : Inv R.s) : Inv (popR R).2.s := by
  obtain ⟨p, s⟩ := R
  match p, s, h with
  | [], .nil, h => exact h
  | [], .blk 0 a r t, h => exact inv_pull _ h.2
  | [], .blk (x + 1) a r t, h => exact h
  | 0 :: p, s, h => exact h
  | 1 :: p, s, h => exact h
  | (n + 2) :: p, s, h => exact h

/-- The first block `(10)^n 1`: its `n`, and the tape with `m` in its place. -/
def topB (R : RT) : Option (Nat × (Nat → RT)) :=
  match R with
  | ⟨[], .blk x a r t⟩ => some (x, fun m => ⟨[], .blk m a r t⟩)
  | ⟨(n + 1) :: p, s⟩ => some (n, fun m => ⟨(m + 1) :: p, s⟩)
  | _ => none

theorem topB_spec {R : RT} {n : Nat} {f : Nat → RT} (h : topB R = some (n, f)) :
    ∃ T, R.den = rep n [true, false] (cons true T) ∧ ∀ m, (f m).den = rep m [true, false] (cons true T) := by
  obtain ⟨p, s⟩ := R
  unfold topB at h
  split at h
  · rename_i e; cases e; cases h; exact ⟨_, rfl, fun _ => rfl⟩
  · rename_i e; cases e; cases h; exact ⟨_, rfl, fun _ => rfl⟩
  · cases h

theorem topB_inv {R : RT} {n : Nat} {f : Nat → RT} (h : topB R = some (n, f)) (hi : Inv R.s) (m : Nat) :
    Inv (f m).s := by
  obtain ⟨p, s⟩ := R
  unfold topB at h
  split at h
  · rename_i e; cases e; cases h; exact hi
  · rename_i e; cases e; cases h; exact hi
  · cases h

/-! ## The left half of the tape

`0` and `1` are cells, `n + 2` is `(0001)^(n+1)`, nearest cell first. -/

abbrev w4 : List Bool := [false, false, false, true]

def dL : List Nat → Tape
  | [] => blank
  | 0 :: L => cons false (dL L)
  | 1 :: L => cons true (dL L)
  | (n + 2) :: L => rep (n + 1) w4 (dL L)

def pushS (k : Nat) (L : List Nat) : List Nat :=
  match k, L with
  | 0, L => L
  | k + 1, (n + 2) :: L => (n + k + 3) :: L
  | k + 1, L => (k + 2) :: L

theorem pushS_den (k : Nat) (L : List Nat) : dL (pushS k L) = rep k w4 (dL L) := by
  unfold pushS
  split
  · rfl
  · rename_i k n L
    show rep (n + k + 2) w4 _ = rep (k + 1) w4 (rep (n + 1) w4 _)
    rw [← rep_add]; congr 1; omega
  · rfl

def pushL (c : Bool) (L : List Nat) : List Nat :=
  match c, L with
  | true, L => 1 :: L
  | false, 0 :: 0 :: 1 :: L => pushS 1 L
  | false, [] => []
  | false, L => 0 :: L

theorem pushL_den (c : Bool) (L : List Nat) : dL (pushL c L) = cons c (dL L) := by
  unfold pushL
  split
  · rfl
  · rw [pushS_den]; rfl
  · exact cons_false_blank.symm
  · rfl

def popL (L : List Nat) : Bool × List Nat :=
  match L with
  | [] => (false, [])
  | 0 :: L => (false, L)
  | 1 :: L => (true, L)
  | (n + 2) :: L => (false, 0 :: 0 :: 1 :: pushS n L)

theorem popL_den (L : List Nat) : dL L = cons (popL L).1 (dL (popL L).2) := by
  match L with
  | [] => exact cons_false_blank.symm
  | 0 :: L => rfl
  | 1 :: L => rfl
  | (n + 2) :: L => simp only [popL, dL, pushS_den]; rfl

/-! ## Moves -/

structure C where
  q : St
  l : List Nat
  r : RT

def C.den (c : C) : Cfg St := ⟨dL c.l, c.r.den, c.q⟩

/-- `B` runs right over `(1010)^k` in `6k` steps and leaves `(0100)^k`. -/
theorem crossB_raw (k : Nat) (L R : Tape) :
    steps v (k * 6) ⟨L, rep k [true, false, true, false] R, .B⟩ = some ⟨rep k [false, true, false, false] L, R, .B⟩ := by
  have c2 : ∀ L R : Tape, steps v 6 ⟨app [] L, app [true, false, true, false] R, .B⟩ =
      some ⟨app [] (app [false, true, false, false] L), R, .B⟩ := fun _ _ => rfl
  exact cross_r (trans v) c2 k L R

theorem crossE_raw (k : Nat) (L R : Tape) :
    steps v (k * 4) ⟨rep k [true, false, false, false] L, cons false R, .E⟩ =
      some ⟨L, cons false (rep k [false, true, false, true] R), .E⟩ := by
  have c2 : ∀ L R : Tape, steps v 4 ⟨app [true, false, false, false] L, app [false] R, .E⟩ =
      some ⟨L, app [false] (app [false, true, false, true] R), .E⟩ := fun _ _ => rfl
  exact cross_l (trans v) c2 k L R

theorem crossC_raw (k : Nat) (L R : Tape) :
    steps v (k * 4) ⟨rep k [false, false, true, false] L, cons false R, .C⟩ =
      some ⟨L, cons false (rep k [false, true, false, true] R), .C⟩ := by
  have c2 : ∀ L R : Tape, steps v 4 ⟨app [false, false, true, false] L, app [false] R, .C⟩ =
      some ⟨L, app [false] (app [false, true, false, true] R), .C⟩ := fun _ _ => rfl
  exact cross_l (trans v) c2 k L R

/-- `(0100)^(k+1) L = 0 1 (0001)^k 0 0 L`. -/
theorem spread_eq (k : Nat) (L : Tape) : rep (k + 1) [false, true, false, false] L =
    cons false (cons true (rep k w4 (cons false (cons false L)))) := by
  have := rep_rotate k [false, true] w4 [false, true, false, false] rfl (cons false (cons false L))
  show _ = app [false, true] _
  rw [this]
  exact (rep_app_comm k [false, true, false, false] L).symm

/-- `(0101)^(k+1) R = 0 (10)^(2k+1) 1 R`. -/
theorem back_eq (k : Nat) (R : Tape) : rep (k + 1) [false, true, false, true] R =
    cons false (rep (2 * k + 1) [true, false] (cons true R)) := by
  have h1 := rep_rotate (2 * k + 1) [false] [true, false] [false, true] rfl (cons true R)
  have h2 := rep_app_comm (2 * k + 1) [false, true] R
  have h3 := rep_double (k + 1) [false, true] R
  exact h3.symm.trans (h2.symm.trans h1.symm)

def putB (b : Bool) (R : RT) : RT := if b then push1 0 R else push0 R

theorem putB_den (b : Bool) (R : RT) : (putB b R).den = cons b R.den := by
  cases b with
  | false => exact push0_den R
  | true => exact push1_den 0 R

theorem putB_inv (b : Bool) {R : RT} (h : Inv R.s) : Inv (putB b R).s := by
  cases b with
  | false => exact push0_inv h
  | true => exact push1_inv 0 h

/-- One ordinary step; `none` when the machine halts. -/
def plain (v : Var) (c : C) : Option C :=
  match trans v c.q (popR c.r).1 with
  | none => none
  | some (w, .R, q) => some ⟨q, pushL w c.l, (popR c.r).2⟩
  | some (w, .L, q) => some ⟨q, (popL c.l).2, putB (popL c.l).1 (putB w (popR c.r).2)⟩

/-- `c'` comes after `c`, and its block list keeps the invariant. -/
def OK (v : Var) (c c' : C) : Prop := (∃ n, steps v n c.den = some c'.den) ∧ Inv c'.r.s

theorem plain_spec {c c' : C} (hi : Inv c.r.s) (h : plain v c = some c') : OK v c c' := by
  obtain ⟨q, l, r⟩ := c
  unfold plain at h
  simp only at h
  have hr := popR_den r
  have hl := popL_den l
  have ir := popR_inv hi
  split at h
  · cases h
  · rename_i w q' e
    simp at h; subst h
    refine ⟨⟨1, ?_⟩, ir⟩
    simp only [C.den, pushL_den]
    rw [hr]
    simp [steps, TM.steps, step, e]
  · rename_i w q' e
    simp at h; subst h
    refine ⟨⟨1, ?_⟩, putB_inv _ (putB_inv _ ir)⟩
    simp only [C.den, putB_den]
    rw [hr, hl]
    simp [steps, TM.steps, step, e]

/-- `B` crosses the first block, two copies of `10` at a time. -/
def crossB (c : C) : Option C :=
  match topB c.r with
  | none => none
  | some (n, f) =>
    if 2 ≤ n then
      some ⟨.B, pushL false (pushL true (pushS (n / 2 - 1) (pushL false (pushL false c.l)))), f (n % 2)⟩
    else none

theorem crossB_spec {c c' : C} (hq : c.q = .B) (hi : Inv c.r.s) (h : crossB c = some c') : OK v c c' := by
  obtain ⟨q, l, r⟩ := c
  simp only at hq; subst hq
  unfold crossB at h
  simp only at h
  split at h
  · cases h
  · rename_i n f e
    split at h
    · rename_i hn
      simp at h; subst h
      obtain ⟨T, h1, h2⟩ := topB_spec e
      refine ⟨⟨n / 2 * 6, ?_⟩, topB_inv e hi _⟩
      simp only [C.den, pushL_den, pushS_den]
      have e1 := spread_eq (n / 2 - 1) (dL l)
      rw [show n / 2 - 1 + 1 = n / 2 by omega] at e1
      have e2 : rep n [true, false] (cons true T) =
          rep (n / 2) [true, false, true, false] (rep (n % 2) [true, false] (cons true T)) := by
        conv => lhs; rw [show n = 2 * (n / 2) + n % 2 by omega]
        rw [rep_add, rep_double]; rfl
      rw [h1, h2, ← e1, e2]
      exact crossB_raw _ _ _
    · cases h

/-- `E` and `C` cross a spread block leftwards. -/
def crossL (c : C) : Option C :=
  match c.q, c.l with
  | .E, 1 :: (n + 2) :: L =>
    if (popR c.r).1 then none
    else some ⟨.E, 1 :: L, push0 (push0 (push1 (2 * n + 1) (popR c.r).2))⟩
  | .C, 0 :: 0 :: 1 :: (n + 2) :: L =>
    if (popR c.r).1 then none
    else some ⟨.C, 0 :: 0 :: 1 :: L, push0 (push0 (push1 (2 * n + 1) (popR c.r).2))⟩
  | _, _ => none

theorem crossL_spec {c c' : C} (hi : Inv c.r.s) (h : crossL c = some c') : OK v c c' := by
  obtain ⟨q, l, r⟩ := c
  unfold crossL at h
  simp only at h
  have hr := popR_den r
  have ir := popR_inv hi
  split at h
  · rename_i n L
    split at h
    · cases h
    · rename_i hc
      simp at hc h; subst h
      refine ⟨⟨(n + 1) * 4, ?_⟩, push0_inv (push0_inv (push1_inv _ ir))⟩
      simp only [C.den, push0_den, push1_den]
      rw [hr, hc, ← back_eq]
      have e := rep_rotate (n + 1) [true] w4 [true, false, false, false] rfl (dL L)
      show steps v _ ⟨app [true] (rep (n + 1) w4 (dL L)), _, _⟩ = _
      rw [e]
      exact crossE_raw _ _ _
  · rename_i n L
    split at h
    · cases h
    · rename_i hc
      simp at hc h; subst h
      refine ⟨⟨(n + 1) * 4, ?_⟩, push0_inv (push0_inv (push1_inv _ ir))⟩
      simp only [C.den, push0_den, push1_den]
      rw [hr, hc, ← back_eq]
      have e := rep_rotate (n + 1) [false, false, true] w4 [false, false, true, false] rfl (dL L)
      show steps v _ ⟨app [false, false, true] (rep (n + 1) w4 (dL L)), _, _⟩ = _
      rw [e]
      exact crossC_raw _ _ _
  · cases h

/-- A whole visit, when the head is in `A` on the 0 in front of a list that is seen to be `big`. -/
def jump (c : C) : Option C :=
  match c with
  | ⟨.A, l, ⟨[0], s⟩⟩ =>
    match visit s with
    | some s' => some ⟨.E, l, push1 0 ⟨[0], s'⟩⟩
    | none => none
  | _ => none

theorem jump_spec {c c' : C} (hi : Inv c.r.s) (h : jump c = some c') :
    ∃ l L, c.den = ⟨L, cons false (enc l), .A⟩ ∧ l = lst c.r.s ∧ big l ∧
      ReachGe (trans v) c.den c'.den (goT l.length l) ∧ Inv c'.r.s := by
  unfold jump at h
  split at h
  · rename_i l s
    split at h
    · rename_i s' e
      simp at h; subst h
      obtain ⟨h1, h2, h3⟩ := visit_spec hi e
      refine ⟨lst s, dL l, rfl, rfl, h1, ?_, push1_inv 0 (R := ⟨[0], s'⟩) h3⟩
      have := visit_closed (v := v) (lst s) h1 (dL l)
      simp only [C.den, push1_den]
      rw [← h2] at this
      exact this
    · cases h
  · cases h

/-! ### Short cuts

The steps between two visits, several at a time: the rules PUSH, TAIL 1 to 4 and POP for the tokens used here.  Without
them the run is the same, only slower. -/

/-- The first block of a pure block list, at least 2, and the list with `m` in its place. -/
def two (R : RT) : Bool :=
  match R with
  | ⟨[], .blk x _ _ _⟩ => decide (2 ≤ x)
  | _ => false

def add0 (m : Nat) (R : RT) : RT :=
  match R with
  | ⟨[], .blk x a r t⟩ => ⟨[0], .blk (x + m) a r t⟩
  | R => R

theorem two_spec {R : RT} (h : two R = true) :
    ∃ x T, R.den = rep (x + 2) [true, false] T ∧ ∀ m, (add0 m R).den = cons false (rep (x + 2 + m) [true, false] T) := by
  unfold two at h
  split at h
  · rename_i x a r t
    simp at h
    refine ⟨x - 2, cons true (enc (sub a (lst t))), ?_, fun m => ?_⟩
    · show rep x _ _ = _
      rw [show x - 2 + 2 = x by omega]
    · show cons false (rep (x + m) _ _) = _
      rw [show x - 2 + 2 + m = x + m by omega]
  · cases h

theorem add0_inv (m : Nat) {R : RT} (h : Inv R.s) : Inv (add0 m R).s := by
  unfold add0
  split
  · exact h
  · exact h

theorem t1 (L R : Tape) : steps v (9 + 2 * ex v) ⟨app [false, true, false, false, false, true] L, app [true, false, true, false] R, .E⟩ =
    some ⟨app [true] L, cons false (app [true, false, true, false, true, false, true, false] R), .A⟩ := by
  rcases v with ⟨_ | _, _⟩ <;> rfl
theorem t2 (L R : Tape) : steps v (15 + 2 * ex v) ⟨app [true, false, false, false, true] L, app [true, false, true, false] R, .E⟩ =
    some ⟨app [true, false, false, true] L, cons false (app [true, false, true, false] R), .A⟩ := by
  rcases v with ⟨_ | _, _⟩ <;> rfl
theorem t3 (L R : Tape) : steps v (15 + 2 * ex v) ⟨app [true, false, false, true] L, app [true, false, true, false] R, .E⟩ =
    some ⟨app [true, false, true] L, cons false (app [true, false, true, false] R), .A⟩ := by
  rcases v with ⟨_ | _, _⟩ <;> rfl
theorem t4 (L R : Tape) : steps v (15 + 2 * ex v) ⟨app [true, false, true] L, app [true, false, true, false] R, .E⟩ =
    some ⟨app [true, true] L, cons false (app [true, false, true, false] R), .A⟩ := by
  rcases v with ⟨_ | _, _⟩ <;> rfl

def tails (c : C) : Option C :=
  match c.q with
  | .E =>
    if two c.r then
      match c.l with
      | 0 :: 1 :: (n + 2) :: L => some ⟨.A, 1 :: pushS n L, add0 2 c.r⟩
      | 1 :: (n + 2) :: L => some ⟨.A, 1 :: 0 :: 0 :: 1 :: pushS n L, add0 0 c.r⟩
      | 1 :: 0 :: 0 :: 1 :: L => some ⟨.A, 1 :: 0 :: 1 :: L, add0 0 c.r⟩
      | 1 :: 0 :: 1 :: L => some ⟨.A, 1 :: 1 :: L, add0 0 c.r⟩
      | _ => none
    else none
  | _ => none

theorem tails_spec {c c' : C} (hi : Inv c.r.s) (h : tails c = some c') : OK v c c' := by
  obtain ⟨q, l, r⟩ := c
  unfold tails at h
  simp only at h
  split at h
  case h_2 => cases h
  split at h
  case isFalse => cases h
  rename_i ht
  obtain ⟨x, T, h1, h2⟩ := two_spec ht
  have e0 := h2 0
  have e2 := h2 2
  simp only [Nat.add_zero] at e0
  split at h
  · rename_i n L
    simp at h; subst h
    refine ⟨⟨9 + 2 * ex v, ?_⟩, add0_inv _ hi⟩
    simp only [C.den, dL, pushS_den, h1, e2]
    exact t1 (v := v) (rep n w4 (dL L)) (rep x [true, false] T)
  · rename_i n L
    simp at h; subst h
    refine ⟨⟨15 + 2 * ex v, ?_⟩, add0_inv _ hi⟩
    simp only [C.den, dL, pushS_den, h1, e0]
    exact t2 (v := v) (rep n w4 (dL L)) (rep x [true, false] T)
  · rename_i L
    simp at h; subst h
    refine ⟨⟨15 + 2 * ex v, ?_⟩, add0_inv _ hi⟩
    simp only [C.den, dL, h1, e0]
    exact t3 (v := v) (dL L) (rep x [true, false] T)
  · rename_i L
    simp at h; subst h
    refine ⟨⟨15 + 2 * ex v, ?_⟩, add0_inv _ hi⟩
    simp only [C.den, dL, h1, e0]
    exact t4 (v := v) (dL L) (rep x [true, false] T)
  · cases h

/-- POP: the spread block in its last phase becomes plain. -/
def popC (c : C) : Option C :=
  match c with
  | ⟨.E, 1 :: 1 :: (n + 2) :: 0 :: 0 :: 1 :: L, ⟨[], .blk (x + 1) a r t⟩⟩ =>
    some ⟨.E, L, push1 (2 * n + 5) ⟨[], .blk x a r t⟩⟩
  | _ => none

theorem popC_spec {c c' : C} (hi : Inv c.r.s) (h : popC c = some c') : OK v c c' := by
  unfold popC at h
  split at h
  · rename_i n L x a r t
    simp at h; subst h
    refine ⟨⟨4 * (n + 1) + 9 + ex v, ?_⟩, push1_inv _ (R := ⟨[], .blk x a r t⟩) hi⟩
    simp only [C.den, push1_den]
    have := pop (v := v) (n + 1) (dL L) (rep x [true, false] (cons true (enc (sub a (lst t)))))
    exact this
  · cases h

/-- PUSH: a block that cannot be visited is spread. -/
def pushC (c : C) : Option C :=
  match c with
  | ⟨.A, l, ⟨[0], .blk x a _ t⟩⟩ =>
    if x % 2 = 1 ∧ 3 ≤ x then
      match pull a t with
      | .blk (y + 1) b r u => some ⟨.A, 0 :: 1 :: pushS ((x - 3) / 2) (0 :: 0 :: 1 :: l), ⟨[0], .blk (y + 2) b r u⟩⟩
      | _ => none
    else none
  | _ => none

theorem pushC_spec {c c' : C} (hi : Inv c.r.s) (h : pushC c = some c') : OK v c c' := by
  unfold pushC at h
  split at h
  case h_2 => cases h
  rename_i l x a r0 t
  split at h
  case isFalse => cases h
  rename_i hx
  split at h
  case h_2 => cases h
  rename_i y b r u hp
  simp at h; subst h
  have hl := lst_pull a t
  have ip := inv_pull a hi.2
  rw [hp] at hl ip
  refine ⟨⟨6 * ((x - 3) / 2) + 15 + ex v, ?_⟩, ip⟩
  have := push (v := v) ((x - 3) / 2) y (dL l) (cons true (enc (sub b (lst u))))
  rw [show 2 * ((x - 3) / 2) + 3 = x by omega] at this
  simp only [C.den, RT.den, dp, dL, pushS_den, lst, ← hl]
  exact this

/-- One move: a visit, else a rule, else a crossing, else a step; `none` when the machine halts. -/
def move (v : Var) (c : C) : Option C :=
  match c.q with
  | .A => orL (jump c) fun _ => orL (pushC c) fun _ => plain v c
  | .B => orL (crossB c) fun _ => plain v c
  | .E => orL (tails c) fun _ => orL (popC c) fun _ => orL (crossL c) fun _ => plain v c
  | _ => orL (crossL c) fun _ => plain v c

theorem move_spec {c c' : C} (hi : Inv c.r.s) (h : move v c = some c') : OK v c c' := by
  unfold move at h
  split at h
  · rcases orL_cases h with h | h
    · obtain ⟨_, _, _, _, _, ⟨_, _, h⟩, hi'⟩ := jump_spec (v := v) hi h
      exact ⟨⟨_, h⟩, hi'⟩
    rcases orL_cases h with h | h
    · exact pushC_spec hi h
    · exact plain_spec hi h
  · rename_i hq
    rcases orL_cases h with h | h
    · exact crossB_spec hq hi h
    · exact plain_spec hi h
  · rcases orL_cases h with h | h
    · exact tails_spec hi h
    rcases orL_cases h with h | h
    · exact popC_spec hi h
    rcases orL_cases h with h | h
    · exact crossL_spec hi h
    · exact plain_spec hi h
  · rcases orL_cases h with h | h
    · exact crossL_spec hi h
    · exact plain_spec hi h

/-! ## The run -/

/-- `n` moves. -/
def iter (v : Var) : Nat → C → Option C
  | 0, c => some c
  | n + 1, c =>
    match move v c with
    | none => none
    | some c' => iter v n c'

theorem OK.trans {a b c : C} (h : OK v a b) (h' : OK v b c) : OK v a c := by
  obtain ⟨⟨n, h1⟩, _⟩ := h
  obtain ⟨⟨m, h2⟩, h3⟩ := h'
  exact ⟨⟨n + m, steps_seq _ h1 h2⟩, h3⟩

theorem iter_spec : ∀ (n : Nat) {c c' : C}, Inv c.r.s → iter v n c = some c' → OK v c c'
  | 0, c, c', hi, h => by simp [iter] at h; subst h; exact ⟨⟨0, rfl⟩, hi⟩
  | n + 1, c, c', hi, h => by
    simp only [iter] at h
    split at h
    · cases h
    · rename_i d e
      have h1 := move_spec hi e
      exact h1.trans (iter_spec n h1.2 h)

def RL.len : RL → Nat → Nat
  | .nil, n => n
  | .blk _ _ _ t, n => t.len (n + 1)

/-- Here starts a visit of at least `N` steps.  (Lists of fewer than `K` blocks are not looked at, to save time.) -/
def hit (K N : Nat) (c : C) : Bool :=
  match jump c with
  | none => false
  | some _ => if K ≤ c.r.s.len 0 then decide (N ≤ lbV (lst c.r.s)) else false

/-- Within `f` moves there is a visit of at least `N` steps. -/
def long (v : Var) (K N : Nat) : Nat → C → Bool
  | 0, _ => false
  | f + 1, c =>
    if hit K N c then true
    else match move v c with
      | none => false
      | some c' => long v K N f c'

theorem long_spec {K N : Nat} : ∀ (f : Nat) {c : C}, Inv c.r.s → long v K N f c = true →
    ∃ d, steps v N c.den = some d
  | 0, c, _, h => by cases h
  | f + 1, c, hi, h => by
    simp only [long] at h
    split at h
    · rename_i hc
      unfold hit at hc
      split at hc
      · cases hc
      rename_i c' hj
      split at hc
      case isFalse => cases hc
      have hN := of_decide_eq_true hc
      obtain ⟨l, L, _, h2, h3, ⟨m, hm, h4⟩, _⟩ := jump_spec (v := v) hi hj
      subst h2
      have hne : lst c.r.s ≠ [] := by intro e; rw [e] at h3; exact h3
      have hge := goT_ge (lst c.r.s).length _ hne (Nat.le_succ _)
      rw [show m = N + (m - N) by omega] at h4
      exact steps_le _ h4
    · split at h
      · cases h
      · rename_i c' e
        obtain ⟨⟨n, h1⟩, i1⟩ := move_spec hi e
        obtain ⟨d, h2⟩ := long_spec f i1 h
        have h3 := steps_seq _ h1 h2
        rw [Nat.add_comm] at h3
        exact steps_le _ h3

/-- Blocks of `m` moves, each followed by a search for a visit of at least `N` steps among the next `f` moves. -/
def runs (v : Var) (K N m f : Nat) : Nat → C → Bool
  | 0, _ => false
  | k + 1, c =>
    long v K N f c ||
      match iter v m c with
      | none => false
      | some c' => runs v K N m f k c'

theorem runs_spec {K N m f : Nat} : ∀ (k : Nat) {c : C}, Inv c.r.s → runs v K N m f k c = true →
    ∃ d, steps v N c.den = some d
  | 0, c, _, h => by cases h
  | k + 1, c, hi, h => by
    simp only [runs, Bool.or_eq_true] at h
    rcases h with h | h
    · exact long_spec f hi h
    · split at h
      · cases h
      · rename_i c' e
        obtain ⟨⟨n, h1⟩, i1⟩ := iter_spec m hi e
        obtain ⟨d, h2⟩ := runs_spec k i1 h
        have h3 := steps_seq _ h1 h2
        rw [Nat.add_comm] at h3
        exact steps_le _ h3

/-- Blank tape in state `q`. -/
def start (q : St) : C := ⟨q, [], ⟨[], .nil⟩⟩

/-- **The bound.** A successful evaluation proves `N` steps from blank tape without a halt. -/
theorem bound {q : St} {K N m f k : Nat} (h : runs v K N m f k (start q) = true) :
    ∃ d, steps v N ⟨blank, blank, q⟩ = some d :=
  runs_spec k (c := start q) trivial h

end WB
end TM
