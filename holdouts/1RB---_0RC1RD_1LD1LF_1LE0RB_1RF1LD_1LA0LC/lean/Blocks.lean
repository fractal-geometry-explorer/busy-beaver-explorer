import Rules

/-!
# 1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC: one sweep as a map on blocks

A tape word is a list of odd blocks of 1s with single 0s between them; the block `1^(2b+1)` is written as the number `b`.
`start x` is the tape `A>0 1 1 0 x` with blank left of it.  One full sweep, right and back:

* going right the word is conjugated (`conj`): a row of single 1s becomes one block, a block `b + 1` becomes `b` single 1s;
* going left the blocks are taken from the right, in turn, by a stack: one block `q` merges the top `q + 1` entries of the
  stack into one (`mrg`), the next one pushes `q + 1` single 1s.

`sweep x` is the next word, or `none` if the stack runs empty.  `sweep_run` is the statement for every word, `iter_run` the
one for any number of sweeps, and `not_halts_of_iter`: if the stack never runs empty the machine never halts.
`bad_halts`: an empty stack can halt; there is a tape that does so for every length of the row of single 1s at the right end.
-/

namespace H2968

open TM

/-- `n` ones. -/
abbrev ones (n : Nat) (X : Tape) : Tape := rep n [true] X

theorem ones_two (n : Nat) (X : Tape) : rep n [true, true] X = ones (2 * n) X := by
  induction n with
  | zero => rfl
  | succ n ih => show cons true (cons true (rep n [true, true] X)) = _; rw [ih]; rfl

theorem ones_cons (n : Nat) (X : Tape) : ones n (cons true X) = cons true (ones n X) := by
  induction n with
  | zero => rfl
  | succ n ih => show cons true (ones n (cons true X)) = _; rw [ih]; rfl

theorem ones_add (a b : Nat) (X : Tape) : ones a (ones b X) = ones (a + b) X := (rep_add a b _ X).symm

/-- Reachable. -/
def Rch (a b : Config) : Prop := ∃ n, steps n a = some b

theorem Rch.trans {a b c : Config} (h : Rch a b) (h' : Rch b c) : Rch a c := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'; exact ⟨n + m, steps_seq H2968.trans h h'⟩

/-- The stack side: blocks with a 0 after each. -/
def encR : List Nat → Tape
  | [] => blank
  | b :: x => ones (2 * b + 1) (cons false (encR x))

/-- The left side, nearest block first; the last one, at the edge, is one longer. -/
def encL : List Nat → Tape
  | [] => blank
  | [q] => ones (2 * q + 2) blank
  | q :: q' :: l => ones (2 * q + 1) (cons false (encL (q' :: l)))

theorem encR_units (n : Nat) (x : List Nat) :
    encR (List.replicate n 0 ++ x) = rep n [true, false] (encR x) := by
  induction n with
  | zero => rfl
  | succ n ih => show cons true (cons false (encR (List.replicate n 0 ++ x))) = _; rw [ih]; rfl

theorem encL_units (n q : Nat) (l : List Nat) :
    encL (List.replicate n 0 ++ q :: l) = rep n [true, false] (encL (q :: l)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : ∃ a t, List.replicate n 0 ++ q :: l = a :: t := by cases n <;> exact ⟨_, _, rfl⟩
    obtain ⟨a, t, e⟩ := this
    show encL (0 :: (List.replicate n 0 ++ q :: l)) = _
    rw [e]; show cons true (cons false (encL (a :: t))) = _; rw [← e, ih]; rfl

/-! ## Going right -/

/-- Conjugation: `c` is the open row, `l` the finished blocks, nearest first. -/
def conj (c : Nat) (l : List Nat) : List Nat → Nat × List Nat
  | [] => (c, l)
  | 0 :: x => conj (c + 1) l x
  | (m + 1) :: x => conj 0 (List.replicate m 0 ++ (c + 1) :: l) x

def rcfg (c : Nat) (l x : List Nat) : Config := ⟨cons false (encL (c :: l)), cons false (encR x), .B⟩

theorem encL_succ (c : Nat) (l : List Nat) : cons true (cons true (encL (c :: l))) = encL ((c + 1) :: l) := by
  cases l <;> rfl

theorem units_shift (n : Nat) (Y : Tape) :
    rep n [false, true] (cons false Y) = cons false (rep n [true, false] Y) := by
  induction n with
  | zero => rfl
  | succ n ih => show cons false (cons true (rep n [false, true] (cons false Y))) = _; rw [ih]; rfl

theorem right_block (c m : Nat) (l x : List Nat) :
    Rch (rcfg c l (m :: x)) ⟨rep (m + 1) [false, true] (cons true (encL (c :: l))), cons false (encR x), .B⟩ := by
  have h0 : steps 4 (rcfg c l (m :: x)) =
      some ⟨cons true (encL (c :: l)), cons true (ones (2 * m + 1) (cons false (encR x))), .B⟩ := rfl
  have h1 := bsweep (m + 1) (cons true (encL (c :: l))) (cons false (encR x))
  rw [ones_two] at h1
  exact ⟨_, steps_seq trans h0 h1⟩

theorem right_run : ∀ (x : List Nat) (c : Nat) (l : List Nat),
    Rch (rcfg c l x) (rcfg (conj c l x).1 (conj c l x).2 [])
  | [], c, l => ⟨0, rfl⟩
  | 0 :: x, c, l => by
    refine (right_block c 0 l x).trans ?_
    have e : rep (0 + 1) [false, true] (cons true (encL (c :: l))) = cons false (encL ((c + 1) :: l)) := by
      rw [← encL_succ]; rfl
    rw [e]; exact right_run x (c + 1) l
  | (m + 1) :: x, c, l => by
    refine (right_block c (m + 1) l x).trans ?_
    have e : rep (m + 1 + 1) [false, true] (cons true (encL (c :: l))) =
        cons false (encL (0 :: (List.replicate m 0 ++ (c + 1) :: l))) := by
      rw [show (0 :: (List.replicate m 0 ++ (c + 1) :: l)) = List.replicate (m + 1) 0 ++ (c + 1) :: l from rfl,
        encL_units, ← units_shift, ← encL_succ, rep_add (m + 1) 1]; rfl
    rw [e]; exact right_run x 0 _

/-! ## Turning and going left -/

/-- The head in C before the left part `l`, with the stack `s` behind it. -/
def ccfg (l s : List Nat) : Config := ⟨encL l, cons false (cons false (encR s)), .C⟩
/-- The head in E, with a merged block `1^(2 a)` on top of the stack. -/
def ecfg (l : List Nat) (a : Nat) (s : List Nat) : Config :=
  ⟨encL l, cons false (ones (2 * a) (cons false (encR s))), .E⟩
/-- The start of a sweep. -/
def start (x : List Nat) : Config := ⟨blank, cons false (cons true (cons true (cons false (encR x)))), .A⟩

theorem turn (c q : Nat) (l : List Nat) : Rch (rcfg c (q :: l) []) (ccfg (q :: l) (List.replicate (c + 2) 0)) := by
  have h0 : steps 6 (rcfg c (q :: l) []) = some ⟨ones (2 * c) (cons false (encL (q :: l))),
      cons true (cons true (cons false (cons true blank))), .F⟩ := by
    have h : steps 6 (rcfg c (q :: l) []) = some ⟨ones (2 * c) (cons false (encL (q :: l))),
      cons true (cons true (cons false (cons true (tail blank)))), .F⟩ := rfl
    rw [h, tail_blank]
  have h1 := fsweep c (cons false (encL (q :: l))) (cons true (cons false (cons true blank)))
  rw [ones_two] at h1
  have h2 : steps 1 ⟨cons false (encL (q :: l)), cons true (rep c [true, false] (cons true (cons false (cons true blank)))), .F⟩
      = some ⟨encL (q :: l), cons false (cons false (rep c [true, false] (cons true (cons false (cons true blank))))), .C⟩ := rfl
  have e : encR (List.replicate (c + 2) 0) = rep c [true, false] (cons true (cons false (cons true blank))) := by
    rw [show List.replicate (c + 2) 0 = List.replicate c 0 ++ [0, 0] from by
      rw [show [0, 0] = List.replicate 2 0 from rfl, List.replicate_append_replicate], encR_units]
    congr 1
    show cons true (cons false (cons true (cons false blank))) = _
    rw [cons_false_blank]
  unfold ccfg; rw [e]
  exact ⟨_, steps_seq trans h0 (steps_seq trans h1 h2)⟩

/-- Merge `j + 1` stack entries onto a block `1^(2 k + 2)`. -/
def mrg : Nat → Nat → List Nat → Option (Nat × List Nat)
  | _, _, [] => none
  | 0, k, s :: t => some (k + s + 2, t)
  | j + 1, k, s :: t => mrg j (k + s + 2) t

/-- One round: the head goes right over the block, eats the 0 behind it, and comes back one cell further left. -/
theorem round (b : Bool) (k s : Nat) (L : Tape) (t : List Nat) :
    Rch ⟨cons b L, ones (2 * k + 2) (cons false (encR (s :: t))), .D⟩
      ⟨L, cons b (ones (2 * (k + s + 2)) (cons false (encR t))), .E⟩ := by
  have h0 : steps 1 ⟨cons b L, ones (2 * k + 2) (cons false (encR (s :: t))), .D⟩ =
      some ⟨cons false (cons b L), ones (2 * k + 1) (cons false (encR (s :: t))), .B⟩ := rfl
  have h1 := bsweep k (cons false (cons b L)) (cons true (cons false (encR (s :: t))))
  rw [ones_two, ones_cons] at h1
  have h2 : steps 2 ⟨rep k [false, true] (cons false (cons b L)), cons true (cons false (encR (s :: t))), .B⟩ =
      some ⟨rep k [false, true] (cons false (cons b L)), cons true (cons true (encR (s :: t))), .E⟩ := rfl
  have h3 := efill k (cons false (cons b L)) (cons true (encR (s :: t)))
  rw [ones_two, ones_cons] at h3
  have h4 : steps 2 ⟨cons false (cons b L), cons true (cons true (ones (2 * k) (encR (s :: t)))), .E⟩ =
      some ⟨L, cons b (cons true (cons true (cons true (ones (2 * k) (encR (s :: t)))))), .E⟩ := rfl
  have e : cons true (cons true (cons true (ones (2 * k) (encR (s :: t))))) =
      ones (2 * (k + s + 2)) (cons false (encR t)) := by
    show ones 3 (ones (2 * k) (ones (2 * s + 1) (cons false (encR t)))) = _
    rw [ones_add, ones_add]; congr 1; omega
  rw [← e]
  exact ⟨_, steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4)))⟩

/-- All rounds inside a row of 1s; `b` is the last cell met, `L` what is left of it. -/
theorem rounds (b : Bool) (L : Tape) : ∀ (j k : Nat) (s : List Nat) (a : Nat) (t : List Nat), mrg j k s = some (a, t) →
    Rch ⟨ones (2 * j) (cons b L), ones (2 * k + 2) (cons false (encR s)), .D⟩
      ⟨L, cons b (ones (2 * a) (cons false (encR t))), .E⟩
  | _, _, [], _, _, h => by simp [mrg] at h
  | 0, k, s :: t, a, t', h => by
    simp only [mrg, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact round b k s L t
  | j + 1, k, s :: t, a, t', h => by
    refine (round true k s (cons true (ones (2 * j) (cons b L))) t).trans (Rch.trans ?_ (rounds b L j (k + s + 2) t a t' h))
    exact ⟨1, rfl⟩

theorem mrg_pos : ∀ (j k : Nat) (s : List Nat) (a : Nat) (t : List Nat), mrg j k s = some (a, t) → ∃ a', a = a' + 1
  | _, _, [], _, _, h => by simp [mrg] at h
  | 0, k, s :: t, a, t', h => by
    simp only [mrg, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨k + s + 1, h.1.symm⟩
  | j + 1, k, _ :: t, a, t', h => mrg_pos j _ t a t' h

theorem merge_inner (q q' : Nat) (l s : List Nat) (a : Nat) (t : List Nat) (h : mrg q 0 s = some (a, t)) :
    Rch (ccfg (q :: q' :: l) s) (ecfg (q' :: l) a t) :=
  Rch.trans (b := ⟨ones (2 * q) (cons false (encL (q' :: l))), ones (2 * 0 + 2) (cons false (encR s)), .D⟩) ⟨1, rfl⟩
    (rounds false (encL (q' :: l)) q 0 s a t h)

theorem merge_edge (q : Nat) (s : List Nat) (a : Nat) (t : List Nat) (h : mrg q 0 s = some (a, t)) :
    Rch (ccfg [q] s) (start (a :: t)) := by
  have h0 : steps 1 (ccfg [q] s) =
      some ⟨ones (2 * q + 1) blank, ones (2 * 0 + 2) (cons false (encR s)), .D⟩ := rfl
  have e : ones (2 * q + 1) blank = ones (2 * q) (cons true blank) := (ones_cons _ _).symm
  rw [e] at h0
  refine Rch.trans ⟨_, h0⟩ ((rounds true blank q 0 s a t h).trans ⟨6, ?_⟩)
  show some _ = some _
  unfold start
  congr 1

theorem push_inner (q q' : Nat) (l : List Nat) (a : Nat) (s : List Nat) :
    Rch (ecfg (q :: q' :: l) (a + 1) s) (ccfg (q' :: l) (List.replicate (q + 1) 0 ++ a :: s)) := by
  have h0 : steps 3 (ecfg (q :: q' :: l) (a + 1) s) = some ⟨ones (2 * q) (cons false (encL (q' :: l))),
      cons true (cons true (cons false (encR (a :: s)))), .F⟩ := rfl
  have h1 := fsweep q (cons false (encL (q' :: l))) (cons true (cons false (encR (a :: s))))
  rw [ones_two] at h1
  have h2 : steps 1 ⟨cons false (encL (q' :: l)), cons true (rep q [true, false] (cons true (cons false (encR (a :: s))))), .F⟩ =
      some ⟨encL (q' :: l), cons false (cons false (rep q [true, false] (cons true (cons false (encR (a :: s)))))), .C⟩ := rfl
  have e : encR (List.replicate (q + 1) 0 ++ a :: s) = rep q [true, false] (cons true (cons false (encR (a :: s)))) := by
    rw [encR_units, rep_add]; rfl
  unfold ccfg; rw [e]
  exact ⟨_, steps_seq trans h0 (steps_seq trans h1 h2)⟩

theorem push_edge (q a : Nat) (s : List Nat) :
    Rch (ecfg [q] (a + 1) s) (start (List.replicate (q + 1) 0 ++ a :: s)) := by
  have h0 : steps 3 (ecfg [q] (a + 1) s) = some ⟨ones (2 * q + 1) blank,
      cons true (cons true (cons false (encR (a :: s)))), .F⟩ := rfl
  have e0 : ones (2 * q + 1) blank = ones (2 * q) (cons true blank) := (ones_cons _ _).symm
  rw [e0] at h0
  have h1 := fsweep q (cons true blank) (cons true (cons false (encR (a :: s))))
  rw [ones_two] at h1
  have h2 : steps 3 ⟨cons true blank, cons true (rep q [true, false] (cons true (cons false (encR (a :: s))))), .F⟩ =
      some ⟨blank, cons false (cons true (cons true (cons false
        (rep q [true, false] (cons true (cons false (encR (a :: s)))))))), .A⟩ := rfl
  have e : encR (List.replicate (q + 1) 0 ++ a :: s) = rep q [true, false] (cons true (cons false (encR (a :: s)))) := by
    rw [encR_units, rep_add]; rfl
  unfold start; rw [e]
  exact ⟨_, steps_seq trans h0 (steps_seq trans h1 h2)⟩

/-! ## The map -/

/-- The way back: `none` as second argument means "merge next", `some a` means "push next, `1^(2 a + 2)` on top". -/
def back : List Nat → Option Nat → List Nat → Option (List Nat)
  | [], _, _ => none
  | [q], none, s => (mrg q 0 s).map fun p => p.1 :: p.2
  | [q], some a, s => some (List.replicate (q + 1) 0 ++ a :: s)
  | q :: q' :: l, none, s => (mrg q 0 s).bind fun p => back (q' :: l) (some (p.1 - 1)) p.2
  | q :: q' :: l, some a, s => back (q' :: l) none (List.replicate (q + 1) 0 ++ a :: s)

/-- One sweep on words; `none` if the stack runs empty (or the word has only single 1s). -/
def sweep (x : List Nat) : Option (List Nat) :=
  back (conj 0 [] x).2 none (List.replicate ((conj 0 [] x).1 + 2) 0)

def pcfg (l : List Nat) : Option Nat → List Nat → Config
  | none, s => ccfg l s
  | some a, s => ecfg l (a + 1) s

theorem back_run : ∀ (l : List Nat) (p : Option Nat) (s y : List Nat), back l p s = some y → Rch (pcfg l p s) (start y)
  | [], p, s, y, h => by simp [back] at h
  | [q], none, s, y, h => by
    simp only [back, Option.map_eq_some_iff] at h
    obtain ⟨⟨a, t⟩, h1, h2⟩ := h
    subst h2; exact merge_edge q s a t h1
  | [q], some a, s, y, h => by
    simp only [back, Option.some.injEq] at h
    subst h; exact push_edge q a s
  | q :: q' :: l, none, s, y, h => by
    simp only [back, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, t⟩, h1, h2⟩ := h
    obtain ⟨a', rfl⟩ := mrg_pos _ _ _ _ _ h1
    exact (merge_inner q q' l s _ t h1).trans (back_run (q' :: l) (some a') t y h2)
  | q :: q' :: l, some a, s, y, h => by
    simp only [back] at h
    exact (push_inner q q' l a s).trans (back_run (q' :: l) none _ y h)

/-- **One sweep.** If the stack does not run empty, the machine goes from the word `x` to the word `sweep x`. -/
theorem sweep_run {x y : List Nat} (h : sweep x = some y) : ∃ n, steps (n + 1) (start x) = some (start y) := by
  have h0 : steps 3 (start x) = some (rcfg 0 [] x) := rfl
  have h1 := right_run x 0 []
  unfold sweep at h
  revert h h1
  generalize conj 0 [] x = p
  obtain ⟨c, l⟩ := p
  intro h h1
  cases l with
  | nil => simp [back] at h
  | cons q l =>
    obtain ⟨n, hn⟩ := h1.trans ((turn c q l).trans (back_run (q :: l) none _ y h))
    exact ⟨n + 2, steps_congr trans (by omega) (steps_seq trans h0 hn)⟩

/-- `n` sweeps. -/
def iter : Nat → List Nat → Option (List Nat)
  | 0, x => some x
  | n + 1, x => (iter n x).bind sweep

theorem iter_run (x : List Nat) : ∀ (n : Nat) (y : List Nat), iter n x = some y →
    ∃ m, n ≤ m ∧ steps m (start x) = some (start y)
  | 0, y, h => by simp only [iter, Option.some.injEq] at h; subst h; exact ⟨0, Nat.le_refl _, rfl⟩
  | n + 1, y, h => by
    simp only [iter, Option.bind_eq_some_iff] at h
    obtain ⟨z, h1, h2⟩ := h
    obtain ⟨m, hm, e⟩ := iter_run x n z h1
    obtain ⟨k, e'⟩ := sweep_run h2
    exact ⟨m + (k + 1), by omega, steps_seq trans e e'⟩

/-- The word of the real run after its first sweeps: blocks 1 1 7 7 7 1. -/
def w0 : List Nat := [0, 0, 3, 3, 3, 0]

def w0fin : FCfg St :=
  ⟨[], [false, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true], .A⟩

theorem init_w0 : steps 603 init = some (start w0) := by
  have h : TM.fsteps trans 603 (FCfg.blank .A) = some w0fin := by decide +kernel
  have e : w0fin.toCfg = start w0 := by
    have h1 : start w0 = ⟨blank, app w0fin.r (cons false blank), .A⟩ := rfl
    rw [h1, cons_false_blank]; rfl
  rw [← e]; exact blank_reaches trans h

/-- **If the stack never runs empty, the machine never halts from blank tape.** -/
theorem not_halts_of_iter (h : ∀ n, iter n w0 ≠ none) : ¬ HaltsFromBlank := by
  refine not_halts_of_forall trans
    (forall_of_unbounded trans (fun m => ∃ c', steps m init = some c') (fun n => ?_) (fun _ h => h))
  cases e : iter n w0 with
  | none => exact absurd e (h n)
  | some y =>
    obtain ⟨m, hm, hy⟩ := iter_run w0 n y e
    exact ⟨603 + m, by omega, _, steps_seq trans init_w0 hy⟩

/-- 100 sweeps of the real run do not empty the stack (kernel check of the map). -/
theorem iter_100 : (iter 100 w0).isSome = true := by decide +kernel

/-! ## An empty stack can halt, whatever the reserve

The reserve is the row of single 1s at the right end.  For every `T` there is a tape with a reserve of `T` that halts in its
first sweep: an inner row of `T + 2` single 1s asks the stack for more than it holds. -/

/-- The word `3 1^(T+2) 3 1^T` (blocks). -/
def bad (T : Nat) : List Nat := 1 :: (List.replicate (T + 2) 0 ++ 1 :: List.replicate T 0)

theorem conj_units (n c : Nat) (l x : List Nat) : conj c l (List.replicate n 0 ++ x) = conj (c + n) l x := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => show conj (c + 1) l (List.replicate n 0 ++ x) = _; rw [ih]; congr 1; omega

theorem conj_bad (T : Nat) : conj 0 [] (bad T) = (T, [T + 3, 1]) := by
  show conj 0 [1] (List.replicate (T + 2) 0 ++ 1 :: List.replicate T 0) = _
  rw [conj_units]
  show conj 0 [0 + (T + 2) + 1, 1] (List.replicate T 0) = _
  have h := conj_units T 0 [0 + (T + 2) + 1, 1] []
  rw [List.append_nil] at h
  rw [h]; show (0 + T, [0 + (T + 2) + 1, 1]) = _
  rw [Nat.zero_add, Nat.zero_add]

theorem use_units (L : Tape) : ∀ n k : Nat,
    Rch ⟨ones (2 * (n + 1)) L, ones (2 * k + 2) (cons false (encR (List.replicate n 0))), .D⟩
      ⟨ones 2 L, ones (2 * (k + 2 * n) + 2) (cons false blank), .D⟩
  | 0, k => ⟨0, rfl⟩
  | n + 1, k => by
    refine (round true k 0 (cons true (ones (2 * (n + 1)) L)) (List.replicate n 0)).trans (Rch.trans ⟨1, rfl⟩ ?_)
    have h := use_units L n (k + 0 + 2)
    rw [show 2 * (k + 0 + 2 + 2 * n) + 2 = 2 * (k + 2 * (n + 1)) + 2 from by omega] at h
    exact h

/-- What is left of the dry row. -/
abbrev Lw : Tape := cons false (ones 4 blank)

theorem zig : ∀ (m : Nat) (R : Tape), ∃ R', Rch
    ⟨cons false (rep (2 * m) [false, true] (cons false Lw)), app [true, false, true, false, true] R, .B⟩
    ⟨cons false (cons false Lw), app [true, false, true, false, true] R', .B⟩
  | 0, R => ⟨R, 0, rfl⟩
  | m + 1, R => by
    obtain ⟨R', h⟩ := zig m (app [true, true, false, true] R)
    exact ⟨R', Rch.trans ⟨10, rfl⟩ h⟩

theorem Rch.halts {a b : Config} (h : Rch a b) (h' : Halts H2968.trans b) : Halts H2968.trans a := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, c, h1, h2⟩ := h'
  exact ⟨n + m, c, steps_seq H2968.trans h h1, h2⟩

/-- The dry end: the stack is empty and two 1s of the row are left. -/
theorem dry (n : Nat) : Halts trans ⟨ones 2 Lw, ones (2 * (2 * n) + 2) (cons false blank), .D⟩ := by
  have h0 : steps 1 ⟨ones 2 Lw, ones (2 * (2 * n) + 2) (cons false blank), .D⟩ =
      some ⟨cons false (ones 2 Lw), ones (2 * (2 * n) + 1) (cons false blank), .B⟩ := rfl
  have h1 := bsweep (2 * n) (cons false (ones 2 Lw)) (cons true (cons false blank))
  rw [ones_two, ones_cons] at h1
  have h2 : steps 2 ⟨rep (2 * n) [false, true] (cons false (ones 2 Lw)), cons true (cons false blank), .B⟩ =
      some ⟨rep (2 * n) [false, true] (cons false (ones 2 Lw)), cons true (cons true blank), .E⟩ := rfl
  have h3 := efill (2 * n) (cons false (ones 2 Lw)) (cons true blank)
  rw [ones_two, ones_cons] at h3
  have h4 : steps 4 ⟨cons false (ones 2 Lw), cons true (cons true (ones (2 * (2 * n)) blank)), .E⟩ =
      some ⟨cons false Lw, ones 4 (ones (2 * (2 * n)) blank), .B⟩ := rfl
  rw [ones_add, show 4 + 2 * (2 * n) = 2 * (2 * n + 2) from by omega] at h4
  have h5 := bsweep (2 * n + 2) (cons false Lw) blank
  rw [ones_two] at h5
  have h6 : steps 9 ⟨rep (2 * n + 2) [false, true] (cons false Lw), blank, .B⟩ =
      some ⟨cons false (rep (2 * n) [false, true] (cons false Lw)), app [true, false, true, false, true] (tail blank), .B⟩ := rfl
  obtain ⟨R', h7⟩ := zig n (tail blank)
  refine Rch.halts ⟨_, steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3
    (steps_seq trans h4 (steps_seq trans h5 h6)))))⟩ (h7.halts ?_)
  exact ⟨8, _, rfl, rfl⟩

theorem dry_enter (q : Nat) (s : List Nat) : Rch (ccfg [q, 1] s) ⟨ones (2 * q) Lw, ones 2 (cons false (encR s)), .D⟩ :=
  ⟨1, rfl⟩

theorem enter (x : List Nat) : Rch (start x) (rcfg 0 [] x) := ⟨3, rfl⟩

theorem dry_row (n : Nat) : Halts H2968.trans (ccfg [n + 1, 1] (List.replicate n 0)) := by
  have h := use_units Lw n 0
  rw [show 0 + 2 * n = 2 * n from Nat.zero_add _] at h
  exact ((dry_enter (n + 1) _).trans h).halts (dry n)

/-- **For every reserve `T` the word `3 1^(T+2) 3 1^T` halts within one sweep.** -/
theorem bad_halts (T : Nat) : Halts trans (start (bad T)) := by
  have h1 := (enter (bad T)).trans (right_run (bad T) 0 [])
  rw [conj_bad] at h1
  exact (h1.trans (turn T (T + 3) [1])).halts (dry_row (T + 2))

end H2968

#print axioms H2968.sweep_run
#print axioms H2968.not_halts_of_iter
#print axioms H2968.bad_halts
