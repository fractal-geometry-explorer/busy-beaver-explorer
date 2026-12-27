import Cursor

/-!
# Tapes of the cursor core as lists of tokens

A side of the tape is a list of tokens, nearest first: a cell `0` or `1`, a run `(01)^n`, or `k` copies of a pattern of
separated runs.  `den b ts` is the tape that the list describes in front of the tape `b`.  The functions that put a
cell, a run or a block in front of a list, or take a cell off it, keep the lists short (they join runs, and gather
repeated patterns of 2 or 4 runs); each comes with the theorem that the tape is the right one.
-/

namespace Cursor

set_option linter.unusedSectionVars false

open TM

/-- A piece of tape: the cell 0, the cell 1, the run `(01)^n`, or `k` times the runs `p`, each after a separator. -/
inductive Tok where
  | o | i
  | r (n : Nat)
  | c (p : List Nat) (k : Nat)
  deriving DecidableEq, Repr

/-- `k` copies of the list `p`. -/
def blk (p : List Nat) (k : Nat) : List Nat := (List.replicate k p).flatten

def one : Tok → Tape → Tape
  | .o, X => cons false X
  | .i, X => cons true X
  | .r n, X => run n X
  | .c p k, X => Ch (blk p k) X

/-- The tape described by a list of tokens in front of `b`. -/
def den (b : Tape) : List Tok → Tape
  | [] => b
  | t :: ts => one t (den b ts)

theorem blk_one (p : List Nat) : blk p 1 = p := by simp [blk]
theorem blk_succ (p : List Nat) (k : Nat) : blk p (k + 1) = p ++ blk p k := by simp [blk, List.replicate_succ]
theorem blk_add (p : List Nat) (j k : Nat) : blk p (j + k) = blk p j ++ blk p k := by
  simp [blk, ← List.replicate_append_replicate]
theorem Ch_app (xs ys : List Nat) (X : Tape) : Ch (xs ++ ys) X = Ch xs (Ch ys X) := sq_append ..

/-- A run in front. -/
def pushR (n : Nat) : List Tok → List Tok
  | .r m :: ts => .r (n + m) :: ts
  | ts => if n = 0 then ts else .r n :: ts

theorem den_pushR (b : Tape) (n : Nat) (ts : List Tok) : den b (pushR n ts) = run n (den b ts) := by
  unfold pushR
  split
  · simp only [den, one]; exact rep_add ..
  · split
    · subst n; rfl
    · rfl

/-- The first `q` tokens as single runs. -/
def singles : Nat → List Tok → Option (List Nat × List Tok)
  | 0, ts => some ([], ts)
  | q + 1, .c [x] 1 :: ts =>
    match singles q ts with
    | some (s, t) => some (x :: s, t)
    | none => none
  | _ + 1, _ => none

theorem den_singles (b : Tape) : ∀ (q : Nat) (ts : List Tok) (s : List Nat) (t : List Tok),
    singles q ts = some (s, t) → den b ts = Ch s (den b t) := by
  intro q ts
  fun_induction singles q ts with
  | case1 ts => intro s t h; cases h; rfl
  | case2 q x ts s' t' hs ih => intro s t h; cases h; simp only [den, one, blk_one, ih _ _ hs]; rfl
  | case3 => intro s t h; cases h
  | case4 => intro s t h; cases h

/-- Gather the first `q` single runs with an equal pattern behind them. -/
def fold1 (q : Nat) (ts : List Tok) : List Tok :=
  match singles q ts with
  | none => ts
  | some (s, t) =>
    match t with
    | .c p k :: u =>
      if p = s then .c p (k + 1) :: u else
      match singles q t with
      | none => ts
      | some (s', u) => if s' = s then .c s 2 :: u else ts
    | _ => ts

theorem den_fold1 (b : Tape) (q : Nat) (ts : List Tok) : den b (fold1 q ts) = den b ts := by
  unfold fold1
  split
  · rfl
  · rename_i s t h
    have e := den_singles b _ _ _ _ h
    split
    · split
      · rename_i hp; subst hp
        rw [e]; simp only [den, one, blk_succ, Ch_app]
      · split
        · rfl
        · rename_i h'
          have e' := den_singles b _ _ _ _ h'
          split
          · rename_i hs; subst hs
            rw [e, e']; simp only [den, one, show (2 : Nat) = 1 + 1 from rfl, blk_succ, Ch_app]
            simp [blk]
          · rfl
    · rfl

/-- `k` copies of a pattern in front. -/
def pushC (p : List Nat) (k : Nat) (ts : List Tok) : List Tok :=
  if k = 0 then ts else
  match ts with
  | .c p' k' :: u =>
    if p' = p then .c p (k + k') :: u
    else if k = 1 ∧ p.length = 1 then fold1 4 (fold1 2 (.c p k :: ts)) else .c p k :: ts
  | _ => .c p k :: ts

theorem den_pushC (b : Tape) (p : List Nat) (k : Nat) (ts : List Tok) :
    den b (pushC p k ts) = Ch (blk p k) (den b ts) := by
  unfold pushC
  split
  · subst k; rfl
  split
  · split
    · rename_i h; subst h; simp only [den, one, blk_add, Ch_app]
    · split
      · rw [den_fold1, den_fold1]; rfl
      · rfl
  · rfl

/-- A cell 0 in front. -/
def bit0 : List Tok → List Tok
  | .i :: ts => pushR 1 ts
  | .r 1 :: .i :: .o :: .r n :: ts => pushC [n] 1 ts
  | ts => .o :: ts

theorem den_bit0 (b : Tape) (ts : List Tok) : den b (bit0 ts) = cons false (den b ts) := by
  unfold bit0
  split
  · rw [den_pushR]; rfl
  · rw [den_pushC]; rfl
  · rfl

/-- A cell 0 in front of a list that ends in blank tape. -/
def bitB : List Tok → List Tok
  | [] => []
  | ts => bit0 ts

theorem den_bitB (ts : List Tok) : den blank (bitB ts) = cons false (den blank ts) := by
  unfold bitB
  split
  · exact cons_false_blank.symm
  · exact den_bit0 ..

/-- Any cell in front. -/
def bitR (w : Bool) (ts : List Tok) : List Tok := if w then .i :: ts else bitB ts

theorem den_bitR (w : Bool) (ts : List Tok) : den blank (bitR w ts) = cons w (den blank ts) := by
  cases w
  · exact den_bitB ts
  · rfl

/-- A separator and the first `a` pairs of a run in front. -/
def pushP (a : Nat) : List Tok → List Tok
  | .r n :: ts => pushC [a + n] 1 ts
  | ts => pushC [a] 1 ts

theorem den_pushP (b : Tape) (a : Nat) (ts : List Tok) : den b (pushP a ts) = P a (den b ts) := by
  unfold pushP
  split
  · rw [den_pushC, blk_one]; simp only [Ch, sq_cons, sq_nil, den, one, P, run, rep_add]
  · rw [den_pushC, blk_one]; rfl

/-- `k` copies of a pattern as a token (nothing if there are none). -/
def cop (p : List Nat) (k : Nat) (ts : List Tok) : List Tok := if k = 0 then ts else .c p k :: ts

theorem den_cop (b : Tape) (p : List Nat) (k : Nat) (ts : List Tok) :
    den b (cop p k ts) = Ch (blk p k) (den b ts) := by
  unfold cop; split
  · subst k; rfl
  · rfl

/-- A list of runs as single tokens. -/
def sing (p : List Nat) (ts : List Tok) : List Tok := p.foldr (fun x t => .c [x] 1 :: t) ts

theorem den_sing (b : Tape) (p : List Nat) (ts : List Tok) : den b (sing p ts) = Ch p (den b ts) := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [sing, List.foldr_cons, den, one, blk_one] at ih ⊢; rw [ih]; rfl

/-- Take the first cell off. -/
def popc : List Tok → Option (Bool × List Tok)
  | [] => none
  | .o :: ts => some (false, ts)
  | .i :: ts => some (true, ts)
  | .r n :: ts => if n = 0 then none else some (false, .i :: pushR (n - 1) ts)
  | .c (x :: p) k :: ts =>
    if k = 0 then none else some (false, .r 1 :: .i :: .o :: pushR x (sing p (cop (x :: p) (k - 1) ts)))
  | .c [] _ :: _ => none

theorem den_popc (b : Tape) (ts ts' : List Tok) (x : Bool) (h : popc ts = some (x, ts')) :
    den b ts = cons x (den b ts') := by
  unfold popc at h
  split at h
  · cases h
  · cases h; rfl
  · cases h; rfl
  · rename_i n ts
    split at h
    · cases h
    · cases h
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp only [den, one, Nat.add_sub_cancel, den_pushR]; rfl
  · rename_i y p k ts
    split at h
    · cases h
    · cases h
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [den, one, Nat.add_sub_cancel, den_pushR, den_sing, den_cop, blk_succ, Ch_app]; rfl
  · cases h

/-- Take the first cell off a list that ends in blank tape. -/
def popB : List Tok → Option (Bool × List Tok)
  | [] => some (false, [])
  | ts => popc ts

theorem den_popB (ts ts' : List Tok) (x : Bool) (h : popB ts = some (x, ts')) :
    den blank ts = cons x (den blank ts') := by
  unfold popB at h
  split at h
  · cases h; exact cons_false_blank.symm
  · exact den_popc _ _ _ _ h

/-! ## Chains of blocks -/

/-- The runs of a list of blocks. -/
def flat : List (List Nat × Nat) → List Nat
  | [] => []
  | b :: bs => blk b.1 b.2 ++ flat bs

theorem flat_append (xs ys : List (List Nat × Nat)) : flat (xs ++ ys) = flat xs ++ flat ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [flat, ih]

/-- Split off the blocks in front whose runs have at least two pairs. -/
def split : List Tok → List (List Nat × Nat) × List Tok
  | .c p k :: ts =>
    if p.all (2 ≤ ·) then
      let r := split ts
      ((p, k) :: r.1, r.2)
    else ([], .c p k :: ts)
  | ts => ([], ts)

theorem mem_blk {p : List Nat} {k x : Nat} (h : x ∈ blk p k) : x ∈ p := by
  simp only [blk, List.mem_flatten, List.mem_replicate] at h
  obtain ⟨l, ⟨_, rfl⟩, h⟩ := h; exact h

theorem den_split (b : Tape) (ts : List Tok) :
    den b ts = Ch (flat (split ts).1) (den b (split ts).2) ∧ ∀ x ∈ flat (split ts).1, 2 ≤ x := by
  fun_induction split ts with
  | case1 p k ts h r ih =>
    refine ⟨?_, ?_⟩
    · simp only [den, one, flat, Ch_app]; rw [ih.1]
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have := List.all_eq_true.mp h x (mem_blk hx); simpa using this
      · exact ih.2 x hx
  | case2 => exact ⟨rfl, by simp [flat]⟩
  | case3 => exact ⟨rfl, by simp [flat]⟩

/-- The blocks put back. -/
def unsplit : List (List Nat × Nat) → List Tok → List Tok
  | [], ts => ts
  | b :: bs, ts => pushC b.1 b.2 (unsplit bs ts)

theorem den_unsplit (b : Tape) (xs : List (List Nat × Nat)) (ts : List Tok) :
    den b (unsplit xs ts) = Ch (flat xs) (den b ts) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [unsplit, den_pushC, ih, flat, Ch_app]

/-- The last run taken off. -/
def peel (xs : List (List Nat × Nat)) : Option (List (List Nat × Nat) × Nat) :=
  match xs.getLast? with
  | none => none
  | some (p, k) =>
    match p.getLast? with
    | none => none
    | some a =>
      if k = 0 then none else
      some (xs.dropLast ++ (if k = 1 then [] else [(p, k - 1)]) ++ (if p.length = 1 then [] else [(p.dropLast, 1)]), a)

theorem flat_peel (xs ys : List (List Nat × Nat)) (a : Nat) (h : peel xs = some (ys, a)) :
    flat xs = flat ys ++ [a] := by
  unfold peel at h
  split at h
  · cases h
  · rename_i p k hx
    split at h
    · cases h
    · rename_i a' ha
      split at h
      · cases h
      · cases h
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have e1 : xs = xs.dropLast ++ [(p, k + 1)] := by
          obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.mp hx; simp
        have e2 : p = p.dropLast ++ [a] := by
          obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.mp ha; simp
        have e3 : flat (if k + 1 = 1 then [] else [(p, k + 1 - 1)]) = blk p k := by
          split
          · have : k = 0 := by omega
            subst this; rfl
          · simp [flat]
        have e4 : flat (if p.length = 1 then [] else [(p.dropLast, 1)]) = p.dropLast := by
          split
          · rename_i hl
            obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hl; rfl
          · simp [flat, blk_one]
        rw [flat_append, flat_append, e3, e4]
        conv => lhs; rw [e1]
        rw [flat_append]
        simp only [flat, List.append_nil, List.append_assoc]
        rw [blk_add, blk_one, ← e2]

end Cursor
