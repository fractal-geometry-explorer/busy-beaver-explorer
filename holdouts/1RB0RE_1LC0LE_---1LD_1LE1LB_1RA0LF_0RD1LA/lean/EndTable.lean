import Endings

/-!
# The table of endings

`covers J tab` says that `tab` has a row for each of the seven fronts and each remainder mod 12, for the junk `J` behind the
ones.  `phase_of` makes one theorem of it, for every block of ones and every number of words.  The two tables here are for a
list `X` that counts passes, right behind the ones or behind a barrier `6 10` (`phase`).  The rows are written by
`py/endings.py`; `Junk.lean` has the other kinds of junk.
-/

namespace H39050.Endings

open TM Lists Fast Phases

/-- What stands in front of the two empty blocks: nothing, or words, a separator and the words left over. -/
inductive Front where
  | rebuild | ends (four2 : Bool) (i : Nat)

def Front.its (h : Nat) : Front → List It
  | .rebuild => []
  | .ends d i => ns h 6 ++ .W .k :: ((if d then [.n 4, .n 4] else [.n 4]) ++ ns i 6)

/-- The same as numbers, with K words. -/
def Front.list (K : Nat) : Front → List Nat
  | .rebuild => []
  | .ends d i => w K ++ ((if d then [4, 4] else [4]) ++ w i)

def fronts : List Front := [.rebuild, .ends false 0, .ends false 1, .ends false 2, .ends true 0, .ends true 1, .ends true 2]

def begins (f : Front) (J : List It) (h c : Nat) : List It := f.its h ++ .n 0 :: .n 0 :: .B c :: J

/-- One row: from `h` single words, `12 q` extra ones and any remainder to the next visit with `p`, in `a + b j` passes over `X`. -/
structure Turn where
  h : Nat
  q : Nat
  p : List It
  a : Nat
  b : Nat

/-- The rows are right, by calculation. -/
def covers (e : Bool) (J : List It) (Q A B : Nat) (tab : List Turn) : Bool :=
  (List.range 7).all fun i => (List.range 12).all fun s =>
    match tab[12 * i + s]? with
    | none => false
    | some r => decide (r.h ≤ 4) && decide (r.q < Q) && decide (r.a ≤ A) && decide (r.b ≤ B) &&
        play e 3000 (begins (fronts.getD i .rebuild) J r.h (12 * r.q + s)) == some (r.p, r.a, r.b)

theorem den_append (v : Env) (t : List Nat) (l m : List It) : den v t (l ++ m) = den v (den v t m) l := by
  induction l with
  | nil => rfl
  | cons a s ih => simp only [List.cons_append, den, ih]

theorem begins_den (v : Env) (h c : Nat) (f : Front) (J : List It) (t : List Nat) :
    den v t (begins f J h c) = f.list (h + v.k) ++ 0 :: 0 :: (6 * (2 * v.j + 3) + c) :: den v t J := by
  rw [begins, den_append]
  simp only [den, It.den, List.cons_append, List.nil_append]
  cases f with
  | rebuild => rfl
  | ends d i =>
    simp only [Front.its, Front.list]
    rw [den_ns]
    simp only [den, It.den]
    rw [den_append, show ns i 6 = ns i 6 ++ [] by simp, den_ns,
      show w (h + v.k) = List.replicate h 6 ++ List.replicate v.k 6 from List.replicate_append_replicate.symm]
    cases d <;> simp only [den, w, List.append_assoc] <;> rfl

/-- **One table is a theorem for every size**: N ones after two empty blocks, behind one of the seven fronts with K words. -/
theorem phase_of {e : Bool} {J : List It} {Q A B : Nat} {tab : List Turn} (hc : covers e J Q A B tab = true) {f : Front} (hf : f ∈ fronts)
    {N K : Nat} (hN : 12 * Q + 12 ≤ N) (hK : 4 ≤ K) {X : Nat → List Nat} {M : Nat} (hX : e = true → Far X M)
    (he : e = false → ∀ n, X n = []) (hM : A + B * (N / 12 - 1) ≤ M) (c i y : Nat) :
    ∃ r ∈ tab, ∃ v : Env, v.c = c ∧ v.i = i ∧ v.y = y ∧ r.a + r.b * v.j ≤ A + B * (N / 12 - 1) ∧
      Gos (home (f.list K ++ 0 :: 0 :: N :: den v (X 0) J)) (home (den v (X (r.a + r.b * v.j)) r.p)) := by
  obtain ⟨g, hg, rfl⟩ := List.mem_iff_getElem.1 hf
  have h := List.all_eq_true.1 (List.all_eq_true.1 hc g (List.mem_range.2 hg)) ((N - 18) % 12) (List.mem_range.2 (by omega))
  split at h
  · cases h
  · rename_i r hr
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some] at h5
    have hc : r.a + r.b * ((N - 18) / 12 - r.q) ≤ A + B * (N / 12 - 1) :=
      Nat.add_le_add h3 (Nat.mul_le_mul h4 (by omega))
    refine ⟨r, List.mem_of_getElem? hr, ⟨(N - 18) / 12 - r.q, K - r.h, c, i, y⟩, rfl, rfl, rfl, hc, ?_⟩
    have := ending (v := ⟨(N - 18) / 12 - r.q, K - r.h, c, i, y⟩) hX he h5 (Nat.le_trans hc hM)
    rwa [begins_den, show r.h + (K - r.h) = K by omega,
      show 6 * (2 * ((N - 18) / 12 - r.q) + 3) + (12 * r.q + (N - 18) % 12) = N by omega] at this

/-- The front of `X`: nothing, or a barrier. -/
def barL (b : Bool) : List Nat := if b then [6, 10] else []
def bar (b : Bool) : List It := if b then [.n 6, .n 10] else []

def plain : List Turn := [
  ⟨0, 1, [.n 6, .n 4, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 5, 1⟩,
  ⟨0, 1, [.n 0, .n 0, .n 5, .n 6, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 5, 1⟩,
  ⟨0, 1, [.n 6, .n 4, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 12, 1⟩,
  ⟨0, 1, [.n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 14, 1⟩,
  ⟨0, 1, [.n 6, .n 4, .n 4, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 5, 1⟩,
  ⟨0, 1, [.n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 8, 1⟩,
  ⟨0, 1, [.n 6, .n 4, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 5, 1⟩,
  ⟨0, 1, [.n 0, .n 0, .n 10, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 10, 1⟩,
  ⟨0, 1, [.n 4, .n 8, .n 5, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 7, 1⟩,
  ⟨0, 1, [.n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 9, 1⟩,
  ⟨0, 1, [.n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 8, 1⟩,
  ⟨0, 1, [.n 0, .n 0, .n 20, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 6, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 0, .n 0, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.W .k, .n 0, .n 0, .n 15, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨3, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 10, 1⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 4, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨4, 1, [.n 6, .n 6, .W .k, .n 4, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 13, 1⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 6, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 0, .n 0, .n 5, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.W .k, .n 0, .n 0, .n 15, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨4, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 15, 1⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 4, .n 5, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨3, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 9, 1⟩,
  ⟨3, 1, [.n 6, .W .k, .n 4, .n 6, .n 11, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 10, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 6, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 0, .n 0, .n 5, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 10, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨3, 1, [.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 12, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 4, .n 5, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 4, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 9, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 6, .n 5, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 0, .n 0, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 7, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 11, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 4, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 4, .n 5, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 4, .n 6, .n 11, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 5, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 7, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 8, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 4, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 4, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 8, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 7, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 4, .n 0, .n 0, .n 8, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 7, 1⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 6, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 5, 1⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 0, .n 0, .n 10, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 18, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 5, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 13, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 5, 1⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 6, .n 4, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 5, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W .k, .W (.d false)], 7, 1⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 5, 1⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 0, .n 0, .n 10, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 18, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 9, 1⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 7, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 15, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W .k, .W (.d false)], 6, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 5, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 0, .n 0, .n 10, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 13, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .n 6, .W .k, .n 4, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 7, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 6, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 0, .n 0, .n 10, .n 5, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 13, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 8, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 6, .n 4, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 7, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 10, .n 5, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 8, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .n 6, .W .k, .n 9, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 4, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W .k, .W (.d false)], 6, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 10, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 8, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 7, 1⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .n 6, .W .k, .n 9, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩]

def barrier : List Turn := [
  ⟨0, 1, [.n 6, .n 4, .n 0, .n 0, .n 5, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 20, .n 6, .n 6], 4, 0⟩,
  ⟨0, 1, [.n 0, .n 0, .n 5, .n 6, .n 5, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 20, .n 6, .n 6], 4, 0⟩,
  ⟨0, 1, [.n 6, .n 4, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 55, .n 6, .n 6], 4, 0⟩,
  ⟨0, 1, [.n 0, .n 0, .n 5, .W (.h false), .n 0, .n 0, .L 0 1 0 65, .n 6, .n 6], 4, 0⟩,
  ⟨0, 1, [.n 6, .n 4, .n 4, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 20, .n 6, .n 6], 4, 0⟩,
  ⟨0, 1, [.n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 35, .n 6, .n 6], 4, 0⟩,
  ⟨0, 1, [.n 6, .n 4, .n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 20, .n 6, .n 6], 4, 0⟩,
  ⟨0, 1, [.n 0, .n 0, .n 10, .n 0, .n 0, .n 5, .W (.h false), .n 0, .n 0, .L 0 1 0 45, .n 6, .n 6], 4, 0⟩,
  ⟨0, 1, [.n 4, .n 8, .n 5, .n 5, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 30, .n 6, .n 6], 4, 0⟩,
  ⟨0, 1, [.n 0, .n 0, .n 10, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 40, .n 6, .n 6], 4, 0⟩,
  ⟨0, 1, [.n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 35, .n 6, .n 6], 4, 0⟩,
  ⟨0, 1, [.n 0, .n 0, .n 20, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 6, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 0, .n 0, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.W .k, .n 0, .n 0, .n 15, .n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨3, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .W (.h false), .n 0, .n 0, .L 0 1 0 45, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 4, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨4, 2, [.n 6, .n 6, .W .k, .n 4, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .W (.h false), .n 0, .n 0, .L 0 1 0 65, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 6, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 0, .n 0, .n 5, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.W .k, .n 0, .n 0, .n 15, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨4, 2, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .W (.h false), .n 0, .n 0, .L 0 1 0 75, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 4, .n 5, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨3, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 10, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 40, .n 6, .n 6], 4, 0⟩,
  ⟨3, 1, [.n 6, .W .k, .n 4, .n 6, .n 11, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 45, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 6, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 0, .n 0, .n 5, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 10, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨3, 1, [.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .n 5, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 55, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 4, .n 5, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 4, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 40, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 6, .n 5, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 0, .n 0, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 30, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 50, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 4, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 4, .n 5, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 4, .n 6, .n 11, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 5, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 30, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 35, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 4, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 4, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 35, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 30, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 4, .n 0, .n 0, .n 8, .n 5, .n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 30, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 6, .n 0, .n 0, .n 5, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 20, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 0, .n 0, .n 10, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 18, .n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 20, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 13, .n 5, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 20, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 6, .n 4, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 20, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W .k, .W (.h false), .n 0, .n 0, .L 0 1 0 30, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 20, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 0, .n 0, .n 10, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 18, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 40, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .W .k, .n 0, .n 0, .n 15, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 30, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 15, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W .k, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 20, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 0, .n 0, .n 10, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 13, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .n 6, .W .k, .n 4, .n 5, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 30, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 6, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 0, .n 0, .n 10, .n 5, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 13, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 8, .n 5, .n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 10, .n 6, .n 4, .n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 30, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 10, .n 5, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 8, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .n 6, .W .k, .n 9, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 4, .n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W .k, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 10, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .W .k, .n 0, .n 0, .n 8, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 30, .n 6, .n 6], 4, 0⟩,
  ⟨2, 1, [.n 6, .n 6, .n 6, .n 6, .W .k, .n 9, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩]

set_option maxRecDepth 1000000 in
theorem plain_covers : covers true [] 5 15 1 plain = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem barrier_covers : covers true [.n 6, .n 10] 5 15 1 barrier = true := by decide +kernel

def rows (b : Bool) : List Turn := if b then barrier else plain

theorem rows_cover : ∀ b, covers true (bar b) 5 15 1 (rows b) = true
  | false => plain_covers
  | true => barrier_covers

/-- **Every ending.** N ≥ 72 ones after two empty blocks, behind one of the seven fronts with K ≥ 4 words, in front of any list
`X` or of a barrier and `X`: the next visit of the left end is given by a row of the table, after at most N/12 + 14 passes. -/
theorem phase {f : Front} (hf : f ∈ fronts) (b : Bool) {N K : Nat} (hN : 72 ≤ N) (hK : 4 ≤ K) {X : Nat → List Nat} {M : Nat}
    (hX : Far X M) (hM : N / 12 + 14 ≤ M) :
    ∃ r ∈ rows b, ∃ v : Env, r.a + r.b * v.j ≤ N / 12 + 14 ∧
      Gos (home (f.list K ++ 0 :: 0 :: N :: (barL b ++ X 0))) (home (den v (X (r.a + r.b * v.j)) r.p)) := by
  obtain ⟨r, hr, v, _, _, _, h1, h2⟩ := phase_of (rows_cover b) hf (by omega) hK (fun _ => hX) (fun h => by cases h)
    (show 15 + 1 * (N / 12 - 1) ≤ M by omega) 0 0 0
  refine ⟨r, hr, v, by omega, ?_⟩
  rwa [show den v (X 0) (bar b) = barL b ++ X 0 by cases b <;> rfl] at h2

/-- The most useful case: behind the ones stands a list of words with any separators, C words at its far end, and any `r`. -/
theorem phase_lev {f : Front} (hf : f ∈ fronts) (b : Bool) {N K C : Nat} (hN : 72 ≤ N) (hK : 4 ≤ K) (hC : N / 12 + 14 ≤ C)
    (s : List (Nat × Nat)) (d : Nat) (r : List Nat) :
    ∃ e ∈ rows b, ∃ v : Env, Gos (home (f.list K ++ 0 :: 0 :: N :: (barL b ++ lev s C (d :: r))))
      (home (den v (lev s (C - (e.a + e.b * v.j)) ((d + 5 * (e.a + e.b * v.j)) :: r)) e.p)) := by
  have ⟨e, he, v, _, h⟩ := phase hf b hN hK (far_lev s C (d :: r)) hC
  refine ⟨e, he, v, ?_⟩
  simpa only [bump, hd, List.tail_cons, Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.add_comm (5 * _) d] using h

end H39050.Endings
