import EndTable

/-!
# Junk behind the ones

What stands between the block of N ones and the next block of words is a short list of numbers, the junk.  A `Kind` of junk is
some fixed numbers, then perhaps a row of m pieces (m of any size, with a fixed parity), and then the next block: at least three
words, two empty blocks, any number D and any list R; or else some last numbers and blank tape.  No pass gets behind D, so the
next visit is known for blocks of every size (`phase_junk`).  `Junk1.lean` to `Junk4.lean` have the tables, `Junk.lean` the list.
-/

namespace H39050.Endings

open TM Lists Fast Phases

/-- `five = some g`: a row of g + 2 pieces or 2, 4, … more; `tail = none`: the next block follows. -/
structure Kind where
  pre : List Nat
  five : Option Nat
  tail : Option (List Nat)

def tailIts : Option (List Nat) → List It
  | none => [.n 6, .n 6, .n 6, .W .c, .n 0, .n 0, .L 1 0 0 0]
  | some T => T.map .n

def fiveIts : Option Nat → List It
  | none => []
  | some g => ns g 5 ++ [.F true]

def Kind.its (κ : Kind) : List It := κ.pre.map .n ++ (fiveIts κ.five ++ tailIts κ.tail)

def tailList (C D : Nat) (R : List Nat) : Option (List Nat) → List Nat
  | none => w C ++ 0 :: 0 :: D :: R
  | some T => T

def fiveList (m : Nat) : Option Nat → List Nat
  | none => []
  | some _ => List.replicate m 5

/-- The junk with m pieces, and behind it C words, D ones and R. -/
def Kind.list (κ : Kind) (m C D : Nat) (R : List Nat) : List Nat := κ.pre ++ (fiveList m κ.five ++ tailList C D R κ.tail)

/-- What the calculation never reaches. -/
def Kind.rest (κ : Kind) (R : List Nat) : List Nat := match κ.tail with | none => R | some _ => []

def Kind.fits (κ : Kind) (m C : Nat) : Prop :=
  (∀ g, κ.five = some g → g + 2 ≤ m ∧ m % 2 = g % 2) ∧ (κ.tail = none → 3 ≤ C)

theorem den_map (v : Env) (t : List Nat) : ∀ l : List Nat, den v t (l.map .n) = l ++ t
  | [] => rfl
  | a :: l => congrArg (a :: ·) (den_map v t l)

theorem Kind.den {κ : Kind} {m C : Nat} (h : κ.fits m C) (D : Nat) (R : List Nat) (v : Env) (hc : v.c = C - 3)
    (hi : v.i = (m - 2) / 2 - κ.five.getD 0 / 2) (hy : v.y = D) : Endings.den v (κ.rest R) κ.its = κ.list m C D R := by
  obtain ⟨pre, five, tail⟩ := κ
  have e1 : Endings.den v (Kind.rest ⟨pre, five, tail⟩ R) (tailIts tail) = tailList C D R tail := by
    cases tail with
    | none =>
      have h3 : 3 ≤ C := h.2 rfl
      show 6 :: 6 :: 6 :: (w v.c ++ 0 :: 0 :: (1 * v.y + 5 * (0 * v.j + 0 * v.i) + 0) :: R) = _
      rw [hc, hy, show 1 * D + 5 * (0 * v.j + 0 * v.i) + 0 = D by omega]
      show w (C - 3 + 3) ++ _ = _
      rw [Nat.sub_add_cancel h3]; rfl
    | some T => simp only [Kind.rest, tailIts, tailList, den_map, List.append_nil]
  simp only [Kind.its, Kind.list]
  rw [den_append, den_map, den_append, e1]
  congr 1
  cases five with
  | none => rfl
  | some g =>
    have ⟨h1, h2⟩ := h.1 g rfl
    simp only [Option.getD_some] at hi
    simp only [fiveIts, fiveList, den_ns, Endings.den, It.den, Env.var]
    rw [← List.append_assoc, List.replicate_append_replicate, hi, show g + (2 * ((m - 2) / 2 - g / 2) + 2) = m by omega]

/-- **The next visit for one kind of junk**, for every number N of ones, K of words in front, m of pieces, C of words and D of
ones behind, and any list R. -/
theorem phase_kind {κ : Kind} {Q : Nat} {tab : List Turn} (hc : covers κ.tail.isNone κ.its Q 0 0 tab = true) {f : Front}
    (hf : f ∈ fronts) {N K m C : Nat} (hN : 12 * Q + 12 ≤ N) (hK : 4 ≤ K) (h : κ.fits m C) (D : Nat) (R : List Nat) :
    ∃ r ∈ tab, ∃ v : Env, v.c = C - 3 ∧ v.i = (m - 2) / 2 - κ.five.getD 0 / 2 ∧ v.y = D ∧
      Gos (home (f.list K ++ 0 :: 0 :: N :: κ.list m C D R)) (home (den v (κ.rest R) r.p)) := by
  obtain ⟨r, hr, v, h1, h2, h3, _, h5⟩ := phase_of (X := fun _ => κ.rest R) (M := 0) hc hf hN hK
    (fun _ n hn => absurd hn (Nat.not_lt_zero n))
    (fun he _ => by
      unfold Kind.rest
      split
      · rename_i ht; rw [ht] at he; cases he
      · rfl)
    (by omega) (C - 3) ((m - 2) / 2 - κ.five.getD 0 / 2) D
  rw [Kind.den h D R v h1 h2 h3] at h5
  exact ⟨r, hr, v, h1, h2, h3, h5⟩

end H39050.Endings
