import Arith.Last
import Arith.Pstep

/-! # The first blocks, exactly

A long climb is kept as one piece: its level, length, and the total and the counter at its start.  The total after it has a closed form
(`climb_total`).  So a few moves give the exact values of hundreds of millions of blocks. -/

namespace H97509

theorem climb_total (M : Nat) : ∀ k S j, 1 ≤ j →
    49 * (S + (climb M k S j).sum) + 21 * (j + 2*k) + 7 * (2 * v (M+2) + v (M+1)) = 8^k * (49 * S + 21 * j + 7 * (2 * v (M+2) + v (M+1)) - 1) + 1
  | 0, S, j, hj => by simp [climb]; omega
  | k+1, S, j, hj => by
    have h := climb_total M k (S + cb1 M S j + cb2 M S j) (j+2) (by omega)
    have hv : 2 ≤ v (M+2) := by rw [v_two]; omega
    rw [show 49 * (S + cb1 M S j + cb2 M S j) + 21 * (j+2) + 7 * (2 * v (M+2) + v (M+1)) - 1 = 8 * (49 * S + 21 * j + 7 * (2 * v (M+2) + v (M+1)) - 1)
      by unfold cb1 cb2; omega] at h
    simp only [climb, List.sum_cons]
    rw [Nat.pow_succ, Nat.mul_assoc, ← h]
    omega

/-- the total after `k` turns -/
def ctot (M k S j : Nat) : Nat :=
  let w := 7 * (2 * vf (M+2) + vf (M+1))
  ((49 * S + 21 * j + w - 1) <<< (3*k) + 1 - 21 * (j + 2*k) - w) / 49

theorem ctot_eq {M k S j : Nat} (hj : 1 ≤ j) : ctot M k S j = S + (climb M k S j).sum := by
  have h := climb_total M k S j hj
  unfold ctot
  simp only [vf_eq]
  rw [Nat.shiftLeft_eq, Nat.mul_comm _ (2^(3*k)), show 2^(3*k) = 8^k by rw [Nat.pow_mul]]
  omega

inductive Pc where
  | one (a : Nat)
  | cl (M k S j : Nat)
  deriving Repr

def Pc.list : Pc → List Nat
  | .one a => [a]
  | .cl M k S j => climb M k S j

def pcs (l : List Pc) : List Nat := (l.map Pc.list).flatten

theorem pcs_cons (p : Pc) (l : List Pc) : pcs (p :: l) = p.list ++ pcs l := by simp [pcs]
theorem pcs_append (l l' : List Pc) : pcs (l ++ l') = pcs l ++ pcs l' := by simp [pcs]

/-- a tied state: `S` is the total, `n` the number of blocks ever seen; the queue is `F`, the pieces `A`, and `B` last piece first -/
structure XQ where
  m : Nat
  j : Nat
  S : Nat
  n : Nat
  F : List Nat
  A : List Pc
  B : List Pc

def XQ.r (x : XQ) : List Nat := x.F ++ (pcs x.A ++ pcs x.B.reverse)

/-- the state it stands for -/
structure XOk (s0 : Nums) (x : XQ) : Prop where
  rounds : Rounds s0 ⟨x.m, x.j, x.r, x.S + x.j - 1⟩
  sum : x.S = x.r.sum
  j1 : 1 ≤ x.j

/-- one more block in front, in numbers -/
def XQ.fill (x : XQ) : Option XQ :=
  match x.F with
  | _ :: _ => some x
  | [] => match x.A with
    | .one a :: A => some { x with F := [a], A := A }
    | .cl M (k+1) S j :: A =>
      let c1 := 3*S + j + vf (M+2) - 2
      let c2 := 4*S + 2*j + vf (M+2) + vf (M+1) + 1
      some { x with F := [c1, c2], A := .cl M k (S + c1 + c2) (j+2) :: A }
    | .cl _ 0 _ _ :: A => some { x with A := A }
    | [] => match x.B with
      | [] => none
      | _ => some { x with A := x.B.reverse, B := [] }

theorem fill_ok {s0 : Nums} {x y : XQ} (h : XOk s0 x) (e : x.fill = some y) : XOk s0 y := by
  suffices h' : y.r = x.r ∧ y.m = x.m ∧ y.j = x.j ∧ y.S = x.S by
    obtain ⟨a, b, c⟩ := h
    obtain ⟨e1, e2, e3, e4⟩ := h'
    exact ⟨by rw [e1, e2, e3, e4]; exact a, by rw [e1, e4]; exact b, by rw [e3]; exact c⟩
  unfold XQ.fill at e
  obtain ⟨m, j, S, n, F, A, B⟩ := x
  simp only at e
  split at e
  · cases e; exact ⟨rfl, rfl, rfl, rfl⟩
  · split at e
    · cases e; exact ⟨by simp [XQ.r, pcs_cons, Pc.list], rfl, rfl, rfl⟩
    · cases e; exact ⟨by simp [XQ.r, pcs_cons, Pc.list, climb, cb1, cb2, vf_eq], rfl, rfl, rfl⟩
    · cases e; exact ⟨by simp [XQ.r, pcs_cons, Pc.list, climb], rfl, rfl, rfl⟩
    · split at e
      · cases e
      · cases e; exact ⟨by simp [XQ.r, pcs], rfl, rfl, rfl⟩

/-- one move; `lim` is where a climb is cut -/
def XQ.move (x : XQ) (lim : Nat) : Option XQ :=
  let v0 := vf x.m
  if v0 + 2 ≤ x.j then
    some { x with m := x.m + 1, j := x.j - v0 - 1, S := 2 * x.S + x.j, n := x.n + 1, B := .one (x.S + x.j) :: x.B }
  else if x.j < v0 then
    match x.m with
    | M+2 =>
      let k := min ((v0 + 1 - x.j) / 2) ((lim - x.n + 1) / 2)
      some { x with j := x.j + 2*k, S := ctot M k x.S x.j, n := x.n + 2*k, B := .cl M k x.S x.j :: x.B }
    | _ => none
  else match x.F, x.m with
    | a :: F, m+1 =>
      let v2 := vf (m+2)
      if x.j = v0 then
        let y1 := x.S + v0 + v2 + 2
        let y2 := x.S - a + y1 + v0 + a + 2
        some { x with m := m + 2, j := a + 1, S := x.S - a + y1 + y2, n := x.n + 2, F := F, B := .one y2 :: .one y1 :: x.B }
      else if a + 2 ≤ v2 then
        let c1 := x.S + v0 + 1
        let c2 := 3 * (x.S + v0) + 3 * (x.S - a) + a + v2 + 1
        let c3 := x.S + 1 + c1 + c2 + v0 + 2
        some { x with m := m + 2, j := 1, S := x.S + 1 + c1 + c2 + c3, n := x.n + 3, F := (a+1) :: F, B := .one c3 :: .one c2 :: .one c1 :: x.B }
      else none
    | _, _ => none

theorem app2 {r : List Nat} {a b c d : Nat} (h : a = b) (h' : c = d) : r ++ [a] ++ [c] = r ++ [b] ++ [d] := by rw [h, h']

theorem app3 {r : List Nat} {f a b c d x y : Nat} (h0 : x = y) (h : a = b) (h' : c = d) :
    (f :: (r ++ [x])) ++ [a] ++ [c] = (f :: (r ++ [y])) ++ [b] ++ [d] := by rw [h0, h, h']

theorem move_ok {s0 : Nums} {x y : XQ} {lim : Nat} (h : XOk s0 x) (e : x.move lim = some y) : XOk s0 y := by
  obtain ⟨R, hS, hj⟩ := h
  obtain ⟨m, j, S, n, F, A, B⟩ := x
  unfold XQ.move at e
  simp only [vf_eq] at e
  simp only at R hS hj
  split at e
  · rename_i c
    cases e
    have hr : XQ.r ⟨m+1, j - v m - 1, 2*S+j, n+1, F, A, .one (S+j) :: B⟩ = XQ.r ⟨m, j, S, n, F, A, B⟩ ++ [S+j-1+1] := by
      simp [XQ.r, pcs, Pc.list]; omega
    refine ⟨R.trans ?_, ?_, by simp only; omega⟩
    · rw [hr]
      exact rup c rfl (by dsimp only; omega) rfl (by dsimp only; rw [← hS]; omega)
    · rw [hr]; simp only [List.sum_append, List.sum_cons, List.sum_nil, ← hS]; omega
  split at e
  · rename_i c0 c
    split at e
    swap
    · cases e
    rename_i M
    cases e
    change j < v (M+2) at c
    have hk : min ((v (M+2) + 1 - j) / 2) ((lim - n + 1) / 2) ≤ (v (M+2) + 1 - j) / 2 := Nat.min_le_left _ _
    generalize min ((v (M+2) + 1 - j) / 2) ((lim - n + 1) / 2) = k at *
    have hr : XQ.r ⟨M+2, j+2*k, ctot M k S j, n+2*k, F, A, .cl M k S j :: B⟩ = XQ.r ⟨M+2, j, S, n, F, A, B⟩ ++ climb M k S j := by
      simp [XQ.r, pcs, Pc.list]
    have key := climbs M k j (S+j-1) (XQ.r ⟨M+2, j, S, n, F, A, B⟩) hj (by omega) (by rw [← hS]; omega)
    have hs : ctot M k S j = (XQ.r ⟨M+2, j, S, n, F, A, B⟩ ++ climb M k S j).sum := by
      rw [ctot_eq hj, List.sum_append, ← hS]
    rw [← hS] at key
    refine ⟨R.trans ?_, by rw [hr]; exact hs, by simp only; omega⟩
    simp only
    rw [hr, hs]; exact key
  split at e
  swap
  · cases e
  rename_i _ _ a F' m' c0 c1
  simp only [Nat.succ_eq_add_one] at *
  have e2 := v_two m'
  split at e
  · rename_i c
    cases e
    have rs : XQ.r ⟨m'+1, j, S, n, a :: F', A, B⟩ = a :: XQ.r ⟨m'+1, j, S, n, F', A, B⟩ := by simp [XQ.r]
    rw [rs] at R hS
    generalize hR : XQ.r ⟨m'+1, j, S, n, F', A, B⟩ = r at *
    simp only [List.sum_cons] at hS
    have hr : ∀ y1 y2 S' j' n', XQ.r ⟨m'+2, j', S', n', F', A, .one y2 :: .one y1 :: B⟩ = r ++ [y1] ++ [y2] := by
      intros; rw [← hR]; simp [XQ.r, pcs, Pc.list]
    have k1 := reat (m := m') (M := m'+1) (N := S+j-1) (a := a) (r := r) rfl c rfl rfl rfl
    have k2 := rup (m := m') (x := v (m'+2)+1+a) (x' := v (m'+1) + a + 2) (N := S+j-1+v (m'+2)+2) (r := r) (by omega) rfl (by omega) rfl
      (N' := S+j-1+v (m'+2)+2 + (v (m'+2)+1+a) + r.sum - v m' - 1) (by omega)
    refine ⟨R.trans (k1.trans (k2.trans ?_)), ?_, by simp only; omega⟩
    · simp only
      rw [hr]
      refine rup (by omega) rfl (by omega) ?_ ?_
      · exact app2 (by omega) (by omega)
      · simp only [List.sum_append, List.sum_cons, List.sum_nil]; omega
    · rw [hr]; simp only [List.sum_append, List.sum_cons, List.sum_nil]; omega
  split at e
  · rename_i c' c
    cases e
    have rs : XQ.r ⟨m'+1, j, S, n, a :: F', A, B⟩ = a :: XQ.r ⟨m'+1, j, S, n, F', A, B⟩ := by simp [XQ.r]
    rw [rs] at R hS
    generalize hR : XQ.r ⟨m'+1, j, S, n, F', A, B⟩ = r at *
    simp only [List.sum_cons] at hS
    have hr : ∀ y1 y2 y3 S' j' n', XQ.r ⟨m'+2, j', S', n', (a+1) :: F', A, .one y3 :: .one y2 :: .one y1 :: B⟩ = ((a+1) :: (r ++ [y1])) ++ [y2] ++ [y3] := by
      intros; rw [← hR]; simp [XQ.r, pcs, Pc.list]
    have k1 := rbump (m := m') (M := m'+1) (x := j) (N := S+j-1) (a := a) (r := r) rfl (by omega) c rfl rfl rfl
    have k2 := rup (m := m') (x := v (m'+2)+1) (x' := v (m'+1) + 2) (N := 3*(S+j-1)+3*r.sum+a+v (m'+2)) (r := (a+1) :: (r ++ [S+j-1+1])) (by omega) rfl (by omega) rfl
      (N' := 3*(S+j-1)+3*r.sum+a+v (m'+2) + (v (m'+2)+1) + ((a+1) :: (r ++ [S+j-1+1])).sum - v m' - 1) (by simp; omega)
    refine ⟨R.trans (k1.trans (k2.trans ?_)), ?_, by simp only; omega⟩
    · simp only
      rw [hr]
      simp only [List.sum_append, List.sum_cons, List.sum_nil]
      refine rup (by omega) rfl (by omega) ?_ ?_
      · exact app3 (by omega) (by omega) (by omega)
      · simp only [List.sum_append, List.sum_cons, List.sum_nil]; omega
    · rw [hr]; simp only [List.sum_append, List.sum_cons, List.sum_nil]; omega
  · cases e

/-- moves until the climb that passes the last of the marks `lims`; every climb is cut at the marks -/
def xrun : Nat → List Nat → XQ → Option XQ
  | 0, _, _ => none
  | _, [], x => some x
  | f+1, lim :: ls, x => if lim ≤ x.n then xrun f ls x else
    match x.F with
    | [] => match x.fill with
      | some y => xrun f (lim :: ls) y
      | none => none
    | _ :: _ => match x.move lim with
      | some y => xrun f (lim :: ls) y
      | none => none

theorem xrun_ok {s0 : Nums} : ∀ {f : Nat} {ls : List Nat} {x y : XQ}, XOk s0 x → xrun f ls x = some y → XOk s0 y := by
  intro f
  induction f with
  | zero => intro ls x y h e; cases e
  | succ f ih =>
    intro ls x y h e
    cases ls with
    | nil => cases e; exact h
    | cons lim ls =>
      unfold xrun at e
      split at e
      · exact ih h e
      split at e
      · split at e
        · rename_i h1; exact ih (fill_ok h h1) e
        · cases e
      · split at e
        · rename_i h1; exact ih (move_ok h h1) e
        · cases e

/-- the third machine after its first round -/
def x2 : XQ := ⟨2, 5, 6639, 9, [4, 6, 12, 28, 53, 309, 417, 832, 4978], [], []⟩

theorem x2_ok : XOk start2 x2 :=
  ⟨Rounds.one (.inl (by have := Next.up 1 4 [4, 6, 12, 28, 53, 309, 417, 832] 4977; exact this)), by decide, by decide⟩

#print axioms xrun_ok

end H97509
