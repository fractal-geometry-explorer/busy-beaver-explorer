import Phases

/-!
# The endings of the phases, for any list behind

What stands far to the right only counts the passes of the head: `Far X M` says that a pass over `X n` leaves `X (n + 1)`
behind, for n < M.  Every list of words with separators is such a list (`far_lev`).  So an ending is a calculation on the
few numbers to the left of it.  `stp` makes one move of it on lists with blocks `B`, `N` and rows `W`, `F` whose size
depends on two variables j and k, and `stp_sound` proves each move for all j, k and `X`.  `ending` turns one evaluation
into a theorem from one visit of the left end to the next.  `EndTable.lean` has the evaluations.
-/

namespace H39050.Endings

open TM Lists Fast Phases

/-- What a pass does to a list on the right. -/
def Far (X : Nat → List Nat) (M : Nat) : Prop :=
  ∀ n < M, ∀ (y : Nat) (l : List Nat), Gos (.A, 1 :: (y + 2) :: l, X n) (.C, (y + 1) :: l, 4 :: X (n + 1))

/-- Words with any separators, C of them at the far end, and any list r behind. -/
theorem far_lev (s : List (Nat × Nat)) (C : Nat) (r : List Nat) : Far (fun n => lev s (C - n) (bump (5 * n) r)) C := by
  intro n hn y l
  have h := pass s (C - (n + 1)) y l (bump (5 * n) r)
  rw [bump_bump, show C - (n + 1) + 1 = C - n by omega, show 5 + 5 * n = 5 * (n + 1) by omega] at h
  exact h

/-- One entry: a number; `6 (2 j + 3) + c`; `5 j + c`; the words `6^k`, `6^(2 j)`, `6^j`; the pieces `5^(2 j + 2)`. -/
inductive It where
  | n (c : Nat) | B (c : Nat) | N (c : Nat) | Y (c : Nat) | Wk | W2 | Wj | F
  deriving DecidableEq, Repr

variable (j k y : Nat)

def It.den : It → List Nat
  | .n c => [c]
  | .B c => [6 * (2 * j + 3) + c]
  | .N c => [5 * j + c]
  | .Y c => [y + c]
  | .Wk => w k
  | .W2 => w (2 * j)
  | .Wj => w j
  | .F => List.replicate (2 * j + 2) 5

def den (t : List Nat) : List It → List Nat
  | [] => t
  | a :: s => a.den j k y ++ den t s

/-- A row of words. -/
def It.isW : It → Bool
  | .Wk => true | .W2 => true | .Wj => true | _ => false

/-- Entries that are carried to the left as they are. -/
def It.moves : It → Bool
  | .n _ => false | .N _ => false | .Y _ => false | _ => true

/-- How many. -/
def It.many : It → Nat
  | .Wk => k | .W2 => 2 * j | .Wj => j | _ => 0

theorem den_isW {a : It} (h : a.isW = true) : a.den j k y = w (a.many j k) := by cases a <;> first | rfl | cases h

theorem comm_rep (n a : Nat) (l : List Nat) : List.replicate n a ++ a :: l = a :: (List.replicate n a ++ l) := by
  rw [rep_snoc]; rfl

/-! ## Normal form: single 6s in front of the rows of words, single 5s behind the pieces -/

def consW (a : It) : List It → List It
  | .n 6 :: s => .n 6 :: consW a s
  | s => a :: s

theorem den_consW {a : It} (h : a.isW = true) (t : List Nat) : ∀ s, den j k y t (consW a s) = den j k y t (a :: s)
  | .n 6 :: s => by
    show 6 :: den j k y t (consW a s) = a.den j k y ++ 6 :: den j k y t s
    rw [den_consW h t s]
    show 6 :: (a.den j k y ++ _) = _
    rw [den_isW j k y h, comm_rep]
  | [] => rfl
  | .n 0 :: _ | .n 1 :: _ | .n 2 :: _ | .n 3 :: _ | .n 4 :: _ | .n 5 :: _ | .n (_ + 7) :: _ => rfl
  | .B _ :: _ | .N _ :: _ | .Y _ :: _ | .Wk :: _ | .W2 :: _ | .Wj :: _ | .F :: _ => rfl

def norm : List It → List It
  | [] => []
  | .n 5 :: s =>
    match norm s with
    | .F :: s' => .F :: .n 5 :: s'
    | s' => .n 5 :: s'
  | a :: s => if a.isW then consW a (norm s) else a :: norm s

theorem den_norm (t : List Nat) (s : List It) : den j k y t (norm s) = den j k y t s := by
  fun_induction norm s with
  | case1 => rfl
  | case2 s s' h ih =>
    rw [h] at ih
    simp only [den, It.den] at ih ⊢
    rw [← ih]; exact comm_rep ..
  | case3 s h ih => simp only [den, ih]
  | case4 a s h hw ih => rw [den_consW j k y hw]; simp only [den, ih]
  | case5 a s h hw ih => simp only [den, ih]

/-! ## Moves -/

/-- `c` more 1s on the first number; `o`: the list goes on after its end. -/
def bumpI (o : Bool) (c : Nat) : List It → Option (List It)
  | [] => if o then none else some [.n c]
  | .n a :: s => some (.n (c + a) :: s)
  | .B a :: s => some (.B (c + a) :: s)
  | .N a :: s => some (.N (c + a) :: s)
  | .Y a :: s => some (.Y (c + a) :: s)
  | .F :: .n 5 :: s => some (.n (c + 5) :: .F :: s)
  | _ => none

theorem bumpI_sound {o : Bool} {t : List Nat} (ho : o = false → t = []) {c : Nat} {s s' : List It}
    (h : bumpI o c s = some s') : den j k y t s' = bump c (den j k y t s) := by
  unfold bumpI at h
  split at h
  · split at h
    · cases h
    · rename_i hb; cases h; rw [ho (by simpa using hb)]; rfl
  · cases h; rfl
  · cases h; simp only [den, It.den, bump, List.cons_append, List.nil_append, hd, List.tail_cons]; congr 1; omega
  · cases h; simp only [den, It.den, bump, List.cons_append, List.nil_append, hd, List.tail_cons]; congr 1; omega
  · cases h; simp only [den, It.den, bump, List.cons_append, List.nil_append, hd, List.tail_cons]; congr 1; omega
  · cases h
    simp only [den, It.den, List.cons_append, List.nil_append]
    rw [comm_rep]; rfl
  · cases h

/-- State, left, right in front of `X`, and the passes made: `a + b j`. -/
abbrev Sta := S × List It × List It × Nat × Nat

/-- The single 6s in front. -/
def sixes : List It → Nat × List It
  | .n 6 :: s => ((sixes s).1 + 1, (sixes s).2)
  | s => (0, s)

def ns (i c : Nat) : List It := List.replicate i (.n c)

theorem den_ns (t : List Nat) (c : Nat) (s : List It) : ∀ i, den j k y t (ns i c ++ s) = List.replicate i c ++ den j k y t s
  | 0 => rfl
  | i + 1 => by
    show c :: den j k y t (ns i c ++ s) = _
    rw [den_ns t c s i]; rfl

theorem sixes_eq : ∀ s, s = ns (sixes s).1 6 ++ (sixes s).2
  | .n 6 :: s => by
    show It.n 6 :: s = It.n 6 :: (ns (sixes s).1 6 ++ (sixes s).2)
    rw [← sixes_eq s]
  | [] => rfl
  | .n 0 :: _ | .n 1 :: _ | .n 2 :: _ | .n 3 :: _ | .n 4 :: _ | .n 5 :: _ | .n (_ + 7) :: _ => rfl
  | .B _ :: _ | .N _ :: _ | .Y _ :: _ | .Wk :: _ | .W2 :: _ | .Wj :: _ | .F :: _ => rfl

def stepA (o : Bool) (l p : List It) (a b : Nat) : Option Sta :=
  match p with
  | [] =>
    match l with
    | .n 1 :: .F :: s => some (.A, .n 1 :: .n 6 :: s, [.W2, .n 6], a + 1, b + 1)
    | .n 1 :: .n (c + 2) :: s => some (.C, .n (c + 1) :: s, [.n 4], a + 1, b)
    | .n 1 :: .B (c + 1) :: s => some (.C, .B c :: s, [.n 4], a + 1, b)
    | .n 1 :: .Y (c + 2) :: s => some (.C, .Y (c + 1) :: s, [.n 4], a + 1, b)
    | _ => none
  | .n (c + 1) :: p' => (bumpI o c l).map fun l' => (.A, .n 1 :: l', p', a, b)
  | .n 0 :: .n 0 :: p' => (bumpI o 1 l).bind fun l' => (bumpI true 1 p').map fun p'' => (.C, l', p'', a, b)
  | .n 0 :: .n (c + 1) :: p' => (bumpI o 1 l).map fun l' => (.E, l', .n 0 :: .n c :: p', a, b)
  | .n 0 :: .B (c + 1) :: p' => (bumpI o 1 l).map fun l' => (.E, l', .n 0 :: .B c :: p', a, b)
  | .n 0 :: .F :: .n 5 :: p' => (bumpI o 1 l).map fun l' => (.E, l', .n 0 :: .n 4 :: .F :: p', a, b)
  | .n 0 :: _ => none
  | x :: p' =>
    match l with
    | .n 1 :: l' => if x.moves then some (.A, .n 1 :: x :: l', p', a, b) else none
    | _ => none

def stepC (o : Bool) (l p : List It) (a b : Nat) : Option Sta :=
  match sixes l, p with
  | (i + 1, .F :: s), .n c :: p' => some (.C, ns (i + 2) 6 ++ .Wj :: s, .N (c + 5) :: p', a, b)
  | _, _ =>
    match l with
    | .n 1 :: s => (bumpI true 2 p).map fun p' => (.E, s, p', a, b)
    | .n 2 :: s => (bumpI true 3 p).map fun p' => (.C, s, p', a, b)
    | .n 3 :: s => (bumpI true 1 p).bind fun p' => (bumpI o 2 s).map fun s' => (.E, s', .n 0 :: p', a, b)
    | .n 4 :: s => (bumpI true 2 p).bind fun p' => (bumpI o 1 s).map fun s' => (.A, s', .n 1 :: p', a, b)
    | .n 5 :: s =>
      match s, p with
      | x :: s', .n 4 :: p' =>
        if x.isW then some (.C, .n 5 :: s', .n 4 :: x :: p', a, b)
        else (bumpI true 2 p).bind fun p' => (bumpI o 1 s).map fun s' => (.E, s', .n 0 :: .n 0 :: .n 0 :: p', a, b)
      | _, _ => (bumpI true 2 p).bind fun p' => (bumpI o 1 s).map fun s' => (.E, s', .n 0 :: .n 0 :: .n 0 :: p', a, b)
    | .n 6 :: s => (bumpI true 1 p).bind fun p' => (bumpI o 1 s).map fun s' =>
        (.E, s', .n 0 :: .n 0 :: .n 0 :: .n 0 :: .n 0 :: p', a, b)
    | .n (m + 7) :: s => (bumpI true 1 p).map fun p' => (.C, .n (m + 1) :: s, .n 4 :: p', a, b)
    | .B (m + 1) :: s => (bumpI true 1 p).map fun p' => (.C, .n (m + 1) :: s, .n 4 :: .F :: p', a, b)
    | _ => none

def stepE (o : Bool) (l p : List It) (a b : Nat) : Option Sta :=
  match l with
  | [] => if o then none else some (.A, [.n 1], p, a, b)
  | .n 0 :: s => (bumpI o 1 s).map fun s' => (.A, s', p, a, b)
  | .n 1 :: s => (bumpI true 1 p).bind fun p' => (bumpI o 1 s).map fun s' => (.A, s', p', a, b)
  | .n 2 :: s => (bumpI o 1 s).map fun s' => (.E, s', .n 0 :: .n 0 :: p, a, b)
  | .n (m + 3) :: s => some (.A, .n (m + 1) :: s, .n 1 :: p, a, b)
  | .B (m + 3) :: s => some (.A, .B (m + 1) :: s, .n 1 :: p, a, b)
  | .Y (m + 3) :: s => some (.A, .Y (m + 1) :: s, .n 1 :: p, a, b)
  | _ => none

def stp (o : Bool) : Sta → Option Sta
  | (q, l, p, a, b) => SymRun.strict (norm l) fun l => SymRun.strict (norm p) fun p =>
    match q with
    | .A => stepA o l p a b
    | .C => stepC o l p a b
    | .E => stepE o l p a b

/-! ## Soundness -/

variable {j k y} {X : Nat → List Nat} {M : Nat} {o : Bool} {L : List Nat}

def denS (j k y : Nat) (L : List Nat) (X : Nat → List Nat) (s : Sta) : Conf :=
  (s.1, den j k y L s.2.1, den j k y (X (s.2.2.2.1 + s.2.2.2.2 * j)) s.2.2.1)

/-- The number of passes. -/
def Sta.cnt (j : Nat) (s : Sta) : Nat := s.2.2.2.1 + s.2.2.2.2 * j

/-- All rounds in front of `X`: `i + 1` passes turn `2 i + 2` pieces into words. -/
theorem far_rounds (hX : Far X M) (l : List Nat) : ∀ (i n : Nat), n + i + 1 ≤ M →
    Gos (.A, 1 :: (List.replicate (2 * i + 2) 5 ++ l), X n) (.A, 1 :: 6 :: l, w (2 * i + 1) ++ X (n + i + 1))
  | 0, n, h => (hX n (by omega) 3 (5 :: l)).trans (regain 5 l _)
  | i + 1, n, h => by
    have h1 := far_rounds hX (5 :: 5 :: l) i n (by omega)
    rw [rep_snoc, rep_snoc] at h1
    have h2 := carry_go (w (2 * i + 1)) (6 :: 5 :: 5 :: l) (X (n + i + 1)) (by simp [w])
    rw [w, List.reverse_replicate, comm_rep] at h2
    have h3 := hX (n + i + 1) (by omega) 4 (w (2 * i + 1) ++ 5 :: 5 :: l)
    have h4 := cross5_go (2 * i + 1) (5 :: 5 :: l) (X (n + i + 1 + 1))
    have h5 := back2 3 (5 :: l) (w (2 * i + 1) ++ X (n + i + 1 + 1))
    exact h1.trans (.trans ⟨_, h2⟩ (h3.trans (.trans ⟨_, h4⟩ (.trans ⟨_, h5⟩ (regain 5 l _)))))

theorem one_gos {c c' : Conf} (h : next c = some c') : Gos c c' := ⟨_, next_go h⟩

theorem tok_go {x : It} (h : x.moves = true) (t : List Nat) (l p : List It) :
    Gos (.A, den j k y L (.n 1 :: l), den j k y t (x :: p)) (.A, den j k y L (.n 1 :: x :: l), den j k y t p) := by
  have h3 := carry_go (x.den j k y) (den j k y L l) (den j k y t p) (by
    cases x <;> first | (cases h; done) | (intro i hi; simp [It.den, w] at hi; omega))
  rw [show (x.den j k y).reverse = x.den j k y by cases x <;> first | (cases h; done) | simp [It.den, w]] at h3
  exact ⟨_, h3⟩

theorem row_go {x : It} (h : x.isW = true) (t : List Nat) (l p : List It) :
    Gos (.C, den j k y L (.n 5 :: x :: l), den j k y t (.n 4 :: p)) (.C, den j k y L (.n 5 :: l), den j k y t (.n 4 :: x :: p)) := by
  have h1 := cross5_go (x.many j k) (den j k y L l) (den j k y t p)
  rw [← show x.den j k y = List.replicate (x.many j k) 6 from den_isW j k y h] at h1
  exact ⟨_, h1⟩

theorem cut_go (m : Nat) (L r : List Nat) :
    Gos (.C, (6 * (2 * j + 3) + (m + 1)) :: L, r) (.C, (m + 1) :: L, 4 :: (List.replicate (2 * j + 2) 5 ++ bump 1 r)) := by
  have h := crossC_go m L (2 * j + 2) r
  rw [show m + 1 + 6 * (2 * j + 2 + 1) = 6 * (2 * j + 3) + (m + 1) by omega] at h
  exact ⟨_, h⟩

theorem rounds_go (i c : Nat) (L r : List Nat) :
    Gos (.C, w (i + 1) ++ (List.replicate (2 * j + 2) 5 ++ L), c :: r)
      (.C, w (i + 2) ++ (w j ++ L), (5 * j + (c + 5)) :: r) := by
  have ⟨n, h1⟩ := Phases.rounds (j + 1) i L (c :: r)
  refine ⟨n, h1.of_eq ?_ rfl ?_⟩
  · simp only [bump, hd, Nat.zero_add, List.tail_cons]; rfl
  · rw [w, show i + 1 + (j + 1) = i + 2 + j by omega, ← List.replicate_append_replicate, List.append_assoc]
    simp only [bump, hd, List.tail_cons]
    rw [show 5 * (j + 1) + c = 5 * j + (c + 5) by omega]

theorem farB (hX : Far X M) {n : Nat} (h : n < M) (c : Nat) (l : List Nat) :
    Gos (.A, 1 :: (6 * (2 * j + 3) + (c + 1)) :: l, X n) (.C, (6 * (2 * j + 3) + c) :: l, 4 :: X (n + 1)) := by
  have := hX n h (6 * (2 * j + 2) + c + 5) l
  rwa [show 6 * (2 * j + 2) + c + 5 + 2 = 6 * (2 * j + 3) + (c + 1) by omega,
    show 6 * (2 * j + 2) + c + 5 + 1 = 6 * (2 * j + 3) + c by omega] at this

theorem stepA_sound (hX : Far X M) {l p : List It} {a b : Nat} {s : Sta} (ho : o = false → L = []) (h : stepA o l p a b = some s) :
    a + b * j ≤ s.cnt j ∧ (s.cnt j ≤ M → Gos (.A, den j k y L l, den j k y (X (a + b * j)) p) (denS j k y L X s)) := by
  have e1 : a + 1 + b * j = a + b * j + 1 := by omega
  have e2 : a + 1 + (b + 1) * j = a + b * j + j + 1 := by rw [Nat.succ_mul]; omega
  unfold stepA at h
  split at h
  · split at h
    · cases h
      simp only [Sta.cnt, denS, e2]
      exact ⟨by omega, fun hM => (far_rounds hX _ j _ hM).of_eq (by
        simp only [den, It.den]; rw [← rep_snoc]; rfl)⟩
    · cases h
      simp only [Sta.cnt, denS, e1]
      exact ⟨by omega, fun hM => hX _ (by omega) _ _⟩
    · cases h
      simp only [Sta.cnt, denS, e1]
      exact ⟨by omega, fun hM => farB hX (by omega) _ _⟩
    · cases h
      simp only [Sta.cnt, denS, e1]
      exact ⟨by omega, fun hM => hX _ (by omega) _ _⟩
    · cases h
  · obtain ⟨l', hl, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨Nat.le_refl _, fun _ => ?_⟩
    simp only [denS]
    rw [show den j k y L (.n 1 :: l') = 1 :: den j k y L l' from rfl, bumpI_sound j k y ho hl]
    exact one_gos rfl
  · obtain ⟨l', hl, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p'', hp, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨Nat.le_refl _, fun _ => ?_⟩
    simp only [denS]
    rw [bumpI_sound j k y ho hl, bumpI_sound j k y (by simp) hp]
    exact one_gos rfl
  · obtain ⟨l', hl, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨Nat.le_refl _, fun _ => ?_⟩
    simp only [denS]
    rw [bumpI_sound j k y ho hl]
    exact one_gos rfl
  · obtain ⟨l', hl, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨Nat.le_refl _, fun _ => ?_⟩
    simp only [denS]
    rw [bumpI_sound j k y ho hl]
    exact one_gos rfl
  · rename_i p'
    obtain ⟨l', hl, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨Nat.le_refl _, fun _ => ?_⟩
    simp only [denS]
    rw [bumpI_sound j k y ho hl]
    refine (one_gos rfl).of_eq (d := (.E, _, 0 :: 4 :: (List.replicate (2 * j + 1) 5 ++ 5 :: den j k y _ p'))) ?_
    rw [rep_snoc]; rfl
  · cases h
  · split at h
    · rename_i l'
      split at h
      · rename_i hx
        cases h
        exact ⟨Nat.le_refl _, fun _ => tok_go hx _ _ _⟩
      · cases h
    · cases h

theorem stepC_sound {l p : List It} {a b : Nat} {s : Sta} (ho : o = false → L = []) (h : stepC o l p a b = some s) :
    s.2.2.2 = (a, b) ∧ Gos (.C, den j k y L l, den j k y (X (a + b * j)) p) (denS j k y L X s) := by
  unfold stepC at h
  split at h
  · rename_i i s0 c p' hs
    cases h; refine ⟨rfl, ?_⟩
    have e := sixes_eq l
    rw [hs] at e
    rw [e, den_ns]
    simp only [denS, den_ns]
    exact rounds_go i c (den j k y L s0) (den j k y _ p')
  · split at h
    · obtain ⟨p', hp, h⟩ := Option.map_eq_some_iff.1 h
      cases h; refine ⟨rfl, ?_⟩
      simp only [denS]; rw [bumpI_sound j k y (by simp) hp]; exact one_gos rfl
    · obtain ⟨p', hp, h⟩ := Option.map_eq_some_iff.1 h
      cases h; refine ⟨rfl, ?_⟩
      simp only [denS]; rw [bumpI_sound j k y (by simp) hp]; exact one_gos rfl
    · obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨s', hs, h⟩ := Option.map_eq_some_iff.1 h
      cases h; refine ⟨rfl, ?_⟩
      simp only [denS, den, It.den]; rw [bumpI_sound j k y (by simp) hp, bumpI_sound j k y ho hs]; exact one_gos rfl
    · obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨s', hs, h⟩ := Option.map_eq_some_iff.1 h
      cases h; refine ⟨rfl, ?_⟩
      simp only [denS, den, It.den]; rw [bumpI_sound j k y (by simp) hp, bumpI_sound j k y ho hs]; exact one_gos rfl
    · have five : ∀ {s p : List It} {s_1 : Sta}, ((bumpI true 2 p).bind fun p' => (bumpI o 1 s).map fun s' =>
          ((.E, s', .n 0 :: .n 0 :: .n 0 :: p', a, b) : Sta)) = some s_1 →
          s_1.2.2.2 = (a, b) ∧ Gos (.C, den j k y L (.n 5 :: s), den j k y (X (a + b * j)) p) (denS j k y L X s_1) := by
        intro s p s_1 h
        obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨s', hs, h⟩ := Option.map_eq_some_iff.1 h
        cases h; refine ⟨rfl, ?_⟩
        simp only [denS, den, It.den]; rw [bumpI_sound j k y (by simp) hp, bumpI_sound j k y ho hs]; exact one_gos rfl
      split at h
      · split at h
        · rename_i hx
          cases h
          exact ⟨rfl, row_go hx _ _ _⟩
        · exact five h
      · exact five h
    · obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨s', hs, h⟩ := Option.map_eq_some_iff.1 h
      cases h; refine ⟨rfl, ?_⟩
      simp only [denS, den, It.den]; rw [bumpI_sound j k y (by simp) hp, bumpI_sound j k y ho hs]; exact one_gos rfl
    · obtain ⟨p', hp, h⟩ := Option.map_eq_some_iff.1 h
      cases h; refine ⟨rfl, ?_⟩
      simp only [denS, den, It.den]; rw [bumpI_sound j k y (by simp) hp]; exact one_gos rfl
    · obtain ⟨p', hp, h⟩ := Option.map_eq_some_iff.1 h
      cases h; refine ⟨rfl, ?_⟩
      simp only [denS, den, It.den]; rw [bumpI_sound j k y (by simp) hp]
      exact cut_go _ _ _
    · cases h

theorem stepE_sound {l p : List It} {a b : Nat} {s : Sta} (ho : o = false → L = []) (h : stepE o l p a b = some s) :
    s.2.2.2 = (a, b) ∧ Gos (.E, den j k y L l, den j k y (X (a + b * j)) p) (denS j k y L X s) := by
  unfold stepE at h
  split at h
  · split at h
    · cases h
    · rename_i hb; cases h; rw [ho (by simpa using hb)]; exact ⟨rfl, one_gos rfl⟩
  · obtain ⟨s', hs, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨rfl, ?_⟩
    simp only [denS]; rw [bumpI_sound j k y ho hs]; exact one_gos rfl
  · obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s', hs, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨rfl, ?_⟩
    simp only [denS]; rw [bumpI_sound j k y (by simp) hp, bumpI_sound j k y ho hs]; exact one_gos rfl
  · obtain ⟨s', hs, h⟩ := Option.map_eq_some_iff.1 h
    cases h; refine ⟨rfl, ?_⟩
    simp only [denS]; rw [bumpI_sound j k y ho hs]; exact one_gos rfl
  · cases h; exact ⟨rfl, one_gos rfl⟩
  · cases h; exact ⟨rfl, one_gos rfl⟩
  · cases h; exact ⟨rfl, one_gos rfl⟩
  · cases h

theorem stp_sound (hX : Far X M) (ho : o = false → L = []) {s s' : Sta} (h : stp o s = some s') :
    s.cnt j ≤ s'.cnt j ∧ (s'.cnt j ≤ M → Gos (denS j k y L X s) (denS j k y L X s')) := by
  obtain ⟨q, l, p, a, b⟩ := s
  simp only [stp, SymRun.strict_eq] at h
  simp only [denS]
  rw [← den_norm j k y L l, ← den_norm j k y _ p]
  cases q
  · exact stepA_sound hX ho h
  · have ⟨h1, h2⟩ := stepC_sound (j := j) (k := k) (y := y) (X := X) ho h
    exact ⟨by simp only [Sta.cnt, h1]; exact Nat.le_refl _, fun _ => h2⟩
  · have ⟨h1, h2⟩ := stepE_sound (j := j) (k := k) (y := y) (X := X) ho h
    exact ⟨by simp only [Sta.cnt, h1]; exact Nat.le_refl _, fun _ => h2⟩

/-! ## From one visit of the left end to the next -/

/-- What stands behind the fixed prefix when the head is at the left end again. -/
def atHome : Sta → Option (List It × Nat × Nat)
  | (.E, [.n 1], .n 0 :: .n 0 :: .n 0 :: .n 6 :: .n 4 :: .n 5 :: p, a, b) => some (norm p, a, b)
  | _ => none

def go : Nat → Sta → Option (List It × Nat × Nat)
  | 0, _ => none
  | f + 1, s =>
    match stp false s with
    | none => none
    | some s' =>
      match atHome s' with
      | some r => some r
      | none => go f s'

/-- The next visit after the one with the list `l`. -/
def play (f : Nat) (l : List It) : Option (List It × Nat × Nat) :=
  go f (.E, [.n 1], .n 0 :: .n 0 :: .n 0 :: .n 6 :: .n 4 :: .n 5 :: l, 0, 0)

theorem atHome_sound {s : Sta} {p : List It} {a b : Nat} (h : atHome s = some (p, a, b)) :
    s.cnt j = a + b * j ∧ denS j k y [] X s = home (den j k y (X (a + b * j)) p) := by
  unfold atHome at h
  split at h
  · cases h; refine ⟨rfl, ?_⟩
    rw [den_norm]; rfl
  · cases h

theorem go_sound (hX : Far X M) {p : List It} {a b : Nat} : ∀ (f : Nat) {s : Sta}, go f s = some (p, a, b) →
    s.cnt j ≤ a + b * j ∧ (a + b * j ≤ M → Gos (denS j k y [] X s) (home (den j k y (X (a + b * j)) p)))
  | 0, _, h => by cases h
  | f + 1, s, h => by
    unfold go at h
    split at h
    · cases h
    · rename_i s' h1
      have ⟨h2, h3⟩ := stp_sound (j := j) (k := k) (y := y) hX (fun _ => rfl) h1
      split at h
      · rename_i r hr
        cases h
        have ⟨h4, h5⟩ := atHome_sound (j := j) (k := k) (y := y) (X := X) hr
        rw [h4] at h2 h3; rw [h5] at h3
        exact ⟨h2, h3⟩
      · have ⟨h4, h5⟩ := go_sound hX f h
        exact ⟨Nat.le_trans h2 h4, fun hM => (h3 (Nat.le_trans h4 hM)).trans (h5 hM)⟩

/-- **An ending is one evaluation**, for all j and k and every list `X` that allows the passes. -/
theorem ending (hX : Far X M) {f : Nat} {l p : List It} {a b : Nat} (h : play f l = some (p, a, b)) (hM : a + b * j ≤ M) :
    Gos (home (den j k y (X 0) l)) (home (den j k y (X (a + b * j)) p)) := by
  have := (go_sound (k := k) (y := y) hX f h).2 hM
  rwa [show denS j k y [] X _ = home (den j k y (X 0) l) by simp only [denS, Nat.zero_mul]; rfl] at this

end H39050.Endings
