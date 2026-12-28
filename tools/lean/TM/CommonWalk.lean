import TM.FallWalk
import TM.PowSieve

/-!
# Maps on several numbers as a walk on one number

For a map on a few numbers (block lengths) that only looks at their last binary digits and at whether they are small.  Every number is
kept as a pair `(m, b)`, standing for `m n + b` with one common number `n`: its binary digits are read from the end, and the pairs are the
state of a walk on `n` (`TM/FallWalk.lean`), which does many moves at once.  When every `m` is a multiple of the smallest one, that number
becomes the new `n`, so the pairs stay small.

A machine gives a `Model` (its map on pairs, and how to change all pairs of a state) with its `Laws`; `rule` is then the rule of the walk.
The second half has the run-length sides `(g, b)`, `g` 0s and then `b` 1s, with pairs for the blocks of 1s.
-/

set_option autoImplicit false

namespace TM.CommonWalk

open TM.MixedWalk (Walk)

/-- The number `m n + b`, for the unread `n`. -/
structure L where
  m : Nat
  b : Int
  deriving DecidableEq

def cst (b : Int) : L := ⟨0, b⟩

def V (n : Nat) (l : L) (x : Nat) : Prop := (x : Int) = l.m * n + l.b

/-- At least 7 for every `n ≥ 2^27`. -/
def big (l : L) : Bool := l.m != 0 && decide (-2 ^ 26 ≤ l.b)

/-- Surely at least `k`, for `k ≤ 7`. -/
def ge (k : Nat) (l : L) : Bool := (l.m == 0 && decide ((k : Int) ≤ l.b)) || big l

def add (x y : L) (b : Int) : L := ⟨x.m + y.m, x.b + y.b + b⟩

/-- Two digits read. -/
def rd (r : Nat) (l : L) : L := ⟨4 * l.m, l.m * r + l.b⟩

/-- `k (w.m n + w.b) + b'`. -/
def over (w l : L) : L := let k := l.m / w.m; ⟨k, l.b - k * w.b⟩

/-- The smaller `m > 0`. -/
def low (w x : L) : L := if x.m != 0 && (w.m == 0 || x.m < w.m) then x else w

structure Model (S : Type) where
  /-- One move, where the pairs decide it. -/
  tr : S → Option S
  map : (L → L) → S → S
  all : (L → Bool) → S → Bool
  /-- The pair with the smallest `m > 0`. -/
  least : S → L

variable {S C : Type}

/-- `tr` as long as it can. -/
@[specialize M] def goes (M : Model S) : Nat → S → S
  | 0, s => s
  | f + 1, s => match M.tr s with
    | none => s
    | some s' => goes M f s'

/-- `go s`: read two digits.  `new w s`: every `m` is a multiple of that of `w`, so go on with the number `w`. -/
inductive Sym (S : Type) where
  | go (s : S)
  | new (w : L) (s : S)

def Sym.st : Sym S → S
  | .go s => s
  | .new _ s => s

@[specialize M] def pack (M : Model S) (s : S) : Sym S :=
  let w := M.least s
  if 1 < w.m && decide (-2 ^ 26 ≤ w.b) && M.all (fun x => x.m % w.m == 0) s then .new w s else .go s

@[specialize M] def nxt (M : Model S) (s : Sym S) (r : Nat) : Option (Sym S × Int) :=
  match s with
  | .go s => some (pack M (goes M 1000 (M.map (rd r) s)), 0)
  | .new w s => if 0 < w.m ∧ -2 ^ 26 ≤ w.b ∧ M.all (fun x => x.m % w.m == 0) s = true then some (.go (M.map (over w) s), w.b) else none

@[specialize M] def walk (M : Model S) : Walk (Sym S) where
  bits s := match s with
    | .go _ => 2
    | .new .. => 0
  mul s := match s with
    | .go _ => 1
    | .new w _ => if w.m = 0 then 1 else w.m
  nxt := nxt M
  need _ := 2 ^ 30

/-! ## Values -/

theorem v_cst {n x : Nat} {b : Int} : V n (cst b) x ↔ (x : Int) = b := by simp [V, cst]

theorem v_k {n x k : Nat} {l : L} (v : V n l x) (e : l = cst k) : x = k := by
  subst e; have := v_cst.mp v; omega

theorem v_m0 {n x : Nat} {l : L} (v : V n l x) (e : l.m = 0) : (x : Int) = l.b := by
  unfold V at v; rw [v, e]; simp

theorem big_ge {n x : Nat} {l : L} (hn : 2 ^ 27 ≤ n) (v : V n l x) (hb : big l = true) : 7 ≤ x := by
  simp only [big, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hb
  obtain ⟨h1, h2⟩ := hb
  unfold V at v
  have : n ≤ l.m * n := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h1)
  have : (n : Int) ≤ l.m * n := by exact_mod_cast this
  omega

theorem ge_ok {n x k : Nat} {l : L} (hn : 2 ^ 27 ≤ n) (hk : k ≤ 7) (v : V n l x) (h : ge k l = true) : k ≤ x := by
  simp only [ge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · have := v_m0 v h.1; omega
  · exact Nat.le_trans hk (big_ge hn v h)

/-- With `4 ∣ m`: the remainder and the quotient. -/
theorem v_four {n x : Nat} {l : L} (v : V n l x) (hm : l.m % 4 = 0) :
    ((x % 4 : Nat) : Int) = l.b % 4 ∧ V n ⟨l.m / 4, l.b / 4⟩ (x / 4) := by
  unfold V at *
  have e : (l.m : Int) * n = 4 * ((l.m / 4 : Nat) * (n : Int)) := by
    have : l.m = 4 * (l.m / 4) := by omega
    generalize l.m / 4 = k at *
    rw [this]; push_cast; grind
  simp only
  generalize ((l.m / 4 : Nat) : Int) * n = y at *
  omega

theorem v_two {n x : Nat} {l : L} (v : V n l x) (hm : l.m % 2 = 0) :
    ((x % 2 : Nat) : Int) = l.b % 2 ∧ V n ⟨l.m / 2, l.b / 2⟩ (x / 2) := by
  unfold V at *
  have e : (l.m : Int) * n = 2 * ((l.m / 2 : Nat) * (n : Int)) := by
    have : l.m = 2 * (l.m / 2) := by omega
    generalize l.m / 2 = k at *
    rw [this]; push_cast; grind
  simp only
  generalize ((l.m / 2 : Nat) : Int) * n = y at *
  omega

theorem v_sub {n x : Nat} {l : L} (v : V n l x) (k : Nat) (h : k ≤ x) : V n ⟨l.m, l.b - k⟩ (x - k) := by
  unfold V at *; simp only; omega

theorem v_add {n x y : Nat} {l w : L} (v : V n l x) (u : V n w y) (k : Nat) : V n (add l w k) (x + y + k) := by
  unfold V add at *; push_cast; rw [v, u]; grind

theorem v_mul {n x : Nat} {l : L} (v : V n l x) (k : Nat) : V n ⟨k * l.m, k * l.b⟩ (k * x) := by
  unfold V at *; push_cast; rw [v]; grind

/-! ## The rule -/

structure Laws (M : Model S) (Is : Nat → S → C → Prop) (R : C → C → Prop) : Prop where
  map_is : ∀ {n n' : Nat} {g : L → L} {k : L → Bool} {s : S} {f : C}, (∀ l x, k l = true → V n l x → V n' (g l) x) → Is n s f →
    M.all k s = true → Is n' (M.map g s) f
  all_true : ∀ s, M.all (fun _ => true) s = true
  tr_ok : ∀ {n : Nat} {s s' : S} {f : C}, 2 ^ 27 ≤ n → Is n s f → M.tr s = some s' → ∃ f', R f f' ∧ Is n s' f'

variable {M : Model S} {Is : Nat → S → C → Prop} {R : C → C → Prop} {A : C → Prop}

/-- What the passes hand on: a state with `A` behind the pairs. -/
def P (Is : Nat → S → C → Prop) (A : C → Prop) (s : Sym S) (n : Nat) : Prop := ∃ f, Is n s.st f ∧ A f

theorem pack_st (s : S) : (pack M s).st = s := by unfold pack; simp only; split <;> rfl

theorem goes_ok (H : Laws M Is R) (hA : ∀ f f', A f → R f f' → A f') {n : Nat} (hn : 2 ^ 27 ≤ n) :
    ∀ (k : Nat) (s : S) (f : C), Is n s f → A f → ∃ f', Is n (goes M k s) f' ∧ A f' := by
  intro k
  induction k with
  | zero => intro s f h e; exact ⟨f, h, e⟩
  | succ k ih =>
    intro s f h e
    unfold goes
    split
    · exact ⟨f, h, e⟩
    · next s' hs =>
      obtain ⟨g, h1, h2⟩ := H.tr_ok hn h hs
      exact ih s' g h2 (hA _ _ e h1)

theorem rule (H : Laws M Is R) (hA : ∀ f f', A f → R f f' → A f') : FallWalk.Rule (walk M) (P Is A) := by
  intro s q r s' a hr hn hx hP
  obtain ⟨f, hi, ht⟩ := hP
  cases s with
  | go s =>
    simp only [walk] at hr hn hi ⊢
    simp only [walk, nxt] at hx
    cases hx
    have h1 : Is q (M.map (rd r) s) f := H.map_is (k := fun _ => true) (fun l x _ v => by
      unfold V rd at *; rw [v]; push_cast; grind) hi (H.all_true s)
    obtain ⟨f', h2, h3⟩ := goes_ok H hA (n := q) (by omega) 1000 _ f h1 ht
    exact ⟨q, ⟨f', by rw [pack_st]; exact h2, h3⟩, by simp⟩
  | new w s =>
    simp only [walk] at hr hn hi ⊢
    simp only [walk, nxt] at hx
    split at hx
    case isFalse => cases hx
    next hc =>
    cases hx
    obtain ⟨h1, h2, h3⟩ := hc
    have hr' : r = 0 := by simpa using hr
    subst hr'
    simp only [Nat.pow_zero, Nat.one_mul, Nat.add_zero] at hn hi
    rw [ite_eq_right (by omega)]
    have h4 : (q : Int) ≤ w.m * q := by exact_mod_cast Nat.le_mul_of_pos_left q h1
    obtain ⟨n', hn'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (w.m : Int) * q + w.b by omega)
    refine ⟨n', ⟨f, ?_, ht⟩, hn'.symm⟩
    refine H.map_is (k := fun x => x.m % w.m == 0) (fun l x hk v => ?_) hi h3
    have hd : l.m = w.m * (l.m / w.m) := by
      have := Nat.div_add_mod l.m w.m
      have : l.m % w.m = 0 := by simpa using hk
      omega
    unfold V over at *
    simp only
    generalize l.m / w.m = k at *
    rw [← hn', v, hd]; push_cast; grind

theorem mul_pos (s : Sym S) : 0 < (walk M).mul s := by
  cases s <;> simp only [walk]
  · decide
  · split <;> omega

/-! ## Run-length sides -/

/-- One side of the tape, nearest the head first: `g` 0s, then `b` 1s; blank beyond. -/
abbrev Side := List (Nat × Nat)
abbrev SideL := List (Nat × L)

inductive Each (n : Nat) : SideL → Side → Prop
  | nil : Each n [] []
  | cons {g : Nat} {l : L} {x : Nat} {ls : SideL} {xs : Side} : V n l x → Each n ls xs → Each n ((g, l) :: ls) ((g, x) :: xs)

def dec : Side → Tape
  | [] => blank
  | (g, b) :: s => rep g [false] (rep b [true] (dec s))

def hd : Side → Bool
  | [] => false
  | (_ + 1, _) :: _ => false
  | (0, _ + 1) :: _ => true
  | (0, 0) :: s => hd s

def pop : Side → Side
  | [] => []
  | (g + 1, b) :: s => (g, b) :: s
  | (0, b + 2) :: s => (0, b + 1) :: s
  | (0, 1) :: s => s
  | (0, 0) :: s => pop s

def push1s (n : Nat) : Side → Side
  | (0, b) :: s => (0, b + n) :: s
  | s => if n = 0 then s else (0, n) :: s

def push0s (n : Nat) : Side → Side
  | [] => []
  | (g, b) :: s => (g + n, b) :: s

/-- `hd` on pairs; blocks of 0 cells are not read. -/
def hdL : SideL → Option Bool
  | [] => some false
  | (_ + 1, _) :: _ => some false
  | (0, b) :: _ => if ge 1 b then some true else none

def popL : SideL → Option SideL
  | [] => some []
  | (g + 1, b) :: s => some ((g, b) :: s)
  | (0, b) :: s => if b = cst 1 then some s else if ge 2 b then some ((0, ⟨b.m, b.b - 1⟩) :: s) else none

def push1L (l : L) : SideL → Option SideL
  | (0, b) :: s => some ((0, add b l 0) :: s)
  | s => if l = cst 0 then some s else if ge 1 l then some ((0, l) :: s) else none

def push0L (n : Nat) : SideL → SideL
  | [] => []
  | (g, b) :: s => (g + n, b) :: s

variable {n : Nat} {l l' : SideL} {x : Side}

theorem hd_ok (hn : 2 ^ 27 ≤ n) (e : Each n l x) {b : Bool} (h : hdL l = some b) : hd x = b := by
  cases e with
  | nil => cases h; rfl
  | @cons g l y ls xs v e =>
    cases g with
    | succ g => cases h; rfl
    | zero =>
      simp only [hdL] at h
      split at h
      · next h1 =>
        cases h
        obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by have := ge_ok hn (by omega) v h1; omega⟩
        rfl
      · cases h

theorem pop_ok (hn : 2 ^ 27 ≤ n) (e : Each n l x) (h : popL l = some l') : Each n l' (pop x) := by
  cases e with
  | nil => cases h; exact .nil
  | @cons g l y ls xs v e =>
    cases g with
    | succ g => cases h; exact .cons v e
    | zero =>
      simp only [popL] at h
      split at h
      · next h1 => cases h; have := v_k (k := 1) v h1; subst this; exact e
      split at h
      · next h1 =>
        cases h
        obtain ⟨k, rfl⟩ : ∃ k, y = k + 2 := ⟨y - 2, by have := ge_ok hn (by omega) v h1; omega⟩
        exact .cons (v_sub v 1 (by omega)) e
      · cases h

theorem push1_ok (hn : 2 ^ 27 ≤ n) (e : Each n l x) {w : L} {k : Nat} (hw : V n w k) (h : push1L w l = some l') : Each n l' (push1s k x) := by
  have key : ∀ (ls : SideL) (xs : Side), Each n ls xs → (if w = cst 0 then some ls else if ge 1 w then some ((0, w) :: ls) else none) = some l' →
      Each n l' (if k = 0 then xs else (0, k) :: xs) := by
    intro ls xs e h
    split at h
    · next h1 => cases h; rw [ite_eq_left (v_k (k := 0) hw h1)]; exact e
    split at h
    · next h1 =>
      cases h
      rw [ite_eq_right (by have := ge_ok hn (by omega) hw h1; omega)]
      exact .cons hw e
    · cases h
  cases e with
  | nil => exact key _ _ .nil h
  | @cons g l y ls xs v e =>
    cases g with
    | succ g => exact key _ _ (.cons v e) h
    | zero => cases h; exact .cons (v_add v hw 0) e

theorem push0_ok (k : Nat) (e : Each n l x) : Each n (push0L k l) (push0s k x) := by
  cases e with
  | nil => exact .nil
  | cons v e => exact .cons v e

theorem Each.map {n' : Nat} {g : L → L} {k : L → Bool} (hg : ∀ l x, k l = true → V n l x → V n' (g l) x)
    (e : Each n l x) (hk : l.all (fun p => k p.2) = true) : Each n' (l.map fun p => (p.1, g p.2)) x := by
  induction e with
  | nil => exact .nil
  | cons v _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hk
    exact .cons (hg _ _ hk.1 v) (ih hk.2)

/-! ## The start and the end -/

def symb (N x : Nat) : L := if x = N then ⟨1, 0⟩ else cst x

theorem symb_v (N x : Nat) : V N (symb N x) x := by
  unfold symb; split
  · next h => subst h; simp [V]
  · simp [V, cst]

theorem symb_all (N : Nat) : ∀ s : Side, Each N (s.map fun p => (p.1, symb N p.2)) s
  | [] => .nil
  | (_, x) :: s => .cons (symb_v N x) (symb_all N s)

/-- The largest block. -/
def top (s : Side) (w : Nat) : Nat := s.foldl (fun w p => Nat.max w p.2) w

theorem rep_in : ∀ (a : Nat) (X : Tape) (i : Nat), i < a → rep a [true] X i = true
  | 0, _, _, h => by omega
  | _ + 1, _, 0, _ => rfl
  | a + 1, X, i + 1, h => rep_in a X i (by omega)

theorem rep_out (w : Bool) : ∀ (a : Nat) (X : Tape) (j : Nat), rep a [w] X (a + j) = X j
  | 0, X, j => by rw [Nat.zero_add]; rfl
  | a + 1, X, j => by rw [show a + 1 + j = (a + j) + 1 by omega]; exact rep_out w a X j

/-- A block of `b ≥ 1` cells has a 1 at distance `b - 1` or more. -/
theorem dec_far : ∀ (s : Side) (g b : Nat), (g, b) ∈ s → 0 < b → ∃ i, b ≤ i + 1 ∧ dec s i = true
  | (g', b') :: s, g, b, h, h0 => by
    rcases List.mem_cons.mp h with h | h
    · cases h
      refine ⟨g' + (b' - 1), by omega, ?_⟩
      show rep g' [false] _ _ = true
      rw [rep_out]; exact rep_in b' _ _ (by omega)
    · obtain ⟨i, h1, h2⟩ := dec_far s g b h h0
      refine ⟨g' + (b' + i), by omega, ?_⟩
      show rep g' [false] _ _ = true
      rw [rep_out, rep_out]; exact h2

/-- Some block of the side is longer than `T`. -/
def above (T n : Nat) (l : SideL) : Bool := l.any fun p => decide ((T : Int) < p.2.m * n + p.2.b)

theorem Each.mem (e : Each n l x) {p : Nat × L} (hp : p ∈ l) : ∃ y, (p.1, y) ∈ x ∧ V n p.2 y := by
  induction e with
  | nil => cases hp
  | cons v _ ih =>
    rcases List.mem_cons.mp hp with h | h
    · subst h; exact ⟨_, List.mem_cons_self, v⟩
    · obtain ⟨y, h1, h2⟩ := ih h; exact ⟨y, List.mem_cons_of_mem _ h1, h2⟩

theorem above_far {T : Nat} (e : Each n l x) (h : above T n l = true) : ∃ i, T ≤ i ∧ dec x i = true := by
  obtain ⟨p, hp, h3⟩ := List.any_eq_true.mp h
  have h3 := of_decide_eq_true h3
  obtain ⟨y, hy, v⟩ := e.mem hp
  unfold V at v
  obtain ⟨i, h4, h5⟩ := dec_far x _ y hy (by omega)
  exact ⟨i, by omega, h5⟩

end TM.CommonWalk

#print axioms TM.CommonWalk.rule
