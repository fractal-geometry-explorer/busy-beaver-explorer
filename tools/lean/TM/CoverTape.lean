import TM.Basic
import TM.Cover

/-!
# Coverage statements about tapes

Glue between `TM.Cover` (words) and machine configurations.  A configuration is written as a word over
`Option Bool`: the cells left of the head from left to right, `none` for the head, the cells from the head cell on.
`lcells w` and `rcells w` read the two sides back; the configuration of `w` in state `q` with the tape `T` after the
word is `⟨rapp (lcells w) blank, app (rcells w) T, q⟩` (`rapp` lays a word down leftwards, so the left stream is
nearest cell first).  The `simp` lemmas turn a matched pattern (`x ++ [..] ++ pow u k ++ none :: ..`, gaps `x` with
`NoHead x`) into the `cons`/`rep` form that rule theorems are stated in.
-/

namespace TM.Cover

/-- A cell, or the head marker `none`. -/
abbrev Sym := Option Bool

/-- All cells of a word, head markers dropped. -/
def cells : List Sym → List Bool
  | [] => []
  | none :: w => cells w
  | some b :: w => b :: cells w

/-- The cells before the head marker. -/
def lcells : List Sym → List Bool
  | [] => []
  | none :: _ => []
  | some b :: w => b :: lcells w

/-- The cells after the head marker. -/
def rcells : List Sym → List Bool
  | [] => []
  | none :: w => cells w
  | some _ :: w => rcells w

/-- A word without head marker, in the form a `gap [some false, some true]` gives it. -/
def NoHead (x : List Sym) : Prop := ∀ c, c ∈ x → c ∈ [some false, some true]

/-- A word laid down leftwards: its last cell ends up nearest the head. -/
def rapp : List Bool → Tape → Tape
  | [], s => s
  | a :: w, s => rapp w (cons a s)

theorem NoHead.tail {c : Sym} {x : List Sym} (h : NoHead (c :: x)) : NoHead x :=
  fun d hd => h d (List.mem_cons_of_mem _ hd)

theorem NoHead.head {c : Sym} {x : List Sym} (h : NoHead (c :: x)) : ∃ b, c = some b := by
  have := h c List.mem_cons_self
  cases c with
  | none => simp at this
  | some b => exact ⟨b, rfl⟩

theorem cells_append : ∀ (x w : List Sym), cells (x ++ w) = cells x ++ cells w
  | [], _ => rfl
  | none :: x, w => by simp [cells, cells_append x w]
  | some b :: x, w => by simp [cells, cells_append x w]

theorem lcells_append : ∀ {x : List Sym} (_ : NoHead x) (w : List Sym), lcells (x ++ w) = cells x ++ lcells w
  | [], _, _ => rfl
  | c :: x, h, w => by
    obtain ⟨b, rfl⟩ := h.head
    simp [lcells, cells, lcells_append h.tail w]

theorem rcells_append : ∀ {x : List Sym} (_ : NoHead x) (w : List Sym), rcells (x ++ w) = rcells w
  | [], _, _ => rfl
  | c :: x, h, w => by
    obtain ⟨b, rfl⟩ := h.head
    simp [rcells, rcells_append h.tail w]

theorem cells_pow (u : List Sym) : ∀ n, cells (pow u n) = pow (cells u) n
  | 0 => rfl
  | n + 1 => by simp [pow, cells_append, cells_pow u n]

theorem noHead_nil : NoHead [] := fun _ h => by cases h

theorem noHead_cons (b : Bool) {x : List Sym} (h : NoHead x) : NoHead (some b :: x) := by
  intro c hc
  cases List.mem_cons.mp hc with
  | inl h' => cases b <;> simp [h']
  | inr h' => exact h c h'

theorem noHead_append {x y : List Sym} (hx : NoHead x) (hy : NoHead y) : NoHead (x ++ y) := by
  intro c hc
  cases List.mem_append.mp hc with
  | inl h => exact hx c h
  | inr h => exact hy c h

theorem noHead_pow {u : List Sym} (h : NoHead u) : ∀ n, NoHead (pow u n)
  | 0 => noHead_nil
  | n + 1 => noHead_append h (noHead_pow h n)

theorem rapp_append : ∀ (u v : List Bool) (s : Tape), rapp (u ++ v) s = rapp v (rapp u s)
  | [], _, _ => rfl
  | a :: u, v, s => rapp_append u v (cons a s)

theorem rapp_eq (u : List Bool) (s : Tape) : rapp u s = app u.reverse s := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih =>
    show rapp u (cons a s) = _
    rw [ih, List.reverse_cons, ← app_app]; rfl

theorem pow_append_comm (u : List α) : ∀ n, pow u n ++ u = u ++ pow u n
  | 0 => by simp [pow]
  | n + 1 => by simp only [pow, List.append_assoc]; rw [pow_append_comm u n]

theorem app_pow (u : List Bool) (s : Tape) : ∀ n, app (pow u n) s = rep n u s
  | 0 => rfl
  | n + 1 => by show app (u ++ pow u n) s = _; rw [← app_app, app_pow u s n]; rfl

theorem reverse_pow (u : List α) : ∀ n, (pow u n).reverse = pow u.reverse n
  | 0 => rfl
  | n + 1 => by
    show (u ++ pow u n).reverse = _
    rw [List.reverse_append, reverse_pow u n, pow_append_comm]; rfl

/-- A repeated word laid down leftwards is the reversed word repeated. -/
theorem rapp_pow (u : List Bool) (s : Tape) (n : Nat) : rapp (pow u n) s = rep n u.reverse s := by
  rw [rapp_eq, reverse_pow, app_pow]

/-- A repeated 3-cell word moves past one more copy of itself. -/
theorem rep_cons3 (n : Nat) (a b c : Bool) (s : Tape) :
    rep n [a, b, c] (cons a (cons b (cons c s))) = cons a (cons b (cons c (rep n [a, b, c] s))) :=
  rep_app_comm n [a, b, c] s

/-- `(a b a)^n a b = a b (a a b)^n`. -/
theorem rep_rot3 (n : Nat) (a b : Bool) (s : Tape) :
    rep n [a, b, a] (cons a (cons b s)) = cons a (cons b (rep n [a, a, b] s)) :=
  (rep_rotate n [a, b] [a, a, b] [a, b, a] rfl s).symm

theorem app_append (u v : List Bool) (s : Tape) : app (u ++ v) s = app u (app v s) := (app_app u v s).symm

end TM.Cover
