import Map
import TM.History

/-!
# Few single blocks `A [a]` lead to a halt

The phase map `next` of `Map.lean`, one phase at a time (`turn`).  The walk stops at the halts, and also in front of a shape that the map
steps raw, so the count covers both.

Take two single blocks `a < a'` whose runs go through the same phases.  The lists of the two runs then have the same shape at every phase
(`Ord`), and each number of the first run is smaller than the same number of the second, except for some constants that are left where groups
of b's were used up.  These constants are few (0, 2, 3 at the left end) and no two of them stand side by side (`Low`), so no phase stops because
of them: a phase stops only when a number that differs in the two runs has a certain small value.  This value is part of the kind of the
phase (`kind`, 15 kinds).  So the two runs cannot both stop (`ord_step`).

`few`: of all starts `A [a]`, `a ≥ 0`, fewer than `16^(R + 1)` halt, or meet a raw shape, within `R + 1` phases.  `runs`: from all others the
machine makes at least `R` steps.
-/

set_option autoImplicit false

namespace H4905.Few

open TM TM.History

/-- One phase; `none` is a halt or a shape that the map steps raw. -/
def turn (s : State) : Option State :=
  match next s with
  | some (.raw _) => none
  | o => o

theorem turn_next {s t : State} (h : turn s = some t) : next s = some t := by
  unfold turn at h; split at h
  · cases h
  · exact h

theorem turn_raw {s : State} (h : next s = rawNext (toF s)) : turn s = none := by
  unfold turn; rw [h]; unfold rawNext
  cases TM.fstep trans (toF s) <;> rfl

theorem turn_go {s t : State} (h : turn s = some t) : ∃ n, 0 < n ∧ steps n (toF s).toCfg = some (toF t).toCfg := by
  have l := step_rel s _ rfl
  rw [turn_next h] at l
  obtain ⟨_, ⟨n, e⟩, rfl⟩ := l
  exact ⟨n + 1, by omega, e⟩

/-! ## Two lists in order -/

/-- The constants inside a list at the left end, by the number `n` of blocks to the right of them. -/
def K (c n : Nat) : Prop := (c = 0 ∧ n = 1) ∨ (c = 2 ∧ 3 ≤ n) ∨ (c = 3 ∧ 2 ≤ n)

/-- Blocks at the left end: the first list is below the second, except for equal numbers `K` that stand alone inside.  The last block after an
empty one is even.  The flag says whether an equal number may be put in front. -/
inductive La : Bool → List Nat → List Nat → Prop
  | nil : La true [] []
  | lt {b x y xs ys} : x < y → La b xs ys → La true (x :: xs) (y :: ys)
  | mid {x xs ys} : K x xs.length → (x = 0 → ∀ u v, xs = [u] → ys = [v] → u % 2 = 0 ∧ v % 2 = 0) → La true xs ys →
      La false (x :: xs) (x :: ys)

/-- Blocks on the way back from the right end, nearest first, with `n` blocks nearer than the first of the list.  Here the constants are 1
larger, and a constant `E` can stand at the far end.  `o` is what is known when the constant 1 stands inside. -/
inductive Rt (E : Nat → Prop) (o : Prop) : Bool → Nat → List Nat → List Nat → Prop
  | nil {n} : Rt E o true n [] []
  | lt {b n x y xs ys} : x < y → Rt E o b (n + 1) xs ys → Rt E o true n (x :: xs) (y :: ys)
  | mid {n c xs ys} : K c n → (c = 0 → o) → xs ≠ [] → Rt E o true (n + 1) xs ys → Rt E o false n ((c + 1) :: xs) ((c + 1) :: ys)
  | last {n x} : E x → Rt E o true n [x] [x]

def Two (x : Nat) : Prop := 2 ≤ x
def No (_ : Nat) : Prop := False

variable {E : Nat → Prop} {o : Prop} {b : Bool} {n : Nat} {xs ys : List Nat}

theorem la_len (h : La b xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | lt _ _ ih => simp [ih]
  | mid _ _ _ ih => simp [ih]

theorem rt_len (h : Rt E o b n xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | lt _ _ ih => simp [ih]
  | mid _ _ _ _ ih => simp [ih]
  | last _ => rfl

theorem len_ne (h : xs.length = ys.length) (e : xs ≠ []) : ∃ x xs' y ys', xs = x :: xs' ∧ ys = y :: ys' := by
  match xs, ys, h, e with
  | [], _, _, e => exact (e rfl).elim
  | _ :: _, _ :: _, _, _ => exact ⟨_, _, _, _, rfl, rfl⟩

theorem len_nil (h : xs.length = ys.length) : xs = [] ↔ ys = [] := by
  rw [← List.length_eq_zero_iff, h, List.length_eq_zero_iff]

theorem addLast_cons (d x : Nat) {l : List Nat} (h : l ≠ []) : addLast d (x :: l) = x :: addLast d l := by
  cases l with
  | nil => exact (h rfl).elim
  | cons _ _ => rfl

theorem rt_o {o' : Prop} (h : Rt E o b n xs ys) (hn : 1 ≤ n) (i : n = 1 → o → o') : Rt E o' b n xs ys := by
  induction h with
  | nil => exact .nil
  | lt l _ ih => exact .lt l (ih (by omega) fun e => by omega)
  | mid k f e _ ih => exact .mid k (fun c => i (by unfold K at k; omega) (f c)) e (ih (by omega) fun e => by omega)
  | last h => exact .last h

/-- The drains add to the last number, and what they add differs. -/
theorem rt_add {g g' : Nat} (hg : g < g') (h : Rt Two o b n xs ys) (e : xs ≠ []) : Rt No o b n (addLast g xs) (addLast g' ys) := by
  induction h with
  | nil => exact (e rfl).elim
  | @lt b n x y xs ys l h ih =>
    by_cases e : xs = []
    · obtain rfl := e
      obtain rfl := (len_nil (rt_len h)).1 rfl
      exact .lt (show x + g < y + g' by omega) .nil
    · rw [addLast_cons _ _ e, addLast_cons _ _ fun e' => e ((len_nil (rt_len h)).2 e')]
      exact .lt l (ih e)
  | @mid n c xs ys k f e₁ h ih =>
    rw [addLast_cons _ _ e₁, addLast_cons _ _ fun e' => e₁ ((len_nil (rt_len h)).2 e')]
    exact .mid k f (addLast_ne _ _ e₁) (ih e₁)
  | @last n x _ => exact .lt (show x + g < x + g' by omega) .nil

/-- The same number added to the last one. -/
theorem rt_same (g : Nat) (h : Rt No o b n xs ys) : Rt No o b n (addLast g xs) (addLast g ys) := by
  induction h with
  | nil => exact .nil
  | @lt b n x y xs ys l h ih =>
    by_cases e : xs = []
    · obtain rfl := e
      obtain rfl := (len_nil (rt_len h)).1 rfl
      exact .lt (show x + g < y + g by omega) .nil
    · rw [addLast_cons _ _ e, addLast_cons _ _ fun e' => e ((len_nil (rt_len h)).2 e')]
      exact .lt l ih
  | @mid n c xs ys k f e₁ h ih =>
    rw [addLast_cons _ _ e₁, addLast_cons _ _ fun e' => e₁ ((len_nil (rt_len h)).2 e')]
    exact .mid k f (addLast_ne _ _ e₁) ih
  | last h => exact h.elim

/-- Constants behind the last number. -/
theorem rt_app {u : List Nat} {c : Bool} (h : Rt No o b n xs ys) (e : xs ≠ []) (hu : Rt Two o c (n + xs.length) u u) :
    Rt Two o b n (xs ++ u) (ys ++ u) := by
  induction h with
  | nil => exact (e rfl).elim
  | @lt b n x y xs ys l h ih =>
    rw [List.length_cons, show n + (xs.length + 1) = n + 1 + xs.length by omega] at hu
    by_cases e : xs = []
    · obtain rfl := e
      obtain rfl := (len_nil (rt_len h)).1 rfl
      exact .lt l hu
    · exact .lt l (ih e hu)
  | @mid n c xs ys k f e₁ h ih =>
    rw [List.length_cons, show n + (xs.length + 1) = n + 1 + xs.length by omega] at hu
    exact .mid k f (by simp [e₁]) (ih e₁ hu)
  | last h => exact h.elim

/-- The larger list has no block 0. -/
theorem rt_zero (h : Rt Two o b n xs ys) : 0 ∉ ys := by
  induction h with
  | nil => simp
  | lt l _ ih => simp only [List.mem_cons, not_or]; exact ⟨by omega, ih⟩
  | mid _ _ _ _ ih => simp only [List.mem_cons, not_or]; exact ⟨by omega, ih⟩
  | last h => simp only [List.mem_cons, List.not_mem_nil, or_false]; unfold Two at h; omega

theorem valid_big (n : Nat) (l : List Nat) : valid ((n + 2) :: l) = valid l := by cases n <;> rfl

/-- If the smaller list has no block 0, the drains can pass the larger one. -/
theorem rt_valid (h : Rt Two o b n xs ys) : 0 ∉ xs → valid ys = true := by
  induction h with
  | nil => intro _; rfl
  | @lt b n x y xs ys l h ih =>
    intro n; simp only [List.mem_cons, not_or] at n
    obtain ⟨y, rfl⟩ : ∃ k, y = k + 2 := ⟨y - 2, by omega⟩
    rw [valid_big]; exact ih n.2
  | @mid n c xs ys k f e h ih =>
    intro n; simp only [List.mem_cons, not_or] at n
    have v := ih n.2
    rcases (by unfold K at k; omega : c = 0 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl
    · cases h with
      | nil => exact (e rfl).elim
      | @lt b _ x y xs ys l h =>
        have n := n.2; simp only [List.mem_cons, not_or] at n
        obtain ⟨y, rfl⟩ : ∃ k, y = k + 2 := ⟨y - 2, by omega⟩
        rw [valid_big] at v; exact v
      | @last _ x h =>
        obtain ⟨y, rfl⟩ : ∃ k, x = k + 2 := ⟨x - 2, by unfold Two at h; omega⟩
        rfl
    · exact v
    · exact v
  | @last n x h =>
    intro _
    obtain ⟨y, rfl⟩ : ∃ k, x = k + 2 := ⟨x - 2, by unfold Two at h; omega⟩
    rw [valid_big]; rfl

/-! ## Two states in order -/

/-- The groups of b's: the same patches, and fewer b's in every group. -/
inductive Sg : List (Nat × Nat) → List (Nat × Nat) → Prop
  | one {g g'} : g < g' → Sg [(0, g)] [(0, g')]
  | cons {p g g' r r'} : p = 1 ∨ p = 2 → g < g' → Sg r r' → Sg ((p, g) :: r) ((p, g') :: r')

/-- The nearest patch is none or `P_1`. -/
def Near1 (s : List (Nat × Nat)) : Prop := ∃ p g r, s = (p, g) :: r ∧ p ≤ 1

/-- If a single block is left, it is even. -/
def Ev (xs ys : List Nat) : Prop := ∀ u v, xs = [u] → ys = [v] → u % 2 = 0 ∧ v % 2 = 0

/-- The same phase and shape, with the first state below the second. -/
inductive Ord : State → State → Prop
  | A {b x y xs ys} : x < y → La b xs ys → Ord (.A (x :: xs)) (.A (y :: ys))
  | S {b s s' xs ys} : Sg s s' → xs ≠ [] → La b xs ys → Ord (.S s xs) (.S s' ys)
  | S0 {b s s' x y xs ys} : Sg s s' → x < y → 2 ≤ xs.length → La b xs ys → Ord (.S ((1, 0) :: s) (x :: xs)) (.S ((1, 0) :: s') (y :: ys))
  | B {s s' x y} : Sg s s' → x < y → x % 2 = 0 → y % 2 = 0 → Ord (.B s [x]) (.B s' [y])
  | F4 {b s s' xs ys} : Sg s s' → xs ≠ [] → Near1 s ∨ 2 ≤ xs.length → La b xs ys → Ord (.F s [4] xs) (.F s' [4] ys)
  | F7 {b s s' x y xs ys} : Sg s s' → x < y → La b xs ys → Ord (.F s [7, 2] (x :: xs)) (.F s' [7, 2] (y :: ys))
  | F0 {b s s' T T' xs ys} : Sg s s' → T ≠ [] → xs ≠ [] → Rt Two (Ev xs ys) true xs.length T T' → La b xs ys →
      Ord (.F s (0 :: T) xs) (.F s' (0 :: T') ys)
  | F1 {b c s s' T T' x y xs ys} : Sg s s' → T ≠ [] → x < y → Rt Two (Ev (x :: xs) (y :: ys)) c (xs.length + 1) T T' → La b xs ys →
      Ord (.F s (0 :: T) (x :: xs)) (.F s' (0 :: T') (y :: ys))
  | R {b s s' z z' T T'} : Sg s s' → (z < z' ∨ z = 1 ∧ z' = 1) → T ≠ [] ∨ Near1 s → Rt Two (z % 2 = 1 ∧ z' % 2 = 1) b 1 T T' →
      Ord (.R s (z :: T)) (.R s' (z' :: T'))
  | R3 {g g' s s'} : g < g' → Sg s s' → Ord (.R ((3, g) :: s) [1, 1, 2]) (.R ((3, g') :: s') [1, 1, 2])
  | R0 {b x y T T'} : x < y → Rt No (x % 2 = 1 ∧ y % 2 = 1) b 1 T T' → Ord (.R [] (x :: T)) (.R [] (y :: T'))
  | T {b c T T' s s' xs ys} : T ≠ [] → Rt No (s % 2 = 1 ∧ s' % 2 = 1) c (xs.length + 1) T T' → s < s' → La b xs ys →
      Ord (.T T (s :: xs)) (.T T' (s' :: ys))
  | T0 {b l l' T T' s xs ys} : l < l' → Rt No False b (xs.length + 2) T T' → K (s + 1) xs.length → La true xs ys →
      Ord (.T (l :: T) (s :: xs)) (.T (l' :: T') (s :: ys))

/-- A number below `n`, or the parity. -/
def sm (n x : Nat) : Nat := if x < n then x else n + x % 2

theorem sm_eq {n x y : Nat} (h : x < y) (e : sm n x = sm n y) : n ≤ x ∧ x % 2 = y % 2 := by
  unfold sm at e; repeat' split at e
  all_goals omega

theorem sm_lt (n x : Nat) : sm n x < n + 2 := by unfold sm; split <;> omega

/-- The kind of a phase. -/
def kind : State → Nat
  | .A (x :: _) => sm 4 x
  | .S ((_, 0) :: (_, _ + 1) :: _) (x :: _) => 7 + sm 6 x
  | .S ((_, 0) :: _) _ => 6
  | .S (_ :: _) (x :: _) => sm 4 x
  | .B ((_, g) :: _) (x :: _) => if g < 2 then g else 2 + sm 6 x
  | .R ((_, g) :: _) (z :: T) => if g = 0 then 1 else if z = 0 then 2 else if 0 ∈ T then 3 else 4
  | .T (l :: T) _ => if l = 0 then 0 else if 2 ≤ l then 1 else (match T with | [] => 2 | l' :: _ => 2 + min l' 2)
  | _ => 0

theorem kind_lt (s : State) : kind s < 15 := by
  unfold kind
  repeat' split
  all_goals first | omega | (have := sm_lt 4 ‹Nat›; have := sm_lt 6 ‹Nat›; omega)

/-- What a phase does to two states in order. -/
def Keeps (x y : State) : Prop :=
  (turn x = none → turn y = none → False) ∧ ∀ x' y', turn x = some x' → turn y = some y' → Ord x' y'

theorem keep {x y x' y' : State} (hx : turn x = some x') (hy : turn y = some y') (o : Ord x' y') : Keeps x y := by
  refine ⟨fun h => ?_, fun a b h h' => ?_⟩
  · rw [hx] at h; cases h
  · rw [hx] at h; rw [hy] at h'; cases h; cases h'; exact o

theorem A_keeps {x y : Nat} (h : x < y) (l : La b xs ys) (k : sm 4 x = sm 4 y) : Keeps (.A (x :: xs)) (.A (y :: ys)) := by
  obtain ⟨h₁, h₂⟩ := sm_eq h k
  rcases Nat.mod_two_eq_zero_or_one x with p | p <;> have q := p <;> rw [h₂] at q
  · by_cases e : xs = []
    · obtain rfl := e
      obtain rfl := (len_nil (la_len l)).1 rfl
      have t : ∀ x, 4 ≤ x → x % 2 = 0 → turn (.A [x]) = some (.R [(0, x / 2 - 1)] [1, 1, 2]) := by
        intro x h p; simp [turn, next, nextA, h, p]
      exact keep (t x h₁ p) (t y (by omega) q) (.R (.one (by omega)) (.inr ⟨rfl, rfl⟩) (.inl (by simp)) (.mid (c := 0) (.inl ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) (by simp) (.last (Nat.le_refl 2))))
    · obtain ⟨c, r, c', r', rfl, rfl⟩ := len_ne (la_len l) e
      have t : ∀ x c r, 4 ≤ x → x % 2 = 0 → turn (.A (x :: c :: r)) = some (.F [(0, x / 2 - 1)] [4] (c :: r)) := by
        intro x c r h p; simp [turn, next, nextA, p, show x ≠ 1 by omega, show x ≠ 0 by omega]
      exact keep (t x _ _ h₁ p) (t y _ _ (by omega) q) (.F4 (.one (by omega)) e (.inl ⟨_, _, _, rfl, by omega⟩) l)
  · by_cases e : xs = []
    · obtain rfl := e
      obtain rfl := (len_nil (la_len l)).1 rfl
      have t : ∀ x, 5 ≤ x → x % 2 = 1 → turn (.A [x]) = some (.R [(0, x / 2 + 1)] [1]) := by
        intro x h p; simp [turn, next, nextA, h, p]
      exact keep (t x (by omega) p) (t y (by omega) q) (.R (.one (by omega)) (.inr ⟨rfl, rfl⟩) (.inr ⟨_, _, _, rfl, by omega⟩) .nil)
    · obtain ⟨c, r, c', r', rfl, rfl⟩ := len_ne (la_len l) e
      have t : ∀ x c r, 4 ≤ x → x % 2 = 1 → turn (.A (x :: c :: r)) = some (.S [(0, x / 2)] (c :: r)) := by
        intro x c r h p; simp [turn, next, nextA, p, show x ≠ 1 by omega]
      exact keep (t x _ _ h₁ p) (t y _ _ (by omega) q) (.S (.one (by omega)) e l)

/-- A group with fewer b's: one more or less on both sides. -/
theorem sg_pred {p g g' : Nat} {r r' : List (Nat × Nat)} {d : Nat} (h : Sg ((p, g + d) :: r) ((p, g' + d) :: r')) :
    Sg ((p, g) :: r) ((p, g') :: r') := by
  cases h with
  | one h => exact .one (by omega)
  | cons a h r => exact .cons a (by omega) r

theorem sg_ne {s s' : List (Nat × Nat)} (h : Sg s s') : ∃ p g g' r r', s = (p, g) :: r ∧ s' = (p, g') :: r' ∧ g < g' := by
  cases h with
  | one h => exact ⟨_, _, _, _, _, rfl, rfl, h⟩
  | cons _ h _ => exact ⟨_, _, _, _, _, rfl, rfl, h⟩

theorem one3 : 1 = 1 ∨ 1 = 2 := .inl rfl

theorem S_keeps {s s' : List (Nat × Nat)} (o : Sg s s') (e : xs ≠ []) (l : La b xs ys) (k : kind (.S s xs) = kind (.S s' ys)) :
    Keeps (.S s xs) (.S s' ys) := by
  obtain ⟨p, g, g', r, r', rfl, rfl, hg⟩ := sg_ne o
  obtain ⟨g', rfl⟩ : ∃ k, g' = k + 1 := ⟨g' - 1, by omega⟩
  obtain ⟨x, xs, y, ys, rfl, rfl⟩ := len_ne (la_len l) e
  have ky : kind (.S ((p, g' + 1) :: r') (y :: ys)) = sm 4 y := by simp [kind]
  have := sm_lt 4 y
  rw [ky] at k
  cases g with
  | zero =>
    exfalso
    match r with
    | [] => simp only [kind] at k; omega
    | (_, 0) :: _ => simp only [kind] at k; omega
    | (_, _ + 1) :: _ => simp only [kind] at k; omega
  | succ g =>
    have kx : kind (.S ((p, g + 1) :: r) (x :: xs)) = sm 4 x := by simp [kind]
    rw [kx] at k
    have o' := o
    have o := sg_pred (d := 1) o
    cases l with
    | lt h l =>
      obtain ⟨h₁, h₂⟩ := sm_eq h k
      rcases Nat.mod_two_eq_zero_or_one x with q | q <;> have q' := q <;> rw [h₂] at q'
      · by_cases e : xs = []
        · obtain rfl := e
          obtain rfl := (len_nil (la_len l)).1 rfl
          have t : ∀ g r x, 4 ≤ x → x % 2 = 0 → turn (.S ((p, g + 1) :: r) [x]) = some (.R ((1, x / 2) :: (p, g) :: r) [1]) := by
            intro g r x h p; simp [turn, next, nextS, h, p]
          exact keep (t _ _ _ h₁ q) (t _ _ _ (by omega) q') (.R (.cons one3 (by omega) o) (.inr ⟨rfl, rfl⟩) (.inr ⟨_, _, _, rfl, by omega⟩) .nil)
        · obtain ⟨c, w, c', w', rfl, rfl⟩ := len_ne (la_len l) e
          have t : ∀ g r x c w, 4 ≤ x → x % 2 = 0 →
              turn (.S ((p, g + 1) :: r) (x :: c :: w)) = some (.S ((1, x / 2 - 1) :: (p, g) :: r) (c :: w)) := by
            intro g r x c w h p; simp [turn, next, nextS, h, p]
          exact keep (t _ _ _ _ _ h₁ q) (t _ _ _ _ _ (by omega) q') (.S (.cons one3 (by omega) o) e l)
      · by_cases e : xs = []
        · obtain rfl := e
          obtain rfl := (len_nil (la_len l)).1 rfl
          have t : ∀ g r x, 5 ≤ x → x % 2 = 1 → turn (.S ((p, g + 1) :: r) [x]) = some (.R ((1, x / 2 - 1) :: (p, g) :: r) [1, 1, 2]) := by
            intro g r x h p; simp [turn, next, nextS, h, p]
          exact keep (t _ _ _ (by omega) q) (t _ _ _ (by omega) q')
            (.R (.cons one3 (by omega) o) (.inr ⟨rfl, rfl⟩) (.inl (by simp)) (.mid (c := 0) (.inl ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) (by simp) (.last (Nat.le_refl 2))))
        · obtain ⟨c, w, c', w', rfl, rfl⟩ := len_ne (la_len l) e
          have t : ∀ g r x c w, 5 ≤ x → x % 2 = 1 →
              turn (.S ((p, g + 1) :: r) (x :: c :: w)) = some (.F ((1, x / 2 - 1) :: (p, g) :: r) [4] (c :: w)) := by
            intro g r x c w h p; simp [turn, next, nextS, h, p, show x ≠ 2 by omega, show x ≠ 0 by omega]
          exact keep (t _ _ _ _ _ (by omega) q) (t _ _ _ _ _ (by omega) q') (.F4 (.cons one3 (by omega) o) e (.inl ⟨_, _, _, rfl, by omega⟩) l)
    | mid m ev l =>
      have e : xs ≠ [] := by rintro rfl; unfold K at m; simp at m
      obtain ⟨c, w, c', w', rfl, rfl⟩ := len_ne (la_len l) e
      cases l with
      | lt hc l =>
        rcases m with ⟨rfl, m⟩ | ⟨rfl, m⟩ | ⟨rfl, m⟩
        · obtain rfl : w = [] := by cases w <;> simp at m ⊢
          obtain rfl := (len_nil (la_len l)).1 rfl
          have t : ∀ g r c w, turn (.S ((p, g + 1) :: r) (0 :: c :: w)) = some (.B ((p, g + 1) :: r) (c :: w)) := by
            intro g r c w; simp [turn, next, nextS]
          obtain ⟨e₁, e₂⟩ := ev rfl _ _ rfl rfl
          exact keep (t _ _ _ _) (t _ _ _ _) (.B o' hc e₁ e₂)
        · have t : ∀ g r c w, turn (.S ((p, g + 1) :: r) (2 :: c :: w)) = some (.S ((1, 0) :: (p, g) :: r) (c :: w)) := by
            intro g r c w; simp [turn, next, nextS]
          exact keep (t _ _ _ _) (t _ _ _ _) (.S0 o hc (by simp at m; omega) l)
        · have t : ∀ g r c w, turn (.S ((p, g + 1) :: r) (3 :: c :: w)) = some (.F ((p, g) :: r) [7, 2] (c :: w)) := by
            intro g r c w; simp [turn, next, nextS]
          exact keep (t _ _ _ _) (t _ _ _ _) (.F7 o hc l)

theorem S0_keeps {s s' : List (Nat × Nat)} {x y : Nat} (o : Sg s s') (h : x < y) (n : 2 ≤ xs.length) (l : La b xs ys)
    (k : kind (.S ((1, 0) :: s) (x :: xs)) = kind (.S ((1, 0) :: s') (y :: ys))) :
    Keeps (.S ((1, 0) :: s) (x :: xs)) (.S ((1, 0) :: s') (y :: ys)) := by
  obtain ⟨p, g, g', r, r', rfl, rfl, hg⟩ := sg_ne o
  obtain ⟨g', rfl⟩ : ∃ k, g' = k + 1 := ⟨g' - 1, by omega⟩
  cases g with
  | zero => simp only [kind] at k; omega
  | succ g =>
    simp only [kind] at k
    have o := sg_pred (d := 1) o
    obtain ⟨h₁, h₂⟩ := sm_eq h (show sm 6 x = sm 6 y by omega)
    have e : xs ≠ [] := by rintro rfl; simp at n
    obtain ⟨c, w, c', w', rfl, rfl⟩ := len_ne (la_len l) e
    rcases Nat.mod_two_eq_zero_or_one x with q | q <;> have q' := q <;> rw [h₂] at q'
    · have t : ∀ g r x c w, 6 ≤ x → x % 2 = 0 →
          turn (.S ((1, 0) :: (p, g + 1) :: r) (x :: c :: w)) = some (.S ((2, x / 2 - 1) :: (p, g) :: r) (c :: w)) := by
        intro g r x c w h p; simp [turn, next, nextS, h, p]
      exact keep (t _ _ _ _ _ h₁ q) (t _ _ _ _ _ (by omega) q') (.S (.cons (.inr rfl) (by omega) o) e l)
    · have t : ∀ g r x c w, 7 ≤ x → x % 2 = 1 →
          turn (.S ((1, 0) :: (p, g + 1) :: r) (x :: c :: w)) = some (.F ((2, x / 2 - 1) :: (p, g) :: r) [4] (c :: w)) := by
        intro g r x c w h p; simp [turn, next, nextS, h, p]
      exact keep (t _ _ _ _ _ (by omega) q) (t _ _ _ _ _ (by omega) q') (.F4 (.cons (.inr rfl) (by omega) o) e (.inr n) l)

theorem B_keeps {s s' : List (Nat × Nat)} {x y : Nat} (o : Sg s s') (h : x < y) (ex : x % 2 = 0) (ey : y % 2 = 0)
    (k : kind (.B s [x]) = kind (.B s' [y])) : Keeps (.B s [x]) (.B s' [y]) := by
  obtain ⟨p, g, g', r, r', rfl, rfl, hg⟩ := sg_ne o
  simp only [kind] at k
  have hg₂ : 2 ≤ g := by repeat' split at k
                         all_goals omega
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at k
  obtain ⟨g, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
  obtain ⟨g', rfl⟩ : ∃ k, g' = k + 2 := ⟨g' - 2, by omega⟩
  obtain ⟨h₁, _⟩ := sm_eq h (show sm 6 x = sm 6 y by omega)
  have t : ∀ g r x, 6 ≤ x → x % 2 = 0 → turn (.B ((p, g + 2) :: r) [x]) = some (.R ((3, x / 2 - 2) :: (p, g) :: r) [1, 1, 2]) := by
    intro g r x h p; simp [turn, next, nextB, h, p]
  exact keep (t _ _ _ h₁ ex) (t _ _ _ (by omega) ey) (.R3 (by omega) (sg_pred o))

/-! ## The stopped sweep -/

theorem turn_FL (s : List (Nat × Nat)) (t x : Nat) (T : List Nat) : turn (.F s (t :: T) [x]) = some (.R s ((x + t + 1) :: T)) := rfl
theorem turn_Fx (s : List (Nat × Nat)) (t x c : Nat) (T w : List Nat) :
    turn (.F s (t :: T) (x :: c :: w)) = some (.F s (0 :: (x + t + 1) :: T) (c :: w)) := rfl

theorem F4_keeps {s s' : List (Nat × Nat)} (o : Sg s s') (e : xs ≠ []) (n : Near1 s ∨ 2 ≤ xs.length) (l : La b xs ys) :
    Keeps (.F s [4] xs) (.F s' [4] ys) := by
  cases l with
  | nil => exact (e rfl).elim
  | @lt b x y xs ys h l =>
    by_cases e : xs = []
    · obtain rfl := e
      obtain rfl := (len_nil (la_len l)).1 rfl
      refine keep (turn_FL _ _ _ _) (turn_FL _ _ _ _) (.R o (.inl (by omega)) (.inr ?_) .nil)
      rcases n with n | n
      · exact n
      · simp at n
    · obtain ⟨c, w, c', w', rfl, rfl⟩ := len_ne (la_len l) e
      exact keep (turn_Fx _ _ _ _ _ _) (turn_Fx _ _ _ _ _ _) (.F0 o (by simp) e (.lt (by omega) .nil) l)
  | @mid x xs ys m ev l =>
    have e : xs ≠ [] := by rintro rfl; unfold K at m; simp at m
    obtain ⟨c, w, c', w', rfl, rfl⟩ := len_ne (la_len l) e
    exact keep (turn_Fx _ _ _ _ _ _) (turn_Fx _ _ _ _ _ _) (.F0 o (by simp) e (.last (show 2 ≤ _ by omega)) l)

theorem F7_keeps {s s' : List (Nat × Nat)} {x y : Nat} (o : Sg s s') (h : x < y) (l : La b xs ys) :
    Keeps (.F s [7, 2] (x :: xs)) (.F s' [7, 2] (y :: ys)) := by
  by_cases e : xs = []
  · obtain rfl := e
    obtain rfl := (len_nil (la_len l)).1 rfl
    exact keep (turn_FL _ _ _ _) (turn_FL _ _ _ _) (.R o (.inl (by omega)) (.inl (by simp)) (.last (Nat.le_refl 2)))
  · obtain ⟨c, w, c', w', rfl, rfl⟩ := len_ne (la_len l) e
    exact keep (turn_Fx _ _ _ _ _ _) (turn_Fx _ _ _ _ _ _) (.F0 o (by simp) e (.lt (by omega) (.last (Nat.le_refl 2))) l)

theorem F1_keeps {s s' : List (Nat × Nat)} {c : Bool} {x y : Nat} {T T' : List Nat} (o : Sg s s') (hT : T ≠ []) (h : x < y)
    (r : Rt Two (Ev (x :: xs) (y :: ys)) c (xs.length + 1) T T') (l : La b xs ys) :
    Keeps (.F s (0 :: T) (x :: xs)) (.F s' (0 :: T') (y :: ys)) := by
  by_cases e : xs = []
  · obtain rfl := e
    obtain rfl := (len_nil (la_len l)).1 rfl
    refine keep (turn_FL _ _ _ _) (turn_FL _ _ _ _) (.R o (.inl (by omega)) (.inl hT) (rt_o r (by omega) fun _ e => ?_))
    have := e _ _ rfl rfl; omega
  · obtain ⟨u, w, u', w', rfl, rfl⟩ := len_ne (la_len l) e
    refine keep (turn_Fx _ _ _ _ _ _) (turn_Fx _ _ _ _ _ _) (.F0 o (by simp) e (.lt (by omega) (rt_o r (by omega) fun e' => ?_)) l)
    simp at e'

theorem F0_keeps {s s' : List (Nat × Nat)} {T T' : List Nat} (o : Sg s s') (hT : T ≠ []) (e : xs ≠ [])
    (r : Rt Two (Ev xs ys) true xs.length T T') (l : La b xs ys) : Keeps (.F s (0 :: T) xs) (.F s' (0 :: T') ys) := by
  cases l with
  | nil => exact (e rfl).elim
  | lt h l => exact F1_keeps o hT h r l
  | @mid x xs ys m ev l =>
    have e : xs ≠ [] := by rintro rfl; unfold K at m; simp at m
    obtain ⟨c, w, c', w', rfl, rfl⟩ := len_ne (la_len l) e
    refine keep (turn_Fx _ _ _ _ _ _) (turn_Fx _ _ _ _ _ _) ?_
    cases l with
    | lt h l => exact .F1 o (by simp) h (.mid m (fun c => ev c) hT (rt_o r (by omega) fun e' => by simp at e')) l

/-! ## The drains -/

theorem drain_one (g z : Nat) : drainN g [z] = [z + 3 * g] := rfl
theorem drain_more (g z : Nat) {T : List Nat} (h : T ≠ []) : drainN g (z :: T) = (z + 2 * g) :: addLast g T := drainN_cons g z T h

theorem turn_D0 (g z : Nat) (T : List Nat) (h : valid T = true) :
    turn (.R [(0, g + 1)] ((z + 1) :: T)) = some (.R [] (drainN (g + 1) ((z + 1) :: T))) := by simp [turn, next, nextR, h]
theorem turn_Dp (p g z : Nat) (q : Nat × Nat) (r : List (Nat × Nat)) (T : List Nat) (h : valid T = true) (hp : 1 ≤ p ∧ p ≤ 3) :
    turn (.R ((p, g + 1) :: q :: r) ((z + 1) :: T)) = some (.R (q :: r) (joinP p (drainN (g + 1) ((z + 1) :: T)))) := by
  simp [turn, next, nextR, h, hp]

theorem R_keeps {s s' : List (Nat × Nat)} {z z' : Nat} {T T' : List Nat} (o : Sg s s') (hz : z < z' ∨ z = 1 ∧ z' = 1)
    (n : T ≠ [] ∨ Near1 s) (r : Rt Two (z % 2 = 1 ∧ z' % 2 = 1) b 1 T T') (k : kind (.R s (z :: T)) = kind (.R s' (z' :: T'))) :
    Keeps (.R s (z :: T)) (.R s' (z' :: T')) := by
  obtain ⟨p, g, g', q, q', rfl, rfl, hg⟩ := sg_ne o
  simp only [kind] at k
  have z₀ := rt_zero r
  have c : g ≠ 0 ∧ z ≠ 0 ∧ 0 ∉ T := by
    rw [ite_eq_right (show ¬ g' = 0 by omega), ite_eq_right (show ¬ z' = 0 by omega), ite_eq_right z₀] at k
    repeat' split at k
    all_goals first | omega | exact ⟨‹_›, ‹_›, ‹_›⟩
  obtain ⟨c₁, c₂, c₃⟩ := c
  have v' := rt_valid r c₃
  by_cases v : valid T = true
  case neg =>
    refine ⟨fun _ h => ?_, fun x' y' h _ => ?_⟩
    · obtain ⟨g', rfl⟩ : ∃ k, g' = k + 1 := ⟨g' - 1, by omega⟩
      obtain ⟨z', rfl⟩ : ∃ k, z' = k + 1 := ⟨z' - 1, by omega⟩
      cases o with
      | one _ => rw [turn_D0 _ _ _ v'] at h; cases h
      | cons hp _ r => cases r <;> (rw [turn_Dp _ _ _ _ _ _ v' (by omega)] at h; cases h)
    · exfalso
      obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ k, z = k + 1 := ⟨z - 1, by omega⟩
      cases o with
      | one _ => rw [turn_raw (by simp [next, nextR, v])] at h; cases h
      | cons hp _ r => cases r <;> (rw [turn_raw (by simp [next, nextR, v])] at h; cases h)
  obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  obtain ⟨z, rfl⟩ : ∃ k, z = k + 1 := ⟨z - 1, by omega⟩
  obtain ⟨g', rfl⟩ : ∃ k, g' = k + 1 := ⟨g' - 1, by omega⟩
  obtain ⟨z', rfl⟩ : ∃ k, z' = k + 1 := ⟨z' - 1, by omega⟩
  have r₁ : Rt Two ((z + 1 + 2 * (g + 1)) % 2 = 1 ∧ (z' + 1 + 2 * (g' + 1)) % 2 = 1) b 1 T T' := rt_o r (by omega) fun _ h => by omega
  cases o with
  | one h =>
    refine keep (turn_D0 _ _ _ v) (turn_D0 _ _ _ v') ?_
    by_cases e : T = []
    · obtain rfl := e
      obtain rfl := (len_nil (rt_len r)).1 rfl
      exact .R0 (by omega) .nil
    · rw [drain_more _ _ e, drain_more _ _ fun e' => e ((len_nil (rt_len r)).2 e')]
      exact .R0 (by omega) (rt_add h r₁ e)
  | @cons _ _ _ q q' hp h o =>
    obtain ⟨p₁, g₁, g₁', q, q', rfl, rfl, _⟩ := sg_ne o
    refine keep (turn_Dp _ _ _ _ _ _ v (by omega)) (turn_Dp _ _ _ _ _ _ v' (by omega)) ?_
    by_cases e : T = []
    · obtain rfl := e
      obtain rfl := (len_nil (rt_len r)).1 rfl
      obtain rfl : p = 1 := by
        rcases n with n | ⟨_, _, _, e, n⟩
        · exact (n rfl).elim
        · cases e; omega
      exact .R o (.inl (show z + 1 + 3 * (g + 1) + 3 < z' + 1 + 3 * (g' + 1) + 3 by omega)) (.inl (by simp)) (.last (Nat.le_refl 2))
    · have e' : T' ≠ [] := fun e' => e ((len_nil (rt_len r)).2 e')
      have a := rt_same 3 (rt_add h r₁ e)
      have ne : ∀ g {T}, T ≠ [] → addLast g T ≠ [] := fun g T h => addLast_ne g T h
      rw [drain_more _ _ e, drain_more _ _ e']
      rcases hp with rfl | rfl
      · simp only [joinP, pre, addLast_cons _ _ (ne _ e), addLast_cons _ _ (ne _ e'), List.cons_append]
        exact .R o (.inl (by omega)) (.inl (by simp)) (rt_app a (ne _ (ne _ e)) (.last (Nat.le_refl 2)))
      · simp only [joinP, pre, addLast_cons _ _ (ne _ e), addLast_cons _ _ (ne _ e'), List.cons_append]
        have len : 1 ≤ (addLast 3 (addLast (g + 1) T)).length := List.length_pos_iff.2 (ne _ (ne _ e))
        exact .R o (.inl (by omega)) (.inl (by simp)) (rt_app a (ne _ (ne _ e))
          (.mid (c := 3) (.inr (.inr ⟨rfl, by omega⟩)) (fun h => by omega) (by simp) (.last (show 2 ≤ 3 by omega))))

theorem R3_keeps {s s' : List (Nat × Nat)} {g g' : Nat} (h : g < g') (o : Sg s s')
    (k : kind (.R ((3, g) :: s) [1, 1, 2]) = kind (.R ((3, g') :: s') [1, 1, 2])) :
    Keeps (.R ((3, g) :: s) [1, 1, 2]) (.R ((3, g') :: s') [1, 1, 2]) := by
  obtain ⟨p₁, g₁, g₁', q, q', rfl, rfl, _⟩ := sg_ne o
  obtain ⟨g', rfl⟩ : ∃ k, g' = k + 1 := ⟨g' - 1, by omega⟩
  cases g with
  | zero => simp [kind] at k
  | succ g =>
    refine keep (turn_Dp 3 g 0 _ _ _ rfl (by omega)) (turn_Dp 3 g' 0 _ _ _ rfl (by omega)) ?_
    show Ord (.R _ [0 + 1 + 2 * (g + 1), 1, 2 + (g + 1) + 3, 3, 3]) (.R _ [0 + 1 + 2 * (g' + 1), 1, 2 + (g' + 1) + 3, 3, 3])
    exact .R o (.inl (by omega)) (.inl (by simp)) (.mid (c := 0) (.inl ⟨rfl, rfl⟩) (fun _ => by omega) (by simp)
      (.lt (by omega) (.mid (c := 2) (.inr (.inl ⟨rfl, by omega⟩)) (fun h => by omega) (by simp) (.last (show 2 ≤ 3 by omega)))))

theorem R0_keeps {x y : Nat} {T T' : List Nat} (h : x < y) (r : Rt No (x % 2 = 1 ∧ y % 2 = 1) b 1 T T') :
    Keeps (.R [] (x :: T)) (.R [] (y :: T')) := by
  obtain ⟨y, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
  have t₁ : ∀ x, turn (.R [] [x + 1]) = some (.A [x + 1]) := fun _ => rfl
  have t₂ : ∀ x u w, turn (.R [] ((x + 1) :: u :: w)) = some (.T (u :: w) [x + 1]) := fun _ _ _ => rfl
  cases x with
  | zero =>
    have e : ∀ T, turn (.R [] (0 :: T)) = none := fun T => turn_raw (by cases T <;> rfl)
    refine ⟨fun _ h => ?_, fun _ _ h => by rw [e] at h; cases h⟩
    cases T' with
    | nil => rw [t₁] at h; cases h
    | cons _ _ => rw [t₂] at h; cases h
  | succ x =>
    by_cases e : T = []
    · obtain rfl := e
      obtain rfl := (len_nil (rt_len r)).1 rfl
      exact keep (t₁ _) (t₁ _) (.A h .nil)
    · obtain ⟨c, w, c', w', rfl, rfl⟩ := len_ne (rt_len r) e
      exact keep (t₂ _ _ _) (t₂ _ _ _) (.T e r h .nil)

/-! ## The return -/

theorem turn_T0 (l s : Nat) (xs : List Nat) (h : 2 ≤ l) : turn (.T [l] (s :: xs)) = some (.A ((l - 2) :: (s + 1) :: xs)) := by
  simp [turn, next, nextT, h]
theorem turn_Tm (l c s : Nat) (w xs : List Nat) (h : 2 ≤ l) :
    turn (.T (l :: c :: w) (s :: xs)) = some (.T (c :: w) ((l - 2) :: (s + 1) :: xs)) := by
  simp [turn, next, nextT, h, show l ≠ 1 by omega]
theorem turn_T01 (l s : Nat) (xs : List Nat) (h : 2 ≤ l) :
    turn (.T [1, l] (s :: xs)) = some (.A ((l - 2) :: 0 :: (s + 1) :: xs)) := by simp [turn, next, nextT, h]
theorem turn_Tm1 (l c s : Nat) (w xs : List Nat) (h : 2 ≤ l) :
    turn (.T (1 :: l :: c :: w) (s :: xs)) = some (.T (c :: w) ((l - 2) :: 0 :: (s + 1) :: xs)) := by simp [turn, next, nextT, h]

theorem big_of_kind {l l' : Nat} {T T' R R' : List Nat} (h : l < l') (k : kind (.T (l :: T) R) = kind (.T (l' :: T') R')) : 2 ≤ l := by
  simp only [kind] at k
  rw [ite_eq_right (show ¬ l' = 0 by omega)] at k
  repeat' split at k
  all_goals omega

theorem T_keeps {c : Bool} {T T' : List Nat} {s s' : Nat} (e : T ≠ []) (r : Rt No (s % 2 = 1 ∧ s' % 2 = 1) c (xs.length + 1) T T')
    (h : s < s') (l : La b xs ys) (k : kind (.T T (s :: xs)) = kind (.T T' (s' :: ys))) :
    Keeps (.T T (s :: xs)) (.T T' (s' :: ys)) := by
  have l₁ : La true ((s + 1) :: xs) ((s' + 1) :: ys) := .lt (by omega) l
  cases r with
  | nil => exact (e rfl).elim
  | last h => exact h.elim
  | @lt _ _ p p' w w' hp r =>
    have hk := big_of_kind hp k
    by_cases e : w = []
    · obtain rfl := e
      obtain rfl := (len_nil (rt_len r)).1 rfl
      exact keep (turn_T0 _ _ _ hk) (turn_T0 _ _ _ (by omega)) (.A (by omega) l₁)
    · obtain ⟨_, _, _, _, rfl, rfl⟩ := len_ne (rt_len r) e
      exact keep (turn_Tm _ _ _ _ _ hk) (turn_Tm _ _ _ _ _ (by omega)) (.T e (rt_o r (by omega) fun e => by simp at e) (by omega) l₁)
  | @mid _ c w w' m f e₁ r =>
    cases r with
    | nil => exact (e₁ rfl).elim
    | last h => exact h.elim
    | @lt _ _ p p' w w' hp r =>
      rcases m with ⟨rfl, m⟩ | m
      · obtain rfl : xs = [] := List.length_eq_zero_iff.1 (by omega)
        obtain rfl := (len_nil (la_len l)).1 rfl
        have o := f rfl
        have l₂ : La false (0 :: [s + 1]) (0 :: [s' + 1]) := .mid (.inl ⟨rfl, rfl⟩) (fun _ u v e e' => by cases e; cases e'; omega) l₁
        have hk : 2 ≤ p := by simp only [kind] at k; simp at k; omega
        by_cases e : w = []
        · obtain rfl := e
          obtain rfl := (len_nil (rt_len r)).1 rfl
          exact keep (turn_T01 _ _ _ hk) (turn_T01 _ _ _ (by omega)) (.A (by omega) l₂)
        · obtain ⟨_, _, _, _, rfl, rfl⟩ := len_ne (rt_len r) e
          exact keep (turn_Tm1 _ _ _ _ _ hk) (turn_Tm1 _ _ _ _ _ (by omega)) (.T e (rt_o r (by omega) fun e => by simp at e) (by omega) l₂)
      · refine keep (turn_Tm _ _ _ _ _ (by omega)) (turn_Tm _ _ _ _ _ (by omega)) (.T0 hp (rt_o r (by omega) fun e => by omega) ?_ l₁)
        unfold K; simp only [List.length_cons]; omega

theorem T0_keeps {l l' : Nat} {T T' : List Nat} {s : Nat} (h : l < l') (r : Rt No False b (xs.length + 2) T T') (m : K (s + 1) xs.length)
    (a : La true xs ys) (k : kind (.T (l :: T) (s :: xs)) = kind (.T (l' :: T') (s :: ys))) :
    Keeps (.T (l :: T) (s :: xs)) (.T (l' :: T') (s :: ys)) := by
  have hk := big_of_kind h k
  have l₁ : La false ((s + 1) :: xs) ((s + 1) :: ys) := .mid m (fun e => by omega) a
  by_cases e : T = []
  · obtain rfl := e
    obtain rfl := (len_nil (rt_len r)).1 rfl
    exact keep (turn_T0 _ _ _ hk) (turn_T0 _ _ _ (by omega)) (.A (by omega) l₁)
  · obtain ⟨_, _, _, _, rfl, rfl⟩ := len_ne (rt_len r) e
    exact keep (turn_Tm _ _ _ _ _ hk) (turn_Tm _ _ _ _ _ (by omega)) (.T e (rt_o r (by omega) fun e => by simp at e) (by omega) l₁)

/-! ## Few starts -/

theorem ord_step {x y : State} (o : Ord x y) (k : kind x = kind y) : Keeps x y := by
  cases o with
  | A h l => exact A_keeps h l k
  | S o e l => exact S_keeps o e l k
  | S0 o h n l => exact S0_keeps o h n l k
  | B o h e e' => exact B_keeps o h e e' k
  | F4 o e n l => exact F4_keeps o e n l
  | F7 o h l => exact F7_keeps o h l
  | F0 o e e' r l => exact F0_keeps o e e' r l
  | F1 o e h r l => exact F1_keeps o e h r l
  | R o h n r => exact R_keeps o h n r k
  | R3 h o => exact R3_keeps h o k
  | R0 h r => exact R0_keeps h r
  | T e r h l => exact T_keeps e r h l k
  | T0 h r m l => exact T0_keeps h r m l k

theorem ord_irr {x : State} : ¬ Ord x x := by
  have g : ∀ {s s'}, Sg s s' → s ≠ s' := by
    intro s s' h e; subst e; obtain ⟨_, _, _, _, _, e, e', h⟩ := sg_ne h
    rw [e] at e'; cases e'; omega
  intro h
  cases h
  all_goals first | exact g ‹_› rfl | exact Nat.lt_irrefl _ ‹_›

/-- **Few starts halt.**  Of all starts `A [a]`, `a ≥ 0`, fewer than `16^(R + 1)` halt, or meet a shape that the map steps raw, within `R + 1`
phases. -/
theorem few (R : Nat) : ∃ L : List Nat, L.length < 16 ^ (R + 1) ∧ ∀ a, Ends turn R (.A [a]) → a ∈ L := by
  obtain ⟨l, hl, L, a, b⟩ := count_all (turn := turn) Ord ord_irr kind_lt (fun o k => ord_step o k) R (fun x => ∃ a, x = .A [a]) (by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact .inr (.inl (.A h .nil))
    · exact .inl (by rw [h])
    · exact .inr (.inr (.A h .nil)))
  refine ⟨L.map fun | .A (a :: _) => a | _ => 0, by simp only [List.length_map]; exact Nat.lt_of_le_of_lt a hl, fun a h => ?_⟩
  exact List.mem_map.2 ⟨_, b _ ⟨⟨a, rfl⟩, h⟩, rfl⟩

/-- **All others run on.** -/
theorem runs (R a : Nat) (h : ¬ Ends turn R (.A [a])) : ∃ n c, R ≤ n ∧ steps n (toF (.A [a])).toCfg = some c :=
  runs_all (δ := trans) (enc := fun s => (toF s).toCfg) (fun h => turn_go h) R _ h

#print axioms few
#print axioms runs

end H4905.Few
