import Map
import TM.History

/-!
# Few starts with one block lead to a halt

The map `GA` of `Map.lean`, one application at a time, from the tape with one block of `x` ones left of the head, `v [x] []`.

Take two starts `x < x'` whose runs make the same kinds of turns (`kind`, seven kinds).  The lists of blocks then always have the same
shape, no block of the first run is longer than the same block of the second, and at least one block left of the head is shorter (`Ord`).
A turn that erases a block left of the head erases one that has 1, 2 or 3 ones in both runs, and a longer block that is taken apart passes the
difference on.  So the two runs never both use up the left list, which is the only way to halt (`ord_step`).

`few`: of all `x`, fewer than `8^(R + 1)` halt within `R + 1` turns.  `runs`: from all others the machine makes at least `R` steps.
-/

set_option autoImplicit false

namespace H140043.Few

open TM TM.History

/-! ## Two lists in order -/

/-- The same length, and no entry of the first list is larger. -/
inductive Le : List Nat → List Nat → Prop
  | nil : Le [] []
  | cons {a b s t} : a ≤ b → Le s t → Le (a :: s) (b :: t)

/-- Left of the head: also, some entry is smaller, and the second list has no block 0. -/
inductive Lt : List Nat → List Nat → Prop
  | head {a b s t} : a < b → Le s t → (∀ x ∈ t, 1 ≤ x) → Lt (a :: s) (b :: t)
  | tail {a b s t} : a ≤ b → 1 ≤ b → Lt s t → Lt (a :: s) (b :: t)

theorem le_refl_head {s t : List Nat} (h : Le s t) : s.headD 0 ≤ t.headD 0 := by cases h <;> simp_all
theorem le_tail {s t : List Nat} (h : Le s t) : Le s.tail t.tail := by
  cases h with
  | nil => exact .nil
  | cons _ h => exact h

theorem le_inc {i j : Nat} (h : i ≤ j) {s t : List Nat} (l : Le s t) : Le (inc i s) (inc j t) := by
  cases l with
  | nil => exact .cons h .nil
  | cons h' l => exact .cons (by omega) l

theorem lt_le {s t : List Nat} (h : Lt s t) : Le s t ∧ ∀ x ∈ t, 1 ≤ x := by
  induction h with
  | head h l p => exact ⟨.cons (by omega) l, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; omega; exact p x hx⟩
  | tail h p _ ih => exact ⟨.cons h ih.1, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact p; exact ih.2 x hx⟩

theorem lt_inc {i j : Nat} (h : i ≤ j) {s t : List Nat} (l : Lt s t) : Lt (inc i s) (inc j t) := by
  cases l with
  | head h' l p => exact .head (by omega) l p
  | tail h' p l => exact .tail (by omega) (by omega) l

/-- A larger entry added on one side makes the lists differ. -/
theorem inc_lt {i j : Nat} (h : i < j) {s t : List Nat} (l : Le s t) (p : ∀ x ∈ t, 1 ≤ x) : Lt (inc i s) (inc j t) := by
  cases l with
  | nil => exact .head h .nil (by simp)
  | cons h' l => exact .head (by omega) l fun x hx => p x (List.mem_cons_of_mem _ hx)

theorem pos_inc {j : Nat} (hj : 1 ≤ j) {t : List Nat} (p : ∀ x ∈ t, 1 ≤ x) : ∀ x ∈ inc j t, 1 ≤ x := by
  cases t with
  | nil => simp [inc, hj]
  | cons a t => intro x hx; rcases List.mem_cons.1 hx with rfl | hx; omega; exact p x (List.mem_cons_of_mem _ hx)

/-! ## Two states in order -/

/-- The same shape, with the first state below the second. -/
def Ord : Node → Node → Prop
  | .v gs bs, .v gs' bs' => Lt gs gs' ∧ Le bs bs'

/-- The kind of a turn: the block next to the head up to 3, and for a longer one its parity if there is room on the right. -/
def kind : Node → Nat
  | .v [] _ => 0
  | .v (k :: _) bs => if k < 4 then k else if bs.headD 0 = 0 then 4 + k % 2 else 6

theorem kind_lt (x : Node) : kind x < 7 := by
  match x with
  | .v [] _ => simp [kind]
  | .v (k :: _) bs => simp only [kind]; repeat' split
                      all_goals omega

theorem GA_big (k : Nat) (t bs : List Nat) (h : bs.headD 0 ≠ 0) :
    GA (.v ((k + 4) :: t) bs) = some (.v ((bs.headD 0 + 3) :: (k + 2) :: inc 1 t) bs.tail) := by
  simp only [GA]; rw [ite_eq_right h]; rfl
theorem GA_loop (k : Nat) (t bs : List Nat) (h : bs.headD 0 = 0) :
    GA (.v ((k + 4) :: t) bs) = some (.v ((2 + k % 2) :: inc (k / 2 + 1) t) (0 :: inc (k / 2 + 1) bs.tail)) := by
  simp only [GA]; rw [ite_eq_left h]

theorem kind_big (k : Nat) (t bs : List Nat) : kind (.v ((k + 4) :: t) bs) = if bs.headD 0 = 0 then 4 + (k + 4) % 2 else 6 := by
  simp only [kind]; exact ite_eq_right (by omega)

theorem long {a a' : Nat} (t t' bs bs' : List Nat) (h : a ≤ a') (k : kind (.v (a :: t) bs) = kind (.v (a' :: t') bs')) (s : a' ≠ a ∨ 4 ≤ a) :
    ∃ c c', a = c + 4 ∧ a' = c' + 4 := by
  simp only [kind] at k
  have h4 : 4 ≤ a := by
    repeat' split at k
    all_goals omega
  exact ⟨a - 4, a' - 4, by omega, by omega⟩

/-- What a turn does to two states in order. -/
def Keeps (x y : Node) : Prop :=
  (GA x = none → GA y = none → False) ∧ ∀ x' y', GA x = some x' → GA y = some y' → Ord x' y'

theorem keep {x y x' y' : Node} (hx : GA x = some x') (hy : GA y = some y') (o : Ord x' y') : Keeps x y := by
  refine ⟨fun h => ?_, fun a b h h' => ?_⟩
  · rw [hx] at h; cases h
  · rw [hx] at h; rw [hy] at h'; cases h; cases h'; exact o

/-- What the block next to the head leaves behind when it is short. -/
theorem lt_two {s t : List Nat} {i j e : Nat} (h : Lt s t) (hij : i ≤ j) (he : 1 ≤ e) :
    Lt ((s.headD 0 + i) :: inc e s.tail) ((t.headD 0 + j) :: inc e t.tail) := by
  cases h with
  | head h l p => exact .head (by simp only [List.headD_cons]; omega) (le_inc (Nat.le_refl _) l) (pos_inc he p)
  | tail h p l => exact .tail (by simp only [List.headD_cons]; omega) (by simp only [List.headD_cons]; omega) (lt_inc (Nat.le_refl _) l)

theorem ord_step {x y : Node} (o : Ord x y) (k : kind x = kind y) : Keeps x y := by
  match x, y, o with
  | .v gs bs, .v gs' bs', ⟨l, r⟩ =>
    have hb := le_refl_head r
    have rt := le_tail r
    have short : ∀ {a t t'}, a < 4 → 1 ≤ a → Lt t t' → Keeps (.v (a :: t) bs) (.v (a :: t') bs') := by
      intro a t t' h h' l
      rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl
      · refine keep rfl rfl ⟨?_, rt⟩
        rw [Nat.add_assoc, Nat.add_assoc]; exact lt_two l (by omega) (by omega)
      · exact keep rfl rfl ⟨.tail (by omega) (by omega) (lt_two l (Nat.le_refl _) (by omega)), rt⟩
      · exact keep rfl rfl ⟨l, .cons (Nat.le_refl _) (le_inc (Nat.le_refl _) r)⟩
    cases l with
    | @head a a' t t' h l p =>
      obtain ⟨a, a', rfl, rfl⟩ := long t t' bs bs' (by omega) k (by omega)
      rw [kind_big, kind_big] at k
      by_cases e : bs.headD 0 = 0
      · have e' : bs'.headD 0 = 0 := by
          apply Classical.byContradiction; intro e'; rw [ite_eq_left e, ite_eq_right e'] at k; omega
        rw [ite_eq_left e, ite_eq_left e'] at k
        exact keep (GA_loop _ _ _ e) (GA_loop _ _ _ e')
          ⟨.tail (by omega) (by omega) (inc_lt (by omega) l p), .cons (Nat.le_refl _) (le_inc (by omega) rt)⟩
      · exact keep (GA_big _ _ _ e) (GA_big _ _ _ (by omega))
          ⟨.tail (by omega) (by omega) (.head (by omega) (le_inc (Nat.le_refl _) l) (pos_inc (by omega) p)), rt⟩
    | @tail a a' t t' h p l =>
      by_cases s : a = a' ∧ a < 4
      · obtain ⟨rfl, s⟩ := s; exact short s p l
      · obtain ⟨a, a', rfl, rfl⟩ := long t t' bs bs' (by omega) k (by omega)
        rw [kind_big, kind_big] at k
        by_cases e : bs.headD 0 = 0
        · have e' : bs'.headD 0 = 0 := by
            apply Classical.byContradiction; intro e'; rw [ite_eq_left e, ite_eq_right e'] at k; omega
          rw [ite_eq_left e, ite_eq_left e'] at k
          exact keep (GA_loop _ _ _ e) (GA_loop _ _ _ e')
            ⟨.tail (by omega) (by omega) (lt_inc (by omega) l), .cons (Nat.le_refl _) (le_inc (by omega) rt)⟩
        · exact keep (GA_big _ _ _ e) (GA_big _ _ _ (by omega))
            ⟨.tail (by omega) (by omega) (.tail (by omega) (by omega) (lt_inc (Nat.le_refl _) l)), rt⟩

theorem lt_irr {s : List Nat} : ¬ Lt s s := by
  have g : ∀ {s t : List Nat}, Lt s t → s ≠ t := by
    intro s t h
    induction h with
    | head h _ _ => intro e; cases e; omega
    | tail _ _ _ ih => intro e; cases e; exact ih rfl
  exact fun h => g h rfl

theorem ord_irr {x : Node} : ¬ Ord x x := by cases x; exact fun h => lt_irr h.1

/-! ## Few starts -/

/-- **Few starts halt.**  Of all `x`, fewer than `8^(R + 1)` halt from one block of `x` ones, `v [x] []`, within `R + 1` turns. -/
theorem few (R : Nat) : ∃ L : List Nat, L.length < 8 ^ (R + 1) ∧ ∀ x, Ends GA R (.v [x] []) → x ∈ L := by
  obtain ⟨l, hl, L, a, b⟩ := count_all (turn := GA) Ord ord_irr kind_lt ord_step R (fun x => ∃ a, x = .v [a] []) (by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact .inr (.inl ⟨.head h .nil (by simp), .nil⟩)
    · exact .inl (by rw [h])
    · exact .inr (.inr ⟨.head h .nil (by simp), .nil⟩))
  refine ⟨L.map fun | .v (a :: _) _ => a | _ => 0, by simp only [List.length_map]; exact Nat.lt_of_le_of_lt a hl, fun a h => ?_⟩
  exact List.mem_map.2 ⟨_, b _ ⟨⟨a, rfl⟩, h⟩, rfl⟩

/-- **All others run on.** -/
theorem runs (R x : Nat) (h : ¬ Ends GA R (.v [x] [])) : ∃ n c, R ≤ n ∧ steps n (Node.v [x] []).cfg = some c :=
  runs_all (δ := trans) (enc := Node.cfg) (fun {x y} h => by
    have s := GA_sem x; rw [h] at s; obtain ⟨n, e⟩ := s; exact ⟨n + 1, by omega, e⟩) R _ h

#print axioms few
#print axioms runs

end H140043.Few
