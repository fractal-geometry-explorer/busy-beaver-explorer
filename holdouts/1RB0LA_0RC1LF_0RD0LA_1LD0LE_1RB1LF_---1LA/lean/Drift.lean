import ListRec

/-!
# How the distance between two h moves changes at one block

Deep in the left list the moves are a long row of `s` with a lone `h` now and then.  A block 5, a block 6 and a pair
2, 3 are three states of one small machine (`Node`).  When an h arrives, the number of s after it changes by
`delta`: one more at a 5, the same at a 6, one less at a 2, 3 (`drift`).  Two h that start with at least two s between
them never touch at this block.  The changes at one block cancel up to one (`total`): counted from the first h on, no
h is ever moved by more than one place against the others by a single block.
-/

namespace H45336

/-- The three states of a block that lets the moves through. -/
inductive Node where
  | five | six | pair
  deriving DecidableEq, Repr

/-- The blocks of a state, nearest first. -/
def Node.blocks : Node → List Nat
  | .five => [5]
  | .six => [6]
  | .pair => [2, 3]

/-- One s: 6 and 2, 3 take turns. -/
def Node.tick : Node → Node
  | .five => .five
  | .six => .pair
  | .pair => .six

def Node.ticks : Nat → Node → Node
  | 0, q => q
  | n + 1, q => Node.ticks n q.tick

/-- The change in the number of s after an h that arrives in this state. -/
def Node.delta : Node → Int
  | .five => 1
  | .six => 0
  | .pair => -1

/-- The state when the next h arrives, `g` moves s later. -/
def Node.next (g : Nat) : Node → Node
  | .five => Node.ticks g .six
  | .six => Node.ticks (g - 1) .six
  | .pair => .five

/-- The new number of s after the h (for `2 ≤ g`). -/
def Node.gap (g : Nat) : Node → Nat
  | .five => g + 1
  | .six => g
  | .pair => g - 1

theorem Node.gap_eq (q : Node) {g : Nat} (h : 2 ≤ g) : (q.gap g : Int) = g + q.delta := by
  cases q <;> simp only [Node.gap, Node.delta] <;> omega

/-- `n` moves s. -/
def ss (n : Nat) : List Op := List.replicate n .s

/-- h, then `g` times s, for each `g` of the list. -/
def lone : List Nat → List Op
  | [] => []
  | g :: gs => .h :: (ss g ++ lone gs)

/-- The distances after the block, and the state it is left in. -/
def Node.pass : Node → List Nat → List Nat × Node
  | q, [] => ([], q)
  | q, g :: gs => let r := (q.next g).pass gs; (q.gap g :: r.1, r.2)

theorem evW_append {f : Nat} {u v : List Op} {W X Y : List Nat} {a b : List Op} (h : evW f u W = some (a, X))
    (k : evW f v X = some (b, Y)) : evW f (u ++ v) W = some (a ++ b, Y) := by
  induction u generalizing W a with
  | nil => simp only [evW, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact k
  | cons c u ih =>
    simp only [evW] at h
    split at h
    · cases h
    · rename_i w Z hv
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨a', X'⟩, h0, rfl, rfl⟩ := h
      simp only [List.cons_append, evW, hv, ih h0, Option.map_some, List.append_assoc]

theorem tick_ok (q : Node) : evW 30 [.s] q.blocks = some ([.s], q.tick.blocks) := by cases q <;> decide +kernel

theorem ticks_ok (n : Nat) (q : Node) : evW 30 (ss n) q.blocks = some (ss n, (q.ticks n).blocks) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => exact evW_append (tick_ok q) (ih q.tick)

/-- One h and the `g ≥ 2` moves s after it. -/
theorem one_ok (q : Node) (g : Nat) (hg : 2 ≤ g) :
    ∃ o, evW 30 (.h :: ss g) q.blocks = some (.s :: .h :: o, (q.next g).blocks) ∧ o ++ [.s] = ss (q.gap g) := by
  have e : ∀ n, ss n ++ [Op.s] = ss (n + 1) := fun n => by
    simp only [ss, List.replicate_succ']
  cases q with
  | five =>
    refine ⟨ss g, ?_, e g⟩
    exact evW_append (u := [.h]) (a := [.s, .h]) (X := Node.six.blocks) (by decide +kernel) (ticks_ok g .six)
  | six =>
    obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
    refine ⟨ss n, ?_, e n⟩
    exact evW_append (u := [.h, .s]) (a := [.s, .h]) (X := Node.six.blocks) (by decide +kernel) (ticks_ok n .six)
  | pair =>
    obtain ⟨n, rfl⟩ : ∃ n, g = n + 2 := ⟨g - 2, by omega⟩
    refine ⟨ss n, ?_, e n⟩
    have five : ∀ m, Node.ticks m .five = .five := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => exact ih
    have := ticks_ok n .five
    rw [five] at this
    exact evW_append (u := [.h, .s, .s]) (a := [.s, .h]) (X := Node.five.blocks) (by decide +kernel) this

/-- **The drift at one block.**  A row of h moves, each followed by at least two s, comes out as a row of as many h
moves, one place later, with the distances changed by `delta` of the state each h finds. -/
theorem drift (q : Node) (gs : List Nat) (h : ∀ g ∈ gs, 2 ≤ g) :
    ∃ o, evW 30 (lone gs) q.blocks = some (o, (q.pass gs).2.blocks) ∧ o ++ [.s] = .s :: lone (q.pass gs).1 := by
  induction gs generalizing q with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons g gs ih =>
    obtain ⟨o1, h1, e1⟩ := one_ok q g (h g (by simp))
    obtain ⟨o2, h2, e2⟩ := ih (q.next g) fun x hx => h x (by simp [hx])
    refine ⟨.s :: .h :: (o1 ++ o2), evW_append h1 h2, ?_⟩
    simp only [Node.pass, lone, ← e1, List.cons_append, List.append_assoc, e2, List.nil_append]

/-- 1 for a 6 or a pair 2, 3, and 0 for a 5. -/
def Node.level : Node → Nat
  | .five => 0
  | _ => 1

theorem level_ticks (n : Nat) (q : Node) : (q.ticks n).level = q.level := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => rw [Node.ticks, ih]; cases q <;> rfl

/-- **The changes at one block cancel up to one**: the total distance changes only by the difference of two levels. -/
theorem total (q : Node) (gs : List Nat) (h : ∀ g ∈ gs, 2 ≤ g) :
    (q.pass gs).1.sum + q.level = gs.sum + (q.pass gs).2.level := by
  induction gs generalizing q with
  | nil => simp [Node.pass]
  | cons g gs ih =>
    have h1 := ih (q.next g) fun x hx => h x (by simp [hx])
    have h2 := h g (by simp)
    have h3 : q.gap g + q.level = g + (q.next g).level := by
      cases q with
      | five => rw [Node.next, level_ticks]; simp only [Node.gap, Node.level]
      | six => rw [Node.next, level_ticks]; simp only [Node.gap]
      | pair => simp only [Node.gap, Node.next, Node.level]; omega
    simp only [Node.pass, List.sum_cons]
    omega

/-- Two h with nothing between them can use each other up: at a 6 the second one becomes an added 3. -/
theorem meet : evW 30 [.h, .h] [6] = some ([.s, .h, .p 3], [6]) := by decide +kernel

/-! ## Two h are enough to halt -/

/-- **Two h in a row can halt the machine**: here on a list of 49 blocks, all of the usual kind (5, 6, and pairs 2, 3,
with a 3 at the left end). -/
theorem two_halt : Wd (.h :: .h :: ss 21) [6, 2, 3, 6, 5, 5, 5, 6, 2, 3, 5, 5, 5, 2, 3, 6, 6, 2, 3, 6, 6, 2, 3, 5, 2, 3, 2, 3, 6, 2, 3, 6, 2, 3, 6, 2, 3, 6, 5, 6, 2, 3, 6, 2, 3, 2, 3, 6, 3] none := by
  have h : (match runW 200 (.h :: .h :: ss 20) [6, 2, 3, 6, 5, 5, 5, 6, 2, 3, 5, 5, 5, 2, 3, 6, 6, 2, 3, 6, 6, 2, 3, 5, 2, 3, 2, 3, 6, 2, 3, 6, 2, 3, 6, 2, 3, 6, 5, 6, 2, 3, 6, 2, 3, 2, 3, 6, 3] with
      | none => false
      | some L => decide (run 200 .s L = some none)) = true := by decide +kernel
  split at h
  · cases h
  · rename_i L hL
    have a := runW_sound hL
    have b := run_sound (of_decide_eq_true h)
    have join : ∀ (u : List Op) (X : List Nat), Wd u X (some L) → Wd (u ++ [.s]) X none := by
      intro u
      induction u with
      | nil => intro X e; cases e; exact .inl ⟨b, rfl⟩
      | cons c u ih =>
        rintro X (⟨_, e⟩ | ⟨Y, h1, h2⟩)
        · cases e
        · exact .inr ⟨Y, h1, ih Y h2⟩
    exact join _ _ a

end H45336
