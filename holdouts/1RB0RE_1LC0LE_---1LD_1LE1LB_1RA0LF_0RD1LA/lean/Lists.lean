import Rebuild

/-!
# The machine as fourteen rules on two lists of numbers

A list `[a, b, c, …]` stands for the tape `1^a 0 1^b 0 1^c 0 …`, with blank tape behind it.  At a turn of the head the
tape is two such lists, one on each side, and the machine is in A (head on the first cell of the right list) or in C or
E (head on the first cell of the left list).  `next` is one rule on the lists.  `next_reach`: every rule is a run of the
machine, and `next = none` is a halt; so `halts_iff`: the machine halts from blank tape exactly when the lists, started
empty, come to state C with a left list that starts with 0 (or is empty).

`cross`: the crossing rule for any list of blocks.  In A the head carries the blocks to its left side as they are, up
to the first empty block (two zeros in a row).  Going left, C takes six 1s at a time off a block (`crossC`).
-/

namespace H39050.Lists

open TM SymRun

/-- The tape `1^a 0 1^b 0 …` of a list. -/
def T : List Nat → Tape
  | [] => blank
  | m :: l => rep m [true] (cons false (T l))

/-- The first number, 0 for the empty list. -/
def hd : List Nat → Nat
  | [] => 0
  | m :: _ => m

/-- `k` more 1s on the first number. -/
def bump (k : Nat) (l : List Nat) : List Nat := (k + hd l) :: l.tail

inductive S where
  | A | C | E
  deriving DecidableEq, Repr

/-- State, left list (nearest block first), right list. -/
abbrev Conf := S × List Nat × List Nat

def next : Conf → Option Conf
  | (.A, l, r) =>
    match hd r with
    | a + 1 => some (.A, 1 :: bump a l, r.tail)
    | 0 =>
      match hd r.tail with
      | 0 => some (.C, bump 1 l, bump 1 r.tail.tail)
      | b + 1 => some (.E, bump 1 l, 0 :: b :: r.tail.tail)
  | (.C, l, r) =>
    match hd l with
    | 0 => none
    | 1 => some (.E, l.tail, bump 2 r)
    | 2 => some (.C, l.tail, bump 3 r)
    | 3 => some (.E, bump 2 l.tail, 0 :: bump 1 r)
    | 4 => some (.A, bump 1 l.tail, 1 :: bump 2 r)
    | 5 => some (.E, bump 1 l.tail, 0 :: 0 :: 0 :: bump 2 r)
    | 6 => some (.E, bump 1 l.tail, 0 :: 0 :: 0 :: 0 :: 0 :: bump 1 r)
    | m + 7 => some (.C, (m + 1) :: l.tail, 4 :: bump 1 r)
  | (.E, l, r) =>
    match hd l with
    | 0 => some (.A, bump 1 l.tail, r)
    | 1 => some (.A, bump 1 l.tail, bump 1 r)
    | 2 => some (.E, bump 1 l.tail, 0 :: 0 :: r)
    | m + 3 => some (.A, (m + 1) :: l.tail, 1 :: r)

/-- The configuration of the machine. -/
def cfg : Conf → Config
  | (.A, l, r) => ⟨T l, T r, .A⟩
  | (.C, l, r) => ⟨tail (T l), cons (T l 0) (T r), .C⟩
  | (.E, l, r) => ⟨tail (T l), cons (T l 0) (T r), .E⟩

theorem T_split : ∀ l, T l = rep (hd l) [true] (cons false (T l.tail))
  | [] => cons_false_blank.symm
  | _ :: _ => rfl

theorem T_bump (k : Nat) (l : List Nat) : T (bump k l) = rep k [true] (T l) := by
  rw [T_split l]; exact rep_add ..

/-- One or more steps. -/
def Plus (c c' : Config) : Prop := ∃ n, steps (n + 1) c = some c'

/-- `1^a` is moved over one cell: the 0 that A has just written goes through the block. -/
theorem shift (a : Nat) : ∀ L R, SymRun.Reach trans ⟨cons false L, rep a [true] R, .E⟩ ⟨cons false (rep a [true] L), R, .E⟩ :=
  cross_r (u := [false]) (w := [true]) (v := [true]) (fun _ _ => ⟨5, rfl⟩) a

theorem plus_of_step {c d e : Config} (h : step c = some d) (k : SymRun.Reach trans d e) : Plus c e :=
  let ⟨n, k⟩ := k; ⟨n, by rw [steps, TM.steps_succ_of_step trans n h]; exact k⟩

/-- Every rule is a run of the machine. -/
theorem next_reach {c c' : Conf} (h : next c = some c') : Plus (cfg c) (cfg c') := by
  obtain ⟨q, l, r⟩ := c
  cases q <;> simp only [next] at h
  · split at h
    · rename_i a ha
      cases h
      simp only [cfg, T, T_bump]
      rw [T_split r, ha]
      exact plus_of_step rfl (.trans (shift a (T l) _) ⟨1, rfl⟩)
    · rename_i h0
      split at h <;> rename_i h1 <;> cases h <;> simp only [cfg, T, T_bump] <;> rw [T_split r, h0, T_split r.tail, h1]
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
  all_goals
    split at h <;> rename_i h0 <;> cases h <;> simp only [cfg, T, T_bump] <;> rw [T_split l, h0]
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨21, rfl⟩
  · exact ⟨31, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨6, rfl⟩

/-! ## The halt -/

/-- `k` rules. -/
def iter : Nat → Conf → Option Conf
  | 0, c => some c
  | k + 1, c => (next c).bind (iter k)

theorem next_none (q : S) (l r : List Nat) : next (q, l, r) = none ↔ q = .C ∧ hd l = 0 := by
  cases q <;> simp only [next] <;> repeat' split
  all_goals simp_all

theorem halt_of_none {c : Conf} (h : next c = none) : step (cfg c) = none := by
  obtain ⟨q, l, r⟩ := c
  obtain ⟨rfl, h0⟩ := (next_none ..).1 h
  simp only [cfg]
  rw [T_split l, h0]; rfl

/-- `k` rules without a halt are at least `k` steps. -/
theorem iter_steps : ∀ (k : Nat) {c c' : Conf}, iter k c = some c' → ∃ n, k ≤ n ∧ steps n (cfg c) = some (cfg c')
  | 0, _, _, h => ⟨0, Nat.le_refl _, by cases h; rfl⟩
  | k + 1, c, c', h => by
    cases hc : next c with
    | none => simp [iter, hc] at h
    | some d =>
      have ⟨m, hm⟩ := next_reach hc
      have ⟨n, hn, h2⟩ := iter_steps k (c := d) (c' := c') (by simpa [iter, hc] using h)
      exact ⟨m + 1 + n, by omega, steps_seq trans hm h2⟩

/-- Some rule in a row finds no next one, or every number of rules can be made. -/
theorem iter_none : ∀ (k : Nat) (c : Conf), iter k c = none → ∃ j d, iter j c = some d ∧ next d = none
  | 0, _, h => nomatch h
  | k + 1, c, h => by
    cases hc : next c with
    | none => exact ⟨0, c, rfl, hc⟩
    | some d =>
      have ⟨j, e, h1, h2⟩ := iter_none k d (by simpa [iter, hc] using h)
      exact ⟨j + 1, e, by simpa [iter, hc] using h1, h2⟩

/-- The machine halts from blank tape exactly when the rules, started from two empty lists, come to an end. -/
theorem halts_iff : HaltsFromBlank ↔ ∃ k l r, iter k (.A, [], []) = some (.C, l, r) ∧ hd l = 0 := by
  constructor
  · intro H
    have ⟨k, hk⟩ : ∃ k, iter k (.A, [], []) = none := by
      refine Classical.byContradiction fun hn => not_halts_of_forall trans (fun n => ?_) H
      cases h : iter n (.A, [], []) with
      | none => exact absurd ⟨n, h⟩ hn
      | some d =>
        have ⟨m, hm, h2⟩ := iter_steps n h
        exact steps_le trans (b := m - n) (by rw [show n + (m - n) = m by omega]; exact h2)
    have ⟨j, ⟨q, l, r⟩, h1, h2⟩ := iter_none k _ hk
    obtain ⟨rfl, h0⟩ := (next_none ..).1 h2
    exact ⟨j, l, r, h1, h0⟩
  · rintro ⟨k, l, r, h, h0⟩
    have ⟨n, _, h2⟩ := iter_steps k h
    exact ⟨n, _, h2, halt_of_none ((next_none ..).2 ⟨rfl, h0⟩)⟩

/-! ## Crossing any list of blocks -/

/-- `c'` is reached from `c` by the rules. -/
def Runs (c c' : Conf) : Prop := ∃ k, iter k c = some c'

theorem Runs.refl (c : Conf) : Runs c c := ⟨0, rfl⟩
theorem Runs.next {c d e : Conf} (h : next c = some d) (k : Runs d e) : Runs c e :=
  let ⟨n, k⟩ := k; ⟨n + 1, by simp [iter, h, k]⟩
theorem Runs.trans : ∀ {c d e : Conf}, Runs c d → Runs d e → Runs c e := by
  rintro c d e ⟨n, h⟩ hk
  induction n generalizing c with
  | zero => cases h; exact hk
  | succ n ih =>
    cases hc : Lists.next c with
    | none => simp [iter, hc] at h
    | some c' => exact .next hc (ih (by simpa [iter, hc] using h))
theorem Runs.goes {c c' : Conf} (h : Runs c c') : Goes (cfg c) (cfg c') :=
  let ⟨_, h⟩ := h; let ⟨n, _, h⟩ := iter_steps _ h; ⟨n, h⟩

/-- The crossing rule: in A the head carries any list of blocks to its left side as they are. -/
theorem cross : ∀ (ks l r : List Nat), (∀ k ∈ ks, 0 < k) →
    Runs (.A, 1 :: l, ks ++ r) (.A, 1 :: (ks.reverse ++ l), r)
  | [], _, _, _ => .refl _
  | 0 :: _, _, _, h => absurd (h 0 (by simp)) (by simp)
  | (a + 1) :: ks, l, r, h => by
    have := cross ks ((a + 1) :: l) r fun k hk => h k (by simp [hk])
    exact .next rfl (by simpa [bump, hd] using this)

/-- The same for the first crossing, where the left side starts with any block: it takes the first block's 1s but one. -/
theorem cross_first (a h : Nat) (ks l r : List Nat) (hk : ∀ k ∈ ks, 0 < k) :
    Runs (.A, h :: l, (a + 1) :: ks ++ r) (.A, 1 :: (ks.reverse ++ (a + h) :: l), r) :=
  .next rfl (cross ks _ r hk)

/-- A block of any size, crossed to the left in C: it is cut into blocks of 5. -/
theorem crossC (m : Nat) (l : List Nat) : ∀ (q : Nat) (r : List Nat),
    Runs (.C, (m + 1 + 6 * (q + 1)) :: l, r) (.C, (m + 1) :: l, 4 :: (List.replicate q 5 ++ bump 1 r))
  | 0, _ => .next rfl (.refl _)
  | q + 1, r => by
    have h : next (.C, (m + 1 + 6 * (q + 1 + 1)) :: l, r) = some (.C, (m + 1 + 6 * (q + 1)) :: l, 4 :: bump 1 r) := by
      rw [show m + 1 + 6 * (q + 1 + 1) = m + 6 * (q + 1) + 7 by omega]
      exact congrArg (fun k => some (S.C, k :: l, 4 :: bump 1 r)) (by omega)
    refine .next h ?_
    have := crossC m l q (4 :: bump 1 r)
    rw [List.replicate_succ', List.append_assoc]
    exact this

/-! ## The turns -/

/-- The turn at two empty blocks: both are used up, and the next block gets four 1s. -/
theorem turn0 (l r : List Nat) : Runs (.A, 1 :: l, 0 :: 0 :: r) (.C, l, bump 4 r) :=
  .next rfl (.next (congrArg (fun k => some (S.C, l, k :: r.tail)) (by show 3 + (1 + hd r) = 4 + hd r; omega)) (.refl _))

/-- The turn at one empty block: it becomes a block of 4, and the blocks on its two sides lose a 1. -/
theorem turn1 (a b : Nat) (l r : List Nat) :
    Runs (.A, 1 :: (a + 2) :: l, 0 :: (b + 1) :: r) (.C, (a + 1) :: l, 4 :: b :: r) :=
  .next rfl
    (.next (d := (.E, (a + 3) :: l, 0 :: 0 :: 0 :: b :: r)) (by simp [next, bump, hd]; omega)
    (.next (d := (.A, (a + 1) :: l, 1 :: 0 :: 0 :: 0 :: b :: r)) rfl
    (.next (d := (.A, 1 :: (a + 1) :: l, 0 :: 0 :: 0 :: b :: r)) (by simp [next, bump, hd])
    (.next rfl (.next rfl (.refl _))))))

/-- A whole sweep that starts in E on a block of 3 or more, over any list of blocks and back. -/
theorem sweep0 (m : Nat) (ks l r : List Nat) (hk : ∀ k ∈ ks, 0 < k) :
    Runs (.E, (m + 3) :: l, ks ++ 0 :: 0 :: r) (.C, ks.reverse ++ (m + 1) :: l, bump 4 r) :=
  .next rfl (.next rfl (.trans (by simpa [bump, hd] using cross ks ((m + 1) :: l) (0 :: 0 :: r) hk) (turn0 ..)))

theorem sweep1 (m a b : Nat) (ks l r : List Nat) (hk : ∀ k ∈ ks, 0 < k) :
    Runs (.E, (m + 3) :: l, ks ++ (a + 2) :: 0 :: (b + 1) :: r)
      (.C, (a + 1) :: (ks.reverse ++ (m + 1) :: l), 4 :: b :: r) := by
  refine .next rfl (.next rfl (.trans ?_ (turn1 a b _ r)))
  have := cross (ks ++ [a + 2]) ((m + 1) :: l) (0 :: (b + 1) :: r) (by
    intro k h; rcases List.mem_append.1 h with h | h
    · exact hk k h
    · simp at h; omega)
  simpa [bump, hd] using this

end H39050.Lists
