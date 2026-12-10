import Zone

/-!
# The zone simulator never meets the block without a rule: a checked invariant

`astep` (`Zone.lean`) answers `stuck` when the head steps onto the block from the left zone and no rightward rule
applies, or stands next to the block in the right zone, no leftward rule applies and the machine moves left.  This
file proves, from a finite certificate checked by evaluation (`check`), that from every configuration of an
invariant `Inv` the answer is not `stuck` and every next configuration is again in `Inv` (`step_ok`), except where a
stop predicate holds (the caller shows that the simulator stops there).

The invariant comes from exact pushdown reachability (`tools/py/pdsexit/zone.py`, `zonecert.py`).  Each zone is a
stack read from the head toward the block: the left zone's `b`, the right zone's head cell and `a`.  A stack is
written as *labels*: cell (2 = the head beyond the end of `b`), whether it is the cell next to the block, and the
state of a DFA `S` reading the cells below it from the block up (`labs`).  An automaton `A` on labels says which
stacks go with which state.  The rest of the configuration is cut to a *key*: zone, state, block word, the `K`
cells of the far side as a base-3 number (2 = beyond the end of the list, `win`), the state of a DFA `D` reading
the rest of the left zone's far side from its end (`drun`), and the same for the other zone.  `T` maps keys to
states of `A`; `Inv c` says the stack of `c` is accepted from a state listed for the key of `c`.
-/

namespace TM
namespace Zone
namespace Safe

/-! ## Finite maps with number keys -/

inductive NT (α : Type) where
  | leaf
  | node (l : NT α) (k : Nat) (v : α) (r : NT α)

def NT.get {α : Type} : NT α → Nat → Option α
  | .leaf, _ => none
  | .node l k v r, x => if x < k then l.get x else if k < x then r.get x else some v

def NT.toList {α : Type} : NT α → List (Nat × α)
  | .leaf => []
  | .node l k v r => l.toList ++ (k, v) :: r.toList

theorem NT.mem_of_get {α : Type} : ∀ (t : NT α) (x : Nat) (v : α), t.get x = some v → (x, v) ∈ t.toList
  | .leaf, _, _, h => by simp [NT.get] at h
  | .node l k v' r, x, v, h => by
    simp only [NT.get] at h
    split at h
    · simp [NT.toList, NT.mem_of_get l x v h]
    · split at h
      · simp [NT.toList, NT.mem_of_get r x v h]
      · cases h
        have : x = k := by omega
        subst this
        simp [NT.toList]

/-! ## Cells, windows, DFAs -/

/-- The first cell of a list (2 if it is empty). -/
def c3 : List Bool → Nat
  | [] => 2
  | b :: _ => b.toNat

/-- The first `k` cells as a base-3 number, the first cell as digit 0, 2 beyond the end. -/
def win : Nat → List Bool → Nat
  | 0, _ => 0
  | k + 1, l => c3 l + 3 * win k l.tail

theorem c3_le (l : List Bool) : c3 l ≤ 2 := by
  cases l with
  | nil => simp [c3]
  | cons b l => cases b <;> simp [c3]

theorem win_lt : ∀ (k : Nat) (l : List Bool), win k l < 3 ^ k
  | 0, _ => by simp [win]
  | k + 1, l => by
    have := win_lt k l.tail
    have := c3_le l
    simp only [win, Nat.pow_succ]
    omega

theorem win_succ : ∀ (k : Nat) (l : List Bool), win (k + 1) l = win k l + 3 ^ k * c3 (l.drop k)
  | 0, l => by simp [win]
  | k + 1, l => by
    have ih := win_succ k l.tail
    have e : l.tail.drop k = l.drop (k + 1) := by cases l <;> simp
    rw [e] at ih
    simp only [win] at ih ⊢
    rw [ih, Nat.pow_succ]
    simp only [Nat.mul_add, Nat.add_assoc]
    rw [Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]

theorem win_nil : ∀ k : Nat, win k [] = 3 ^ k - 1
  | 0 => rfl
  | k + 1 => by
    have := win_nil k
    have : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by decide)
    simp only [win, c3, List.tail_nil, Nat.pow_succ]
    omega

/-- One step of a DFA given by its table (`(next on 0, next on 1)` per state; a cell 2 reads as 0). -/
def dstep (T : List (Nat × Nat)) (s c : Nat) : Nat :=
  if c = 1 then (T.getD s (0, 0)).2 else (T.getD s (0, 0)).1

/-- The far DFA on a list, read from its end inward, from state 0 (the end of the list). -/
def drun (T : List (Nat × Nat)) (l : List Bool) : Nat := l.foldr (fun b s => dstep T s b.toNat) 0

/-- The stack DFA on cells, read from the block up, from `s0`. -/
def srun (S : List (Nat × Nat)) (s0 : Nat) (l : List Nat) : Nat := l.foldr (fun c s => dstep S s c) s0

/-- A table whose next states are all in range and never 0 (0 is the end of the list). -/
def tabOK (T : List (Nat × Nat)) : Bool :=
  0 < T.length && T.all (fun e => 0 < e.1 && e.1 < T.length && 0 < e.2 && e.2 < T.length)

theorem dstep_spec {T : List (Nat × Nat)} (h : tabOK T = true) (s c : Nat) (hs : s < T.length) :
    0 < dstep T s c ∧ dstep T s c < T.length := by
  simp only [tabOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hm : T.getD s (0, 0) ∈ T := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
    exact List.getElem_mem hs
  have he := h.2 (T.getD s (0, 0)) hm
  unfold dstep
  split <;> omega

theorem drun_lt {T : List (Nat × Nat)} (h : tabOK T = true) : ∀ l : List Bool, drun T l < T.length
  | [] => by simp only [tabOK, Bool.and_eq_true, decide_eq_true_eq] at h; simp [drun]; exact h.1
  | b :: l => by
    have := drun_lt h l
    exact (dstep_spec h _ b.toNat this).2

/-- Labels of a stack (head first): cell, next to the block, stack-DFA state below. -/
def labs (S : List (Nat × Nat)) (s0 : Nat) : List Nat → List Nat
  | [] => []
  | x :: r => (x + 3 * (if r.isEmpty then 1 else 0) + 6 * srun S s0 r) :: labs S s0 r

/-! ## Automata on labels -/

structure SA where
  adj : NT (List (Nat × Nat))
  bot : List Nat

def SA.out (A : SA) (p : Nat) : List (Nat × Nat) := (A.adj.get p).getD []

inductive SL (A : SA) : Nat → List Nat → Prop
  | nil {p : Nat} : p ∈ A.bot → SL A p []
  | cons {p p' x : Nat} {l : List Nat} : (x, p') ∈ A.out p → SL A p' l → SL A p (x :: l)

def sub (A : SA) (x y : Nat) : Bool :=
  (A.out x).all (fun e => (A.out y).contains e) && (!(A.bot.contains x) || A.bot.contains y)

theorem SL.of_sub {A : SA} {x y : Nat} {l : List Nat} (h : sub A x y = true) (hx : SL A x l) : SL A y l := by
  unfold sub at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨he, hb⟩ := h
  cases hx with
  | nil hp =>
    apply SL.nil
    have hx : A.bot.contains x = true := by simpa using hp
    rw [hx] at hb
    simpa using hb
  | cons hpe hl => exact SL.cons (by simpa using he _ hpe) hl

def accepts (A : SA) (p : Nat) : List Nat → Bool
  | [] => A.bot.contains p
  | x :: l => (A.out p).any (fun e => e.1 == x && accepts A e.2 l)

theorem SL.of_accepts {A : SA} : ∀ {p : Nat} {l : List Nat}, accepts A p l = true → SL A p l
  | p, [], h => SL.nil (by simpa [accepts] using h)
  | p, x :: l, h => by
    simp only [accepts, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨e1, e2⟩, he, rfl, ha⟩ := h
    exact SL.cons he (SL.of_accepts ha)

/-! ## Window operations -/

section
variable (K : Nat)

/-- Prepend a cell to a list, on its window. -/
def pushP (w c : Nat) : Nat := c + 3 * (w % 3 ^ (K - 1))

/-- Drop the first cell of a list: (that cell, the new window), for every cell that may come into view. -/
def popP (w : Nat) : List (Nat × Nat) :=
  if w / 3 ^ (K - 1) = 2 then [(w % 3, w / 3 + 3 ^ (K - 1) * 2)]
  else [0, 1, 2].map fun y => (w % 3, w / 3 + 3 ^ (K - 1) * y)

/-- The same on window and far-DFA state. -/
def pushD (D : List (Nat × Nat)) (w s c : Nat) : Nat × Nat :=
  (c + 3 * (w % 3 ^ (K - 1)), if w / 3 ^ (K - 1) = 2 then s else dstep D s (w / 3 ^ (K - 1)))

def popD (D : List (Nat × Nat)) (w s : Nat) : List (Nat × Nat × Nat) :=
  if w / 3 ^ (K - 1) = 2 ∨ s = 0 then [(w % 3, w / 3 + 3 ^ (K - 1) * 2, 0)]
  else (List.range D.length).flatMap fun s' =>
    [0, 1].filterMap fun y => if dstep D s' y = s then some (w % 3, w / 3 + 3 ^ (K - 1) * y, s') else none

def popsP (D : List (Nat × Nat)) : Nat → Nat × Nat → List (Nat × Nat)
  | 0, x => [x]
  | n + 1, x => (popP K x.2).flatMap (popsP D n)

def popsD (D : List (Nat × Nat)) : Nat → Nat × Nat → List (Nat × Nat)
  | 0, x => [x]
  | n + 1, x => (popD K D x.1 x.2).flatMap fun y => popsD D n (y.2.1, y.2.2)

/-- The known cells of a window and whether the list ends inside it. -/
def kcells : Nat → Nat → List Bool × Bool
  | 0, _ => ([], false)
  | k + 1, w => if w % 3 = 2 then ([], true) else (((w % 3 = 1 : Bool)) :: (kcells k (w / 3)).1, (kcells k (w / 3)).2)

end

theorem pushP_ok {K : Nat} (hK : 0 < K) (b : Bool) (l : List Bool) : win K (b :: l) = pushP K (win K l) b.toNat := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  simp only [pushP, Nat.add_sub_cancel]
  rw [win_succ k l]
  have hl := win_lt k l
  have hc := c3_le (l.drop k)
  have e : (win k l + 3 ^ k * c3 (l.drop k)) % 3 ^ k = win k l := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
  rw [e]
  cases b <;> simp [win, c3]

theorem pop_digits {K : Nat} (hK : 0 < K) (l : List Bool) :
    win K l % 3 = c3 l ∧ win K l / 3 = win (K - 1) l.tail ∧
      win K l.tail = win (K - 1) l.tail + 3 ^ (K - 1) * c3 (l.drop K) ∧
      win K l / 3 ^ (K - 1) = c3 (l.drop (K - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 := win_lt k l.tail
  have h2 := c3_le l
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [win]; omega
  · simp only [win]; omega
  · rw [win_succ k l.tail]
    have : l.tail.drop k = l.drop (k + 1) := by cases l <;> simp
    rw [this]
  · rw [win_succ k l]
    have hw := win_lt k l
    rw [Nat.add_comm, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 3)), Nat.div_eq_of_lt hw]
    simp

theorem c3_drop_two {l : List Bool} {n : Nat} (h : c3 (l.drop n) = 2) : l.drop n = [] := by
  cases e : l.drop n with
  | nil => rfl
  | cons b t => rw [e] at h; cases b <;> simp [c3] at h

theorem popP_ok {K : Nat} (hK : 0 < K) (l : List Bool) : (c3 l, win K l.tail) ∈ popP K (win K l) := by
  obtain ⟨h1, h2, h3, h4⟩ := pop_digits hK l
  unfold popP
  rw [h1, h2, h3]
  split
  · rename_i h
    rw [h4] at h
    have e := c3_drop_two h
    have e2 : l.drop K = [] := by
      have : l.drop K = (l.drop (K - 1)).drop 1 := by rw [List.drop_drop]; congr 1; omega
      rw [this, e]; rfl
    rw [e2]; simp [c3]
  · have h5 : c3 (l.drop K) = 0 ∨ c3 (l.drop K) = 1 ∨ c3 (l.drop K) = 2 := by have := c3_le (l.drop K); omega
    rcases h5 with h5 | h5 | h5 <;> rw [h5] <;> simp

theorem popD_ok {K : Nat} (hK : 0 < K) {D : List (Nat × Nat)} (hD : tabOK D = true) (l : List Bool) :
    (c3 l, win K l.tail, drun D (l.tail.drop K)) ∈ popD K D (win K l) (drun D (l.drop K)) := by
  obtain ⟨h1, h2, h3, h4⟩ := pop_digits hK l
  have et : l.tail.drop K = (l.drop K).tail := by cases l <;> simp
  have ek : l.drop K = (l.drop (K - 1)).drop 1 := by rw [List.drop_drop]; congr 1; omega
  unfold popD
  rw [h1, h2, h3, h4, et]
  cases e : l.drop K with
  | nil =>
    simp [c3, drun]
  | cons y rest =>
    have hne : c3 (l.drop (K - 1)) ≠ 2 := by
      intro h2'
      have := c3_drop_two h2'
      rw [this] at ek; rw [e] at ek; cases ek
    have hlt := drun_lt hD rest
    have hpos := (dstep_spec hD (drun D rest) y.toNat hlt).1
    have hrun : drun D (y :: rest) = dstep D (drun D rest) y.toNat := rfl
    rw [hrun]
    have hy : c3 (y :: rest) = y.toNat := rfl
    rw [hy]
    simp only [hne, false_or, Nat.ne_of_gt hpos, ite_false, List.mem_flatMap, List.mem_range,
      List.mem_filterMap, List.tail_cons]
    refine ⟨drun D rest, hlt, y.toNat, by cases y <;> simp, ?_⟩
    simp

theorem pushD_ok {K : Nat} (hK : 0 < K) (D : List (Nat × Nat)) (b : Bool) (l : List Bool) :
    (win K (b :: l), drun D ((b :: l).drop K)) = pushD K D (win K l) (drun D (l.drop K)) b.toNat := by
  obtain ⟨h1, h2, h3, h4⟩ := pop_digits hK l
  have hw := pushP_ok hK b l
  unfold pushD
  rw [hw]
  simp only [pushP, Prod.mk.injEq, true_and]
  rw [h4]
  have ed : (b :: l).drop K = l.drop (K - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    simp
  have ek : l.drop K = (l.drop (K - 1)).drop 1 := by rw [List.drop_drop]; congr 1; omega
  rw [ed, ek]
  cases e : l.drop (K - 1) with
  | nil => simp [c3, drun]
  | cons y rest =>
    have hy2 : c3 (y :: rest) ≠ 2 := by cases y <;> simp [c3]
    simp only [hy2, ite_false]
    rfl

theorem popsP_ok {K : Nat} (hK : 0 < K) (D : List (Nat × Nat)) :
    ∀ (n : Nat) (l : List Bool), (c3 (l.drop n), win K (l.drop n).tail) ∈ popsP K D n (c3 l, win K l.tail)
  | 0, l => by simp [popsP]
  | n + 1, l => by
    simp only [popsP, List.mem_flatMap]
    refine ⟨(c3 l.tail, win K l.tail.tail), popP_ok hK l.tail, ?_⟩
    have := popsP_ok hK D n l.tail
    have e : l.tail.drop n = l.drop (n + 1) := by cases l <;> simp
    rw [e] at this
    exact this

theorem popsD_ok {K : Nat} (hK : 0 < K) {D : List (Nat × Nat)} (hD : tabOK D = true) :
    ∀ (n : Nat) (l : List Bool), (win K (l.drop n), drun D ((l.drop n).drop K)) ∈
      popsD K D n (win K l, drun D (l.drop K))
  | 0, l => by simp [popsD]
  | n + 1, l => by
    simp only [popsD, List.mem_flatMap]
    refine ⟨(c3 l, win K l.tail, drun D (l.tail.drop K)), popD_ok hK hD l, ?_⟩
    have := popsD_ok hK hD n l.tail
    have e : l.tail.drop n = l.drop (n + 1) := by cases l <;> simp
    rw [e] at this
    exact this

theorem kcells_ok : ∀ (k : Nat) (l : List Bool), ∃ rest, l = (kcells k (win k l)).1 ++ rest ∧
    ((kcells k (win k l)).2 = true → rest = [])
  | 0, l => ⟨l, by simp [kcells]⟩
  | k + 1, [] => by
    have hw3 : win (k + 1) [] % 3 = 2 := by simp only [win, c3, List.tail_nil]; omega
    refine ⟨[], ?_, fun _ => rfl⟩
    simp only [kcells, hw3, ite_true]; rfl
  | k + 1, b :: t => by
    obtain ⟨rest, h1, h2⟩ := kcells_ok k t
    have hw3 : win (k + 1) (b :: t) % 3 = b.toNat := by
      simp only [win, c3, List.tail_cons]; cases b <;> simp <;> omega
    have hw : win (k + 1) (b :: t) / 3 = win k t := by
      simp only [win, c3, List.tail_cons]; cases b <;> simp <;> omega
    have hb : b.toNat ≠ 2 := by cases b <;> simp
    have hk : kcells (k + 1) (win (k + 1) (b :: t)) = (b :: (kcells k (win k t)).1, (kcells k (win k t)).2) := by
      simp only [kcells, hw3, hb, ite_false, hw]
      cases b <;> simp
    rw [hk]
    exact ⟨rest, by simp [← h1], h2⟩

/-! ## Rules -/

section
variable {Q : Type} [DecidableEq Q]

inductive FA (Q : Type) where
  | yes (r : Rule Q)
  | no
  | unk

/-- `find` on the known cells `kc` of a list (all of it if `f`). -/
def findA : List (Rule Q) → Q → List Bool → List Bool → Bool → FA Q
  | [], _, _, _, _ => .no
  | r :: rs, q, m, kc, f =>
    if r.q = q ∧ r.w = m then
      if r.u.length ≤ kc.length then
        if kc.take r.u.length = r.u then .yes r else findA rs q m kc f
      else if f then findA rs q m kc f
      else if kc = r.u.take kc.length then .unk else findA rs q m kc f
    else findA rs q m kc f

theorem strip_app : ∀ (u t : List Bool), strip u (u ++ t) = some t
  | [], t => rfl
  | x :: u, t => by simp [strip, strip_app u t]

theorem findA_ok {q : Q} {m kc rest : List Bool} {f : Bool} (hf : f = true → rest = []) :
    ∀ rs : List (Rule Q),
      (∀ r, findA rs q m kc f = .yes r → find rs q m (kc ++ rest) = some (r, (kc ++ rest).drop r.u.length)) ∧
      (findA rs q m kc f = .no → find rs q m (kc ++ rest) = none)
  | [] => by simp [findA, find]
  | r :: rs => by
    obtain ⟨ih1, ih2⟩ := findA_ok (q := q) (m := m) (kc := kc) (rest := rest) (f := f) hf rs
    have nomatch_strip : ∀ t, strip r.u (kc ++ rest) = some t → r.u.length ≤ kc.length →
        kc.take r.u.length = r.u := by
      intro t ht hl
      have e := strip_spec _ _ _ ht
      have : (kc ++ rest).take r.u.length = (r.u ++ t).take r.u.length := by rw [e]
      rw [List.take_append_of_le_length hl] at this
      simpa using this
    simp only [findA, find]
    by_cases hc : r.q = q ∧ r.w = m
    · simp only [hc, and_self, ite_true]
      by_cases hl : r.u.length ≤ kc.length
      · simp only [hl, ite_true]
        by_cases ht : kc.take r.u.length = r.u
        · simp only [ht, ite_true]
          have e : kc ++ rest = r.u ++ (kc.drop r.u.length ++ rest) := by
            have h0 := List.take_append_drop r.u.length kc
            rw [ht] at h0
            rw [← List.append_assoc, h0]
          have hd : (kc ++ rest).drop r.u.length = kc.drop r.u.length ++ rest :=
            List.drop_append_of_le_length hl
          have hs : strip r.u (kc ++ rest) = some (kc.drop r.u.length ++ rest) := by
            rw [e, strip_app]
          constructor
          · intro r' h; cases h
            simp only [hs, hd]
          · intro h; cases h
        · simp only [ht, ite_false]
          have hs : strip r.u (kc ++ rest) = none := by
            cases e : strip r.u (kc ++ rest) with
            | none => rfl
            | some t => exact absurd (nomatch_strip t e hl) ht
          rw [hs]
          exact ⟨ih1, ih2⟩
      · simp only [hl, ite_false]
        have hs : (f = true ∨ kc ≠ r.u.take kc.length) → strip r.u (kc ++ rest) = none := by
          intro hcase
          cases e : strip r.u (kc ++ rest) with
          | none => rfl
          | some t =>
            have e2 := strip_spec _ _ _ e
            rcases hcase with h | h
            · rw [hf h, List.append_nil] at e2
              have := congrArg List.length e2
              simp at this; omega
            · apply absurd _ h
              have : (kc ++ rest).take kc.length = (r.u ++ t).take kc.length := by rw [e2]
              rw [List.take_left' rfl, List.take_append_of_le_length (by omega)] at this
              exact this
        cases f with
        | true =>
          simp only [ite_true]
          rw [hs (Or.inl rfl)]
          exact ⟨ih1, ih2⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          by_cases hk : kc = r.u.take kc.length
          · rw [if_pos hk]
            constructor
            · intro r' h; cases h
            · intro h; cases h
          · rw [if_neg hk, hs (Or.inr hk)]
            exact ⟨ih1, ih2⟩
    · simp only [hc, ite_false]
      exact ⟨ih1, ih2⟩

/-! ## Keys, the invariant and the check -/

structure Key (Q : Type) where
  z : Bool
  q : Q
  m : List Bool
  wf : Nat
  sf : Nat
  ht : Nat
  wt : Nat
  st : Nat
  deriving DecidableEq

variable (δ : Q → Bool → Option (Bool × Dir × Q)) (rr rl : List (Rule Q)) (K : Nat) (D S : List (Nat × Nat))
  (s0 : Nat) (qn : Q → Nat) (A : SA) (T : NT (List (Key Q × List Nat))) (stopA : Key Q → Nat → Bool)

/-- A hash of a key (collisions only cost time: `look` compares keys). -/
def kcode (k : Key Q) : Nat :=
  k.wf + 3 ^ K * (k.wt + 3 ^ K * (k.sf + 97 * (k.st + 97 * (k.ht + 3 * (2 * qn k.q + (if k.z then 1 else 0) +
    64 * k.m.foldr (fun b n => 2 * n + b.toNat) 1)))))

/-- The automaton states listed for a key. -/
def look (k : Key Q) : List Nat :=
  ((T.get (kcode K qn k)).getD []).foldr (fun e acc => if e.1 = k then e.2 ++ acc else acc) []

/-- The key of a configuration. -/
def key (c : ACfg Q) : Key Q :=
  match c.z with
  | .L => ⟨false, c.st, c.m, win K c.a, drun D (c.a.drop K), c3 c.o, win K c.o.tail, 0⟩
  | .R => ⟨true, c.st, c.m, win K c.b.tail, 0, 0, win K c.o, drun D (c.o.drop K)⟩

/-- The stack of a configuration, head first, toward the block. -/
def stk (c : ACfg Q) : List Nat :=
  match c.z with
  | .L => c.b.map Bool.toNat
  | .R => c3 c.b :: c.a.map Bool.toNat

/-- The invariant. -/
def Inv (c : ACfg Q) : Prop := ∃ p ∈ look K qn T (key K D c), SL A p (labs S s0 (stk c))

/-- Some state listed for `k` satisfies `P`. -/
def anyK (k : Key Q) (P : Nat → Bool) : Bool := (look K qn T k).any P

/-- Left zone, head on the block: a rightward crossing applies, and its result is in the invariant. -/
def crossL (k : Key Q) : Bool :=
  match findA rr k.q k.m (kcells K k.wf).1 (kcells K k.wf).2 with
  | .yes r => (popsD K D r.u.length (k.wf, k.sf)).all fun x =>
      anyK K qn T ⟨true, k.q, r.v, k.wt, 0, 0, x.1, x.2⟩ fun p2 => accepts A p2 (labs S s0 (k.ht :: r.u.map Bool.toNat))
  | _ => false

/-- Left zone, a machine step from the head cell with label `lab` and the rest of the stack accepted from `y`. -/
def stepL (k : Key Q) (lab y : Nat) : Bool :=
  stopA k lab ||
  match δ k.q (lab % 3 = 1) with
  | none => true
  | some (w, .R, q2) =>
    anyK K qn T ⟨false, q2, k.m, (pushD K D k.wf k.sf w.toNat).1, (pushD K D k.wf k.sf w.toNat).2, k.ht, k.wt, k.st⟩
      fun p2 => sub A y p2
  | some (w, .L, q2) => (popD K D k.wf k.sf).all fun x =>
      anyK K qn T ⟨false, q2, k.m, x.2.1, x.2.2, k.ht, k.wt, k.st⟩ fun p2 =>
        (A.out p2).any fun e => e.1 == (if x.1 = 2 then 0 else x.1) + 6 * dstep S (lab / 6) w.toNat &&
          (A.out e.2).contains (w.toNat + 3 * (lab / 3 % 2) + 6 * (lab / 6), y)

/-- The known cells of the right zone's `b`, from its head cell `c` and the window `wf` of its tail. -/
def ctxR (wf c : Nat) : List Bool × Bool :=
  if c = 2 then ([], true) else ((c = 1 : Bool) :: (kcells K wf).1, (kcells K wf).2)

/-- Right zone, a machine step from the head cell with label `lab`, the rest of the stack accepted from `y`. -/
def stepP (k : Key Q) (lab y : Nat) : Bool :=
  match δ k.q (lab % 3 = 1) with
  | none => true
  | some (w, .R, q2) => (popP K k.wf).all fun x =>
      anyK K qn T ⟨true, q2, k.m, x.2, 0, k.ht, k.wt, k.st⟩ fun p2 =>
        (A.out p2).any fun e => e.1 == x.1 + 6 * dstep S (lab / 6) w.toNat &&
          (A.out e.2).contains (w.toNat + 3 * (lab / 3 % 2) + 6 * (lab / 6), y)
  | some (w, .L, q2) => !(lab / 3 % 2 = 1 : Bool) &&
      anyK K qn T ⟨true, q2, k.m, pushP K k.wf w.toNat, 0, k.ht, k.wt, k.st⟩ fun p2 => sub A y p2

/-- Right zone, from the head cell with label `lab` and the rest of the stack (`a`) accepted from `y`. -/
def stepR (k : Key Q) (lab y : Nat) : Bool :=
  match (if lab / 3 % 2 = 1 then findA rl k.q k.m (ctxR K k.wf (lab % 3)).1 (ctxR K k.wf (lab % 3)).2 else .no) with
  | .unk => false
  | .yes r => (popsP K D r.u.length (lab % 3, k.wf)).all fun x =>
      anyK K qn T ⟨false, k.q, r.v, k.wt, k.st, x.1, x.2, 0⟩ fun p2 => accepts A p2 (labs S s0 (r.u.map Bool.toNat))
  | .no => stepP δ K S qn A T k lab y

/-- All obligations of one key and state. -/
def entryOK (k : Key Q) (p : Nat) : Bool :=
  (!(!k.z && A.bot.contains p) || crossL rr K D S s0 qn A T k) &&
  (A.out p).all fun e => if k.z then stepR δ rl K D S s0 qn A T k e.1 e.2 else stepL δ K D S qn A T stopA k e.1 e.2

def entriesOK (l : List (Nat × List (Key Q × List Nat))) : Bool :=
  l.all fun x => x.2.all fun e => e.2.all fun p => entryOK δ rr rl K D S s0 qn A T stopA e.1 p

/-- The check. -/
def check : Bool := entriesOK δ rr rl K D S s0 qn A T stopA T.toList

/-- The stop predicate on configurations: in the left zone, `stopA` on the key and the head label. -/
def stopC (c : ACfg Q) : Bool :=
  match c.z, labs S s0 (stk c) with
  | .L, lab :: _ => stopA (key K D c) lab
  | _, _ => false

end

/-- Split a `List.all` check into a prefix and the rest (for chunked `decide +kernel`). -/
theorem all_split {α : Type} (p : α → Bool) (n : Nat) (l : List α) (h1 : (l.take n).all p = true)
    (h2 : (l.drop n).all p = true) : l.all p = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]; rfl

/-! ## Soundness -/

section
variable {Q : Type} [DecidableEq Q] {δ : Q → Bool → Option (Bool × Dir × Q)} {rr rl : List (Rule Q)} {K : Nat}
  {D S : List (Nat × Nat)} {s0 : Nat} {qn : Q → Nat} {A : SA} {T : NT (List (Key Q × List Nat))}
  {stopA : Key Q → Nat → Bool}

theorem look_mem {k : Key Q} {p : Nat} (h : p ∈ look K qn T k) :
    ∃ es, (kcode K qn k, es) ∈ T.toList ∧ ∃ e ∈ es, e.1 = k ∧ p ∈ e.2 := by
  unfold look at h
  cases hg : T.get (kcode K qn k) with
  | none => rw [hg] at h; simp at h
  | some es =>
    rw [hg] at h
    refine ⟨es, NT.mem_of_get _ _ _ hg, ?_⟩
    simp only [Option.getD_some] at h
    clear hg
    induction es with
    | nil => simp at h
    | cons e es ih =>
      simp only [List.foldr_cons] at h
      split at h
      · rename_i he
        rcases List.mem_append.1 h with h | h
        · exact ⟨e, by simp, he, h⟩
        · obtain ⟨e', h1, h2⟩ := ih h; exact ⟨e', by simp [h1], h2⟩
      · obtain ⟨e', h1, h2⟩ := ih h; exact ⟨e', by simp [h1], h2⟩

theorem entry_of_check (hc : check δ rr rl K D S s0 qn A T stopA = true) {k : Key Q} {p : Nat}
    (h : p ∈ look K qn T k) : entryOK δ rr rl K D S s0 qn A T stopA k p = true := by
  obtain ⟨es, h1, e, he, rfl, hp⟩ := look_mem h
  simp only [check, entriesOK, List.all_eq_true] at hc
  exact hc _ h1 e he p hp

theorem anyK_inv {k : Key Q} {P : Nat → Bool} (h : anyK K qn T k P = true) : ∃ p ∈ look K qn T k, P p = true := by
  simpa [anyK] using h

theorem labs_cons (x : Nat) (r : List Nat) :
    labs S s0 (x :: r) = (x + 3 * (if r.isEmpty then 1 else 0) + 6 * srun S s0 r) :: labs S s0 r := rfl


end

end Safe
end Zone
end TM
