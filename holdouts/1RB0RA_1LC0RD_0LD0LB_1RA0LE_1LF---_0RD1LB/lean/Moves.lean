import Stretch

/-! # The head on a tape that is cut where two equal cells meet

Between two cuts the cells alternate, so a tape is a list of lengths.  `Len` is a length that is known exactly
(`(c, false)`) or only as `c + 4 K` (`(c, true)`).  `move` crosses a whole alternating stretch at once, or makes one
step of the machine; `exec` goes on until the head leaves the part of the tape that is described.  `exec_sound`: the
machine does the same, for all lengths and any tape outside. -/
set_option maxRecDepth 4000
namespace H138104
open TM

/-- The first cell after a cut, when the stretch before it has `n` cells and begins with `b`. -/
def beyond (b : Bool) (n : Nat) : Bool := b ^^ !odd n

/-- Alternating stretches of the lengths `ns`, cut from each other, the first cell `b`, in front of `T`. -/
def seg : Bool → List Nat → Tape → Tape
  | _, [], T => T
  | b, n :: ns, T => alt b n (seg (beyond b n) ns T)

abbrev Len := Nat × Bool
abbrev Side := Bool × List Len

def Rep (a : Len) (n : Nat) : Prop := 1 ≤ a.1 ∧ ∃ K, n = a.1 + 4 * K ∧ (a.2 = false → K = 0)

inductive Reps : List Len → List Nat → Prop
  | nil : Reps [] []
  | cons {a n l ns} : Rep a n → Reps l ns → Reps (a :: l) (n :: ns)

theorem rep_odd {a : Len} {n : Nat} (h : Rep a n) : odd n = odd a.1 := by
  obtain ⟨_, K, e, _⟩ := h; rw [e, odd_add, odd_four, Bool.xor_false]

/-- One cell off. -/
def pop : Side → Option Side
  | (b, (c, g) :: l) => if c = 1 then (if g then none else some (b, l)) else if c = 0 then none else some (!b, (c - 1, g) :: l)
  | _ => none

/-- A stretch `a` on, whose outer cell is `b'`. -/
def push (b' : Bool) (a : Len) : Side → Side
  | (_, []) => (b', [a])
  | (b, (c, g) :: l) => if b = (b' ^^ odd a.1) then (b', (a.1 + c, a.2 || g) :: l) else (b', a :: (c, g) :: l)

theorem pop_sound {x y : Side} (h : pop x = some y) {ns : List Nat} (r : Reps x.2 ns) :
    ∃ ms, Reps y.2 ms ∧ ∀ T, seg x.1 ns T = cons x.1 (seg y.1 ms T) := by
  obtain ⟨b, l⟩ := x
  cases r with
  | nil => simp [pop] at h
  | @cons a n l ns ra rl =>
    obtain ⟨c, g⟩ := a
    obtain ⟨h1, K, e, hK⟩ := ra
    simp only [pop] at h
    split at h
    · rename_i c1
      split at h
      · cases h
      · rename_i g1
        cases h
        have : K = 0 := hK (by simpa using g1)
        subst this
        refine ⟨ns, rl, fun T => ?_⟩
        have en : n = 1 := by simpa [c1] using e
        subst en
        show cons b (alt (!b) 0 (seg (beyond b 1) ns T)) = _
        have : beyond b 1 = b := by cases b <;> rfl
        rw [this]; rfl
    · split at h
      · cases h
      · rename_i c1 c0
        cases h
        simp only at e h1
        refine ⟨(n - 1) :: ns, .cons ⟨by simp only; omega, K, by simp only; omega, hK⟩ rl, fun T => ?_⟩
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        show cons b (alt (!b) m _) = cons b (alt (!b) m _)
        have : beyond b (m + 1) = beyond (!b) m := by
          simp only [beyond, odd_succ]; cases b <;> cases odd m <;> rfl
        rw [this]; rfl

theorem push_sound (b' : Bool) {a : Len} {n : Nat} (ra : Rep a n) {x : Side} {ns : List Nat} (r : Reps x.2 ns) :
    ∃ ms, Reps (push b' a x).2 ms ∧ ∀ T, alt b' n (seg x.1 ns T) = seg (push b' a x).1 ms T := by
  obtain ⟨b, l⟩ := x
  cases r with
  | nil => exact ⟨[n], .cons ra .nil, fun T => rfl⟩
  | @cons a1 n1 l ns r1 rl =>
    obtain ⟨c, g⟩ := a1
    simp only [push]
    split
    · rename_i hb
      obtain ⟨h1, K, e, hK⟩ := ra
      obtain ⟨h2, K', e', hK'⟩ := r1
      simp only at e' h2
      refine ⟨(n + n1) :: ns, .cons ⟨by simp only; omega, K + K', by simp only; omega, ?_⟩ rl, fun T => ?_⟩
      · intro h
        simp only [Bool.or_eq_false_iff] at h
        have := hK h.1; have := hK' h.2; omega
      · have o : odd n = odd a.1 := by rw [e, odd_add, odd_four, Bool.xor_false]
        show alt b' n (alt b n1 _) = alt b' (n + n1) _
        rw [alt_join _ _ _ _ (by rw [hb, o])]
        have : beyond b n1 = beyond b' (n + n1) := by
          rw [hb, ← o]; simp only [beyond, odd_add]; cases b' <;> cases odd n <;> cases odd n1 <;> rfl
        rw [this]
    · rename_i hb
      refine ⟨n :: n1 :: ns, .cons ra (.cons r1 rl), fun T => ?_⟩
      show _ = alt b' n (seg (beyond b' n) (n1 :: ns) T)
      have : b = beyond b' n := by
        rw [← rep_odd ra] at hb
        revert hb; simp only [beyond]; cases b <;> cases b' <;> cases odd n <;> simp
      rw [this]

/-! ## Moves -/

/-- `right`: the head reads the first cell of `R`; otherwise it reads the first cell of `L` (it has just gone left). -/
structure Pos where
  right : Bool
  s : St
  L : Side
  R : Side

def Pos.at (z : Pos) (ls rs : List Nat) (X Y : Tape) : Config :=
  match z.right with
  | true => ⟨seg z.L.1 ls X, seg z.R.1 rs Y, z.s⟩
  | false => lcfg (seg z.L.1 ls X) (seg z.R.1 rs Y) z.s

/-- The phase in which the head crosses the cells to the right, if it does. -/
def phase : St → Bool → Option Nat
  | .A, true => some 0
  | .A, false => some 1
  | .B, true => some 2
  | .D, false => some 3
  | _, _ => none

theorem phase_spec {s : St} {b : Bool} {p : Nat} (h : phase s b = some p) : s = st p ∧ b = bit p := by
  cases s <;> cases b <;> simp [phase] at h <;> subst h <;> exact ⟨rfl, rfl⟩

def one : Len := (1, false)
theorem rep_one : Rep one 1 := ⟨by decide, 0, rfl, fun _ => rfl⟩

def move (z : Pos) : Option Pos :=
  match z.right with
  | true => match z.R with
    | (_, []) => none
    | (b, a :: l) => match phase z.s b with
      | some p => if a.1 = 0 then none else some ⟨true, st (p + a.1), push (bit (p + a.1)) a z.L, (beyond b a.1, l)⟩
      | none => match trans z.s b, pop z.R with
        | some (w, .R, s), some r => some ⟨true, s, push w one z.L, r⟩
        | some (w, .L, s), some r => some ⟨false, s, z.L, push w one r⟩
        | _, _ => none
  | false => match z.L with
    | (_, []) => none
    | (b, a :: l) =>
      if z.s = lst b then
        if a.1 = 0 then none else some ⟨false, lst (b ^^ odd a.1), (beyond b a.1, l), push (b ^^ odd a.1) a z.R⟩
      else match trans z.s b, pop z.L with
        | some (w, .R, s), some r => some ⟨true, s, push w one r, z.R⟩
        | some (w, .L, s), some r => some ⟨false, s, r, push w one z.R⟩
        | _, _ => none

theorem step_one {c c' : Config} (h : step c = some c') : steps 1 c = some c' := by
  have h : TM.step trans c = some c' := h
  show TM.steps trans 1 c = _
  simp [TM.steps, h]

theorem move_sound {z z' : Pos} (h : move z = some z') {ls rs : List Nat} (hl : Reps z.L.2 ls) (hr : Reps z.R.2 rs) :
    ∃ n ls' rs', 0 < n ∧ Reps z'.L.2 ls' ∧ Reps z'.R.2 rs' ∧
      ∀ X Y, steps n (z.at ls rs X Y) = some (z'.at ls' rs' X Y) := by
  obtain ⟨right, s, L, R⟩ := z
  cases right with
  | true =>
    obtain ⟨b, l⟩ := R
    cases hr with
    | nil => simp [move] at h
    | @cons a n l rs ra rl =>
      simp only [move] at h
      split at h
      · -- over a whole stretch to the right
        rename_i p hp
        obtain ⟨rfl, rfl⟩ := phase_spec hp
        split at h
        · cases h
        cases h
        obtain ⟨ms, r1, e1⟩ := push_sound (bit (p + a.1)) ra hl
        obtain ⟨h1, K, e, _⟩ := ra
        refine ⟨n, ms, rs, by omega, r1, rl, fun X Y => ?_⟩
        have eb : bit (p + n) = bit (p + a.1) := by
          rw [e, ← Nat.add_assoc]; simp only [bit]; rw [odd_add_four]
        have es : st (p + n) = st (p + a.1) := st_congr (by omega)
        have ey : beyond (bit p) n = beyond (bit p) a.1 := by simp only [beyond]; rw [e, odd_add_four]
        show steps n ⟨seg L.1 ls X, alt (bit p) n (seg (beyond (bit p) n) rs Y), st p⟩ = _
        rw [travel_right, eb, es, ey, e1 X]; rfl
      · -- one step
        rename_i hp
        split at h
        · rename_i w s' r ht hq
          cases h
          obtain ⟨ms, r1, e1⟩ := push_sound w rep_one hl
          obtain ⟨ks, r2, e2⟩ := pop_sound hq (.cons ra rl)
          refine ⟨1, ms, ks, by decide, r1, r2, fun X Y => ?_⟩
          refine step_one (c := ⟨seg L.1 ls X, seg b (n :: rs) Y, s⟩) ?_
          have e2 := e2 Y
          dsimp only at e2 ht
          rw [e2]
          show TM.step trans _ = _
          simp only [TM.step, cons_zero, ht, tail_cons]
          show _ = some (⟨seg (push w one L).1 ms X, seg r.1 ks Y, s'⟩ : Config)
          rw [← e1 X]; rfl
        · rename_i w s' r ht hq
          cases h
          obtain ⟨ks, r2, e2⟩ := pop_sound hq (.cons ra rl)
          obtain ⟨ms, r1, e1⟩ := push_sound w rep_one r2
          refine ⟨1, ls, ms, by decide, hl, r1, fun X Y => ?_⟩
          refine step_one (c := ⟨seg L.1 ls X, seg b (n :: rs) Y, s⟩) ?_
          have e2 := e2 Y
          dsimp only at e2 ht
          rw [e2]
          show TM.step trans _ = _
          simp only [TM.step, cons_zero, ht, tail_cons]
          show _ = some (lcfg (seg L.1 ls X) (seg (push w one r).1 ms Y) s')
          rw [← e1 Y]; rfl
        · cases h
  | false =>
    obtain ⟨b, l⟩ := L
    cases hl with
    | nil => simp [move] at h
    | @cons a n l ls ra rl =>
      simp only [move] at h
      split at h
      · rename_i hs
        subst hs
        split at h
        · cases h
        cases h
        obtain ⟨ms, r1, e1⟩ := push_sound (b ^^ odd a.1) ra hr
        have eo := rep_odd ra
        obtain ⟨h1, K, e, _⟩ := ra
        refine ⟨n, ls, ms, by omega, rl, r1, fun X Y => ?_⟩
        show steps n (lcfg (alt b n (seg (beyond b n) ls X)) (seg R.1 rs Y) (lst b)) = _
        have ey : beyond b n = beyond b a.1 := by simp only [beyond, eo]
        rw [travel_left, eo, ey, e1 Y]; rfl
      · split at h
        · rename_i w s' r ht hq
          cases h
          obtain ⟨ks, r2, e2⟩ := pop_sound hq (.cons ra rl)
          obtain ⟨ms, r1, e1⟩ := push_sound w rep_one r2
          refine ⟨1, ms, rs, by decide, r1, hr, fun X Y => ?_⟩
          refine step_one (c := (lcfg (seg b (n :: ls) X) (seg R.1 rs Y) s)) ?_
          have e2 := e2 X
          dsimp only at e2 ht
          rw [e2, lcfg_cons]
          show TM.step trans _ = _
          simp only [TM.step, cons_zero, ht, tail_cons]
          show _ = some (⟨seg (push w one r).1 ms X, seg R.1 rs Y, s'⟩ : Config)
          rw [← e1 X]; rfl
        · rename_i w s' r ht hq
          cases h
          obtain ⟨ks, r2, e2⟩ := pop_sound hq (.cons ra rl)
          obtain ⟨ms, r1, e1⟩ := push_sound w rep_one hr
          refine ⟨1, ks, ms, by decide, r2, r1, fun X Y => ?_⟩
          refine step_one (c := (lcfg (seg b (n :: ls) X) (seg R.1 rs Y) s)) ?_
          have e2 := e2 X
          dsimp only at e2 ht
          rw [e2, lcfg_cons]
          show TM.step trans _ = _
          simp only [TM.step, cons_zero, ht, tail_cons]
          show _ = some (lcfg (seg r.1 ks X) (seg (push w one R).1 ms Y) s')
          rw [← e1 Y]; rfl
        · cases h

/-- Is the head at the end of the part that is described? -/
def Pos.done (z : Pos) : Bool := if z.right then z.R.2.isEmpty else z.L.2.isEmpty

def exec : Nat → Pos → Option Pos
  | 0, _ => none
  | n + 1, z => if z.done then some z else match move z with
    | some z' => exec n z'
    | none => none

theorem exec_sound (m : Nat) : ∀ {z z' : Pos}, exec m z = some z' → ∀ {ls rs : List Nat}, Reps z.L.2 ls → Reps z.R.2 rs →
    ∃ n ls' rs', (z.done = false → 0 < n) ∧ z'.done = true ∧ Reps z'.L.2 ls' ∧ Reps z'.R.2 rs' ∧
      ∀ X Y, steps n (z.at ls rs X Y) = some (z'.at ls' rs' X Y) := by
  induction m with
  | zero => intro z z' h; cases h
  | succ m ih =>
    intro z z' h ls rs hl hr
    simp only [exec] at h
    split at h
    · rename_i hd
      cases h
      exact ⟨0, ls, rs, by simp [hd], hd, hl, hr, fun _ _ => rfl⟩
    · split at h
      · rename_i z1 hz
        obtain ⟨n1, l1, r1, p1, hl1, hr1, e1⟩ := move_sound hz hl hr
        obtain ⟨n2, l2, r2, _, hd, hl2, hr2, e2⟩ := ih h hl1 hr1
        exact ⟨n1 + n2, l2, r2, fun _ => by omega, hd, hl2, hr2, fun X Y => steps_seq trans (e1 X Y) (e2 X Y)⟩
      · cases h

end H138104
