import SweepRule

/-!
# 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: the chain of units, proved sweep for sweep

`py/unit_chain.py` describes the machine as a chain of units that pass letters P, Q, R, T to the left.  Here the
chain is a rule of its own on lists of units, each with the letters it has still to send to its left neighbour
(`CS`, `cstep`), and `cstep_ok` proves that one step of it is one sweep of the proved sweep rule `sweep`: `cenc`
writes a state of the chain as the list of units of the sweep rule, and `sweep (cenc s) = some (cenc s')` whenever
`cstep s = some s'`.  The marks `S` and `T` of the sweep rule are exactly the letters in transit.

A letter travels left through the units (`wave`) as in the table of `unit_chain.py`; the state `Z` of the sweep rule
says, besides the letter, whether the unit on the left will keep a letter R back (`P3`) or not (`P6`).
-/

namespace H72026.Sweep

/-- A letter that a unit has still to send to its left neighbour. -/
inductive Lt where
  | P | R | T (w : Nat)
  deriving DecidableEq, Repr

/-- A unit of the chain: its size and the letters it has still to send, first first. -/
structure CU where
  u : Nat
  p : List Lt
  deriving DecidableEq, Repr

/-- A state of the chain: the item at the left end, the units from left to right (the last is the long unit),
and the letters that wait at the right end. -/
structure CS where
  l : Item
  cs : List CU
  e : List Lt
  deriving DecidableEq, Repr

/-! ## The chain as a list of units of the sweep rule -/

/-- How much a unit with these letters adds to its right neighbour. -/
def off : List Lt → Nat
  | [.R] => 2
  | [.P] => 2
  | _ => 0

/-- Units of the sweep rule written before a unit with these letters (a merge of two units under way). -/
def pre : List Lt → List Item
  | [.R, .T w] => [⟨.S, 0⟩, ⟨.I, w + 2⟩]
  | [.T w] => [⟨.I, w⟩]
  | _ => []

def isT : List Lt → Bool
  | [.T _] => true
  | _ => false

/-- The item of a unit; `a` comes from its left neighbour, `np` are the letters of its right neighbour. -/
def citem (a : Nat) (c : CU) (np : List Lt) : Item :=
  if isT np then ⟨.T, c.u + a - 1⟩ else
  match c.p with
  | [.R] => ⟨.S, c.u + a⟩
  | [.P] => ⟨.S, c.u + a + 1⟩
  | _ => ⟨.I, c.u + a⟩

/-- The letters of the next unit to the right. -/
def npof : List CU → List Lt → List Lt
  | [], e => e
  | d :: _, _ => d.p

def encs (a : Nat) : List CU → List Lt → List Item
  | [], e => pre e ++ [⟨.E, 14 + a⟩]
  | c :: r, e => pre c.p ++ citem a c (npof r e) :: encs (off c.p) r e

/-- The list of units of the sweep rule. -/
def cenc (s : CS) : List Item := s.l :: encs (if s.l.m = .S then 2 else 0) s.cs s.e

/-! ## One step of the chain -/

/-- The letters a unit keeps back when the state `z` enters it, and what that adds to its right neighbour. -/
def pnd (z : Z) : List Lt := if z = .P3 then [.R] else []
def dz (z : Z) : Nat := if z = .P3 then 2 else 0

/-- A letter travels left: `us` are the units it has still to cross (right to left, the left end last), `acc` the
units it has crossed (left to right). A unit of size 2 that reads P vanishes with its right neighbour `w`. -/
def wave : Z → List Nat → List CU → List Lt → Option CS
  | _, [], _, _ => none
  | z, [u], acc, e =>
    match atLeft z u with
    | none => none
    | some 0 => some ⟨⟨.I, 5⟩, ⟨u - 3 + z.g, pnd z⟩ :: acc, e⟩
    | some (k + 1) => some ⟨⟨z.mk, u + k + 1 + z.g⟩, acc, e⟩
  | z, u :: v :: us, acc, e =>
    match next z u (v :: us) with
    | none => none
    | some z' =>
      if z'.g ≤ u + z.g then
        if z = .P3 ∧ u = 2 then
          if z' = .P6 then
            match acc with
            | [w] => if w.p = [] ∧ e = [] then wave z' (v :: us) [] [.R, .T w.u] else none
            | w :: y :: r =>
              if w.p = [] ∧ y.p = [] then wave z' (v :: us) (⟨y.u, [.R, .T w.u]⟩ :: r) e else none
            | [] => none
          else none
        else if dz z' ≤ u + z.g - z'.g then
          wave z' (v :: us) (⟨u + z.g - z'.g - dz z', pnd z⟩ :: acc) e
        else none
      else none

/-- The next unit to the right is a plain one. -/
def firstPlain : List CU → List Lt → Bool
  | [], e => pre e == []
  | d :: r, e => pre d.p == [] && !isT (npof r e)

/-- A unit of rule size `s` sends its R (or the long unit its P). -/
def sstop (us : List Nat) (s : Nat) (r : List CU) (e : List Lt) : Option CS :=
  match us with
  | [] => none
  | v :: us' =>
    match next .S s (v :: us') with
    | none => none
    | some z' =>
      if z'.g ≤ s + 2 ∧ dz z' ≤ s + 2 - z'.g then wave z' (v :: us') (⟨s + 2 - z'.g - dz z', []⟩ :: r) e else none

/-- The left neighbour of a merge reads T: it takes the size of the unit `w` that vanished. -/
def tcore (us : List Nat) (c w : Nat) (acc : List CU) (e : List Lt) : Option CS :=
  if c < 2 ∨ us = [] then none else
  if c = 2 then wave (turn us) us (⟨w, []⟩ :: acc) e
  else match next .T (c - 1) us with
    | none => none
    | some z' =>
      if z'.g ≤ c - 1 + (w + 2) ∧ dz z' ≤ c - 1 + (w + 2) - z'.g then
        wave z' us (⟨c - 1 + (w + 2) - z'.g - dz z', []⟩ :: acc) e
      else none

def tstop (us : List Nat) (c w : Nat) (r : List CU) (e : List Lt) : Option CS :=
  match r with
  | [] => tcore us c w [] []
  | y :: r' => tcore us c w (⟨y.u, []⟩ :: r') e

/-- The left neighbour of a merge reads R. -/
def s0stop (us : List Nat) (acc : List CU) (e : List Lt) : Option CS :=
  match us with
  | v :: v2 :: rest =>
    match next .R v (v2 :: rest) with
    | none => none
    | some z' =>
      if z'.g ≤ v + 1 ∧ dz z' ≤ v + 2 - z'.g then wave z' (v2 :: rest) (⟨v + 2 - z'.g - dz z', []⟩ :: acc) e
      else none
  | _ => none

/-- A new round: the long unit loses 3, sends R and keeps P back. -/
def estop : List Nat → Option CS
  | x :: v :: rest => if x % 3 = 0 ∧ 3 ≤ x then wave .R (v :: rest) [⟨x - 3, [.P]⟩] [] else none
  | _ => none

/-- To the first unit with a letter to send. -/
def cgo (us : List Nat) : List CU → List Lt → Option CS
  | c :: r, e =>
    match npof r e with
    | [.T w] => if c.p = [] then tstop us c.u w r e else none
    | _ =>
      match c.p with
      | [] => cgo (c.u :: us) r e
      | [.R] => if c.u ≠ 0 ∧ firstPlain r e = true then sstop us c.u r e else none
      | [.P] => if r = [] ∧ e = [] then sstop us (c.u + 1) r e else none
      | [.R, .T w] => s0stop us (⟨c.u, [.T w]⟩ :: r) e
      | _ => none
  | [], e =>
    match e with
    | [] => estop us
    | [.R, .T w] => s0stop us [] [.T w]
    | _ => none

/-- A letter kept back at the left end. -/
def leftS (l : Nat) (cs : List CU) (e : List Lt) : Option CS :=
  match atLeft .S l with
  | none => none
  | some 0 => some ⟨⟨.I, 5⟩, ⟨l - 3 + 2, []⟩ :: cs, e⟩
  | some (k + 1) => some ⟨⟨.I, l + k + 1 + 2⟩, cs, e⟩

/-- One step of the chain. -/
def cstep (s : CS) : Option CS :=
  match s.l.m with
  | .S => if s.l.u ≠ 0 ∧ s.cs ≠ [] ∧ firstPlain s.cs s.e = true then leftS s.l.u s.cs s.e else none
  | .I => cgo [s.l.u] s.cs s.e
  | _ => none

/-! ## Proof: a step of the chain is a sweep -/

/-- The states of the way back that carry a letter P, Q or R. -/
def good (z : Z) : Prop := z = .P3 ∨ z = .P6 ∨ z = .Q ∨ z = .R

theorem good_turn (us : List Nat) : good (turn us) := by
  rcases turn_cases us with h | h <;> simp [good, h]

theorem next_good {z z' : Z} {u : Nat} {us : List Nat} (hz : z ≠ .E) (h : next z u us = some z') : good z' := by
  unfold next at h
  split at h <;> (try split at h) <;> simp_all [good] <;> subst_vars <;> first | exact good_turn _ | simp [good]

theorem mk_good {z : Z} (h : good z) : z.mk = (if z = .P3 then .S else .I) := by
  rcases h with h | h | h | h <;> subst h <;> rfl

theorem pre_pnd (z : Z) : pre (pnd z) = [] := by unfold pnd; split <;> rfl
theorem off_pnd (z : Z) : off (pnd z) = dz z := by unfold pnd dz; split <;> rfl
theorem dz_good {z : Z} (h : good z) : (if z.mk = .S then 2 else 0) = dz z := by
  rcases h with h | h | h | h <;> subst h <;> rfl

theorem citem_pnd {z : Z} (hz : good z) {np : List Lt} (h : isT np = false) (a u : Nat) :
    citem a ⟨u, pnd z⟩ np = ⟨z.mk, u + a⟩ := by
  rcases hz with hz | hz | hz | hz <;> subst hz <;> simp [citem, h, pnd, Z.mk]

theorem citem_nil {np : List Lt} (h : isT np = false) (a u : Nat) : citem a ⟨u, []⟩ np = ⟨.I, u + a⟩ := by
  simp [citem, h]

theorem citem_T {np : List Lt} (h : isT np = true) (a : Nat) (c : CU) : citem a c np = ⟨.T, c.u + a - 1⟩ := by
  simp [citem, h]

theorem citem_of_nil {c : CU} (h : c.p = []) (a : Nat) (np : List Lt) : citem a c np = citem a ⟨c.u, []⟩ np := by
  obtain ⟨u, p⟩ := c; simp only at h; subst h; rfl

theorem citem_RT (a u w : Nat) (np : List Lt) : citem a ⟨u, [.R, .T w]⟩ np = citem a ⟨u, []⟩ np := by
  simp [citem]

theorem citem_Tw (a u w : Nat) (np : List Lt) : citem a ⟨u, [.T w]⟩ np = citem a ⟨u, []⟩ np := by
  simp [citem]

theorem wave_ok : ∀ {us : List Nat} {z : Z} {acc : List CU} {e : List Lt} {s' : CS}, good z →
    isT (npof acc e) = false → wave z us acc e = some s' →
    back z us z.mk z.g (encs (dz z) acc e) = some (cenc s')
  | [], _, _, _, _, _, _, h => by simp [wave] at h
  | [u], z, acc, e, s', hz, hT, h => by
    simp only [wave] at h
    simp only [back]
    split at h
    · cases h
    · rename_i hk; rw [hk]; cases h
      simp [cenc, encs, pre_pnd, off_pnd, citem_pnd hz hT]
    · rename_i k hk; rw [hk]; cases h
      simp [cenc, dz_good hz]
  | u :: v :: us, z, acc, e, s', hz, hT, h => by
    have hE : z ≠ .E := by rcases hz with h | h | h | h <;> subst h <;> decide
    simp only [wave] at h
    simp only [back]
    rcases hn : next z u (v :: us) with _ | z'
    · simp [hn] at h
    simp only [hn] at h ⊢
    have hz' := next_good hE hn
    by_cases hg : z'.g ≤ u + z.g
    · simp only [hg, ite_true] at h ⊢
      by_cases hv : z = .P3 ∧ u = 2
      · obtain ⟨rfl, rfl⟩ := hv
        simp only [and_self, ite_true] at h
        by_cases h6 : z' = .P6
        · subst z'
          simp only [ite_true] at h
          match acc, hT, h with
          | [w], hT, h =>
            by_cases hw : w.p = [] ∧ e = []
            · simp only [hw, and_self, ite_true] at h
              have := wave_ok hz' (by simp [npof, isT]) h
              obtain ⟨hw1, rfl⟩ := hw
              simpa [encs, dz, npof, hw1, citem_of_nil hw1, citem, pre, off, Z.mk, Z.g, isT] using this
            · simp [hw] at h
          | w :: y :: r, hT, h =>
            by_cases hw : w.p = [] ∧ y.p = []
            · simp only [hw, and_self, ite_true] at h
              have := wave_ok hz' (by simp [npof, isT]) h
              simp only [encs, pre, off, npof, dz, hw.1, hw.2, citem_RT, citem_of_nil hw.1, citem_of_nil hw.2,
                List.nil_append, List.cons_append, ite_true] at this ⊢
              rw [citem_nil (np := []) rfl]
              exact this
            · simp [hw] at h
          | [], _, h => simp at h
        · simp [h6] at h
      · simp only [hv, ite_false] at h
        by_cases hd : dz z' ≤ u + z.g - z'.g
        · simp only [hd, ite_true] at h
          have := wave_ok hz' (by simp only [npof, pnd]; split <;> rfl) h
          rw [encs, pre_pnd, off_pnd, List.nil_append, citem_pnd hz hT] at this
          rwa [show u + z.g - z'.g - dz z' + dz z' = u + z.g - z'.g by omega] at this
        · simp [hd] at h
    · simp [hg] at h

theorem citem_of_Tw {c : CU} {w : Nat} (h : c.p = [.T w]) (a : Nat) (np : List Lt) :
    citem a c np = citem a ⟨c.u, []⟩ np := by
  obtain ⟨u, p⟩ := c; simp only at h; subst h; rfl

theorem notT_of_pre {p : List Lt} (h : pre p = []) : isT p = false := by
  match p with
  | [.T _] => simp [pre] at h
  | [] | [.P] | [.R] | .P :: _ :: _ | .R :: _ :: _ | .T _ :: _ :: _ => rfl

theorem notT_first {r : List CU} {e : List Lt} (h : firstPlain r e = true) : isT (npof r e) = false := by
  cases r with
  | nil => simp only [firstPlain, beq_iff_eq] at h; exact notT_of_pre h
  | cons d r => simp only [firstPlain, Bool.and_eq_true, beq_iff_eq] at h; exact notT_of_pre h.1

theorem encs_shift {r : List CU} {e : List Lt} (h : firstPlain r e = true) :
    ∃ m v rest, encs 2 r e = ⟨m, v⟩ :: rest ∧ encs 0 r e = ⟨m, v - 2⟩ :: rest ∧ 2 ≤ v := by
  cases r with
  | nil =>
    simp only [firstPlain, beq_iff_eq] at h
    exact ⟨.E, 16, [], by simp [encs, h], by simp [encs, h], by omega⟩
  | cons d r =>
    simp only [firstPlain, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨u, p⟩ := d
    simp only [encs, h.1, List.nil_append, citem, h.2]
    match p with
    | [.R] => exact ⟨_, _, _, rfl, by simp, by omega⟩
    | [.P] => exact ⟨_, _, _, rfl, by simp, by omega⟩
    | [] | [.T _] | .P :: _ :: _ | .R :: _ :: _ | .T _ :: _ :: _ =>
      exact ⟨_, _, _, rfl, by simp, by omega⟩

theorem sstop_ok {us : List Nat} {s : Nat} {r : List CU} {e : List Lt} {s' : CS}
    (h : sstop us s r e = some s') (hT : isT (npof r e) = false) :
    back .S (s :: us) .I 2 (encs 0 r e) = some (cenc s') := by
  match us, h with
  | v :: us', h =>
    simp only [sstop] at h
    simp only [back]
    rcases hn : next .S s (v :: us') with _ | z'
    · simp [hn] at h
    simp only [hn] at h ⊢
    have hz' := next_good (by decide) hn
    by_cases hc : z'.g ≤ s + 2 ∧ dz z' ≤ s + 2 - z'.g
    · simp only [hc, and_self, ite_true] at h
      simp only [hc.1, ite_true]
      have := wave_ok hz' (by simp [npof, isT]) h
      simp only [encs, pre, List.nil_append, off] at this
      rw [citem_nil hT] at this
      simpa [show s + 2 - z'.g - dz z' + dz z' = s + 2 - z'.g by omega] using this
    · simp [hc] at h

theorem s0stop_ok {us : List Nat} {acc : List CU} {e : List Lt} {s' : CS}
    (h : s0stop us acc e = some s') (hT : isT (npof acc e) = true) :
    back .R us .T 1 (encs 0 acc e) = some (cenc s') := by
  match us, h with
  | v :: v2 :: rest, h =>
    simp only [s0stop] at h
    simp only [back]
    rcases hn : next .R v (v2 :: rest) with _ | z'
    · simp [hn] at h
    simp only [hn] at h ⊢
    have hz' := next_good (by decide) hn
    by_cases hc : z'.g ≤ v + 1 ∧ dz z' ≤ v + 2 - z'.g
    · simp only [hc, and_self, ite_true] at h
      simp only [hc.1, ite_true]
      have := wave_ok hz' (by simp [npof, isT]) h
      simp only [encs, pre, List.nil_append, off] at this
      rw [citem_T hT] at this
      simpa [show v + 2 - z'.g - dz z' + dz z' - 1 = v + 1 - z'.g by omega] using this
    · simp [hc] at h

theorem tcore_ok {us : List Nat} {c w : Nat} {acc : List CU} {e : List Lt} {s' : CS}
    (h : tcore us c w acc e = some s') (hT : isT (npof acc e) = false) :
    go us (⟨.T, c - 1⟩ :: ⟨.I, w⟩ :: encs 0 acc e) = some (cenc s') := by
  unfold tcore at h
  by_cases h1 : c < 2 ∨ us = []
  · simp [h1] at h
  simp only [h1, ite_false] at h
  have hc : 2 ≤ c := by omega
  obtain ⟨v, us', rfl⟩ : ∃ v us', us = v :: us' := by
    cases us with
    | nil => simp at h1
    | cons v us' => exact ⟨v, us', rfl⟩
  by_cases h2 : c = 2
  · subst h2
    simp only [ite_true] at h
    have := wave_ok (good_turn _) (by simp only [npof]; rfl) h
    simp only [encs, pre, List.nil_append, off] at this
    rw [citem_nil hT] at this
    simp only [go, show 2 - 1 = 1 from rfl, ite_true]
    rcases turn_cases (v :: us') with ht | ht <;> rw [ht] at this ⊢ <;> simpa [dz, Z.mk, Z.g] using this
  · simp only [h2, ite_false] at h
    have h3 : c - 1 ≠ 1 := by omega
    simp only [go, h3, ite_false, back]
    rcases hn : next .T (c - 1) (v :: us') with _ | z'
    · simp [hn] at h
    simp only [hn] at h ⊢
    have hz' := next_good (by decide) hn
    by_cases hd : z'.g ≤ c - 1 + (w + 2) ∧ dz z' ≤ c - 1 + (w + 2) - z'.g
    · simp only [hd, and_self, ite_true] at h
      simp only [hd.1, ite_true]
      have := wave_ok hz' (by simp [npof, isT]) h
      simp only [encs, pre, List.nil_append, off] at this
      rw [citem_nil hT] at this
      simpa [show c - 1 + (w + 2) - z'.g - dz z' + dz z' = c - 1 + (w + 2) - z'.g by omega] using this
    · simp [hd] at h

theorem tstop_ok {us : List Nat} {c w : Nat} {r : List CU} {e : List Lt} {s' : CS}
    (h : tstop us c w r e = some s') (hr : npof r e = [.T w]) :
    go us (citem 0 ⟨c, []⟩ (npof r e) :: encs 0 r e) = some (cenc s') := by
  rw [hr, citem_T rfl]
  cases r with
  | nil =>
    simp only [npof] at hr; subst hr
    have := tcore_ok h (by simp [npof, isT])
    simpa [encs, pre] using this
  | cons y r' =>
    simp only [npof] at hr
    have := tcore_ok h (by simp [npof, isT])
    simp only [encs, hr, pre, off, List.cons_append, List.nil_append, citem_of_Tw hr] at this ⊢
    simpa using this

theorem estop_ok {us : List Nat} {s' : CS} (h : estop us = some s') :
    go us [⟨.E, 14⟩] = some (cenc s') := by
  match us, h with
  | x :: v :: rest, h =>
    simp only [estop] at h
    by_cases hx : x % 3 = 0 ∧ 3 ≤ x
    · simp only [hx, and_self, ite_true] at h
      have := wave_ok (z := .R) (by simp [good]) (by simp [npof, isT]) h
      have hn : next .F x (v :: rest) = some .R := by simp [next, hx.1, hx.2]
      have hE : next .E 14 (x :: v :: rest) = some .F := rfl
      simp only [go, back, hE, hn]
      simp only [encs, pre, off, citem, isT, npof, List.nil_append, dz] at this
      simpa [Z.g, Z.mk, show x - 3 + 0 + 1 = x - 2 by omega, show 2 ≤ x by omega] using this
    · simp [hx] at h

theorem citem_R {c : CU} (h : c.p = [.R]) {np : List Lt} (hT : isT np = false) (a : Nat) :
    citem a c np = ⟨.S, c.u + a⟩ := by
  obtain ⟨u, p⟩ := c; simp only at h; subst h; simp [citem, hT]

theorem citem_P {c : CU} (h : c.p = [.P]) {np : List Lt} (hT : isT np = false) (a : Nat) :
    citem a c np = ⟨.S, c.u + a + 1⟩ := by
  obtain ⟨u, p⟩ := c; simp only at h; subst h; simp [citem, hT]

theorem citem_of_RT {c : CU} {w : Nat} (h : c.p = [.R, .T w]) (a : Nat) (np : List Lt) :
    citem a c np = citem a ⟨c.u, []⟩ np := by
  obtain ⟨u, p⟩ := c; simp only at h; subst h; rfl

theorem notT_of {np : List Lt} (h : ∀ w, np = [.T w] → False) : isT np = false := by
  match np with
  | [.T w] => exact (h w rfl).elim
  | [] | [.P] | [.R] | .P :: _ :: _ | .R :: _ :: _ | .T _ :: _ :: _ => rfl

theorem cgo_ok : ∀ {cs : List CU} {us : List Nat} {e : List Lt} {s' : CS}, cgo us cs e = some s' →
    go us (encs 0 cs e) = some (cenc s')
  | c :: r, us, e, s', h => by
    simp only [cgo] at h
    split at h
    · rename_i w hw
      by_cases hp : c.p = []
      · simp only [hp, ite_true] at h
        have := tstop_ok h hw
        simp only [encs, hp, pre, off, List.nil_append, citem_of_nil hp]
        exact this
      · simp [hp] at h
    · rename_i hnot
      have hT := notT_of hnot
      split at h
      · rename_i hp
        have := cgo_ok h
        simp only [encs, hp, pre, off, List.nil_append, citem_of_nil hp, citem_nil hT, Nat.add_zero, go]
        exact this
      · rename_i hp
        by_cases hc : c.u ≠ 0 ∧ firstPlain r e = true
        · simp only [hc, ne_eq, not_false_eq_true, and_self, ite_true] at h
          obtain ⟨m, v, rest, h2, h0, hv⟩ := encs_shift hc.2
          have := sstop_ok h (notT_first hc.2)
          rw [h0] at this
          simp only [encs, hp, pre, off, List.nil_append, citem_R hp hT, h2, Nat.add_zero, go,
            show ¬ v < 2 by omega, hc.1, ite_false]
          exact this
        · simp only [hc, ite_false] at h; cases h
      · rename_i hp
        by_cases hc : r = [] ∧ e = []
        · simp only [hc, and_self, ite_true] at h
          obtain ⟨rfl, rfl⟩ := hc
          have := sstop_ok h rfl
          simp only [encs, hp, pre, off, List.nil_append, npof] at this ⊢
          rw [citem_P hp (np := []) rfl]
          simpa [go] using this
        · simp only [hc, ite_false] at h; cases h
      · rename_i w hp
        have := s0stop_ok h rfl
        simp only [encs, hp, pre, off, List.nil_append, List.cons_append, npof, citem_of_RT hp,
          citem_Tw] at this ⊢
        simpa [go] using this
      · cases h
  | [], us, e, s', h => by
    simp only [cgo] at h
    split at h
    · exact estop_ok h
    · rename_i w
      have := s0stop_ok h rfl
      simp only [encs, pre, List.cons_append, List.nil_append] at this ⊢
      simpa [go] using this
    · cases h

/-- **One step of the chain is one sweep of the proved rule.** -/
theorem cstep_ok {s s' : CS} (h : cstep s = some s') : sweep (cenc s) = some (cenc s') := by
  obtain ⟨⟨m, l⟩, cs, e⟩ := s
  simp only [cstep] at h
  cases m with
  | I => simpa [sweep, cenc, go] using cgo_ok h
  | S =>
    by_cases hc : l ≠ 0 ∧ cs ≠ [] ∧ firstPlain cs e = true
    · simp only [hc, ne_eq, not_false_eq_true, and_self, ite_true] at h
      obtain ⟨m, v, rest, h2, h0, hv⟩ := encs_shift hc.2.2
      have hN := notT_first hc.2.2
      simp only [sweep, cenc, ite_true, h2, go, show ¬ v < 2 by omega, hc.1, ite_false, back]
      simp only [leftS] at h
      split at h
      · cases h
      · rename_i hk; rw [hk]; cases h
        cases cs with
        | nil => exact absurd rfl hc.2.1
        | cons d r =>
          simp only [encs] at h0
          simp only [encs, pre, off, List.nil_append, citem_nil hN]
          simp only [reduceCtorEq, ite_false]
          rw [← h0]; rfl
      · rename_i k hk; rw [hk]; cases h
        simp only [reduceCtorEq, ite_false, ← h0]
    · simp only [hc, ite_false] at h; cases h
  | T => cases h
  | E => cases h

/-! ## The run follows the chain -/

/-- `k` steps of the chain. -/
def citer : Nat → CS → Option CS
  | 0, s => some s
  | k + 1, s => (cstep s).bind (citer k)

theorem citer_ok : ∀ {k : Nat} {s s' : CS}, citer k s = some s' → iter k (cenc s) = some (cenc s')
  | 0, s, s', h => by cases h; rfl
  | k + 1, s, s', h => by
    simp only [citer] at h
    cases hs : cstep s with
    | none => simp [hs] at h
    | some t =>
      simp only [hs, Option.bind_some] at h
      simp [iter, cstep_ok hs, citer_ok h]

theorem iter_add : ∀ (a b : Nat) (x : List Item), iter (a + b) x = (iter a x).bind (iter b)
  | 0, b, x => by simp [iter]
  | a + 1, b, x => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [iter]
    cases sweep x with
    | none => rfl
    | some y => simp [iter_add a b y]

theorem iter_isSome_le : ∀ {a b : Nat} {x : List Item}, a ≤ b → (iter b x).isSome → (iter a x).isSome := by
  intro a b x hab h
  rw [show b = a + (b - a) by omega, iter_add] at h
  cases e : iter a x with
  | none => simp [e] at h
  | some _ => rfl

/-- The chain state 18 sweeps after `start`: only boundaries, nothing in transit. -/
def chainStart : CS :=
  ⟨⟨.I, 5⟩, [21, 12, 12, 11, 21, 12, 6, 6, 14, 3, 12, 3, 27].map fun u => ⟨u, []⟩, []⟩

theorem iter_start : iter 18 start = some (cenc chainStart) := by decide +kernel

/-- **A halt needs a missing case of the chain**: if the machine halts from blank tape, then the chain, run from
`chainStart`, comes to a state for which it has no rule. -/
theorem halt_needs_chain_case (h : HaltsFromBlank) : ∃ k, citer k chainStart = none := by
  refine Classical.byContradiction fun hn => not_halts_of_iter (fun k => ?_) h
  have hc : ∀ j, ∃ s, citer j chainStart = some s := by
    intro j
    cases e : citer j chainStart with
    | none => exact absurd ⟨j, e⟩ hn
    | some s => exact ⟨s, rfl⟩
  by_cases hk : k ≤ 18
  · have := iter_isSome_le (x := start) hk (by rw [iter_start]; rfl)
    exact Option.isSome_iff_exists.mp this
  · obtain ⟨s, hs⟩ := hc (k - 18)
    refine ⟨cenc s, ?_⟩
    rw [show k = 18 + (k - 18) by omega, iter_add, iter_start]
    simpa using citer_ok hs

end H72026.Sweep

#print axioms H72026.Sweep.halt_needs_chain_case
