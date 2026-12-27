import Machine
import Rules
import Wave
import Steps
import Digits
import Std.Data.HashMap

/-!
# 1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD: the memoized wave run (like `py/fast.py`)

Waves alternate: the first wave of a cycle arrives at the first digit with carry 4 (phase `false`, plus the 60
steps of the cycle start), the second with carry 0 (phase `true`).  `wrun n ph D acc` runs `n` waves on the digit
list `D` (`fw`), adding their step bounds to `acc`.

A wave on the lowest digits `L` only (`wv`) either stops inside them, passing an amount `o` on to the next digit
(`o = 0` unless it stopped on the last digit of `L`), or passes them with carry `o`.  `W ph L n L' s ph' c` says
that `n` waves from `L` all stop inside `L`, give `L'`, pass `s` in total to the next digit and cost `c`; `PR` adds
one final wave that passes `L`.  `PR_full` turns such a record into `n` waves of the whole list, whatever the
digits above `L` are.

`exM` computes these records like Hashlife: the record of `low ++ [d]` is made of records of `low`, and records are
kept in a hash map (`Memo`), which `exM_ok` proves holds only true records.  `evM` jumps from one wave that passes
all digits to the next.  `no_halt_of_evM` turns a finished run into a step bound from blank tape.
-/

namespace H100296

open TM

/-! ## Waves on the whole digit list -/

def car (ph : Bool) : Nat := if ph then 0 else 4
def hc (ph : Bool) : Nat := if ph then 0 else 60

/-- `n` waves from phase `ph`: the digits, the step bound (added to `acc`) and the phase after them. -/
def wrun : Nat → Bool → List Nat → Nat → Option (List Nat × Nat × Bool)
  | 0, ph, D, acc => some (D, acc, ph)
  | n + 1, ph, D, acc =>
    match fw (car ph) D with
    | none => none
    | some (D', k) => wrun n (!ph) D' (acc + hc ph + k)

theorem wrun_add (n : Nat) : ∀ (m : Nat) (ph : Bool) (D : List Nat) (acc : Nat),
    wrun (n + m) ph D acc = (wrun n ph D acc).bind (fun r => wrun m r.2.2 r.1 r.2.1) := by
  induction n with
  | zero => intro m ph D acc; simp [wrun]
  | succ n ih =>
    intro m ph D acc
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [wrun]
    cases fw (car ph) D with
    | none => rfl
    | some p => exact ih m (!ph) p.1 _

/-- Every second wave ends a cycle: `nextC`. -/
theorem wrun_ge (N : Nat) : ∀ (D D' : List Nat) (acc acc' : Nat), Inv D →
    wrun N false D acc = some (D', acc', false) → acc ≤ acc' ∧ RGe (S0 D) (S0 D') (acc' - acc) ∧ Inv D' := by
  induction N using Nat.strongRecOn with
  | _ N ih =>
  intro D D' acc acc' hi h
  match N, ih, h with
  | 0, _, h =>
    simp only [wrun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, _⟩ := h
    exact ⟨Nat.le_refl _, ⟨0, by omega, rfl⟩, hi⟩
  | 1, _, h =>
    revert h; simp only [wrun]
    cases fw (car false) D <;> simp [wrun]
  | N + 2, ih, h =>
    simp only [wrun, car, hc] at h
    cases e1 : fw 4 D with
    | none => simp [e1] at h
    | some p =>
      obtain ⟨D1, k1⟩ := p
      simp only [e1, Bool.not_false, ite_true, ite_false, Bool.false_eq_true] at h
      cases e2 : fw 0 D1 with
      | none => simp [e2] at h
      | some q =>
        obtain ⟨D2, k2⟩ := q
        simp only [e2, Bool.not_true] at h
        have hn : nextC D = some (D2, 60 + k1 + k2) := by
          rw [nextC_eq D hi, e1]; simp [e2]
        obtain ⟨r1, i1⟩ := nextC_ge D D2 _ hi hn
        obtain ⟨hle, r2, i2⟩ := ih N (by omega) D2 D' _ acc' i1 h
        refine ⟨by omega, ?_, i2⟩
        exact (r1.trans r2).mono (by omega)

/-! ## Waves on the lowest digits -/

/-- A wave arriving with carry `c` at the lowest digits `L`: new digits, amount passed on, whether it passed, cost. -/
def wv : Nat → List Nat → List Nat × Nat × Bool × Nat
  | c, [] => ([], c, true, 0)
  | c, d :: L =>
    if (d + c) % 2 = 1 then
      match L with
      | [] => ([(d + c) / 2 + 4], (d + c) / 2 + 1, false, zc (d + c - 2))
      | e :: L => (((d + c) / 2 + 4) :: (e + (d + c) / 2 + 1) :: L, 0, false, zc (d + c - 2))
    else
      let r := wv ((d + c) / 2 - 1) L
      (((d + c) / 2 + 1) :: r.1, r.2.1, r.2.2.1, zc (d + c - 2) + r.2.2.2)

/-- The amount `o` added to the next digit (a new digit if there is none). -/
def addH (o : Nat) : List Nat → List Nat
  | [] => if o = 0 then [] else [o]
  | d :: T => (d + o) :: T

theorem addH_zero (T : List Nat) : addH 0 T = T := by
  cases T <;> simp [addH]

theorem addH_addH (o s : Nat) (T : List Nat) : addH s (addH o T) = addH (o + s) T := by
  cases T with
  | nil =>
    by_cases ho : o = 0
    · subst ho; simp [addH]
    · simp only [addH, ho, ite_false]; simp only [show ¬ (o + s = 0) by omega, ite_false]
  | cons d T => simp only [addH]; rw [Nat.add_assoc]

theorem fw_addH (o s : Nat) (T : List Nat) : fw o (addH s T) = fw (s + o) T := by
  cases T with
  | nil =>
    by_cases hs : s = 0
    · subst hs; simp [addH, fw]
    · simp only [addH, hs, ite_false, fw, fullW]
  | cons d T => simp only [addH, fw]; rw [Nat.add_assoc]

theorem endW_even (a : Nat) (h : a % 2 = 0) :
    endW a = (endW (a / 2 - 1)).map (fun p => ((a / 2 + 1) :: p.1, zc (a - 2) + p.2)) := by
  by_cases h2 : a ≤ 2
  · have e0 : endW (a / 2 - 1) = none := by
      rw [show a / 2 - 1 = 0 by omega]; unfold endW; decide
    rw [e0]; unfold endW; simp [show ¬ (a % 2 = 1) by omega, h2]
  · rw [endW]; simp only [show ¬ (a % 2 = 1) by omega, h2, ite_false]

theorem fullW_even (a : Nat) (h : a % 2 = 0) (X : List Nat) :
    fullW a X = (fw (a / 2 - 1) X).map (fun p => ((a / 2 + 1) :: p.1, zc (a - 2) + p.2)) := by
  cases X with
  | nil => simp only [fullW, fw]; exact endW_even a h
  | cons r ds => simp only [fullW, fw, show ¬ (a % 2 = 1) by omega, ite_false]

/-- A wave on the whole list, split at the lowest digits `L`. -/
theorem fw_split (L : List Nat) : ∀ (c : Nat) (T : List Nat),
    ((wv c L).2.2.1 = true → fw c (L ++ T) = (fw (wv c L).2.1 T).map
      (fun q => ((wv c L).1 ++ q.1, (wv c L).2.2.2 + q.2))) ∧
    ((wv c L).2.2.1 = false → fw c (L ++ T) = some ((wv c L).1 ++ addH (wv c L).2.1 T, (wv c L).2.2.2)) := by
  induction L with
  | nil =>
    intro c T
    simp only [wv, List.nil_append, Nat.zero_add]
    refine ⟨fun _ => ?_, (fun h => by cases h)⟩
    cases fw c T <;> rfl
  | cons d L ih =>
    intro c T
    by_cases h1 : (d + c) % 2 = 1
    · cases L with
      | nil =>
        simp only [wv, h1, ite_true]
        refine ⟨(fun h => by cases h), fun _ => ?_⟩
        cases T with
        | nil =>
          simp only [List.cons_append, List.nil_append, fw, fullW, addH, List.singleton_append]
          unfold endW; simp only [h1, ite_true, show ¬ ((d + c) / 2 + 1 = 0) by omega, ite_false]
        | cons e T =>
          simp only [List.cons_append, List.nil_append, fw, fullW, addH, h1, ite_true, List.singleton_append]
          rw [show e + ((d + c) / 2 + 1) = e + (d + c) / 2 + 1 by omega]
      | cons e L =>
        simp only [wv, h1, ite_true]
        refine ⟨(fun h => by cases h), fun _ => ?_⟩
        simp only [List.cons_append, fw, fullW, h1, ite_true, addH_zero]
    · have hw : wv c (d :: L) = (((d + c) / 2 + 1) :: (wv ((d + c) / 2 - 1) L).1, (wv ((d + c) / 2 - 1) L).2.1,
          (wv ((d + c) / 2 - 1) L).2.2.1, zc (d + c - 2) + (wv ((d + c) / 2 - 1) L).2.2.2) := by
        simp only [wv, h1, ite_false]
      rw [hw]
      have hf : fw c (d :: L ++ T) = (fw ((d + c) / 2 - 1) (L ++ T)).map
          (fun p => (((d + c) / 2 + 1) :: p.1, zc (d + c - 2) + p.2)) := by
        simp only [List.cons_append, fw]; exact fullW_even (d + c) (by omega) (L ++ T)
      obtain ⟨ihp, ihs⟩ := ih ((d + c) / 2 - 1) T
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [hf, ihp h]
        cases fw (wv ((d + c) / 2 - 1) L).2.1 T with
        | none => rfl
        | some q => simp only [Option.map_some, List.cons_append, Nat.add_assoc]
      · rw [hf, ihs h]
        simp only [Option.map_some, List.cons_append]

/-- `n` waves that all stop inside `L`. -/
inductive W : Bool → List Nat → Nat → List Nat → Nat → Bool → Nat → Prop
  | nil (ph : Bool) (L : List Nat) : W ph L 0 L 0 ph 0
  | cons {ph : Bool} {L L1 : List Nat} {o k n : Nat} {L' : List Nat} {s : Nat} {ph' : Bool} {c : Nat} :
      wv (car ph) L = (L1, o, false, k) → W (!ph) L1 n L' s ph' c →
      W ph L (n + 1) L' (o + s) ph' (hc ph + k + c)

theorem W_full {ph : Bool} {L : List Nat} {n : Nat} {L' : List Nat} {s : Nat} {ph' : Bool} {c : Nat}
    (h : W ph L n L' s ph' c) : ∀ (T : List Nat) (acc : Nat), wrun n ph (L ++ T) acc = some (L' ++ addH s T, acc + c, ph') := by
  induction h with
  | nil ph L => intro T acc; simp [wrun, addH_zero]
  | @cons ph L L1 o k n L' s ph' c hw _ ih =>
    intro T acc
    have hs := (fw_split L (car ph) T).2 (by rw [hw])
    rw [hw] at hs
    simp only [wrun, hs]
    rw [ih (addH o T), addH_addH]
    simp only [Option.some.injEq, Prod.mk.injEq, and_true, true_and]
    omega

abbrev Val := Nat × Nat × List Nat × Bool × Nat

/-- A record: `n` waves from `L` (phase `ph`), the last of which passes `L` with everything the next digit gets
added up (`add`); then the digits `L'`, the phase `ph'`, the cost `c`. -/
def PR (ph : Bool) (L : List Nat) (v : Val) : Prop :=
  ∃ n0 L0 s ph0 c0 L' o k, W ph L n0 L0 s ph0 c0 ∧ wv (car ph0) L0 = (L', o, true, k) ∧
    v = (n0 + 1, s + o, L', !ph0, c0 + hc ph0 + k)

theorem PR_full {ph : Bool} {L : List Nat} {n add : Nat} {L' : List Nat} {ph' : Bool} {c : Nat}
    (h : PR ph L (n, add, L', ph', c)) (T : List Nat) (acc : Nat) :
    wrun n ph (L ++ T) acc = (fw add T).map (fun q => (L' ++ q.1, acc + c + q.2, ph')) := by
  obtain ⟨n0, L0, s, ph0, c0, L1, o, k, hW, hw, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
  rw [wrun_add, W_full hW T acc]
  simp only [Option.bind_some, wrun]
  have hs := (fw_split L0 (car ph0) (addH s T)).1 (by rw [hw])
  rw [hw] at hs
  simp only at hs
  rw [hs, fw_addH]
  cases fw (s + o) T with
  | none => rfl
  | some q =>
    simp only [Option.map_some, wrun, Option.some.injEq, Prod.mk.injEq, and_true, true_and]
    omega

/-! ## Records of `low ++ [d]` from records of `low` -/

theorem wv_snoc (L : List Nat) : ∀ (c d : Nat),
    ((wv c L).2.2.1 = false → wv c (L ++ [d]) = ((wv c L).1 ++ [d + (wv c L).2.1], 0, false, (wv c L).2.2.2)) ∧
    ((wv c L).2.2.1 = true → wv c (L ++ [d]) = ((wv c L).1 ++ (wv (wv c L).2.1 [d]).1,
      (wv (wv c L).2.1 [d]).2.1, (wv (wv c L).2.1 [d]).2.2.1, (wv c L).2.2.2 + (wv (wv c L).2.1 [d]).2.2.2)) := by
  induction L with
  | nil => intro c d; simp only [wv, List.nil_append]; refine ⟨(fun h => by cases h), fun _ => ?_⟩; by_cases h : (d + c) % 2 = 1 <;> simp [h]
  | cons x L ih =>
    intro c d
    by_cases h1 : (x + c) % 2 = 1
    · cases L with
      | nil => simp [wv, h1]; omega
      | cons e L => simp [wv, h1]
    · obtain ⟨ihs, ihp⟩ := ih ((x + c) / 2 - 1) d
      simp only [wv, h1, ite_false, List.cons_append] at ihs ihp ⊢
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [ihs h]
      · rw [ihp h]; simp only [Nat.add_assoc]

theorem W_congr {ph : Bool} {L : List Nat} {n : Nat} {L' : List Nat} {s : Nat} {ph' : Bool} {c : Nat}
    (h : W ph L n L' s ph' c) {n2 s2 c2 : Nat} (hn : n = n2) (hs : s = s2) (hc : c = c2) : W ph L n2 L' s2 ph' c2 := by
  subst hn hs hc; exact h

theorem W_ext {ph : Bool} {L : List Nat} {n : Nat} {L' : List Nat} {s : Nat} {ph' : Bool} {c : Nat}
    (h : W ph L n L' s ph' c) : ∀ d, W ph (L ++ [d]) n (L' ++ [d + s]) 0 ph' c := by
  induction h with
  | nil ph L => intro d; exact W.nil ph (L ++ [d])
  | @cons ph L L1 o k n L' s ph' c hw _ ih =>
    intro d
    have e := (wv_snoc L (car ph) d).1 (by rw [hw])
    rw [hw] at e
    have := W.cons e (ih (d + o))
    rw [Nat.add_assoc, Nat.zero_add] at this
    exact this

theorem W_trans {ph : Bool} {L : List Nat} {n : Nat} {L1 : List Nat} {s : Nat} {ph1 : Bool} {c : Nat}
    (h : W ph L n L1 s ph1 c) : ∀ {m L2 s' ph2 c'}, W ph1 L1 m L2 s' ph2 c' →
      W ph L (n + m) L2 (s + s') ph2 (c + c') := by
  induction h with
  | nil ph L => intro m L2 s' ph2 c' h2; simpa using h2
  | @cons ph L L1 o k n L' s ph' c hw _ ih =>
    intro m L2 s' ph2 c' h2
    have := W.cons hw (ih h2)
    rw [show n + 1 + m = n + m + 1 by omega, Nat.add_assoc o, Nat.add_assoc (hc ph + k)]
    exact this

/-! ## The memo -/

abbrev Memo := Std.HashMap (List Nat × Bool) Val

def MemoOK (m : Memo) : Prop := ∀ (L : List Nat) (ph : Bool) (v : Val), m[(L, ph)]? = some v → PR ph L v

theorem memoOK_empty : MemoOK ∅ := by
  intro L ph v h; simp at h

theorem memoOK_insert {m : Memo} (hm : MemoOK m) {L : List Nat} {ph : Bool} {v : Val} (h : PR ph L v) :
    MemoOK (m.insert (L, ph) v) := by
  intro L' ph' v' h'
  rw [Std.HashMap.getElem?_insert] at h'
  by_cases e : (L, ph) == (L', ph')
  · simp only [e, ite_true, Option.some.injEq] at h'
    have := beq_iff_eq.mp e
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    subst h'; exact h
  · simp only [e, Bool.false_eq_true, ite_false] at h'
    exact hm L' ph' v' h'

/-- The lowest digit and the rest: `L = low ++ [d]`. -/
def unsnoc : List Nat → Option (List Nat × Nat)
  | [] => none
  | [d] => some ([], d)
  | x :: y :: xs => (unsnoc (y :: xs)).map (fun p => (x :: p.1, p.2))

theorem unsnoc_none : ∀ {L : List Nat}, unsnoc L = none → L = []
  | [], _ => rfl
  | [_], h => by simp [unsnoc] at h
  | _ :: y :: xs, h => by
    simp only [unsnoc, Option.map_eq_none_iff] at h
    exact absurd (unsnoc_none h) (by simp)

theorem unsnoc_some : ∀ {L low : List Nat} {d : Nat}, unsnoc L = some (low, d) → L = low ++ [d]
  | [], _, _, h => by simp [unsnoc] at h
  | [x], low, d, h => by
    simp only [unsnoc, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | x :: y :: xs, low, d, h => by
    simp only [unsnoc] at h
    cases e : unsnoc (y :: xs) with
    | none => rw [e] at h; cases h
    | some p =>
      rw [e] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [unsnoc_some e]; rfl

/-- The memo is cleared when it holds `cap` records. -/
def capM (cap : Nat) (m : Memo) : Memo := if m.size < cap then m else ∅

theorem memoOK_capM {cap : Nat} {m : Memo} (h : MemoOK m) : MemoOK (capM cap m) := by
  unfold capM; split
  · exact h
  · exact memoOK_empty

mutual
/-- The record of the lowest digits `L` from phase `ph`. -/
def exM (cap : Nat) : Nat → List Nat → Bool → Memo → Option Val × Memo
  | 0, _, _, m => (none, m)
  | fuel + 1, L, ph, m =>
    match unsnoc L with
    | none => (some (1, car ph, [], !ph, hc ph), m)
    | some (low, d) =>
      match m[(L, ph)]? with
      | some v => (some v, m)
      | none =>
        match loopM cap fuel low d ph 0 0 0 m with
        | (none, m') => (none, m')
        | (some v, m') => (some v, (capM cap m').insert (L, ph) v)

/-- Waves on `low ++ [d]` until one passes `d`, with `n` waves, `add` passed on and cost `cost` so far. -/
def loopM (cap : Nat) : Nat → List Nat → Nat → Bool → Nat → Nat → Nat → Memo → Option Val × Memo
  | 0, _, _, _, _, _, _, m => (none, m)
  | fuel + 1, low, d, ph, n, add, cost, m =>
    match exM cap fuel low ph m with
    | (none, m') => (none, m')
    | (some (n1, c1, low1, ph1, k1), m') =>
      if (d + c1) % 2 = 0 then
        (some (n + n1, add + ((d + c1) / 2 - 1), low1 ++ [(d + c1) / 2 + 1], ph1, cost + k1 + zc (d + c1 - 2)), m')
      else
        loopM cap fuel low1 ((d + c1) / 2 + 4) ph1 (n + n1) (add + ((d + c1) / 2 + 1)) (cost + k1 + zc (d + c1 - 2)) m'
end

theorem memo_ok (cap fuel : Nat) :
    (∀ (L : List Nat) (ph : Bool) (m : Memo), MemoOK m →
      (∀ v, (exM cap fuel L ph m).1 = some v → PR ph L v) ∧ MemoOK (exM cap fuel L ph m).2) ∧
    (∀ (low : List Nat) (d : Nat) (ph : Bool) (n add cost : Nat) (m : Memo) (ph0 : Bool) (L0 : List Nat),
      MemoOK m → W ph0 L0 n (low ++ [d]) add ph cost →
      (∀ v, (loopM cap fuel low d ph n add cost m).1 = some v → PR ph0 L0 v) ∧
        MemoOK (loopM cap fuel low d ph n add cost m).2) := by
  induction fuel with
  | zero =>
    refine ⟨fun L ph m hm => ?_, fun low d ph n add cost m ph0 L0 hm _ => ?_⟩
    · simp only [exM]; exact ⟨(fun v h => by cases h), hm⟩
    · simp only [loopM]; exact ⟨(fun v h => by cases h), hm⟩
  | succ fuel ih =>
    obtain ⟨ihE, ihL⟩ := ih
    refine ⟨fun L ph m hm => ?_, fun low d ph n add cost m ph0 L0 hm hW => ?_⟩
    · simp only [exM]
      cases hu : unsnoc L with
      | none =>
        have hL := unsnoc_none hu
        subst hL
        refine ⟨fun v h => ?_, hm⟩
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨0, [], 0, ph, 0, [], car ph, 0, W.nil ph [], by simp [wv], ?_⟩
        simp
      | some p =>
        obtain ⟨low, d⟩ := p
        have hL := unsnoc_some hu
        simp only
        cases hg : m[(L, ph)]? with
        | some v =>
          refine ⟨fun v' h => ?_, hm⟩
          simp only [Option.some.injEq] at h; subst h
          exact hm L ph v hg
        | none =>
          simp only
          have hW0 : W ph L 0 (low ++ [d]) 0 ph 0 := by rw [← hL]; exact W.nil ph L
          obtain ⟨r1, r2⟩ := ihL low d ph 0 0 0 m ph L hm hW0
          cases hl : loopM cap fuel low d ph 0 0 0 m with
          | mk r m' =>
            rw [hl] at r1 r2
            cases r with
            | none => exact ⟨(fun v h => by cases h), r2⟩
            | some v =>
              have hv := r1 v rfl
              exact ⟨fun v' h => by simp only [Option.some.injEq] at h; subst h; exact hv,
                memoOK_insert (memoOK_capM r2) hv⟩
    · simp only [loopM]
      obtain ⟨e1, e2⟩ := ihE low ph m hm
      cases he : exM cap fuel low ph m with
      | mk r m' =>
        rw [he] at e1 e2
        cases r with
        | none => exact ⟨(fun v h => by cases h), e2⟩
        | some v =>
          obtain ⟨n1, c1, low1, ph1, k1⟩ := v
          have hp := e1 _ rfl
          obtain ⟨m0, L1, s, phx, c0, L', o, kk, hW1, hw1, hv⟩ := hp
          simp only [Prod.mk.injEq] at hv
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hv
          -- the waves of `low` on `low ++ [d]`
          have hX := W_trans hW (W_ext hW1 d)
          have hp2 := (wv_snoc L1 (car phx) (d + s)).2 (by rw [hw1])
          rw [hw1] at hp2
          simp only at hp2
          by_cases h1 : (d + (s + o)) % 2 = 0
          · simp only [h1, ite_true]
            refine ⟨fun v h => ?_, e2⟩
            simp only [Option.some.injEq] at h
            subst h
            have hwd : wv o [d + s] = ([(d + s + o) / 2 + 1], (d + s + o) / 2 - 1, true, zc (d + s + o - 2) + 0) := by
              simp only [wv, show ¬ ((d + s + o) % 2 = 1) by omega, ite_false]
            rw [hwd] at hp2
            simp only at hp2
            rw [show d + s + o = d + (s + o) by omega] at hp2
            refine ⟨n + m0, L1 ++ [d + s], add + 0, phx, cost + c0, _, _, _, hX, hp2, ?_⟩
            simp only [Prod.mk.injEq]
            exact ⟨by omega, by omega, trivial, trivial, by omega⟩
          · simp only [h1, ite_false]
            have hwd : wv o [d + s] = ([(d + s + o) / 2 + 4], (d + s + o) / 2 + 1, false, zc (d + s + o - 2)) := by
              simp only [wv, show (d + s + o) % 2 = 1 by omega, ite_true]
            rw [hwd] at hp2
            simp only at hp2
            have hY := W_trans hX (W.cons hp2 (W.nil (!phx) _))
            rw [show d + s + o = d + (s + o) by omega] at hY
            refine ihL low1 _ (!phx) _ _ _ m' ph0 L0 e2 ?_
            exact W_congr hY (by omega) (by omega) (by omega)

/-! ## From one wave that passes all digits to the next -/

/-- `E` waves that pass all digits, from `D` in phase `ph`: digits, phase, steps (added to `acc`), waves
(added to `w`). -/
def evM (cap fuel : Nat) : Nat → List Nat → Bool → Nat → Nat → Memo → Option (List Nat × Bool × Nat × Nat)
  | 0, D, ph, acc, w, _ => some (D, ph, acc, w)
  | e + 1, D, ph, acc, w, m =>
    match exM cap fuel D ph m with
    | (none, _) => none
    | (some (n, add, L', ph', k), m') =>
      match endW add with
      | none => none
      | some (E, ke) => evM cap fuel e (L' ++ E) ph' (acc + k + ke) (w + n) m'

theorem evM_ok (cap fuel E : Nat) : ∀ (D : List Nat) (ph : Bool) (acc w : Nat) (m : Memo) (D' : List Nat)
    (ph' : Bool) (acc' w' : Nat), MemoOK m → evM cap fuel E D ph acc w m = some (D', ph', acc', w') →
    wrun (w' - w) ph D acc = some (D', acc', ph') ∧ w ≤ w' := by
  induction E with
  | zero =>
    intro D ph acc w m D' ph' acc' w' _ h
    simp only [evM, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp [wrun]
  | succ E ih =>
    intro D ph acc w m D' ph' acc' w' hm h
    simp only [evM] at h
    obtain ⟨e1, e2⟩ := (memo_ok cap fuel).1 D ph m hm
    cases he : exM cap fuel D ph m with
    | mk r m' =>
      rw [he] at h e1 e2
      cases r with
      | none => cases h
      | some v =>
        obtain ⟨n, add, L', ph1, k⟩ := v
        simp only at h
        cases hE : endW add with
        | none => rw [hE] at h; cases h
        | some q =>
          obtain ⟨Eq, ke⟩ := q
          rw [hE] at h
          simp only at h
          obtain ⟨hr, hle⟩ := ih _ _ _ _ m' D' ph' acc' w' e2 h
          have hp := PR_full (e1 _ rfl) [] acc
          rw [List.append_nil] at hp
          simp only [fw, hE, Option.map_some] at hp
          refine ⟨?_, by omega⟩
          rw [show w' - w = n + (w' - (w + n)) by omega, wrun_add, hp]
          simp only [Option.bind_some]
          exact hr

/-- A finished event run from the cycle start at step 544, ending on a cycle start: no halt in `544 + acc` steps. -/
theorem steps_ne_of_evM (cap fuel E : Nat) (D : List Nat) (acc w : Nat)
    (h : evM cap fuel E [4, 6, 8, 5] false 0 0 ∅ = some (D, false, acc, w)) : steps (544 + acc) init ≠ none := by
  obtain ⟨hr, _⟩ := evM_ok cap fuel E _ _ _ _ _ _ _ _ _ memoOK_empty h
  obtain ⟨_, ⟨m, hm, hs⟩, _⟩ := wrun_ge _ _ _ _ _ ⟨by simp, by simp only [Good]; omega⟩ hr
  have hs' := steps_seq H100296.trans start' hs
  obtain ⟨d, rfl⟩ : ∃ d, m = acc + d := ⟨m - acc, by omega⟩
  rw [← Nat.add_assoc] at hs'
  obtain ⟨c', hc'⟩ := TM.steps_le H100296.trans hs'
  intro h0
  have : steps (544 + acc) init = some c' := hc'
  rw [h0] at this; cases this

/-- The same when the run ends between the two waves of a cycle: one more wave (carry 0) ends the cycle. -/
theorem steps_ne_of_evM' (cap fuel E : Nat) (D : List Nat) (acc w : Nat) (D2 : List Nat) (k : Nat)
    (h : evM cap fuel E [4, 6, 8, 5] false 0 0 ∅ = some (D, true, acc, w)) (h2 : fw 0 D = some (D2, k)) :
    steps (544 + (acc + k)) init ≠ none := by
  obtain ⟨hr, _⟩ := evM_ok cap fuel E _ _ _ _ _ _ _ _ _ memoOK_empty h
  have hr2 : wrun (w - 0 + 1) false [4, 6, 8, 5] 0 = some (D2, acc + k, false) := by
    rw [wrun_add, hr]; simp [wrun, car, hc, h2]
  obtain ⟨_, ⟨m, hm, hs⟩, _⟩ := wrun_ge _ _ _ _ _ ⟨by simp, by simp only [Good]; omega⟩ hr2
  have hs' := steps_seq H100296.trans start' hs
  obtain ⟨d, rfl⟩ : ∃ d, m = acc + k + d := ⟨m - (acc + k), by omega⟩
  rw [← Nat.add_assoc] at hs'
  obtain ⟨c', hc'⟩ := TM.steps_le H100296.trans hs'
  intro h0
  have : steps (544 + (acc + k)) init = some c' := hc'
  rw [h0] at this; cases this

end H100296
