import Mathlib

/-!
# Section 6: the walk with uncomputation decides ORD, for every line

The definitions repeat `../../lean/Ord.lean` (where the claim is checked by the kernel for every line on at most five
vertices).  `walk_correct`: for **every** line `π` (a list of distinct vertices) and all vertices `a`, `b` on it, the
token ends at `(0, 0, 1)` if `a` strictly precedes `b` and at `(0, 0, 0)` otherwise.

The token walks forward from `a` (toggling the flag on arriving at `b`), turns at the tail, and walks back without
toggling; the uncomputation retraces these moves, so the vertex and direction return to `(a, 0)`, and the final vertex
swap sends `a` to `0`.
-/

namespace Collatz.Ord

/-- Token position `(v, d, f)`. -/
structure Tok where
  v : Nat
  d : Nat
  f : Nat
  deriving DecidableEq, Repr

def succ? : List Nat → Nat → Option Nat
  | x :: y :: r, v => if x = v then some y else succ? (y :: r) v
  | _, _ => none

def pred? : List Nat → Nat → Option Nat
  | x :: y :: r, v => if y = v then some x else pred? (y :: r) v
  | _, _ => none

def swapV (a v : Nat) : Nat := if v = 0 then a else if v = a then 0 else v

def edges (π : List Nat) (t : Tok) : Tok :=
  if t.d = 0 then
    match succ? π t.v with
    | some w => ⟨w, 1, t.f⟩
    | none => t
  else
    match pred? π t.v with
    | some u => ⟨u, 0, t.f⟩
    | none => t

def flip (t : Tok) : Tok := ⟨t.v, 1 - t.d, t.f⟩

def toggle (b : Nat) (t : Tok) : Tok := if t.v = b ∧ t.d = 0 then ⟨t.v, t.d, 1 - t.f⟩ else t

def rounds (π : List Nat) (b : Nat) : Nat → Tok → Tok
  | 0, t => t
  | k + 1, t => rounds π b k (toggle b (flip (edges π t)))

def undo (π : List Nat) : Nat → Tok → Tok
  | 0, t => t
  | k + 1, t => undo π k (edges π (flip t))

def walk (π : List Nat) (a b : Nat) : Tok :=
  let n := π.length
  let t := rounds π b n ⟨swapV a 0, 0, 0⟩
  let t := undo π n t
  ⟨swapV a t.v, t.d, t.f⟩

def precedes (π : List Nat) (a b : Nat) : Bool := decide (π.idxOf a < π.idxOf b)

/-! ## Neighbours on a line -/

theorem succ_getD : ∀ (π : List Nat), π.Nodup → ∀ i, i + 1 < π.length → succ? π (π.getD i 0) = some (π.getD (i + 1) 0)
  | [], _, i, h => by simp at h
  | [x], _, i, h => by simp at h
  | x :: y :: r, hn, i, h => by
    rcases i with _ | i
    · simp [succ?]
    · have hx : x ∉ y :: r := (List.nodup_cons.mp hn).1
      have hi : i < (y :: r).length := by simp at h ⊢; omega
      have hne : x ≠ (y :: r).getD i 0 := by
        intro he; apply hx; rw [he, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      simp only [succ?, List.getD_cons_succ, if_neg hne]
      exact succ_getD (y :: r) (List.nodup_cons.mp hn).2 i (by simp at h ⊢; omega)

theorem succ_last : ∀ (π : List Nat), π.Nodup → 0 < π.length → succ? π (π.getD (π.length - 1) 0) = none
  | [], _, h => by simp at h
  | [x], _, _ => by simp [succ?]
  | x :: y :: r, hn, _ => by
    have hx : x ∉ y :: r := (List.nodup_cons.mp hn).1
    have hl : (x :: y :: r).length - 1 = ((y :: r).length - 1) + 1 := by simp
    have hi : (y :: r).length - 1 < (y :: r).length := by simp
    have hne : x ≠ (y :: r).getD ((y :: r).length - 1) 0 := by
      intro he; apply hx; rw [he, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    rw [hl]
    simp only [succ?, List.getD_cons_succ, if_neg hne]
    exact succ_last (y :: r) (List.nodup_cons.mp hn).2 (by simp)

theorem pred_none_of_not_mem : ∀ (π : List Nat) (v : Nat), v ∉ π → pred? π v = none
  | [], _, _ => rfl
  | [x], _, _ => rfl
  | x :: y :: r, v, h => by
    have hy : y ≠ v := by intro he; apply h; simp [he]
    simp only [pred?, if_neg hy]
    exact pred_none_of_not_mem (y :: r) v (fun hm => h (List.mem_cons_of_mem _ hm))

theorem pred_getD : ∀ (π : List Nat), π.Nodup → ∀ i, i + 1 < π.length → pred? π (π.getD (i + 1) 0) = some (π.getD i 0)
  | [], _, i, h => by simp at h
  | [x], _, i, h => by simp at h
  | x :: y :: r, hn, i, h => by
    rcases i with _ | i
    · simp [pred?]
    · have hyr : (y :: r).Nodup := (List.nodup_cons.mp hn).2
      have hy : y ∉ r := (List.nodup_cons.mp hyr).1
      have hi : i < r.length := by simp at h; omega
      have hne : y ≠ r.getD i 0 := by
        intro he; apply hy; rw [he, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      have e1 : (x :: y :: r).getD (i + 1 + 1) 0 = (y :: r).getD (i + 1) 0 := rfl
      have e2 : (x :: y :: r).getD (i + 1) 0 = (y :: r).getD i 0 := rfl
      rw [e1, e2]
      simp only [pred?, List.getD_cons_succ, if_neg hne]
      have := pred_getD (y :: r) hyr i (by simp at h ⊢; omega)
      simpa using this

theorem pred_first (π : List Nat) (hn : π.Nodup) (h : 0 < π.length) : pred? π (π.getD 0 0) = none := by
  match π, hn, h with
  | [x], _, _ => rfl
  | x :: y :: r, hn, _ =>
    have hxy : y ≠ x := by intro he; exact (List.nodup_cons.mp hn).1 (by simp [he])
    simp only [pred?, List.getD_cons_zero, if_neg hxy]
    exact pred_none_of_not_mem (y :: r) x (List.nodup_cons.mp hn).1

/-! ## The phases of the walk -/

theorem rounds_add (π : List Nat) (b : Nat) : ∀ j k t, rounds π b (j + k) t = rounds π b k (rounds π b j t) := by
  intro j
  induction j with
  | zero => intro k t; simp [rounds]
  | succ j ih => intro k t; rw [show j + 1 + k = (j + k) + 1 by omega]; simp only [rounds]; exact ih k _

theorem undo_add (π : List Nat) : ∀ j k t, undo π (j + k) t = undo π k (undo π j t) := by
  intro j
  induction j with
  | zero => intro k t; simp [undo]
  | succ j ih => intro k t; rw [show j + 1 + k = (j + k) + 1 by omega]; simp only [undo]; exact ih k _

variable (π : List Nat) (hn : π.Nodup) (b : Nat)

include hn in
/-- Forward phase. -/
theorem forward (p q : Nat) (hq : ∀ i, i < π.length → (π.getD i 0 = b ↔ i = q)) :
    ∀ j, p + j < π.length → rounds π b j ⟨π.getD p 0, 0, 0⟩ =
      ⟨π.getD (p + j) 0, 0, if p < q ∧ q ≤ p + j then 1 else 0⟩ := by
  intro j
  induction j with
  | zero => intro _; rw [if_neg (by omega), Nat.add_zero]; rfl
  | succ j ih =>
    intro hj
    rw [rounds_add π b j 1, ih (by omega)]
    simp only [rounds, edges, ite_true, succ_getD π hn (p + j) (by omega), flip, toggle]
    rw [show p + j + 1 = p + (j + 1) by omega]
    have hb := hq (p + (j + 1)) hj
    by_cases hqj : p + (j + 1) = q
    · have : π.getD (p + (j + 1)) 0 = b := hb.mpr hqj
      simp only [this, true_and, show 1 - 1 = 0 from rfl, ite_true, Tok.mk.injEq]
      rw [if_neg (by omega), if_pos (by omega)]
    · have : π.getD (p + (j + 1)) 0 ≠ b := fun h => hqj (hb.mp h)
      simp only [this, false_and, ite_false, Tok.mk.injEq, true_and]
      split_ifs <;> omega

include hn in
theorem backward (f : Nat) : ∀ k i, i + k < π.length → rounds π b k ⟨π.getD (i + k) 0, 1, f⟩ = ⟨π.getD i 0, 1, f⟩ := by
  intro k
  induction k with
  | zero => intro i _; simp [rounds]
  | succ k ih =>
    intro i hik
    simp only [rounds, edges, show (1 : Nat) ≠ 0 by omega, ite_false]
    rw [show i + (k + 1) = (i + k) + 1 by omega, pred_getD π hn (i + k) (by omega)]
    simp only [flip, toggle, show ¬ (1 - 0 = 0) by omega, and_false, ite_false]
    exact ih i (by omega)

include hn in
theorem undo_up (f : Nat) : ∀ k i, i + k < π.length → undo π k ⟨π.getD i 0, 1, f⟩ = ⟨π.getD (i + k) 0, 1, f⟩ := by
  intro k
  induction k with
  | zero => intro i _; simp [undo]
  | succ k ih =>
    intro i hik
    simp only [undo, flip, edges, show 1 - 1 = 0 by rfl, ite_true, succ_getD π hn i (by omega)]
    rw [ih (i + 1) (by omega), show i + 1 + k = i + (k + 1) by omega]

include hn in
theorem undo_down (f : Nat) : ∀ k i, i + k < π.length → undo π k ⟨π.getD (i + k) 0, 0, f⟩ = ⟨π.getD i 0, 0, f⟩ := by
  intro k
  induction k with
  | zero => intro i _; simp [undo]
  | succ k ih =>
    intro i hik
    simp only [undo, flip, edges, show ¬ (1 - 0 = 0) by omega, ite_false]
    rw [show i + (k + 1) = (i + k) + 1 by omega, pred_getD π hn (i + k) (by omega)]
    exact ih i (by omega)

include hn in
/-- **The walk decides ORD**, for every line. -/
theorem walk_correct (a : Nat) (ha : a ∈ π) (hb : b ∈ π) :
    walk π a b = ⟨0, 0, if precedes π a b then 1 else 0⟩ := by
  set n := π.length with hnl
  set p := π.idxOf a
  set q := π.idxOf b
  have hp : p < n := List.idxOf_lt_length_iff.mpr ha
  have hqn : q < n := List.idxOf_lt_length_iff.mpr hb
  have hap : π.getD p 0 = a := by rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_idxOf hp
  have hbq : π.getD q 0 = b := by rw [List.getD_eq_getElem _ _ hqn]; exact List.getElem_idxOf hqn
  have hq : ∀ i, i < n → (π.getD i 0 = b ↔ i = q) := by
    intro i hi
    constructor
    · intro h
      rw [← hbq, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hqn] at h
      exact (hn.getElem_inj_iff).mp h
    · intro h; rw [h, hbq]
  have hstart : (⟨swapV a 0, 0, 0⟩ : Tok) = ⟨π.getD p 0, 0, 0⟩ := by rw [hap]; simp [swapV]
  set F := if p < q then 1 else 0 with hF
  have hsl : succ? π (π.getD (n - 1) 0) = none := succ_last π hn (by omega)
  have hfw : rounds π b (n - 1 - p) ⟨π.getD p 0, 0, 0⟩ = ⟨π.getD (n - 1) 0, 0, F⟩ := by
    rw [forward π hn b p q hq (n - 1 - p) (by omega)]
    have h1 : p + (n - 1 - p) = n - 1 := by omega
    have h2 : (if p < q ∧ q ≤ p + (n - 1 - p) then 1 else 0) = F := by
      simp only [hF]; by_cases h : p < q
      · rw [if_pos ⟨h, by omega⟩, if_pos h]
      · rw [if_neg (fun h' => h h'.1), if_neg h]
    rw [h2, h1]
  have hturn : rounds π b 1 ⟨π.getD (n - 1) 0, 0, F⟩ = ⟨π.getD (n - 1) 0, 1, F⟩ := by
    simp only [rounds, edges, ite_true, hsl, flip, toggle, show ¬ (1 - 0 = 0) by omega, and_false, ite_false]
  have hbk : rounds π b p ⟨π.getD (n - 1) 0, 1, F⟩ = ⟨π.getD (n - 1 - p) 0, 1, F⟩ := by
    have := backward π hn b F p (n - 1 - p) (by omega)
    rwa [show n - 1 - p + p = n - 1 by omega] at this
  have hR : rounds π b n ⟨swapV a 0, 0, 0⟩ = ⟨π.getD (n - 1 - p) 0, 1, F⟩ := by
    have e : n = (n - 1 - p) + 1 + p := by omega
    calc rounds π b n ⟨swapV a 0, 0, 0⟩ = rounds π b ((n - 1 - p) + 1 + p) ⟨π.getD p 0, 0, 0⟩ := by
          rw [hstart, ← e]
      _ = rounds π b p (rounds π b 1 (rounds π b (n - 1 - p) ⟨π.getD p 0, 0, 0⟩)) := by
          rw [rounds_add, rounds_add]
      _ = _ := by rw [hfw, hturn, hbk]
  -- the uncomputation
  have hup : undo π p ⟨π.getD (n - 1 - p) 0, 1, F⟩ = ⟨π.getD (n - 1) 0, 1, F⟩ := by
    have := undo_up π hn F p (n - 1 - p) (by omega)
    rwa [show n - 1 - p + p = n - 1 by omega] at this
  have hturn' : undo π 1 ⟨π.getD (n - 1) 0, 1, F⟩ = ⟨π.getD (n - 1) 0, 0, F⟩ := by
    simp only [undo, flip, edges, show 1 - 1 = 0 by rfl, ite_true, hsl]
  have hdn : undo π (n - 1 - p) ⟨π.getD (n - 1) 0, 0, F⟩ = ⟨a, 0, F⟩ := by
    have := undo_down π hn F (n - 1 - p) p (by omega)
    rwa [show p + (n - 1 - p) = n - 1 by omega, hap] at this
  have hU : undo π n ⟨π.getD (n - 1 - p) 0, 1, F⟩ = ⟨a, 0, F⟩ := by
    have e : n = p + 1 + (n - 1 - p) := by omega
    calc undo π n ⟨π.getD (n - 1 - p) 0, 1, F⟩ = undo π (p + 1 + (n - 1 - p)) ⟨π.getD (n - 1 - p) 0, 1, F⟩ := by
          rw [← e]
      _ = undo π (n - 1 - p) (undo π 1 (undo π p ⟨π.getD (n - 1 - p) 0, 1, F⟩)) := by rw [undo_add, undo_add]
      _ = _ := by rw [hup, hturn', hdn]
  have hFv : F = if precedes π a b then 1 else 0 := by
    have hpre : precedes π a b = decide (p < q) := rfl
    rw [hpre, hF]
    by_cases h : p < q <;> simp [h]
  simp only [walk]
  rw [← hnl, hR, hU, hFv]
  simp [swapV]

end Collatz.Ord
