import Run

/-!
# Abstract values: exact, or at least a bound

The visible run is checked on items whose values are either exact or only known to be at least some bound (a hidden
token visiting the visible part).  `AV.has x v` says that the natural number `x` is described by `v`.  Every abstract
operation returns `none` where the answer would depend on the unknown value; every one is proved sound.
-/

namespace H83065

inductive AV where
  | ex (n : Nat)
  | ge (n : Nat)
  deriving DecidableEq, Repr

namespace AV

def has (x : Nat) : AV → Prop
  | ex n => x = n
  | ge n => n ≤ x

def addc (c : Nat) : AV → AV
  | ex n => ex (n + c)
  | ge n => ge (n + c)

def subc (c : Nat) : AV → AV
  | ex n => ex (n - c)
  | ge n => ge (n - c)

/-- `c ≤ x`, if it is decided. -/
def leC (c : Nat) : AV → Option Bool
  | ex n => some (decide (c ≤ n))
  | ge n => if c ≤ n then some true else none

def mulc (c : Nat) : AV → AV
  | ex n => ex (n * c)
  | ge n => ge (n * c)

def add : AV → AV → AV
  | ex m, ex n => ex (m + n)
  | ex m, ge n => ge (m + n)
  | ge m, ex n => ge (m + n)
  | ge m, ge n => ge (m + n)

/-- `min`, if it is decided which one is smaller (two lower bounds give their minimum as a lower bound). -/
def min? : AV → AV → Option AV
  | ex m, ex n => some (ex (Nat.min m n))
  | ex m, ge n => if m ≤ n then some (ex m) else none
  | ge m, ex n => if n ≤ m then some (ex n) else none
  | ge m, ge n => some (ge (Nat.min m n))

theorem has_addc {x : Nat} {v : AV} (c : Nat) (h : has x v) : has (x + c) (addc c v) := by
  cases v <;> simp_all [has, addc]

theorem has_subc {x : Nat} {v : AV} (c : Nat) (h : has x v) : has (x - c) (subc c v) := by
  cases v <;> simp_all [has, subc] ; omega

theorem has_mulc {x : Nat} {v : AV} (c : Nat) (h : has x v) : has (x * c) (mulc c v) := by
  cases v <;> simp_all [has, mulc]; exact Nat.mul_le_mul_right c h

theorem has_add {x y : Nat} {v w : AV} (h : has x v) (h' : has y w) : has (x + y) (add v w) := by
  cases v <;> cases w <;> simp_all [has, add] <;> omega

theorem leC_sound {x : Nat} {v : AV} {c : Nat} {r : Bool} (h : has x v) (hr : leC c v = some r) :
    decide (c ≤ x) = r := by
  cases v with
  | ex n => simp only [has, leC, Option.some.injEq] at h hr; subst h; exact hr
  | ge n =>
    simp only [has, leC] at h hr
    split at hr
    · simp only [Option.some.injEq] at hr; subst hr; simp; omega
    · simp at hr

theorem min?_sound {x y : Nat} {v w r : AV} (h : has x v) (h' : has y w) (hr : min? v w = some r) :
    has (Nat.min x y) r := by
  cases v <;> cases w <;> simp only [has, min?] at h h' hr ⊢
  · simp only [Option.some.injEq] at hr; subst hr h h'; rfl
  · split at hr
    · simp only [Option.some.injEq] at hr; subst hr; simp only [has, Nat.min_def]; repeat' split <;> omega
    · simp at hr
  · split at hr
    · simp only [Option.some.injEq] at hr; subst hr; simp only [has, Nat.min_def]; repeat' split <;> omega
    · simp at hr
  · rename_i m n
    simp only [Option.some.injEq] at hr; subst hr; simp only [has]
    by_cases h1 : m ≤ n <;> by_cases h2 : x ≤ y <;> simp [Nat.min_def, h1, h2] <;> omega

end AV

/-- An abstract digit `(k, u, v)`. -/
abbrev ADig := Bool × AV × AV

def ADig.has (d : Dig) (a : ADig) : Prop := d.1 = a.1 ∧ AV.has d.2.1 a.2.1 ∧ AV.has d.2.2 a.2.2

inductive hasL : List Dig → List ADig → Prop
  | nil : hasL [] []
  | cons {d a ds as} : ADig.has d a → hasL ds as → hasL (d :: ds) (a :: as)

/-! ## `ff` and `ffOK` -/

def ffA : List ADig → Nat → List ADig
  | [], _ => []
  | (k, u, v) :: r, K => (decide ((k.toNat + K) % 2 = 1), u.addc ((K + 1 - k.toNat) / 2), v.subc K) :: ffA r ((k.toNat + K) / 2)

theorem ffA_sound (ds : List Dig) (as : List ADig) (h : hasL ds as) (K : Nat) : hasL (ff ds K) (ffA as K) := by
  induction h generalizing K with
  | nil => exact hasL.nil
  | @cons d a _ _ hd _ ih =>
    obtain ⟨k, u, v⟩ := d; obtain ⟨k', u', v'⟩ := a
    obtain ⟨h1, h2, h3⟩ := hd
    simp only at h1 h2 h3; subst h1
    exact hasL.cons ⟨rfl, AV.has_addc _ h2, AV.has_subc _ h3⟩ (ih _)

def c1A (K : Nat) (v : AV) : Option Bool := if K = 0 then some true else v.leC (K + 1)
def c2A (k : Bool) (K : Nat) (u : AV) : Option Bool := if k = false ∨ K = 0 then some true else u.leC 2
def c3A (k : Bool) (K : Nat) (u : AV) : Option Bool := if k = true ∨ K ≤ 1 then some true else u.leC 1

theorem c1A_sound {v : Nat} {va : AV} (h : AV.has v va) (K : Nat) {r : Bool} (e : c1A K va = some r) :
    (K == 0 || decide (K + 1 ≤ v)) = r := by
  unfold c1A at e
  by_cases hK : K = 0
  · simp only [hK, ite_true, Option.some.injEq] at e; simp [hK, ← e]
  · simp only [hK, ite_false] at e; simp [hK, AV.leC_sound h e]

theorem c2A_sound {u : Nat} {ua : AV} (h : AV.has u ua) (k : Bool) (K : Nat) {r : Bool} (e : c2A k K ua = some r) :
    (!k || K == 0 || decide (2 ≤ u)) = r := by
  unfold c2A at e
  by_cases hc : k = false ∨ K = 0
  · simp only [hc, ite_true, Option.some.injEq] at e; subst e
    rcases hc with hc | hc <;> simp [hc]
  · simp only [hc, ite_false] at e
    simp only [not_or, Bool.not_eq_false] at hc; obtain ⟨h1, h2⟩ := hc
    simp [h1, h2, AV.leC_sound h e]

theorem c3A_sound {u : Nat} {ua : AV} (h : AV.has u ua) (k : Bool) (K : Nat) {r : Bool} (e : c3A k K ua = some r) :
    (k || u != 0 || decide (K ≤ 1)) = r := by
  unfold c3A at e
  by_cases hc : k = true ∨ K ≤ 1
  · simp only [hc, ite_true, Option.some.injEq] at e; subst e
    rcases hc with hc | hc <;> simp [hc]
  · simp only [hc, ite_false] at e
    simp only [not_or, Bool.not_eq_true] at hc; obtain ⟨h1, h2⟩ := hc
    have := AV.leC_sound h e
    rw [← this]; subst h1
    have h2' : ¬ K ≤ 1 := h2
    simp only [h2', decide_false, Bool.or_false, Bool.false_or]
    cases u <;> simp

/-- `ffOK`, if it is decided. -/
def ffOKA : List ADig → Nat → Option Bool
  | [], K => some (K == 0)
  | (k, u, v) :: r, K =>
    match c1A K v, c2A k K u, c3A k K u, ffOKA r ((k.toNat + K) / 2) with
    | some c1, some c2, some c3, some c4 => some (c1 && c2 && c3 && c4)
    | _, _, _, _ => none

theorem ffOKA_sound (ds : List Dig) (as : List ADig) (h : hasL ds as) (K : Nat) (r : Bool)
    (hr : ffOKA as K = some r) : ffOK ds K = r := by
  induction h generalizing K r with
  | nil => simp_all [ffOKA, ffOK]
  | @cons d a _ _ hd _ ih =>
    obtain ⟨k, u, v⟩ := d; obtain ⟨k', u', v'⟩ := a
    obtain ⟨h1, h2, h3⟩ := hd
    simp only at h1 h2 h3; subst h1
    simp only [ffOKA] at hr
    split at hr
    · rename_i c1 c2 c3 c4 e1 e2 e3 e4
      simp only [Option.some.injEq] at hr; subst hr
      simp only [ffOK, ih _ _ e4, c1A_sound h3 K e1, c2A_sound h2 k K e2, c3A_sound h2 k K e3]
    · simp at hr

/-! ## The number of arrivals before the next special sweep

`nextKA` mirrors `nextK` on abstract digits (the minimum is taken over the exact candidates first, so a bound only
has to beat the winner).  It needs no proof: any `K` with `ffOK ds K` gives a sound step
(`ff_reach`); `nextK` only says which `K` the run uses. -/

def m2A (k : Bool) (u m1 : AV) : Option AV :=
  if k then (match u.leC 2 with | some true => some m1 | some false => some (.ex 0) | none => none) else some m1

def m3A (k : Bool) (u m1 : AV) : Option AV :=
  if !k then (match u.leC 1 with | some true => some m1 | some false => some (.ex 1) | none => none) else some m1

def candA (k : Bool) (u v : AV) (i X : Nat) : Option AV :=
  match m2A k u (v.subc 1), m3A k u (v.subc 1) with
  | some m2, some m3 =>
    match AV.min? m2 m3 with
    | some m23 => (AV.min? (v.subc 1) m23).map fun m => AV.add (.ex (2 ^ i - X % 2 ^ i)) (m.mulc (2 ^ i))
    | none => none
  | _, _ => none

def exOf : Option AV → Option Nat
  | some (.ex n) => some n
  | _ => none

def geOK (m : Nat) : Option AV → Bool
  | some (.ex _) => true
  | some (.ge n) => decide (m ≤ n)
  | none => false

/-- The minimum of the candidates, independent of their order: the least exact one, provided every abstract
candidate's bound lies above it. -/
def minCandA (init : Nat) (cands : List (Option AV)) : Option Nat :=
  let m := (cands.filterMap exOf).foldl min init
  if cands.all (geOK m) then some m else none

def nextKA (as : List ADig) : Option Nat :=
  let X := (as.zipIdx.map fun (d, i) => d.1.toNat * 2 ^ i).sum
  let cands := as.zipIdx.map fun ((k, u, v), i) => candA k u v i X
  (minCandA (2 ^ as.length - X) cands).map (· - 1)

end H83065
