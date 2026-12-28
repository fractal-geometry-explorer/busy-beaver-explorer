import Chain

namespace H72026.Sweep

/-! ## Groups of two units -/

/-- A letter between groups: `a` is P Q, `b` is Q P, `r` is P R. -/
inductive GL where
  | a | b | r
  deriving DecidableEq, Repr

/-- A group: units of sizes `3 (b + 1)` (one less when it holds an `r`) and, left of it, `3 (b + 1) + 9 d`. -/
structure Gr where
  b : Nat
  d : Nat
  h : Bool
  deriving DecidableEq, Repr

/-- The left end: the last letter it read, and the unit in threes that waits for its partner. -/
inductive LE where
  | a0 | a1 | a4 | b0 | b4
  deriving DecidableEq, Repr

def LE.units : LE → List Nat
  | .a0 => [5] | .a1 => [3, 14] | .a4 => [12, 14] | .b0 => [14] | .b4 => [12, 5]

def Gr.units (g : Gr) : List Nat := [3 * g.b + 3 - (if g.h then 1 else 0), 3 * g.b + 3 + 9 * g.d]

/-- The units from right to left, the left end last. -/
def gunits : List Gr → LE → List Nat
  | [], l => l.units
  | g :: r, l => g.units ++ gunits r l

/-- The left end reads a letter. It has no case for `r`, nor for a second `b` in a row. -/
def lend : GL → LE → Option (List Gr × LE)
  | .a, .a0 => some ([], .a1)
  | .a, .a1 => some ([⟨0, 2, false⟩], .a0)
  | .a, .a4 => some ([⟨3, 1, false⟩], .a0)
  | .a, .b0 => some ([], .a4)
  | .a, .b4 => some ([⟨3, 0, false⟩], .a0)
  | .b, .a0 => some ([], .b4)
  | .b, .a1 => some ([⟨0, 1, false⟩], .b0)
  | .b, .a4 => some ([⟨3, 0, false⟩], .b0)
  | _, _ => none

/-- `Send z g l c g' l'`: the letter `z` travels left through the groups `g` to the left end `l`, which become `g'`
and `l'`; `c` is the `d` that a vanishing first group hands to its right neighbour. A group without an `r` passes
`a` and `b` on; it keeps an `r` and sends `a` instead. A group with an `r` sends it on when it reads `b`; when it reads
`a` it sends `b` and then the `r`, and shrinks, or vanishes and sends `b a`. No group reads two `r` in a row. -/
inductive Send : GL → List Gr → LE → Nat → List Gr → LE → Prop where
  | lend {z l n l'} : lend z l = some (n, l') → Send z [] l 0 n l'
  | a {b d r l c r' l'} : Send .a r l c r' l' → Send .a (⟨b, d, false⟩ :: r) l 0 (⟨b, d + c, false⟩ :: r') l'
  | b {b d r l c r' l'} : Send .b r l c r' l' → Send .b (⟨b, d, false⟩ :: r) l 0 (⟨b, d, false⟩ :: r') l'
  | r {b d r l c r' l'} : Send .a r l c r' l' → Send .r (⟨b, d, false⟩ :: r) l 0 (⟨b, d + c, true⟩ :: r') l'
  | hb {b d r l c r' l'} : Send .r r l c r' l' → Send .b (⟨b, d, true⟩ :: r) l 0 (⟨b, d, false⟩ :: r') l'
  | ha {b d r l c c' r₁ l₁ r' l'} : Send .b r l c r₁ l₁ → Send .r r₁ l₁ c' r' l' →
      Send .a (⟨b + 1, d, true⟩ :: r) l 0 (⟨b, d, false⟩ :: r') l'
  | v {d r l c c' r₁ l₁ r' l'} : r ≠ [] → Send .b r l c r₁ l₁ → Send .a r₁ l₁ c' r' l' →
      Send .a (⟨0, d, true⟩ :: r) l (d + c') r' l'

/-- A state: the long unit in threes, the groups from right to left, the left end. -/
structure GS where
  x : Nat
  g : List Gr
  l : LE
  deriving DecidableEq, Repr

/-- The long unit sends an `r`. First groups with nothing left vanish into it, the next one takes the `r`. -/
inductive First : GS → GS → Prop where
  | keep {x b d r l c g' l'} : Send .r (⟨b, d, false⟩ :: r) l c g' l' →
      First ⟨x, ⟨b, d, false⟩ :: r, l⟩ ⟨x - 1, g', l'⟩
  | hit {x b d r l c c' r₁ l₁ r' l'} : Send .b r l c r₁ l₁ → Send .r r₁ l₁ c' r' l' →
      First ⟨x, ⟨b + 1, d, true⟩ :: r, l⟩ ⟨x - 1, ⟨b, d, true⟩ :: r', l'⟩
  | gone {x d r l c r₁ l₁ s'} : r ≠ [] → Send .b r l c r₁ l₁ → First ⟨x + 3 * d, r₁, l₁⟩ s' →
      First ⟨x, ⟨0, d, true⟩ :: r, l⟩ s'

/-- One round: the long unit is not used up, loses 1 and sends an `r`. -/
def Round (s s' : GS) : Prop := s.x ≠ 0 ∧ First s s'

/-- States that follow `s` after any number of rounds. -/
inductive Rounds (s : GS) : GS → Prop where
  | refl : Rounds s s
  | step {t u} : Rounds s t → Round t u → Rounds s u

/-- The state of the chain of units: the long unit has sent its R and keeps its P. -/
def st : List Nat → List CU → List Lt → CS
  | [], acc, e => ⟨⟨.I, 0⟩, acc, e⟩
  | [l], acc, e => ⟨⟨.I, l⟩, acc, e⟩
  | u :: v :: r, acc, e => st (v :: r) (⟨u, []⟩ :: acc) e

def GS.enc (s : GS) : CS := st (gunits s.g s.l) [⟨3 * s.x, [.P]⟩] []

/-! ## Runs of the chain -/

def Reach (s t : CS) : Prop := ∃ k, citer k s = some t

theorem Reach.refl (s : CS) : Reach s s := ⟨0, rfl⟩

theorem citer_add : ∀ (a b : Nat) (s : CS), citer (a + b) s = (citer a s).bind (citer b)
  | 0, b, s => by simp [citer]
  | a + 1, b, s => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [citer]
    cases cstep s with
    | none => rfl
    | some y => simp [citer_add a b y]

theorem Reach.trans {s t u : CS} : Reach s t → Reach t u → Reach s u
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, by simp [citer_add, ha, hb]⟩

theorem Reach.head {s t u : CS} (h : cstep s = some t) (r : Reach t u) : Reach s u := by
  obtain ⟨k, hk⟩ := r; exact ⟨k + 1, by simp [citer, h, hk]⟩

/-- A letter between units. -/
inductive UL where
  | P | Q | R

/-- The state of the way back that carries it. -/
def UL.z : UL → List Nat → Z
  | .P, us => turn us
  | .Q, _ => .Q
  | .R, _ => .R

/-- The letter `c` enters the plain units `us`; in the end `us'` stand there and nothing is in transit left of
`acc'`. -/
def Runs (c : UL) (us : List Nat) (acc : List CU) (e : List Lt) (us' : List Nat) (acc' : List CU) (e' : List Lt) :
    Prop :=
  us' ≠ [] ∧ ∃ s, wave (c.z us) us acc e = some s ∧ Reach s (st us' acc' e')

/-- With only plain units on the left, a step starts at `acc`. -/
theorem cstep_st : ∀ {us : List Nat} {acc : List CU} {e : List Lt}, us ≠ [] → isT (npof acc e) = false →
    cstep (st us acc e) = cgo us acc e
  | [l], acc, e, _, _ => rfl
  | u :: v :: r, acc, e, _, h => by
    rw [st, cstep_st (by simp) rfl]
    rw [cgo]
    split
    · rename_i w hw; simp [hw, isT] at h
    · rfl

section units
variable {u : Nat} {r r₁ r' : List Nat} {acc acc' : List CU} {e e' : List Lt}

theorem st_cons (h : r ≠ []) : st (u :: r) acc e = st r (⟨u, []⟩ :: acc) e := by
  cases r with
  | nil => exact absurd rfl h
  | cons v r => rfl

theorem turn_zero (h0 : u % 3 = 0) (h3 : 3 ≤ u) (hr : r ≠ []) : turn (u :: r) = .P6 := by
  cases r with
  | nil => exact absurd rfl hr
  | cons v r => simp [turn, h0, h3]

theorem turn_two (h2 : u % 3 = 2) : turn (u :: r) = .P3 := by
  cases r <;> simp [turn, h2]

/-- A unit that passes on one letter, `k` for the letter it reads. -/
theorem Runs.cons {c k : UL} {a b : Nat} (h : Runs k r (⟨a, []⟩ :: acc) e r' (⟨b, []⟩ :: acc') e')
    (hw : wave (c.z (u :: r)) (u :: r) acc e = wave (k.z r) r (⟨a, []⟩ :: acc) e) :
    Runs c (u :: r) acc e (b :: r') acc' e' := by
  obtain ⟨h1, s, hs, hr⟩ := h
  exact ⟨by simp, s, by rw [hw, hs], by rwa [st_cons h1]⟩

theorem Runs.P0 {b : Nat} (h0 : u % 3 = 0) (h3 : 3 ≤ u) (hn : r ≠ [])
    (h : Runs .Q r (⟨u, []⟩ :: acc) e r' (⟨b, []⟩ :: acc') e') : Runs .P (u :: r) acc e (b :: r') acc' e' := by
  refine h.cons ?_
  obtain ⟨v, r, rfl⟩ := List.exists_cons_of_ne_nil hn
  simp [UL.z, turn_zero h0 h3, wave, next, h0, h3, Z.g, dz, pnd]

theorem Runs.Q0 {b : Nat} (h0 : u % 3 = 0) (h3 : 3 ≤ u) (hn : r ≠ [])
    (h : Runs .P r (⟨u, []⟩ :: acc) e r' (⟨b, []⟩ :: acc') e') : Runs .Q (u :: r) acc e (b :: r') acc' e' := by
  refine h.cons ?_
  obtain ⟨v, r, rfl⟩ := List.exists_cons_of_ne_nil hn
  rcases turn_cases (v :: r) with ht | ht <;>
    simp [UL.z, wave, next, h0, h3, ht, Z.g, dz, pnd, show 1 ≤ u + 3 by omega, show 2 ≤ u + 2 by omega]

theorem Runs.R0 {b : Nat} (h0 : u % 3 = 0) (h3 : 3 ≤ u) (hn : r ≠ [])
    (h : Runs .P r (⟨u - 1, []⟩ :: acc) e r' (⟨b, []⟩ :: acc') e') : Runs .R (u :: r) acc e (b :: r') acc' e' := by
  refine h.cons ?_
  obtain ⟨v, r, rfl⟩ := List.exists_cons_of_ne_nil hn
  rcases turn_cases (v :: r) with ht | ht <;>
    simp [UL.z, wave, next, h0, h3, ht, Z.g, dz, pnd, show 1 ≤ u + 2 by omega, show 2 ≤ u + 1 by omega, show 3 ≤ u + 2 by omega, show u + 2 - 3 = u - 1 by omega]

theorem Runs.Q2 {b : Nat} (h2 : u % 3 = 2) (hn : r ≠ [])
    (h : Runs .R r (⟨u + 1, []⟩ :: acc) e r' (⟨b, []⟩ :: acc') e') : Runs .Q (u :: r) acc e (b :: r') acc' e' := by
  refine h.cons ?_
  obtain ⟨v, r, rfl⟩ := List.exists_cons_of_ne_nil hn
  simp [UL.z, wave, next, h2, Z.g, dz, pnd, show u + 3 - 2 = u + 1 by omega]

theorem cgo_R {us : List Nat} (hu : u ≠ 0) (hp : firstPlain acc e = true) :
    cgo us (⟨u, [.R]⟩ :: acc) e = sstop us u acc e := by
  have hT := notT_first hp
  rw [cgo]
  split
  · rename_i w hw; simp [hw, isT] at hT
  · simp only [hu, hp, ne_eq, not_false_eq_true, and_self, ite_true]

/-- A unit that is 2 mod 3 reads P: it sends P, then R. -/
theorem Runs.P2 {m : List Nat} (h2 : u % 3 = 2) (h5 : 5 ≤ u) (hn : r ≠ []) (hp : firstPlain acc e = true)
    (h : Runs .P r (⟨u - 2, [.R]⟩ :: acc) e m (⟨u - 2, [.R]⟩ :: acc) e)
    (h' : Runs .R m (⟨u - 2, []⟩ :: acc) e r' (⟨u - 2, []⟩ :: acc') e') :
    Runs .P (u :: r) acc e ((u - 2) :: r') acc' e' := by
  obtain ⟨hm, s, hs, hr⟩ := h
  obtain ⟨hr', s', hs', hr1⟩ := h'
  refine ⟨by simp, s, ?_, hr.trans (.head (t := s') ?_ (by rwa [st_cons hr']))⟩
  · rw [← hs]
    obtain ⟨v, r, rfl⟩ := List.exists_cons_of_ne_nil hn
    have h2' : u ≠ 2 := by omega
    rcases turn_cases (v :: r) with ht | ht <;>
      simp [UL.z, turn_two h2, wave, next, h2, h2', ht, Z.g, dz, pnd, show 2 ≤ u by omega,
        show u + 1 - 3 = u - 2 by omega]
  · rw [cstep_st hm rfl, ← hs', cgo_R (by omega) hp]
    obtain ⟨v, m, rfl⟩ := List.exists_cons_of_ne_nil hm
    simp [sstop, next, show (u - 2) % 3 = 0 by omega, show 3 ≤ u - 2 by omega, UL.z, Z.g, dz]

/-- What stands right of the unit that a vanishing unit merges into: nothing, or a plain unit that is
not itself the left neighbour of a merge. -/
inductive Tl : List CU → List Lt → Prop where
  | nil : Tl [] []
  | cons {y r e} (h : isT (npof r e) = false) : Tl (⟨y, []⟩ :: r) e

/-- There is a unit to the right, and it is not about to hand over a merged one. -/
def Ok (us : List Nat) (acc : List CU) (e : List Lt) : Prop :=
  isT (npof acc e) = false ∧ acc ≠ [] ∧ (firstPlain acc e = true ∨ 2 ≤ us.length)

/-- A unit of size 2 reads P: it vanishes, and its right neighbour `w` merges into its left neighbour `u`. -/
theorem Runs.kill {w w' : Nat} {m₁ m₂ : List Nat} {tl : List CU} (ht : Tl tl e) (h0 : u % 3 = 0) (h3 : 3 ≤ u)
    (hn : r ≠ [])
    (h1 : ∀ acc e, Ok r acc e → Runs .Q r acc e m₁ acc e) (hl : 2 ≤ m₁.length)
    (h2 : ∀ acc e, Ok m₁ acc e → Runs .P m₁ acc e m₂ acc e)
    (h : Runs .P m₂ (⟨w + (u - 3), []⟩ :: tl) e r' (⟨w', []⟩ :: tl) e) :
    Runs .P (2 :: u :: r) (⟨w, []⟩ :: tl) e r' (⟨w', []⟩ :: tl) e := by
  have key : ∀ A₁ E₁ A₂ E₂, wave .P6 (u :: r) A₁ E₁ = wave .P3 (2 :: u :: r) (⟨w, []⟩ :: tl) e →
      npof A₁ E₁ = [.R, .T w] → npof A₂ E₂ = [.T w] → (∀ us, cgo us A₁ E₁ = s0stop us A₂ E₂) →
      (∀ us c, tstop us c w A₂ E₂ = tcore us c w tl e) →
      Runs .P (2 :: u :: r) (⟨w, []⟩ :: tl) e r' (⟨w', []⟩ :: tl) e := by
    intro A₁ E₁ A₂ E₂ hw hA₁ hA₂ hc ht
    obtain ⟨hm₁, s₁, hs₁, hr₁⟩ := h1 (⟨u, []⟩ :: A₁) E₁ ⟨rfl, by simp, .inl (by simp [firstPlain, hA₁, pre, isT])⟩
    obtain ⟨hm₂, s₂, hs₂, hr₂⟩ := h2 (⟨u - 1, []⟩ :: A₂) E₂ ⟨rfl, by simp, .inr hl⟩
    obtain ⟨hr', s₃, hs₃, hr₃⟩ := h
    refine ⟨hr', s₁, ?_, hr₁.trans (.head (t := s₂) ?_ (hr₂.trans (.head (t := s₃) ?_ hr₃)))⟩
    · rw [UL.z, turn_two rfl, ← hw, ← hs₁]
      obtain ⟨v, r, rfl⟩ := List.exists_cons_of_ne_nil hn
      simp [UL.z, wave, next, h0, h3, Z.g, dz, pnd]
    · rw [← st_cons hm₁, cstep_st (by simp) (by rw [hA₁]; rfl), hc, ← hs₂]
      obtain ⟨v, m₁, rfl⟩ := List.exists_cons_of_ne_nil hm₁
      rcases turn_cases (v :: m₁) with ht | ht <;>
        simp [UL.z, s0stop, next, h0, h3, ht, Z.g, dz, show 2 ≤ u by omega, show 2 ≤ u + 1 by omega,
          show u + 2 - 3 = u - 1 by omega]
    · rw [cstep_st hm₂ rfl, ← hs₃, cgo, hA₂]
      simp only [ite_true, ht, tcore, show ¬ (u - 1 < 2 ∨ m₂ = []) by simp [hm₂]; omega, ite_false]
      by_cases hu : u = 3
      · subst hu; simp [UL.z]
      · rcases turn_cases m₂ with ht | ht <;>
          simp [UL.z, next, show u - 1 ≠ 2 by omega, show (u - 1 - 1) % 3 = 1 by omega, show 4 ≤ u - 1 - 1 by omega,
            ht, Z.g, dz, show 1 ≤ u - 1 - 1 + (w + 2) by omega, show 3 ≤ u - 1 - 1 + (w + 2) by omega,
            show 2 ≤ u - 1 - 1 + (w + 1) by omega, show u - 1 - 1 + (w + 1) - 2 = w + (u - 3) by omega,
            show u - 1 - 1 + (w + 2) - 3 = w + (u - 3) by omega]
  have ht6 := turn_zero h0 h3 hn
  cases ht with
  | nil => exact key [] [.R, .T w] [] [.T w] (by simp [wave, next, ht6, Z.g]) rfl rfl (fun _ => rfl) (fun _ _ => rfl)
  | @cons y r₂ e hT =>
    exact key (⟨y, [.R, .T w]⟩ :: r₂) e (⟨y, [.T w]⟩ :: r₂) e (by simp [wave, next, ht6, Z.g]) rfl rfl
      (fun us => by
        rw [cgo]
        split
        · rename_i w hw; simp [hw, isT] at hT
        · rfl) (fun _ _ => rfl)
end units

theorem Tl.first {tl : List CU} {e : List Lt} (h : Tl tl e) (w : Nat) : firstPlain (⟨w, []⟩ :: tl) e = true := by
  cases h with
  | nil => rfl
  | cons _ => rfl

/-! ## One letter through the groups -/

theorem gunits_ne (g : List Gr) (l : LE) : gunits g l ≠ [] := by
  cases g with
  | nil => cases l <;> simp [gunits, LE.units]
  | cons g r => simp [gunits, Gr.units]

theorem gunits_len {g : List Gr} (h : g ≠ []) (l : LE) : 2 ≤ (gunits g l).length := by
  cases g with
  | nil => exact absurd rfl h
  | cons g r => simp [gunits, Gr.units]

/-- What `Send` says about the units: the two halves of the letter enter one after the other. -/
def Sends : GL → List Gr → LE → Nat → List Gr → LE → Prop
  | .a, g, l, c, g', l' => ∃ m,
      (∀ w tl e, Tl tl e → Runs .P (gunits g l) (⟨w, []⟩ :: tl) e m (⟨w + 9 * c, []⟩ :: tl) e) ∧
      ∀ acc e, Ok m acc e → Runs .Q m acc e (gunits g' l') acc e
  | .b, g, l, c, g', l' => c = 0 ∧ (g ≠ [] → g' ≠ []) ∧ ∃ m, (g ≠ [] → 2 ≤ m.length) ∧
      (∀ acc e, Ok (gunits g l) acc e → Runs .Q (gunits g l) acc e m acc e) ∧
      ∀ acc e, Ok m acc e → Runs .P m acc e (gunits g' l') acc e
  | .r, g, l, c, g', l' => c = 0 ∧ ∃ m,
      (∀ acc e, Ok (gunits g l) acc e → Runs .P (gunits g l) acc e m acc e) ∧
      ∀ acc e, Ok m acc e → Runs .R m acc e (gunits g' l') acc e

theorem ok_cons {us : List Nat} {acc : List CU} {e : List Lt} (h : isT (npof acc e) = false) (u : Nat) :
    Ok us (⟨u, []⟩ :: acc) e := ⟨rfl, by simp, .inl (by simp [firstPlain, pre, h])⟩

theorem first_cons {acc : List CU} {e : List Lt} (h : isT (npof acc e) = false) (u : Nat) :
    firstPlain (⟨u, []⟩ :: acc) e = true := by simp [firstPlain, pre, h]

theorem ok_nil (us : List Nat) : Ok us [⟨0, []⟩] [] := ⟨rfl, by simp, .inl rfl⟩

theorem gunits_false (b d : Nat) (r : List Gr) (l : LE) :
    gunits (⟨b, d, false⟩ :: r) l = (3 * b + 3) :: (3 * b + 3 + 9 * d) :: gunits r l := rfl

theorem gunits_true (b d : Nat) (r : List Gr) (l : LE) :
    gunits (⟨b, d, true⟩ :: r) l = (3 * b + 2) :: (3 * b + 3 + 9 * d) :: gunits r l := rfl

theorem npof_cons (c : CU) (r : List CU) (e : List Lt) : npof (c :: r) e = c.p := rfl
theorem isT_nil : isT [] = false := rfl

/-- Follows a letter into the left end: at most two more steps of the chain. -/
macro "lend_run" : tactic => `(tactic| (
  refine ⟨by simp [gunits, LE.units, Gr.units], _, rfl, ?_⟩
  first
    | exact ⟨0, rfl⟩
    | exact ⟨1, by simp [citer, cstep, leftS, cgo_R, sstop, next, wave, atLeft, turn, UL.z, Z.g, Z.mk, dz, pnd, st,
        gunits, LE.units, Gr.units, first_cons, npof_cons, isT_nil, *]⟩))

theorem lend_ok {z : GL} {l l' : LE} {n : List Gr} (h : lend z l = some (n, l')) : Sends z [] l 0 n l' := by
  cases z <;> cases l <;> simp only [lend, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h
  · refine ⟨[3, 9], fun w tl e ht => ?_, fun acc e ht => ?_⟩
    · have hp := ht.first w; lend_run
    · have hT := ht.1; lend_run
  · refine ⟨[3, 19], fun w tl e ht => ?_, fun acc e ht => ?_⟩
    · have hp := ht.first w; lend_run
    · have hT := ht.1; lend_run
  · refine ⟨[12, 19], fun w tl e ht => ?_, fun acc e ht => ?_⟩
    · have hp := ht.first w; lend_run
    · have hT := ht.1; lend_run
  · refine ⟨[12, 9], fun w tl e ht => ?_, fun acc e ht => ?_⟩
    · have hp := ht.first w; lend_run
    · have hT := ht.1; lend_run
  · refine ⟨[12, 10], fun w tl e ht => ?_, fun acc e ht => ?_⟩
    · have hp := ht.first w; lend_run
    · have hT := ht.1; lend_run
  · refine ⟨rfl, by simp, [10], by simp, fun acc e ht => ?_, fun acc e ht => ?_⟩ <;>
      have hp : firstPlain acc e = true := by simpa [gunits, LE.units] using ht.2.2
    all_goals (have ha := ht.2.1; lend_run)
  · refine ⟨rfl, by simp, [3, 12, 9], by simp, fun acc e ht => ?_, fun acc e ht => ?_⟩
    · have hT := ht.1; lend_run
    · have hp := first_cons (acc := ⟨3, []⟩ :: acc) (e := e) rfl 12; lend_run
  · refine ⟨rfl, by simp, [12, 12, 9], by simp, fun acc e ht => ?_, fun acc e ht => ?_⟩
    · have hT := ht.1; lend_run
    · have hp := first_cons (acc := ⟨12, []⟩ :: acc) (e := e) rfl 12; lend_run

/-- A letter `a` crosses a plain group. -/
theorem plain_a {b d c : Nat} {r : List Nat} {m : List Nat} {acc : List CU} {e : List Lt} (hn : r ≠ [])
    (h : ∀ w tl e, Tl tl e → Runs .P r (⟨w, []⟩ :: tl) e m (⟨w + 9 * c, []⟩ :: tl) e)
    (hT : isT (npof acc e) = false) :
    Runs .P ((3 * b + 3) :: (3 * b + 3 + 9 * d) :: r) acc e
      ((3 * b + 3) :: (3 * b + 3 + 9 * (d + c)) :: m) acc e := by
  have := h (3 * b + 3 + 9 * d) _ e (.cons (y := 3 * b + 3) (r := acc) hT)
  rw [show 3 * b + 3 + 9 * d + 9 * c = 3 * b + 3 + 9 * (d + c) by omega] at this
  exact .P0 (by omega) (by omega) (by simp) (.Q0 (by omega) (by omega) hn this)

/-- A group with an `r` reads P, the first half of the next letter: it sends `b` and shrinks. -/
theorem hit_P {b d : Nat} {r m r₁ : List Nat} {acc : List CU} {e : List Lt} (hn : r ≠ [])
    (h1 : ∀ acc e, Ok r acc e → Runs .Q r acc e m acc e) (h2 : ∀ acc e, Ok m acc e → Runs .P m acc e r₁ acc e)
    (hp : firstPlain acc e = true) :
    Runs .P ((3 * (b + 1) + 2) :: (3 * (b + 1) + 3 + 9 * d) :: r) acc e
      ((3 * b + 3) :: (3 * b + 5 + 9 * d) :: r₁) acc e := by
  have h := Runs.P2 (u := 3 * (b + 1) + 2) (acc := acc) (e := e) (by omega) (by omega) (by simp) hp
    (.P0 (u := 3 * (b + 1) + 3 + 9 * d) (by omega) (by omega) hn (h1 _ _ (ok_cons rfl _)))
    (.R0 (by omega) (by omega) (h1 _ _ (ok_nil _)).1 (h2 _ _ (ok_cons rfl _)))
  rwa [show 3 * (b + 1) + 2 - 2 = 3 * b + 3 by omega, show 3 * (b + 1) + 3 + 9 * d - 1 = 3 * b + 5 + 9 * d by omega]
    at h

/-- The left unit of that group sends the `r`. -/
theorem hit_r {b d : Nat} {r m r' : List Nat} {acc : List CU} {e : List Lt}
    (h1 : ∀ acc e, Ok r acc e → Runs .P r acc e m acc e) (h2 : ∀ acc e, Ok m acc e → Runs .R m acc e r' acc e)
    (hn : r ≠ []) (hp : firstPlain acc e = true) :
    Runs .P ((3 * b + 5 + 9 * d) :: r) acc e ((3 * b + 3 + 9 * d) :: r') acc e := by
  have hT := notT_first hp
  have := Runs.P2 (u := 3 * b + 5 + 9 * d) (by omega) (by omega) hn hp
    (h1 _ _ ⟨rfl, by simp, .inl (by simp [firstPlain, pre, hT])⟩) (h2 _ _ (ok_cons hT _))
  rwa [show 3 * b + 5 + 9 * d - 2 = 3 * b + 3 + 9 * d by omega] at this

theorem send_ok {z : GL} {g g' : List Gr} {l l' : LE} {c : Nat} (h : Send z g l c g' l') : Sends z g l c g' l' := by
  induction h with
  | lend h => exact lend_ok h
  | a _ ih =>
    obtain ⟨m, h1, h2⟩ := ih
    refine ⟨_, fun w tl e ht => plain_a (gunits_ne _ _) h1 (notT_first (ht.first 0)), fun acc e ht => ?_⟩
    exact .Q0 (by omega) (by omega) (by simp) (.P0 (by omega) (by omega) (h1 0 [] [] .nil).1 (h2 _ _ (ok_cons rfl _)))
  | @b b d _ _ _ _ _ _ ih =>
    obtain ⟨-, -, m, -, h1, h2⟩ := ih
    refine ⟨rfl, by simp, (3 * b + 3) :: (3 * b + 3 + 9 * d) :: m, by simp, fun acc e ht => ?_, fun acc e ht => ?_⟩
    · rw [gunits_false]
      exact .Q0 (by omega) (by omega) (by simp) (.P0 (by omega) (by omega) (gunits_ne _ _) (h1 _ _ (ok_cons rfl _)))
    · exact .P0 (by omega) (by omega) (by simp)
        (.Q0 (by omega) (by omega) (h1 _ _ (ok_nil _)).1 (h2 _ _ (ok_cons rfl _)))
  | r _ ih =>
    obtain ⟨m, h1, h2⟩ := ih
    refine ⟨rfl, _, fun acc e ht => plain_a (gunits_ne _ _) h1 ht.1, fun acc e ht => ?_⟩
    exact .R0 (by omega) (by omega) (by simp) (.P0 (by omega) (by omega) (h1 0 [] [] .nil).1 (h2 _ _ (ok_cons rfl _)))
  | @hb b d _ _ _ _ _ _ ih =>
    obtain ⟨-, m, h1, h2⟩ := ih
    refine ⟨rfl, by simp, (3 * b + 3) :: (3 * b + 3 + 9 * d - 1) :: m, by simp, fun acc e ht => ?_,
      fun acc e ht => ?_⟩
    · rw [gunits_true]
      exact .Q2 (by omega) (by simp) (.R0 (by omega) (by omega) (gunits_ne _ _) (h1 _ _ (ok_cons rfl _)))
    · refine .P0 (by omega) (by omega) (by simp) ?_
      exact .Q2 (by omega) (h1 _ _ (ok_nil _)).1 (by
        rw [show 3 * b + 3 + 9 * d - 1 + 1 = 3 * b + 3 + 9 * d by omega]; exact h2 _ _ (ok_cons rfl _))
  | @ha b d _ _ _ _ r₁ l₁ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨-, -, m₁, -, h1, h2⟩ := ih₁
    obtain ⟨-, m₂, h3, h4⟩ := ih₂
    refine ⟨(3 * b + 3) :: (3 * b + 5 + 9 * d) :: gunits r₁ l₁, fun w tl e ht => ?_, fun acc e ht => ?_⟩
    · exact hit_P (gunits_ne _ _) h1 h2 (ht.first w)
    · exact .Q0 (by omega) (by omega) (by simp) (hit_r h3 h4 (gunits_ne _ _) (first_cons ht.1 _))
  | @v d r l c c' r₁ l₁ r' l' hr _ _ ih₁ ih₂ =>
    obtain ⟨-, -, m₁, hl, h1, h2⟩ := ih₁
    obtain ⟨m₂, h3, h4⟩ := ih₂
    refine ⟨m₂, fun w tl e ht => ?_, h4⟩
    refine .kill ht (by omega) (by omega) (gunits_ne _ _) h1 (hl hr) h2 ?_
    have := h3 (w + 9 * d) tl e ht
    rwa [show w + 9 * d + 9 * c' = w + 9 * (d + c') by omega,
      show w + 9 * d = w + (3 * 0 + 3 + 9 * d - 3) by omega] at this

/-! ## A round of the groups is a run of the chain -/

theorem first_ok {s s' : GS} (h : First s s') (hx : s.x ≠ 0) :
    ∃ m y, Runs .P (gunits s.g s.l) [⟨3 * s.x, []⟩] [] m [⟨3 * y, []⟩] [] ∧ y ≠ 0 ∧ s'.x = y - 1 ∧
      ∀ acc e, Ok m acc e → Runs .R m acc e (gunits s'.g s'.l) acc e := by
  induction h with
  | keep h =>
    obtain ⟨-, m, h1, h2⟩ := send_ok h
    exact ⟨m, _, h1 _ _ (ok_cons rfl _), hx, rfl, h2⟩
  | hit h h' =>
    obtain ⟨-, -, m₁, -, h1, h2⟩ := send_ok h
    obtain ⟨-, m₂, h3, h4⟩ := send_ok h'
    exact ⟨_, _, hit_P (gunits_ne _ _) h1 h2 rfl, hx, rfl, fun acc e ht =>
      .R0 (by omega) (by omega) (by simp) (hit_r h3 h4 (gunits_ne _ _) (first_cons ht.1 _))⟩
  | @gone x d r l c r₁ l₁ s' hr h _ ih =>
    obtain ⟨-, -, m₁, hl, h1, h2⟩ := send_ok h
    obtain ⟨m, y, h3, hy, hs, h4⟩ := ih (by simp only at hx ⊢; omega)
    refine ⟨m, y, .kill .nil (by omega) (by omega) (gunits_ne _ _) h1 (hl hr) h2 ?_, hy, hs, h4⟩
    rwa [show 3 * (x + 3 * d) = 3 * x + (3 * 0 + 3 + 9 * d - 3) by omega] at h3

theorem round_ok {s s' : GS} (h : Round s s') : ∃ t, cstep s.enc = some t ∧ Reach t s'.enc := by
  obtain ⟨hx, h⟩ := h
  obtain ⟨m, y, ⟨hm, t, ht, hr⟩, hy, hs, h2⟩ := first_ok h hx
  obtain ⟨-, t', ht', hr'⟩ := h2 [⟨3 * (y - 1), [.P]⟩] [] ⟨rfl, by simp, .inl rfl⟩
  refine ⟨t, ?_, hr.trans (.head (t := t') ?_ (by rwa [GS.enc, hs]))⟩
  · rw [GS.enc, cstep_st (gunits_ne _ _) rfl, ← ht]
    obtain ⟨v, r, hv⟩ := List.exists_cons_of_ne_nil (gunits_ne s.g s.l)
    rw [hv]
    rcases turn_cases (v :: r) with e | e <;>
      simp [cgo, npof, sstop, next, UL.z, e, Z.g, dz, show (3 * s.x + 1) % 3 = 1 by omega,
        show 4 ≤ 3 * s.x + 1 by omega]
  · rw [cstep_st hm rfl, ← ht']
    obtain ⟨v, r, rfl⟩ := List.exists_cons_of_ne_nil hm
    simp [cgo, npof, estop, UL.z, show 3 ≤ 3 * y by omega, show 3 * y - 3 = 3 * (y - 1) by omega]

/-- The groups 40 steps of the chain after `chainStart`. (Six and 24 steps after it the tape is a state too, but two rounds
from the first an `r` meets the left end, for which `Send` has no case.) -/
def groupStart : GS :=
  ⟨12, [⟨1, 0, true⟩, ⟨2, 1, false⟩, ⟨2, 0, false⟩, ⟨1, 1, false⟩, ⟨3, 0, true⟩, ⟨2, 1, false⟩, ⟨3, 0, false⟩,
    ⟨3, 0, false⟩], .a4⟩

theorem groupStart_ok : citer 40 chainStart = some groupStart.enc := by decide +kernel

/-- **A halt needs the groups to get stuck**: if the machine halts from blank tape, then after some number of rounds
from `groupStart` the groups come to a state that has no next round. -/
theorem halt_needs_stuck_groups (h : HaltsFromBlank) : ∃ s, Rounds groupStart s ∧ ¬ ∃ s', Round s s' := by
  refine Classical.byContradiction fun hn => ?_
  have go : ∀ s, Rounds groupStart s → ∃ s', Round s s' := fun s hs =>
    Classical.byContradiction fun h' => hn ⟨s, hs, h'⟩
  have all : ∀ n, ∃ k s, n ≤ k ∧ Rounds groupStart s ∧ citer k chainStart = some s.enc := by
    intro n
    induction n with
    | zero => exact ⟨40, _, by omega, .refl, groupStart_ok⟩
    | succ n ih =>
      obtain ⟨k, s, hk, hs, hc⟩ := ih
      obtain ⟨s', h'⟩ := go s hs
      obtain ⟨t, ht, j, hj⟩ := round_ok h'
      exact ⟨k + (j + 1), s', by omega, hs.step h', by rw [citer_add, hc]; simp [citer, ht, hj]⟩
  obtain ⟨n, hn'⟩ := halt_needs_chain_case h
  obtain ⟨k, s, hk, -, hc⟩ := all n
  rw [show k = n + (k - n) by omega, citer_add, hn'] at hc
  cases hc

end H72026.Sweep

#print axioms H72026.Sweep.halt_needs_stuck_groups
