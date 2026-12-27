import Long4

/-!
# Layers of digit blocks: the machine past width 36

`Long4.lean` follows the long block while every carry stays inside it. The digit map breaks there in width 36: a pair
`2 1` (a glider: a look turns it into `0 2 1`, one digit higher) reaches the top of the block and carries out of it.
Past the end of the tape a visit in `E` writes `011` (`e_blank`), a word that turns each visit into the word `dbl`, and
later visits build a new block behind it. So in general the tape behind the third block is a list of layers, each some
copies of `011` followed by a block of digits (`lt`), and the visits that leave one block go on into the next layer.

`runB` applies visits to one block and collects what leaves it at the top; `runL` does this through the layers, with a
fuel bound. `runL_ok` proves that every result is a run of the machine, for every list of layers. `machine3_of_layers`:
the machine never halts if the layered map, started at width 13 from the single layer `(6, d13)`, answers every width.
A visit in `E` that meets a half-cleared top digit shortens the block (`hole_E`, `w6_U`); the only way this map can fail
is a visit in `E` that meets a half-cleared digit below the top (`incB` at a `hole`).
-/

namespace Trio

open TM

theorem e_blank : AnsB .E blank (app U blank) 5 := fun _ => rfl

/-! ## A block that loses its top digit

A visit in `E` on a half-cleared digit `0000` writes `0110` and answers at once (`hole_E`). When that digit is the top one
of its block and the next layer has one `011`, the cells read `0110 011 = 011 0011` (`w6_U`): the block is one digit shorter
and the next block has a new lowest digit 0. In the answers a block passes on, this is the marker `A` (`ZT.shift`); the
layered map then moves the digit to the next layer. -/

def w6 : List Bool := bits [0,1,1,0]

theorem hole_E (X : Tape) : AnsB .E (app hw X) (app w6 X) 5 := fun _ => rfl

theorem w6_U (Z : Tape) : app w6 (app U Z) = app U (app (zd 0) Z) := rfl

/-- What a block passes on to the tape behind it: visits in `C` and `E`, and the marker `A` for a lost top digit. -/
inductive ZT : List St → Tape → Tape → Prop where
  | nil (Z) : ZT [] Z Z
  | cons {s l Z Z1 Z2 j} : (s = .C ∨ s = .E) → AnsB s Z Z1 j → ZT l Z1 Z2 → ZT (s :: l) Z Z2
  | shift {l Z Z2} : ZT l (app w6 Z) Z2 → ZT (.A :: l) Z Z2

theorem zt_nil {Z Z' : Tape} (h : ZT [] Z Z') : Z' = Z := by
  cases h; rfl

theorem zt_cons {s : St} {l : List St} {Z Z' : Tape} (hs : s = .C ∨ s = .E) (h : ZT (s :: l) Z Z') :
    ∃ Z1 j, AnsB s Z Z1 j ∧ ZT l Z1 Z' := by
  cases h with
  | cons _ h1 h2 => exact ⟨_, _, h1, h2⟩
  | shift _ => rcases hs with h | h <;> cases h

theorem zt_append (l1 : List St) : ∀ {l2 : List St} {Z Z'' : Tape}, ZT (l1 ++ l2) Z Z'' →
    ∃ Z', ZT l1 Z Z' ∧ ZT l2 Z' Z'' := by
  induction l1 with
  | nil => intro l2 Z Z'' h; exact ⟨Z, .nil _, h⟩
  | cons s l1 ih =>
    intro l2 Z Z'' h
    cases h with
    | cons hs h1 h2 =>
      obtain ⟨Z', h3, h4⟩ := ih h2
      exact ⟨Z', .cons hs h1 h3, h4⟩
    | shift h1 =>
      obtain ⟨Z', h3, h4⟩ := ih h1
      exact ⟨Z', .shift h3, h4⟩

theorem zt_zans : ∀ {l : List St} {Z Z' : Tape}, ZT l Z Z' → CE l → ZAns l Z Z'
  | _, _, _, .nil _, _ => .nil _
  | _, _, _, .cons _ h1 h2, hl => .cons h1 (zt_zans h2 (fun t ht => hl t (List.mem_cons_of_mem _ ht)))
  | _, _, _, .shift _, hl => by rcases hl .A (List.mem_cons_self) with h | h <;> cases h

/-! ## One block with any tape behind it -/

def incB : List Dg → Option (List Dg × List St)
  | [] => some ([], [.E])
  | .z0 :: r => some (.z1 :: r, [])
  | .z1 :: r => some (.z2 :: r, [])
  | .z2 :: r => (incB r).map fun p => (.z0 :: p.1, p.2)
  | [.hole] => some ([], [.A])
  | .hole :: _ :: _ => none

def incBN : Nat → List Dg → Option (List Dg × List St)
  | 0, ds => some (ds, [])
  | n + 1, ds => (incB ds).bind fun p => (incBN n p.1).map fun q => (q.1, p.2 ++ q.2)

def lookB : List Dg → Option (List Dg × List St)
  | [] => some ([], [.C])
  | .z0 :: r => (lookB r).map fun p => (.z0 :: p.1, p.2)
  | .z1 :: r => some (.hole :: r, [])
  | .hole :: r => some (.z0 :: r, [])
  | .z2 :: r => (incBN 4 r).map fun p => (.z0 :: p.1, p.2)

def runB : List St → List Dg → Option (List Dg × List St)
  | [], ds => some (ds, [])
  | .C :: l, ds => (lookB ds).bind fun p => (runB l p.1).map fun q => (q.1, p.2 ++ q.2)
  | .E :: l, ds => (incB ds).bind fun p => (runB l p.1).map fun q => (q.1, p.2 ++ q.2)
  | _ :: _, _ => none

theorem incB_ok : ∀ {ds ds' : List Dg} {o : List St} {X Y : Tape}, incB ds = some (ds', o) → ZT o X Y →
    ∃ j, AnsB .E (dt ds X) (dt ds' Y) j
  | [], _, _, X, Y, h, hz => by
    simp only [incB, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨_, j, h1, h2⟩ := zt_cons (by decide) hz
    cases zt_nil h2
    exact ⟨j, h1⟩
  | .z0 :: r, _, _, X, Y, h, hz => by
    simp only [incB, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases zt_nil hz
    exact ⟨_, z_zero _⟩
  | .z1 :: r, _, _, X, Y, h, hz => by
    simp only [incB, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases zt_nil hz
    exact ⟨_, z_one _⟩
  | [.hole], _, _, X, Y, h, hz => by
    simp only [incB, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases hz with
    | cons hs _ _ => rcases hs with h | h <;> cases h
    | shift h1 =>
      cases zt_nil h1
      exact ⟨_, hole_E X⟩
  | .hole :: _ :: _, _, _, _, _, h, _ => by simp [incB] at h
  | .z2 :: r, ds', o, X, Y, h, hz => by
    cases hr : incB r with
    | none => simp [incB, hr] at h
    | some p =>
      simp only [incB, hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨j, hj⟩ := incB_ok (ds := r) (by rw [hr]) hz
      exact ⟨_, z_two hj⟩

theorem incBN_ok (n : Nat) : ∀ {ds ds' : List Dg} {o : List St} {X Y : Tape}, incBN n ds = some (ds', o) →
    ZT o X Y → ZAns (List.replicate n .E) (dt ds X) (dt ds' Y) := by
  induction n with
  | zero =>
    intro ds ds' o X Y h hz
    simp only [incBN, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases zt_nil hz
    exact .nil _
  | succ n ih =>
    intro ds ds' o X Y h hz
    cases hd : incB ds with
    | none => simp [incBN, hd] at h
    | some p =>
      cases hq : incBN n p.1 with
      | none => simp [incBN, hd, hq] at h
      | some q =>
        simp only [incBN, hd, hq, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨Z, h1, h2⟩ := zt_append _ hz
        obtain ⟨j, hj⟩ := incB_ok (ds := ds) (by rw [hd]) h1
        exact .cons hj (ih hq h2)

theorem lookB_ok : ∀ {ds ds' : List Dg} {o : List St} {X Y : Tape}, lookB ds = some (ds', o) → ZT o X Y →
    ∃ j, AnsB .C (dt ds X) (dt ds' Y) j
  | [], _, _, X, Y, h, hz => by
    simp only [lookB, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨_, j, h1, h2⟩ := zt_cons (by decide) hz
    cases zt_nil h2
    exact ⟨j, h1⟩
  | .z1 :: r, _, _, X, Y, h, hz => by
    simp only [lookB, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases zt_nil hz
    exact ⟨_, look_one⟩
  | .hole :: r, _, _, X, Y, h, hz => by
    simp only [lookB, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases zt_nil hz
    exact ⟨_, look_hole⟩
  | .z0 :: r, ds', o, X, Y, h, hz => by
    cases hr : lookB r with
    | none => simp [lookB, hr] at h
    | some p =>
      simp only [lookB, hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨j, hj⟩ := lookB_ok (ds := r) (by rw [hr]) hz
      exact ⟨_, z_look hj⟩
  | .z2 :: r, ds', o, X, Y, h, hz => by
    cases hr : incBN 4 r with
    | none => simp [lookB, hr] at h
    | some p =>
      simp only [lookB, hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h4 := incBN_ok 4 (ds := r) (by rw [hr]) hz
      obtain ⟨_, _, h1, h4⟩ := zans_cons h4
      obtain ⟨_, _, h2, h4⟩ := zans_cons h4
      obtain ⟨_, _, h3, h4⟩ := zans_cons h4
      obtain ⟨_, _, h5, h4⟩ := zans_cons h4
      cases zans_nil h4
      exact ⟨_, look_two h1 h2 h3 h5⟩

theorem runB_ok : ∀ {l : List St} {ds ds' : List Dg} {o : List St} {X Y : Tape}, runB l ds = some (ds', o) →
    ZT o X Y → ZAns l (dt ds X) (dt ds' Y)
  | [], _, _, _, X, Y, h, hz => by
    simp only [runB, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases zt_nil hz
    exact .nil _
  | .C :: l, ds, ds', o, X, Y, h, hz => by
    cases hd : lookB ds with
    | none => simp [runB, hd] at h
    | some p =>
      cases hq : runB l p.1 with
      | none => simp [runB, hd, hq] at h
      | some q =>
        simp only [runB, hd, hq, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨Z, h1, h2⟩ := zt_append _ hz
        obtain ⟨j, hj⟩ := lookB_ok (ds := ds) (by rw [hd]) h1
        exact .cons hj (runB_ok hq h2)
  | .E :: l, ds, ds', o, X, Y, h, hz => by
    cases hd : incB ds with
    | none => simp [runB, hd] at h
    | some p =>
      cases hq : runB l p.1 with
      | none => simp [runB, hd, hq] at h
      | some q =>
        simp only [runB, hd, hq, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨Z, h1, h2⟩ := zt_append _ hz
        obtain ⟨j, hj⟩ := incB_ok (ds := ds) (by rw [hd]) h1
        exact .cons hj (runB_ok hq h2)
  | .A :: _, _, _, _, _, _, h, _ | .B :: _, _, _, _, _, _, h, _ | .D :: _, _, _, _, _, _, h, _
  | .F :: _, _, _, _, _, _, h, _ => by simp [runB] at h

/-! ## Layers -/

/-- Layers `(k, ds)`: `k` copies of `011`, then the block `ds`; blank tape after the last. -/
def lt : List (Nat × List Dg) → Tape
  | [] => blank
  | (k, ds) :: rest => us k (dt ds (lt rest))

/-- Visits through the layers, with fuel. Past the last layer a look adds a block `0`, a visit in `E` a word `011`. -/
def runL : Nat → List St → List (Nat × List Dg) → Option (List (Nat × List Dg))
  | 0, _, _ => none
  | _ + 1, [], L => some L
  | f + 1, .C :: l, [] => runL f l [(0, [.z0])]
  | f + 1, .E :: l, [] => runL f l [(1, [])]
  | f + 1, s :: l, (k, ds) :: rest =>
    if s = .C ∨ s = .E then
      (runB (dbls k [s]) ds).bind fun p => (runL f p.2 rest).bind fun rest' => runL f l ((k, p.1) :: rest')
    else if s = .A ∧ k = 1 then runL f l ((1, .z0 :: ds) :: rest)
    else none
  | _ + 1, _ :: _, [] => none

theorem dbls_CE (k : Nat) : ∀ l : List St, CE l → CE (dbls k l) := by
  induction k with
  | zero => intro l h; exact h
  | succ k ih => intro l _; exact ih _ (dbl_CE l)

/-- **The layered map is the machine**, for every list of layers. -/
theorem runL_ok (f : Nat) : ∀ {l : List St} {L L' : List (Nat × List Dg)}, runL f l L = some L' →
    ZT l (lt L) (lt L') := by
  induction f with
  | zero => intro l L L' h; simp [runL] at h
  | succ f ih =>
    intro l L L' h
    match l, L, h with
    | [], L, h =>
      simp only [runL, Option.some.injEq] at h
      subst h; exact .nil _
    | .C :: l, [], h =>
      simp only [runL] at h
      exact .cons (.inl rfl) look_blank (ih h)
    | .E :: l, [], h =>
      simp only [runL] at h
      exact .cons (.inr rfl) e_blank (ih h)
    | .A :: l, [], h | .B :: l, [], h | .D :: l, [], h | .F :: l, [], h => simp [runL] at h
    | s :: l, (k, ds) :: rest, h =>
      simp only [runL] at h
      split at h
      · rename_i hs
        cases hb : runB (dbls k [s]) ds with
        | none => simp [hb] at h
        | some p =>
          cases hr : runL f p.2 rest with
          | none => simp [hb, hr] at h
          | some rest' =>
            simp only [hb, hr, Option.bind_some] at h
            have h1 : ZAns (dbls k [s]) (dt ds (lt rest)) (dt p.1 (lt rest')) := runB_ok hb (ih hr)
            have hCE : CE [s] := by
              intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact hs
            have h2 : ZAns [s] (us k (dt ds (lt rest))) (us k (dt p.1 (lt rest'))) := us_word k [s] hCE h1
            obtain ⟨_, j, h3, h4⟩ := zans_cons h2
            cases zans_nil h4
            exact .cons hs h3 (ih h)
      · split at h
        · rename_i hA
          obtain ⟨rfl, rfl⟩ := hA
          refine .shift ?_
          exact ih h
        · simp at h

/-- **The machine past width 36.** `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` never halts if the layered map,
started at width 13 from the single layer `(6, d13)`, answers `sched3 (2^k)` in every width `k ≥ 13`. -/
theorem machine3_of_layers (Ls : Nat → List (Nat × List Dg)) (h0 : Ls 0 = [(6, d13)])
    (h : ∀ j, ∃ f, runL f (sched3 (2 ^ (13 + j))) (Ls j) = some (Ls (j + 1))) :
    ¬ Halts trans (blankCfg .A) := by
  rw [halts_iff_of_steps trans start13]
  have e : us 6 (dt d13 blank) = lt (Ls 0) := by rw [h0]; rfl
  rw [e]
  exact never_halts_R 13 (by decide) (fun j => lt (Ls j)) (fun j => by
    obtain ⟨f, hf⟩ := h j
    exact zt_zans (runL_ok f hf) (CE_sched3 _))

end Trio
