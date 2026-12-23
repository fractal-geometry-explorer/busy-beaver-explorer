import Orbit
import TM.Hybrid
import TM.Insert

/-!
# 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB: a halts-iff with no hypothesis

`Orbit.lean` proves the map from one left-end visit to the visit after the next reset (`orbitStep`: the round trips
of the simple phase, then the reset map of `Map.lean`), wherever the reset map answers.  Where it does not answer
(a reset the map does not cover, or one that would halt) nothing was stated.  This file closes that gap with the
hybrid run of `TM/Hybrid.lean`:

* at a left-end visit, given as its digit list, the hybrid run applies `orbitStep`;
* where `orbitStep` has no answer it writes the tape out and runs the machine one step at a time, and after each
  step it reads the configuration back as a left-end visit if it is one, which puts it back on `orbitStep`.

Results (axioms `propext`, `Classical.choice`, `Quot.sound`):

* `halts_iff_hybrid`: **the machine halts from blank tape iff the hybrid run from the first visit `[1, 2, 1]` reaches
  `halt`**, with no hypothesis;
* `hrun_of_orbit`: while `orbitStep` answers, the hybrid run is its orbit, so the first 101 resets of `Run.lean`
  (kernel) are moves of the hybrid run.

The machine is still open: the theorem moves the halting question to the hybrid run, it does not answer it.
-/

namespace H140963

open TM

/-- The fuel of the reset map, as in `Run.lean`. -/
def hfuel : Nat := 1000000000000

/-! ## A step of the orbit map takes at least one machine step -/

theorem resetMap_pos (f : Nat) (bs : List (Nat × Nat)) (b : Nat) (ks : List (Nat × Nat))
    (h : resetMap f bs b = some ks) :
    ∃ t, 0 < t ∧ steps t (visit ((ex bs ++ [b]).map (· + 1) ++ [0])) = some (visit (ex ks)) := by
  obtain ⟨t1, h1⟩ := reset_start (ex bs) b
  have h2 := run_ok f _ ks h
  have h3 : Reach (negCfg [] (2 * b + 3) (dng (sL (pushToks bs [.z])))) (visit (ex ks)) := h2
  rw [sL_pushToks] at h3
  obtain ⟨t2, h4⟩ := h3
  have hpos : 0 < t1 := by
    cases t1 with
    | zero =>
      have e : TM.steps trans 0 (visit ((ex bs ++ [b]).map (· + 1) ++ [0])) = some _ := h1
      simp only [TM.steps_zero, Option.some.injEq] at e
      have := congrArg TM.Cfg.st e
      cases this
    | succ t => omega
  exact ⟨t1 + t2, by omega, steps_seq trans h1 h4⟩

theorem orbitStep_pos (f : Nat) (ks ks' : List (Nat × Nat)) (h : orbitStep f ks = some ks') :
    ∃ t, 0 < t ∧ steps t (visit (ex ks)) = some (visit (ex ks')) := by
  unfold orbitStep at h
  split at h
  · rename_i es n hs
    split at h
    · rename_i ha
      split at h
      · rename_i bs b hb
        have e1 := splitLast_ok ks es n hs
        have e2 := splitLast_ok _ bs b hb
        have e3 : ex ((if n = 0 then [] else [(0, n)]) ++ dec1 es) = List.replicate n 0 ++ ex (dec1 es) := by
          rw [ex_append]; split
          · subst n; rfl
          · simp [ex]
        rw [e3] at e2
        have h1 := rounds n (ex (dec1 es))
        rw [ex_dec1 es ha, e2] at h1
        rw [e1]
        obtain ⟨t0, h0⟩ := h1
        obtain ⟨t, ht, hr⟩ := resetMap_pos f bs b ks' h
        exact ⟨t0 + t, by omega, steps_seq trans h0 hr⟩
      · cases h
    · cases h
  · cases h

/-! ## A visit written out as cells, and read back -/

/-- `(0 1 1)^k`. -/
def xCells : Nat → List Bool
  | 0 => []
  | k + 1 => false :: true :: true :: xCells k

theorem app_xCells (k : Nat) (v : List Bool) (T : Tape) :
    app (xCells k ++ v) T = rep k [false, true, true] (app v T) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [xCells, List.cons_append, app_cons, ih, rep_succ, app_nil]

/-- The cells of a list of digits. -/
def digCells : List Nat → List Bool
  | [] => []
  | k :: ks => false :: false :: true :: true :: (xCells k ++ digCells ks)

theorem app_digCells : ∀ (ks : List Nat) (T : Tape), app (digCells ks) T = digs ks T
  | [], _ => rfl
  | k :: ks, T => by
    simp only [digCells, app_cons, app_xCells, app_digCells ks T]; rfl

/-- The left-end visit written out. -/
def toF (ks : List (Nat × Nat)) : FCfg St :=
  ⟨[], false :: true :: true :: false :: true :: true :: digCells (ex ks), .D⟩

theorem toF_cfg (ks : List (Nat × Nat)) : (toF ks).toCfg = visit (ex ks) := by
  show (⟨app [] blank, app (false :: true :: true :: false :: true :: true :: digCells (ex ks)) blank, .D⟩ : Config)
    = visit (ex ks)
  simp only [app_cons, app_digCells]; rfl

/-- Leading copies of `0 1 1`. -/
def takeXs : List Bool → Nat × List Bool
  | false :: true :: true :: r => ((takeXs r).1 + 1, (takeXs r).2)
  | r => (0, r)

/-- Read digits `0 0 1 1 (0 1 1)^k` off a list of cells. -/
def readDigs : Nat → List Bool → Option (List Nat)
  | _, [] => some []
  | f + 1, false :: false :: true :: true :: u => (readDigs f (takeXs u).2).map ((takeXs u).1 :: ·)
  | _, _ => none

/-- A digit list as runs. -/
def toRuns : List Nat → List (Nat × Nat)
  | [] => []
  | k :: ks => consRL k 1 (toRuns ks)

/-- Read a left-end visit off a written-out configuration (checked afterwards by `Hybrid.verified`). -/
def decode (c : FCfg St) : Option (List (Nat × Nat)) :=
  if c.st ≠ .D then none
  else if Hybrid.trim c.l ≠ [] then none
  else
    match Hybrid.trim c.r with
    | false :: true :: true :: false :: true :: true :: u => (readDigs (u.length + 1) u).map toRuns
    | _ => none

/-! ## The model and the theorem -/

/-- `orbitStep` as a partial map on left-end visits. -/
def FO (ks : List (Nat × Nat)) : Hybrid.Res (List (Nat × Nat)) :=
  match orbitStep hfuel ks with
  | some ks' => .next ks'
  | none => .stuck

def model : Hybrid.Model St (List (Nat × Nat)) where
  cfg ks := visit (ex ks)
  F := FO
  toF := toF
  parse := Hybrid.verified toF decode

theorem model_next (x x' : List (Nat × Nat)) (h : model.F x = .next x') :
    ∃ t, 0 < t ∧ TM.steps trans t (model.cfg x) = some (model.cfg x') := by
  have h' : FO x = .next x' := h
  unfold FO at h'
  cases e : orbitStep hfuel x with
  | none => rw [e] at h'; cases h'
  | some y =>
    rw [e] at h'
    cases h'
    exact orbitStep_pos hfuel x x' e

theorem model_halt (x : List (Nat × Nat)) (h : model.F x = .halt) : Halts trans (model.cfg x) := by
  have h' : FO x = .halt := h
  unfold FO at h'
  cases e : orbitStep hfuel x with
  | none => rw [e] at h'; cases h'
  | some y => rw [e] at h'; cases h'

theorem model_parse (c : FCfg St) (x : List (Nat × Nat)) (h : model.parse c = some x) : model.cfg x = c.toCfg := by
  have h' : Hybrid.verified toF decode c = some x := h
  have hc : ∀ y : List (Nat × Nat), (toF y).toCfg = visit (ex y) := toF_cfg
  exact Hybrid.verified_sound hc h'

theorem model_sound : model.Sound trans := ⟨model_next, model_halt, toF_cfg, model_parse⟩

/-- The hybrid run from a left-end visit. -/
abbrev hrun (k : Nat) (ks : List (Nat × Nat)) := Hybrid.hrun trans model k (.node ks)

theorem halts_iff_visit (ks : List (Nat × Nat)) : Halts trans (visit (ex ks)) ↔ ∃ k, hrun k ks = .halt :=
  Hybrid.halts_iff model_sound (.node ks)

/-- The first left-end visit, `[1, 2, 1]`, as runs of entries. -/
def ks0 : List (Nat × Nat) := [(1, 1), (0, 1)]

theorem halts_blank_iff_visit : HaltsFromBlank ↔ Halts trans (visit (ex ks0)) := by
  have hv : steps 127 init = some (visit (ex ks0)) := first_visit
  constructor
  · rintro ⟨N, d, h1, h2⟩
    by_cases hN : 127 ≤ N
    · obtain ⟨b, rfl⟩ : ∃ b, N = 127 + b := ⟨N - 127, by omega⟩
      exact ⟨b, d, TM.steps_add_split trans 127 b hv h1, h2⟩
    · exfalso
      obtain ⟨b, hb⟩ : ∃ b, 127 = N + (b + 1) := ⟨126 - N, by omega⟩
      have := steps_halt trans h1 h2 b
      rw [← hb] at this
      have e := hv
      unfold steps at e
      rw [this] at e
      cases e
  · intro hh
    exact Hybrid.halts_back hv hh

/-- **The machine halts from blank tape iff the hybrid run from the first visit reaches `halt`.** No hypothesis. -/
theorem halts_iff_hybrid : HaltsFromBlank ↔ ∃ k, hrun k ks0 = .halt := by
  rw [halts_blank_iff_visit]; exact halts_iff_visit ks0

/-- While `orbitStep` answers, the hybrid run is its orbit. -/
theorem hrun_of_orbit : ∀ (k : Nat) (ks ks' : List (Nat × Nat)), orbitN hfuel k ks = some ks' →
    hrun k ks = .next (.node ks')
  | 0, ks, ks', h => by cases h; rfl
  | k + 1, ks, ks', h => by
    unfold orbitN at h
    split at h
    · rename_i k1 h1
      have ih := hrun_of_orbit k k1 ks' h
      show Hybrid.hrun trans model (k + 1) (.node ks) = _
      have hF : model.F ks = .next k1 := by show FO ks = _; unfold FO; rw [h1]
      simp only [Hybrid.hrun, Hybrid.hstep, hF]
      exact ih
    · cases h

/-- The decoder reads the first visit back from its cells. -/
example : model.parse (toF ks0) = some ks0 := by decide

end H140963

#print axioms H140963.halts_iff_hybrid
