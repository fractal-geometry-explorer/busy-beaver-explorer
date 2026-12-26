import StackSteps

/-!
# A held number flows back

After a number has been put away the next arrival mostly has a front that holds a number (`StackSteps`).  `Case.back` lets the
machine run on from there until an arrival with one of the 43 fronts of `FrontSteps.fronts` is back, with the same end: the
number has then gone into k and m.  `back_ok`: the machine gets there.  `tally_all`: this happens in 2949 of the 5616 cases, 654 of
them at once, by `native_decide`.  In the others the run stops where a number is put away again, or was cut off.
-/

namespace H180047.StackBack

open TM CrossRun VRule FrontSteps CountRun StackCases

/-- The front as a list of pairs, when all its counts are plain numbers. -/
def Arr.pairs? (a : Arr) : Option (List (Nat × Nat)) :=
  if a.front.all fun x => x.2.1.a == 0 && x.2.1.b == 0 && x.2.2.a == 0 && x.2.2.b == 0 then
    some (a.front.flatMap fun x => List.replicate x.2.2.c (x.1, x.2.1.c))
  else none

theorem word_append (p q : List (Nat × Nat)) (s : Tape) : app (word (p ++ q)) s = app (word p) (app (word q) s) := by
  simp [word, app_app]

theorem word_replicate (p : Nat × Nat) (s : Tape) : ∀ n, app (word (List.replicate n p)) s = rep n (pair p) s
  | 0 => rfl
  | n + 1 => by rw [rep_succ, ← word_replicate p s n, List.replicate_succ]; simp [word, app_app]

theorem pairs_ok {a : Arr} {ps} (h : Arr.pairs? a = some ps) (e v) :
    a.cfg e v = arrival a.f ps (a.k.ev v) (a.m.ev v) e := by
  unfold Arr.pairs? at h
  split at h
  case isFalse => simp at h
  case isTrue ha =>
  simp only [Option.some.injEq] at h; subst h
  have key : ∀ (l : List (Block Cnt)) (s : Tape),
      (l.all fun x => x.2.1.a == 0 && x.2.1.b == 0 && x.2.2.a == 0 && x.2.2.b == 0) = true →
      blocks (l.map fun x => (x.1, x.2.1.ev v, x.2.2.ev v)) s = app (word (l.flatMap fun x => List.replicate x.2.2.c (x.1, x.2.1.c))) s := by
    intro l s hl
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hl
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hl⟩ := hl
      rw [List.flatMap_cons, word_append, word_replicate, ← ih (by simpa using hl)]
      simp [blocks, Cnt.ev, h1, h2, h3, h4]
  simp only [Arr.cfg, arrivalB, arrival, key a.front _ ha]
  rfl

/-- An arrival with one of the 43 fronts. -/
def plainStop (e : Nat) (c : CountRun.SC) : Option (Arr × List (Nat × Nat)) :=
  match stop e c with
  | some a =>
    match Arr.pairs? a with
    | some ps => if (a.f, ps) ∈ fronts then some (a, ps) else none
    | none => none
  | none => none

/-- On from the next arrival to one with one of the 43 fronts. -/
def back (x : Case) : Option (Arr × List (Nat × Nat)) :=
  match x.next with
  | some a =>
    match a.items ((x.e + 1) % 3) with
    | some s => (run (plainStop ((x.e + 1) % 3)) 6000 ⟨[], s, .F⟩).map (·.1)
    | none => none
  | none => none

/-- **The number is gone again.**  In a case with `back` the machine reaches an arrival with one of the 43 fronts, for all n and j. -/
theorem back_ok {x : Case} {b ps} (h : back x = some (b, ps)) (n j : Nat) : (b.f, ps) ∈ fronts ∧
    Reach (stack x.l.ps (x.c + x.a * j) x.l.qs x.r (x.b + 12 * n + x.d * j) (app (word (END x.e)) blank))
      (arrival b.f ps (b.k.ev (n, j)) (b.m.ev (n, j)) ((x.e + 1) % 3)) := by
  unfold back at h
  split at h
  case h_2 => simp at h
  case h_1 a ha =>
  split at h
  case h_2 => simp at h
  case h_1 s hs =>
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨r, c⟩, h, h1⟩ := h
  dsimp only at h1; subst h1
  obtain ⟨h1, h2, h3⟩ := run_ok h
  unfold plainStop at h1
  split at h1
  case h_2 => simp at h1
  case h_1 b' hb =>
  split at h1
  case h_2 => simp at h1
  case h_1 ps' hp =>
  split at h1
  case isFalse => simp at h1
  case isTrue hf =>
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  refine ⟨hf, (Case.ok ha n j).trans ?_⟩
  rw [← pairs_ok hp, ← stop_ok hb h2, ← Arr.items_ok hs]
  exact h3 (n, j)

/-- How many cases with the rest r have a `back`. -/
def tally (w : Loop × Nat × Nat × List Nat) (r : Nat) : Nat :=
  ((List.range 3).flatMap fun e => w.2.2.2.flatMap fun rho => (List.range 12).filter fun v => (back (caseOf w r e rho v)).isSome).length

/-- 2949 cases in all: 573 in the first three ways, 2376 in the last. -/
theorem tally_all : ways.map (fun w => (List.range w.1.d).map (tally w)) =
    [[126, 123], [72, 72], [90, 90], [234, 243, 234, 234, 234, 243, 234, 243, 234, 243]] := by native_decide

#print axioms back_ok
#print axioms tally_all

end H180047.StackBack
