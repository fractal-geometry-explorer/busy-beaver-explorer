import Machine
import ChainRules

/-!
# 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---: tapes as finite call automata, checked by the kernel

A *behaviour* is a finite graph: in state `i`, a call `c` (the head steps onto the tape in state `c`) has a list of
allowed outcomes, each `some (a, j)` (the head comes back out in state `a` and the behaviour goes on in state `j`)
or `none` (no promise: the call may do anything, e.g. reach the far end again).  A call missing from a state's list
is not promised either.  `Sat G i L`: the tape `L` behaves like `G` from state `i`, for ever (a closed invariant).

`lrun` runs the machine inside a finite word in front of a tape that behaves like a graph `Gb`, branching over
`Gb`'s allowed outcomes whenever the head leaves the word on the left.  `lrun_sound`: every real run is one of the
branches.  `check` tests, for a list of entries (word, state of `Gb`, state of `Gt`), that every call the target
`Gt` promises has all its branches allowed by `Gt` and landing on listed entries.  `check_sat`: if it passes, a
word of a listed entry in front of a tape behaving like `Gb` behaves like `Gt`.
-/

namespace H122751

open TM

/-- Allowed outcomes of one call: `some (answer, next state)`, or `none` for "no promise". -/
abbrev Outs := List (Option (St × Nat))

/-- A behaviour: for each state, the calls it promises with their allowed outcomes. -/
abbrev Graph := List (List (St × Outs))

/-- The outcomes a state promises for a call, if any. -/
def Graph.get (G : Graph) (i : Nat) (c : St) : Option Outs :=
  match G[i]? with
  | none => none
  | some row => (row.find? (fun p => p.1 == c)).map Prod.snd

/-- `I` is closed under the promises of `G`. -/
def Closed (G : Graph) (I : Nat → Tape → Prop) : Prop :=
  ∀ i L, I i L → ∀ c outs, G.get i c = some outs →
    none ∈ outs ∨ ∃ a j L', some (a, j) ∈ outs ∧ Call L c L' a ∧ I j L'

/-- The tape `L` behaves like `G` from state `i`. -/
def Sat (G : Graph) (i : Nat) (L : Tape) : Prop := ∃ I, Closed G I ∧ I i L

theorem Sat.step {G : Graph} {i : Nat} {L : Tape} {c : St} {outs : Outs} (h : Sat G i L)
    (hg : G.get i c = some outs) :
    none ∈ outs ∨ ∃ a j L', some (a, j) ∈ outs ∧ Call L c L' a ∧ Sat G j L' := by
  obtain ⟨I, hI, hi⟩ := h
  rcases hI i L hi c outs hg with h | ⟨a, j, L', h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, j, L', h1, h2, I, hI, h3⟩

theorem Sat.of_closed {G : Graph} {I : Nat → Tape → Prop} (hI : Closed G I) {i : Nat} {L : Tape} (h : I i L) :
    Sat G i L := ⟨I, hI, h⟩

/-- An outcome of a local run: the head leaves the word on the right in state `s`, the word now `w`, the tape
behind in state `j`; or `next`, no promise. -/
inductive LOut where
  | exit (s : St) (w : List Bool) (j : Nat)
  | next
  deriving DecidableEq

/-- Run `fn` on every outcome and join the results; `none` if any fails. -/
def collect (fn : Option (St × Nat) → Option (List LOut)) : List (Option (St × Nat)) → Option (List LOut)
  | [] => some []
  | o :: os =>
    match fn o, collect fn os with
    | some a, some b => some (a ++ b)
    | _, _ => none

/-- The machine inside the word `w` (nearest cell first), head on cell `i` in state `s`, the tape behind it in
state `j` of `Gb`.  `none`: out of fuel, a halt, or a call `Gb` does not promise. -/
def lrun (Gb : Graph) : Nat → List Bool → Nat → Nat → St → Option (List LOut)
  | 0, _, _, _, _ => none
  | f + 1, w, j, i, s =>
    match w[i]? with
    | none => none
    | some b =>
      match trans s b with
      | none => none
      | some (b', .R, s') =>
        if i = 0 then some [LOut.exit s' (w.set i b') j] else lrun Gb f (w.set i b') j (i - 1) s'
      | some (b', .L, s') =>
        if i + 1 = w.length then
          match Gb.get j s' with
          | none => none
          | some outs =>
            collect (fun o => match o with
              | none => some [LOut.next]
              | some (a, j') => lrun Gb f (w.set i b') j' i a) outs
        else lrun Gb f (w.set i b') j (i + 1) s'

/-- The configuration with the head on cell `i` of the word `w` in front of `Lb`, `R` on the right. -/
def pcfg (w : List Bool) (i : Nat) (Lb R : Tape) (s : St) : Config :=
  ⟨app (w.drop (i + 1)) Lb, app (w.take (i + 1)).reverse R, s⟩

theorem collect_mem {fn : Option (St × Nat) → Option (List LOut)} :
    ∀ {os : List (Option (St × Nat))} {outs : List LOut}, collect fn os = some outs →
      ∀ o ∈ os, ∃ xs, fn o = some xs ∧ ∀ x ∈ xs, x ∈ outs := by
  intro os
  induction os with
  | nil => intro outs _ o ho; cases ho
  | cons o os ih =>
    intro outs h o' ho'
    simp only [collect] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq] at h
      subst h
      rcases List.mem_cons.mp ho' with e | e
      · subst e; exact ⟨a, ha, fun x hx => List.mem_append_left _ hx⟩
      · obtain ⟨xs, h1, h2⟩ := ih hb o' e
        exact ⟨xs, h1, fun x hx => List.mem_append_right _ (h2 x hx)⟩
    · cases h

theorem take_rev (w : List Bool) (i : Nat) (h : i < w.length) :
    (w.take (i + 1)).reverse = w[i] :: (w.take i).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; simp

theorem steps_one {c c' : Config} (h : step c = some c') : steps 1 c = some c' := by
  simp [TM.steps, h]

theorem step_pcfg (w : List Bool) (i : Nat) (Lb R : Tape) (s : St) (hi : i < w.length) :
    step (pcfg w i Lb R s) =
      match trans s w[i] with
      | none => none
      | some (b', .R, s') => some ⟨cons b' (app (w.drop (i + 1)) Lb), app (w.take i).reverse R, s'⟩
      | some (b', .L, s') => some ⟨tail (app (w.drop (i + 1)) Lb),
          cons ((app (w.drop (i + 1)) Lb) 0) (cons b' (app (w.take i).reverse R)), s'⟩ := by
  unfold pcfg
  rw [take_rev w i hi]
  show TM.step trans _ = _
  unfold TM.step
  simp only [app_cons, cons_zero]
  rcases h : trans s w[i] with _ | ⟨b', d, s'⟩
  · rfl
  · cases d <;> rfl

theorem set_drop : ∀ (w : List Bool) (i : Nat) (b : Bool), i < w.length → (w.set i b).drop i = b :: w.drop (i + 1)
  | [], _, _, h => absurd h (by simp)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, b, h => set_drop xs i b (by simp at h; omega)

theorem set_drop_gt : ∀ (w : List Bool) (i k : Nat) (b : Bool), i < k → (w.set i b).drop k = w.drop k
  | [], _, _, _, _ => rfl
  | _ :: _, _, 0, _, h => absurd h (by omega)
  | _ :: _, 0, k + 1, _, _ => rfl
  | _ :: xs, i + 1, k + 1, b, h => set_drop_gt xs i k b (by omega)

theorem set_take : ∀ (w : List Bool) (i : Nat) (b : Bool), (w.set i b).take i = w.take i
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | x :: xs, i + 1, b => by
    show x :: (xs.set i b).take i = x :: xs.take i
    rw [set_take xs i b]

theorem lrun_sound {Gb : Graph} : ∀ (f : Nat) (w : List Bool) (j i : Nat) (s : St) (outs : List LOut)
    (Lb : Tape), lrun Gb f w j i s = some outs → i < w.length → Sat Gb j Lb →
    ∃ o ∈ outs, o = LOut.next ∨ ∃ s' w' j' Lb', o = LOut.exit s' w' j' ∧ Sat Gb j' Lb' ∧
      ∀ R, ∃ n, steps n (pcfg w i Lb R s) = some ⟨app w' Lb', R, s'⟩ := by
  intro f
  induction f with
  | zero => intro w j i s outs Lb h; simp [lrun] at h
  | succ f ih =>
    intro w j i s outs Lb h hi hs
    have hget : w[i]? = some w[i] := List.getElem?_eq_getElem hi
    have hlen : (w.set i true).length = w.length := List.length_set ..
    simp only [lrun, hget] at h
    rcases htr : trans s w[i] with _ | ⟨b', d, s'⟩
    · rw [htr] at h; cases h
    rw [htr] at h
    cases d with
    | R =>
      have hst : ∀ R, step (pcfg w i Lb R s) =
          some ⟨cons b' (app (w.drop (i + 1)) Lb), app (w.take i).reverse R, s'⟩ := by
        intro R; rw [step_pcfg w i Lb R s hi, htr]
      by_cases h0 : i = 0
      · subst h0
        have h' : [LOut.exit s' (w.set 0 b') j] = outs := by simpa using h
        subst h'
        refine ⟨_, List.mem_singleton_self _, Or.inr ⟨s', w.set 0 b', j, Lb, rfl, hs, fun R => ⟨1, ?_⟩⟩⟩
        rw [steps_one (hst R)]
        cases w with
        | nil => simp at hi
        | cons x xs => rfl
      · simp only [h0, ↓reduceIte] at h
        have hi' : i - 1 < (w.set i b').length := by rw [List.length_set]; omega
        obtain ⟨o, ho, hor⟩ := ih (w.set i b') j (i - 1) s' outs Lb h hi' hs
        refine ⟨o, ho, ?_⟩
        rcases hor with e | ⟨s2, w2, j2, Lb2, e, hs2, hrun⟩
        · exact Or.inl e
        refine Or.inr ⟨s2, w2, j2, Lb2, e, hs2, fun R => ?_⟩
        obtain ⟨n, hn⟩ := hrun R
        refine ⟨1 + n, steps_seq trans (steps_one (hst R)) ?_⟩
        have e1 : i - 1 + 1 = i := by omega
        have : (⟨cons b' (app (w.drop (i + 1)) Lb), app (w.take i).reverse R, s'⟩ : Config) =
            pcfg (w.set i b') (i - 1) Lb R s' := by
          unfold pcfg; rw [e1, set_drop w i b' hi, set_take]; rfl
        rw [this]; exact hn
    | L =>
      by_cases he : i + 1 = w.length
      · simp only [he, ↓reduceIte] at h
        have hd : w.drop (i + 1) = [] := by rw [he]; simp
        rcases hg : Gb.get j s' with _ | outsb
        · rw [hg] at h; cases h
        rw [hg] at h
        have hst : ∀ R, step (pcfg w i Lb R s) =
            some ⟨tail Lb, cons (Lb 0) (cons b' (app (w.take i).reverse R)), s'⟩ := by
          intro R; rw [step_pcfg w i Lb R s hi, htr, hd]; rfl
        rcases Sat.step hs hg with hn | ⟨a, j', Lb', hm, hcall, hs'⟩
        · obtain ⟨xs, hx, hsub⟩ := collect_mem h none hn
          simp only [Option.some.injEq] at hx
          subst hx
          exact ⟨_, hsub _ (List.mem_singleton_self _), Or.inl rfl⟩
        · obtain ⟨xs, hx, hsub⟩ := collect_mem h (some (a, j')) hm
          have hi' : i < (w.set i b').length := by rw [List.length_set]; exact hi
          obtain ⟨o, ho, hor⟩ := ih (w.set i b') j' i a xs Lb' hx hi' hs'
          refine ⟨o, hsub o ho, ?_⟩
          rcases hor with e | ⟨s2, w2, j2, Lb2, e, hs2, hrun⟩
          · exact Or.inl e
          refine Or.inr ⟨s2, w2, j2, Lb2, e, hs2, fun R => ?_⟩
          obtain ⟨n1, hn1⟩ := hcall (cons b' (app (w.take i).reverse R))
          obtain ⟨n2, hn2⟩ := hrun R
          refine ⟨1 + n1 + n2, steps_seq trans (steps_seq trans (steps_one (hst R)) hn1) ?_⟩
          have : (⟨Lb', cons b' (app (w.take i).reverse R), a⟩ : Config) = pcfg (w.set i b') i Lb' R a := by
            unfold pcfg
            rw [set_drop_gt w i (i + 1) b' (by omega), hd, take_rev _ i hi', set_take]
            simp
          rw [this]; exact hn2
      · simp only [he, ↓reduceIte] at h
        have hi1 : i + 1 < w.length := by omega
        have hi' : i + 1 < (w.set i b').length := by rw [List.length_set]; exact hi1
        obtain ⟨o, ho, hor⟩ := ih (w.set i b') j (i + 1) s' outs Lb h hi' hs
        refine ⟨o, ho, ?_⟩
        rcases hor with e | ⟨s2, w2, j2, Lb2, e, hs2, hrun⟩
        · exact Or.inl e
        refine Or.inr ⟨s2, w2, j2, Lb2, e, hs2, fun R => ?_⟩
        obtain ⟨n, hn⟩ := hrun R
        have hst : step (pcfg w i Lb R s) = some (pcfg (w.set i b') (i + 1) Lb R s') := by
          rw [step_pcfg w i Lb R s hi, htr]
          dsimp only
          unfold pcfg
          rw [List.drop_eq_getElem_cons hi1, set_drop_gt w i (i + 1 + 1) b' (by omega),
            take_rev _ (i + 1) hi', take_rev _ i (by rw [List.length_set]; exact hi), set_take]
          simp [-List.getElem_cons_drop]
        exact ⟨1 + n, steps_seq trans (steps_one hst) hn⟩

/-- An entry: a word, the state of the tape behind it, the target state. -/
abbrev Entry := List Bool × Nat × Nat

/-- An outcome of a local run is allowed by `outs` and lands on a listed entry. -/
def okOut (CS : List Entry) (outs : Outs) : LOut → Bool
  | .next => outs.contains none
  | .exit a w' j' => outs.contains none || outs.any fun ot => match ot with
      | none => false
      | some (a', t') => a' == a && CS.contains (w', j', t')

/-- Every call that the entry's target state promises: all local runs allowed. -/
def checkEntry (Gb Gt : Graph) (CS : List Entry) (fuel : Nat) (e : Entry) : Bool :=
  !e.1.isEmpty &&
  match Gt[e.2.2]? with
  | none => false
  | some row => row.all fun p =>
      match lrun Gb fuel e.1 e.2.1 0 p.1 with
      | none => false
      | some res => res.all (okOut CS p.2)

/-- The whole certificate. -/
def check (Gb Gt : Graph) (CS : List Entry) (fuel : Nat) : Bool := CS.all (checkEntry Gb Gt CS fuel)

theorem pcfg_zero (w : List Bool) (hw : w ≠ []) (Lb R : Tape) (c : St) :
    pcfg w 0 Lb R c = ⟨tail (app w Lb), cons ((app w Lb) 0) R, c⟩ := by
  cases w with
  | nil => exact absurd rfl hw
  | cons x xs => rfl

theorem check_closed {Gb Gt : Graph} {CS : List Entry} {fuel : Nat} (h : check Gb Gt CS fuel = true) :
    Closed Gt (fun t L => ∃ w j, (w, j, t) ∈ CS ∧ ∃ Lb, L = app w Lb ∧ Sat Gb j Lb) := by
  intro t L ⟨w, j, hmem, Lb, hL, hs⟩ c outs hg
  subst hL
  have he := List.all_eq_true.mp h _ hmem
  simp only [checkEntry, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at he
  obtain ⟨hw, he⟩ := he
  unfold Graph.get at hg
  rcases hrow : Gt[t]? with _ | row
  · rw [hrow] at hg; cases hg
  rw [hrow] at hg he
  simp only at he
  obtain ⟨p, hp, hpo⟩ := Option.map_eq_some_iff.mp hg
  have hpc : p.1 = c := by
    have := List.find?_some hp
    simpa using this
  have hpm : p ∈ row := List.mem_of_find?_eq_some hp
  have hp2 := List.all_eq_true.mp he p hpm
  rcases hl : lrun Gb fuel w j 0 p.1 with _ | res
  · rw [hl] at hp2; cases hp2
  rw [hl] at hp2
  simp only at hp2
  rw [hpc] at hl
  obtain ⟨o, ho, hor⟩ := lrun_sound fuel w j 0 c res Lb hl (List.length_pos_iff.mpr hw) hs
  have hok := List.all_eq_true.mp hp2 o ho
  rw [hpo] at hok
  rcases hor with e | ⟨a, w', j', Lb', e, hs', hrun⟩
  · subst e
    left
    simpa [okOut] using hok
  · subst e
    simp only [okOut, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at hok
    rcases hok with hn | ⟨ot, hot, hok⟩
    · exact Or.inl hn
    right
    rcases ot with _ | ⟨a', t'⟩
    · cases hok
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hok
    obtain ⟨ha, hc⟩ := hok
    subst ha
    refine ⟨a', t', app w' Lb', hot, ?_, w', j', hc, Lb', rfl, hs'⟩
    intro R
    obtain ⟨n, hn⟩ := hrun R
    rw [pcfg_zero w hw] at hn
    exact ⟨n, hn⟩

/-- **The certificate gives behaviours**: a listed word in front of a tape that behaves like `Gb` behaves like `Gt`. -/
theorem check_sat {Gb Gt : Graph} {CS : List Entry} {fuel : Nat} (h : check Gb Gt CS fuel = true)
    {w : List Bool} {j t : Nat} (hm : (w, j, t) ∈ CS) {Lb : Tape} (hs : Sat Gb j Lb) : Sat Gt t (app w Lb) :=
  Sat.of_closed (check_closed h) ⟨w, j, hm, Lb, rfl, hs⟩

end H122751
