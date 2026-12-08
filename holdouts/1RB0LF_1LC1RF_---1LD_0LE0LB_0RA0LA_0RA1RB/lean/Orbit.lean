import Map

/-!
# 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB: the orbit, reset after reset

Between resets the round trips of `Round.lean` count the last digit down to 1 (`rounds`); then a reset runs
(`resetMap`).  `orbitStep` does both, `orbitN` repeats it, and `orbitN_sound` says that whatever list it returns,
the machine reaches that left-end visit from the blank tape (D first stands at the trigger visit `[1, 2, 1]` after
127 steps, `first_visit`).  Every answer is proved; the function only runs out (`none`) where no lemma applies.
-/

namespace H140963

open TM

/-- n round trips count the last digit n + 1 down to 1, putting n digits 2 after the first digit. -/
theorem rounds : ∀ (n : Nat) (bs : List Nat),
    Reach (visit (bs.map (· + 1) ++ [n])) (visit ((List.replicate n 0 ++ bs).map (· + 1) ++ [0]))
  | 0, _ => ⟨0, rfl⟩
  | n + 1, bs => by
    have h1 : Reach (visit ((bs ++ [n]).map (· + 1))) (visit (1 :: (bs.map (· + 1) ++ [n]))) :=
      ⟨_, round_trip bs n⟩
    have h2 := rounds n (0 :: bs)
    rw [List.map_append] at h1
    refine h1.trans (reach_eq h2 ?_)
    rw [List.replicate_succ', List.append_assoc]; rfl

def dec1 (l : List (Nat × Nat)) : List (Nat × Nat) := l.map fun (v, k) => (v - 1, k)

theorem ex_dec1 : ∀ l : List (Nat × Nat), l.all (fun (v, _) => decide (1 ≤ v)) = true →
    (ex (dec1 l)).map (· + 1) = ex l
  | [], _ => rfl
  | (v, k) :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    show (List.replicate k (v - 1) ++ ex (dec1 l)).map (· + 1) = List.replicate k v ++ ex l
    rw [List.map_append, List.map_replicate, ex_dec1 l h.2, Nat.sub_add_cancel h.1]

/-- From a left-end visit (as runs of entries, digit = entry + 1 after the leading 1) to the next one after the
next reset. -/
def orbitStep (f : Nat) (ks : List (Nat × Nat)) : Option (List (Nat × Nat)) :=
  match splitLast ks with
  | some (es, n) =>
    if es.all (fun (v, _) => decide (1 ≤ v)) then
      match splitLast ((if n = 0 then [] else [(0, n)]) ++ dec1 es) with
      | some (bs, b) => resetMap f bs b
      | none => none
    else none
  | none => none

theorem orbitStep_sound (f : Nat) (ks ks' : List (Nat × Nat)) (h : orbitStep f ks = some ks') :
    Reach (visit (ex ks)) (visit (ex ks')) := by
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
        exact h1.trans (resetMap_sound f bs b ks' h)
      · cases h
    · cases h
  · cases h

def orbitN (f : Nat) : Nat → List (Nat × Nat) → Option (List (Nat × Nat))
  | 0, ks => some ks
  | N + 1, ks => match orbitStep f ks with
    | some ks' => orbitN f N ks'
    | none => none

theorem orbitN_sound (f : Nat) : ∀ (N : Nat) (ks ks' : List (Nat × Nat)), orbitN f N ks = some ks' →
    Reach (visit (ex ks)) (visit (ex ks'))
  | 0, ks, ks', h => by cases h; exact ⟨0, rfl⟩
  | N + 1, ks, ks', h => by
    unfold orbitN at h
    split at h
    · rename_i k1 h1
      exact (orbitStep_sound f ks k1 h1).trans (orbitN_sound f N k1 ks' h)
    · cases h

/-- From the blank tape D first stands at the left end of a tape in digit form at step 127: `[1, 2, 1]`. -/
theorem first_visit : steps 127 init = some (visit [1, 0]) :=
  blank_reaches (δ := trans) (q := .A) (n := 127)
    (c := ⟨[], [false, true, true, false, true, true, false, false, true, true, false, true, true, false, false, true,
      true], .D⟩) (by decide +kernel)

/-- The visit after the first reset and `N` more: whatever `orbitN` answers, the machine gets there from blank. -/
def orbitFrom (f N : Nat) : Option (List (Nat × Nat)) :=
  match resetMap f [] 0 with
  | some ks => orbitN f N ks
  | none => none

theorem orbitFrom_sound (f N : Nat) (ks : List (Nat × Nat)) (h : orbitFrom f N = some ks) :
    Reach init (visit (ex ks)) := by
  unfold orbitFrom at h
  split at h
  · rename_i k1 h1
    have h0 := resetMap_sound f [] 0 k1 h1
    exact (reach_of first_visit).trans (h0.trans (orbitN_sound f N k1 ks h))
  · cases h

end H140963
