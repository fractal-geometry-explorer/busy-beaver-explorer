import ListRec

/-!
# The signal of the settled part

At round 80 of `ListRec.lean` the left list starts (nearest block first) with 41 blocks `P` that come back unchanged
after every 32 rounds.  In front of them, on the left, those 32 rounds add a stretch of blocks and hand on one word of
moves; the stretch and the word depend only on the stretch and the word before them (`sig`).  So the settled part
grows by itself, whatever lies further left, and the word is all that the rest of the list ever sees.

* `signal_step`: 32 rounds add the next stretch and apply the next word to the rest `L` of the list.
* `sig_periodic`: from the 76th on, stretches and words repeat with period 160.  So 5,120 rounds add the same stretch
  every time and send the same word.
* `not_halts_of_signal`, `halts_of_signal_break`: the 59 blocks `L1` left over at round 80, under the repeating
  signal, decide whether the machine halts.
-/

namespace H45336

open TM

/-- `n` rounds as one word of moves. -/
def pw : Nat → List Op
  | 0 => []
  | n + 1 => Phi ++ pw n

/-- The 41 blocks that come back every 32 rounds, nearest first. -/
def P : List Nat := [6, 6, 6, 4, 2, 3, 2, 3, 6, 2, 3, 6, 6, 6, 6, 3, 3, 6, 6, 6, 4, 2, 3, 2, 3, 5, 6, 5, 2, 3, 3, 3, 9, 3, 3, 3, 4, 2, 3, 6, 6]

/-- The blocks left of `P` at round 80, nearest first. -/
def L1 : List Nat := [6, 6, 3, 3, 3, 6, 3, 3, 3, 3, 6, 3, 3, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 2, 3, 5, 7, 5, 6, 6, 3, 4, 5, 2, 3, 6, 3, 3, 6, 3, 4, 6, 6, 6, 6, 6, 6, 6, 2, 3, 5, 5, 7, 7, 6, 6, 5, 3]

/-- One step of the settled part: the word on the last stretch gives the next stretch and the next word. -/
def nxt (x : List Op × List Nat) : List Op × List Nat := (evW 60 x.1 x.2).getD ([], [])

/-- What 32 rounds hand on past `P`, and the stretch they add to it. -/
def sig0 : List Op × List Nat :=
  match evW 300 (pw 32) P with
  | some (w, X) => (w, X.drop 41)
  | none => ([], [])

/-- The words and stretches of the settled part. -/
def sig : Nat → List Op × List Nat
  | 0 => sig0
  | k + 1 => nxt (sig k)

/-- `n` steps from `x`, with the check that each of them is defined. -/
def walkSig : Nat → List Op × List Nat → Option (List Op × List Nat)
  | 0, x => some x
  | n + 1, x =>
    match evW 60 x.1 x.2 with
    | none => none
    | some y => walkSig n y

theorem walkSig_spec {n k : Nat} {y : List Op × List Nat} (h : walkSig n (sig k) = some y) :
    sig (k + n) = y ∧ ∀ i, i < n → evW 60 (sig (k + i)).1 (sig (k + i)).2 = some (sig (k + i + 1)) := by
  induction n generalizing k with
  | zero => simp only [walkSig, Option.some.injEq] at h; exact ⟨h, fun i hi => by omega⟩
  | succ n ih =>
    simp only [walkSig] at h
    split at h
    · cases h
    · rename_i z hz
      have e : sig (k + 1) = z := by simp only [sig, nxt, hz, Option.getD_some]
      rw [← e] at h hz
      obtain ⟨a, b⟩ := ih h
      refine ⟨by rw [← a]; congr 1; omega, fun i hi => ?_⟩
      cases i with
      | zero => exact hz
      | succ i =>
        have := b i (by omega)
        rwa [show k + 1 + i = k + (i + 1) by omega] at this

theorem start_ok : evW 300 (pw 32) P = some ((sig 0).1, P ++ (sig 0).2) := by decide +kernel

theorem walk_ok : ∃ y, walkSig 76 (sig 0) = some y ∧ walkSig 160 y = some y := by
  have h : (match walkSig 76 (sig 0) with
      | none => false
      | some y => decide (walkSig 160 y = some y)) = true := by decide +kernel
  split at h
  · cases h
  · rename_i y hy; exact ⟨y, hy, of_decide_eq_true h⟩

/-- **The signal repeats**: from the 76th on, words and stretches have period 160. -/
theorem sig_periodic (k : Nat) : sig (76 + k + 160) = sig (76 + k) := by
  obtain ⟨y, h1, h2⟩ := walk_ok
  have e1 := (walkSig_spec h1).1
  rw [Nat.zero_add] at e1
  rw [← e1] at h2
  have e2 := (walkSig_spec h2).1
  induction k with
  | zero => exact e2
  | succ k ih =>
    rw [show 76 + (k + 1) + 160 = (76 + k + 160) + 1 by omega, show 76 + (k + 1) = (76 + k) + 1 by omega]
    show nxt _ = nxt _
    rw [ih]

theorem sig_step (k : Nat) : evW 60 (sig k).1 (sig k).2 = some (sig (k + 1)) := by
  obtain ⟨y, h1, h2⟩ := walk_ok
  have s1 := walkSig_spec h1
  have e1 := s1.1
  rw [Nat.zero_add] at e1
  rw [← e1] at h2
  have s2 := walkSig_spec h2
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases a : k < 76
    · have := s1.2 k a; rwa [Nat.zero_add] at this
    · by_cases b : k < 236
      · have := s2.2 (k - 76) (by omega)
        rwa [show 76 + (k - 76) = k by omega] at this
      · have := ih (k - 160) (by omega)
        have p1 := sig_periodic (k - 236)
        have p2 := sig_periodic (k - 235)
        rw [show 76 + (k - 236) + 160 = k by omega, show 76 + (k - 236) = k - 160 by omega] at p1
        rw [show 76 + (k - 235) + 160 = k + 1 by omega, show 76 + (k - 235) = k - 160 + 1 by omega] at p2
        rw [p1, p2]; exact this

/-- The settled part after `32 k` more rounds. -/
def T : Nat → List Nat
  | 0 => P
  | k + 1 => T k ++ (sig k).2

theorem T_zero : T 0 = P := rfl
theorem T_succ (k : Nat) : T (k + 1) = T k ++ (sig k).2 := rfl

/-- `evW_sound` for a pair. -/
theorem evW_pair {f : Nat} {u : List Op} {W : List Nat} {y : List Op × List Nat} (h : evW f u W = some y)
    {L : List Nat} {o : Option (List Nat)} (hL : L ≠ []) (hw : Wd y.1 L o) : Wd u (W ++ L) (put y.2 o) :=
  evW_sound (w := y.1) (W' := y.2) h hL hw

seal sig T

theorem put_put (V W : List Nat) (o : Option (List Nat)) : put V (put W o) = put (V ++ W) o := by
  cases o <;> simp [put]

/-- **The settled part runs by itself.**  32 rounds turn `T k` into `T (k + 1)` and apply the word `sig k` to the
rest of the list, whatever it is. -/
theorem signal_step (k : Nat) {L : List Nat} {o : Option (List Nat)} (hL : L ≠ []) (h : Wd (sig k).1 L o) :
    Wd (pw 32) (T k ++ L) (put (T (k + 1)) o) := by
  induction k generalizing L o with
  | zero =>
    rw [T_succ, T_zero]; exact evW_sound start_ok hL h
  | succ k ih =>
    have := ih (L := (sig k).2 ++ L) (by simp [hL]) (evW_pair (sig_step k) hL h)
    rw [put_put, ← List.append_assoc, ← T_succ, ← T_succ] at this
    exact this

/-! ## The machine -/

theorem rounds_go {m n : Nat} {L L' : List Nat} (hL : L ≠ []) (h : Wd (pw (m + 1)) L (some L')) :
    Go (Settled n L) (Settled (n + (m + 1)) L') := by
  induction m generalizing n L with
  | zero => 
    have e : pw (0 + 1) = Phi := rfl
    rw [e] at h
    exact split n hL h
  | succ m ih =>
    rcases Wd.append (v := Phi) (w := pw (m + 1)) h with ⟨_, e⟩ | ⟨L2, h1, h2⟩
    · cases e
    · have := (split n hL h1).andThen (ih (h1.ne hL) h2)
      rwa [show n + 1 + (m + 1) = n + (m + 1 + 1) by omega] at this

theorem rounds_halt {m n : Nat} {L : List Nat} (hL : L ≠ []) (h : Wd (pw m) L none) :
    TM.Halts trans (Settled n L) := by
  induction m generalizing n L with
  | zero => cases h
  | succ m ih =>
    rcases Wd.append (v := Phi) (w := pw m) h with ⟨h, _⟩ | ⟨L2, h1, h2⟩
    · exact split_halts n hL h
    · exact (split n hL h1).halts (ih (h1.ne hL) h2)

seal pw threes

/-- Round 80 of the run. -/
theorem round_80 : Go init (Settled 80 (T 0 ++ L1)) := by
  have h : rounds 400 80 L0 = some (P ++ L1) := by decide +kernel
  have g := rounds_reach (m := 0) (by decide) h settled
  rw [T_zero]
  rw [Nat.zero_add] at g
  exact g

/-- The run after `80 + 32 k` rounds, with the list `L` left of the settled part. -/
def At (k : Nat) (L : List Nat) : Config := Settled (80 + 32 * k) (T k ++ L)

theorem At.step {k : Nat} {L L' : List Nat} (hL : L ≠ []) (h : Wd (sig k).1 L (some L')) :
    Go (At k L) (At (k + 1) L') := by
  have h1 := signal_step k hL h
  have h2 := rounds_go (m := 31) (n := 80 + 32 * k) (L' := T (k + 1) ++ L') (by simp [hL]) h1
  have e : 80 + 32 * (k + 1) = 80 + 32 * k + (31 + 1) := by omega
  unfold At
  rw [e]; exact h2

/-- **If the signal can be applied to the 59 blocks for ever, the machine never halts.** -/
theorem not_halts_of_signal (l : Nat → List Nat) (h0 : l 0 = L1) (h : ∀ k, Wd (sig k).1 (l k) (some (l (k + 1)))) :
    ¬ HaltsFromBlank := by
  have hn : ∀ k, l k ≠ [] := by
    intro k
    induction k with
    | zero => rw [h0]; decide
    | succ k ih => exact (h k).ne ih
  have g := Go.steps_ge (c := fun k => At k (l k)) fun k => At.step (hn k) (h k)
  obtain ⟨n0, _, e0⟩ := round_80
  apply not_halts_of_forall
  refine forall_of_unbounded trans (fun m => ∃ k n, m = n0 + n ∧ steps n (At 0 (l 0)) = some (At k (l k))) ?_ ?_
  · intro m
    obtain ⟨n, hn, e⟩ := g m
    exact ⟨n0 + n, by omega, m, n, rfl, e⟩
  · rintro m ⟨k, n, rfl, e⟩
    rw [h0] at e
    exact ⟨_, steps_seq trans e0 e⟩

/-- **If some word of the signal ends in a halt, the machine halts.** -/
theorem halts_of_signal_break (l : Nat → List Nat) (h0 : l 0 = L1) (k : Nat)
    (h : ∀ i, i < k → Wd (sig i).1 (l i) (some (l (i + 1)))) (hb : Wd (sig k).1 (l k) none) : HaltsFromBlank := by
  have g : ∀ i, i ≤ k → l i ≠ [] ∧ Go init (At i (l i)) := by
    intro i
    induction i with
    | zero => intro _; rw [h0]; exact ⟨by decide, round_80⟩
    | succ i ih =>
      intro hi
      obtain ⟨n, g⟩ := ih (by omega)
      exact ⟨(h i (by omega)).ne n, g.andThen (At.step n (h i (by omega)))⟩
  obtain ⟨n, g⟩ := g k (Nat.le_refl k)
  exact g.halts (rounds_halt (by simp [n]) (signal_step k n hb))

/-- One period of the signal: 160 words with 10,072 moves in all, and 1,950 new blocks. -/
theorem signal_size : (List.range 160).foldl (fun a i => (a.1 + (sig (76 + i)).1.length, a.2 + (sig (76 + i)).2.length))
    (0, 0) = (10072, 1950) := by native_decide

end H45336
