import Stretch

/-!
# How a stretch of empty tokens goes away

A single wall that stands in front of a stretch is a `U`, `N w`, `G w`, `J w` with `w` at least 1, or `H`.

* `arrives`: with at most four of the empty tokens every form but `H` becomes the wall `N 0`.
* `cuts`: `N 0` takes three empty tokens every two visits and leaves `1 0 0`.
* **`stretch_gone`**: so every form but `H` leaves no four empty tokens in a row, whatever the length of the stretch and the rest of the tape.
* `H_dissolves`: `H` is gone after one visit.  It leaves three empty tokens more, and the rest of the tape is not visited.
-/

namespace H124153

open TM Piece

/-- No four empty tokens in a row. -/
def short : List Nat → Bool
  | 0 :: 0 :: 0 :: 0 :: _ => false
  | _ :: l => short l
  | [] => true

/-- What `N 0` leaves of `3 m` empty tokens. -/
def pieces100 : Nat → List Nat
  | 0 => []
  | m + 1 => 1 :: 0 :: 0 :: pieces100 m

def empty (n : Nat) : List Nat := List.replicate n 0

theorem cuts {X : Nat → Tape} (hX : ∀ i, Next (X i) (X (i + 1))) : ∀ m i : Nat,
    Nexts (2 * m) (ahead 0 (app (tT (empty (3 * m))) (X i))) (app (tT (pieces100 m)) (ahead 0 (X (i + m))))
  | 0, _ => .zero _
  | m + 1, i => by
    have h := (crash 0 (next_tokens (empty (3 * m)) (hX i))).trans (nexts_tokens [1, 0, 0] (cuts hX m (i + 1)))
    have e : 2 + 2 * m = 2 * (m + 1) := by omega
    have e' : i + 1 + m = i + (m + 1) := by omega
    rw [e, e'] at h
    exact h

/-- What the forms leave until they are `N 0`, and how many empty tokens they take for it. -/
def arrival : Piece → Option (List Nat × Nat)
  | U => some ([0, 1], 4)
  | N 0 => some ([], 0)
  | N (w + 1) => some ([0, w + 1], 2)
  | G 0 => some ([0, 0], 0)
  | G (w + 1) => some ([0, 0, 0, w + 1], 2)
  | J (w + 1) => some ([w + 1, 0, 0, 0], 1)
  | J 0 => none
  | H => none
  | tok _ => none

theorem arrives {X : Nat → Tape} (hX : ∀ i, Next (X i) (X (i + 1))) {p : Piece} {l : List Nat} {c : Nat} (h : arrival p = some (l, c)) :
    ∃ k j, Nexts k (p.on (app (tT (empty c)) (X 0))) (app (tT l) (ahead 0 (X j))) := by
  match p, h with
  | U, h => cases h; exact ⟨1, 2, .one (meet_empty 0 0 0 (hX 0) (hX 1))⟩
  | N 0, h => cases h; exact ⟨0, 0, .zero _⟩
  | N (w + 1), h => cases h; exact ⟨1, 1, .one (stay_ahead w 0 (hX 0))⟩
  | G 0, h => cases h; exact ⟨1, 0, .one (mirror 0 (X 0))⟩
  | G (w + 1), h =>
    cases h
    exact ⟨2, 1, .succ (mirror (w + 1) _) (nexts_tokens [0, 0] (.one (stay_ahead w 0 (hX 0))))⟩
  | J (w + 1), h =>
    cases h
    have h1 : Next (wallJ (w + 1) (app (tk 0) (X 0))) (app (tT [w + 1, 0]) (mirrored 0 (X 0))) := by
      have h := next_J 0 (w + 1) (.zero (app wall (app [true, false] (X 0))))
      simp only [tT, List.append_nil, ← app_app]
      exact h
    have h2 := nexts_tokens [w + 1, 0] (.one (mirror 0 (X 0)))
    rw [app_app, ← tT_append] at h2
    exact ⟨2, 0, .succ h1 h2⟩

theorem short_pieces : ∀ m, short (pieces100 m) = true
  | 0 => rfl
  | m + 1 => by
    cases m with
    | zero => rfl
    | succ m => exact short_pieces (m + 1)

theorem short_arrival {p : Piece} {l : List Nat} {c : Nat} (h : arrival p = some (l, c)) (m : Nat) : short (l ++ pieces100 m) = true := by
  have s := short_pieces m
  match p, h with
  | U, h => cases h; cases m <;> exact s
  | N 0, h => cases h; exact s
  | N (w + 1), h => cases h; cases m <;> exact s
  | G 0, h => cases h; cases m <;> exact s
  | G (w + 1), h => cases h; cases m <;> exact s
  | J (w + 1), h => cases h; cases m <;> exact s

/-- **A stretch goes away.**  `c` is at most 4, and `m` is as large as one likes. -/
theorem stretch_gone {X : Nat → Tape} (hX : ∀ i, Next (X i) (X (i + 1))) {p : Piece} {l : List Nat} {c : Nat} (h : arrival p = some (l, c)) (m : Nat) :
    short (l ++ pieces100 m) = true ∧
      ∃ k j, Nexts k (p.on (app (tT (empty c)) (app (tT (empty (3 * m))) (X 0)))) (app (tT l) (app (tT (pieces100 m)) (ahead 0 (X j)))) := by
  refine ⟨short_arrival h m, ?_⟩
  obtain ⟨k, j, h1⟩ := arrives (X := fun i => app (tT (empty (3 * m))) (X i)) (fun i => next_tokens _ (hX i)) h
  exact ⟨_, _, h1.trans (nexts_tokens l (cuts hX m j))⟩

theorem H_word : alone 50 1 ([H], 0) = some ([tok 0, tok 0, tok 0], 0) := by decide +kernel

/-- `H` dissolves at once, whatever follows. -/
theorem H_dissolves {X : Nat → Tape} (hX : ∀ i, Next (X i) (X (i + 1))) : Nexts 1 (app wallH (X 0)) (app (tT [0, 0, 0]) (X 0)) :=
  group_alone hX 50 1 H_word

#print axioms stretch_gone
#print axioms H_dissolves

end H124153
