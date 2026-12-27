import Signal

/-!
# How many steps a round takes

A lower bound for the steps of a round of `ListRec.lean`.  `evc` is the block-by-block rule `ev` with the steps made
in the blocks it looks at.  In round `n` the word `Phi` crosses `n` pairs of 3s, and each pair costs the same number of
steps (`pair_cost`), so `m` rounds from round `n` on take at least `pairCost * (n + (n + 1) + ... + (n + m - 1))` steps
(`rounds_count`).  Steps made anywhere else are not counted.
-/

namespace H45336

open TM

/-- `c` reaches `d` in `n` steps or more. -/
def GoN (n : Nat) (c d : Config) : Prop := ∃ m, n ≤ m ∧ steps m c = some d

theorem GoN.andThen {m n : Nat} {a b c : Config} (h : GoN m a b) (k : GoN n b c) : GoN (m + n) a c := by
  obtain ⟨x, hx, h⟩ := h; obtain ⟨y, hy, k⟩ := k
  exact ⟨x + y, by omega, steps_seq trans h k⟩

theorem GoN.mono {m n : Nat} {a b : Config} (h : GoN n a b) (hm : m ≤ n) : GoN m a b := by
  obtain ⟨x, hx, h⟩ := h; exact ⟨x, by omega, h⟩

theorem Go.toN {a b : Config} (h : Go a b) : GoN 0 a b := by
  obtain ⟨n, _, h⟩ := h; exact ⟨n, by omega, h⟩

/-- `Res` for a turn that ends, with its steps. -/
def ResN (n : Nat) (f : Tape → Config) (L : List Nat) : Prop := ∀ R, GoN n (f R) (Dc L (rep 3 [true] R))

/-- `Do` for a move that ends, with its steps. -/
def DoN (n : Nat) (a : Op) (L L' : List Nat) : Prop :=
  L ≠ [] ∧ L' ≠ [] ∧
    match a with
    | .s => ResN n (fun R => Dc (inc 1 L) (cons false R)) L'
    | .h => ResN n (fun R => Dc (3 :: L) (cons false R)) L'
    | .p k => L' = inc k L ∧ n = 0

/-- A word of moves that ends, with its steps. -/
def WdN : List Op → List Nat → Nat → List Nat → Prop
  | [], L, n, L' => L' = L ∧ n = 0
  | a :: w, L, n, L' => ∃ L1 n1 n2, DoN n1 a L L1 ∧ WdN w L1 n2 L' ∧ n = n1 + n2

theorem Do.toN {a : Op} {L L' : List Nat} (h : Do a L (some L')) : DoN 0 a L L' := by
  refine ⟨h.1, h.2.1 _ rfl, ?_⟩
  cases a with
  | s => exact fun R => (h.2.2 R).toN
  | h => exact fun R => (h.2.2 R).toN
  | p k => exact ⟨by simpa using h.2.2, rfl⟩

theorem Wd.toN {w : List Op} {L L' : List Nat} (h : Wd w L (some L')) : WdN w L 0 L' := by
  induction w generalizing L with
  | nil => exact ⟨by simpa [Wd] using h, rfl⟩
  | cons a w ih =>
    rcases h with ⟨_, e⟩ | ⟨L1, h, k⟩
    · cases e
    · exact ⟨L1, 0, 0, h.toN, ih k, rfl⟩

theorem WdN.append {v w : List Op} {L L' : List Nat} {n : Nat} (h : WdN (v ++ w) L n L') :
    ∃ L1 n1 n2, WdN v L n1 L1 ∧ WdN w L1 n2 L' ∧ n = n1 + n2 := by
  induction v generalizing L n with
  | nil => exact ⟨L, 0, n, ⟨rfl, rfl⟩, h, by omega⟩
  | cons a v ih =>
    obtain ⟨L1, n1, n2, h, k, rfl⟩ := h
    obtain ⟨L2, m1, m2, h2, l, rfl⟩ := ih k
    exact ⟨L2, n1 + m1, m2, ⟨L1, n1, m1, h, h2, rfl⟩, l, by omega⟩

theorem WdN.ne {w : List Op} {L L' : List Nat} {n : Nat} (h : WdN w L n L') (hL : L ≠ []) : L' ≠ [] := by
  induction w generalizing L n with
  | nil => obtain ⟨rfl, _⟩ := h; exact hL
  | cons a w ih => obtain ⟨L1, _, _, h, k, _⟩ := h; exact ih k h.2.1

theorem Wd.join {v w : List Op} {L L1 : List Nat} {o : Option (List Nat)} (h : Wd v L (some L1)) (k : Wd w L1 o) :
    Wd (v ++ w) L o := by
  induction v generalizing L with
  | nil => obtain rfl : L1 = L := by simpa [Wd] using h
           exact k
  | cons a v ih =>
    rcases h with ⟨_, e⟩ | ⟨L2, h, m⟩
    · cases e
    · exact .inr ⟨L2, h, ih m⟩

theorem pw_add (m n : Nat) : pw (m + n) = pw m ++ pw n := by
  induction m with
  | zero => simp [pw]
  | succ m ih => rw [show m + 1 + n = (m + n) + 1 by omega]; simp [pw, ih]

mutual
/-- `ev` with the steps made in the blocks `W`. -/
def evc : Nat → Op → List Nat → Option (List Op × List Nat × Nat)
  | 0, _, _ => none
  | _ + 1, a, [] => some ([a], [], 0)
  | _ + 1, .p k, j :: W => some ([], (j + k) :: W, 0)
  | f + 1, .s, 2 :: W => evc f .h W
  | f + 1, .s, (k + 3) :: W => (evcA f 2 k W).map fun x => (x.1, x.2.1, 6 + x.2.2)
  | f + 1, .h, (k + 1) :: W => (evcA f 3 k W).map fun x => (x.1, x.2.1, 9 + x.2.2)
  | _ + 1, _, _ => none
def evcA : Nat → Nat → Nat → List Nat → Option (List Op × List Nat × Nat)
  | 0, _, _, _ => none
  | f + 1, r, 0, W => (evc f (.p (1 + r)) W).map fun x => (x.1, x.2.1, 10 + x.2.2)
  | f + 1, r, 1, W => (evc f (.p 1) W).map fun x => (x.1, r :: x.2.1, 12 + x.2.2)
  | f + 1, r, z + 2, W =>
    match evc f .s W with
    | none => none
    | some (v, X, n) => (evcL f r z X).map fun y => (v ++ y.1, y.2.1, z + 6 + n + y.2.2)
def evcL : Nat → Nat → Nat → List Nat → Option (List Op × List Nat × Nat)
  | 0, _, _, _ => none
  | _ + 1, r, 0, X => some ([], (3 + r) :: X, 16)
  | _ + 1, r, 1, X => some ([], r :: 3 :: X, 17)
  | f + 1, r, z + 2, X =>
    match evc f .h X with
    | none => none
    | some (v, Y, n) => (evcL f r z Y).map fun y => (v ++ y.1, y.2.1, 10 + n + y.2.2)
end

theorem ResN.pre {m n : Nat} {f g : Tape → Config} {L : List Nat} (h : ∀ R, GoN m (f R) (g R)) (k : ResN n g L) :
    ResN (m + n) f L := fun R => (h R).andThen (k R)

theorem A_oneN {r : Nat} (hr : Tl r) {L : List Nat} (hL : L ≠ []) : ResN 10 (Ak r 0 L) (inc (1 + r) L) := by
  obtain ⟨j, M, rfl⟩ := List.exists_cons_of_ne_nil hL
  intro R
  rcases hr with rfl | rfl
  · exact ⟨0 + 2 + 8, by omega, steps_seq trans (erase 0 (E (j :: M)) (tl 2 R)) rfl⟩
  · exact ⟨0 + 2 + 11, by omega, steps_seq trans (erase 0 (E (j :: M)) (tl 3 R)) rfl⟩

theorem A_twoN {r : Nat} (hr : Tl r) {L : List Nat} (hL : L ≠ []) : ResN 12 (Ak r 1 L) (r :: inc 1 L) := by
  obtain ⟨j, M, rfl⟩ := List.exists_cons_of_ne_nil hL
  intro R
  rcases hr with rfl | rfl
  · exact ⟨1 + 2 + 9, by omega, steps_seq trans (erase 1 (E (j :: M)) (tl 2 R)) rfl⟩
  · exact ⟨1 + 2 + 12, by omega, steps_seq trans (erase 1 (E (j :: M)) (tl 3 R)) rfl⟩

theorem A_bigN (r z : Nat) {L : List Nat} (hL : L ≠ []) (R : Tape) :
    GoN (z + 6) (Ak r (z + 2) L R) (Dc (inc 1 L) (cons false (rep z [false] (tl r R)))) := by
  obtain ⟨j, M, rfl⟩ := List.exists_cons_of_ne_nil hL
  exact ⟨z + 2 + 2 + 2, by omega, steps_seq trans (erase (z + 2) (E (j :: M)) (tl r R)) rfl⟩

/-- **The counted block-by-block rule is right.** -/
theorem evc_sound_all (f : Nat) :
    (∀ a W w W' c, evc f a W = some (w, W', c) → ∀ L n L', L ≠ [] → WdN w L n L' → DoN (c + n) a (W ++ L) (W' ++ L')) ∧
    (∀ r k W w W' c, Tl r → evcA f r k W = some (w, W', c) → ∀ L n L', L ≠ [] → WdN w L n L' →
      ResN (c + n) (Ak r k (W ++ L)) (W' ++ L')) ∧
    (∀ r z W w W' c, Tl r → evcL f r z W = some (w, W', c) → ∀ L n L', L ≠ [] → WdN w L n L' →
      ResN (c + n) (fun R => Dc (W ++ L) (rep 3 [true] (rep z [false] (tl r R)))) (W' ++ L')) := by
  induction f with
  | zero => exact ⟨fun _ _ _ _ _ h => by simp [evc] at h, fun _ _ _ _ _ _ _ h => by simp [evcA] at h,
      fun _ _ _ _ _ _ _ h => by simp [evcL] at h⟩
  | succ f ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro a W w W' c h L n L' hL hw
      have hn : W' ++ L' ≠ [] := by simp [hw.ne hL]
      cases W with
      | nil =>
        simp only [evc, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨L1, n1, n2, h, ⟨rfl, rfl⟩, rfl⟩ := hw
        simpa using h
      | cons j W =>
        cases a with
        | p k =>
          simp only [evc, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨rfl, rfl⟩ := hw
          exact ⟨by simp, hn, rfl, rfl⟩
        | s =>
          match j, h with
          | 0, h => simp [evc] at h
          | 1, h => simp [evc] at h
          | 2, h =>
            simp only [evc] at h
            exact ⟨by simp, hn, (i1 _ _ _ _ _ h L n L' hL hw).2.2⟩
          | k + 3, h =>
            simp only [evc, Option.map_eq_some_iff, Prod.mk.injEq] at h
            obtain ⟨⟨w, X, c⟩, h9, rfl, rfl, rfl⟩ := h
            refine ⟨by simp, hn, ?_⟩
            rw [Nat.add_assoc]
            exact ResN.pre (g := Ak 2 k (W ++ L)) (fun R => ⟨6, by omega, rfl⟩) (i2 _ _ _ _ _ _ (.inl rfl) h9 L n L' hL hw)
        | h =>
          match j, h with
          | 0, h => simp [evc] at h
          | k + 1, h =>
            simp only [evc, Option.map_eq_some_iff, Prod.mk.injEq] at h
            obtain ⟨⟨w, X, c⟩, h9, rfl, rfl, rfl⟩ := h
            refine ⟨by simp, hn, ?_⟩
            rw [Nat.add_assoc]
            exact ResN.pre (g := Ak 3 k (W ++ L)) (fun R => ⟨9, by omega, rfl⟩) (i2 _ _ _ _ _ _ (.inr rfl) h9 L n L' hL hw)
    · intro r k W w W' c hr h L n L' hL hw
      have hne : W ++ L ≠ [] := by simp [hL]
      match k, h with
      | 0, h =>
        simp only [evcA, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨w, X, c⟩, h9, rfl, rfl, rfl⟩ := h
        obtain ⟨_, _, e, e'⟩ := i1 _ _ _ _ _ h9 L n L' hL hw
        rw [e, show 10 + c + n = 10 by omega]; exact A_oneN hr hne
      | 1, h =>
        simp only [evcA, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨w, X, c⟩, h9, rfl, rfl, rfl⟩ := h
        obtain ⟨_, _, e, e'⟩ := i1 _ _ _ _ _ h9 L n L' hL hw
        rw [List.cons_append, e, show 12 + c + n = 12 by omega]; exact A_twoN hr hne
      | z + 2, h =>
        simp only [evcA] at h
        split at h
        · cases h
        · rename_i v X n0 hv
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨⟨v', Y, c⟩, h0, rfl, rfl, rfl⟩ := h
          obtain ⟨L1, n1, n2, h1, h2, rfl⟩ := hw.append
          have a := (i1 _ _ _ _ _ hv L n1 L1 hL h1).2.2
          have b := i3 _ _ _ _ _ _ hr h0 L1 n2 L' (h1.ne hL) h2
          intro R
          exact ((A_bigN r z hne R).andThen ((a _).andThen (b R))).mono (by simp only; omega)
    · intro r z W w W' c hr h L n L' hL hw
      match z, h with
      | 0, h =>
        simp only [evcL, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨rfl, rfl⟩ := hw
        intro R
        rcases hr with rfl | rfl
        · exact ⟨16, by omega, rfl⟩
        · exact ⟨19, by omega, rfl⟩
      | 1, h =>
        simp only [evcL, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨rfl, rfl⟩ := hw
        intro R
        rcases hr with rfl | rfl
        · exact ⟨17, by omega, rfl⟩
        · exact ⟨20, by omega, rfl⟩
      | z + 2, h =>
        simp only [evcL] at h
        split at h
        · cases h
        · rename_i v X n0 hv
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨⟨v', Y, c⟩, h0, rfl, rfl, rfl⟩ := h
          obtain ⟨L1, n1, n2, h1, h2, rfl⟩ := hw.append
          have a := (i1 _ _ _ _ _ hv L n1 L1 hL h1).2.2
          have b := i3 _ _ _ _ _ _ hr h0 L1 n2 L' (h1.ne hL) h2
          intro R
          have g : GoN 10 (Dc (W ++ L) (rep 3 [true] (rep (z + 2) [false] (tl r R))))
              (Dc (3 :: (W ++ L)) (cons false (rep z [false] (tl r R)))) := ⟨10, by omega, rfl⟩
          exact (g.andThen ((a _).andThen (b R))).mono (by simp only; omega)

theorem evc_sound {f : Nat} {a : Op} {W W' : List Nat} {w : List Op} {c : Nat} (h : evc f a W = some (w, W', c))
    {L L' : List Nat} {n : Nat} (hL : L ≠ []) (hw : WdN w L n L') : DoN (c + n) a (W ++ L) (W' ++ L') :=
  (evc_sound_all f).1 _ _ _ _ _ h L n L' hL hw

/-- `evW` with steps. -/
def evcW (f : Nat) : List Op → List Nat → Option (List Op × List Nat × Nat)
  | [], W => some ([], W, 0)
  | a :: w, W =>
    match evc f a W with
    | none => none
    | some (v, X, n) => (evcW f w X).map fun y => (v ++ y.1, y.2.1, n + y.2.2)

theorem evcW_sound {f : Nat} {u : List Op} {W W' : List Nat} {w : List Op} {c : Nat}
    (h : evcW f u W = some (w, W', c)) {L L' : List Nat} {n : Nat} (hL : L ≠ []) (hw : WdN w L n L') :
    WdN u (W ++ L) (c + n) (W' ++ L') := by
  induction u generalizing W w L c n with
  | nil =>
    simp only [evcW, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨rfl, rfl⟩
  | cons a u ih =>
    simp only [evcW] at h
    split at h
    · cases h
    · rename_i v X m hv
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨v', Y, c⟩, h0, rfl, rfl, rfl⟩ := h
      obtain ⟨L1, n1, n2, h1, h2, rfl⟩ := hw.append
      exact ⟨X ++ L1, m + n1, c + n2, evc_sound hv hL h1, ih h0 (h1.ne hL) h2, by simp only; omega⟩

/-! ## Rounds -/

/-- The steps one pair of 3s costs in a round, at least. -/
def pairCost : Nat := 183

theorem pair_cost : evcW 30 Phi [3, 3] = some (Phi, [3, 3], pairCost) := by decide +kernel

theorem lattice_count (n : Nat) {L L' : List Nat} (hL : L ≠ []) (h : Wd Phi L (some L')) :
    WdN Phi (threes n L) (pairCost * n) (threes n L') := by
  induction n with
  | zero => exact h.toN
  | succ n ih =>
    have := evcW_sound pair_cost (threes_ne hL) ih
    rwa [show pairCost + pairCost * n = pairCost * (n + 1) by rw [Nat.mul_succ]; omega] at this

theorem core_count : ∃ K1 c, evc 60 .h K = some (Phi, K1, c) ∧ ev 60 .h K = some (Phi, K1) := by
  have h : (evc 60 .h K).map (fun x => (x.1, x.2.1)) = some (Phi, [3, 3, 6, 3, 3, 6, 6, 6, 3, 3, 4, 7, 5, 6, 3, 3]) := by
    decide +kernel
  obtain ⟨⟨w, X, c⟩, h, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  exact ⟨_, c, h, by decide +kernel⟩

/-- Round `n` takes at least `pairCost * n` steps. -/
theorem split_count (n : Nat) {L L' : List Nat} (hL : L ≠ []) (h : Wd Phi L (some L')) :
    GoN (pairCost * n) (Settled n L) (Settled (n + 1) L') := by
  obtain ⟨K1, c, h1, h1'⟩ := core_count
  obtain ⟨K1', K2, K3, h1'', h2, h3, h4⟩ := core_turns
  obtain rfl : K1 = K1' := by rw [h1'] at h1''; simpa using h1''
  have t := lattice_count n hL h
  have m := t.ne (threes_ne hL)
  have a := (evc_sound h1 (threes_ne hL) t).2.2 blank
  have b := cross_three (K1 ++ threes n L') blank
  simp only [cons_false_blank] at a b
  have r : Go (Right (K1 ++ threes n L')) (Right ((K ++ [3, 3]) ++ threes n L')) :=
    (Right.turn (ev_sound h2 m rfl)).andThen ((Right.turn (ev_sound h3 m rfl)).andThen
      (Right.turn (ev_sound h4 m rfl)))
  have e : (K ++ [3, 3]) ++ threes n L' = K ++ threes (n + 1) L' := List.append_assoc _ _ _
  rw [e] at r
  exact ((a.andThen b.toN).andThen r.toN).mono (by omega)

/-- `n + (n + 1) + ... `, `m` terms. -/
def tri : Nat → Nat → Nat
  | _, 0 => 0
  | n, m + 1 => n + tri (n + 1) m

theorem tri_eq (n m : Nat) : 2 * tri n m + m = 2 * n * m + m * m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    have := ih (n + 1)
    simp only [tri, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at this ⊢
    omega

/-- **`m` rounds from round `n` on**, with their steps. -/
theorem rounds_count {m n : Nat} {L L' : List Nat} (hL : L ≠ []) (h : Wd (pw m) L (some L')) :
    GoN (pairCost * tri n m) (Settled n L) (Settled (n + m) L') := by
  induction m generalizing n L with
  | zero =>
    obtain rfl : L' = L := by simpa [pw, Wd] using h
    exact ⟨0, by simp [tri], rfl⟩
  | succ m ih =>
    rcases Wd.append (v := Phi) (w := pw m) h with ⟨_, e⟩ | ⟨L2, h1, h2⟩
    · cases e
    · have := (split_count n hL h1).andThen (ih (n := n + 1) (h1.ne hL) h2)
      rwa [show n + 1 + m = n + (m + 1) by omega, ← Nat.mul_add] at this

/-- The first `k` words of the signal in one. -/
def flat : Nat → List Op
  | 0 => []
  | k + 1 => flat k ++ (sig k).1

/-- `32 k` rounds from round 80 on, by the first `k` words of the signal. -/
theorem flat_step (k : Nat) {L L' : List Nat} (hL : L ≠ []) (h : Wd (flat k) L (some L')) :
    Wd (pw (32 * k)) (T 0 ++ L) (some (T k ++ L')) := by
  induction k generalizing L' with
  | zero =>
    obtain rfl : L' = L := by simpa [flat, Wd] using h
    rfl
  | succ k ih =>
    rcases Wd.append (v := flat k) (w := (sig k).1) h with ⟨_, e⟩ | ⟨L1, h1, h2⟩
    · cases e
    · rw [show 32 * (k + 1) = 32 * k + 32 by omega, pw_add]
      exact (ih h1).join (signal_step k (h1.ne hL) h2)

/-- If the 59 blocks of round 80 take the first `k` words of the signal, the machine makes at least
`pairCost * (80 + 81 + ... )` steps, `32 k` terms, without a halt. -/
theorem runs_of_signal {k N : Nat} {L' : List Nat} (h : Wd (flat k) L1 (some L'))
    (hN : N ≤ pairCost * tri 80 (32 * k)) : ∃ c, steps N init = some c := by
  obtain ⟨m, hm, e⟩ := rounds_count (n := 80) (by simp [L1]) (flat_step k (by simp [L1]) h)
  obtain ⟨n0, _, e0⟩ := round_80
  have e1 := steps_seq trans e0 e
  exact steps_le trans (b := n0 + m - N) (steps_congr trans (by omega) e1)

end H45336
