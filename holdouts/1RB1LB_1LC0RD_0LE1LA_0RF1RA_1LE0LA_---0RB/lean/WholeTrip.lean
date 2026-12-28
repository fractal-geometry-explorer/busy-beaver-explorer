import Trip
import Cut

/-!
# Round trips on whole tapes

`gtrip`: a round trip of the machine whose right sweep crosses runs of at least two 1s, each followed by one 0, and then does
something else (`hS`) on the rest `S` of the tape before it comes back. `steps_tr`: an ordinary trip (`Tr`, `Cut.lean`) is `trf`, in at
least `2 Q + 3` steps. `run_steps`: the same for a list of trips.
-/

namespace H696

open TM

/-- The head on the blank cell 0 of the tape `c`, blank tape on its left, state A. -/
def conf (c : Nat → Bool) : Config := ⟨blank, c, .A⟩

theorem getD_left {u v : List Bool} {k : Nat} (h : k < u.length) : (u ++ v).getD k false = u.getD k false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_right {u v : List Bool} {k : Nat} (h : u.length ≤ k) : (u ++ v).getD k false = v.getD (k - u.length) false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-! ## The round trip with any end -/

/-- The third cell of the runs followed by `1 1 b`. -/
def flG (b : Bool) : List Nat → Bool
  | [] => b
  | k :: _ => lng k

/-- What the runs become when `1 1 b` follows them. -/
def outG (b : Bool) : List Nat → List Bool
  | [] => []
  | k :: ks => blockOut k (flG b ks) ++ outG b ks

theorem sweepG {S S' : Tape} {b : Bool} {m : Nat}
    (hS : ∀ Y, ∃ n, m ≤ n ∧ steps n ⟨Y, S, .B⟩ = some (onL Y S' (sg true true b))) (ks : List Nat) : ∀ Y : Tape,
    ∃ n, 2 * span ks + m ≤ n ∧ steps n ⟨Y, app (runs ks) S, .B⟩ = some (onL Y (app (outG b ks) S') (sg true true (flG b ks))) := by
  induction ks with
  | nil => intro Y; obtain ⟨n, h1, h2⟩ := hS Y; exact ⟨n, by simpa [span] using h1, h2⟩
  | cons k ks ih =>
    intro Y
    have h1 := rrun k Y (app (runs ks) S)
    obtain ⟨n, hn, h2⟩ := ih (cons true (cons true (rep (k + 1) [false] Y)))
    have h3 := lblock k (flG b ks) Y (app (outG b ks) S')
    have e1 : app (runs (k :: ks)) S = app (run k) (app (runs ks) S) := by
      show app (run k ++ runs ks) _ = _; rw [← app_app]
    have e2 : app (blockOut k (flG b ks)) (app (outG b ks) S') = app (outG b (k :: ks)) S' := by rw [app_app]; rfl
    rw [e2] at h3
    rw [e1]
    exact ⟨_, by simp only [span]; omega, steps_seq trans (steps_seq trans h1 h2) h3⟩

theorem runs_ttb (b : Bool) (ks : List Nat) : ∃ r, runs ks ++ [true, true, b] = true :: true :: flG b ks :: r := by
  cases ks with
  | nil => exact ⟨[], rfl⟩
  | cons k ks =>
    cases k with
    | zero => exact ⟨runs ks ++ [true, true, b], rfl⟩
    | succ j =>
      exact ⟨List.replicate j true ++ [false] ++ runs ks ++ [true, true, b], by
        simp [runs, run, flG, lng, List.replicate_succ]⟩

theorem outG_ca3 (b : Bool) (ks : List Nat) : ca3 (runs ks ++ [true, true, b]) = outG b ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨r, hr⟩ := runs_ttb b ks
    show _ = blockOut k (flG b ks) ++ outG b ks
    rw [← ih, hr]
    show ca3 ((List.replicate (k + 2) true ++ [false] ++ runs ks) ++ [true, true, b]) = _
    rw [List.append_assoc, List.append_assoc, show [false] ++ (runs ks ++ [true, true, b]) =
      false :: (runs ks ++ [true, true, b]) from rfl, hr]
    match k with
    | 0 => cases flG b ks <;> rfl
    | 1 => cases flG b ks <;> rfl
    | i + 2 =>
      rw [show i + 2 + 2 = (i + 1) + 3 by omega, ca3_reps]
      show List.replicate (i + 1) true ++ ca3 (true :: true :: true :: false :: true :: true :: flG b ks :: r) =
        (List.replicate (i + 1) true ++ [false, true, true, !flG b ks]) ++ ca3 (true :: true :: flG b ks :: r)
      rw [List.append_assoc]
      cases flG b ks <;> rfl

theorem gtrip {S S' : Tape} {b : Bool} {m : Nat}
    (hS : ∀ Y, ∃ n, m ≤ n ∧ steps n ⟨Y, S, .B⟩ = some (onL Y S' (sg true true b))) (ks : List Nat) :
    ∃ n, 2 * span ks + m + 2 ≤ n ∧ steps n (conf (cons false (app (runs ks) S))) =
      some (conf (cons false (app (ca3 (false :: runs ks ++ [true, true, b])) S'))) := by
  have h0 : steps 1 (conf (cons false (app (runs ks) S))) = some ⟨cons true blank, app (runs ks) S, .B⟩ := rfl
  obtain ⟨n, hn, h1⟩ := sweepG hS ks (cons true blank)
  have h2 := lstep false true true (flG b ks) (by cases flG b ks <;> rfl) rfl blank (app (outG b ks) S')
  obtain ⟨r, hr⟩ := runs_ttb b ks
  have e : ca3 (false :: runs ks ++ [true, true, b]) = (false == flG b ks) :: outG b ks := by
    rw [← outG_ca3 b ks, List.cons_append, hr]; rfl
  rw [e]
  exact ⟨_, by omega, steps_seq trans (steps_seq trans h0 h1) h2⟩

/-! ## Every tape without `00` and `0 1 0` before cell `i` is made of runs -/

theorem to_runs : ∀ (i : Nat) (f : Nat → Bool), f 0 = false → f i = false → (∀ k, k < i → f k = false → f (k + 1) = true) →
    (∀ k, k + 2 ≤ i → f k = false → f (k + 2) = false → f (k + 1) = false) →
    ∃ ks, span ks = i ∧ ∀ k, k ≤ i → (false :: runs ks).getD k false = f k := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro f h0 hi h1 h2
    by_cases hi0 : i = 0
    · subst hi0; exact ⟨[], rfl, fun k hk => by rw [show k = 0 by omega, h0]; rfl⟩
    -- the next 0 after cell 0
    have ex : ∀ d, d ≤ i → (∃ z, 0 < z ∧ z ≤ d ∧ f z = false ∧ ∀ k, 0 < k → k < z → f k = true) ∨ (∀ k, 0 < k → k ≤ d → f k = true) := by
      intro d
      induction d with
      | zero => intro _; right; intro k a b; omega
      | succ d ihd =>
        intro hd
        rcases ihd (by omega) with ⟨z, a, b, c, e⟩ | h
        · exact Or.inl ⟨z, a, by omega, c, e⟩
        · cases hf : f (d + 1) with
          | false => exact Or.inl ⟨d + 1, by omega, by omega, hf, fun k a b => h k a (by omega)⟩
          | true =>
            right; intro k a b
            by_cases hk : k = d + 1
            · rw [hk]; exact hf
            · exact h k a (by omega)
    rcases ex i (Nat.le_refl i) with ⟨z, z0, zi, fz, hz⟩ | h
    · have z1 : z ≠ 1 := by
        intro h; have := h1 0 (by omega) h0; rw [h] at fz; rw [fz] at this; cases this
      have z2 : z ≠ 2 := by
        intro h; have a := h2 0 (by omega) h0 (by subst h; exact fz)
        have b := h1 0 (by omega) h0
        rw [a] at b; cases b
      obtain ⟨ks, e1, e2⟩ := ih (i - z) (by omega) (fun k => f (k + z)) (by show f (0 + z) = false; rw [Nat.zero_add]; exact fz)
        (by show f (i - z + z) = false; rw [show i - z + z = i by omega]; exact hi)
        (by intro k hk h; have := h1 (k + z) (by omega) h; show f (k + 1 + z) = true; rw [← this]; congr 1; omega)
        (by
          intro k hk a b
          have := h2 (k + z) (by omega) a (by rw [← b]; show f (k + z + 2) = f (k + 2 + z); congr 1; omega)
          show f (k + 1 + z) = false; rw [← this]; congr 1; omega)
      refine ⟨(z - 3) :: ks, by simp only [span]; omega, ?_⟩
      intro k hk
      have er : (false :: runs ((z - 3) :: ks)) = (false :: List.replicate (z - 1) true) ++ (false :: runs ks) := by
        simp only [runs, run]
        rw [show z - 3 + 2 = z - 1 by omega, List.append_assoc]; rfl
      rw [er]
      by_cases hkz : k < z
      · rw [getD_left (by simp; omega)]
        match k with
        | 0 => rw [h0]; rfl
        | j + 1 =>
          rw [hz (j + 1) (by omega) hkz, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt (by omega)]; rfl
      · rw [getD_right (by simp; omega)]
        have := e2 (k - z) (by omega)
        rw [show k - (false :: List.replicate (z - 1) true).length = k - z by simp; omega, this]
        show f (k - z + z) = f k
        congr 1; omega
    · exact absurd (h i (by omega) (Nat.le_refl i)) (by rw [hi]; decide)

theorem app_get (w : List Bool) (R : Tape) (k : Nat) : app w R k = if k < w.length then w.getD k false else R (k - w.length) := by
  induction w generalizing k with
  | nil => simp
  | cons a w ih =>
    match k with
    | 0 => simp
    | k + 1 =>
      show app w R k = _
      rw [ih]; simp only [List.length_cons, Nat.add_lt_add_iff_right, List.getD_cons_succ, Nat.add_sub_add_right]

/-- **A round trip on a whole tape.** Before cell `i` the tape `c` has no `00` and no lone 1. From cell `i + 1` on it is `S`, on which
the sweep comes back leaving `S'` with the state for `1 1 b`. -/
theorem steps_gen {c c' S' : Nat → Bool} {b : Bool} {i m : Nat} (h0 : c 0 = false) (hi : c i = false)
    (h1 : ∀ k, k < i → c k = false → c (k + 1) = true) (h2 : ∀ k, k + 2 ≤ i → c k = false → c (k + 2) = false → c (k + 1) = false)
    (hS : ∀ Y, ∃ n, m ≤ n ∧ steps n ⟨Y, fun k => c (k + (i + 1)), .B⟩ = some (onL Y S' (sg true true b)))
    (e0 : c' 0 = false) (el : ∀ k, k ≤ i → c' (k + 1) = (c k == if k + 3 ≤ i then c (k + 3) else if k + 3 = i + 3 then b else true))
    (er : ∀ k, c' (k + (i + 2)) = S' k) :
    ∃ n, 2 * i + m + 2 ≤ n ∧ steps n (conf c) = some (conf c') := by
  obtain ⟨ks, e1, e2⟩ := to_runs i c h0 hi h1 h2
  obtain ⟨n, hn, hs⟩ := gtrip hS ks
  have hl : (runs ks).length = i := by rw [runs_length, e1]
  have ec : cons false (app (runs ks) (fun k => c (k + (i + 1)))) = c := by
    funext k
    show app (false :: runs ks) _ k = c k
    rw [app_get]
    simp only [List.length_cons, hl]
    by_cases hk : k < i + 1
    · rw [ite_eq_left hk]; exact e2 k (by omega)
    · rw [ite_eq_right hk, show k - (i + 1) + (i + 1) = k by omega]
  have ec' : cons false (app (ca3 (false :: runs ks ++ [true, true, b])) S') = c' := by
    funext k
    match k with
    | 0 => exact e0.symm
    | k + 1 =>
      show app _ S' k = _
      have hL : (false :: runs ks ++ [true, true, b]).length = i + 4 := by simp [hl]
      rw [app_get, ca3_length, hL, show i + 4 - 3 = i + 1 by omega]
      by_cases hk : k < i + 1
      · rw [ite_eq_left hk, ca3_getD _ _ (by rw [hL]; omega), el k (by omega), List.cons_append, ← List.cons_append,
          getD_left (by simp [hl]; omega), e2 k (by omega)]
        congr 1
        by_cases h3 : k + 3 ≤ i
        · rw [ite_eq_left h3, getD_left (by simp [hl]; omega), e2 _ h3]
        · rw [ite_eq_right h3, getD_right (by simp [hl]; omega)]
          simp only [List.length_cons, hl]
          have : k + 3 - (i + 1) = 0 ∨ k + 3 - (i + 1) = 1 ∨ k + 3 - (i + 1) = 2 := by omega
          rcases this with h | h | h <;> rw [h]
          · rw [ite_eq_right (by omega)]; rfl
          · rw [ite_eq_right (by omega)]; rfl
          · rw [ite_eq_left (by omega)]; rfl
      · rw [ite_eq_right hk, ← er]; congr 1; omega
  rw [ec, ec'] at hs
  exact ⟨n, by omega, hs⟩

/-- **An ordinary trip**, in at least `2 Q + 3` steps. -/
theorem steps_tr {c : Nat → Bool} {Q : Nat} (h : Tr c Q) : ∃ n, 2 * Q + 3 ≤ n ∧ steps n (conf c) = some (conf (trf c Q)) := by
  refine steps_gen (b := false) (m := 1) (S' := cons true (fun k => c (k + (Q + 2)))) h.h0 h.q0 h.first h.lone ?_ rfl ?_ ?_
  · intro Y
    refine ⟨1, Nat.le_refl 1, ?_⟩
    show TM.steps trans 1 _ = _
    simp only [TM.steps, TM.step, Nat.zero_add, h.q1, trans]
    congr 2
    show cons (Y 0) (cons true _) = cons (Y 0) (cons true _)
    congr 2
    funext k
    show c (k + 1 + (Q + 1)) = c (k + (Q + 2))
    congr 1; omega
  · intro k hk
    simp only [trf, ext]
    rw [ite_eq_left hk]
    congr 1
    by_cases h3 : k + 3 ≤ Q
    · rw [ite_eq_left h3, ite_eq_left h3]
    · rw [ite_eq_right h3, ite_eq_right h3]
      by_cases h4 : k + 3 = Q + 3
      · rw [ite_eq_left h4]; exact decide_eq_false (by omega)
      · rw [ite_eq_right h4]; exact decide_eq_true (by omega)
  · intro k
    show trf c Q (k + (Q + 1) + 1) = _
    simp only [trf]
    rw [ite_eq_right (by omega)]
    match k with
    | 0 => rw [ite_eq_left (by omega)]; rfl
    | k + 1 => rw [ite_eq_right (by omega)]; show _ = c (k + (Q + 2)); congr 1; omega

/-- A lower bound for the steps of a list of trips, from its log. -/
def cost (R : Nat) (s : Nat) (l : List Nat) : Nat := l.foldl (fun s q => s + (2 * (q - R) + 3)) s

theorem run_steps {R B r : Nat} {c c' : Nat → Bool} {l : List Nat} (h : Run B r c c' l) (hR : r ≤ R) :
    ∀ s, ∃ n, cost R s l ≤ s + n ∧ steps n (conf c) = some (conf c') := by
  induction h with
  | nil r c => intro s; exact ⟨0, Nat.le_refl _, rfl⟩
  | @cons B r c Q c' l ht hr ih =>
    intro s
    obtain ⟨n1, a1, b1⟩ := steps_tr ht
    obtain ⟨n2, a2, b2⟩ := ih (by omega) (s + (2 * (Q + (r + 1) - R) + 3))
    exact ⟨n1 + n2, by show cost R (s + (2 * (Q + (r + 1) - R) + 3)) l ≤ _; omega, steps_seq trans b1 b2⟩

end H696
