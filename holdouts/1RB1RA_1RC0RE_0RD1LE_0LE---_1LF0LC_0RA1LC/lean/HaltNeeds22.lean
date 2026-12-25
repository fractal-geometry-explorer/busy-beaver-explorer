import Machine

/-!
# The machine never halts if its word never holds two neighbouring 2s

At the left end of every trip the tape is a word `c :: M` of numbers: `1^(c+1) 0` left of the head, then `1^u 0` for each
entry `u` of `M`, then blank, with B on the first cell of `M` (DeepMind's stack reduction, `py/stack.py`).

* `trip` computes the next word, and `trip_run` proves from the transition table that the machine really gets there.
* `Ok M` says that no even entry stands directly before a `0` and that no `0` stands directly before a `2`.
  `trip_ok`: if `Ok M` holds and `M` has no `2 2`, the trip does not halt and the next word is `Ok` again.
* `not_halts_of_no22` and `blank_not_halts_of_no22`: if no word of the run holds `2 2`, the machine never halts.

Whether the run from blank tape ever makes a `2 2` is open.
-/

namespace H23160

open TM

/-! ## The word map -/

/-- What a run entry `a` leaves behind when E enters it from the right. -/
def left : Nat → List Nat
  | 0 => [1]
  | 1 => [2]
  | a + 2 => left a ++ [1]

/-- Add `k` to the first entry. -/
def bump (k : Nat) : List Nat → List Nat
  | [] => []
  | b :: t => (b + k) :: t

/-- A run entry `x` passed from right to left by F, with `w` to its right. -/
def put : Nat → List Nat → List Nat
  | 0, w => w
  | 1, w => bump 3 w
  | x + 2, w => left x ++ bump 2 w

/-- The next word: `trip c M` for the word `c :: M`; `none` when the trip halts. -/
def trip (x : Nat) : List Nat → Option (List Nat)
  | [] => some (put (x + 1) [1])
  | [0] => some (put (x + 1) [1])
  | [0, 0] => some (put (x + 1) [1])
  | 0 :: 0 :: 0 :: r => some (put (x + 1) (1 :: r))
  | 0 :: 0 :: (_ + 1) :: _ => none
  | 0 :: (q + 1) :: r => some (left (x + 1) ++ (q + 1) :: r)
  | [1] => (trip 1 []).map (put x)
  | 1 :: u :: r => (trip (u + 1) r).map (put x)
  | (q + 2) :: r => some (put x (1 :: q :: r))

/-! ## The machine makes that trip -/

/-- Runs of ones closed by a zero, left of the head, nearest first. -/
def encL : List Nat → Tape
  | [] => blank
  | a :: L => rep (a + 1) [true] (cons false (encL L))

/-- Runs of ones closed by a zero, from the head on. -/
def encM : List Nat → Tape
  | [] => blank
  | u :: M => rep u [true] (cons false (encM M))

/-- B on the first cell of `M`. -/
def cB (L M : List Nat) : Config := ⟨encL L, encM M, .B⟩
/-- State `q` on the last cell of the nearest run on the left. -/
def cL (q : St) (L M : List Nat) : Config := ⟨tail (encL L), cons (encL L 0) (encM M), q⟩

/-- `c` leads to `c'` in some number of steps. -/
def Run (c c' : Config) : Prop := ∃ n, steps n c = some c'

theorem Run.trans {a b c : Config} (h₁ : Run a b) (h₂ : Run b c) : Run a c := by
  obtain ⟨n, h₁⟩ := h₁; obtain ⟨m, h₂⟩ := h₂
  exact ⟨n + m, steps_seq H23160.trans h₁ h₂⟩

/-- A crosses a run of ones. -/
theorem a_ones (n : Nat) (L R : Tape) : steps n ⟨L, rep n [true] R, .A⟩ = some ⟨rep n [true] L, R, .A⟩ := by
  have h := cross_r trans (s := 1) (q := .A) (u := []) (w := [true]) (v := [true]) (fun _ _ => rfl) n L R
  exact steps_congr trans (by omega) h

theorem run_stop (x q : Nat) (L r : List Nat) : Run (cB (x :: L) ((q + 2) :: r)) (cL .F (x :: L) (1 :: q :: r)) := ⟨5, rfl⟩

theorem run_zero (x q : Nat) (L r : List Nat) :
    Run (cB (x :: L) (0 :: (q + 1) :: r)) (cL .E ((x + 1) :: L) ((q + 1) :: r)) := ⟨2, rfl⟩

theorem run_zeros (x : Nat) (L r : List Nat) :
    Run (cB (x :: L) (0 :: 0 :: 0 :: r)) (cL .F ((x + 1) :: L) (1 :: r)) := ⟨4, rfl⟩

theorem run_pair (u : Nat) (L r : List Nat) : Run (cB L (1 :: u :: r)) (cB ((u + 1) :: L) r) := by
  have h₁ : steps 4 (cB L (1 :: u :: r))
      = some ⟨cons true (cons false (encL L)), rep u [true] (cons false (encM r)), .A⟩ := rfl
  have h₂ := steps_seq trans h₁ (a_ones u _ _)
  have h₃ : steps 1 ⟨rep u [true] (cons true (cons false (encL L))), cons false (encM r), .A⟩
      = some ⟨cons true (rep u [true] (cons true (cons false (encL L)))), encM r, .B⟩ := rfl
  refine ⟨_, (steps_seq trans h₂ h₃).trans ?_⟩
  have e : rep u [true] (cons true (cons false (encL L))) = rep (u + 1) [true] (cons false (encL L)) :=
    rep_app_comm u [true] _
  rw [e]; rfl

theorem run_end (c : Nat) (t : List Nat) : ∃ n, steps (n + 1) (cL .F [] (c :: t)) = some (cB [c] t) := by
  have h₁ : steps 1 (cL .F [] (c :: t)) = some ⟨cons false blank, rep c [true] (cons false (encM t)), .A⟩ := rfl
  have h₂ := steps_seq trans h₁ (a_ones c _ _)
  have h₃ : steps 1 ⟨rep c [true] (cons false blank), cons false (encM t), .A⟩
      = some ⟨cons true (rep c [true] (cons false blank)), encM t, .B⟩ := rfl
  exact ⟨1 + c, (steps_congr trans (by omega) (steps_seq trans h₂ h₃))⟩

theorem run_left : ∀ (a : Nat) (L M : List Nat), Run (cL .E (a :: L) M) (cL .F L (left a ++ M))
  | 0, _, _ => ⟨4, rfl⟩
  | 1, _, _ => ⟨3, rfl⟩
  | a + 2, L, M => by
    have h : Run (cL .E ((a + 2) :: L) M) (cL .E (a :: L) (1 :: M)) := ⟨2, rfl⟩
    have := h.trans (run_left a L (1 :: M))
    simpa [left] using this

theorem run_put : ∀ (x b : Nat) (L t : List Nat), 1 ≤ x →
    Run (cL .F (x :: L) (b :: t)) (cL .F L (put x (b :: t)))
  | 1, _, _, _, _ => ⟨3, rfl⟩
  | x + 2, b, L, t, _ => by
    have h : Run (cL .F ((x + 2) :: L) (b :: t)) (cL .E (x :: L) ((b + 2) :: t)) := ⟨2, rfl⟩
    exact h.trans (run_left x L _)

theorem encM_nil₁ : encM [0] = encM [] := cons_false_blank
theorem encM_one : encM [1] = encM [1, 0] := by
  show cons true (cons false blank) = cons true (cons false (cons false blank))
  rw [cons_false_blank, cons_false_blank]
theorem encM_nil₂ : encM [0, 0] = encM [] := by
  show cons false (cons false blank) = blank
  rw [cons_false_blank, cons_false_blank]
theorem encM_nil₃ : encM [0, 0, 0] = encM [] := by
  show cons false (cons false (cons false blank)) = blank
  rw [cons_false_blank, cons_false_blank, cons_false_blank]

theorem left_ne : ∀ a, left a ≠ []
  | 0 => by simp [left]
  | 1 => by simp [left]
  | a + 2 => by simp [left]

theorem put_ne (x b : Nat) (t : List Nat) : put x (b :: t) ≠ [] := by
  match x with
  | 0 => simp [put]
  | 1 => simp [put, bump]
  | x + 2 => simp [put, bump]

/-- From the word with run entries `x :: L` on the left, the machine sweeps right, turns, and comes back past `x`. -/
theorem trip_sweep : ∀ (M : List Nat) (x : Nat) (L w : List Nat), 1 ≤ x → trip x M = some w →
    w ≠ [] ∧ Run (cB (x :: L) M) (cL .F L w) := by
  intro M x
  fun_induction trip x M with
  | case1 x =>
    intro L w hx h; cases h
    refine ⟨put_ne _ _ _, ?_⟩
    have := (run_zeros x L []).trans (run_put (x + 1) 1 L [] (by omega))
    rwa [show cB (x :: L) [0, 0, 0] = cB (x :: L) [] by simp only [cB, encM_nil₃]] at this
  | case2 x =>
    intro L w hx h; cases h
    refine ⟨put_ne _ _ _, ?_⟩
    have := (run_zeros x L []).trans (run_put (x + 1) 1 L [] (by omega))
    rwa [show cB (x :: L) [0, 0, 0] = cB (x :: L) [0] by simp only [cB, encM_nil₃, encM_nil₁]] at this
  | case3 x =>
    intro L w hx h; cases h
    refine ⟨put_ne _ _ _, ?_⟩
    have := (run_zeros x L []).trans (run_put (x + 1) 1 L [] (by omega))
    rwa [show cB (x :: L) [0, 0, 0] = cB (x :: L) [0, 0] by simp only [cB, encM_nil₃, encM_nil₂]] at this
  | case4 x r =>
    intro L w hx h; cases h
    exact ⟨put_ne _ _ _, (run_zeros x L r).trans (run_put (x + 1) 1 L r (by omega))⟩
  | case5 => intro L w hx h; cases h
  | case6 x q r =>
    intro L w hx h; cases h
    exact ⟨by simp, (run_zero x q L r).trans (run_left (x + 1) L _)⟩
  | case7 x ih =>
    intro L w hx h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    obtain ⟨hne, hr⟩ := ih (x :: L) v (by omega) hv
    match v, hne with
    | b :: t, _ =>
      refine ⟨put_ne _ _ _, ?_⟩
      have h₁ := run_pair 0 (x :: L) []
      rw [show cB (x :: L) [1, 0] = cB (x :: L) [1] by simp only [cB, encM_one]] at h₁
      exact (h₁.trans hr).trans (run_put x b L t hx)
  | case8 x u r ih =>
    intro L w hx h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    obtain ⟨hne, hr⟩ := ih (x :: L) v (by omega) hv
    match v, hne with
    | b :: t, _ => exact ⟨put_ne _ _ _, ((run_pair u (x :: L) r).trans hr).trans (run_put x b L t hx)⟩
  | case9 x q r =>
    intro L w hx h; cases h
    exact ⟨put_ne _ _ _, (run_stop x q L r).trans (run_put x 1 L _ hx)⟩

/-- One trip of the machine: from the word `c :: M` to the word `trip c M`, in at least one step. -/
theorem trip_run {c b : Nat} {M t : List Nat} (hc : 1 ≤ c) (h : trip c M = some (b :: t)) :
    ∃ n, steps (n + 1) (cB [c] M) = some (cB [b] t) := by
  obtain ⟨_, n, hn⟩ := trip_sweep M c [] (b :: t) hc h
  obtain ⟨m, hm⟩ := run_end b t
  exact ⟨n + m, steps_congr trans (by omega) (steps_seq trans hn hm)⟩

/-! ## The local condition -/

/-- `a` may stand directly before `b`: an entry before a `0` is odd, and a `0` does not stand before a `2`. -/
def Fits (a b : Nat) : Prop := (b = 0 → a % 2 = 1) ∧ (a = 0 → b ≠ 2)

/-- Every two neighbours of the word fit. -/
def Ok : List Nat → Prop
  | a :: b :: t => Fits a b ∧ Ok (b :: t)
  | _ => True

/-- The word holds two neighbouring `2`s. -/
def Has22 : List Nat → Prop
  | a :: b :: t => (a = 2 ∧ b = 2) ∨ Has22 (b :: t)
  | _ => False

/-- A word that starts with a positive entry not followed by a `0`, and fits from its second entry on. -/
def Good (w : List Nat) : Prop := ∃ b t, w = b :: t ∧ 1 ≤ b ∧ t.head? ≠ some 0 ∧ Ok t

theorem ok_tail {a : Nat} {t : List Nat} (h : Ok (a :: t)) : Ok t := by
  match t, h with
  | [], _ => trivial
  | _ :: _, h => exact h.2

theorem no22_tail {a : Nat} {t : List Nat} (h : ¬ Has22 (a :: t)) : ¬ Has22 t := by
  match t, h with
  | [], _ => exact id
  | _ :: _, h => exact fun h' => h (.inr h')

theorem ok_cons_pos {a b : Nat} {t : List Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : Ok (b :: t)) : Ok (a :: b :: t) :=
  ⟨⟨fun h0 => by omega, fun h0 => by omega⟩, h⟩

theorem Good.ok_bump {w : List Nat} (k : Nat) (h : Good w) : Ok (bump k w) := by
  obtain ⟨b, t, rfl, hb, h0, ht⟩ := h
  match t, h0, ht with
  | [], _, _ => trivial
  | d :: t, h0, ht => exact ok_cons_pos (by omega) (by simp at h0; omega) ht

/-- Entries left behind by E in front of a word that fits and starts with a positive entry. -/
theorem good_left : ∀ (a b : Nat) (t : List Nat), 1 ≤ b → Ok (b :: t) → Good (left a ++ b :: t)
  | 0, b, t, hb, h => ⟨1, b :: t, rfl, by omega, by simp; omega, h⟩
  | 1, b, t, hb, h => ⟨2, b :: t, rfl, by omega, by simp; omega, h⟩
  | a + 2, b, t, hb, h => by
    have := good_left a 1 (b :: t) (by omega) (ok_cons_pos (by omega) hb h)
    simpa [left] using this

theorem good_put {x : Nat} {w : List Nat} (hx : 1 ≤ x) (h : Good w) : Good (put x w) := by
  match x with
  | 1 =>
    obtain ⟨b, t, rfl, hb, h0, ht⟩ := h
    exact ⟨b + 3, t, rfl, by omega, h0, ht⟩
  | x + 2 =>
    have hk := h.ok_bump 2
    obtain ⟨b, t, rfl, hb, h0, ht⟩ := h
    exact good_left x (b + 2) t (by omega) hk

theorem good_one : Good [1] := ⟨1, [], rfl, by omega, by simp, trivial⟩

/-- What is left of a stop: `q` in place of `q + 2` still fits what follows, unless that was `2 2`. -/
theorem ok_stop {q : Nat} {r : List Nat} (h : Ok ((q + 2) :: r)) (h22 : ¬ Has22 ((q + 2) :: r)) : Ok (q :: r) := by
  match r, h, h22 with
  | [], _, _ => trivial
  | d :: r, h, h22 =>
    refine ⟨⟨fun hd => ?_, fun hq hd => h22 (.inl ⟨by omega, hd⟩)⟩, h.2⟩
    have := h.1.1 hd; omega

theorem trip_good : ∀ (M : List Nat) (x : Nat), 1 ≤ x → Ok M → ¬ Has22 M → (x = 1 → M.head? ≠ some 2) →
    ∃ w, trip x M = some w ∧ Good w := by
  intro M x
  fun_induction trip x M with
  | case1 x | case2 x | case3 x => intro _ _ _ _; exact ⟨_, rfl, good_put (by omega) good_one⟩
  | case4 x r => intro _ hok _ _; have := hok.1.1 rfl; omega
  | case5 x q r => intro _ hok _ _; have := hok.1.1 rfl; omega
  | case6 x q r => intro _ hok _ _; exact ⟨_, rfl, good_left _ _ _ (by omega) hok.2⟩
  | case7 x ih =>
    intro hx _ _ _
    obtain ⟨w, hw, hg⟩ := ih (by omega) trivial id (by simp)
    exact ⟨put x w, by simp [hw], good_put hx hg⟩
  | case8 x u r ih =>
    intro hx hok h22 _
    have hur := ok_tail hok
    obtain ⟨w, hw, hg⟩ := ih (by omega) (ok_tail hur) (no22_tail (no22_tail h22)) (by
      intro hu
      match r, hur with
      | [], _ => simp
      | d :: r, hur => have := hur.1.2 (by omega); simpa using this)
    exact ⟨put x w, by simp [hw], good_put hx hg⟩
  | case9 x q r =>
    intro hx hok h22 h2
    have hq := ok_stop hok h22
    refine ⟨_, rfl, ?_⟩
    match x with
    | 1 =>
      have : q ≠ 0 := by have := h2 rfl; simpa using this
      exact ⟨4, q :: r, rfl, by omega, by simpa using this, hq⟩
    | x + 2 =>
      exact good_left x 3 (q :: r) (by omega) ⟨⟨fun _ => rfl, fun h => by omega⟩, hq⟩

/-- **One trip.** If `M` fits and holds no `2 2`, the trip from `c :: M` does not halt, and the next word fits again. -/
theorem trip_ok {c : Nat} {M : List Nat} (hc : 1 ≤ c) (hok : Ok M) (h22 : ¬ Has22 M) :
    ∃ b t, trip c M = some (b :: t) ∧ 1 ≤ b ∧ Ok t := by
  by_cases h : c = 1 ∧ M.head? = some 2
  · obtain ⟨rfl, h2⟩ := h
    match M, h2, hok, h22 with
    | 2 :: r, _, hok, h22 => exact ⟨4, 0 :: r, rfl, by omega, ok_stop hok h22⟩
  · obtain ⟨w, hw, b, t, rfl, hb, _, ht⟩ := trip_good M c hc hok h22 (fun h1 h2 => h ⟨h1, h2⟩)
    exact ⟨b, t, hw, hb, ht⟩

/-! ## The run -/

/-- The word after `n` trips; `none` once a trip halts. -/
def words (c : Nat) (M : List Nat) : Nat → Option (List Nat)
  | 0 => some (c :: M)
  | n + 1 => match words c M n with
    | some (b :: t) => trip b t
    | _ => none

theorem words_ok {c : Nat} {M : List Nat} (hc : 1 ≤ c) (hok : Ok M)
    (H : ∀ n b t, words c M n = some (b :: t) → ¬ Has22 t) :
    ∀ n, ∃ b t, words c M n = some (b :: t) ∧ 1 ≤ b ∧ Ok t ∧ ∃ m, n ≤ m ∧ steps m (cB [c] M) = some (cB [b] t)
  | 0 => ⟨c, M, rfl, hc, hok, 0, Nat.le_refl _, rfl⟩
  | n + 1 => by
    obtain ⟨b, t, hw, hb, ht, m, hm, hs⟩ := words_ok hc hok H n
    obtain ⟨b', t', h', hb', ht'⟩ := trip_ok hb ht (H n b t hw)
    obtain ⟨k, hk⟩ := trip_run hb h'
    exact ⟨b', t', by simp [words, hw, h'], hb', ht', m + (k + 1), by omega, steps_seq trans hs hk⟩

/-- If no word of the run holds `2 2`, every number of steps is defined. -/
theorem steps_of_no22 {c : Nat} {M : List Nat} (hc : 1 ≤ c) (hok : Ok M)
    (H : ∀ n b t, words c M n = some (b :: t) → ¬ Has22 t) (n : Nat) : ∃ c', steps n (cB [c] M) = some c' := by
  obtain ⟨b, t, _, _, _, m, hm, hs⟩ := words_ok hc hok H n
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  exact steps_le trans hs

/-- **If no word of the run holds `2 2` (its first entry aside), the machine never halts**, from every word that fits. -/
theorem not_halts_of_no22 {c : Nat} {M : List Nat} (hc : 1 ≤ c) (hok : Ok M)
    (H : ∀ n b t, words c M n = some (b :: t) → ¬ Has22 t) : ¬ Halts trans (cB [c] M) :=
  not_halts_of_forall trans (steps_of_no22 hc hok H)

/-- After 29 steps from blank tape the word is `2 1 3`. -/
theorem blank_start : steps 29 init = some (cB [2] [1, 3]) := by
  have h := blank_reaches trans (c := ⟨[true, true, true, false],
    [true, false, true, true, true, false], .B⟩) (q := .A) (n := 29) (by decide +kernel)
  refine h.trans ?_
  simp only [FCfg.toCfg, cB, app, encL, encM, rep, cons_false_blank]

/-- **If no word of the blank-tape run holds `2 2` (its first entry aside), the machine never halts from blank tape.** -/
theorem blank_not_halts_of_no22 (H : ∀ n b t, words 2 [1, 3] n = some (b :: t) → ¬ Has22 t) : ¬ HaltsFromBlank := by
  refine not_halts_of_forall trans fun n => ?_
  by_cases hn : n ≤ 29
  · obtain ⟨k, hk⟩ : ∃ k, 29 = n + k := ⟨29 - n, by omega⟩
    exact steps_le trans (steps_congr trans hk blank_start)
  · obtain ⟨k, rfl⟩ : ∃ k, n = 29 + k := ⟨n - 29, by omega⟩
    obtain ⟨c, hs⟩ := steps_of_no22 (c := 2) (M := [1, 3]) (by omega) ⟨⟨fun h => by omega, fun h => by omega⟩, trivial⟩ H k
    exact ⟨c, steps_seq trans blank_start hs⟩

end H23160
