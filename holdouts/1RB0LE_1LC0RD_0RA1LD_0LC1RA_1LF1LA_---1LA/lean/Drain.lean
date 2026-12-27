import BlocksLast

/-!
# 1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA: what the drain part of a round costs

The second part of the middle of a round starts when A reads `1 0` for the first time.  From one such moment to the
next the word `L` left of the head changes by the closed form `ex (img false L)` (`event_go`), and a measure of `L`
(its length, plus a bounded table `Ftab` of its 7 cells next to the blocks) pays for every block taken and for every
bounce (`measure_le`): 9 for a block, 3 for a bounce, 1 for a cell.  Hence `drain_bound`.
-/

namespace H30875

open TM

/-! ## Runs of the program `run` -/

/-- From one configuration of `run` to another. -/
def Go (k : Nat) (L R : List Bool) (q : St) (k' : Nat) (L' R' : List Bool) (q' : St) : Prop :=
  ∃ n, ∀ f, run (f + n) k L R q = run f k' L' R' q'

theorem Go.trans {k L R q k₁ L₁ R₁ q₁ k₂ L₂ R₂ q₂} (h₁ : Go k L R q k₁ L₁ R₁ q₁) (h₂ : Go k₁ L₁ R₁ q₁ k₂ L₂ R₂ q₂) :
    Go k L R q k₂ L₂ R₂ q₂ := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exact ⟨b + a, fun f => by rw [← Nat.add_assoc, ha, hb]⟩

theorem Go.of (n : Nat) {k L R q k' L' R' q'} (h : ∀ f, run (f + n) k L R q = run f k' L' R' q') :
    Go k L R q k' L' R' q' := ⟨n, h⟩

/-- Once there is a result, more steps do not change it. -/
theorem run_mono : ∀ f k L R q, run f k L R q ≠ .out → run (f + 1) k L R q = run f k L R q := by
  intro f
  induction f with
  | zero => intro k L R q h; exact absurd rfl h
  | succ f ih =>
    intro k L R q
    unfold run
    generalize R.headD false = b
    generalize R.tail = Q
    cases q <;> cases b <;> simp only [] <;>
      first
        | exact ih k _ _ _
        | exact fun _ => rfl
        | exact fun _ => trivial
        | (cases L with
            | cons c L' => exact ih k L' _ _
            | nil =>
              first
                | (cases k with
                    | zero => exact fun _ => rfl
                    | succ k => exact ih k _ _ _)
                | exact ih k _ _ _)
        | (by_cases h : (!Q.headD false && (blk L).isSome) = true
           · rw [ite_eq_left h, ite_eq_left h]; exact fun _ => rfl
           · rw [ite_eq_right h, ite_eq_right h]
             cases L with
             | cons c L' => exact ih k L' _ _
             | nil => exact ih k _ _ _)

theorem run_mono_add (n : Nat) : ∀ f k L R q, run f k L R q ≠ .out → run (f + n) k L R q = run f k L R q := by
  induction n with
  | zero => intro f k L R q _; rfl
  | succ n ih =>
    intro f k L R q h
    rw [← Nat.add_assoc, run_mono _ _ _ _ _ (by rw [ih _ _ _ _ _ h]; exact h), ih _ _ _ _ _ h]

/-- With `F` steps in hand, either they do not suffice, or they can be split along a `Go`. -/
theorem run_split {n : Nat} {k L R q k' L' R' q'} (h : ∀ f, run (f + n) k L R q = run f k' L' R' q') (F : Nat) :
    run F k L R q = .out ∨ ∃ f, F = f + n ∧ run F k L R q = run f k' L' R' q' := by
  by_cases hF : n ≤ F
  · exact Or.inr ⟨F - n, by omega, by rw [← h (F - n), Nat.sub_add_cancel hF]⟩
  · left
    cases hr : run F k L R q with
    | out => rfl
    | _ =>
      have h0 := h 0
      have h1 := run_mono_add (n - F) F k L R q (by rw [hr]; intro h; cases h)
      rw [show F + (n - F) = 0 + n by omega, h0, hr] at h1
      cases h1

/-! ## One passage to the left and back

`img s L` is what `L` has become when the head, having entered it from the right, is back at its right end; `s` says
whether E (or F) enters it (`false`) or A (`true`). -/

def img : Bool → List Bool → List Bool
  | false, [] => [false]
  | true, [] => [true, false, true]
  | s, true :: L => s :: img (!s) L
  | false, false :: L => true :: img false L
  | true, false :: L => true :: L

/-- Blocks taken by the passage. -/
def imgU : Bool → List Bool → Nat
  | false, [] => 0
  | true, [] => 1
  | s, true :: L => imgU (!s) L
  | false, false :: L => imgU false L
  | true, false :: _ => 0

/-- Bounces in the passage. -/
def imgB : Bool → List Bool → Nat
  | false, [] => 1
  | true, [] => 0
  | s, true :: L => imgB (!s) L
  | false, false :: L => imgB false L
  | true, false :: _ => 0

/-- No two zeros side by side. -/
def nz : List Bool → Bool
  | false :: false :: _ => false
  | _ :: L => nz L
  | [] => true

theorem nz_tail {c : Bool} {L : List Bool} (h : nz (c :: L) = true) : nz L = true := by
  cases c with
  | true => exact h
  | false => cases L with
    | nil => rfl
    | cons d L => cases d with
      | true => exact h
      | false => cases h

/-- The state in which the head leaves to the right again. -/
def outSt : List Bool → St
  | false :: _ => .A
  | _ => .D

theorem img_len (L : List Bool) : ∀ s, (img s L).length = L.length + 3 * imgU s L + imgB s L := by
  induction L with
  | nil => intro s; cases s <;> rfl
  | cons c L ih =>
    intro s
    cases c <;> cases s <;> simp [img, imgU, imgB, ih] <;> omega

/-- E enters `L` (or bounces if there is none). -/
def entE (k : Nat) (L X : List Bool) (k' : Nat) (L' R' : List Bool) (q' : St) : Prop :=
  match L with
  | c :: r => Go k r (c :: X) .E k' L' R' q'
  | [] => Go k [false] X .D k' L' R' q'

/-- F enters `L` (or bounces if there is none). -/
def entF (k : Nat) (L X : List Bool) (k' : Nat) (L' R' : List Bool) (q' : St) : Prop :=
  match L with
  | c :: r => Go k r (c :: X) .F k' L' R' q'
  | [] => Go k [false] X .D k' L' R' q'

/-- A enters `L` (or a block if there is none). -/
def entA (k : Nat) (L X : List Bool) (k' : Nat) (L' R' : List Bool) (q' : St) : Prop :=
  match L with
  | c :: r => Go k r (c :: X) .A k' L' R' q'
  | [] => Go (k - 1) [true, false] (true :: X) .A k' L' R' q'

/-- A over a 0, or D with a 0 behind it: the same outcome. -/
theorem fix0 (k : Nat) (L X : List Bool) (L₀ : List Bool) (h : outSt L₀ = .D → ∃ w, L = false :: w) :
    Go k L (false :: X) (outSt L₀) k (true :: L) X .B := by
  cases ho : outSt L₀ with
  | A => exact Go.of 1 (fun _ => rfl)
  | D =>
    obtain ⟨w, rfl⟩ := h ho
    exact Go.of 3 (fun _ => rfl)
  | _ => cases L₀ with
    | nil => cases ho
    | cons c _ => cases c <;> cases ho

theorem img_false_head {L : List Bool} (h : outSt L = .D) : ∃ w, img false L = false :: w := by
  cases L with
  | nil => exact ⟨_, rfl⟩
  | cons c L => cases c with
    | true => exact ⟨_, rfl⟩
    | false => cases h

/-- **The passage.** -/
theorem passage : ∀ L : List Bool, nz L = true →
    (∀ k X, 1 ≤ k → entE k L X (k - imgU false L) (img false L) X (outSt L)) ∧
    (∀ k X, 1 ≤ k → entA k L (true :: X) (k - imgU true L) (img true L) (true :: X) .B) ∧
    (∀ k X, 1 ≤ k → outSt L = .D → entF k L X (k - imgU false L) (img false L) X .D) := by
  intro L
  induction L with
  | nil =>
    intro _
    refine ⟨fun k X _ => ⟨0, fun _ => rfl⟩, fun k X hk => ?_, fun k X _ _ => ⟨0, fun _ => rfl⟩⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact Go.of 7 (fun _ => rfl)
  | cons c r ih =>
    intro h
    obtain ⟨ihE, ihA, ihF⟩ := ih (nz_tail h)
    cases c with
    | true =>
      refine ⟨?_, ?_, ?_⟩
      · -- E over a 1, then A
        intro k X hk
        have h1 := ihA k X hk
        have s1 : Go k r (true :: X) .E (k - imgU true r) (img true r) (true :: X) .B := by
          cases r with
          | nil =>
            obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
            exact (Go.of 1 (fun _ => rfl)).trans h1
          | cons d r => exact (Go.of 1 (fun _ => rfl)).trans h1
        exact s1.trans (Go.of 1 (fun _ => rfl))
      · -- A over a 1, then E
        intro k X hk
        have h1 := ihE k (false :: true :: X) hk
        have s1 : Go k r (true :: true :: X) .A (k - imgU false r) (img false r) (false :: true :: X) (outSt r) := by
          cases r with
          | nil => exact (Go.of 1 (fun _ => rfl)).trans h1
          | cons d r => exact (Go.of 1 (fun _ => rfl)).trans h1
        exact s1.trans (fix0 _ _ _ _ img_false_head)
      · -- F over a 1, then A
        intro k X hk _
        have h1 := ihA k X hk
        have s1 : Go k r (true :: X) .F (k - imgU true r) (img true r) (true :: X) .B := by
          cases r with
          | nil =>
            obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
            exact (Go.of 1 (fun _ => rfl)).trans h1
          | cons d r => exact (Go.of 1 (fun _ => rfl)).trans h1
        exact s1.trans (Go.of 1 (fun _ => rfl))
    | false =>
      refine ⟨?_, ?_, fun k X _ h => by cases h⟩
      · -- E over a 0, then F
        intro k X hk
        cases r with
        | nil => exact Go.of 2 (fun _ => rfl)
        | cons d r =>
          cases d with
          | false => cases h
          | true =>
            exact ((Go.of 1 (fun _ => rfl)).trans (ihF k (true :: X) hk rfl)).trans (Go.of 1 (fun _ => rfl))
      · intro k X _
        exact Go.of 1 (fun _ => rfl)

theorem img_nz : ∀ (L : List Bool) (s : Bool), nz L = true → nz (img s L) = true ∧ (s = true → ∃ w, img s L = true :: w) := by
  intro L
  induction L with
  | nil =>
    intro s _
    cases s
    · exact ⟨rfl, fun h => by cases h⟩
    · exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩
  | cons c r ih =>
    intro s h
    have ht := nz_tail h
    cases c <;> cases s
    · exact ⟨(ih false ht).1, fun h => by cases h⟩
    · exact ⟨ht, fun _ => ⟨_, rfl⟩⟩
    · obtain ⟨h1, h2⟩ := ih true ht
      obtain ⟨w, hw⟩ := h2 rfl
      refine ⟨?_, fun h => by cases h⟩
      show nz (false :: img true r) = true
      rw [hw] at h1 ⊢; exact h1
    · exact ⟨(ih false ht).1, fun _ => ⟨_, rfl⟩⟩

/-! ## The way back over `01 01 ... 01` -/

/-- What is left of `Q` when C enters it from the right and A next reads a 1. -/
def ex : List Bool → List Bool
  | [] => [true, true, false]
  | true :: Q => true :: Q
  | [false] => [true, false]
  | false :: _ :: Q => ex Q

/-- Blocks taken by it. -/
def exU : List Bool → Nat
  | [] => 1
  | true :: _ => 0
  | [false] => 1
  | false :: _ :: Q => exU Q

theorem ex_go : ∀ (n : Nat) (Q : List Bool), Q.length ≤ n → nz Q = true → ∀ k X, 1 ≤ k →
    (X.headD false = false ∧ X ≠ [] ∨ ∃ w, Q = false :: w) →
    ∃ X', Go k Q (true :: X) .C (k - exU Q) (ex Q) (true :: false :: X') .A ∧
      X'.length + 1 + (ex Q).length = Q.length + X.length + 3 * exU Q ∧ nz (ex Q) = true ∧ ∃ w, ex Q = true :: w := by
  intro n
  induction n with
  | zero =>
    intro Q hQ _ k X hk hX
    cases Q with
    | cons _ _ => cases hQ
    | nil =>
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rcases hX with ⟨h1, h2⟩ | ⟨w, hw⟩
      · cases X with
        | nil => exact absurd rfl h2
        | cons c X =>
          simp only [List.headD_cons] at h1
          subst h1
          exact ⟨X, Go.of 2 (fun _ => rfl), by simp [ex, exU], rfl, _, rfl⟩
      · cases hw
  | succ n ih =>
    intro Q hQ hnz k X hk hX
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    match Q, hQ, hnz, hX with
    | [], _, _, hX =>
      rcases hX with ⟨h1, h2⟩ | ⟨w, hw⟩
      · cases X with
        | nil => exact absurd rfl h2
        | cons c X =>
          simp only [List.headD_cons] at h1
          subst h1
          exact ⟨X, Go.of 2 (fun _ => rfl), by simp [ex, exU], rfl, _, rfl⟩
      · cases hw
    | true :: Q, _, hnz, hX =>
      rcases hX with ⟨h1, h2⟩ | ⟨w, hw⟩
      · cases X with
        | nil => exact absurd rfl h2
        | cons c X =>
          simp only [List.headD_cons] at h1
          subst h1
          exact ⟨X, Go.of 2 (fun _ => rfl), by simp [ex, exU]; omega, hnz, _, rfl⟩
      · cases hw
    | [false], _, _, _ =>
      exact ⟨true :: X, Go.of 4 (fun _ => rfl), by simp [ex, exU]; omega, rfl, _, rfl⟩
    | false :: false :: Q, _, hnz, _ => cases hnz
    | false :: true :: Q, hQ, hnz, _ =>
      obtain ⟨X', h1, h2, h3, h4⟩ := ih Q (by simp at hQ; omega) (nz_tail (nz_tail hnz)) (k + 1) (false :: true :: X) hk
        (Or.inl ⟨rfl, by simp⟩)
      refine ⟨X', (Go.of 2 (fun _ => rfl)).trans h1, ?_, h3, h4⟩
      simp only [List.length_cons] at h2 ⊢
      simp only [ex, exU]; omega

/-! ## From one `A> 1 0` to the next -/

/-- The word left of the head at the next `A> 1 0`. -/
def ev (L : List Bool) : List Bool := ex (img false L)

/-- Blocks taken on the way. -/
def evU (L : List Bool) : Nat := imgU false L + exU (img false L)

theorem img_nonempty (L : List Bool) : ∀ s, img s L ≠ [] := by
  cases L with
  | nil => intro s; cases s <;> simp [img]
  | cons c L => intro s; cases c <;> cases s <;> simp [img]

theorem event_go (k : Nat) (P R : List Bool) (h : nz (true :: P) = true) (hb : blk (true :: P) = none)
    (hk : 1 + imgU false (true :: P) ≤ k) :
    ∃ X n, (∀ f, run (f + (n + 1)) k (true :: P) (true :: false :: R) .A =
        run f (k - evU (true :: P)) (ev (true :: P)) (true :: false :: X) .A) ∧
      X.length + (ev (true :: P)).length =
        P.length + 1 + R.length + 3 * evU (true :: P) + imgB false (true :: P) ∧
      nz (ev (true :: P)) = true ∧ ∃ w, ev (true :: P) = true :: w := by
  have h1 : Go k P (true :: false :: false :: R) .E _ _ _ _ := (passage (true :: P) h).1 k (false :: false :: R) (by omega)
  have h2 := fix0 (k - imgU false (true :: P)) (img false (true :: P)) (false :: R) (true :: P) img_false_head
  have h3 : Go (k - imgU false (true :: P)) (true :: img false (true :: P)) (false :: R) .B
      (k - imgU false (true :: P)) (img false (true :: P)) (true :: true :: R) .C := Go.of 1 (fun _ => rfl)
  obtain ⟨X, h4, h5, h6, h7⟩ := ex_go _ (img false (true :: P)) (Nat.le_refl _) (img_nz _ _ h).1
    (k - imgU false (true :: P)) (true :: R) (by omega) (Or.inr ⟨_, rfl⟩)
  obtain ⟨n, hn⟩ := ((h1.trans h2).trans h3).trans h4
  refine ⟨X, n, fun f => ?_, ?_, h6, h7⟩
  · rw [ev, evU, ← Nat.sub_sub, ← hn f, ← Nat.add_assoc]
    show (if _ then _ else _) = _
    rw [ite_eq_right (by rw [hb]; simp)]; rfl
  · have := img_len (true :: P) false
    rw [ev, evU]
    simp only [List.length_cons] at this h5 ⊢
    omega

/-! ## The measure -/

/-- A word of at most 7 cells as a number (a leading 1, then the cells). -/
def code (L : List Bool) : Nat := L.foldl (fun n c => 2 * n + c.toNat) 1

/-- The part of the measure that depends on the 7 cells next to the blocks (`py/drain_measure.py`). -/
def table : List Nat :=
  [0, 0, 0, 8, 0, 0, 0, 10, 0, 0, 0, 0, 0, 6, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 12, 0, 8, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 0, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 12,
   0, 8, 0, 0, 0, 0, 0, 6, 0, 18, 0, 0, 0, 6, 0, 10, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 10, 0, 10, 0, 14, 0, 0, 0, 0, 0, 6, 0,
   18, 0, 0, 2, 10, 0, 14, 6, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 14, 0, 0,
   10, 10, 0, 10, 2, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 14, 0, 14, 2, 14, 0, 0, 0, 0, 0, 6, 0, 18, 0, 0, 6, 10,
   0, 14, 6, 18]

def Ftab (L : List Bool) : Nat := table.getD (code (L.drop (L.length - 7))) 0

/-- Two more for a word that ends in `11` at the head. -/
def Gtop : List Bool → Nat
  | true :: true :: _ => 2
  | _ => 0

/-- The measure: the length and a bounded term. -/
def meas (L : List Bool) : Nat := L.length + Gtop L + Ftab L

/-- All words of `n` cells. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun w => [true :: w, false :: w]

theorem mem_words : ∀ L : List Bool, L ∈ words L.length
  | [] => List.mem_singleton.2 rfl
  | c :: L => by
    rw [List.length_cons, words, List.mem_flatMap]
    exact ⟨L, mem_words L, by cases c <;> simp⟩

theorem Ftab_cons (c : Bool) (L : List Bool) (h : 7 ≤ L.length) : Ftab (c :: L) = Ftab L := by
  rw [Ftab, Ftab, List.length_cons, show L.length + 1 - 7 = (L.length - 7) + 1 by omega, List.drop_succ_cons]

def tabOK (L : List Bool) : Bool :=
  !nz L || [false, true].all fun s => decide (Ftab (img s L) + 12 * imgU s L + 4 * imgB s L ≤ Ftab L + 4)

theorem tab7 : (words 7).all tabOK = true := by decide +kernel

/-- The table pays for the passage. -/
theorem tab_le : ∀ L : List Bool, 7 ≤ L.length → nz L = true → ∀ s,
    Ftab (img s L) + 12 * imgU s L + 4 * imgB s L ≤ Ftab L + 4 := by
  intro L
  induction L with
  | nil => intro h; cases h
  | cons c r ih =>
    intro hl hn s
    by_cases h7 : 7 ≤ r.length
    · have hr : ∀ s, 7 ≤ (img s r).length := fun s => by rw [img_len]; omega
      have i := ih h7 (nz_tail hn)
      rw [Ftab_cons _ _ h7]
      cases c <;> cases s <;> simp only [img, imgU, imgB]
      · rw [Ftab_cons _ _ (hr _)]; exact i false
      · rw [Ftab_cons _ _ h7]; omega
      · rw [Ftab_cons _ _ (hr _)]; exact i true
      · rw [Ftab_cons _ _ (hr _)]; exact i false
    · have h := List.all_eq_true.1 tab7 (c :: r) (by
        have := mem_words (c :: r)
        rwa [show (c :: r).length = 7 by simp at hl ⊢; omega] at this)
      rw [tabOK, hn] at h
      simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at h
      exact of_decide_eq_true (h s (by cases s <;> simp))

/-- The measure pays for the way to the next `A> 1 0`: 9 for a block, 3 for a bounce. -/
def Pays (L : List Bool) : Prop :=
  meas (ev L) + 9 * evU L + 3 * imgB false L ≤ meas L ∨
    ev L = [true, true, false] ∧ 1 ≤ evU L ∧ 9 * (evU L - 1) + 3 * imgB false L ≤ meas L

instance (L : List Bool) : Decidable (Pays L) := by unfold Pays; infer_instance

def smallOK (L : List Bool) : Bool := !nz L || !L.headD false || (blk L).isSome || decide (Pays L)

theorem small_ok : ((List.range 12).all fun n => (words n).all smallOK) = true := by decide +kernel

theorem pays_small (P : List Bool) (hl : P.length ≤ 10) (hn : nz (true :: P) = true) (hb : blk (true :: P) = none) :
    Pays (true :: P) := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 small_ok (true :: P).length (List.mem_range.2 (by simp; omega)))
    _ (mem_words _)
  rw [smallOK, hn, hb] at h
  simpa using h

theorem blk_len : ∀ (L : List Bool) (j : Nat), blk L = some j → L.length = 3 * j
  | [], j, h => by cases h; rfl
  | true :: true :: false :: L, j, h => by
    rw [blk] at h
    cases hL : blk L with
    | none => rw [hL] at h; cases h
    | some i =>
      rw [hL] at h; cases h
      have := blk_len L i hL
      simp only [List.length_cons]; omega
  | false :: _, _, h => by cases h
  | [true], _, h => by cases h
  | true :: false :: _, _, h => by cases h
  | [true, true], _, h => by cases h
  | true :: true :: true :: _, _, h => by cases h

theorem Gtop_le (L : List Bool) : Gtop L ≤ 2 := by
  match L with
  | true :: true :: _ => exact Nat.le_refl _
  | [] => exact Nat.zero_le _
  | [true] => exact Nat.zero_le _
  | false :: _ => exact Nat.zero_le _
  | true :: false :: _ => exact Nat.zero_le _

theorem pays_large : ∀ (n : Nat) (P : List Bool), P.length ≤ n → 9 ≤ P.length → nz (true :: P) = true → Pays (true :: P) := by
  intro n
  induction n with
  | zero => intro P h1 h2; omega
  | succ n ih =>
    intro P h1 h2 hn
    by_cases hs : P.length ≤ 10
    · refine pays_small P hs hn ?_
      cases hb : blk (true :: P) with
      | none => rfl
      | some j => have := blk_len _ _ hb; simp only [List.length_cons] at this; omega
    · match P, h1, h2, hn, hs with
      | false :: false :: Q, _, _, hn, _ => cases hn
      | [false], _, h2, _, _ => simp at h2
      | [true], _, h2, _, _ => simp at h2
      | [true, false], _, h2, _, _ => simp at h2
      | false :: true :: Q, h1, h2, hn, hs =>
        left
        simp only [List.length_cons] at h1 h2 hs
        have e : ev (true :: false :: true :: Q) = true :: Q := rfl
        have u : evU (true :: false :: true :: Q) = 0 := rfl
        have b : imgB false (true :: false :: true :: Q) = 0 := rfl
        have g : Gtop (true :: false :: true :: Q) = 0 := rfl
        rw [e, u, b, meas, meas, g, Ftab_cons true (false :: true :: Q) (by simp; omega),
          Ftab_cons false (true :: Q) (by simp; omega)]
        have := Gtop_le (true :: Q)
        simp only [List.length_cons]; omega
      | true :: false :: r, h1, h2, hn, hs =>
        left
        simp only [List.length_cons] at h1 h2 hs
        have e : ev (true :: true :: false :: r) = true :: img false r := rfl
        have u : evU (true :: true :: false :: r) = imgU false r := rfl
        have b : imgB false (true :: true :: false :: r) = imgB false r := rfl
        have nr : nz r = true := nz_tail (nz_tail (nz_tail hn))
        have g : Gtop (true :: true :: false :: r) = 2 := rfl
        have g' : Gtop (true :: img false r) = 0 := by
          match r, hn with
          | [], _ => rfl
          | true :: _, _ => rfl
          | false :: _, hn => cases hn
        have t := tab_le r (by omega) nr false
        have l := img_len r false
        rw [e, u, b, meas, meas, g, g', Ftab_cons true (img false r) (by omega),
          Ftab_cons true (true :: false :: r) (by simp; omega), Ftab_cons true (false :: r) (by simp; omega),
          Ftab_cons false r (by omega)]
        simp only [List.length_cons]; omega
      | true :: true :: r, h1, h2, hn, hs =>
        simp only [List.length_cons] at h1 h2 hs
        have i := ih r (by omega) (by omega) (nz_tail (nz_tail hn))
        have e : ev (true :: true :: true :: r) = ev (true :: r) := rfl
        have u : evU (true :: true :: true :: r) = evU (true :: r) := rfl
        have b : imgB false (true :: true :: true :: r) = imgB false (true :: r) := rfl
        have m : meas (true :: r) ≤ meas (true :: true :: true :: r) := by
          have := Gtop_le (true :: r)
          rw [meas, meas, Ftab_cons true (true :: true :: r) (by simp; omega), Ftab_cons true (true :: r) (by simp; omega)]
          show _ ≤ _ + 2 + _
          simp only [List.length_cons]; omega
        rw [Pays, e, u, b]
        rcases i with i | ⟨i1, i2, i3⟩
        · exact Or.inl (Nat.le_trans i m)
        · exact Or.inr ⟨i1, i2, Nat.le_trans i3 m⟩

theorem pays (P : List Bool) (hn : nz (true :: P) = true) (hb : blk (true :: P) = none) : Pays (true :: P) := by
  by_cases h : P.length ≤ 10
  · exact pays_small P h hn hb
  · exact pays_large _ P (Nat.le_refl _) (by omega) hn

theorem evU_pos {P : List Bool} : imgU false (true :: P) ≤ evU (true :: P) := Nat.le_add_right _ _

theorem exU_le : ∀ (n : Nat) (Q : List Bool), Q.length ≤ n → exU Q ≤ 1 := by
  intro n
  induction n with
  | zero => intro Q h; cases Q with | nil => exact Nat.le_refl _ | cons _ _ => cases h
  | succ n ih =>
    intro Q h
    match Q, h with
    | [], _ => exact Nat.le_refl _
    | true :: _, _ => exact Nat.zero_le _
    | [false], _ => exact Nat.le_refl _
    | false :: _ :: Q, h => exact ih Q (by simp at h; omega)

/-- **What the drain costs.**  From `A> 1 0 R` over `k` blocks and a word `L` without two zeros side by side, with
`9 k ≥ meas L + 18`: the program ends (if it ends) at `A> 1 0 R'` with `J` blocks, `9 k ≤ 9 J + meas L`, and
`R'` is at most `meas L / 3` cells longer than `L` and `R` together. -/
theorem drain_bound : ∀ (F k : Nat) (P R : List Bool), nz (true :: P) = true → meas (true :: P) + 18 ≤ 9 * k →
    run F k (true :: P) (true :: false :: R) .A = .out ∨ ∃ J R', run F k (true :: P) (true :: false :: R) .A = .done J R' ∧
      9 * k ≤ 9 * J + meas (true :: P) ∧ 3 * R'.length ≤ 3 * (P.length + 1) + 3 * R.length + meas (true :: P) := by
  intro F
  induction F using Nat.strongRecOn with
  | ind F ih =>
    intro k P R hn hk
    cases hb : blk (true :: P) with
    | some j =>
      cases F with
      | zero => exact Or.inl rfl
      | succ F =>
        right
        refine ⟨k + j, R, ?_, by omega, by omega⟩
        show (if _ then _ else _) = _
        rw [hb]; rfl
    | none =>
      have hp := pays P hn hb
      have hu : imgU false (true :: P) ≤ evU (true :: P) := evU_pos
      have hk2 : 1 + imgU false (true :: P) ≤ k ∧ 9 * evU (true :: P) ≤ meas (true :: P) + 9 := by
        rcases hp with h | ⟨_, h1, h2⟩ <;> omega
      obtain ⟨X, n, hrun, hlen, hn', w, hw⟩ := event_go k P R hn hb hk2.1
      rcases run_split hrun F with h | ⟨f, hf, h⟩
      · exact Or.inl h
      · rw [h]
        rcases hp with hp | ⟨he, h1, h2⟩
        · rw [hw] at hn' hp hlen ⊢
          rcases ih f (by omega) (k - evU (true :: P)) w X hn' (by omega) with h | ⟨J, R', h3, h4, h5⟩
          · exact Or.inl h
          · refine Or.inr ⟨J, R', h3, by omega, ?_⟩
            simp only [List.length_cons] at hlen
            omega
        · rw [he] at hlen ⊢
          cases f with
          | zero => exact Or.inl rfl
          | succ f =>
            refine Or.inr ⟨k - evU (true :: P) + 1, X, rfl, by omega, ?_⟩
            simp only [List.length_cons, List.length_nil] at hlen
            omega

end H30875
