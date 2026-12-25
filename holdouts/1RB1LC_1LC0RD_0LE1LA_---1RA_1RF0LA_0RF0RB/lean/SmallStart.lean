import FastMap

/-!
# A halt needs a round that starts with a first block of at most 5

A round starts at a frame `E [] (0 :: n :: T)`: the head is at the left end of the tape and the first block is `1^n`.
`Good` is a set of frames that contains every round start with `n` odd and at least 7 whose list is regular (`Tl`: all
gaps are 00, except that the list may end in a block `1^6` after a single 0).  From a good frame the machine never
halts before the next round start, and that one is regular again (`good_step`).  So a run that halts passes a round
start with a first block 1, 3 or 5 after every good frame (`halts_small`).  Hand-written.
-/

namespace H96840

open TM

/-- What follows a block of a regular list: the end, a last block of six 1s after a single 0, or a 00 gap, a non-empty
block and again such a rest. -/
inductive Tl : List Nat → Prop
  | nil : Tl []
  | zero : Tl [0]
  | six : Tl [6]
  | cons {e : Nat} {T : List Nat} : 1 ≤ e → Tl T → Tl (0 :: e :: T)

/-- All blocks have at least two 1s. -/
def P2 (L : List Nat) : Prop := ∀ p ∈ L, 2 ≤ p

theorem P2.nil : P2 [] := fun _ h => by cases h

theorem P2.cons {l : Nat} {L : List Nat} (h : 2 ≤ l) (hL : P2 L) : P2 (l :: L) := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact h
  · exact hL p hp

theorem P2.head {l : Nat} {L : List Nat} (h : P2 (l :: L)) : 2 ≤ l := h l (List.mem_cons_self ..)

theorem P2.tail {l : Nat} {L : List Nat} (h : P2 (l :: L)) : P2 L := fun p hp => h p (List.mem_cons_of_mem _ hp)

/-- The sweeps over an odd block `1^y` leave a next block of at least 7, or of 6 at the end of the list. -/
inductive Sw : Nat → List Nat → Prop
  | nil {y : Nat} : 7 ≤ y → Sw y []
  | zero {y : Nat} : 7 ≤ y → Sw y [0]
  | six {y : Nat} : 7 ≤ y → Sw y [6]
  | last {y z : Nat} : 21 ≤ 4 * z + 3 * y → Sw y [0, z]
  | last0 {y z : Nat} : 21 ≤ 4 * z + 3 * y → Sw y [0, z, 0]
  | cons {y z : Nat} {T : List Nat} : 25 ≤ 4 * z + 3 * y → Tl T → Sw y (0 :: z :: T)

theorem Sw.of {y : Nat} {T : List Nat} (hy : 7 ≤ y) (hT : Tl T) : Sw y T := by
  cases hT with
  | nil => exact .nil hy
  | zero => exact .zero hy
  | six => exact .six hy
  | cons he hT => exact .cons (by omega) hT

inductive Good : Fr → Prop
  /-- a sweep: `1^x E> 00 1^y`, `y` odd -/
  | sw {x y : Nat} {L T : List Nat} : P2 L → y % 2 = 1 → 7 ≤ y ∨ 1 ≤ x → Sw y T → Good (.e (x :: L) (0 :: y :: T))
  /-- the same with an even block -/
  | st {x y : Nat} {L T : List Nat} : P2 L → y % 2 = 0 → 8 ≤ y → Tl T → Good (.e (x :: L) (0 :: y :: T))
  | st6 {x : Nat} {L T : List Nat} : P2 L → T = [] ∨ T = [0] → Good (.e (x :: L) (0 :: 6 :: T))
  /-- the head on its way back, on a gap, after an odd block -/
  | c {v : Nat} {L T : List Nat} : P2 L → v % 2 = 1 → Tl T → Good (.c L (v :: T))
  /-- the same after an even block -/
  | a {l u : Nat} {L T : List Nat} : 1 ≤ l → P2 L → u % 2 = 0 → 2 ≤ u → Tl T → Good (.a (l :: L) (u :: T))
  /-- the first block empties into the second one -/
  | d {u : Nat} {T : List Nat} : u % 2 = 0 → 2 ≤ u → Tl T → Good (.a [] (u :: T))
  | z {n : Nat} {T : List Nat} : 3 ≤ n → Tl T → Good (.a [] (0 :: 0 :: n :: T))

/-- A round start with a small first block. -/
def Small (f : Fr) : Prop := ∃ n T, f = .e [] (0 :: n :: T) ∧ n % 2 = 1 ∧ n ≤ 5

/-- A good frame leads to another one or to a small round start. -/
def Goes (f : Fr) : Prop := ∃ k g, run (k + 1) f = some g ∧ (Good g ∨ Small g)

theorem land_even {v : Nat} (h : v % 2 = 0) (L R : List Nat) : land v L R = .a L R := ite_eq_left h
theorem land_odd {v : Nat} (h : v % 2 = 1) (L R : List Nat) : land v L R = .c L R := ite_eq_right (by omega)

theorem run_add : ∀ (a : Nat) {b : Nat} {f g : Fr}, run a f = some g → run (a + b) f = run b g
  | 0, b, f, g, h => by cases h; rw [Nat.zero_add]
  | a + 1, b, f, g, h => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    change (next f).bind (run a) = some g at h
    change (next f).bind (run (a + b)) = run b g
    cases e : next f with
    | none => rw [e] at h; cases h
    | some f' => rw [e] at h; exact run_add a h

theorem run_end : ∀ (a b : Nat) {f : Fr}, run a f = none → run (a + b) f = none
  | 0, _, _, h => by cases h
  | a + 1, b, f, h => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    change (next f).bind (run a) = none at h
    change (next f).bind (run (a + b)) = none
    cases e : next f with
    | none => rfl
    | some f' => rw [e] at h; exact run_end a b h

/-- First some moves, then the rest. -/
theorem Goes.after {f g : Fr} (a : Nat) (h : run a f = some g) : Goes g → Goes f
  | ⟨k, g', h1, h2⟩ => ⟨a + k, g', by rw [show a + k + 1 = a + (k + 1) by omega, run_add a h]; exact h1, h2⟩

theorem Goes.here {f g : Fr} (k : Nat) (h : run (k + 1) f = some g) (hg : Good g) : Goes f := ⟨k, g, h, .inl hg⟩

/-- After the walk back over `1^w`. -/
theorem good_land {w : Nat} {L T : List Nat} (hw : 1 ≤ w) (hL : P2 L) (hT : Tl T) : Good (land w L (w :: T)) := by
  rcases Nat.mod_two_eq_zero_or_one w with h | h
  · rw [land_even h]
    cases L with
    | nil => exact .d h (by omega) hT
    | cons l L => exact .a (by have := hL.head; omega) hL.tail h (by omega) hT
  · rw [land_odd h]; exact .c hL h hT

theorem next_c (l : Nat) (L R : List Nat) : run 1 (.c ((l + 1) :: L) R) = some (land l L (l :: 0 :: R)) := rfl

/-- The hole crosses `1^u` (after `1^l` and a single 0). -/
theorem hole_run (l u : Nat) (L : List Nat) {T : List Nat} (hT : Tl T) :
    ∃ k T', Tl (0 :: T') ∧ T' ≠ [] ∧ (∀ t ∈ T'.head?, 3 ≤ t) ∧
      run (k + 1) (.a (l :: L) ((u + 2) :: T)) = some (land (l + u) L ((l + u) :: 0 :: T')) := by
  cases hT with
  | nil => exact ⟨1, [3], .cons (by omega) .nil, by simp, by simp, rfl⟩
  | zero => exact ⟨1, [3], .cons (by omega) .nil, by simp, by simp, rfl⟩
  | six => exact ⟨3, [5, 0, 3], .cons (by omega) (.cons (by omega) .nil), by simp, by simp,
    by simp [run, next, nextA, hd, nextC, land]⟩
  | cons he hT => exact ⟨1, _ :: _, .cons (by omega) hT, by simp, by simp, rfl⟩

theorem hole_run0 (u : Nat) {T : List Nat} (hT : Tl T) :
    ∃ k t T', 3 ≤ t ∧ Tl T' ∧
      run (k + 1) (.a [] ((u + 2) :: T)) = some (land u [] (u :: 0 :: t :: T')) := by
  cases hT with
  | nil => exact ⟨1, 3, [], by omega, .nil, by simp [run, next, nextA, hd, nextC]⟩
  | zero => exact ⟨1, 3, [], by omega, .nil, by simp [run, next, nextA, hd, nextC]⟩
  | six => exact ⟨3, 5, [0, 3], by omega, .cons (by omega) .nil, by simp [run, next, nextA, hd, nextC, land]⟩
  | @cons e T he hT => exact ⟨1, e + 3, T, by omega, hT, by simp [run, next, nextA, hd, nextC]⟩

theorem goes_a {l u : Nat} {L T : List Nat} (hl : 1 ≤ l) (hL : P2 L) (hu : 2 ≤ u) (hT : Tl T) :
    Goes (.a (l :: L) (u :: T)) := by
  obtain ⟨u, rfl⟩ : ∃ w, u = w + 2 := ⟨u - 2, by omega⟩
  obtain ⟨k, T', h1, _, _, h2⟩ := hole_run l u L hT
  exact .here k h2 (good_land (by omega) hL h1)

theorem goes_z {n : Nat} {T : List Nat} (hn : 3 ≤ n) (hT : Tl T) : Goes (.a [] (0 :: 0 :: n :: T)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h1 : run 2 (.a [] (0 :: 0 :: (m + 3) :: T)) = some (.a [1, 1] ((m + 3) :: T)) := rfl
  refine Goes.after 2 h1 ?_
  obtain ⟨k, T', h2, _, _, h3⟩ := hole_run 1 (m + 1) [1] hT
  rcases Nat.mod_two_eq_zero_or_one (1 + (m + 1)) with h | h
  · rw [land_even h] at h3
    refine Goes.after _ h3 ?_
    obtain ⟨j, hj⟩ : ∃ j, 1 + (m + 1) = j + 2 := ⟨m, by omega⟩
    rw [hj]
    obtain ⟨k', T'', h4, _, _, h5⟩ := hole_run 1 j [] h2
    exact .here k' h5 (good_land (by omega) .nil h4)
  · rw [land_odd h] at h3
    refine Goes.after _ h3 (.here 0 (next_c 0 [] _) ?_)
    exact .z (by omega) h2

theorem goes_d {u : Nat} {T : List Nat} (h0 : u % 2 = 0) (hu : 2 ≤ u) (hT : Tl T) : Goes (.a [] (u :: T)) := by
  obtain ⟨u, rfl⟩ : ∃ w, u = w + 2 := ⟨u - 2, by omega⟩
  obtain ⟨k, t, T', ht, h1, h2⟩ := hole_run0 u hT
  rw [land_even (by omega)] at h2
  refine .here k h2 ?_
  rcases Nat.eq_zero_or_pos u with rfl | hp
  · exact .z ht h1
  · exact .d (by omega) (by omega) (.cons (by omega) h1)

/-- One sweep over an odd block of at least five 1s. -/
theorem goes_sw5 {x r : Nat} {L T : List Nat} (hL : P2 L) (hr : r % 2 = 1) (hT : Sw (r + 4) T) :
    Goes (.e (x :: L) (0 :: (r + 4) :: T)) := by
  have key : ∀ {k : Nat} {T' : List Nat},
      run (k + 1) (.a (0 :: 0 :: (x + 1) :: L) ((r + 2) :: T)) =
        some (land (0 + r) (0 :: (x + 1) :: L) ((0 + r) :: 0 :: T')) →
      Sw r (0 :: T') → Goes (.e (x :: L) (0 :: (r + 4) :: T)) := by
    intro k T' h h2
    rw [Nat.zero_add, land_odd hr] at h
    have h0 : run 3 (.e (x :: L) (0 :: (r + 4) :: T)) = some (.a (0 :: 0 :: (x + 1) :: L) ((r + 2) :: T)) := rfl
    exact Goes.after 3 h0 (Goes.after _ h (.here 0 (show _ = some (Fr.e ((x + 1) :: L) (0 :: r :: 0 :: T')) from rfl)
      (.sw hL hr (.inr (by omega)) h2)))
  cases hT with
  | nil h => exact key (k := 1) (T' := [3]) rfl (.last (by omega))
  | zero h => exact key (k := 1) (T' := [3]) rfl (.last (by omega))
  | six h =>
    exact key (k := 3) (T' := [5, 0, 3]) (by simp [run, next, nextA, hd, nextC, land])
      (.cons (by omega) (.cons (by omega) .nil))
  | @last z h => exact key (k := 1) (T' := [z + 3]) rfl (.last (by omega))
  | @last0 z h => exact key (k := 1) (T' := [z + 3, 0]) rfl (.last0 (by omega))
  | @cons z T h hT => exact key (k := 1) (T' := (z + 3) :: T) rfl (.cons (by omega) hT)

/-- A sweep starts at the next block, which is `1^y`. -/
theorem good_e {x y : Nat} {L T : List Nat} (hL : P2 L)
    (h : (6 ≤ y ∧ (T = [] ∨ T = [0])) ∨ (7 ≤ y ∧ Tl T)) : Good (.e (x :: L) (0 :: y :: T)) := by
  have hT : Tl T := by
    rcases h with ⟨_, rfl | rfl⟩ | ⟨_, h⟩
    · exact .nil
    · exact .zero
    · exact h
  rcases Nat.mod_two_eq_zero_or_one y with h0 | h0
  · by_cases h6 : y = 6
    · subst h6
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact .st6 hL h
      · omega
    · exact .st hL h0 (by omega) hT
  · exact .sw hL h0 (.inl (by omega)) (.of (by omega) hT)

theorem goes_sw {x y : Nat} {L T : List Nat} (hL : P2 L) (hy : y % 2 = 1) (hx : 7 ≤ y ∨ 1 ≤ x) (hT : Sw y T) :
    Goes (.e (x :: L) (0 :: y :: T)) := by
  have e : y = 1 ∨ y = 3 ∨ 5 ≤ y := by omega
  rcases e with rfl | rfl | h5
  · have key : ∀ {z : Nat} {T : List Nat}, (6 ≤ z + 1 ∧ (T = [] ∨ T = [0])) ∨ (7 ≤ z + 1 ∧ Tl T) →
        Goes (.e (x :: L) (0 :: 1 :: 0 :: z :: T)) := fun h =>
      .here 7 (show _ = some (Fr.e ((x + 2) :: L) (0 :: _ :: _)) from rfl) (good_e hL h)
    cases hT with
    | nil h => omega
    | zero h => omega
    | six h => omega
    | last h => exact key (.inl ⟨by omega, .inl rfl⟩)
    | last0 h => exact key (.inl ⟨by omega, .inr rfl⟩)
    | cons h hT => exact key (.inr ⟨by omega, hT⟩)
  · have key : ∀ {z : Nat} {T : List Nat}, (6 ≤ 1 + 2 + z ∧ (T = [] ∨ T = [0])) ∨ (7 ≤ 1 + 2 + z ∧ Tl T) →
        Goes (.e (x :: L) (0 :: 3 :: 0 :: z :: T)) := fun h =>
      .here 4 (show _ = some (Fr.e (0 :: (x + 1) :: L) (0 :: _ :: _)) from rfl) (good_e (hL.cons (by omega)) h)
    cases hT with
    | nil h => omega
    | zero h => omega
    | six h => omega
    | last h => exact key (.inl ⟨by omega, .inl rfl⟩)
    | last0 h => exact key (.inl ⟨by omega, .inr rfl⟩)
    | cons h hT => exact key (.inr ⟨by omega, hT⟩)
  · obtain ⟨r, rfl⟩ : ∃ r, y = r + 4 := ⟨y - 4, by omega⟩
    exact goes_sw5 hL (by omega) hT

/-- The last sweep, over an even block; then the head turns back. -/
theorem goes_st {x y : Nat} {L T : List Nat} (hL : P2 L) (hy : y % 2 = 0) (h8 : 8 ≤ y) (hT : Tl T) :
    Goes (.e (x :: L) (0 :: y :: T)) := by
  obtain ⟨r, rfl⟩ : ∃ r, y = r + 2 + 4 := ⟨y - 6, by omega⟩
  have h0 : run 3 (.e (x :: L) (0 :: (r + 2 + 4) :: T)) = some (.a (0 :: 0 :: (x + 1) :: L) ((r + 2 + 2) :: T)) := rfl
  refine Goes.after 3 h0 ?_
  obtain ⟨k, T', h1, _, _, h2⟩ := hole_run 0 (r + 2) (0 :: (x + 1) :: L) hT
  rw [Nat.zero_add, land_even (by omega)] at h2
  refine Goes.after _ h2 ?_
  obtain ⟨k', T'', h3, _, _, h4⟩ := hole_run 0 r ((x + 1) :: L) h1
  rw [Nat.zero_add, land_even (by omega)] at h4
  exact .here k' h4 (.a (by omega) hL (by omega) (by omega) h3)

theorem good_land' {w : Nat} {L T : List Nat} (hL : P2 L) (hw : 1 ≤ w) (hT : Tl T) :
    Good (land w L ((w + 2) :: T)) := by
  rcases Nat.mod_two_eq_zero_or_one w with h | h
  · rw [land_even h]
    cases L with
    | nil => exact .d (by omega) (by omega) hT
    | cons l L => exact .a (by have := hL.head; omega) hL.tail (by omega) (by omega) hT
  · rw [land_odd h]; exact .c hL (by omega) hT

theorem goes_st6 {x : Nat} {L T : List Nat} (hL : P2 L) (hT : T = [] ∨ T = [0]) :
    Goes (.e (x :: L) (0 :: 6 :: T)) := by
  have h : run 8 (.e (x :: L) (0 :: 6 :: T)) = some (land (x + 1) L ((x + 1 + 2) :: [6])) := by
    rcases hT with rfl | rfl <;> simp [run, next, nextA, hd, nextC, nextF, land, show x + 1 + 2 = x + 3 from rfl]
  exact .here 7 h (good_land' hL (by omega) .six)

theorem goes_c {v : Nat} {L T : List Nat} (hL : P2 L) (hv : v % 2 = 1) (hT : Tl T) : Goes (.c L (v :: T)) := by
  cases L with
  | nil =>
    by_cases h : v ≤ 5
    · exact ⟨0, _, rfl, .inr ⟨v, T, rfl, hv, h⟩⟩
    · obtain ⟨k, g, h1, h2⟩ := goes_sw (x := 0) P2.nil hv (.inl (by omega)) (Sw.of (y := v) (by omega) hT)
      exact ⟨k + 1, g, h1, h2⟩
  | cons l L =>
    have := hL.head
    obtain ⟨l, rfl⟩ : ∃ w, l = w + 1 := ⟨l - 1, by omega⟩
    exact .here 0 (next_c l L _) (good_land (by omega) hL.tail (.cons (by omega) hT))

theorem good_step {f : Fr} (h : Good f) : Goes f := by
  cases h with
  | sw hL hy hx hT => exact goes_sw hL hy hx hT
  | st hL hy h8 hT => exact goes_st hL hy h8 hT
  | st6 hL hT => exact goes_st6 hL hT
  | c hL hv hT => exact goes_c hL hv hT
  | a hl hL _ hu hT => exact goes_a hl hL hu hT
  | d h0 hu hT => exact goes_d h0 hu hT
  | z hn hT => exact goes_z hn hT

/-- If the map ends after a good frame, then it passes a small round start on the way. -/
theorem small_before : ∀ (n : Nat) {f : Fr}, Good f → run n f = none → ∃ m g, m < n ∧ run m f = some g ∧ Small g := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f hf hn
    obtain ⟨k, g, h1, h2⟩ := good_step hf
    have hk : k + 1 < n := by
      rcases Nat.lt_or_ge (k + 1) n with h | h
      · exact h
      · obtain ⟨d, hd⟩ : ∃ d, k + 1 = n + d := ⟨k + 1 - n, by omega⟩
        rw [hd, run_end n d hn] at h1; cases h1
    rcases h2 with h2 | h2
    · obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k + 1), by omega⟩
      rw [run_add _ h1] at hn
      obtain ⟨m, g', h3, h4, h5⟩ := ih d (by omega) h2 hn
      exact ⟨k + 1 + m, g', by omega, by rw [run_add _ h1]; exact h4, h5⟩
    · exact ⟨k + 1, g, hk, h1, h2⟩

/-- **A run that halts after a good frame passes a round start with a first block 1, 3 or 5 after it.** -/
theorem halts_small {k : Nat} {f : Fr} (h : run k (.a [] []) = some f) (hf : Good f) (hh : HaltsFromBlank) :
    ∃ m g, run (k + m) (.a [] []) = some g ∧ Small g := by
  obtain ⟨n, hn⟩ := halts_iff.1 hh
  have h0 : run (k + n) (.a [] []) = none := by rw [Nat.add_comm]; exact run_end n k hn
  rw [run_add k h] at h0
  obtain ⟨m, g, _, h1, h2⟩ := small_before n hf h0
  exact ⟨m, g, by rw [run_add k h]; exact h1, h2⟩

/-- **If the machine halts, then a round after the 18th starts with a first block of 1, 3 or 5** (at least 2776 moves
of the map into the run, where the 18th round starts with the blocks 97, 140, 9). -/
theorem halts_small_blank (hh : HaltsFromBlank) : ∃ m g, run (2776 + m) (.a [] []) = some g ∧ Small g :=
  halts_small (f := .c [] [97, 0, 140, 0, 9]) (by decide +kernel)
    (.c .nil rfl (.cons (by omega) (.cons (by omega) .nil))) hh

end H96840
