import Blocks

/-!
# 1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB: every single tape in a long window halts

`one n` is a single solid block: state D on the first of two 0s, then `1^n`, blank tape everywhere else.  The run from
blank tape keeps coming back to such frames.  `jump` is the block map of `Blocks.lean` with its two loops done in one
step each (`glide`, `bounce`); `jump_sound` and `jump_none` say that it is right on every frame.

With `H = 294732277761814256673903`:

* `window_halts`: the machine halts from `one n` for every n from H - 300000 up to H - 100000;
* `halts_of_gaps`: **if no single tape below the window leads past it, the machine halts from blank tape.**  The
  hypothesis is that from each single tape `one n`, 94 ≤ n < H - 300000, the machine halts or comes to a later single
  tape `one n'` with n < n' < n + 200000.  This hypothesis is not proved.  (Measured: n' - n is 15.7 on average and at
  most 332 in 1.2·10^8 random tries near 2^78.)
-/

namespace H36498

open TM

/-- The machine comes from one configuration to another. -/
def Rch (c d : Config) : Prop := ∃ n, steps n c = some d

theorem Rch.refl (c : Config) : Rch c c := ⟨0, rfl⟩

theorem Rch.seq {c d e : Config} : Rch c d → Rch d e → Rch c e
  | ⟨_, h⟩, ⟨_, k⟩ => ⟨_, TM.steps_seq _ h k⟩

theorem Rch.halts {c d : Config} : Rch c d → TM.Halts H36498.trans d → TM.Halts H36498.trans c
  | ⟨_, h⟩, ⟨_, e, k, he⟩ => ⟨_, e, TM.steps_seq _ h k, he⟩

theorem Rch.next {p p' : BF} (h : next p = some p') : Rch p.cfg p'.cfg :=
  let ⟨n, _, hn⟩ := next_sound p p' h
  ⟨n, hn⟩

theorem Rch.of_eq {c d : Config} (h : c = d) : Rch c d := h ▸ Rch.refl c

theorem blk_pad (L : List Nat) : blk (hd L :: tl L) = blk L := (blk_ht L).symm

/-- `x` rounds of `D [x+1 ..] [0 0 m ..] -> D [x ..] [0 0 m+1 ..]`. -/
theorem glide (L R : List Nat) : ∀ x m, Rch (BF.cfg ⟨.D, x :: L, 0 :: 0 :: m :: R⟩)
    (BF.cfg ⟨.D, 0 :: L, 0 :: 0 :: (m + x) :: R⟩)
  | 0, m => Rch.refl _
  | x + 1, m => by
    have h1 : Rch (BF.cfg ⟨.D, (x + 1) :: L, 0 :: 0 :: m :: R⟩)
        (BF.cfg ⟨.B, 1 :: x :: hd L :: tl L, 0 :: m :: R⟩) := Rch.next rfl
    have h2 : Rch (BF.cfg ⟨.B, 1 :: x :: hd L :: tl L, 0 :: m :: R⟩)
        (BF.cfg ⟨.D, x :: hd L :: tl L, 0 :: 0 :: (1 + m) :: R⟩) := Rch.next rfl
    have h3 : BF.cfg ⟨.D, x :: hd L :: tl L, 0 :: 0 :: (1 + m) :: R⟩
        = BF.cfg ⟨.D, x :: L, 0 :: 0 :: (m + 1) :: R⟩ := by
      simp only [BF.cfg, blk, ← blk_ht, Nat.add_comm 1 m]
    have h4 := glide L R x (m + 1)
    rw [show m + (x + 1) = m + 1 + x by omega]
    exact h1.seq (h2.seq ((Rch.of_eq h3).seq h4))

/-- One round of the 3 : 1 cut. -/
theorem bounce1 (L R : List Nat) (p n m : Nat) : Rch (BF.cfg ⟨.E, p :: L, (n + 8) :: 0 :: m :: R⟩)
    (BF.cfg ⟨.E, (p + 3) :: L, (n + 4) :: 0 :: (m + 1) :: R⟩) := by
  have h1 : Rch (BF.cfg ⟨.E, p :: L, (n + 8) :: 0 :: m :: R⟩)
      (BF.cfg ⟨.B, (n + 2 + 6) :: p :: hd L :: tl L, 0 :: m :: R⟩) := Rch.next rfl
  have h2 : Rch (BF.cfg ⟨.B, (n + 2 + 6) :: p :: hd L :: tl L, 0 :: m :: R⟩)
      (BF.cfg ⟨.D, (n + 2) :: p :: hd L :: tl L, 0 :: 0 :: 2 :: 0 :: (1 + m) :: R⟩) := Rch.next rfl
  have h3 := glide (p :: hd L :: tl L) (0 :: (1 + m) :: R) (n + 2) 2
  have h4 : Rch (BF.cfg ⟨.D, 0 :: p :: hd L :: tl L, 0 :: 0 :: (2 + (n + 2)) :: 0 :: (1 + m) :: R⟩)
      (BF.cfg ⟨.E, (2 + p) :: hd L :: tl L, 0 :: (2 + (n + 2)) :: 0 :: (1 + m) :: R⟩) := Rch.next rfl
  have h5 : Rch (BF.cfg ⟨.E, (2 + p) :: hd L :: tl L, 0 :: (2 + (n + 2)) :: 0 :: (1 + m) :: R⟩)
      (BF.cfg ⟨.E, (2 + p + 1) :: hd L :: tl L, (2 + (n + 2)) :: 0 :: (1 + m) :: R⟩) := Rch.next rfl
  have h6 : BF.cfg ⟨.E, (2 + p + 1) :: hd L :: tl L, (2 + (n + 2)) :: 0 :: (1 + m) :: R⟩
      = BF.cfg ⟨.E, (p + 3) :: L, (n + 4) :: 0 :: (m + 1) :: R⟩ := by
    simp only [BF.cfg, blk, ← blk_ht]
    rw [show 2 + p + 1 = p + 3 by omega, show 2 + (n + 2) = n + 4 by omega, Nat.add_comm 1 m]
  exact h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (Rch.of_eq h6)))))

theorem bounce (L R : List Nat) : ∀ k p n m, Rch (BF.cfg ⟨.E, p :: L, (n + 4 + 4 * k) :: 0 :: m :: R⟩)
    (BF.cfg ⟨.E, (p + 3 * k) :: L, (n + 4) :: 0 :: (m + k) :: R⟩)
  | 0, p, n, m => Rch.refl _
  | k + 1, p, n, m => by
    have h1 := bounce1 L R p (n + 4 * k) m
    have h2 := bounce L R k (p + 3) n (m + 1)
    rw [show n + 4 + 4 * (k + 1) = n + 4 * k + 8 by omega, show p + 3 * (k + 1) = p + 3 + 3 * k by omega,
      show m + (k + 1) = m + 1 + k by omega]
    rw [show n + 4 * k + 4 = n + 4 + 4 * k by omega] at h1
    exact h1.seq h2

/-- The block map with its two loops in one step. -/
def jump (f : BF) : Option BF :=
  match f.q with
  | .D =>
    if hd f.r = 0 ∧ hd (tl f.r) = 0 ∧ 0 < hd f.l then
      some ⟨.D, 0 :: tl f.l, 0 :: 0 :: (hd (tl (tl f.r)) + hd f.l) :: tl (tl (tl f.r))⟩
    else next f
  | .E =>
    if 8 ≤ hd f.r ∧ hd (tl f.r) = 0 then
      some ⟨.E, (hd f.l + 3 * (hd f.r / 4 - 1)) :: tl f.l,
        (hd f.r % 4 + 4) :: 0 :: (hd (tl (tl f.r)) + (hd f.r / 4 - 1)) :: tl (tl (tl f.r))⟩
    else next f
  | _ => next f

theorem cfg_l (q : St) (l r : List Nat) : BF.cfg ⟨q, hd l :: tl l, r⟩ = BF.cfg ⟨q, l, r⟩ := by
  simp only [BF.cfg, blk_pad]

theorem cfg_r3 (q : St) (l r : List Nat) :
    BF.cfg ⟨q, l, hd r :: hd (tl r) :: hd (tl (tl r)) :: tl (tl (tl r))⟩ = BF.cfg ⟨q, l, r⟩ := by
  simp only [BF.cfg, blk, ← blk_ht]

theorem jump_sound {f g : BF} (h : jump f = some g) : Rch f.cfg g.cfg := by
  obtain ⟨q, l, r⟩ := f
  cases q <;> simp only [jump] at h
  case D =>
    split at h
    · next hc =>
      obtain ⟨h0, h1, _⟩ := hc
      cases h
      have := glide (tl l) (tl (tl (tl r))) (hd l) (hd (tl (tl r)))
      rw [cfg_l] at this
      have e := cfg_r3 .D l r
      rw [h0, h1] at e
      rw [e] at this
      exact this
    · exact Rch.next h
  case E =>
    split at h
    · next hc =>
      obtain ⟨h0, h1⟩ := hc
      cases h
      have := bounce (tl l) (tl (tl (tl r))) (hd r / 4 - 1) (hd l) (hd r % 4) (hd (tl (tl r)))
      rw [cfg_l, show hd r % 4 + 4 + 4 * (hd r / 4 - 1) = hd r by omega] at this
      have e := cfg_r3 .E l r
      rw [h1] at e
      rw [e] at this
      exact this
    · exact Rch.next h
  all_goals exact Rch.next h

theorem jump_none {f : BF} (h : jump f = none) : TM.Halts H36498.trans f.cfg := by
  obtain ⟨q, l, r⟩ := f
  cases q <;> simp only [jump] at h
  case D => split at h; · cases h
            · exact none_halts _ h
  case E => split at h; · cases h
            · exact none_halts _ h
  all_goals exact none_halts _ h

/-- One solid block: `D> 0 0 1^n`. -/
def one (n : Nat) : BF := ⟨.D, [], [0, 0, n]⟩

def zeros : List Nat → Bool
  | [] => true
  | a :: R => a == 0 && zeros R

theorem blk_zeros : ∀ R, zeros R = true → blk R = blank
  | [], _ => rfl
  | a :: R, h => by
    simp only [zeros, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, blk, blk_zeros R h.2]
    exact cons_false_blank

/-- The size if the frame is one solid block. -/
def size : BF → Option Nat
  | ⟨.D, l, 0 :: 0 :: n :: r⟩ => if zeros l && zeros r then some n else none
  | _ => none

theorem size_cfg {f : BF} {n : Nat} (h : size f = some n) : f.cfg = (one n).cfg := by
  unfold size at h
  split at h
  · next l n' r =>
    split at h
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      cases h
      simp only [BF.cfg, one, blk, blk_zeros _ hc.1, blk_zeros _ hc.2]
    · cases h
  · cases h

/-- Runs `jump` until the machine halts (true) or the tape is one solid block of size n' > n; `known` says for the
sizes n + 1, n + 2, ... whether the machine is known to halt from them. -/
def test (n : Nat) (known : List Bool) : Nat → BF → Bool
  | 0, _ => false
  | k + 1, f =>
    match jump f with
    | none => true
    | some g =>
      match size g with
      | some n' => decide (n < n') && known.getD (n' - n - 1) false
      | none => test n known k g

theorem test_sound (n : Nat) (known : List Bool)
    (hk : ∀ i, known.getD i false = true → TM.Halts H36498.trans (one (n + 1 + i)).cfg) :
    ∀ k f, test n known k f = true → TM.Halts H36498.trans f.cfg
  | 0, _, h => by cases h
  | k + 1, f, h => by
    unfold test at h
    split at h
    · next hj => exact jump_none hj
    · next g hj =>
      refine (jump_sound hj).halts ?_
      split at h
      · next n' hs =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [size_cfg hs]
        have := hk _ h.2
        rwa [show n + 1 + (n' - n - 1) = n' by omega] at this
      · exact test_sound n known hk k g h

/-- j tests from `n` downwards; every one after the first `skip` must succeed. -/
def go (fuel : Nat) : Nat → Nat → Nat → List Bool → Bool
  | 0, _, _, _ => true
  | j + 1, skip, n, known =>
    match test n known fuel (one n) with
    | true => go fuel j (skip - 1) (n - 1) (true :: known)
    | false =>
      match skip with
      | 0 => false
      | s + 1 => go fuel j s (n - 1) (false :: known)

theorem go_sound (fuel : Nat) : ∀ j skip n known, j ≤ n → go fuel j skip n known = true →
    (∀ i, known.getD i false = true → TM.Halts H36498.trans (one (n + 1 + i)).cfg) →
    ∀ m, n - j < m → m + skip ≤ n → TM.Halts H36498.trans (one m).cfg
  | 0, _, n, _, _, _, _, m, h1, h2 => by omega
  | j + 1, skip, n, known, hj, h, hk, m, h1, h2 => by
    unfold go at h
    have shift : ∀ b : Bool, (b = true → TM.Halts H36498.trans (one n).cfg) → ∀ i, (b :: known).getD i false = true →
        TM.Halts H36498.trans (one (n - 1 + 1 + i)).cfg := by
      intro b hb i hi
      cases i with
      | zero => rw [show n - 1 + 1 + 0 = n by omega]; exact hb hi
      | succ i => rw [show n - 1 + 1 + (i + 1) = n + 1 + i by omega]; exact hk i hi
    split at h
    · next ht =>
      have hn := test_sound n known hk _ _ ht
      by_cases hm : m = n
      · rw [hm]; exact hn
      · exact go_sound fuel j (skip - 1) (n - 1) _ (by omega) h (shift true fun _ => hn) m (by omega) (by omega)
    · split at h
      · cases h
      · exact go_sound fuel j _ (n - 1) _ (by omega) h (shift false fun h => by cases h) m (by omega) (by omega)

def H : Nat := 294732277761814256673903

/-- From `one H` itself the machine halts (kernel). -/
theorem H_halts : TM.Halts H36498.trans (one H).cfg :=
  test_sound H [] (fun i h => by cases i <;> cases h) 1000 _ (by decide +kernel)

theorem window_check : go 100000 300000 100000 H [] = true := by native_decide

/-- **From every solid block of 294732277761814256673903 - 300000 < n <= 294732277761814256673903 - 100000 cells the
machine halts.** -/
theorem window_halts : ∀ n, H - 300000 < n → n ≤ H - 100000 → TM.Halts H36498.trans (one n).cfg := by
  intro n h1 h2
  have h3 : 300000 ≤ H := by decide
  refine go_sound 100000 _ _ H [] h3 window_check ?_ n h1 (by omega)
  intro i h
  cases h

/-- Runs `jump` k times. -/
def jumps : Nat → BF → Option BF
  | 0, f => some f
  | k + 1, f => match jump f with
    | some g => jumps k g
    | none => none

theorem jumps_sound : ∀ k {f g : BF}, jumps k f = some g → Rch f.cfg g.cfg
  | 0, _, _, h => by cases h; exact Rch.refl _
  | k + 1, f, g, h => by
    unfold jumps at h
    split at h
    · next f' hj => exact (jump_sound hj).seq (jumps_sound k h)
    · cases h

/-- The run from blank tape meets the solid block of 94 cells. -/
theorem start_94 : Rch init (one 94).cfg := by
  have h : ((jumps 454 start).bind size) = some 94 := by decide +kernel
  cases hj : jumps 454 start with
  | none => rw [hj] at h; cases h
  | some g =>
    rw [hj] at h
    have := jumps_sound 454 hj
    rw [size_cfg h] at this
    exact Rch.seq ⟨0, init_start⟩ this

/-- What is not proved: from every solid block below the window, 94 cells or more, the machine halts or comes to a
longer solid block, less than 200,000 cells longer. -/
def Gaps : Prop := ∀ n, 94 ≤ n → n ≤ H - 300000 →
  TM.Halts H36498.trans (one n).cfg ∨ ∃ n', n < n' ∧ n' < n + 200000 ∧ Rch (one n).cfg (one n').cfg

theorem below (h : Gaps) : ∀ d n, 94 ≤ n → n ≤ H - 100000 → H - n ≤ d → TM.Halts H36498.trans (one n).cfg
  | 0, n, _, h2, hd => by unfold H at *; omega
  | d + 1, n, h1, h2, hd => by
    by_cases hw : n ≤ H - 300000
    · rcases h n h1 hw with hh | ⟨n', a, b, hr⟩
      · exact hh
      · exact hr.halts (below h d n' (by omega) (by unfold H at *; omega) (by omega))
    · exact window_halts n (by omega) h2

/-- **If there are no such gaps, the machine halts from blank tape.** -/
theorem halts_of_gaps (h : Gaps) : HaltsFromBlank :=
  start_94.halts (below h (H - 94) 94 (Nat.le_refl _) (by decide) (Nat.le_refl _))

end H36498
