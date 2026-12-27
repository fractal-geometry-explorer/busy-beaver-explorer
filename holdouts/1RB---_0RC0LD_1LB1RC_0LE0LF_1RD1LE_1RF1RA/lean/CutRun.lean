import Series

/-!
# 1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA: one cut per step, with the machine steps it takes

`go` runs the block map from one cut to the next.  Its state `(L, m, j, R)` is the frame `E L (m :: 0 :: j :: R)`: the block
of `m` cells next to the head is about to be cut by a zigzag.  The zigzag makes `t = (m - 2) / 3` trips and takes at least
`3 t²` machine steps (`zigS`), and what follows is fixed by `m` mod 3: the left part joins its left neighbour and is cut
next (`m = 3t + 2`, `m = 3t + 3`), or the head sweeps to the right end and cuts the last block (`m = 3t + 4`, `turn`).
`go` adds `(t / 2^20)²` for every cut and answers `true` if the sum reaches a target; `false` also stands for every case it does
not handle, the critical frames among them.  `go_sound`: `true` means that the machine runs at least `3 · 2^40 · target` steps
from that frame.  Kernel only; the long run is `CutLong.lean`.
-/

namespace H15414

open TM

/-- The machine goes from frame `p` to frame `q` in at least `n` steps. -/
def Reach (p q : Ph) (n : Nat) : Prop := ∃ s, n ≤ s ∧ steps s p.cfg = some q.cfg

theorem Reach.trans {p q r : Ph} {a b : Nat} (h : Reach p q a) (k : Reach q r b) : Reach p r (a + b) := by
  obtain ⟨s, hs, e⟩ := h; obtain ⟨u, hu, f⟩ := k
  exact ⟨s + u, by omega, steps_seq H15414.trans e f⟩

theorem Reach.mono {p q : Ph} {a b : Nat} (h : Reach p q a) (hb : b ≤ a) : Reach p q b := by
  obtain ⟨s, hs, e⟩ := h; exact ⟨s, by omega, e⟩

theorem Reach.refl (p : Ph) : Reach p p 0 := ⟨0, Nat.le_refl _, rfl⟩

theorem reach_iter : ∀ (k : Nat) {p q : Ph}, iterF next k p = some q → Reach p q 0
  | 0, p, q, h => by cases h; exact Reach.refl p
  | k + 1, p, q, h => by
    simp only [iterF] at h
    cases e : next p with
    | none => rw [e] at h; cases h
    | some r =>
      rw [e] at h
      obtain ⟨n, _, hn⟩ := next_sound p r e
      have := Reach.trans ⟨n, Nat.zero_le _, hn⟩ (reach_iter k h)
      exact this.mono (Nat.zero_le _)

/-- One trip of the zigzag takes more than twice the block it cuts. -/
theorem trip (i : Nat) (L : List Nat) (m j : Nat) (R : List Nat) :
    Reach (.E (i :: L) ((m + 5) :: 0 :: j :: R)) (.E ((i + 2) :: L) ((m + 2) :: 0 :: (j + 1) :: R)) (2 * m + 6) := by
  have h1 : steps (m + 3 + 9) (Ph.E (i :: L) ((m + 5) :: 0 :: j :: R)).cfg
      = some (Ph.C ((m + 3) :: (i + 2) :: L) (0 :: j :: R)).cfg :=
    steps_eq_of (bp_E2 i (m + 3) (cons false (blk L)) (blk (0 :: j :: R)))
      (cfg_eq (by blk_eq) (by blk_eq)) (cfg_eq (by blk_eq) (by blk_eq))
  have h2 : steps (0 + 7) (Ph.C ((m + 3) :: (i + 2) :: L) (0 :: j :: R)).cfg
      = some (Ph.C (1 :: (m + 2) :: (i + 2) :: L) (j :: R)).cfg :=
    steps_eq_of (bp_C3 m 0 (cons false (blk ((i + 2) :: L))) (blk (j :: R)))
      (cfg_eq (by blk_eq) (by blk_eq)) (cfg_eq (by blk_eq) (by blk_eq))
  have h3 : steps (m + 1 + 4) (Ph.C (1 :: (m + 2) :: (i + 2) :: L) (j :: R)).cfg
      = some (Ph.E ((i + 2) :: L) ((m + 2) :: 0 :: (j + 1) :: R)).cfg :=
    steps_eq_of (bp_C1b (m + 1) (blk ((i + 2) :: L)) (blk (j :: R)))
      (cfg_eq (by blk_eq) (by blk_eq)) (cfg_eq (by blk_eq) (by blk_eq))
  exact ⟨_, by omega, steps_seq H15414.trans (steps_seq H15414.trans h1 h2) h3⟩

/-- **The zigzag with its cost**: `t` trips take at least `3 t²` steps. -/
theorem zigS : ∀ (t i : Nat) (L : List Nat) (m j : Nat) (R : List Nat),
    Reach (.E (i :: L) ((m + 2 + 3 * t) :: 0 :: j :: R)) (.E ((i + 2 * t) :: L) ((m + 2) :: 0 :: (j + t) :: R)) (3 * (t * t))
  | 0, i, L, m, j, R => Reach.refl _
  | t + 1, i, L, m, j, R => by
    have h := (trip i L (m + 3 * t) j R).trans
      (by have := zigS t (i + 2) L m (j + 1) R
          rwa [show m + 2 + 3 * t = m + 3 * t + 2 by omega] at this)
    rw [show m + 2 + 3 * (t + 1) = m + 3 * t + 5 by omega, show i + 2 * (t + 1) = i + 2 + 2 * t by omega,
      show j + (t + 1) = j + 1 + t by omega]
    refine h.mono ?_
    have : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
    rw [this]; omega

theorem blk_hd_tl (L : List Nat) : blk (hd L :: tl L) = blk L := (blk_ht L).symm

/-- `B` after a block of at least two cells: one cell of the next block goes. -/
theorem B_step (y : Nat) (L : List Nat) (r : Nat) (R : List Nat) :
    Reach (.B ((y + 2) :: L) ((r + 1) :: R)) (.C (r :: (y + 2) :: L) R) 0 := by
  obtain ⟨s, _, e⟩ := (reach_iter 1 rfl :
    Reach (.B ((y + 2) :: L) ((r + 1) :: R)) (.C (r :: (y + 2) :: hd L :: tl L) (hd R :: tl R)) 0)
  refine ⟨s, Nat.zero_le _, ?_⟩
  rw [e]; simp only [Ph.cfg, blk]; rw [← blk_ht L, ← blk_ht R]

/-- `B` at the right end of the tape. -/
theorem B_end (y : Nat) (L : List Nat) : Reach (.B ((y + 2) :: L) []) (.C (0 :: (y + 2) :: L) []) 0 := by
  obtain ⟨s, _, e⟩ := (reach_iter 1 rfl : Reach (.B ((y + 2) :: L) []) (.C (0 :: (y + 2) :: hd L :: tl L) []) 0)
  refine ⟨s, Nat.zero_le _, ?_⟩
  rw [e]; simp only [Ph.cfg, blk]; rw [← blk_ht L]

theorem Reach.zero {p q r : Ph} (h : Reach p q 0) (k : Reach q r 0) : Reach p r 0 := h.trans k

/-- A sweep to the right end from `C (r + 1 :: L) R`: the row of blocks left of the last one, and the last one. -/
def turn (L : List Nat) (r : Nat) : List Nat → List Nat × Nat
  | [] => if r = 1 then (tl L, hd L + 5) else if r = 0 then ([], 0) else (L, r)
  | r' :: R => if r < 2 then ([], 0) else turn (r :: L) r' R

theorem turn_sound : ∀ (R : List Nat) (p : Nat) (L : List Nat) (r : Nat), (turn (p :: L) r R).2 ≠ 0 →
    Reach (.C ((r + 1) :: p :: L) R) (.E (turn (p :: L) r R).1 ((turn (p :: L) r R).2 :: 0 :: 1 :: [])) 0
  | [], p, L, r, h => by
    match r, h with
    | 0, h => simp [turn] at h
    | 1, _ => exact ((reach_iter 1 rfl).zero (B_end (p + 3) L)).zero (reach_iter 2 rfl)
    | r + 2, _ => exact reach_iter 2 rfl
  | r' :: R, p, L, r, h => by
    match r, h with
    | 0, h => simp [turn] at h
    | 1, h => simp [turn] at h
    | r + 2, h =>
      have e : turn (p :: L) (r + 2) (r' :: R) = turn ((r + 2) :: p :: L) r' R := by
        rw [turn, ite_eq_right (by omega)]
      rw [e] at h ⊢
      exact ((reach_iter 1 rfl).trans (turn_sound R (r + 2) (p :: L) r' h)).mono (Nat.zero_le _)

/-- The run of cuts; see the head of the file. -/
def go (target : Nat) : Nat → List Nat → Nat → Nat → List Nat → Nat → Bool
  | 0, _, _, _, _, acc => decide (target ≤ acc)
  | n + 1, L, m, j, R, acc =>
    if m < 2 then false else
    let t := (m - 2) / 3
    let q := t >>> 20
    let acc := acc + q * q
    let x := hd L + 2 * t + 2
    match m - 2 - 3 * t with
    | 0 => go target n (tl L) x (j + t + 1) R acc
    | 1 => go target n (tl L) x 1 ((j + t) :: R) acc
    | _ =>
      match j + t with
      | 0 => false
      | 1 =>
        match R with
        | [] => go target n (tl L) (x + 5) 1 [] acc
        | r :: R => let p := turn ((x + 5) :: tl L) r R; if p.2 = 0 then false else go target n p.1 p.2 1 [] acc
      | 2 => go target n (tl L) (x + 5) (hd R + 1) (tl R) acc
      | s + 3 => let p := turn ((x + 5) :: tl L) (s + 1) R; if p.2 = 0 then false else go target n p.1 p.2 1 [] acc

theorem hd_tl_cfg (L R : List Nat) : (Ph.E L R).cfg = (Ph.E (hd L :: tl L) R).cfg := by
  simp only [Ph.cfg, blk]; rw [← blk_ht]

theorem guard_ne {a : Nat} {b : Bool} (h : (if a = 0 then false else b) = true) : a ≠ 0 := by
  intro e; rw [ite_eq_left e] at h; cases h

theorem guard_true {a : Nat} {b : Bool} (h : (if a = 0 then false else b) = true) : b = true := by
  rwa [ite_eq_right (guard_ne h)] at h

/-- **`true` from `go` is a long run of the machine.** -/
theorem go_sound (target : Nat) : ∀ (n : Nat) (L : List Nat) (m j : Nat) (R : List Nat) (acc : Nat),
    go target n L m j R acc = true →
    ∃ s c, 3 * 2 ^ 40 * target ≤ s + 3 * 2 ^ 40 * acc ∧ steps s (Ph.E L (m :: 0 :: j :: R)).cfg = some c := by
  intro n
  induction n with
  | zero =>
    intro L m j R acc h
    have : target ≤ acc := by simpa [go] using h
    exact ⟨0, _, by have := Nat.mul_le_mul_left (3 * 2 ^ 40) this; omega, rfl⟩
  | succ n ih =>
    intro L m j R acc h
    simp only [go] at h
    split at h
    · cases h
    rename_i hm
    generalize ht : (m - 2) / 3 = t at h
    generalize hq : t >>> 20 = q at h
    have hqt : 3 * 2 ^ 40 * (q * q) ≤ 3 * (t * t) := by
      have h1 : 2 ^ 20 * q ≤ t := by
        rw [← hq, Nat.shiftRight_eq_div_pow]; exact Nat.mul_div_le _ _
      have h2 := Nat.mul_le_mul h1 h1
      have h3 : 2 ^ 20 * q * (2 ^ 20 * q) = 2 ^ 40 * (q * q) := by
        rw [Nat.mul_mul_mul_comm]
      rw [h3] at h2; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 h2
    -- the zigzag, then `k`, then the rest of the run
    have key : ∀ (L' : List Nat) (m' j' : Nat) (R' : List Nat),
        Reach (.E ((hd L + 2 * t) :: tl L) ((m - 2 - 3 * t + 2) :: 0 :: (j + t) :: R)) (.E L' (m' :: 0 :: j' :: R')) 0 →
        go target n L' m' j' R' (acc + q * q) = true →
        ∃ s c, 3 * 2 ^ 40 * target ≤ s + 3 * 2 ^ 40 * acc ∧ steps s (Ph.E L (m :: 0 :: j :: R)).cfg = some c := by
      intro L' m' j' R' k g
      obtain ⟨s, c, hs, e⟩ := ih L' m' j' R' _ g
      have z := zigS t (hd L) (tl L) (m - 2 - 3 * t) j R
      rw [show m - 2 - 3 * t + 2 + 3 * t = m by omega] at z
      obtain ⟨u, hu, f⟩ := z.trans k
      rw [← hd_tl_cfg] at f
      refine ⟨u + s, c, ?_, steps_seq H15414.trans f e⟩
      rw [Nat.mul_add] at hs
      omega
    have hlt : m - 2 - 3 * t < 3 := by omega
    generalize m - 2 - 3 * t = ρ at h key hlt
    generalize hx : j + t = J at h key
    match ρ, hlt, h, key with
    | 0, _, h, key => exact key _ _ _ _ (reach_iter 3 rfl) h
    | 1, _, h, key => exact key _ _ _ _ (reach_iter 2 rfl) h
    | 2, _, h, key =>
      match J, R, h, key with
      | 0, R, h, key => cases h
      | 1, [], h, key => exact key _ _ _ _ (((reach_iter 2 rfl).zero (B_step _ _ 0 _)).zero (reach_iter 2 rfl)) h
      | 1, r :: R, h, key =>
        have g := guard_ne h
        have h := guard_true h
        exact key _ _ _ _ ((((reach_iter 2 rfl).zero (B_step (hd L + 2 * t + 5) (tl L) 0 (r :: R))).zero
          (reach_iter 1 (q := .C ((r + 1) :: (hd L + 2 * t + 2 + 5) :: tl L) R) rfl)).zero (turn_sound R _ _ r g)) h
      | 2, R, h, key => exact key _ _ _ _ (((reach_iter 2 rfl).zero (B_step _ _ 1 _)).zero (reach_iter 1 rfl)) h
      | s + 3, R, h, key =>
        have g := guard_ne h
        have h := guard_true h
        exact key _ _ _ _ (((reach_iter 2 rfl).zero (B_step _ _ (s + 2) _)).zero (turn_sound R _ _ (s + 1) g)) h

end H15414
