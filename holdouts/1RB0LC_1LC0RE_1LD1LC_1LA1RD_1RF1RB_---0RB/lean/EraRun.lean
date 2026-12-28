import Machine

/-!
# 1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB: the machine runs the era map

`era.cfg M` is the head in state A on the blank left of the blocks of 1s `M = [m0, m1, ...]`, split by single 0s (the list R of
`Era.lean` with every entry one larger).  `era M` is the next such list.  It is written from scratch here and is defined only when
the scan stops on a block of two or more 1s, the case that the run meets.  `era_sound`: the machine goes from `M` to `era M`, in at
least `(m0 / 2 - 1) ^ 2` steps.
-/

namespace H110453.Run

open TM

/-- Blocks of 1s split by single 0s. -/
def bl : List Nat → Tape
  | [] => blank
  | m :: M => rep m [true] (cons false (bl M))

theorem bl_ht (M : List Nat) : bl M = rep (M.headD 0) [true] (cons false (bl M.tail)) := by
  cases M with
  | nil => exact cons_false_blank.symm
  | cons m M => rfl

/-- What the scan leaves behind: pairs `10`, and `010` where it crossed from one block into the next. -/
def cr : List Nat → Tape
  | [] => cons true blank
  | h :: hs => cons false (cons true (cons false (rep h [true, false] (cr hs))))

def cfg (M : List Nat) : Config := ⟨blank, cons false (bl M), .A⟩

/-- D on the nearest cell of `L`, with a block of `c` ones to its right. -/
def dc (L : Tape) (c : Nat) (X : Tape) : Config := ⟨tail L, cons (L 0) (rep c [true] (cons false X)), .D⟩

theorem ones_cons (n : Nat) (s : Tape) : rep n [true] (cons true s) = rep (n + 1) [true] s :=
  rep_app_comm n [true] s

theorem d_run (n : Nat) : ∀ L R : Tape, steps n ⟨L, rep n [true] R, .D⟩ = some ⟨rep n [true] L, R, .D⟩ := by
  intro L R
  exact steps_congr trans (Nat.mul_one n)
    (cross_r trans (s := 1) (q := .D) (u := []) (w := [true]) (v := [true]) (fun _ _ => rfl) n L R)

theorem c_run (n : Nat) (L R : Tape) :
    steps n ⟨rep n [true] L, cons true R, .C⟩ = some ⟨L, cons true (rep n [true] R), .C⟩ := by
  exact steps_congr trans (Nat.mul_one n)
    (cross_l trans (s := 1) (q := .C) (u := [true]) (w := [true]) (v := [true]) (fun _ _ => rfl) n L R)

/-- D runs right over `c + 1` ones, the 0 behind them moves one cell left, and C comes back. -/
theorem trip (L : Tape) (c : Nat) (X : Tape) :
    steps (2 * c + 3) ⟨cons false L, rep (c + 1) [true] (cons false X), .D⟩
      = some ⟨L, cons false (rep c [true] (cons false (cons true X))), .C⟩ := by
  have h1 := d_run (c + 1) (cons false L) (cons false X)
  cases c with
  | zero => exact steps_congr trans (by omega : 0 + 1 + 2 = _) (steps_seq trans h1 rfl)
  | succ c =>
    have h2 : steps 2 ⟨rep (c + 1 + 1) [true] (cons false L), cons false X, .D⟩
        = some ⟨rep c [true] (cons false L), cons true (cons false (cons true X)), .C⟩ := rfl
    have h3 := c_run c (cons false L) (cons false (cons true X))
    have h4 : steps 1 ⟨cons false L, cons true (rep c [true] (cons false (cons true X))), .C⟩
        = some ⟨L, cons false (rep (c + 1) [true] (cons false (cons true X))), .C⟩ := rfl
    exact steps_congr trans (by omega) (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 h4)))

theorem pair (L : Tape) (c e : Nat) (Z : Tape) :
    steps (2 * c + 3 + 1) (dc (cons true (cons false L)) c (rep e [true] Z))
      = some (dc L (c + 1) (rep (e + 1) [true] Z)) :=
  steps_seq trans (trip L c (rep e [true] Z)) rfl

/-- Going back over `h` pairs: the block and the one behind it each win `h` ones. -/
theorem pairs (L Z : Tape) : ∀ h c e, ∃ n, 2 * (c * h) + h * h ≤ n ∧
    steps n (dc (rep h [true, false] L) c (rep e [true] Z)) = some (dc L (c + h) (rep (e + h) [true] Z)) := by
  intro h
  induction h with
  | zero => exact fun c e => ⟨0, Nat.le_refl _, rfl⟩
  | succ h ih =>
    intro c e
    obtain ⟨n, hn, h2⟩ := ih (c + 1) (e + 1)
    have h1 := pair (rep h [true, false] L) c e Z
    refine ⟨2 * c + 3 + 1 + n, ?_, ?_⟩
    · simp only [Nat.add_mul, Nat.mul_add] at hn ⊢; omega
    · rw [show c + (h + 1) = c + 1 + h by omega, show e + (h + 1) = e + 1 + h by omega]
      exact steps_seq trans h1 h2

/-- The way back over the words `h :: hs`, with `c` ones right of the head, then a block of `e` ones and `T`. -/
def back (h : Nat) : List Nat → Nat → Nat → List Nat → List Nat
  | [], c, e, T => (c + h + 2) :: (e + h + 1) :: T
  | h' :: hs, c, e, T => back h' hs 1 (c + h + 1) ((e + h) :: T)

/-- The last entry of `h :: hs`. -/
def last (h : Nat) : List Nat → Nat
  | [] => h
  | h' :: hs => last h' hs

theorem back_run : ∀ (hs : List Nat) (h c e : Nat) (T : List Nat), ∃ n, last h hs * last h hs ≤ n ∧
    steps n (dc (rep h [true, false] (cr hs)) c (bl (e :: T))) = some (cfg (back h hs c e T)) := by
  intro hs
  induction hs with
  | nil =>
    intro h c e T
    obtain ⟨n, hn, h1⟩ := pairs (cr []) (cons false (bl T)) h c e
    have h2 := trip blank (c + h) (rep (e + h) [true] (cons false (bl T)))
    rw [cons_false_blank] at h2
    have h3 : steps 2 ⟨blank, cons false (rep (c + h) [true] (cons false (cons true (rep (e + h) [true] (cons false (bl T)))))), .C⟩
        = some (cfg (back h [] c e T)) := rfl
    exact ⟨_, by simp only [last]; omega, steps_seq trans h1 (steps_seq trans h2 h3)⟩
  | cons h' hs ih =>
    intro h c e T
    obtain ⟨n, _, h1⟩ := pairs (cr (h' :: hs)) (cons false (bl T)) h c e
    have h2 : steps 3 (dc (cr (h' :: hs)) (c + h) (rep (e + h) [true] (cons false (bl T))))
        = some (dc (rep h' [true, false] (cr hs)) 1 (bl ((c + h + 1) :: (e + h) :: T))) := rfl
    obtain ⟨m, hm, h3⟩ := ih h' 1 (c + h + 1) ((e + h) :: T)
    exact ⟨_, by simp only [last]; omega, steps_seq trans h1 (steps_seq trans h2 h3)⟩

/-- B with `k` ones before it, the blocks `M` behind them and `hs` what it left so far. -/
def scan : List Nat → Nat → List Nat → Option (List Nat)
  | [], k, hs => if k % 2 = 0 ∧ k ≠ 0 then some (back (k / 2 - 1) hs 3 0 []) else none
  | m :: M, k, hs =>
    if k % 2 = 0 then if k = 0 then none else some (back (k / 2 - 1) hs (m + 3) (M.headD 0) M.tail)
    else if m = 0 then none else scan M (m - 1) (k / 2 :: hs)

/-- One era. -/
def era : List Nat → Option (List Nat)
  | [] => none
  | m :: M => scan M m []

theorem eat (h : Nat) (L R : Tape) :
    steps (h * 2) ⟨L, rep (2 * h) [true] R, .B⟩ = some ⟨rep h [true, false] L, R, .B⟩ := by
  have e : ∀ (h : Nat) (R : Tape), rep (2 * h) [true] R = rep h [true, true] R := by
    intro h; induction h with
    | zero => exact fun _ => rfl
    | succ h ih => intro R; show rep (2 * h + 2) _ _ = _; simp only [rep_succ, ih]; rfl
  rw [e]
  exact cross_r trans (s := 2) (q := .B) (u := []) (w := [true, true]) (v := [true, false]) (fun _ _ => rfl) h L R

theorem turn (j : Nat) (hs M : List Nat) : ∃ n, last j hs * last j hs ≤ n ∧
    steps n ⟨cr hs, rep (2 * (j + 1)) [true] (cons false (bl M)), .B⟩
      = some (cfg (back j hs (M.headD 0 + 3) (M.tail.headD 0) M.tail.tail)) := by
  have h1 := eat (j + 1) (cr hs) (cons false (bl M))
  have h2 : steps 3 ⟨rep (j + 1) [true, false] (cr hs), cons false (bl M), .B⟩
      = some (dc (rep j [true, false] (cr hs)) (M.headD 0 + 3) (bl M.tail)) := by
    rw [bl_ht M]; rfl
  obtain ⟨n, hn, h3⟩ := back_run hs j (M.headD 0 + 3) (M.tail.headD 0) M.tail.tail
  rw [show bl (M.tail.headD 0 :: M.tail.tail) = bl M.tail from (bl_ht M.tail).symm] at h3
  exact ⟨_, by omega, steps_seq trans h1 (steps_seq trans h2 h3)⟩

theorem last_mono : ∀ (hs : List Nat) {a b : Nat}, a ≤ b → last a hs ≤ last b hs
  | [], _, _, h => h
  | _ :: _, _, _, _ => Nat.le_refl _

theorem scan_run : ∀ (M : List Nat) (k : Nat) (hs N : List Nat), scan M k hs = some N →
    ∃ n, last (k / 2 - 1) hs * last (k / 2 - 1) hs ≤ n ∧
      steps n ⟨cr hs, rep k [true] (cons false (bl M)), .B⟩ = some (cfg N) := by
  intro M
  induction M with
  | nil =>
    intro k hs N h
    simp only [scan] at h
    split at h
    · rename_i hk
      cases h
      have := turn (k / 2 - 1) hs []
      rwa [show 2 * (k / 2 - 1 + 1) = k by omega] at this
    · cases h
  | cons m M ih =>
    intro k hs N h
    simp only [scan] at h
    split at h
    · split at h
      · cases h
      · cases h
        have := turn (k / 2 - 1) hs (m :: M)
        rwa [show 2 * (k / 2 - 1 + 1) = k by omega] at this
    · split at h
      · cases h
      · obtain ⟨n, hn, h3⟩ := ih _ _ _ h
        have h1 := eat (k / 2) (cr hs) (cons true (cons false (bl (m :: M))))
        rw [show rep (2 * (k / 2)) [true] (cons true (cons false (bl (m :: M))))
          = rep k [true] (cons false (bl (m :: M))) by rw [ones_cons, show 2 * (k / 2) + 1 = k by omega]] at h1
        have h2 : steps 3 ⟨rep (k / 2) [true, false] (cr hs), cons true (cons false (bl (m :: M))), .B⟩
            = some ⟨cr (k / 2 :: hs), rep (m - 1) [true] (cons false (bl M)), .B⟩ := by
          obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
          rfl
        refine ⟨_, ?_, steps_seq trans h1 (steps_seq trans h2 h3)⟩
        have h4 := last_mono hs (show k / 2 - 1 ≤ k / 2 by omega)
        have h5 := Nat.mul_le_mul h4 h4
        simp only [last] at hn
        omega

/-- **One era is a run of the machine.** -/
theorem era_sound (m : Nat) (M N : List Nat) (h : era (m :: M) = some N) :
    ∃ n, (m / 2 - 1) * (m / 2 - 1) ≤ n ∧ steps n (cfg (m :: M)) = some (cfg N) := by
  obtain ⟨n, hn, h1⟩ := scan_run M m [] N h
  exact ⟨1 + n, by simp only [last] at hn; omega, steps_seq trans (show steps 1 _ = some _ from rfl) h1⟩

end H110453.Run
