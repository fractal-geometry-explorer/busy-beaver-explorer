import MapDefs

/-!
# 1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA: the drain trip, for any number of blocks

Hand-written.  With the head in state D at the right end of the blocks (blank to the right), the machine runs left
across the blocks to the nearest b (0111), removes it, and runs back:

    L b a^r0 1 a^r1 ... 1 a^rk D>   ->   L a^(r0+1) 1 a^r1 ... 1 a^(rk+2) D>      (k >= 1)
    L b a^r0 D>                     ->   L a^(r0+3) D>

The proof is by induction on the blocks: the run left crosses each block (`p_dcross`) and each separator
(`p_dsep`, or `p_dsep1` for a block 1 followed by a block ≥ 2), leaving a marked copy on the right (`encD`); it
turns at the b (`p_turn`) and the run right undoes the marks (`p_fcross`, `p_fsep`, `p_fsep1`).  Every piece holds
for any surrounding tape, so `trip` covers every block list with `valid` blocks beyond the nearest, and `drains`
iterates it over a group b^(g+1).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace H4905

open TM

def Sep (R : Tape) : Tape := cons true (cons true (cons false (cons false (cons true R))))
def Sep1 (R : Tape) : Tape :=
  cons true (cons true (cons false (cons true (cons true (cons false (cons false (cons true R)))))))

/-- The blocks beyond the nearest: each ≥ 2, or a 1 followed by a block ≥ 2. -/
def valid : List Nat → Bool
  | [] => true
  | 1 :: (_ + 2) :: rs => valid rs
  | (_ + 2) :: rs => valid rs
  | _ => false

/-- The right side after the run left: each crossed block marked. -/
def encD : List Nat → Tape → Tape
  | 1 :: (n + 2) :: rs, R => encD rs (rep n [false, true] (Sep1 R))
  | (n + 2) :: rs, R => encD rs (rep n [false, true] (Sep R))
  | _, R => R

/-- The left side after the run right. -/
def leftF : List Nat → Tape → Tape
  | 1 :: (n + 2) :: rs, Y => cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true
      (rep n [false, true] (leftF rs Y)))))))))
  | (n + 2) :: rs, Y => cons false (cons true (cons false (cons true (cons true (rep n [false, true] (leftF rs Y))))))
  | _, Y => Y

/-! ## The pieces -/

theorem p_start (X : Tape) :
    steps 2 ⟨app [true, false] X, blank, .D⟩ = some ⟨X, cons false (cons false (cons true blank)), .D⟩ := rfl

theorem p_dcross (n : Nat) (X R : Tape) :
    steps (n * 2) ⟨rep n [true, false] X, cons false R, .D⟩ = some ⟨X, cons false (rep n [false, true] R), .D⟩ :=
  cross_l trans (u := [false]) (fun _ _ => rfl) n X R

theorem p_dsep (n : Nat) (X R : Tape) :
    steps 5 ⟨cons true (rep (n + 2) [true, false] X), cons false R, .D⟩ =
      some ⟨rep n [true, false] X, cons false (Sep R), .D⟩ := rfl

theorem p_dsep1 (n : Nat) (X R : Tape) :
    steps 8 ⟨cons true (rep 1 [true, false] (cons true (rep (n + 2) [true, false] X))), cons false R, .D⟩ =
      some ⟨rep n [true, false] X, cons false (Sep1 R), .D⟩ := rfl

theorem p_turn (L R : Tape) :
    steps 9 ⟨app bL L, cons false R, .D⟩ =
      some ⟨cons false (cons true (cons false (cons true (cons false L)))), R, .F⟩ := rfl

theorem p_fcross (n : Nat) (X R : Tape) :
    steps (n * 4) ⟨X, rep n [false, true] R, .F⟩ = some ⟨rep n [false, true] X, R, .F⟩ :=
  cross_r trans (u := []) (fun _ _ => rfl) n X R

theorem p_fsep (X R : Tape) :
    steps 7 ⟨X, Sep R, .F⟩ = some ⟨cons false (cons true (cons false (cons true (cons true X)))), R, .F⟩ := rfl

theorem p_fsep1 (X R : Tape) :
    steps 10 ⟨X, Sep1 R, .F⟩ =
      some ⟨cons false (cons true (cons false (cons true (cons true (cons false (cons true (cons true X))))))), R, .F⟩ :=
  rfl

theorem p_fin (X : Tape) :
    steps 5 ⟨X, cons false (cons true blank), .F⟩ = some ⟨cons true (cons false (cons true X)), blank, .D⟩ := rfl

/-! ## The two runs -/

theorem run_left : ∀ (rs : List Nat), valid rs = true → ∀ (X R : Tape),
    Star trans ⟨leftT rs X, cons false R, .D⟩ ⟨X, cons false (encD rs R), .D⟩
  | [], _, X, R => Star.refl _
  | 1 :: (n + 2) :: rs, h, X, R =>
    (star_of (p_dsep1 n (leftT rs X) R) rfl rfl).trans
      ((star_of (p_dcross n (leftT rs X) (Sep1 R)) rfl rfl).trans (run_left rs h X _))
  | (n + 2) :: rs, h, X, R =>
    (star_of (p_dsep n (leftT rs X) R) rfl rfl).trans
      ((star_of (p_dcross n (leftT rs X) (Sep R)) rfl rfl).trans (run_left rs h X _))
  | 0 :: _, h, _, _ => by simp [valid] at h
  | [1], h, _, _ => by simp [valid] at h
  | 1 :: 0 :: _, h, _, _ => by simp [valid] at h
  | 1 :: 1 :: _, h, _, _ => by simp [valid] at h

theorem run_right : ∀ (rs : List Nat), valid rs = true → ∀ (Y R : Tape),
    Star trans ⟨Y, encD rs R, .F⟩ ⟨leftF rs Y, R, .F⟩
  | [], _, Y, R => Star.refl _
  | 1 :: (n + 2) :: rs, h, Y, R =>
    (run_right rs h Y _).trans ((star_of (p_fcross n (leftF rs Y) (Sep1 R)) rfl rfl).trans
      (star_of (p_fsep1 (rep n [false, true] (leftF rs Y)) R) rfl rfl))
  | (n + 2) :: rs, h, Y, R =>
    (run_right rs h Y _).trans ((star_of (p_fcross n (leftF rs Y) (Sep R)) rfl rfl).trans
      (star_of (p_fsep (rep n [false, true] (leftF rs Y)) R) rfl rfl))
  | 0 :: _, h, _, _ => by simp [valid] at h
  | [1], h, _, _ => by simp [valid] at h
  | 1 :: 1 :: _, h, _, _ => by simp [valid] at h
  | 1 :: 0 :: _, h, _, _ => by simp [valid] at h

/-- The left after the turn at the b. -/
def Y0 (L : Tape) : Tape := cons false (cons true (cons false (cons true (cons false L))))

/-- The left part after the trip, read as blocks: every block keeps its length but the farthest gains 1. -/
theorem leftF_blocks : ∀ (rs : List Nat), valid rs = true → rs ≠ [] → ∀ L : Tape,
    cons true (leftF rs (Y0 L)) = rep 2 [true, false] (leftT (addLast 1 rs) L)
  | [n + 2], _, _, L => by
    simp only [leftF, addLast, leftT]
    rw [rot01, show cons true (Y0 L) = rep 3 [true, false] L from rfl, rep_rep]
    rfl
  | (n + 2) :: m :: rs, h, _, L => by
    have ih := leftF_blocks (m :: rs) (by simpa [valid] using h) (List.cons_ne_nil _ _) L
    simp only [leftF, addLast, leftT]
    rw [rot01, ih, rep_rep]
    rfl
  | [1, n + 2], _, _, L => by
    simp only [leftF, addLast, leftT]
    rw [rot01, show cons true (Y0 L) = rep 3 [true, false] L from rfl, rep_rep]
    rfl
  | 1 :: (n + 2) :: m :: rs, h, _, L => by
    have ih := leftF_blocks (m :: rs) (by simpa [valid] using h) (List.cons_ne_nil _ _) L
    simp only [leftF, addLast, leftT]
    rw [rot01, ih, rep_rep]
    rfl
  | [], _, h, _ => absurd rfl h
  | 0 :: _, h, _, _ => by simp [valid] at h
  | [1], h, _, _ => by simp [valid] at h
  | 1 :: 0 :: _, h, _, _ => by simp [valid] at h
  | 1 :: 1 :: _, h, _, _ => by simp [valid] at h

/-- One drain trip on counts. -/
def bump : List Nat → List Nat
  | [] => []
  | [x] => [x + 3]
  | x :: y :: t => (x + 2) :: addLast 1 (y :: t)

theorem valid_addLast (d : Nat) : ∀ (rs : List Nat), valid rs = true → valid (addLast d rs) = true
  | [], _ => rfl
  | [n + 2], _ => by simp only [addLast]; rw [Nat.add_right_comm]; rfl
  | (n + 2) :: m :: rs, h => by
    simp only [addLast, valid] at h ⊢; exact valid_addLast d (m :: rs) h
  | [1, n + 2], _ => by simp only [addLast]; rw [Nat.add_right_comm]; rfl
  | 1 :: (n + 2) :: m :: rs, h => by
    simp only [addLast, valid] at h ⊢; exact valid_addLast d (m :: rs) h
  | 0 :: _, h => by simp [valid] at h
  | [1], h => by simp [valid] at h
  | 1 :: 0 :: _, h => by simp [valid] at h
  | 1 :: 1 :: _, h => by simp [valid] at h

/-- **The drain trip.** -/
theorem trip (z : Nat) (rs : List Nat) (h : valid rs = true) (L : Tape) :
    Plus trans ⟨app (blk ((z + 1) :: rs)) (app bL L), blank, .D⟩ ⟨app (blk (bump ((z + 1) :: rs))) L, blank, .D⟩ := by
  rw [app_blk]
  have h1 := plus_of (p_start (rep z [true, false] (leftT rs (app bL L)))) rfl rfl
  have h2 := star_of (p_dcross z (leftT rs (app bL L)) (cons false (cons true blank))) rfl rfl
  have h3 := run_left rs h (app bL L) (rep z [false, true] (cons false (cons true blank)))
  have h4 := star_of (p_turn L (encD rs (rep z [false, true] (cons false (cons true blank))))) rfl rfl
  have h5 := run_right rs h (Y0 L) (rep z [false, true] (cons false (cons true blank)))
  have h6 := star_of (p_fcross z (leftF rs (Y0 L)) (cons false (cons true blank))) rfl rfl
  have h7 := star_of (p_fin (rep z [false, true] (leftF rs (Y0 L)))) rfl rfl
  have hall := h1.trans_star (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))
  have e : app (blk (bump ((z + 1) :: rs))) L =
      cons true (cons false (cons true (rep z [false, true] (leftF rs (Y0 L))))) := by
    cases rs with
    | nil =>
      simp only [bump, app_blk, leftT, leftF]
      rw [rot01, show cons true (Y0 L) = rep 3 [true, false] L from rfl, rep_rep]
      rfl
    | cons m t =>
      simp only [bump, app_blk]
      rw [rot01, leftF_blocks (m :: t) h (List.cons_ne_nil _ _) L, rep_rep]
      rfl
  rw [e]
  exact hall

/-- The blocks after `g` drain trips: one block gains 3 per trip; otherwise the nearest gains 2 and the farthest 1. -/
def drainN (g : Nat) : List Nat → List Nat
  | [] => []
  | [x] => [x + 3 * g]
  | x :: y :: t => (x + 2 * g) :: addLast g (y :: t)

theorem drainN_cons (g x : Nat) (l : List Nat) (hl : l ≠ []) : drainN g (x :: l) = (x + 2 * g) :: addLast g l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons y t => rfl

theorem drainN_one (l : List Nat) : drainN 1 l = bump l := by
  match l with
  | [] => rfl
  | [x] => rfl
  | x :: y :: t => rfl

theorem drainN_bump (g : Nat) (l : List Nat) : drainN (g + 1) (bump l) = drainN (g + 1 + 1) l := by
  match l with
  | [] => rfl
  | [x] => simp only [bump, drainN]; rw [show x + 3 + 3 * (g + 1) = x + 3 * (g + 1 + 1) by omega]
  | x :: y :: t =>
    simp only [bump]
    rw [drainN_cons _ _ _ (addLast_ne 1 _ (List.cons_ne_nil _ _)), drainN_cons _ _ _ (List.cons_ne_nil _ _),
      addLast_add]
    congr 1
    · omega
    · rw [show 1 + (g + 1) = g + 1 + 1 by omega]

/-- **g+1 drain trips**: a group b^(g+1) left of the blocks is used up. -/
theorem drains (g : Nat) : ∀ (z : Nat) (rs : List Nat), valid rs = true → ∀ L : Tape,
    Plus trans ⟨app (blk ((z + 1) :: rs)) (rep (g + 1) bL L), blank, .D⟩
      ⟨app (blk (drainN (g + 1) ((z + 1) :: rs))) L, blank, .D⟩ := by
  induction g with
  | zero => intro z rs h L; rw [drainN_one]; exact trip z rs h L
  | succ g ih =>
    intro z rs h L
    have h1 := trip z rs h (rep (g + 1) bL L)
    rw [← drainN_bump]
    cases rs with
    | nil =>
      simp only [bump] at h1 ⊢
      rw [show z + 1 + 3 = z + 3 + 1 by omega] at h1 ⊢
      exact h1.trans (ih (z + 3) [] rfl L)
    | cons m t =>
      simp only [bump] at h1 ⊢
      exact h1.trans (ih (z + 2) (addLast 1 (m :: t)) (valid_addLast 1 _ h) L)

end H4905
