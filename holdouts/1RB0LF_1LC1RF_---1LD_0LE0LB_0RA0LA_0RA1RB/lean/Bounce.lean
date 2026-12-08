import BounceRules

/-!
# 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB: one bounce of a reset, for every word list

During a reset the tape is made of the words x = `0 1 1` and z = `0 1 0 1 1 1 1`.  A cursor `0 1` sits somewhere in
it; right of the cursor is the word list

    V = x^p z x^b₁ z … x^bₘ z x^C        (partial p ≥ 0, then digits, then the counter C)
    V = 0111 x^a z x^b₁ z … x^bₘ z x^C    (partial -1, written `0 1 1 1`)

followed by `0 1` at the right end, where B stands on the blank cell.  One bounce (D sweeps left to the cursor, the
cursor eats the word t left of it, A/B sweep back) does, for C + 1 ≥ 1 on the counter:

* t = x, partial p:  p becomes p + 3                                   (`bounce_px`)
* t = z, partial p:  partial -1, and the digit x^(p+3) z is put first   (`bounce_pz`)
* t = x, partial -1: partial 2                                           (`bounce_mx`)
* t = z, partial -1: partial -1, and the digit x^2 z is put first        (`bounce_mz`)

and the counter loses 1.  These are the bounces of `py/reset_sim.py` that eat an x or a z (the digit a word list
emits is its x count plus 2).  The proof composes the pieces of `BounceRules.lean` by induction over the list.
-/

namespace H140963

open TM

/-- x on the left tape (cells nearest the head first), and also its swept form on the right. -/
abbrev xr : List Bool := [true, true, false]

/-- z = `0 1 0 1 1 1 1` pushed on the left tape. -/
def zL (T : Tape) : Tape := cons true (cons true (cons true (cons true (cons false (cons true (cons false T))))))

/-- What the left sweep leaves of a z: `1 1 0 1 1 0 0`. -/
def zR (R : Tape) : Tape := cons true (cons true (cons false (cons true (cons true (cons false (cons false R))))))

/-- The two cells `0 1` (cursor, or right end) pushed on the left tape. -/
def dng (T : Tape) : Tape := cons true (cons false T)

/-- The partial -1, `0 1 1 1`, pushed on the left tape. -/
def m1 (T : Tape) : Tape := cons true (cons true (cons true (cons false T)))

/-- `x^k₁ z x^k₂ z …` pushed on the left tape, leftmost first. -/
def blocksL : List Nat → Tape → Tape
  | [], T => T
  | k :: ks, T => blocksL ks (zL (rep k xr T))

/-- `z x^b₁ z x^b₂ …` pushed on the left tape. -/
def pushZX : List Nat → Tape → Tape
  | [], T => T
  | b :: bs, T => pushZX bs (rep b xr (zL T))

/-- The left sweep's form of `x^k₁ z x^k₂ z …` on the right tape. -/
def swR : List Nat → Tape → Tape
  | [], R => R
  | k :: ks, R => rep k xr (zR (swR ks R))

/-- The left sweep's form of the counter x^C and the right end. -/
def cnt (C : Nat) : Tape := rep C xr (cons true (cons true blank))

/-- Bounce configuration, partial p ≥ 0: `T  x^p z x^b₁ z … x^bₘ z x^C 0 1  B>`. -/
def posCfg (p : Nat) (bs : List Nat) (C : Nat) (T : Tape) : Config :=
  ⟨dng (rep C xr (blocksL (p :: bs) T)), blank, .B⟩

/-- Bounce configuration, partial -1: `T  0 1 1 1 x^a₁ z … x^aₘ z x^C 0 1  B>`. -/
def negCfg (as : List Nat) (C : Nat) (T : Tape) : Config :=
  ⟨dng (rep C xr (blocksL as (m1 T))), blank, .B⟩

/-- Bounce configuration before the first z (the start of a phase): `T  x^m 0 1  B>`. -/
def preCfg (m : Nat) (T : Tape) : Config := ⟨dng (rep m xr T), blank, .B⟩

/-- `c` reaches `c'` in some number of steps. -/
def Reach (c c' : Config) : Prop := ∃ n, steps n c = some c'

theorem Reach.trans {a b c : Config} (h1 : Reach a b) (h2 : Reach b c) : Reach a c := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, steps_seq H140963.trans hn hm⟩

theorem reach_of {n : Nat} {a b : Config} (h : steps n a = some b) : Reach a b := ⟨n, h⟩

theorem reach_eq {a b b' : Config} (h : Reach a b) (e : b = b') : Reach a b' := e ▸ h

theorem rep_x_comm (n : Nat) (T : Tape) : rep n xr (app xr T) = app xr (rep n xr T) := by
  rw [rep_app_comm]; rfl

/-- `1 (1 0 1)^k S = (1 1 0)^k 1 S`, the re-bracketing after B crosses x's. -/
theorem rot101 (k : Nat) (S : Tape) : cons true (rep k [true, false, true] S) = rep k xr (cons true S) :=
  rep_rotate k [true] [true, false, true] [true, true, false] rfl S

theorem bsweep_left : ∀ (ks : List Nat) (T R : Tape),
    Reach ⟨blocksL ks T, cons false R, .D⟩ ⟨T, cons false (swR ks R), .D⟩
  | [], T, R => ⟨0, rfl⟩
  | k :: ks, T, R => by
    have h1 := bsweep_left ks (zL (rep k xr T)) R
    have h2 := reach_of (b_zl (rep k xr T) (swR ks R))
    have h3 := reach_of (b_xl k T (zR (swR ks R)))
    exact h1.trans (h2.trans h3)

/-- B writes back one block `x^b z`. -/
theorem block_right (b : Nat) (Y R : Tape) :
    Reach ⟨dng Y, rep b xr (zR R), .B⟩ ⟨dng (rep b xr (zL Y)), R, .B⟩ := by
  match b with
  | 0 => exact reach_of (b_b0 (cons false Y) R)
  | 1 => exact reach_of (b_b1 (cons false Y) R)
  | k + 2 =>
    have h := reach_of (b_b2 k (cons false Y) R)
    refine reach_eq h ?_
    show (⟨_, R, .B⟩ : Config) = ⟨_, R, .B⟩
    congr 1
    show cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false
        (cons true (rep k [true, false, true] (cons true (cons true (cons true (cons false (cons true
        (cons false Y)))))))))))))))
      = cons true (cons false (app xr (app xr (rep k xr (zL Y)))))
    rw [rot101]; rfl

theorem bsweep_right : ∀ (bs : List Nat) (Y R : Tape),
    Reach ⟨dng Y, swR bs R, .B⟩ ⟨dng (pushZX bs Y), R, .B⟩
  | [], _, _ => ⟨0, rfl⟩
  | b :: bs, Y, R => (block_right b Y (swR bs R)).trans (bsweep_right bs (rep b xr (zL Y)) R)

/-- B writes back the counter x^(C+1) and the right end, taking one x off. -/
theorem counter_right (C : Nat) (Y : Tape) :
    Reach ⟨dng Y, cnt (C + 1), .B⟩ ⟨dng (rep C xr (zL Y)), blank, .B⟩ := by
  match C with
  | 0 => exact reach_of (b_c1 (cons false Y))
  | k + 1 =>
    have h := reach_of (b_c2 k (cons false Y))
    refine reach_eq h ?_
    show (⟨_, blank, .B⟩ : Config) = ⟨_, blank, .B⟩
    congr 1
    show cons true (cons false (cons true (cons true (cons false (cons true (rep k [true, false, true]
        (cons true (cons true (cons true (cons false (cons true (cons false Y))))))))))))
      = cons true (cons false (app xr (rep k xr (zL Y))))
    rw [rot101]; rfl

theorem zL_pushZX : ∀ (bs : List Nat) (Y : Tape), zL (pushZX bs Y) = blocksL bs (zL Y)
  | [], _ => rfl
  | b :: bs, Y => zL_pushZX bs (rep b xr (zL Y))

/-- Left half of a bounce: from B at the right end to D right of the cursor. -/
theorem left_half (bs : List Nat) (C : Nat) (T : Tape) :
    Reach ⟨dng (rep (C + 1) xr (blocksL bs T)), blank, .B⟩ ⟨T, cons false (swR bs (cnt (C + 1))), .D⟩ :=
  (reach_of (b_end _)).trans ((reach_of (b_xl (C + 1) _ _)).trans (bsweep_left bs T _))

/-- Right half: from B after the partial to B at the right end. -/
theorem right_half (bs : List Nat) (C : Nat) (Y : Tape) :
    Reach ⟨dng Y, swR bs (cnt (C + 1)), .B⟩ ⟨dng (rep C xr (blocksL bs (zL Y))), blank, .B⟩ := by
  have h := (bsweep_right bs Y (cnt (C + 1))).trans (counter_right C (pushZX bs Y))
  rwa [zL_pushZX] at h

theorem ap_out (p : Nat) (T : Tape) :
    cons true (cons false (cons true (cons true (cons false (cons true (cons true (cons false
      (rep p xr (app xr T)))))))))
      = dng (rep (p + 3) xr T) := by
  rw [rep_x_comm]; rfl

/-- **Bounce, partial p, cursor eats x**: p becomes p + 3, the counter loses 1. -/
theorem bounce_px (p : Nat) (bs : List Nat) (C : Nat) (L : Tape) :
    Reach (posCfg p bs (C + 1) (dng (app xr L))) (posCfg (p + 3) bs C (dng L)) := by
  have h1 := left_half (p :: bs) C (dng (app xr L))
  have h2 := reach_of (b_curx L (swR (p :: bs) (cnt (C + 1))))
  have h3 := reach_of (b_ap p (app xr (dng L)) (swR bs (cnt (C + 1))))
  rw [ap_out] at h3
  have h4 := right_half bs C (rep (p + 3) xr (dng L))
  exact h1.trans (h2.trans (h3.trans h4))

/-- **Bounce, partial p, cursor eats z**: the digit `x^(p+3) z` is emitted and the partial becomes -1. -/
theorem bounce_pz (p : Nat) (bs : List Nat) (C : Nat) (L : Tape) :
    Reach (posCfg p bs (C + 1) (dng (zL L))) (negCfg ((p + 3) :: bs) C (dng L)) := by
  have h1 := left_half (p :: bs) C (dng (zL L))
  have h2 := reach_of (b_curz L (swR (p :: bs) (cnt (C + 1))))
  have h3 := reach_of (b_ap p (app xr (m1 (dng L))) (swR bs (cnt (C + 1))))
  rw [ap_out] at h3
  have h4 := right_half bs C (rep (p + 3) xr (m1 (dng L)))
  exact h1.trans (h2.trans (h3.trans h4))

/-- **Bounce, partial -1, cursor eats x**: the partial becomes 2. -/
theorem bounce_mx (as : List Nat) (C : Nat) (L : Tape) :
    Reach (negCfg as (C + 1) (dng (app xr L))) (posCfg 2 as C (dng L)) := by
  have h1 := left_half as C (m1 (dng (app xr L)))
  have h2 := reach_of (b_ml (dng (app xr L)) (swR as (cnt (C + 1))))
  have h3 := reach_of (b_curx L (cons true (cons true (cons false (cons false (swR as (cnt (C + 1))))))))
  have h4 := reach_of (b_am (app xr (dng L)) (swR as (cnt (C + 1))))
  have h5 := right_half as C (rep 2 xr (dng L))
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- **Bounce, partial -1, cursor eats z**: the digit `x^2 z` is emitted and the partial stays -1. -/
theorem bounce_mz (as : List Nat) (C : Nat) (L : Tape) :
    Reach (negCfg as (C + 1) (dng (zL L))) (negCfg (2 :: as) C (dng L)) := by
  have h1 := left_half as C (m1 (dng (zL L)))
  have h2 := reach_of (b_ml (dng (zL L)) (swR as (cnt (C + 1))))
  have h3 := reach_of (b_curz L (cons true (cons true (cons false (cons false (swR as (cnt (C + 1))))))))
  have h4 := reach_of (b_am (app xr (m1 (dng L))) (swR as (cnt (C + 1))))
  have h5 := right_half as C (rep 2 xr (m1 (dng L)))
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- **Bounce before the first z, cursor eats x**: `x^m` becomes `x^(m+2)`. -/
theorem bounce_prex (m : Nat) (L : Tape) : Reach (preCfg m (dng (app xr L))) (preCfg (m + 2) (dng L)) := by
  refine reach_eq (reach_of (b_prex m L)) ?_
  show (⟨_, blank, .B⟩ : Config) = ⟨_, blank, .B⟩
  congr 1
  show cons true (cons false (cons true (cons true (cons false (cons true (rep m [true, false, true]
      (cons true (cons false (cons true (cons false L)))))))))) = cons true (cons false (app xr (app xr (rep m xr (dng L)))))
  rw [rot101, ← rep_x_comm m (dng L)]; rfl

/-- **Bounce before the first z, cursor eats z**: partial -1 and the counter `x^(m+2)`. -/
theorem bounce_prez (m : Nat) (L : Tape) : Reach (preCfg m (dng (zL L))) (negCfg [] (m + 2) (dng L)) := by
  refine reach_eq (reach_of (b_prez m L)) ?_
  show (⟨_, blank, .B⟩ : Config) = ⟨_, blank, .B⟩
  congr 1
  show cons true (cons false (cons true (cons true (cons false (cons true (rep m [true, false, true]
      (cons true (cons false (cons true (cons true (cons true (cons false (cons true (cons false L))))))))))))))
    = cons true (cons false (app xr (app xr (rep m xr (m1 (dng L))))))
  rw [rot101, ← rep_x_comm m (m1 (dng L))]; rfl

end H140963
