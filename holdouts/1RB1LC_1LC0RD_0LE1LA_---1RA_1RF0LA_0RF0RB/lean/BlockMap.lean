import Rules

/-!
# 1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB: the block map

The machine as a map on lists of blocks of 1s.  `blk [a, b, c, ...]` is the tape `1^a 0 1^b 0 1^c 0 ...`, then blank,
read away from the head; a block may be empty, so a gap of two 0s is an empty block.  A frame is a state (A, C, E or
F) and the block lists on its two sides; in A, C and E the head is on a 0 between the lists, in F it is on the first
cell of the right list.

`next` has ten cases.  It sends a frame to a later frame of the run (`next_sound`), and it is undefined at two kinds of
frames only, both of which lead to the halting transition (`next_none`):

* `A L (1 :: R)`, that is `A> 0 1 0`;  * `F L (2 :: R)`, that is `F> 1 1 0`.

So the machine halts from blank tape if and only if the orbit of `A [] []` under `next` ends (`halts_iff`).
Hand-written.
-/

namespace H96840

open TM

/-- Blocks of 1s, each followed by one 0, the first block next to the head; then blank tape. -/
def blk : List Nat → Tape
  | [] => blank
  | a :: R => rep a [true] (cons false (blk R))

/-- First block (empty if there is none). -/
def hd : List Nat → Nat
  | [] => 0
  | a :: _ => a

theorem blk_ht : ∀ R : List Nat, blk R = rep (hd R) [true] (cons false (blk R.tail))
  | [] => cons_false_blank.symm
  | _ :: _ => rfl

inductive Fr where
  | a (L R : List Nat)
  | c (L R : List Nat)
  | e (L R : List Nat)
  | f (L R : List Nat)
  deriving DecidableEq, Repr

def Fr.cfg : Fr → Config
  | .a L R => ⟨blk L, cons false (blk R), .A⟩
  | .c L R => ⟨blk L, cons false (blk R), .C⟩
  | .e L R => ⟨blk L, cons false (blk R), .E⟩
  | .f L R => ⟨blk L, blk R, .F⟩

/-- The frame after the head has walked left over `1^v`: state A if `v` is even, C if `v` is odd. -/
def land (v : Nat) (L R : List Nat) : Fr := if v % 2 = 0 then .a L R else .c L R

/-- A on a 0, `1^l` on its left, `1^r` on its right. -/
def nextA (l : Nat) (L : List Nat) : Nat → List Nat → Option Fr
  | 0, R => some (land l L ((l + 2 + hd R) :: R.tail))
  | 1, _ => none
  | r + 2, R =>
    match hd R with
    | 0 => some (.c ((l + r + 1) :: L) ((hd R.tail + 3) :: R.tail.tail))
    | s + 1 => some (.a (1 :: (l + r + 1) :: L) ((s + 1) :: R.tail))

/-- C on a 0, `1^l` on its left. -/
def nextC (L R : List Nat) : Nat → Fr
  | 0 => .e L (0 :: R)
  | l + 1 => land l L (l :: 0 :: R)

/-- F at the left end of `1^r`. -/
def nextF (L R : List Nat) : Nat → Option Fr
  | 0 => some (.f (0 :: L) R)
  | 1 => some (.c L ((hd R + 1) :: R.tail))
  | 2 => none
  | 3 => some (.a (1 :: 0 :: L) R)
  | r + 4 => some (.a (0 :: L) ((r + 2) :: R))

/-- The block map. -/
def next : Fr → Option Fr
  | .a L R => nextA (hd L) L.tail (hd R) R.tail
  | .c L R => some (nextC L.tail R (hd L))
  | .e L R => some (.f ((hd L + 1) :: L.tail) R)
  | .f L R => nextF L R.tail (hd R)

/-- `d` is reached from `c` in at least `n` steps. -/
def Rch (n : Nat) (c d : Config) : Prop := ∃ m, n ≤ m ∧ steps m c = some d

theorem Rch.of {m : Nat} {c d : Config} (h : steps m c = some d) : Rch m c d := ⟨m, Nat.le_refl m, h⟩

theorem Rch.seq {a b : Nat} {c d e : Config} : Rch a c d → Rch b d e → Rch (a + b) c e
  | ⟨m, hm, h⟩, ⟨n, hn, h'⟩ => ⟨m + n, Nat.add_le_add hm hn, steps_seq trans h h'⟩

theorem Rch.le {a b : Nat} {c d : Config} (hab : a ≤ b) : Rch b c d → Rch a c d
  | ⟨m, hm, h⟩ => ⟨m, Nat.le_trans hab hm, h⟩

theorem Rch.to {n : Nat} {c d d' : Config} (h : Rch n c d) (e : d = d') : Rch n c d' := e ▸ h

/-- The head, just moved left onto the last cell of `1^v`, in state `q`. -/
def onto (q : St) (v : Nat) (X R : Tape) : Config :=
  ⟨tail (rep v [true] X), cons (rep v [true] X 0) R, q⟩

/-- A and C take turns while the head walks left over `1^v`. -/
theorem walkL : ∀ (v : Nat) (L : List Nat) (R : List Nat) (j : Nat),
    Rch 0 (onto .A v (cons false (blk L)) (rep j [true] (cons false (blk R)))) (land v L ((v + j) :: R)).cfg ∧
    Rch 0 (onto .C v (cons false (blk L)) (rep j [true] (cons false (blk R)))) (land (v + 1) L ((v + j) :: R)).cfg
  | 0, L, R, j => by
    constructor
    · rw [Nat.zero_add j]; exact Rch.of (m := 0) rfl
    · rw [Nat.zero_add j]; exact Rch.of (m := 0) rfl
  | v + 1, L, R, j => by
    have ih := walkL v L R (j + 1)
    have e : v + (j + 1) = v + 1 + j := by omega
    rw [e] at ih
    constructor
    · exact (Rch.seq (Rch.of (m := 1) rfl) ih.2).le (Nat.zero_le _)
    · have h2 : land (v + 1 + 1) L ((v + 1 + j) :: R) = land v L ((v + 1 + j) :: R) := by
        unfold land; rw [show (v + 1 + 1) % 2 = v % 2 by omega]
      rw [h2]
      exact (Rch.seq (Rch.of (m := 1) rfl) ih.1).le (Nat.zero_le _)

/-- The hole reaches the end of the block: `1^l A> 0 1^(r+2)` becomes `1^(l+r+1) 0 1 A>`. -/
theorem hole (l r : Nat) (L T : Tape) :
    Rch 1 ⟨rep l [true] L, cons false (rep (r + 2) [true] T), .A⟩
      ⟨cons true (cons false (rep (l + r + 1) [true] L)), T, .A⟩ := by
  have h1 : steps 3 ⟨rep l [true] L, cons false (rep (r + 2) [true] T), .A⟩
      = some ⟨cons true (cons false (rep (l + 1) [true] L)), rep r [true] T, .A⟩ := rfl
  have h2 : ∀ (r : Nat) (X : Tape), steps (5 * r) ⟨cons true (cons false X), rep r [true] T, .A⟩
      = some ⟨cons true (cons false (rep r [true] X)), T, .A⟩ := by
    intro r
    induction r with
    | zero => intro X; rfl
    | succ r ih =>
      intro X
      have h3 : steps 5 ⟨cons true (cons false X), rep (r + 1) [true] T, .A⟩
          = some ⟨cons true (cons false (cons true X)), rep r [true] T, .A⟩ := rfl
      have := steps_seq trans h3 (ih (cons true X))
      rw [show 5 + 5 * r = 5 * (r + 1) by omega] at this
      refine this.trans ?_
      rw [show cons true X = app [true] X from rfl, rep_app_comm]
  have h4 := steps_seq trans h1 (h2 r _)
  rw [← rep_add, show r + (l + 1) = l + r + 1 by omega] at h4
  exact ⟨_, by omega, h4⟩

theorem blk_cons (a : Nat) (R : List Nat) : blk (a :: R) = rep a [true] (cons false (blk R)) := rfl

theorem nextA_sound (l : Nat) (L : List Nat) : ∀ (r : Nat) (R : List Nat) (g : Fr), nextA l L r R = some g →
    Rch 1 (Fr.a (l :: L) (r :: R)).cfg g.cfg
  | 0, R, g, h => by
    cases h
    have h1 : steps 3 (Fr.a (l :: L) (0 :: R)).cfg
        = some (onto .A l (cons false (blk L)) (rep 2 [true] (blk R))) := rfl
    have h2 := (walkL l L R.tail (2 + hd R)).1
    rw [rep_add 2, ← blk_ht, ← Nat.add_assoc] at h2
    exact (Rch.of h1).seq h2 |>.le (by omega)
  | 1, _, _, h => by cases h
  | r + 2, R, g, h => by
    have h0 := hole l r (cons false (blk L)) (cons false (blk R))
    simp only [nextA] at h
    split at h
    · rename_i hs
      cases h
      have h1 : steps 4 ⟨cons true (cons false (rep (l + r + 1) [true] (cons false (blk L)))), cons false (cons false (blk R.tail)), .A⟩
          = some ⟨rep (l + r + 1) [true] (cons false (blk L)), cons false (rep 3 [true] (blk R.tail)), .C⟩ := rfl
      have h2 : blk R = cons false (blk R.tail) := by rw [blk_ht R, hs]; rfl
      show Rch 1 ⟨rep l [true] (cons false (blk L)), cons false (rep (r + 2) [true] (cons false (blk R))), .A⟩ _
      rw [h2] at h0 ⊢
      refine (Rch.le (show 1 ≤ 1 + 4 by omega) (h0.seq (Rch.of h1))).to ?_
      rw [blk_ht R.tail, ← rep_add, Nat.add_comm 3]
      rfl
    · rename_i s hs
      cases h
      refine h0.to ?_
      rw [blk_ht R, hs]
      rfl

theorem nextC_sound (L R : List Nat) : ∀ l, Rch 1 (Fr.c (l :: L) R).cfg (nextC L R l).cfg
  | 0 => Rch.of (m := 1) rfl
  | l + 1 => by
    have h1 : steps 2 (Fr.c ((l + 1) :: L) R).cfg
        = some (onto .A l (cons false (blk L)) (cons false (cons false (blk R)))) := rfl
    exact ((Rch.of h1).seq (walkL l L (0 :: R) 0).1).le (by omega)

theorem nextF_sound (L R : List Nat) : ∀ (r : Nat) (g : Fr), nextF L R r = some g →
    Rch 1 (Fr.f L (r :: R)).cfg g.cfg
  | 0, _, h => by cases h; exact Rch.of (m := 1) rfl
  | 1, _, h => by
    cases h
    have h1 : steps 2 (Fr.f L (1 :: R)).cfg = some ⟨blk L, cons false (cons true (blk R)), .C⟩ := rfl
    refine ((Rch.of h1).le (by omega)).to ?_
    rw [blk_ht R]
    rfl
  | 2, _, h => by cases h
  | 3, _, h => by cases h; exact (Rch.of (m := 3) rfl).le (by omega)
  | r + 4, _, h => by cases h; exact (Rch.of (m := 5) rfl).le (by omega)

theorem cfg_a (L R : List Nat) : (Fr.a L R).cfg = (Fr.a (hd L :: L.tail) (hd R :: R.tail)).cfg := by
  simp only [Fr.cfg, blk_cons, ← blk_ht]

theorem next_sound : ∀ {f g : Fr}, next f = some g → Rch 1 f.cfg g.cfg
  | .a L R, g, h => by rw [cfg_a]; exact nextA_sound _ _ _ _ _ h
  | .c L R, g, h => by
    cases h
    have := nextC_sound L.tail R (hd L)
    simpa only [Fr.cfg, blk_cons, ← blk_ht] using this
  | .e L R, g, h => by
    cases h
    have h1 : steps 1 (Fr.e L R).cfg = some ⟨cons true (blk L), blk R, .F⟩ := rfl
    refine (Rch.of h1).to ?_
    rw [blk_ht L]
    rfl
  | .f L R, g, h => by
    have := nextF_sound L R.tail (hd R) g h
    simpa only [Fr.cfg, blk_cons, ← blk_ht] using this

/-- Where the map is undefined. -/
theorem next_none_iff (f : Fr) : next f = none ↔ (∃ L R, f = .a L (1 :: R)) ∨ (∃ L R, f = .f L (2 :: R)) := by
  constructor
  · intro h
    match f, h with
    | .a L R, h =>
      match R, h with
      | [], h => cases h
      | 0 :: R, h => cases h
      | 1 :: R, _ => exact .inl ⟨L, R, rfl⟩
      | (r + 2) :: R, h =>
        simp only [next, hd, nextA] at h
        split at h <;> cases h
    | .f L R, h =>
      match R, h with
      | [], h => cases h
      | 0 :: R, h => cases h
      | 1 :: R, h => cases h
      | 2 :: R, _ => exact .inr ⟨L, R, rfl⟩
      | 3 :: R, h => cases h
      | (r + 4) :: R, h => cases h
  · rintro (⟨L, R, rfl⟩ | ⟨L, R, rfl⟩) <;> rfl

/-- There the machine halts, two steps later. -/
theorem next_none {f : Fr} (h : next f = none) : TM.Halts trans f.cfg := by
  rcases (next_none_iff f).1 h with ⟨L, R, rfl⟩ | ⟨L, R, rfl⟩
  · exact ⟨2, _, rfl, rfl⟩
  · exact ⟨2, _, rfl, rfl⟩

/-- `k` applications of the map. -/
def run : Nat → Fr → Option Fr
  | 0, f => some f
  | k + 1, f => (next f).bind (run k)

theorem run_sound : ∀ (k : Nat) {f g : Fr}, run k f = some g → Rch k f.cfg g.cfg
  | 0, f, g, h => by cases h; exact Rch.of (m := 0) rfl
  | k + 1, f, g, h => by
    unfold run at h
    cases e : next f with
    | none => rw [e] at h; cases h
    | some f' =>
      rw [e] at h
      exact ((next_sound e).seq (run_sound k h)).le (by omega)

theorem run_none : ∀ (k : Nat) {f : Fr}, run k f = none → TM.Halts trans f.cfg
  | 0, f, h => by cases h
  | k + 1, f, h => by
    unfold run at h
    cases e : next f with
    | none => exact next_none e
    | some f' =>
      rw [e] at h
      obtain ⟨m, _, h1⟩ := next_sound e
      obtain ⟨n, c, h2, h3⟩ := run_none k h
      exact ⟨m + n, c, steps_seq trans h1 h2, h3⟩

/-- From any frame, the machine halts if and only if the orbit of the block map ends. -/
theorem halts_iff_from (f : Fr) : TM.Halts trans f.cfg ↔ ∃ k, run k f = none := by
  constructor
  · intro hh
    refine Classical.byContradiction fun hno => not_halts_of_forall trans ?_ hh
    refine forall_of_unbounded trans (fun m => ∃ c, steps m f.cfg = some c) (fun k => ?_) (fun _ h => h)
    cases e : run k f with
    | none => exact absurd ⟨k, e⟩ hno
    | some g =>
      obtain ⟨m, hm, h⟩ := run_sound k e
      exact ⟨m, hm, _, h⟩
  · rintro ⟨k, h⟩
    exact run_none k h

theorem init_cfg : (Fr.a [] []).cfg = init := by
  show (⟨blank, cons false blank, .A⟩ : Config) = ⟨blank, blank, .A⟩
  rw [cons_false_blank]

/-- **The reduction.**  The machine halts from blank tape if and only if the orbit of `A [] []` under the block map
reaches a frame `A L (1 :: R)` or `F L (2 :: R)` (`next_none_iff`). -/
theorem halts_iff : HaltsFromBlank ↔ ∃ k, run k (.a [] []) = none := by
  have h := halts_iff_from (.a [] [])
  rwa [init_cfg] at h

end H96840
