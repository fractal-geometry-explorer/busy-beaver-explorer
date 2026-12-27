import Groups

/-!
# Births, and groups of three walls

`Groups.lean` treats groups of two walls and leaves out the births of walls.  This file adds both.

* `cert3` is a closed set of 3,381 words: every three walls with 0 or 1 block between neighbours, the walls that a birth
  leaves, and what they turn into (`cert3_ok`, evaluated by the kernel in about 100 seconds).  It is stored as a binary tree
  whose equal subtrees are shared.
* When the head comes to a left end that starts a birth, it goes back in state C instead of B.  On the way it *restores*
  every group that it got through; at the right end it turns again (`endC`).  This happens at most seven times, then the
  left end sends it back in state B, and the right end turns what has piled up there into a new group (`endN`).  So a
  birth does to every group what one ordinary sweep does.  Four words, 0011, 010011, 001111 and 01001111, start a birth
  themselves.
* `Ret j Y o Y'` says all this about a tape `Y`: the head comes back `j` times in state C, then in state B, with `o`
  blocks in front of `Y'`.  `thru_ret`: a group that lets the head through may be put in front of such a tape.
  `birth_run`: what the right end makes of it.
-/

namespace H66058

open TM

/-! ## Sets of words as binary trees -/

inductive Trie where
  | nil
  | node (here : Bool) (zero one : Trie)

/-- Is the word (nearest cell first) in the set? -/
def Trie.has : Trie → Word → Bool
  | nil, _ => false
  | node h _ _, [] => h
  | node _ z _, false :: x => z.has x
  | node _ _ o, true :: x => o.has x

/-- Does `f` hold for all words of the set?  `pre` is the way to this node, last cell first. -/
def Trie.all (f : Word → Bool) : Trie → Word → Bool
  | nil, _ => true
  | node h z o, pre => (!h || f pre.reverse) && z.all f (false :: pre) && o.all f (true :: pre)

theorem Trie.all_spec {f : Word → Bool} : ∀ (t : Trie) (pre x : Word), t.all f pre = true → t.has x = true →
    f (pre.reverse ++ x) = true
  | nil, _, _, _, h => by cases h
  | node h z o, pre, [], ha, hx => by
    simp only [Trie.all, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ha
    simp only [Trie.has] at hx
    rcases ha.1.1 with h' | h'
    · rw [hx] at h'; cases h'
    · simpa only [List.append_nil] using h'
  | node h z o, pre, false :: x, ha, hx => by
    simp only [Trie.all, Bool.and_eq_true] at ha
    have := all_spec z (false :: pre) x ha.1.2 hx
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using this
  | node h z o, pre, true :: x, ha, hx => by
    simp only [Trie.all, Bool.and_eq_true] at ha
    have := all_spec o (true :: pre) x ha.2 hx
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using this

/-- The part of the tree behind a word. -/
def Trie.sub : Trie → Word → Trie
  | nil, _ => nil
  | t, [] => t
  | node _ z _, false :: x => z.sub x
  | node _ _ o, true :: x => o.sub x

theorem Trie.has_sub : ∀ (t : Trie) (p x : Word), t.has (p ++ x) = (t.sub p).has x
  | nil, _, _ => rfl
  | node _ _ _, [], _ => rfl
  | node _ z _, false :: p, x => has_sub z p x
  | node _ _ o, true :: p, x => has_sub o p x

theorem short_word : ∀ X : Word, X.length < 6 → ∃ n, n < 6 ∧ ∃ k, k < 2 ^ n ∧ (List.range n).map k.testBit = X
  | [], _ => ⟨0, by decide, 0, by decide, rfl⟩
  | [a], _ => ⟨1, by decide, by cases a <;> decide⟩
  | [a, b], _ => ⟨2, by decide, by cases a <;> cases b <;> decide⟩
  | [a, b, c], _ => ⟨3, by decide, by cases a <;> cases b <;> cases c <;> decide⟩
  | [a, b, c, d], _ => ⟨4, by decide, by cases a <;> cases b <;> cases c <;> cases d <;> decide⟩
  | [a, b, c, d, e], _ => ⟨5, by decide, by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide⟩
  | _ :: _ :: _ :: _ :: _ :: _ :: _, h => by simp only [List.length_cons] at h; omega

/-- The check in parts, which keeps each evaluation small: the words with fewer than six cells, and those that begin with
the same six cells. -/
theorem Trie.ok_of_parts {t : Trie} {f : Word → Bool}
    (hs : ((List.range 6).all fun n => (List.range (2 ^ n)).all fun k =>
      let X := (List.range n).map k.testBit
      !t.has X || f X) = true)
    (hp : ∀ a b c d e g : Bool, (t.sub [a, b, c, d, e, g]).all f [g, e, d, c, b, a] = true)
    {X : Word} (hX : t.has X = true) : f X = true := by
  by_cases h : X.length < 6
  · obtain ⟨n, hn, k, hk, rfl⟩ := short_word X h
    have := List.all_eq_true.mp (List.all_eq_true.mp hs n (List.mem_range.mpr hn)) k (List.mem_range.mpr hk)
    simp only [hX, Bool.not_true, Bool.false_or] at this
    exact this
  · match X, h with
    | a :: b :: c :: d :: e :: g :: x, _ =>
      have h1 : (t.sub [a, b, c, d, e, g]).has x = true := by rw [← Trie.has_sub]; exact hX
      exact Trie.all_spec _ _ x (hp a b c d e g) h1
    | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h => exact absurd (by simp) h

/-- A node where no word of the set ends, and one where a word ends. -/
abbrev Trie.i := Trie.node false
abbrev Trie.y := Trie.node true

/-! ## A tape that sends the head back -/

/-- The cells left of the head on a pass in state C: 1101110 (nearest first). -/
def tc : Word := [false, true, true, true, false, true, true]

theorem cross_c (n : Nat) (Y R : Tape) :
    ∃ S, steps S ⟨app tc Y, rep n cR R, .C⟩ = some ⟨app tc (rep n wL Y), R, .C⟩ := by
  induction n generalizing Y with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    have h1 := bsteps_spec trans 77 (l := tc) (r := cR) (l' := tc ++ wL) (r' := []) (q := .C) (q' := .C)
      (by decide +kernel) Y (rep n cR R)
    rw [← app_app] at h1
    obtain ⟨S, h2⟩ := ih (app wL Y)
    have e : rep n wL (app wL Y) = rep (n + 1) wL Y := rep_app_comm n wL Y
    rw [e] at h2
    exact ⟨_, steps_seq trans h1 h2⟩

/-- The head arrives at `Y` in state F and comes back `j` times in state C, each time with one block and a changed `Y`,
and at last in state B with `o` blocks in front of `Y'`. -/
inductive Ret : Nat → Tape → Nat → Tape → Prop where
  | turn {Y Y' : Tape} {o : Nat} : (∀ R : Tape, ∃ S, steps S ⟨Y, cons false (app cR R), .F⟩ =
      some ⟨app t6 (rep o wL Y'), R, .B⟩) → Ret 0 Y o Y'
  | back {Y Y1 Y' : Tape} {j o : Nat} : (∀ R : Tape, ∃ S, steps S ⟨Y, cons false (app cR R), .F⟩ =
      some ⟨app tc (app wL Y1), R, .C⟩) → Ret j Y1 o Y' → Ret (j + 1) Y o Y'

/-- `X` lets the head through: there, back in state B, back in state C (which restores `X`). -/
structure Thru (X C : Word) (o : Nat) (ps : Groups) : Prop where
  there : ∃ s, ∀ Y R : Tape, steps s ⟨app X (rep 2 wL Y), cons false (app cR R), .F⟩ =
    some ⟨Y, cons false (app cR (app C R)), .F⟩
  backB : ∃ s, ∀ Y R : Tape, steps s ⟨app t6 Y, app C R, .B⟩ = some ⟨app t6 (rep o wL (app (flat ps) Y)), R, .B⟩
  backC : ∃ s, ∀ Y R : Tape, steps s ⟨app tc Y, app C R, .C⟩ = some ⟨app tc (app wL (app X (app wL Y))), R, .C⟩

/-- A group that lets the head through, with its run, in front of a tape that sends the head back. -/
theorem thru_ret {X C : Word} {o : Nat} {ps : Groups} (h : Thru X C o ps) (a : Nat) {j o' : Nat} {Y Y' : Tape}
    (hr : Ret j Y o' Y') : Ret j (app X (rep (2 + a) wL Y)) o (app (flat ps) (rep (a + o') wL Y')) := by
  obtain ⟨⟨s1, h1⟩, ⟨s2, h2⟩, s3, h3⟩ := h
  have hin : ∀ Y R : Tape, steps (s1 + 7 * a) ⟨app X (rep (2 + a) wL Y), cons false (app cR R), .F⟩ =
      some ⟨Y, cons false (app cR (rep a cR (app C R))), .F⟩ := by
    intro Y R
    have h := lm a Y (app cR (app C R))
    have e : rep a cR (app cR (app C R)) = app cR (rep a cR (app C R)) := by rw [rep_app_comm]; rfl
    rw [e] at h
    rw [rep_add]
    exact steps_seq trans (h1 _ R) h
  induction hr with
  | @turn Y Y' o' h =>
    refine .turn fun R => ?_
    obtain ⟨S, h⟩ := h (rep a cR (app C R))
    have h4 := rm a (rep o' wL Y') (app C R)
    rw [← rep_add] at h4
    exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (hin _ R) h) h4) (h2 _ R)⟩
  | @back Y Y1 _ _ _ h _ ih =>
    refine .back (fun R => ?_) ih
    obtain ⟨S, h⟩ := h (rep a cR (app C R))
    obtain ⟨S2, h4⟩ := cross_c a (app wL Y1) (app C R)
    have h5 := h3 (rep a wL (app wL Y1)) R
    have e : app wL (rep a wL (app wL Y1)) = rep (2 + a) wL Y1 := by
      rw [rep_app_comm, show 2 + a = a + 1 + 1 by omega]; rfl
    rw [e] at h5
    exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (hin _ R) h) h4) h5⟩

/-! ## The closed set -/

/-! The closed set of 3,381 groups.  Subtrees that occur more than once have a name. -/

section
open Trie
private def g1 := i (y nil nil) nil
private def g2 := i nil g1
private def g3 := i g2 nil
private def g4 := y nil (i (y nil nil) g3)
private def g5 := y nil g1
private def g6 := y g5 (i nil (y (y nil nil) g1))
private def g7 := y g4 g6
private def g8 := y nil (i (i nil g7) nil)
private def g9 := y g8 g1
private def g10 := i nil g9
private def g11 := y g5 g10
private def g12 := y nil (y g4 g11)
private def g13 := y nil (y g12 g11)
private def g14 := i nil (i (i nil (i (i nil g3) nil)) nil)
private def g15 := i nil g14
private def g16 := y nil (i nil g15)
private def g17 := y nil (i nil (i nil (i nil (i (i nil (i (i nil (i (i nil (i g16 nil)) nil)) nil)) nil))))
private def g18 := i g17 nil
private def g19 := y g8 g18
private def g20 := y nil (i g12 nil)
private def g21 := y nil (i nil (i nil (i nil (i (i nil (i (i nil (i (i nil g18) nil)) nil)) nil))))
private def g22 := y nil (i nil (i nil (i nil (i (i nil (i (i nil (i (i nil (i g21 nil)) nil)) nil)) nil))))
private def g23 := y (y nil (i g22 g3)) g6
private def g24 := y (y nil (i (i nil g23) nil)) g1
private def g25 := i nil g24
private def g26 := y nil (y g4 (y g5 g25))
private def g27 := y g20 (i g5 g9)
private def g28 := y nil g7
private def g29 := y nil (y g28 g11)
private def g30 := y nil (i g28 nil)
private def g31 := y g30 (i (y nil nil) g9)
private def g32 := y g29 g31
private def g33 := y g4 (y g12 g32)
private def g34 := y g13 g33
private def g35 := y g13 (y g4 (y (y nil (y (y g5 (y (y g5 (y g26 g27)) g34)) (y g5 (i g2 (y g8 (i (y nil nil)
  g15)))))) g32))
private def g36 := y (y nil (i (i nil (y (y nil (i g17 g3)) g6)) nil)) g1
private def g37 := y g5 (y g12 (y g20 (i g5 g36)))
private def g38 := y nil (y g12 (y g20 g10))
private def g39 := y nil (y g38 g34)
private def g40 := y g5 (i g2 g9)
private def g41 := y (y nil (i g16 g3)) g6
private def g42 := y (y nil (y (y nil g41) g11)) g31
private def g43 := y (y nil (i g21 g3)) g6
private def g44 := y nil (y (y nil g43) g11)
private def g45 := y g5 (y g12 g27)
private def g46 := y g44 (y (y nil (y (y g5 (y g45 (y (y nil (y (y nil (y (y nil (i (y nil nil) (i g2 g14)))
  g11)) g11)) g33))) g40)) (y g29 (y (y nil (i (y nil g23) nil)) (i (y nil nil) g36))))
private def g47 := y nil (y g39 g11)
private def g48 := i nil (y (y nil (i (i nil g43) nil)) g1)
private def g49 := y (y nil (y g28 (y g5 g48))) g31
/-- The closed set of groups. -/
def cert3 : Trie := y g13 (y (y g13 (y (y g5 (y (y g5 (y (y nil (y g4 (y g5 (i nil g19)))) (y g20 (i g5 (y g8 (i
  g22 nil)))))) g35)) (y (y nil (y (y g5 (y g37 (y g13 (y g4 (y (y nil (y g39 g40)) g42))))) g40)) g46))) (y (y g5
  (y (y g5 (y (y nil (y g12 (y g20 g25))) (y g13 (y g4 (y g47 (y (y nil (y g28 (y g5 (i nil (y (y nil (i (i nil
  g41) nil)) g1))))) g31)))))) (y g13 (y g4 (y g47 g49))))) (y (y nil (y g12 (y g20 g48))) (y (y g5 (y g38 (y g13
  (y (y nil (i g12 g3)) (y (y nil (y (y g5 (y g45 (y g13 (y g4 (y (y nil (y g4 g40)) g42))))) g40)) (y g44 (y g30
  (i (y nil nil) g24)))))))) (y (y g5 (y (y g5 (y (y g5 (y g26 (y g20 (i g5 g19)))) (y g13 (y g4 (y g29 g49)))))
  g35)) (y (y nil (y (y g5 (y g37 (y g13 (y g4 (y (y nil (y g28 g40)) g42))))) g40)) g46))))))
end

def okP3 : Groups → Bool
  | [] => true
  | [(Z, n)] => cert3.has Z && (decide (Z = []) || decide (1 ≤ n))
  | (Z, n) :: p :: ps => cert3.has Z && decide (2 ≤ n) && okP3 (p :: ps)

/-- Unverified: the word that a group which starts a birth has become when the head leaves it in state C. -/
def backWord (X : Word) : Option (Nat × Word) :=
  match findV 2000 0 (X ++ wn 2, false :: cR, .F) with
  | some (s, true) =>
    match bsteps trans s (X ++ wn 2, false :: cR, .F) with
    | some (l, _, _) => some (s, (l.drop 14).take (l.length - 21))
    | none => none
  | _ => none

/-- A run that ends to the right in state B, read as blocks and groups. -/
def turnB (x : Word) : Option (Nat × Groups) :=
  match findV 2000 0 (x, false :: cR, .F) with
  | some (s, true) =>
    match bsteps trans s (x, false :: cR, .F) with
    | some (l, [], .B) => parse l
    | _ => none
  | _ => none

/-- One visit to `X` with two blocks on its left stays in `cert3`; if the head gets through, a return in state C restores
`X`; if `X` starts a birth, the head turns there the next time. -/
def ok3 (X : Word) : Bool :=
  match visit X with
  | some (.turn _ ps) => okP3 ps
  | some (.thru C _ ps) => okP3 ps &&
    match findV 4000 0 (tc, C, .C) with
    | some (s, true) => decide (bsteps trans s (tc, C, .C) = some (tc ++ (wL ++ (X ++ wL)), [], .C))
    | _ => false
  | none =>
    match backWord X with
    | some (s, X') => decide (bsteps trans s (X ++ wn 2, false :: cR, .F) = some (tc ++ (wL ++ (X' ++ wn 1)), [], .C)) &&
      match turnB (X' ++ wn 1) with
      | some (_, ps) => okP3 ps
      | none => false
    | none => false

set_option maxHeartbeats 0 in
theorem cert3_ok {X : Word} (hX : cert3.has X = true) : ok3 X = true := by
  refine Trie.ok_of_parts (by decide +kernel) (fun a b c d e f => ?_) hX
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide +kernel

theorem turnB_spec {x : Word} {o : Nat} {ps : Groups} (h : turnB x = some (o, ps)) :
    ps ≠ [] ∧ ∀ Y : Tape, Ret 0 (app x Y) o (app (flat ps) Y) := by
  unfold turnB at h
  split at h
  · rename_i s _
    split at h
    · rename_i l hb
      obtain ⟨h1, h2⟩ := parse_spec h
      refine ⟨h1, fun Y => .turn fun R => ⟨s, ?_⟩⟩
      have := bsteps_spec trans s hb Y R
      rw [h2] at this
      exact this
    · cases h
  · cases h

/-- What the check says about a group. -/
theorem group_cases {X : Word} (hX : cert3.has X = true) : ∃ o ps, okP3 ps = true ∧ ps ≠ [] ∧
    ((∃ j, j ≤ 1 ∧ ∀ Y : Tape, Ret j (app X (rep 2 wL Y)) o (app (flat ps) Y)) ∨ ∃ C, Thru X C o ps) := by
  have hv := cert3_ok hX
  unfold ok3 at hv
  split at hv
  · rename_i o ps he
    obtain ⟨hne, s, hs⟩ := visit_turn he
    exact ⟨o, ps, hv, hne, Or.inl ⟨0, by omega, fun Y => .turn fun R => ⟨s, hs Y R⟩⟩⟩
  · rename_i C o ps he
    rw [Bool.and_eq_true] at hv
    obtain ⟨hv, hc⟩ := hv
    obtain ⟨hne, h1, h2⟩ := visit_thru he
    refine ⟨o, ps, hv, hne, Or.inr ⟨C, h1, h2, ?_⟩⟩
    split at hc
    · rename_i s _
      refine ⟨s, fun Y R => ?_⟩
      have := bsteps_spec trans s (of_decide_eq_true hc) Y R
      simp only [← app_app] at this
      exact this
    · cases hc
  · split at hv
    · rename_i s X' _
      rw [Bool.and_eq_true] at hv
      obtain ⟨hb, hv⟩ := hv
      split at hv
      · rename_i o ps ht
        obtain ⟨hne, h2⟩ := turnB_spec ht
        refine ⟨o, ps, hv, hne, Or.inl ⟨1, by omega, fun Y => .back (Y1 := app (X' ++ wn 1) Y) (fun R => ⟨s, ?_⟩) (h2 Y)⟩⟩
        have := bsteps_spec trans s (of_decide_eq_true hb) Y R
        rw [← app_app, app_wn, ← app_app, ← app_app] at this
        exact this
      · cases hv
    · cases hv

/-! ## The right end during a birth -/

/-- `n` blank cells. -/
def z (n : Nat) : Word := List.replicate n false

theorem app_z (x : Word) (n : Nat) : app (x ++ z n) blank = app x blank := by
  rw [← app_app]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => simp only [z, List.replicate_succ, app_cons] at ih ⊢; rw [ih]; exact cons_false_blank

/-- Cells as written, in reading order. -/
def rr (s : String) : Word := s.toList.map (· == '1')

/-- What lies right of the head's turning point after `j` passes in state C (reading order; the cells beyond are blank). -/
def rE : Nat → Word
  | 0 => []
  | 1 => rr "01111111110011111"
  | 2 => rr "0111111111001111111110011111"
  | 3 => rr "011111111100111111111001111111110011111"
  | 4 => rr "01111111110011111111100111111111001111111110011111"
  | 5 => rr "0111111111001111111110011111111100111111111001111111110011111"
  | 6 => rr "011111111100111111111001111111110011111111100111111111001111111110011111"
  | _ => rr "01111111110011111111100111111111001111111110011111111100111111111001111111110011111"

/-- The group that a birth with `j` passes in state C leaves. -/
def newG : Nat → Word
  | 1 => rd "0101"
  | 2 => rd "010101011110101"
  | 3 => rd "01010101111010101011110101"
  | 4 => rd "0101010111101010101111010101011110101"
  | 5 => rd "010101011110101010111101010101111010101011110101"
  | 6 => rd "01010101111010101011110101010111101010101111010101011110101"
  | _ => rd "0101010111101010101111010101011110101010111101010101111010101011110101"

/-- blocks used by the turn at the right end -/
def kE : Nat → Nat
  | 0 => 2 | _ => 1

theorem newG_mem : ∀ j, j < 8 → 0 < j → cert3.has (newG j) = true := by decide +kernel

private theorem endC_of {k p q s : Nat} {E E' : Word}
    (h : bsteps trans s (tc ++ wn k, E ++ z p, .C) = some ([], false :: (cR ++ (E' ++ z q)), .F)) (Y : Tape) :
    ∃ S, steps S ⟨app tc (rep k wL Y), app E blank, .C⟩ = some ⟨Y, cons false (app cR (app E' blank)), .F⟩ := by
  have := bsteps_spec trans s h Y blank
  rw [app_z, ← app_app, app_wn, app_cons, ← app_app, app_z] at this
  exact ⟨s, this⟩

theorem endC (j : Nat) (hj : j < 7) (Y : Tape) :
    ∃ S, steps S ⟨app tc (rep (kE j) wL Y), app (rE j) blank, .C⟩ =
      some ⟨Y, cons false (app cR (app (rE (j + 1)) blank)), .F⟩ := by
  match j, hj with
  | 0, _ => exact endC_of (k := 2) (p := 5) (q := 1) (s := 77) (by decide +kernel) Y
  | 1, _ => exact endC_of (k := 1) (p := 6) (q := 1) (s := 286) (by decide +kernel) Y
  | 2, _ => exact endC_of (k := 1) (p := 6) (q := 1) (s := 418) (by decide +kernel) Y
  | 3, _ => exact endC_of (k := 1) (p := 6) (q := 1) (s := 550) (by decide +kernel) Y
  | 4, _ => exact endC_of (k := 1) (p := 6) (q := 1) (s := 682) (by decide +kernel) Y
  | 5, _ => exact endC_of (k := 1) (p := 6) (q := 1) (s := 814) (by decide +kernel) Y
  | 6, _ => exact endC_of (k := 1) (p := 6) (q := 1) (s := 946) (by decide +kernel) Y

private theorem endN_of {p s : Nat} {E G : Word}
    (h : bsteps trans s (t6, E ++ z p, .B) = some (t6 ++ (wL ++ (G ++ wL)), [], .B)) (Y : Tape) :
    ∃ S, steps S ⟨app t6 Y, app E blank, .B⟩ = some ⟨app t6 (rep 1 wL (app G (rep 1 wL Y))), blank, .B⟩ := by
  have := bsteps_spec trans s h Y blank
  rw [app_z] at this
  simp only [← app_app] at this
  exact ⟨s, this⟩

theorem endN (j : Nat) (h0 : 0 < j) (hj : j < 8) (Y : Tape) :
    ∃ S, steps S ⟨app t6 Y, app (rE j) blank, .B⟩ =
      some ⟨app t6 (rep 1 wL (app (newG j) (rep 1 wL Y))), blank, .B⟩ := by
  match j, h0, hj with
  | 1, _, _ => exact endN_of (p := 1) (s := 34) (by decide +kernel) Y
  | 2, _, _ => exact endN_of (p := 1) (s := 55) (by decide +kernel) Y
  | 3, _, _ => exact endN_of (p := 1) (s := 76) (by decide +kernel) Y
  | 4, _, _ => exact endN_of (p := 1) (s := 97) (by decide +kernel) Y
  | 5, _, _ => exact endN_of (p := 1) (s := 118) (by decide +kernel) Y
  | 6, _, _ => exact endN_of (p := 1) (s := 139) (by decide +kernel) Y
  | 7, _, _ => exact endN_of (p := 1) (s := 160) (by decide +kernel) Y

/-- From the turn at the right end after `i` passes in state C to the next record: `Y'` is next to the right run, or a new
group stands between them. -/
theorem birth_run {j o : Nat} {Y Y' : Tape} (hr : Ret j Y o Y') : ∀ i m : Nat, i + j < 8 → (i = 0 → 1 ≤ m) →
    ∃ n T, 1 ≤ n ∧ (T = Y' ∨ ∃ X r, cert3.has X = true ∧ 1 ≤ r ∧ T = app X (rep r wL Y')) ∧
      ∃ S, steps S ⟨rep m wL Y, cons false (app cR (app (rE i) blank)), .F⟩ = some ⟨app t6 (rep n wL T), blank, .B⟩ := by
  have hl : ∀ (m : Nat) (Y E : Tape), steps (7 * m) ⟨rep m wL Y, cons false (app cR E), .F⟩ =
      some ⟨Y, cons false (app cR (rep m cR E)), .F⟩ := by
    intro m Y E
    have h1 := lm m Y (app cR E)
    have e : rep m cR (app cR E) = app cR (rep m cR E) := by rw [rep_app_comm]; rfl
    rwa [e] at h1
  induction hr with
  | @turn Y Y' o h =>
    intro i m hi hm
    obtain ⟨S, h⟩ := h (rep m cR (app (rE i) blank))
    have h3 := rm m (rep o wL Y') (app (rE i) blank)
    rw [← rep_add] at h3
    have h4 := steps_seq trans (steps_seq trans (hl m Y _) h) h3
    by_cases h0 : i = 0
    · subst h0
      have := hm rfl
      exact ⟨m + o, Y', by omega, Or.inl rfl, _, h4⟩
    · obtain ⟨S2, h5⟩ := endN i (by omega) (by omega) (rep (m + o) wL Y')
      rw [← rep_add] at h5
      exact ⟨1, _, Nat.le_refl _, Or.inr ⟨newG i, 1 + (m + o), newG_mem i (by omega) (by omega), by omega, rfl⟩, _,
        steps_seq trans h4 h5⟩
  | @back Y Y1 Y' j o h _ ih =>
    intro i m hi hm
    obtain ⟨S, h⟩ := h (rep m cR (app (rE i) blank))
    obtain ⟨S2, h3⟩ := cross_c m (app wL Y1) (app (rE i) blank)
    have e : rep m wL (app wL Y1) = rep (m + 1) wL Y1 := rep_app_comm m wL Y1
    obtain ⟨m', hk⟩ : ∃ m', m + 1 = kE i + m' := by
      refine ⟨m + 1 - kE i, ?_⟩
      have : kE i ≤ m + 1 := by
        unfold kE
        split
        · have := hm rfl; omega
        · omega
      omega
    rw [e, hk, rep_add] at h3
    obtain ⟨S3, h4⟩ := endC i (by omega) (rep m' wL Y1)
    obtain ⟨n, T, h1, h2, S4, h5⟩ := ih (i + 1) m' (by omega) (by omega)
    exact ⟨n, T, h1, h2, _, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (hl m Y _) h) h3) h4) h5⟩

end H66058
