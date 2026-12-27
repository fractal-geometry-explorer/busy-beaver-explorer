import Births
import Reach
import Sibling

/-!
# From blank tape, a halt needs a crowd of at least four walls

The left end of the tape, the sweeps that reach it, and the result (tools in `Births.lean`).

* `certL` is a closed set of 1,255 left ends: 1101, 111111, 111101111 alone or with one or two walls, 0 or 1 block apart,
  and what they turn into.
* `halt_needs_crowd_from_blank`: if the machine halts from blank tape, it first reaches a record with a crowd
  (`Crowd3`): neighbouring groups with exactly one block between them whose joined word is not known.  Up to three single
  walls, or a bare left end and up to two, never are one (`three_walls_no_crowd`, `left_two_no_crowd`).
* `H175040.halt_needs_crowd` is the same for the mirror twin 1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD.
-/

namespace H66058

open TM

/-! ## A visit to the left end -/

/-- What a visit to the left end does: `turn o ps L`: the head comes back in state B, with `o` blocks, then the groups `ps`
and the left end `L`; `back L`: it comes back in state C, and the left end is `L`. -/
inductive LVisit where
  | turn (o : Nat) (ps : Groups) (L : Word)
  | back (L : Word)
deriving DecidableEq

/-- Unverified: a word without the blank cells at its end. -/
def trim (x : Word) : Word := (x.reverse.dropWhile (· == false)).reverse

/-- Unverified: the groups before the last piece, and that piece. -/
def lastL : Groups → Groups × Word
  | [] => ([], [])
  | [(X, _)] => ([], X)
  | p :: q :: gs => (p :: (lastL (q :: gs)).1, (lastL (q :: gs)).2)

/-- The visit, by a bounded run on the left end and 12 blank cells; the reading is checked. -/
def visitL (L : Word) : Option LVisit :=
  match findV 4000 0 (L ++ z 12, false :: cR, .F) with
  | some (s, true) =>
    match bsteps trans s (L ++ z 12, false :: cR, .F) with
    | some (l, [], .B) =>
      let q := lead 64 (l.drop 6)
      let g := lastL (cutG 400 [] (trim q.2))
      if l = t6 ++ (wn q.1 ++ (flat g.1 ++ (g.2 ++ z (l.length - (t6 ++ (wn q.1 ++ (flat g.1 ++ g.2))).length))))
      then some (.turn q.1 g.1 g.2) else none
    | some (l, [], .C) =>
      let L' := trim (l.drop 14)
      if l ++ z 1 = tc ++ (wL ++ (L' ++ z (l.length + 1 - (tc ++ (wL ++ L')).length))) then some (.back L') else none
    | _ => none
  | _ => none

theorem app_z' (x y : Word) (n : Nat) : app (x ++ (y ++ z n)) blank = app x (app y blank) := by
  rw [← app_app, app_z]

theorem flat_tape : ∀ (ps : Groups) (Y : Tape), app (flat ps) Y = gtape ps Y
  | [], _ => rfl
  | (X, n) :: ps, Y => by
    simp only [flat, gtape, ← app_app, app_wn, flat_tape ps Y]

theorem visitL_turn {L L' : Word} {o : Nat} {ps : Groups} (h : visitL L = some (.turn o ps L')) :
    ∀ R : Tape, ∃ s, steps s ⟨app L blank, cons false (app cR R), .F⟩ =
      some ⟨app t6 (rep o wL (gtape ps (app L' blank))), R, .B⟩ := by
  unfold visitL at h
  split at h
  · rename_i s _
    split at h
    · rename_i l hb
      simp only at h
      split at h
      · rename_i hl
        simp only [Option.some.injEq, LVisit.turn.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        intro R
        have := bsteps_spec trans s hb blank R
        rw [app_z, hl] at this
        rw [← app_app, ← app_app, app_wn, ← app_app, app_z, flat_tape] at this
        exact ⟨s, this⟩
      · cases h
    · simp only at h
      split at h
      · cases h
      · cases h
    · cases h
  · cases h

theorem visitL_back {L L' : Word} (h : visitL L = some (.back L')) :
    ∀ R : Tape, ∃ s, steps s ⟨app L blank, cons false (app cR R), .F⟩ =
      some ⟨app tc (app wL (app L' blank)), R, .C⟩ := by
  unfold visitL at h
  split at h
  · rename_i s _
    split at h
    · simp only at h
      split at h
      · cases h
      · cases h
    · rename_i l hb
      simp only at h
      split at h
      · rename_i hl
        simp only [Option.some.injEq, LVisit.back.injEq] at h
        subst h
        intro R
        have := bsteps_spec trans s hb blank R
        rw [app_z, ← app_z l 1, hl, ← app_app, ← app_app, app_z] at this
        exact ⟨s, this⟩
      · cases h
    · cases h
  · cases h

/-! The closed set of left ends. -/

section
open Trie
private def l1 := i nil (y nil nil)
private def l2 := i nil l1
private def l3 := i nil (i (i nil (i nil l2)) l1)
private def l4 := i nil (i (i nil (i l2 (i nil l3))) l2)
private def l5 := i nil (i l4 l1)
private def l6 := y nil l5
private def l7 := i nil (i l2 l6)
private def l8 := y l4 l1
private def l9 := i nil l8
private def l10 := y nil l9
private def l11 := i nil (i l7 l10)
private def l12 := i nil (i l2 (i nil l5))
private def l13 := i nil (y l7 (y (i nil (i l12 l2)) l9))
private def l14 := i nil l9
private def l15 := i nil (i l2 l14)
private def l16 := i nil (i l2 (y nil l3))
private def l17 := i nil (i l16 l10)
private def l18 := y nil l8
private def l19 := y l4 l18
private def l20 := y l17 l19
private def l21 := i nil l18
private def l22 := y (i nil (y (i nil (y l13 (y l11 (y l2 (y l15 l20))))) l21)) l20
private def l23 := y l11 (y l2 l22)
private def l24 := i nil (i l12 nil)
private def l25 := i nil (i l7 (y l24 l5))
private def l26 := i l17 l19
private def l27 := i nil (i l25 (y (i nil (i l7 l6)) (i l2 (i l15 l26))))
private def l28 := y nil l18
private def l29 := y l17 l22
private def l30 := i nil (i l27 l14)
/-- The closed set of left ends. -/
def certL : Trie := y l11 (y (i l11 (y (i nil (y l13 l23)) (y (i nil (y (i nil (i l13 (y l11 (y l2 (y (i nil (y
  l27 l21)) l20))))) l28)) l29))) (y (i nil (y (i nil (y l25 (y l11 (i l2 (y l30 l26))))) (y l11 (y l2 (y l30
  l20))))) (y (i nil (i l7 (y l24 l9))) (y (i nil (i l25 (y l11 (y (i nil (i l12 (y nil nil))) (y (i nil (y (i nil
  (i l13 (y l11 (y l2 (y (i nil (y l2 l21)) l20))))) l21)) l20))))) (y (i nil (y (i nil (y l13 (y l11 (y l2 (y (i
  nil (i l16 l14)) l20))))) l23)) (y (i nil (y (i nil (i l13 (y l11 (y l2 (y (i nil (y l16 l21)) l20))))) l28))
  l29))))))
end

/-- Follow the passes in state C until the head comes back in state B: their number, then that visit. -/
def birthL : Nat → Word → Option (Nat × Groups × Word)
  | 0, _ => none
  | f + 1, L =>
    match visitL L with
    | some (.turn _ ps L') => some (0, ps, L')
    | some (.back L') =>
      match birthL f L' with
      | some (j, ps, L'') => some (j + 1, ps, L'')
      | none => none
    | none => none

/-- From `L` at most seven passes in state C; then groups of `cert3` and a left end of `certL`. -/
def okL (L : Word) : Bool :=
  match birthL 9 L with
  | some (j, ps, L') => decide (j < 8) && ps.all (fun p => cert3.has p.1 && decide (1 ≤ p.2)) && certL.has L'
  | none => false

set_option maxHeartbeats 0 in
theorem certL_ok {L : Word} (hL : certL.has L = true) : okL L = true := by
  refine Trie.ok_of_parts (by decide +kernel) (fun a b c d e f => ?_) hL
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide +kernel

/-! ## One sweep of the whole tape -/

/-- Groups of `cert3` with at least `k` blocks on the left of each. -/
def Good3 (k : Nat) (gs : Groups) : Prop := ∀ p ∈ gs, cert3.has p.1 = true ∧ k ≤ p.2
/-- The same with `k = 1`; a group that has cancelled may have no block. -/
def Good03 (gs : Groups) : Prop := ∀ p ∈ gs, cert3.has p.1 = true ∧ (p.1 = [] ∨ 1 ≤ p.2)

theorem okP3_good : ∀ (ps : Groups) (m : Nat), okP3 ps = true → Good03 (addLast ps m)
  | [], _, _ => fun _ hp => by cases hp
  | [(Z, n)], m, h => by
    simp only [okP3, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    intro p hp
    simp only [addLast, List.mem_singleton] at hp
    subst hp
    exact ⟨h.1, h.2.imp id fun h => by omega⟩
  | (Z, n) :: q :: ps, m, h => by
    simp only [okP3, Bool.and_eq_true, decide_eq_true_eq] at h
    intro p hp
    simp only [addLast, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨h.1.1, Or.inr (by have := h.1.2; omega)⟩
    · exact okP3_good (q :: ps) m h.2 p (by simpa only [List.mem_cons] using hp)

theorem good03_append {a b : Groups} (ha : Good03 a) (hb : Good03 b) : Good03 (a ++ b) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact ha p hp
  · exact hb p hp

theorem birthL_ret : ∀ (f : Nat) (L : Word) (j : Nat) (ps : Groups) (L' : Word), birthL f L = some (j, ps, L') →
    ∃ o, Ret j (app L blank) o (gtape ps (app L' blank))
  | 0, _, _, _, _, h => by cases h
  | f + 1, L, j, ps, L', h => by
    unfold birthL at h
    split at h
    · rename_i o ps2 L2 hv
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨o, .turn (visitL_turn hv)⟩
    · rename_i L2 hv
      split at h
      · rename_i i2 ps2 L3 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨o, h⟩ := birthL_ret f L2 i2 ps2 L3 hr
        exact ⟨o, .back (visitL_back hv) h⟩
      · cases h
    · cases h

/-- The whole tape left of the right run sends the head back, and stays of the same kind. -/
theorem tape_ret (L : Word) (hL : certL.has L = true) : ∀ gs : Groups, Good3 2 gs →
    ∃ j o gs' L', j < 8 ∧ Good03 gs' ∧ certL.has L' = true ∧ Ret j (gtape gs (app L blank)) o (gtape gs' (app L' blank))
  | [], _ => by
    have hk := certL_ok hL
    unfold okL at hk
    split at hk
    · rename_i j ps L' hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hk
      obtain ⟨⟨h6, hps⟩, hL'⟩ := hk
      obtain ⟨o, h⟩ := birthL_ret 9 L j ps L' hb
      exact ⟨j, o, ps, L', h6, fun p hp => ⟨(hps p hp).1, Or.inr (hps p hp).2⟩, hL', h⟩
    · cases hk
  | (X, n) :: gs, hg => by
    obtain ⟨hX, hn⟩ := hg (X, n) (List.mem_cons_self ..)
    simp only at hX hn
    obtain ⟨a, rfl⟩ : ∃ a, n = 2 + a := ⟨n - 2, by omega⟩
    have hg' : Good3 2 gs := fun p hp => hg p (List.mem_cons_of_mem _ hp)
    obtain ⟨o, ps, hp, hne, ⟨j, hj, h⟩ | ⟨C, h⟩⟩ := group_cases hX
    · refine ⟨j, o, addLast ps a ++ gs, L, by omega, good03_append (okP3_good ps a hp) fun p hp => ?_, hL, ?_⟩
      · exact ⟨(hg' p hp).1, Or.inr (by have := (hg' p hp).2; omega)⟩
      · rw [gtape_addLast ps a gs _ hne]
        simp only [gtape, rep_add]
        exact h _
    · obtain ⟨j, o', gs', L', hj, hg2, hL', hr⟩ := tape_ret L hL gs hg'
      refine ⟨j, o, addLast ps (a + o') ++ gs', L', hj, good03_append (okP3_good ps _ hp) hg2, hL', ?_⟩
      rw [gtape_addLast ps _ gs' _ hne]
      exact thru_ret h a hr

/-- The record with `n0` blocks at the right end, the groups `gs` and the left end `L`. -/
def recL (n0 : Nat) (gs : Groups) (L : Word) : Config := recG n0 gs (app L blank)

/-- **One full sweep.**  From a record with groups of `cert3` at least 2 blocks apart and a left end of `certL`, the next
record (after a birth, if one starts) has groups of `cert3` and a left end of `certL` again. -/
theorem full_sweep (n0 : Nat) (gs : Groups) (L : Word) (h0 : 1 ≤ n0) (hg : Good3 2 gs) (hL : certL.has L = true) :
    ∃ n0' gs' L', 1 ≤ n0' ∧ Good03 gs' ∧ certL.has L' = true ∧ ReachGe trans (recL n0 gs L) (recL n0' gs' L') 1 := by
  obtain ⟨j, o, gs', L', hj, hg', hL', hr⟩ := tape_ret L hL gs hg
  obtain ⟨n, T, hn, hT, S, h⟩ := birth_run hr 0 n0 (by omega) fun _ => h0
  have h := steps_seq trans (right_end (rep n0 wL (gtape gs (app L blank)))) h
  rcases hT with rfl | ⟨X, r, hX, hr1, rfl⟩
  · exact ⟨n, gs', L', hn, hg', hL', _, by omega, h⟩
  · refine ⟨n, (X, r) :: gs', L', hn, fun p hp => ?_, hL', _, by omega, h⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hX, Or.inr hr1⟩
    · exact hg' p hp

theorem clean_good3 : ∀ (gs : Groups), Good03 gs → Good3 1 (clean gs).2
  | [], _ => fun _ hp => by cases hp
  | (X, n) :: gs, h => by
    have ih := clean_good3 gs fun p hp => h p (List.mem_cons_of_mem _ hp)
    obtain ⟨h1, h2⟩ := h (X, n) (List.mem_cons_self ..)
    simp only [clean]
    split
    · exact ih
    · rename_i hne
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨h1, ?_⟩
        rcases h2 with h2 | h2
        · exact absurd h2 hne
        · simp only at h2 ⊢; omega
      · exact ih p hp

/-! ## Crowds -/

/-- The word of the groups `b` and then `T`, with one block between neighbours. -/
def glue : Groups → Word → Word
  | [], T => T
  | (X, _) :: b, T => X ++ (wL ++ glue b T)

/-- A crowd: some groups `b`, with exactly one block on the left of each, whose joined word is unknown: together with the
next group (which has at least 2 blocks on its left) it is not in `cert3`, or together with the left end not in `certL`. -/
def Crowd3 (gs : Groups) (L : Word) : Prop :=
  ∃ a b, b ≠ [] ∧ (∀ q ∈ b, q.2 = 1) ∧
    ((∃ Z m r, gs = a ++ (b ++ (Z, m) :: r) ∧ 2 ≤ m ∧ cert3.has (glue b Z) = false) ∨
      (gs = a ++ b ∧ certL.has (glue b L) = false))

/-- How the front of the list `gs'` comes from `gs`: the groups up to the first long run are joined to one. -/
def Front (gs gs' : Groups) (L L' : Word) : Prop :=
  ∃ b, (∀ q ∈ b, q.2 = 1) ∧
    ((∃ Z m r r', gs = b ++ (Z, m) :: r ∧ 2 ≤ m ∧ gs' = (glue b Z, m) :: r') ∨ (gs = b ∧ gs' = [] ∧ L' = glue b L))

/-- A list of groups at least 1 block apart has a crowd, or its close groups can be read as single groups. -/
theorem settle (L : Word) (hL : certL.has L = true) : ∀ gs : Groups, Good3 1 gs →
    Crowd3 gs L ∨ ∃ gs' L', Good3 2 gs' ∧ certL.has L' = true ∧
      gtape gs' (app L' blank) = gtape gs (app L blank) ∧ Front gs gs' L L'
  | [], _ => Or.inr ⟨[], L, (fun _ hp => by cases hp), hL, rfl, [], (fun _ hp => by cases hp), Or.inr ⟨rfl, rfl, rfl⟩⟩
  | (X, n) :: gs, h => by
    obtain ⟨hX, hn⟩ := h (X, n) (List.mem_cons_self ..)
    simp only at hX hn
    rcases settle L hL gs fun p hp => h p (List.mem_cons_of_mem _ hp) with ⟨a, b, hb, h1, hc⟩ | ⟨gs', L', g, hL', ht, b, h1, hf⟩
    · refine Or.inl ⟨(X, n) :: a, b, hb, h1, ?_⟩
      rcases hc with ⟨Z, m, r, e, hc⟩ | ⟨e, hc⟩
      · exact Or.inl ⟨Z, m, r, by rw [e]; rfl, hc⟩
      · exact Or.inr ⟨by rw [e]; rfl, hc⟩
    · by_cases hn2 : 2 ≤ n
      · refine Or.inr ⟨(X, n) :: gs', L', ?_, hL', by simp only [gtape, ht], [], (fun _ hp => by cases hp),
          Or.inl ⟨X, n, gs, gs', rfl, hn2, rfl⟩⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hX, hn2⟩
        · exact g p hp
      · obtain rfl : n = 1 := by omega
        have h1' : ∀ q ∈ (X, 1) :: b, q.2 = 1 := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · rfl
          · exact h1 q hq
        rcases hf with ⟨Z, m, r, r', e, hm, e'⟩ | ⟨e, e', eL⟩
        · by_cases hc : cert3.has (glue ((X, 1) :: b) Z) = true
          · refine Or.inr ⟨(glue ((X, 1) :: b) Z, m) :: r', L', ?_, hL', ?_, (X, 1) :: b, h1',
              Or.inl ⟨Z, m, r, r', by rw [e]; rfl, hm, rfl⟩⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · exact ⟨hc, hm⟩
              · exact g p (by rw [e']; exact List.mem_cons_of_mem _ hp)
            · rw [e'] at ht
              simp only [gtape, glue, ← app_app, rep_one] at ht ⊢
              rw [ht]
          · exact Or.inl ⟨[], (X, 1) :: b, List.cons_ne_nil _ _, h1',
              Or.inl ⟨Z, m, r, by rw [e]; rfl, hm, Bool.eq_false_iff.mpr hc⟩⟩
        · by_cases hc : certL.has (glue ((X, 1) :: b) L) = true
          · refine Or.inr ⟨[], glue ((X, 1) :: b) L, (fun _ hp => by cases hp), hc, ?_, (X, 1) :: b, h1',
              Or.inr ⟨by rw [e], rfl, rfl⟩⟩
            rw [e', eL] at ht
            simp only [gtape, glue, ← app_app, rep_one] at ht ⊢
            rw [ht]
          · exact Or.inl ⟨[], (X, 1) :: b, List.cons_ne_nil _ _, h1',
              Or.inr ⟨by rw [e]; rfl, Bool.eq_false_iff.mpr hc⟩⟩

/-! ## The result -/

/-- From a record of this kind, for every `k`: another one is reached after at least `k` steps, or a crowd is reached. -/
theorem goes_onL (n0 : Nat) (gs : Groups) (L : Word) (h0 : 1 ≤ n0) (hg : Good3 2 gs) (hL : certL.has L = true) : ∀ k : Nat,
    (∃ n0' gs' L', 1 ≤ n0' ∧ Good3 2 gs' ∧ certL.has L' = true ∧ ReachGe trans (recL n0 gs L) (recL n0' gs' L') k) ∨
    (∃ n0' gs' L', Good3 1 gs' ∧ certL.has L' = true ∧ Crowd3 gs' L' ∧ ReachGe trans (recL n0 gs L) (recL n0' gs' L') 0)
  | 0 => Or.inl ⟨n0, gs, L, h0, hg, hL, ReachGe.refl trans _⟩
  | k + 1 => by
    rcases goes_onL n0 gs L h0 hg hL k with ⟨n1, g1, L1, a1, b1, c1, r1⟩ | h
    · obtain ⟨n2, g2, L2, a2, b2, c2, r2⟩ := full_sweep n1 g1 L1 a1 b1 c1
      have e : recL n2 g2 L2 = recL (n2 + (clean g2).1) (clean g2).2 L2 := by
        unfold recL recG
        rw [clean_tape g2, ← rep_add]
      rw [e] at r2
      rcases settle L2 c2 _ (clean_good3 g2 b2) with hc | ⟨g3, L3, a3, b3, ht, _⟩
      · exact Or.inr ⟨_, _, _, clean_good3 g2 b2, c2, hc, (r1.trans trans r2).mono trans (Nat.zero_le _)⟩
      · have e2 : recL (n2 + (clean g2).1) (clean g2).2 L2 = recL (n2 + (clean g2).1) g3 L3 := by
          unfold recL recG
          rw [ht]
        rw [e2] at r2
        exact Or.inl ⟨_, _, _, by omega, a3, b3, r1.trans trans r2⟩
    · exact Or.inr h

theorem halt_needs_crowdL (n0 : Nat) (gs : Groups) (L : Word) (h0 : 1 ≤ n0) (hg : Good3 2 gs) (hL : certL.has L = true)
    (hh : Halts trans (recL n0 gs L)) :
    ∃ n0' gs' L' S, Good3 1 gs' ∧ certL.has L' = true ∧ Crowd3 gs' L' ∧ steps S (recL n0 gs L) = some (recL n0' gs' L') := by
  obtain ⟨N, d, h1, h2⟩ := hh
  rcases goes_onL n0 gs L h0 hg hL (N + 1) with ⟨_, _, _, _, _, _, r⟩ | ⟨a, b, c, h, h', h'', S, _, r⟩
  · obtain ⟨e, he⟩ := r.runs trans
    rw [no_more N _ _ h1 h2] at he
    cases he
  · exact ⟨a, b, c, S, h, h', h'', r⟩

theorem record_recL : ∀ (lam n0 : Nat) (ws : List (Nat × Nat)),
    record lam n0 ws = recL n0 (ws.map fun p => (wlit p.1, p.2)) (lamL lam) := by
  intro lam n0 ws
  have : ∀ Y, walls ws Y = gtape (ws.map fun p => (wlit p.1, p.2)) Y := by
    intro Y
    induction ws with
    | nil => rfl
    | cons p ws ih => simp only [walls, List.map_cons, gtape, ih]
  simp only [record, recL, recG, this]

/-- **From blank tape, a halt needs a crowd.** -/
theorem halt_needs_crowd_from_blank (hh : Halts trans (blankCfg .A)) :
    ∃ n0 gs L S, Good3 1 gs ∧ certL.has L = true ∧ Crowd3 gs L ∧ steps S (blankCfg .A) = some (recL n0 gs L) := by
  have h := reach_total
  rw [record_recL] at h
  have hh' := (halts_iff_of_steps' trans h).mp hh
  obtain ⟨n0, gs, L, S, a, b, c, r⟩ := halt_needs_crowdL _ _ _ (by decide)
    (by unfold Good3; decide +kernel) (by decide +kernel) hh'
  exact ⟨n0, gs, L, _, a, b, c, steps_seq trans h r⟩

/-! ## What is never a crowd -/

/-- Two or three single walls with 0 or 1 block between neighbours are a word of `cert3`. -/
theorem triple_mem : ((List.range 10).all fun s => (List.range 10).all fun t =>
    [[], wL].all fun g => cert3.has (wlit s ++ (g ++ wlit t)) && (List.range 10).all fun u =>
      [[], wL].all fun h => cert3.has (wlit s ++ (g ++ (wlit t ++ (h ++ wlit u))))) = true := by decide +kernel

/-- The three left ends with one or two single walls are in `certL`. -/
theorem left_mem : ((List.range 3).all fun l => (List.range 10).all fun s =>
    [[], wL].all fun g => certL.has (wlit s ++ (g ++ lamL l)) && (List.range 10).all fun t =>
      [[], wL].all fun h => certL.has (wlit t ++ (h ++ (wlit s ++ (g ++ lamL l))))) = true := by decide +kernel

private theorem mem_of_all {n : Nat} {f : Nat → Bool} (h : (List.range n).all f = true) {i : Nat} (hi : i < n) :
    f i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)

/-- **Three single walls, one block apart, are no crowd**: a crowd that ends at a group and consists of single walls has at
least four walls. -/
theorem three_walls_no_crowd (b : List Nat) (z : Nat) (hz : z < 10) (hb : ∀ s ∈ b, s < 10) (h0 : b ≠ [])
    (h : cert3.has (glue (b.map fun s => (wlit s, 1)) (wlit z)) = false) : 4 ≤ b.length + 1 := by
  match b, h0 with
  | [s], _ =>
    have := mem_of_all (mem_of_all triple_mem (hb s (by simp))) hz
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true] at this
    simp only [List.map, glue, this.2.1.1] at h
    cases h
  | [s, t], _ =>
    have := mem_of_all (mem_of_all triple_mem (hb s (by simp))) (hb t (by simp))
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true] at this
    have := mem_of_all this.2.1.2 hz
    simp only [Bool.and_eq_true] at this
    simp only [List.map, glue, this.2.1] at h
    cases h
  | _ :: _ :: _ :: _, _ => simp only [List.length_cons]; omega

/-- **A left end and two single walls, one block apart, are no crowd.** -/
theorem left_two_no_crowd (b : List Nat) (l : Nat) (hl : l < 3) (hb : ∀ s ∈ b, s < 10) (h0 : b ≠ [])
    (h : certL.has (glue (b.map fun s => (wlit s, 1)) (lamL l)) = false) : 3 ≤ b.length := by
  match b, h0 with
  | [s], _ =>
    have := mem_of_all (mem_of_all left_mem hl) (hb s (by simp))
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true] at this
    simp only [List.map, glue, this.2.1.1] at h
    cases h
  | [t, s], _ =>
    have := mem_of_all (mem_of_all left_mem hl) (hb s (by simp))
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true] at this
    have := mem_of_all this.2.1.2 (hb t (by simp))
    simp only [Bool.and_eq_true] at this
    simp only [List.map, glue, this.2.1] at h
    cases h
  | _ :: _ :: _ :: _, _ => simp only [List.length_cons]; omega

end H66058

namespace H175040

open TM H66058

/-- The mirrored record, head in state A at the left end. -/
def recR (n0 : Nat) (gs : Groups) (L : Word) : Cfg H66058.St := mirrorCfg ren (recL n0 gs L)

/-- **The same for 1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD**: from blank tape, a halt needs a crowd. -/
theorem halt_needs_crowd (hh : Halts trans (blankCfg .A)) :
    ∃ n0 gs L S, Good3 1 gs ∧ certL.has L = true ∧ Crowd3 gs L ∧ steps trans S (blankCfg .A) = some (recR n0 gs L) := by
  have e : H66058.record 1 72 [(0, 7), (3, 14), (9, 0)] = recL 72 [(wlit 0, 7), (wlit 3, 14)] (wlit 9 ++ lamL 1) := by
    simp only [H66058.record, recL, recG, walls, gtape, ← app_app, rep_zero]
  have hh' := halts_iff.mp hh
  rw [e] at hh'
  obtain ⟨n0, gs, L, S, a, b, c, r⟩ := halt_needs_crowdL _ _ _ (by decide)
    (by unfold Good3; decide +kernel) (by decide +kernel) hh'
  refine ⟨n0, gs, L, _, a, b, c, steps_seq trans reach_total (b := S) ?_⟩
  rw [H175040.record, e, steps_mirror, r]
  rfl

end H175040

#print axioms H66058.halt_needs_crowd_from_blank
#print axioms H175040.halt_needs_crowd
