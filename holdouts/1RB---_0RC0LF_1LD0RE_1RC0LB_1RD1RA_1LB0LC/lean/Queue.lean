import Cycle

/-! # The run of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC as a queue of blocks, one whole cycle at a time

`cycle_rule`: from one cycle start to the next the two nearest blocks, of half sizes `A` and `B`, leave, the counter
becomes `2A + 8B + 13`, every block between them and the last ones grows by one half unit, and what happens at the end
of the row is found by a run (`tailRun`) that sees only the last blocks and the last runs `(001)^(2w+1)`: it stops with
`none` as soon as it would have to look at a run it does not know, so its result holds for every list behind them.

`runQ` repeats this on a queue that never touches the blocks in the middle. -/

namespace H29687

open TM

/-! ## The run at the end of the row, for any list behind it -/

/-- What stands behind the list: the terminator with its counter, or nothing. -/
def endT : Option Nat → Tape
  | some m => term m
  | none => blank

/-- Known cells left (`L`, then blank tape) and right (`R`) of the head, then known entries `G`; behind them stands a list
that is not known, and then `endT m`. -/
structure Ost where
  L : List Bool
  q : St
  b : Bool
  R : List Bool
  G : List Nat
  m : Option Nat

def Ost.cfg (s : Ost) (F : List Nat) : Config :=
  ⟨app s.L blank, cons s.b (app s.R (entries s.G (entries F (endT s.m)))), s.q⟩

/-- The boundary shape read off the known cells: the runs up to the unknown list, and the cells left of the head. -/
def seen (s : Ost) : Option (List Nat × List Bool) :=
  match s.q, s.b, s.L, s.R with
  | .D, false, true :: true :: L, true :: r =>
    match readRuns r with
    | some (u, v, r3) =>
      match readE r3.length r3 with
      | some A => some (u :: v :: (A ++ s.G), L)
      | none => none
    | none => none
  | _, _, _, _ => none

theorem seen_spec {s : Ost} {l : List Nat} {L : List Bool} (h : seen s = some (l, L)) (F : List Nat) :
    s.cfg F = boundL (l ++ F) (app L blank) (endT s.m) ∧ ∃ u v E, l = u :: v :: E := by
  unfold seen at h
  split at h
  · next L' r hq hb hL hR =>
    split at h
    · next u v r3 hr3 =>
      split at h
      · next A hA =>
        cases h
        refine ⟨?_, u, v, _, rfl⟩
        unfold Ost.cfg
        rw [hq, hb, hL, hR]
        simp only [app_cons, List.cons_append]
        rw [readRuns_spec hr3, readE_spec _ _ _ _ hA]
        simp only [boundL, bound, List.append_assoc, entries_append]
      · cases h
    · cases h
  · cases h

/-- One step of the machine; `none` if it halts or an unknown entry would be read. -/
def stepO (s : Ost) : Option Ost :=
  match trans s.q s.b with
  | none => none
  | some (w, .L, q) => some ⟨s.L.tail, q, s.L.headD false, w :: s.R, s.G, s.m⟩
  | some (w, .R, q) =>
    match s.R, s.G with
    | c :: R, G => some ⟨w :: s.L, q, c, R, G, s.m⟩
    | [], e :: G => some ⟨w :: s.L, q, false, (List.replicate (2 * e + 1) [false, false, true]).flatten, G, s.m⟩
    | [], [] => none

theorem stepO_spec {s t : Ost} (h : stepO s = some t) (F : List Nat) : step (s.cfg F) = some (t.cfg F) := by
  unfold stepO at h
  split at h
  · cases h
  · next w q ht =>
    cases h
    show TM.step trans (s.cfg F) = _
    unfold TM.step
    have : trans (s.cfg F).st ((s.cfg F).r 0) = some (w, .L, q) := ht
    rw [this]
    cases hl : s.L <;> simp only [Ost.cfg, hl] <;> rfl
  · next w q ht =>
    have this : trans (s.cfg F).st ((s.cfg F).r 0) = some (w, .R, q) := ht
    split at h
    · next _ G c R hR =>
      cases h
      show TM.step trans (s.cfg F) = _
      unfold TM.step
      rw [this]
      simp only [Ost.cfg, hR]
      rfl
    · next e G hR hG =>
      cases h
      show TM.step trans (s.cfg F) = _
      unfold TM.step
      rw [this]
      simp only [Ost.cfg, hR, hG, app_replicate, app_nil, entries]
      rw [rep_odd]
      rfl
    · cases h

/-- Rounds and steps until the boundary shape comes up with neither terminator nor counter. Returns the known runs and
the cells left of the head. -/
def tailRun : Nat → Ost → Option (List Nat × List Bool)
  | 0, _ => none
  | f + 1, s =>
    match seen s, s.m with
    | some (l, L), none => some (l, L)
    | some (l, L), some 0 => tailRun f ⟨L.tail, .C, L.headD false, [], l, none⟩
    | some (l, L), some (m + 1) => tailRun f ⟨L.tail, .C, L.headD false, [], l, some m⟩
    | none, _ =>
      match stepO s with
      | some t => tailRun f t
      | none => none

theorem lastOk_behind (v : Nat) (E F : List Nat) (h : lastOk 0 F) : lastOk v (E ++ F) := by
  refine lastOk_append E F v ?_ h
  rintro rfl
  exact absurd h (Nat.lt_irrefl 0)

theorem tailRun_spec (F : List Nat) (hF : lastOk 0 F) : ∀ (f : Nat) (s : Ost) (l : List Nat) (L : List Bool),
    tailRun f s = some (l, L) → ReachGe trans (s.cfg F) (boundL (l ++ F) (app L blank) blank) 0
  | 0, _, _, _, h => by cases h
  | f + 1, s, l, L, h => by
    unfold tailRun at h
    split at h
    · next l' L' hs hm =>
      cases h
      have h1 := (seen_spec hs F).1
      rw [hm] at h1
      rw [h1]
      exact ReachGe.refl trans _
    · next l' L' hs hm =>
      obtain ⟨h1, u, v, E, rfl⟩ := seen_spec hs F
      obtain ⟨k, _, h2⟩ := round_zero (E ++ F) u v (app L' blank) (lastOk_behind v E F hF)
      have h3 := tailRun_spec F hF f _ l L h
      rw [hm] at h1
      rw [h1]
      refine ReachGe.mono trans (ReachGe.trans trans (ReachGe.of (n := 0) (h2.trans ?_) (Nat.zero_le _)) h3) (Nat.zero_le _)
      rw [app_tail_head]
      simp only [Ost.cfg, app_nil, entries, endT, entries_append]
    · next l' L' m hs hm =>
      obtain ⟨h1, u, v, E, rfl⟩ := seen_spec hs F
      have h2 := round_term (E ++ F) u v m (app L' blank) (lastOk_behind v E F hF)
      have h3 := tailRun_spec F hF f _ l L h
      rw [hm] at h1
      rw [h1]
      refine ReachGe.mono trans (ReachGe.trans trans (ReachGe.of (n := 0) (h2.trans ?_) (Nat.zero_le _)) h3) (Nat.zero_le _)
      rw [app_tail_head]
      simp only [Ost.cfg, app_nil, entries, endT, entries_append]
    · split at h
      · next t ht =>
        have h1 := stepO_spec ht F
        have h3 := tailRun_spec F hF f _ l L h
        refine ReachGe.mono trans (ReachGe.trans trans (ReachGe.of (n := 0) (k := 1) ?_ (Nat.zero_le _)) h3) (Nat.zero_le _)
        exact steps_succ_of_step trans 0 h1
      · cases h

/-! ## The rule for a whole cycle -/

/-- The cells of a block, and of a row of blocks. -/
def cellsB (h : Nat) : List Bool := (List.replicate h [false, true, true, false, true, true]).flatten ++ [false, true, true, true]

def cellsBs : List Nat → List Bool
  | [] => []
  | h :: H => cellsB h ++ cellsBs H

theorem app_cellsB (h : Nat) (X : Tape) : app (cellsB h) X = blk h X := by
  unfold cellsB blk; rw [← app_app, app_replicate]

theorem app_cellsBs : ∀ (l : List Nat) (W : List Bool), app (cellsBs l ++ W) blank = blks l (app W blank)
  | [], _ => rfl
  | h :: H, W => by
    show app (cellsB h ++ cellsBs H ++ W) blank = blk h _
    rw [List.append_assoc, ← app_app, app_cellsB, app_cellsBs H W]

/-- The end of the row, when `m` units of the counter are left and the last blocks are `p + 1`, `gs` and the cells `W`;
`k` are the known runs, those at the boundary first. -/
def tailOf (f m : Nat) (k : List Nat) (p : Nat) (gs : List Nat) (W : List Bool) : Option (List Nat × List Bool) :=
  match k with
  | u :: v :: G => tailRun f ⟨true :: true :: (cellsB (p + 1)).drop 3 ++ (cellsBs gs ++ W), .D, false,
      true :: ((List.replicate u [false, false, true, false, false, true]).flatten ++ true ::
        (List.replicate v [false, false, true, false, false, true]).flatten), G, some m⟩
  | _ => none

theorem app_half (p : Nat) (Y : List Bool) : app ((cellsB (p + 1)).drop 3 ++ Y) blank = half p (app Y blank) := by
  have h := (app_cellsB (p + 1) (app Y blank)).trans (blk_half p _)
  rw [app_app] at h
  have e : cellsB (p + 1) ++ Y = [false, true, true] ++ ((cellsB (p + 1)).drop 3 ++ Y) := by
    unfold cellsB; rw [List.replicate_succ, List.flatten_cons]; rfl
  rw [e, ← app_app] at h
  exact congrArg (fun t => tail (tail (tail t))) h

theorem tailOf_spec {f m p : Nat} {k gs l : List Nat} {W L : List Bool} (h : tailOf f m k p gs W = some (l, L))
    (F : List Nat) (hF : lastOk 0 F) :
    ReachGe trans (boundL (k ++ F) (half p (blks gs (app W blank))) (term m)) (boundL (l ++ F) (app L blank) blank) 0 := by
  unfold tailOf at h
  split at h
  · next u v G =>
    have h1 := tailRun_spec F hF f _ l L h
    have e : (Ost.cfg ⟨true :: true :: (cellsB (p + 1)).drop 3 ++ (cellsBs gs ++ W), .D, false,
      true :: ((List.replicate u [false, false, true, false, false, true]).flatten ++ true ::
        (List.replicate v [false, false, true, false, false, true]).flatten), G, some m⟩ F) =
        boundL (u :: v :: G ++ F) (half p (blks gs (app W blank))) (term m) := by
      have eL : app (true :: true :: (cellsB (p + 1)).drop 3 ++ (cellsBs gs ++ W)) blank =
          cons true (cons true (half p (blks gs (app W blank)))) := by
        simp only [List.cons_append, app_cons, app_half, app_cellsBs]
      unfold Ost.cfg
      rw [eL]
      simp only [List.cons_append, app_cons, ← app_app, app_replicate, boundL, bound, entries_append]
      rfl
    rw [e] at h1
    exact h1
  · cases h

theorem map_succ_pos : ∀ (l : List Nat), (∀ e ∈ l, 0 < e) → ∃ js : List Nat, l = js.map (· + 1)
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨js, rfl⟩ := map_succ_pos l fun e he => h e (List.mem_cons_of_mem _ he)
    have := h a List.mem_cons_self
    exact ⟨(a - 1) :: js, by rw [List.map_cons, show a - 1 + 1 = a by omega]⟩

theorem blks_append : ∀ (A B : List Nat) (X : Tape), blks (A ++ B) X = blks A (blks B X)
  | [], _, _ => rfl
  | a :: A, B, X => congrArg (blk a) (blks_append A B X)

/-- **The counter rule.** At a cycle start with counter `N` the blocks are `A, B`, then `mid`, then `kn`, then `p + 1`
and `gs`, then the cells `W` (all sizes halved). If the run at the end of the row, which knows only the runs that come
from `kn` and what stands from `p + 1` on, ends with the runs `l` and the cells `L`, then the machine reaches the cycle
start with counter `2A + 8B + 13`, blocks `mid`, each one larger, then `l` backwards, then the cells `L`. -/
theorem cycle_rule {f m N A B p : Nat} {mid kn gs l : List Nat} {W L : List Bool}
    (hA : 2 ≤ A) (hB : 1 ≤ B) (hmid : mid ≠ []) (hkn : kn ≠ []) (hpos : ∀ e ∈ mid ++ kn, 0 < e)
    (hm : m % 2 = 1) (h3 : 3 ≤ m) (hN : N + 2 = m + 2 * (mid ++ kn).length)
    (h : tailOf f m (kn.map (· + 1)).reverse p gs W = some (l, L)) :
    ReachGe trans (startC N (blks (A :: B :: (mid ++ kn) ++ (p + 1) :: gs) (app W blank)))
      (startC (2 * A + 8 * B + 13) (blks (mid.map (· + 1) ++ l.reverse) (app L blank)))
      (24 * later (A :: B :: (mid ++ kn)) + 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, A = a + 2 := ⟨A - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  obtain ⟨js, hjs⟩ := map_succ_pos _ hpos
  have hlen : 2 ≤ js.length := by
    have e := congrArg List.length hjs
    rw [List.length_append, List.length_map] at e
    have := List.length_pos_iff.2 hmid
    have := List.length_pos_iff.2 hkn
    omega
  obtain ⟨c, x, js, rfl⟩ : ∃ c x js', js = c :: x :: js' := by
    cases js with
    | nil => simp at hlen
    | cons c js => cases js with
      | nil => simp at hlen
      | cons x js => exact ⟨c, x, js, rfl⟩
  have h1 := arrive a b c m js x p (blks gs (app W blank)) hm (by omega)
  have hN' : m + 2 * (js.length + 1) = N := by
    rw [hjs] at hN; simp only [List.length_map, List.length_cons] at hN; omega
  rw [hN'] at h1
  have hF : lastOk 0 ((mid.map (· + 1)).reverse ++ [b + 2, a + 3]) :=
    lastOk_append _ _ 0 (List.cons_ne_nil _ _) (show 0 < a + 3 by omega)
  have h2 := tailOf_spec h _ hF
  have h4 := finishC (b + 2) (a + 2) (l ++ (mid.map (· + 1)).reverse) (app L blank)
  have e1 : ((x :: js).map (· + 2)).reverse ++ [c + 2, b + 2, a + 3] =
      (kn.map (· + 1)).reverse ++ ((mid.map (· + 1)).reverse ++ [b + 2, a + 3]) := by
    rw [← List.append_assoc, ← List.reverse_append, ← List.map_append, hjs]
    simp only [List.map_cons, List.map_map, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  have e2 : blks ((a + 2) :: (b + 1) :: (c + 1) :: (x + 1) :: js.map (· + 1)) (blk (p + 1) (blks gs (app W blank))) =
      blks ((a + 2) :: (b + 1) :: (mid ++ kn) ++ (p + 1) :: gs) (app W blank) := by
    rw [hjs, blks_append]; rfl
  have e3 : (l ++ (mid.map (· + 1)).reverse).reverse = mid.map (· + 1) ++ l.reverse := by
    rw [List.reverse_append, List.reverse_reverse]
  rw [e1, e2] at h1
  rw [e3, List.append_assoc] at h4
  have h5 := ReachGe.trans trans (ReachGe.trans trans h1 h2) h4
  rw [show 8 * (b + 2) + 2 * (a + 2) + 5 = 2 * (a + 2) + 8 * (b + 1) + 13 by omega] at h5
  have e4 : later ((a + 2) :: (b + 1) :: (mid ++ kn)) =
      later ((a + 2) :: (b + 1) :: (c + 1) :: (x + 1) :: js.map (· + 1)) := by rw [hjs]; rfl
  rw [e4]
  generalize 24 * later _ = Z at h5 ⊢
  exact h5

end H29687

#print axioms H29687.cycle_rule
