import Clock

/-!
# The start of an epoch reads only a short window of the old tape

`scanT` is `scan` that fails where `scan` would reach the blank end of its word.  A pass that only uses the token
end moves with `scanT` (`tpass`) reads nothing past its word, so the same pass on the word followed by any `r`
leaves `r` untouched (`scan_window`, `tpass_window`, `tIter_window`).

At an epoch start the frame is `⟨[], y⟩`, with `y` the old tape after the overflow.  So the first `n` passes of an
epoch start depend only on a prefix `w` of `y`: if `tIter n ⟨[], w⟩` succeeds, then every old tape `w ++ r` gives the
same groups after `n` passes, and the old tape left is the rest of `w` followed by `r`.  `epA4_window` and
`epE4_window` apply this to the last known epoch starts of the two start frames (A after the overflow at pass
94,887,320, E after 13,988,797).  The first 25 (A) and 20 (E) old top groups fix the far end that the epoch builds,
whatever lies deeper in the old counter.
-/

namespace U89727

/-- `scan`, failing where `scan` would reach the blank end of its word. -/
def scanT (p q : Nat) (acc : List Grp) : List Bool → Option (List Grp × List Bool)
  | true :: false :: t => scanT p (q + 1) acc t
  | false :: true :: false :: false :: t => if q = 0 then scanT (p + 2) 0 acc t else scanT 2 0 ((p, q) :: acc) t
  | false :: false :: true :: false :: t =>
    if q = 0 then scanT (p + 2) 0 acc t else if q = 1 then scanT (p + 3) 0 acc t else scanT 3 0 ((p, q - 1) :: acc) t
  | false :: true :: false :: true :: t =>
    some (if q = 0 then (acc, repw p [false, true] ++ false :: t) else ((p, q) :: acc, false :: t))
  | _ => none

theorem scan_window (r : List Bool) : ∀ (n : Nat) (w : List Bool), w.length ≤ n → ∀ (p q : Nat) (acc g : List Grp)
    (t : List Bool), scanT p q acc w = some (g, t) → scan p q acc (w ++ r) = some (g, t ++ r) := by
  intro n
  induction n with
  | zero =>
    intro w hw p q acc g t h
    match w, hw with
    | [], _ => simp [scanT] at h
  | succ n ih =>
    intro w hw p q acc g t h
    match w with
    | true :: false :: t' =>
      simp only [scanT] at h
      simp only [List.cons_append, scan]
      exact ih t' (by simp at hw; omega) _ _ _ _ _ h
    | false :: true :: false :: false :: t' =>
      simp only [scanT] at h
      simp only [List.cons_append, scan]
      split at h
      · rw [if_pos (by assumption)]; exact ih t' (by simp at hw; omega) _ _ _ _ _ h
      · rw [if_neg (by assumption)]; exact ih t' (by simp at hw; omega) _ _ _ _ _ h
    | false :: false :: true :: false :: t' =>
      simp only [scanT] at h
      simp only [List.cons_append, scan]
      split at h
      · rw [if_pos (by assumption)]; exact ih t' (by simp at hw; omega) _ _ _ _ _ h
      · rw [if_neg (by assumption)]
        split at h
        · rw [if_pos (by assumption)]; exact ih t' (by simp at hw; omega) _ _ _ _ _ h
        · rw [if_neg (by assumption)]; exact ih t' (by simp at hw; omega) _ _ _ _ _ h
    | false :: true :: false :: true :: t' =>
      simp only [scanT, Option.some.injEq] at h
      simp only [List.cons_append, scan]
      split at h <;> (rename_i hq; simp only [hq, ite_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, rfl⟩ := h; simp)
    | [] => simp [scanT] at h
    | [_] => cases ‹Bool› <;> simp [scanT] at h
    | true :: true :: _ => simp [scanT] at h
    | [false, _] => simp [scanT] at h
    | [false, _, _] => simp [scanT] at h
    | false :: true :: true :: _ => simp [scanT] at h
    | false :: false :: false :: _ => simp [scanT] at h
    | false :: false :: true :: true :: _ => simp [scanT] at h

/-- `scanC` with `scanT`. -/
def scanCT (out : List Grp) (y : List Bool) : Option XF :=
  match y with
  | false :: t => (scanT 2 0 [] t).map fun r => ⟨r.1 ++ out, r.2⟩
  | _ => none

/-- `scanE` with `scanT`. -/
def scanET (P : Nat) (r : List Grp) (y : List Bool) : Option XF :=
  if 1 ≤ P then
    match y with
    | false :: t => (scanT P 2 [] t).map fun x => ⟨x.1 ++ r, x.2⟩
    | _ => none
  else none

/-- `spass` with the token end moves only, read by `scanT`. -/
def tpass (f : XF) : Option XF :=
  match core f.gs with
  | some out => scanCT out f.y
  | none =>
    match f.gs.takeWhile isPass, turn (f.gs.dropWhile isPass) with
    | [], some (.inr (P, r)) => scanET P r f.y
    | _, _ => none

def tIter : Nat → XF → Option XF
  | 0, f => some f
  | j + 1, f => (tpass f).bind (tIter j)

theorem scanT_window (p q : Nat) (acc g : List Grp) (w t r : List Bool) (h : scanT p q acc w = some (g, t)) :
    scan p q acc (w ++ r) = some (g, t ++ r) := scan_window r _ w (Nat.le_refl _) p q acc g t h

theorem pad_cons (w r : List Bool) (b : Bool) (t : List Bool) (h : w = b :: t) : pad (w ++ r) = b :: (t ++ pad r) := by
  subst h; simp [pad]

theorem scanCT_window (out : List Grp) (w r : List Bool) (f : XF) (h : scanCT out w = some f) :
    scanC out (w ++ r) = some ⟨f.gs, f.y ++ pad r⟩ := by
  unfold scanCT at h
  split at h
  · rename_i t
    obtain ⟨⟨g, t'⟩, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold scanC
    rw [pad_cons _ r false t rfl]
    simp only [scanT_window _ _ _ _ _ _ _ hs, Option.map_some]
  · simp at h

theorem scanET_window (P : Nat) (rs : List Grp) (w r : List Bool) (f : XF) (h : scanET P rs w = some f) :
    scanE P rs (w ++ r) = some ⟨f.gs, f.y ++ pad r⟩ := by
  unfold scanET at h
  split at h
  · rename_i hP
    split at h
    · rename_i t
      obtain ⟨⟨g, t'⟩, hs, rfl⟩ := Option.map_eq_some_iff.1 h
      unfold scanE
      rw [if_pos hP, pad_cons _ r false t rfl]
      simp only [scanT_window _ _ _ _ _ _ _ hs, Option.map_some]
    · simp at h
  · simp at h

/-- The extra blank cells `pad` adds do not matter: they are part of the blank tape. -/
theorem tpass_window (gs : List Grp) (w r : List Bool) (f : XF) (h : tpass ⟨gs, w⟩ = some f) :
    spass ⟨gs, w ++ r⟩ = some ⟨f.gs, f.y ++ pad r⟩ := by
  unfold tpass at h
  unfold spass
  simp only at h ⊢
  split at h
  · rename_i out hc
    rw [hc]; exact scanCT_window out w r f h
  · rename_i hc
    rw [hc]
    simp only
    split at h
    · rename_i P rs hp ht
      rw [hp, ht]; exact scanET_window P rs w r f h
    · simp at h

def padN : Nat → List Bool → List Bool
  | 0, r => r
  | n + 1, r => padN n (pad r)

theorem tIter_window : ∀ (n : Nat) (gs : List Grp) (w r : List Bool) (f : XF), tIter n ⟨gs, w⟩ = some f →
    sIter n ⟨gs, w ++ r⟩ = some ⟨f.gs, f.y ++ padN n r⟩
  | 0, gs, w, r, f, h => by simp only [tIter, Option.some.injEq] at h; subst h; rfl
  | n + 1, gs, w, r, f, h => by
    simp only [tIter] at h
    cases hp : tpass ⟨gs, w⟩ with
    | none => simp [hp] at h
    | some f1 =>
      simp only [hp, Option.bind_some] at h
      simp only [sIter, tpass_window gs w r f1 hp, Option.bind_some]
      exact tIter_window n f1.gs f1.y (pad r) f h

/-! ## The last known epoch starts -/

/-- The old tape at an epoch start begins with `00101 010010` (the far group `1.4` at the overflow), then the
converted old groups, farthest first. -/
def epRES : List Bool := [false, false, true, false, true, false, true, false, false, true, false]

def epWin (old : List Grp) : List Bool := epRES ++ cvList old.reverse

/-- The first 42 old top groups (farthest first) at the overflow of start A at pass 94,887,320. -/
def oldA4 : List Grp := [(2, 6), (3, 5), (3, 5), (2, 3), (2, 3), (2, 3), (2, 5), (2, 3), (2, 3), (2, 2), (2, 3), (3, 5), (2, 2), (2, 3), (2, 2), (2, 5), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 3), (3, 5), (2, 3), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 5), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2)]

/-- The first 30 old top groups at the overflow of start E at pass 13,988,797. -/
def oldE4 : List Grp := [(2, 5), (2, 3), (3, 5), (3, 3), (2, 2), (2, 3), (3, 5), (2, 2), (2, 3), (2, 2), (2, 2), (2, 5), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 3), (2, 2), (4, 3), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2)]

theorem epA4_tIter : (tIter 40 ⟨[], epWin oldA4⟩).map (fun f => f.gs.reverse.take 14) =
    some [(1, 3), (5, 2), (2, 1), (3, 2), (2, 1), (3, 2), (2, 1), (3, 2), (3, 2), (3, 2), (3, 1), (6, 2), (3, 2),
      (4, 5)] := by decide +kernel

theorem epE4_tIter : (tIter 30 ⟨[], epWin oldE4⟩).map (fun f => f.gs.reverse.take 14) =
    some [(1, 3), (6, 8), (2, 3), (2, 3), (3, 5), (2, 3), (3, 2), (3, 6), (3, 5), (2, 1), (2, 2), (2, 3), (2, 1),
      (4, 3)] := by decide +kernel

theorem window_far (n k : Nat) (w : List Bool) (F : List Grp)
    (h : (tIter n ⟨[], w⟩).map (fun f => f.gs.reverse.take k) = some F) (r : List Bool) :
    ∃ f, sIter n ⟨[], w ++ r⟩ = some f ∧ f.gs.reverse.take k = F := by
  obtain ⟨f, hf, hF⟩ := Option.map_eq_some_iff.1 h
  exact ⟨_, tIter_window n [] w r f hf, hF⟩

/-- Whatever lies deeper in the old tape, the first 40 passes after this epoch start of A build the far end
`1.3 5.2 2.1 3.2 2.1 3.2 2.1 3.2^3 3.1 6.2 3.2 4.5` (farthest first). -/
theorem epA4_window (r : List Bool) : ∃ f, sIter 40 ⟨[], epWin oldA4 ++ r⟩ = some f ∧
    f.gs.reverse.take 14 = [(1, 3), (5, 2), (2, 1), (3, 2), (2, 1), (3, 2), (2, 1), (3, 2), (3, 2), (3, 2), (3, 1),
      (6, 2), (3, 2), (4, 5)] :=
  window_far 40 14 _ _ epA4_tIter r

/-- The same for the epoch start of E after pass 13,988,797: 30 passes, far end `1.3 6.8 2.3^2 3.5 2.3 3.2 3.6 3.5 …`. -/
theorem epE4_window (r : List Bool) : ∃ f, sIter 30 ⟨[], epWin oldE4 ++ r⟩ = some f ∧
    f.gs.reverse.take 14 = [(1, 3), (6, 8), (2, 3), (2, 3), (3, 5), (2, 3), (3, 2), (3, 6), (3, 5), (2, 1), (2, 2),
      (2, 3), (2, 1), (4, 3)] :=
  window_far 30 14 _ _ epE4_tIter r

end U89727
