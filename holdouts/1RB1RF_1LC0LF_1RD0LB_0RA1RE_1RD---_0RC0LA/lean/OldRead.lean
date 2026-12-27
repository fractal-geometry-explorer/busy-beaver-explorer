import OldTape

/-!
# Reading the old tape: the pass type tied to the reading position

`OldTape.lean` reduces the far invariant during an epoch to the condition that the groups a pass reads from the old
tape lie in `Dset2`. They do not always: some reads are `4.1`, `5.1`, `6.4`, `7.4`, and a `p.1` group in front makes
the next pass an E-pass, which reads differently. Here the reading is tied to the near groups.

* The old tape still to be read is in the language `OL`: converted groups of `Dset2`, digits at least 4 W's apart
  except in the five clusters `clPats`, then blank cells. The generator state `GS` records the W's since the last
  digit and the cluster read so far.
* `scanL` runs a scan over the old tape for every way it can go on (`ext`), and `scanL_sound` says that the real
  scan is one of its results (`scan_window`; `scan_more_zs` for the blank end).
* `outcomes w` lists the passes over `w ++ d ++ rest` (`d` deep in `Dset2`, `rest` a far part) as far as the near
  groups `w` decide them; `spass_window` proves that every pass is one of them or overflows at the far end.
* A state is near groups, the old-tape bits not yet aligned with a group, and a generator state. `RS` (221 states,
  computed by `py/old_read.py`) is closed: `RS_ok` (kernel) checks every state, outcome and continuation, keeping as
  near groups the nearest group and every group up to the last one outside `Dset2`.
* `rs_step`: a frame in a state of `RS` with a nonempty deep part goes by one pass over the old tape to a frame in a
  state of `RS`, or overflows at the far end.

* `entry`, `ep_entry`: the four known later epoch starts (start A after 11,853 and 94,887,319, start E after 2,210
  and 13,988,797) reach a state of `RS` with a nonempty deep part after 66, 32, 38 and 27 passes, for every old tape
  beyond their windows that is in `OL` from 4 W's after a digit.

Not shown here: that the new deep part stays nonempty (in the runs it holds at least 10 groups), and that later
old tapes are in `OL`.
-/

set_option linter.unusedSimpArgs false

namespace U89727
def zs (n : Nat) : List Bool := List.replicate n false

theorem zs_add (a b : Nat) : zs (a + b) = zs a ++ zs b := by
  induction a with
  | zero => simp [zs]
  | succ a ih => rw [Nat.succ_add]; simp only [zs, List.replicate_succ, List.cons_append] at ih ⊢; rw [ih]

theorem scan_zs (p q : Nat) (acc : List Grp) : ∀ n, scan p q acc (zs n) = scan p q acc [] := by
  intro n
  match n with
  | 0 => rfl
  | 1 => simp [zs, scan]
  | 2 => simp [zs, scan]
  | 3 => simp [zs, scan]
  | n + 4 =>
    have : zs (n + 4) = false :: false :: false :: false :: zs n := by simp [zs, List.replicate_succ]
    rw [this]; simp [scan, zs]

theorem eq_zs_of_all (t : List Bool) (h : t.all (· == false) = true) : t = zs t.length := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h2⟩ := h
    simp only [List.length_cons, zs, List.replicate_succ]; rw [← zs, ← ih h2]

theorem scan_zs_eq (p q : Nat) (acc : List Grp) (c : List Bool) (hc : c.all (· == false) = true) (j : Nat) :
    scan p q acc (c ++ zs j) = scan p q acc c := by
  rw [eq_zs_of_all c hc, ← zs_add, scan_zs, scan_zs]

/-- Blank cells after the word change a scan only by blank cells at the end of what is left. -/
theorem scan_more_zs (j : Nat) : ∀ (n : Nat) (c : List Bool), c.length ≤ n → ∀ (p q : Nat) (acc N : List Grp)
    (r : List Bool), scan p q acc c = some (N, r) → ∃ i, scan p q acc (c ++ zs j) = some (N, r ++ zs i) := by
  intro n
  induction n with
  | zero =>
    intro c hc p q acc N r h
    cases c with
    | nil => exact ⟨0, by rw [scan_zs_eq _ _ _ [] rfl]; simpa [zs] using h⟩
    | cons _ _ => simp at hc
  | succ n ih =>
    intro c hc p q acc N r h
    have allz : ∀ c : List Bool, c.all (· == false) = true → scan p q acc c = some (N, r) →
        ∃ i, scan p q acc (c ++ zs j) = some (N, r ++ zs i) :=
      fun c hc' h' => ⟨0, by rw [scan_zs_eq _ _ _ c hc']; simpa [zs] using h'⟩
    match c with
    | true :: false :: t =>
      simp only [List.cons_append, scan] at h ⊢
      exact ih t (by simp at hc; omega) _ _ _ _ _ h
    | false :: true :: false :: false :: t =>
      simp only [List.cons_append, scan] at h ⊢
      split at h
      · rw [if_pos (by assumption)]; exact ih t (by simp at hc; omega) _ _ _ _ _ h
      · rw [if_neg (by assumption)]; exact ih t (by simp at hc; omega) _ _ _ _ _ h
    | false :: false :: true :: false :: t =>
      simp only [List.cons_append, scan] at h ⊢
      split at h
      · rw [if_pos (by assumption)]; exact ih t (by simp at hc; omega) _ _ _ _ _ h
      · rw [if_neg (by assumption)]
        split at h
        · rw [if_pos (by assumption)]; exact ih t (by simp at hc; omega) _ _ _ _ _ h
        · rw [if_neg (by assumption)]; exact ih t (by simp at hc; omega) _ _ _ _ _ h
    | false :: true :: false :: true :: t =>
      refine ⟨j, ?_⟩
      simp only [List.cons_append, scan] at h ⊢
      split at h
      · rename_i hq; simp only [hq, ite_true, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, rfl⟩ := h; simp
      · rename_i hq; simp only [hq, ite_false, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, rfl⟩ := h; simp
    | [] => exact allz [] rfl h
    | [false] => exact allz _ rfl h
    | [true] => simp [scan] at h
    | true :: true :: _ => simp [scan] at h
    | [false, false] => exact allz _ rfl h
    | [false, true] => simp [scan] at h
    | [false, false, false] => exact allz _ rfl h
    | [false, false, true] => simp [scan] at h
    | [false, true, false] => simp [scan] at h
    | [false, true, true] => simp [scan] at h
    | false :: true :: true :: _ => simp [scan] at h
    | false :: false :: false :: t =>
      have h' := h
      simp only [scan] at h'
      split at h'
      · rename_i ha; exact allz _ ha h
      · simp at h'
    | false :: false :: true :: true :: _ => simp [scan] at h

/-! ## The old-tape language -/

/-- Generator state: W's since the last digit (capped at 4) and the cluster of close digits read so far. -/
abbrev GS := Nat × List (Nat × Grp)

def D2list : List Grp := [(2, 1), (2, 2), (2, 3), (2, 5), (3, 4), (3, 5), (3, 7), (4, 3), (3, 3), (2, 4), (3, 6)]

/-- The clusters of digits closer than 4 W's that the old tape may hold (gap before each digit, the first gap 0). -/
def clPats : List (List (Nat × Grp)) :=
  [[(0, (3, 4)), (0, (2, 3))], [(0, (2, 3)), (0, (2, 3))], [(0, (2, 3)), (0, (2, 3)), (1, (3, 4))],
   [(0, (2, 3)), (0, (2, 3)), (1, (2, 1))], [(0, (2, 3)), (3, (2, 3)), (0, (2, 3)), (1, (2, 1))]]

def clPref : List (List (Nat × Grp)) := clPats.flatMap fun p => (List.range p.length).map fun k => p.take (k + 1)

def genNext (g : GS) (d : Grp) : Option GS :=
  if d = (2, 2) then some (min 4 (g.1 + 1), if g.1 + 1 < 4 then g.2 else [])
  else if 4 ≤ g.1 then (if D2list.contains d then some (0, [(0, d)]) else none)
  else if clPref.contains (g.2 ++ [(g.1, d)]) then some (0, g.2 ++ [(g.1, d)]) else none

/-- The old tape still to be read: converted groups of `Dset2`, digits at least 4 W's apart except in the clusters
`clPats`, then blank cells. -/
inductive OL : GS → List Bool → Prop
  | stop (g : GS) (j : Nat) (h : 4 ≤ g.1) : OL g (zs j)
  | cons (g g' : GS) (d : Grp) (r : List Bool) (h : genNext g d = some g') (hr : OL g' r) : OL g (cvw d ++ r)

/-- The ways the old tape after `b` can go on by one group (or end). -/
def ext (g : GS) (b : List Bool) : List (List Bool × Option GS) :=
  (if 4 ≤ g.1 then [(b, none)] else []) ++ D2list.filterMap fun d => (genNext g d).map fun g' => (b ++ cvw d, some g')

def optCat {α : Type} : List (Option (List α)) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some l :: r => (optCat r).map (l ++ ·)

theorem optCat_mem {α : Type} : ∀ (xs : List (Option (List α))) (L : List α), optCat xs = some L →
    ∀ x ∈ xs, ∃ l, x = some l ∧ ∀ e ∈ l, e ∈ L
  | [], _, _, x, hx => by simp at hx
  | none :: _, _, h, _, _ => by simp [optCat] at h
  | some l :: r, L, h, x, hx => by
    simp only [optCat] at h
    cases hr : optCat r with
    | none => simp [hr] at h
    | some L' =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      subst h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨l, rfl, fun e he => List.mem_append_left _ he⟩
      · obtain ⟨l', hl', he⟩ := optCat_mem r L' hr x hx
        exact ⟨l', hl', fun e h' => List.mem_append_right _ (he e h')⟩

/-- A scan over the old tape after the bits `b`, for every way the tape can go on: each result is the groups read,
the bits left before the rest of the old tape, and the generator state there (`none` once only blanks are left). -/
def scanL (p q : Nat) : Nat → List Bool → Option GS → Option (List (List Grp × List Bool × Option GS))
  | 0, _, _ => none
  | _ + 1, b, none => (scan p q [] (b ++ zs 4)).map fun r => [(r.1, r.2, none)]
  | f + 1, b, some g =>
    match scanT p q [] b with
    | some r => some [(r.1, r.2, some g)]
    | none => optCat ((ext g b).map fun x => scanL p q f x.1 x.2)

theorem zs_comm (a b : Nat) : zs a ++ zs b = zs b ++ zs a := by rw [← zs_add, ← zs_add, Nat.add_comm]

theorem scanL_sound (p q : Nat) : ∀ (f : Nat) (b : List Bool) (g : GS) (L : List (List Grp × List Bool × Option GS))
    (y : List Bool), scanL p q f b (some g) = some L → OL g y →
    ∃ x ∈ L, (∃ g', x.2.2 = some g' ∧ ∃ y', scan p q [] (b ++ y ++ zs 4) = some (x.1, x.2.1 ++ y' ++ zs 4) ∧ OL g' y') ∨
      (x.2.2 = none ∧ ∃ i, scan p q [] (b ++ y ++ zs 4) = some (x.1, x.2.1 ++ zs i)) := by
  intro f
  induction f with
  | zero => intro b g L y h; simp [scanL] at h
  | succ f ih =>
    intro b g L y h hy
    simp only [scanL] at h
    cases hT : scanT p q [] b with
    | some r =>
      simp only [hT, Option.some.injEq] at h
      subst h
      refine ⟨(r.1, r.2, some g), by simp, Or.inl ⟨g, rfl, y, ?_, hy⟩⟩
      have := scan_window (y ++ zs 4) b.length b (Nat.le_refl _) p q [] r.1 r.2 (by rw [hT])
      simpa [List.append_assoc] using this
    | none =>
      simp only [hT] at h
      have hm := optCat_mem _ L h
      cases hy with
      | stop _ j h4 =>
        obtain ⟨l, hl, hle⟩ := hm (scanL p q f b none) (by
          simp only [List.mem_map]; exact ⟨(b, none), by simp [ext, h4], rfl⟩)
        cases f with
        | zero => simp [scanL] at hl
        | succ f =>
          simp only [scanL] at hl
          cases hs : scan p q [] (b ++ zs 4) with
          | none => simp [hs] at hl
          | some r =>
            simp only [hs, Option.map_some, Option.some.injEq] at hl
            subst hl
            obtain ⟨i, hi⟩ := scan_more_zs j _ (b ++ zs 4) (Nat.le_refl _) p q [] r.1 r.2 (by rw [hs])
            refine ⟨(r.1, r.2, none), hle _ (by simp), Or.inr ⟨rfl, i, ?_⟩⟩
            rw [List.append_assoc, zs_comm, ← List.append_assoc]; exact hi
      | cons _ g' d r hg hr =>
        obtain ⟨l, hl, hle⟩ := hm (scanL p q f (b ++ cvw d) (some g')) (by
          simp only [List.mem_map]
          refine ⟨(b ++ cvw d, some g'), ?_, rfl⟩
          simp only [ext, List.mem_append, List.mem_filterMap]
          right; refine ⟨d, ?_, by simp [hg]⟩
          simp only [genNext] at hg
          by_cases h22 : d = (2, 2)
          · subst h22; decide
          · simp only [h22, ite_false] at hg
            split at hg
            · split at hg
              · rename_i hc; simpa using hc
              · simp at hg
            · split at hg
              · rename_i hc
                have : (g.2 ++ [(g.1, d)]) ∈ clPref := by simpa using hc
                simp only [clPref, clPats, List.mem_flatMap, List.mem_map, List.mem_range] at this
                obtain ⟨pt, hpt, k, hk, hkk⟩ := this
                have hdm : (g.1, d) ∈ pt := by
                  have : (g.1, d) ∈ pt.take (k + 1) := by rw [hkk]; simp
                  exact List.mem_of_mem_take this
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil] at hpt
                rcases hpt with rfl | rfl | rfl | rfl | rfl | h0 <;> (try simp at h0) <;>
                  (simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at hdm;
                   rcases hdm with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | h1 <;> (try simp at h1) <;> decide)
              · simp at hg)
        obtain ⟨x, hx, hx'⟩ := ih (b ++ cvw d) g' l r hl hr
        refine ⟨x, hle x hx, ?_⟩
        simpa [List.append_assoc] using hx'

/-! ## A pass with a window of near groups -/

/-- The possible passes over `w ++ d ++ rest` (`d` deep in `Dset2`, `rest` a far part), as far as `w` decides them:
E-type or not, the `P` of an E-turn, and the near groups in front of the new deep part. -/
def outcomes (w : List Grp) : List (Bool × Nat × List Grp) :=
  if w.any (fun g => !isPass g) then
    match turn (w.dropWhile isPass) with
    | some (.inl out) => [(false, 0, (w.takeWhile isPass).flatMap Rs ++ out)]
    | some (.inr (P, r)) =>
      match splitLast (w.takeWhile isPass) with
      | none => [(true, P, r)]
      | some (a, g) => [(false, 0, a.flatMap Rs ++ MRs g P ++ r)]
    | none => []
  else if w = [] then [(false, 0, []), (true, 3, [])]
  else [(false, 0, w.flatMap Rs), (false, 0, w.dropLast.flatMap Rs ++ MRs (w.getLastD (0, 0)) 3)]

theorem core_passes : ∀ (w L o : List Grp), (∀ x ∈ w, isPass x = true) → core L = some o →
    core (w ++ L) = some (w.flatMap Rs ++ o)
  | [], _, _, _, h => by simpa using h
  | g :: w, L, o, hw, h => by
    have := core_passes w L o (fun x hx => hw x (by simp [hx])) h
    rw [List.cons_append, Clock.core_cons g _ _ (hw g (by simp)) this]; simp

theorem core_none_cases (d rest : List Grp) (hd : ∀ x ∈ d, inD2 x = true) (hdne : d ≠ [])
    (hc : core (d ++ rest) = none) :
    (∃ r', d = (2, 1) :: r') ∨ ((∀ x ∈ d, isPass x = true) ∧ turn (rest.dropWhile isPass) = none) := by
  by_cases hstop : ∃ x ∈ d, isPass x = false
  · left
    obtain ⟨d1, t, r', hdeq, hd1, ht⟩ : ∃ d1 t r', d = d1 ++ t :: r' ∧ (∀ x ∈ d1, isPass x = true) ∧
        isPass t = false := by
      have hne := dropWhile_ne_nil d hstop
      obtain ⟨t, r', hdr⟩ : ∃ t r', d.dropWhile isPass = t :: r' := by
        cases h' : d.dropWhile isPass with
        | nil => exact absurd h' hne
        | cons t r' => exact ⟨t, r', rfl⟩
      refine ⟨d.takeWhile isPass, t, r', ?_, fun x hx => mem_takeWhile_p d x hx, dropWhile_head_p d t r' hdr⟩
      rw [← hdr, List.takeWhile_append_dropWhile]
    subst hdeq
    have hDt : inD2 t = true := hd t (by simp)
    have hT : (d1 ++ t :: r' ++ rest).takeWhile isPass = d1 := by
      rw [List.append_assoc, List.takeWhile_append_of_pos hd1]; simp [List.takeWhile_cons, ht]
    have hD : (d1 ++ t :: r' ++ rest).dropWhile isPass = t :: (r' ++ rest) := by
      rw [List.append_assoc, List.dropWhile_append_of_pos hd1]; simp [List.dropWhile_cons, ht]
    unfold core at hc
    simp only [hT, hD] at hc
    rcases D2_nonpass t hDt ht with rfl | rfl | rfl | rfl
    · cases hs : splitLast d1 with
      | some ag => obtain ⟨a, g⟩ := ag; simp [turn, hs] at hc
      | none =>
        have hd10 : d1 = [] := by
          cases d1 with
          | nil => rfl
          | cons x l => rw [splitLast_some_eq _ (by simp)] at hs; simp at hs
        subst hd10; exact ⟨r', rfl⟩
    · simp [turn] at hc
    · simp [turn] at hc
    · simp [turn] at hc
  · right
    have hall : ∀ x ∈ d, isPass x = true := by
      intro x hx; cases hpx : isPass x
      · exact absurd ⟨x, hx, hpx⟩ hstop
      · rfl
    refine ⟨hall, ?_⟩
    have hT : (d ++ rest).takeWhile isPass = d ++ rest.takeWhile isPass := List.takeWhile_append_of_pos hall
    have hD : (d ++ rest).dropWhile isPass = rest.dropWhile isPass := List.dropWhile_append_of_pos hall
    unfold core at hc
    simp only [hT, hD] at hc
    cases ht : turn (rest.dropWhile isPass) with
    | none => rfl
    | some v =>
      rcases v with out | ⟨P, r⟩
      · simp [ht] at hc
      · simp only [ht] at hc
        rw [splitLast_some_eq _ (by simp [hdne])] at hc; simp at hc

theorem spass_overflow (A rest : List Grp) (y : List Bool) (hA : ∀ x ∈ A, isPass x = true) (hAne : A ≠ [])
    (hc : core (A ++ rest) = none) (f' : XF) (h : spass ⟨A ++ rest, y⟩ = some f') :
    ∃ q, rest.dropWhile isPass = [(1, q)] := by
  have hT : (A ++ rest).takeWhile isPass = A ++ rest.takeWhile isPass := List.takeWhile_append_of_pos hA
  have hD : (A ++ rest).dropWhile isPass = rest.dropWhile isPass := List.dropWhile_append_of_pos hA
  obtain ⟨a, l, hal⟩ : ∃ a l, A ++ rest.takeWhile isPass = a :: l := by
    cases h' : A ++ rest.takeWhile isPass with
    | nil => simp [hAne] at h'
    | cons a l => exact ⟨a, l, rfl⟩
  unfold spass at h
  simp only [hc, hT, hD, hal] at h
  unfold xpass at h
  simp only [hc, hT, hD, hal] at h
  split at h <;> first
    | exact ⟨_, ‹List.dropWhile isPass rest = [(1, _)]›⟩
    | simp_all

/-- A pass over the old tape with near groups `w` in front of a deep part in `Dset2` and a far part: it overflows at
the far end, or it is one of `outcomes w`, scanned from the old tape in front of a new deep part and far part. -/
theorem spass_window (w d rest : List Grp) (y : List Bool) (hd : ∀ x ∈ d, inD2 x = true) (hdne : d ≠ [])
    (hr : FarRes rest) (f' : XF) (h : spass ⟨w ++ d ++ rest, y⟩ = some f') :
    ((∀ x ∈ w ++ d, isPass x = true) ∧ ∃ q, rest.dropWhile isPass = [(1, q)]) ∨
    ∃ o ∈ outcomes w, ∃ d' rest', (∀ x ∈ d', inD2 x = true) ∧ FarRes rest' ∧
      ((o.1 = false ∧ scanC (o.2.2 ++ d' ++ rest') y = some f') ∨
       (o.1 = true ∧ scanE o.2.1 (o.2.2 ++ d' ++ rest') y = some f')) := by
  by_cases hw : ∃ x ∈ w, isPass x = false
  · right
    have hT := takeWhile_append_of_not w (d ++ rest) hw
    obtain ⟨hD, hne⟩ := dropWhile_append_of_not w (d ++ rest) hw
    have hany : w.any (fun g => !isPass g) = true := by
      obtain ⟨x, hx, hpx⟩ := hw; exact List.any_eq_true.mpr ⟨x, hx, by simp [hpx]⟩
    have hta := turn_append (w.dropWhile isPass) (d ++ rest) hne
    rw [List.append_assoc] at h
    cases ht : turn (w.dropWhile isPass) with
    | none =>
      exfalso
      rw [ht] at hta
      have hc : core (w ++ (d ++ rest)) = none := by unfold core; simp [hT, hD, hta]
      unfold spass at h
      simp only [hc, hT, hD, hta] at h
      unfold xpass at h
      simp only [hc, hT, hD, hta] at h
      obtain ⟨t, r', hdr⟩ : ∃ t r', w.dropWhile isPass = t :: r' := by
        cases h' : w.dropWhile isPass with
        | nil => exact absurd h' hne
        | cons t r' => exact ⟨t, r', rfl⟩
      obtain ⟨x, l, rfl⟩ : ∃ x l, d = x :: l := by
        cases d with
        | nil => exact absurd rfl hdne
        | cons x l => exact ⟨x, l, rfl⟩
      simp only [hdr, List.cons_append, Option.map_none] at h
      split at h <;> simp_all
    | some v =>
      rcases v with out | ⟨P, r⟩
      · rw [ht] at hta
        have hc : core (w ++ (d ++ rest)) = some ((w.takeWhile isPass).flatMap Rs ++ out ++ (d ++ rest)) := by
          unfold core; simp [hT, hD, hta]
        unfold spass at h
        simp only [hc] at h
        refine ⟨(false, 0, (w.takeWhile isPass).flatMap Rs ++ out), by simp [outcomes, hany, ht], d, rest, hd, hr,
          Or.inl ⟨rfl, by simpa [List.append_assoc] using h⟩⟩
      · rw [ht] at hta
        cases hs : splitLast (w.takeWhile isPass) with
        | none =>
          have hpre : w.takeWhile isPass = [] := by
            cases h' : w.takeWhile isPass with
            | nil => rfl
            | cons x l => rw [h', splitLast_some_eq _ (by simp)] at hs; simp at hs
          have hc : core (w ++ (d ++ rest)) = none := by unfold core; simp [hT, hD, hta, hs]
          unfold spass at h
          simp only [hc, hT, hD, hta, hpre] at h
          refine ⟨(true, P, r), by simp [outcomes, hany, ht, hs], d, rest, hd, hr,
            Or.inr ⟨rfl, by simpa [List.append_assoc] using h⟩⟩
        | some ag =>
          obtain ⟨a, g⟩ := ag
          have hc : core (w ++ (d ++ rest)) = some (a.flatMap Rs ++ MRs g P ++ (r ++ (d ++ rest))) := by
            unfold core; simp [hT, hD, hta, hs]
          unfold spass at h
          simp only [hc] at h
          refine ⟨(false, 0, a.flatMap Rs ++ MRs g P ++ r), by simp [outcomes, hany, ht, hs], d, rest, hd, hr,
            Or.inl ⟨rfl, by simpa [List.append_assoc] using h⟩⟩
  · have hall : ∀ x ∈ w, isPass x = true := by
      intro x hx; cases hpx : isPass x
      · exact absurd ⟨x, hx, hpx⟩ hw
      · rfl
    have hany : w.any (fun g => !isPass g) = false := by
      rw [Bool.eq_false_iff]; intro h'
      obtain ⟨x, hx, hpx⟩ := List.any_eq_true.mp h'
      simp [hall x hx] at hpx
    cases hc : core (d ++ rest) with
    | some o =>
      right
      obtain ⟨d', rest', ho, hd', hr'⟩ := core_far d rest o hd hdne hr hc
      have hc' := core_passes w _ _ hall hc
      unfold spass at h
      rw [List.append_assoc] at h
      simp only [hc'] at h
      by_cases hw0 : w = []
      · subst hw0
        refine ⟨(false, 0, []), by simp [outcomes], d', rest', hd', hr', Or.inl ⟨rfl, ?_⟩⟩
        simpa [ho] using h
      · refine ⟨(false, 0, w.flatMap Rs), by simp [outcomes, hany, hw0], d', rest', hd', hr', Or.inl ⟨rfl, ?_⟩⟩
        simpa [ho, List.append_assoc] using h
    | none =>
      rcases core_none_cases d rest hd hdne hc with ⟨r', rfl⟩ | ⟨hdp, htn⟩
      · right
        have hDr' : ∀ x ∈ r', inD2 x = true := fun x hx => hd x (by simp [hx])
        by_cases hw0 : w = []
        · subst hw0
          refine ⟨(true, 3, []), by simp [outcomes], r', rest, hDr', hr, Or.inr ⟨rfl, ?_⟩⟩
          unfold spass at h
          simp only [List.nil_append] at h hc
          simp only [hc] at h
          simpa [List.takeWhile_cons, List.dropWhile_cons, isPass, turn] using h
        · have hT : (w ++ ((2, 1) :: r' ++ rest)).takeWhile isPass = w := by
            rw [List.takeWhile_append_of_pos hall]; simp [List.takeWhile_cons, isPass]
          have hD : (w ++ ((2, 1) :: r' ++ rest)).dropWhile isPass = (2, 1) :: (r' ++ rest) := by
            rw [List.dropWhile_append_of_pos hall]; simp [List.dropWhile_cons, isPass]
          have hc' : core (w ++ ((2, 1) :: r' ++ rest)) =
              some (w.dropLast.flatMap Rs ++ MRs (w.getLastD (0, 0)) 3 ++ (r' ++ rest)) := by
            unfold core; simp only [hT, hD]
            simp only [turn, show (2 ≤ 2 ∧ (1 : Nat) = 1) by omega, and_self, ite_true]
            rw [splitLast_some_eq _ hw0]
          unfold spass at h
          rw [List.append_assoc] at h
          simp only [hc'] at h
          refine ⟨(false, 0, w.dropLast.flatMap Rs ++ MRs (w.getLastD (0, 0)) 3), by simp [outcomes, hany, hw0],
            r', rest, hDr', hr, Or.inl ⟨rfl, by simpa [List.append_assoc] using h⟩⟩
      · left
        have hA : ∀ x ∈ w ++ d, isPass x = true := by
          intro x hx; rcases List.mem_append.mp hx with hx | hx
          · exact hall x hx
          · exact hdp x hx
        refine ⟨hA, ?_⟩
        have hcA : core (w ++ d ++ rest) = none := by
          have hT : (w ++ d ++ rest).takeWhile isPass = w ++ d ++ rest.takeWhile isPass :=
            List.takeWhile_append_of_pos hA
          have hD : (w ++ d ++ rest).dropWhile isPass = rest.dropWhile isPass := List.dropWhile_append_of_pos hA
          unfold core; simp only [hT, hD, htn]
        exact spass_overflow (w ++ d) rest y hA (by simp [hdne]) hcA f' h

/-! ## The finite check -/

def stripZ (l : List Bool) : List Bool := (l.reverse.dropWhile (· == false)).reverse

def fuelL : Nat := 8

/-- The scans of a pass of type `isE` (with `P`) from the old tape `ph` followed by the rest in state `g`. -/
def startL (isE : Bool) (P : Nat) (ph : List Bool) (g : Option GS) :
    Option (List (List Grp × List Bool × Option GS)) :=
  if isE && P < 1 then none else
  match g, ph with
  | some g, false :: b => scanL (if isE then P else 2) (if isE then 2 else 0) fuelL b (some g)
  | none, false :: b => scanL (if isE then P else 2) (if isE then 2 else 0) 1 b none
  | none, [] => scanL (if isE then P else 2) (if isE then 2 else 0) 1 [] none
  | _, _ => none

/-- The window kept: at least the nearest group, and every group up to the last one outside `Dset2`. -/
def canonK (G : List Grp) : Nat := max (min 1 G.length) (G.length - (G.reverse.takeWhile inD2).length)

def normPh (x : List Bool × Option GS) : List Bool := if x.2.isNone then stripZ x.1 else x.1

def stepOK (S : List (List Grp × List Bool × Option GS)) (st : List Grp × List Bool × Option GS) : Bool :=
  (outcomes st.1).all fun o =>
    match startL o.1 o.2.1 st.2.1 st.2.2 with
    | none => false
    | some L => L.all fun x =>
      let G := x.1 ++ o.2.2
      let k := canonK G
      (G.drop k).all inD2 && S.contains (G.take k, normPh (x.2.1, x.2.2), x.2.2)

def closureOK (S : List (List Grp × List Bool × Option GS)) : Bool := S.all (stepOK S)

def RS : List (List Grp × List Bool × Option GS) := [
  ([], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(2, 1)], [false, false, false, true, false], some (1, [(0, (2, 3))])),
  ([(2, 1)], [false, false, false, true, false], some (1, [(0, (3, 4))])),
  ([(2, 1)], [false, false, false, true, false], some (1, [(0, (3, 5))])),
  ([(2, 1)], [false, false, false, true, false], some (1, [(0, (3, 7))])),
  ([(2, 1)], [false, false, true, false, false, true, false], some (0, [(0, (2, 3)), (0, (2, 3))])),
  ([(2, 1)], [false, false, true, false, false, true, false], some (0, [(0, (3, 4)), (0, (2, 3))])),
  ([(2, 2)], [], none),
  ([(2, 2)], [false, true, false, true], none),
  ([(2, 2)], [false, true, false, true, false, true], none),
  ([(2, 2)], [false, true, false, true, false, true, false, false, false, true, false], some (0, [(0, (2, 1))])),
  ([(2, 2)], [false, true, false, true, false, true, false, false, false, true, false], some (1, [(0, (2, 1))])),
  ([(2, 2)], [false, true, false, true, false, true, false, false, false, true, false], some (2, [(0, (2, 1))])),
  ([(2, 2)], [false, true, false, true, false, true, false, false, false, true, false], some (3, [(0, (2, 1))])),
  ([(2, 2)], [false, true, false, true, false, true, false, false, false, true, false], some (3, [(0, (3, 3))])),
  ([(2, 2)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(2, 2)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 4))])),
  ([(2, 2)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 5))])),
  ([(2, 2)], [false, true, false, true, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 3))])),
  ([(2, 2)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 4))])),
  ([(2, 2)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 5))])),
  ([(2, 2)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 7))])),
  ([(2, 2)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false], some (0, [(0, (3, 3))])),
  ([(2, 2)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 6))])),
  ([(2, 2)], [false, true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, false], some (0, [(0, (4, 3))])),
  ([(2, 3)], [], none),
  ([(2, 3)], [false, false, false, true, false], some (0, [(0, (3, 3))])),
  ([(2, 3)], [false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 6))])),
  ([(2, 3)], [false, false, true, false, false, true, false], some (0, [(0, (4, 3))])),
  ([(2, 3)], [false, true, false, true], none),
  ([(2, 3)], [false, true, false, true, false, true, false, false, false, true, false], some (2, [(0, (3, 3))])),
  ([(2, 3)], [false, true, false, true, false, true, false, true, false, false, false, true, false], some (1, [(0, (3, 3))])),
  ([(3, 1)], [false, true, false, true, false, true, false, false, false, true, false], some (2, [(0, (2, 3))])),
  ([(3, 1)], [false, true, false, true, false, true, false, false, false, true, false], some (2, [(0, (3, 4))])),
  ([(3, 1)], [false, true, false, true, false, true, false, false, false, true, false], some (2, [(0, (3, 5))])),
  ([(3, 1)], [false, true, false, true, false, true, false, false, false, true, false], some (2, [(0, (3, 7))])),
  ([(3, 4)], [false, true, false, true], none),
  ([(3, 4)], [false, true, false, true, false, true], none),
  ([(3, 4)], [false, true, false, true, false, true, false, false, false, true, false], some (0, [(0, (2, 1))])),
  ([(3, 4)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(3, 4)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 4))])),
  ([(3, 4)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 5))])),
  ([(3, 4)], [false, true, false, true, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 3))])),
  ([(3, 4)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 4))])),
  ([(3, 4)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 5))])),
  ([(3, 4)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 7))])),
  ([(3, 4)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false], some (0, [(0, (3, 3))])),
  ([(3, 4)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 6))])),
  ([(3, 4)], [false, true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, false], some (0, [(0, (4, 3))])),
  ([(3, 5)], [false, true, false, true], none),
  ([(3, 5)], [false, true, false, true, false, true, false, true, false, false, false, true, false], some (1, [(0, (3, 3))])),
  ([(4, 1)], [false, false, false, true, false], some (1, [(0, (4, 3))])),
  ([(4, 4)], [false, true, false, true, false, true, false, false, false, true, false], some (3, [(0, (2, 3))])),
  ([(4, 4)], [false, true, false, true, false, true, false, false, false, true, false], some (3, [(0, (3, 4))])),
  ([(4, 4)], [false, true, false, true, false, true, false, false, false, true, false], some (3, [(0, (3, 5))])),
  ([(4, 4)], [false, true, false, true, false, true, false, false, false, true, false], some (3, [(0, (3, 7))])),
  ([(5, 1)], [false, false, false, true, false], some (1, [(0, (2, 4))])),
  ([(5, 1)], [false, false, false, true, false], some (1, [(0, (2, 5))])),
  ([(5, 1)], [false, true, false, true, false, true, false, false, false, true, false], some (2, [(0, (4, 3))])),
  ([(6, 1)], [false, false, false, true, false], some (1, [(0, (3, 6))])),
  ([(6, 1)], [false, true, false, true, false, true, false, false, false, true, false], some (2, [(0, (2, 4))])),
  ([(6, 1)], [false, true, false, true, false, true, false, false, false, true, false], some (2, [(0, (2, 5))])),
  ([(6, 4)], [false, true, false, true, false, true, false, false, false, true, false], some (3, [(0, (4, 3))])),
  ([(7, 1)], [false, true, false, true, false, true, false, false, false, true, false], some (2, [(0, (3, 6))])),
  ([(7, 4)], [false, true, false, true, false, true, false, false, false, true, false], some (3, [(0, (2, 4))])),
  ([(7, 4)], [false, true, false, true, false, true, false, false, false, true, false], some (3, [(0, (2, 5))])),
  ([(8, 4)], [false, true, false, true, false, true, false, false, false, true, false], some (3, [(0, (3, 6))])),
  ([(2, 1), (3, 2)], [false, false, false, true, false], some (1, [(0, (2, 3)), (0, (2, 3))])),
  ([(2, 1), (3, 2)], [false, false, false, true, false], some (1, [(0, (3, 4)), (0, (2, 3))])),
  ([(2, 2), (5, 3)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(2, 2), (5, 3)], [false, true, false, true, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 3)), (3, (2, 3))])),
  ([(2, 2), (7, 3)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(2, 2), (8, 3)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(2, 2), (9, 3)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(3, 1), (3, 2)], [false, true, false, true, false, true, false, false, false, true, false], some (0, [(0, (2, 3)), (0, (2, 3)), (1, (2, 1))])),
  ([(3, 1), (3, 2)], [false, true, false, true, false, true, false, false, false, true, false], some (2, [(0, (2, 3)), (0, (2, 3))])),
  ([(3, 1), (3, 2)], [false, true, false, true, false, true, false, false, false, true, false], some (2, [(0, (3, 4)), (0, (2, 3))])),
  ([(3, 1), (3, 2)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 3)), (0, (2, 3)), (1, (3, 4))])),
  ([(4, 4), (3, 2)], [false, true, false, true, false, true, false, false, false, true, false], some (1, [(0, (2, 3)), (0, (2, 3)), (1, (2, 1))])),
  ([(4, 4), (3, 2)], [false, true, false, true, false, true, false, false, false, true, false], some (3, [(0, (2, 3)), (0, (2, 3))])),
  ([(4, 4), (3, 2)], [false, true, false, true, false, true, false, false, false, true, false], some (3, [(0, (3, 4)), (0, (2, 3))])),
  ([(2, 2), (2, 2), (2, 6)], [false, true, false, true, false, true], none),
  ([(2, 2), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, false, true, false], some (0, [(0, (2, 1))])),
  ([(2, 2), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, false, true, false], some (3, [(0, (2, 3)), (0, (2, 3)), (1, (2, 1))])),
  ([(2, 2), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, false, true, false], some (3, [(0, (2, 3)), (3, (2, 3)), (0, (2, 3)), (1, (2, 1))])),
  ([(2, 2), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(2, 2), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 4))])),
  ([(2, 2), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 5))])),
  ([(2, 2), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 3))])),
  ([(2, 2), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 4))])),
  ([(2, 2), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 5))])),
  ([(2, 2), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 7))])),
  ([(2, 2), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false], some (0, [(0, (3, 3))])),
  ([(2, 2), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 6))])),
  ([(2, 2), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, false], some (0, [(0, (4, 3))])),
  ([(2, 2), (2, 2), (2, 8)], [false, true, false, true, false, true], none),
  ([(2, 2), (2, 2), (2, 8)], [false, true, false, true, false, true, false, false, false, true, false], some (0, [(0, (2, 1))])),
  ([(2, 2), (2, 2), (2, 8)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(2, 2), (2, 2), (2, 8)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 4))])),
  ([(2, 2), (2, 2), (2, 8)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 5))])),
  ([(2, 2), (2, 2), (2, 8)], [false, true, false, true, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 3))])),
  ([(2, 2), (2, 2), (2, 8)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 4))])),
  ([(2, 2), (2, 2), (2, 8)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 5))])),
  ([(2, 2), (2, 2), (2, 8)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 7))])),
  ([(2, 2), (2, 2), (2, 8)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false], some (0, [(0, (3, 3))])),
  ([(2, 2), (2, 2), (2, 8)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 6))])),
  ([(2, 2), (2, 2), (2, 8)], [false, true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, false], some (0, [(0, (4, 3))])),
  ([(2, 2), (2, 2), (2, 9)], [false, true, false, true, false, true], none),
  ([(2, 2), (2, 2), (2, 9)], [false, true, false, true, false, true, false, false, false, true, false], some (0, [(0, (2, 1))])),
  ([(2, 2), (2, 2), (2, 9)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(2, 2), (2, 2), (2, 9)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 4))])),
  ([(2, 2), (2, 2), (2, 9)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 5))])),
  ([(2, 2), (2, 2), (2, 9)], [false, true, false, true, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 3))])),
  ([(2, 2), (2, 2), (2, 9)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 4))])),
  ([(2, 2), (2, 2), (2, 9)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 5))])),
  ([(2, 2), (2, 2), (2, 9)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 7))])),
  ([(2, 2), (2, 2), (2, 9)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false], some (0, [(0, (3, 3))])),
  ([(2, 2), (2, 2), (2, 9)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 6))])),
  ([(2, 2), (2, 2), (2, 9)], [false, true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, false], some (0, [(0, (4, 3))])),
  ([(2, 2), (2, 2), (2, 10)], [false, true, false, true, false, true], none),
  ([(2, 2), (2, 2), (2, 10)], [false, true, false, true, false, true, false, false, false, true, false], some (0, [(0, (2, 1))])),
  ([(2, 2), (2, 2), (2, 10)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(2, 2), (2, 2), (2, 10)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 4))])),
  ([(2, 2), (2, 2), (2, 10)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 5))])),
  ([(2, 2), (2, 2), (2, 10)], [false, true, false, true, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 3))])),
  ([(2, 2), (2, 2), (2, 10)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 4))])),
  ([(2, 2), (2, 2), (2, 10)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 5))])),
  ([(2, 2), (2, 2), (2, 10)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 7))])),
  ([(2, 2), (2, 2), (2, 10)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false], some (0, [(0, (3, 3))])),
  ([(2, 2), (2, 2), (2, 10)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 6))])),
  ([(2, 2), (2, 2), (2, 10)], [false, true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, false], some (0, [(0, (4, 3))])),
  ([(2, 2), (2, 2), (3, 8)], [false, true, false, true, false, true], none),
  ([(2, 2), (2, 2), (3, 8)], [false, true, false, true, false, true, false, false, false, true, false], some (0, [(0, (2, 1))])),
  ([(2, 2), (2, 2), (3, 8)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(2, 2), (2, 2), (3, 8)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 4))])),
  ([(2, 2), (2, 2), (3, 8)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 5))])),
  ([(2, 2), (2, 2), (3, 8)], [false, true, false, true, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 3))])),
  ([(2, 2), (2, 2), (3, 8)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 4))])),
  ([(2, 2), (2, 2), (3, 8)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 5))])),
  ([(2, 2), (2, 2), (3, 8)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 7))])),
  ([(2, 2), (2, 2), (3, 8)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false], some (0, [(0, (3, 3))])),
  ([(2, 2), (2, 2), (3, 8)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 6))])),
  ([(2, 2), (2, 2), (3, 8)], [false, true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, false], some (0, [(0, (4, 3))])),
  ([(2, 2), (2, 2), (3, 10)], [false, true, false, true, false, true], none),
  ([(2, 2), (2, 2), (3, 10)], [false, true, false, true, false, true, false, false, false, true, false], some (0, [(0, (2, 1))])),
  ([(2, 2), (2, 2), (3, 10)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(2, 2), (2, 2), (3, 10)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 4))])),
  ([(2, 2), (2, 2), (3, 10)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 5))])),
  ([(2, 2), (2, 2), (3, 10)], [false, true, false, true, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 3))])),
  ([(2, 2), (2, 2), (3, 10)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 4))])),
  ([(2, 2), (2, 2), (3, 10)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 5))])),
  ([(2, 2), (2, 2), (3, 10)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 7))])),
  ([(2, 2), (2, 2), (3, 10)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false], some (0, [(0, (3, 3))])),
  ([(2, 2), (2, 2), (3, 10)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 6))])),
  ([(2, 2), (2, 2), (3, 10)], [false, true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, false], some (0, [(0, (4, 3))])),
  ([(2, 2), (2, 2), (3, 11)], [false, true, false, true, false, true], none),
  ([(2, 2), (2, 2), (3, 11)], [false, true, false, true, false, true, false, false, false, true, false], some (0, [(0, (2, 1))])),
  ([(2, 2), (2, 2), (3, 11)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(2, 2), (2, 2), (3, 11)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 4))])),
  ([(2, 2), (2, 2), (3, 11)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 5))])),
  ([(2, 2), (2, 2), (3, 11)], [false, true, false, true, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 3))])),
  ([(2, 2), (2, 2), (3, 11)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 4))])),
  ([(2, 2), (2, 2), (3, 11)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 5))])),
  ([(2, 2), (2, 2), (3, 11)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 7))])),
  ([(2, 2), (2, 2), (3, 11)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false], some (0, [(0, (3, 3))])),
  ([(2, 2), (2, 2), (3, 11)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 6))])),
  ([(2, 2), (2, 2), (3, 11)], [false, true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, false], some (0, [(0, (4, 3))])),
  ([(2, 2), (2, 2), (3, 12)], [false, true, false, true, false, true], none),
  ([(2, 2), (2, 2), (3, 12)], [false, true, false, true, false, true, false, false, false, true, false], some (0, [(0, (2, 1))])),
  ([(2, 2), (2, 2), (3, 12)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(2, 2), (2, 2), (3, 12)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 4))])),
  ([(2, 2), (2, 2), (3, 12)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 5))])),
  ([(2, 2), (2, 2), (3, 12)], [false, true, false, true, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 3))])),
  ([(2, 2), (2, 2), (3, 12)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 4))])),
  ([(2, 2), (2, 2), (3, 12)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 5))])),
  ([(2, 2), (2, 2), (3, 12)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 7))])),
  ([(2, 2), (2, 2), (3, 12)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false], some (0, [(0, (3, 3))])),
  ([(2, 2), (2, 2), (3, 12)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 6))])),
  ([(2, 2), (2, 2), (3, 12)], [false, true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, false], some (0, [(0, (4, 3))])),
  ([(2, 2), (5, 3), (3, 2)], [false, true, false, true, false, true, false, false, false, true, false], some (2, [(0, (2, 3)), (0, (2, 3)), (1, (2, 1))])),
  ([(2, 2), (5, 3), (3, 2)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(2, 1), (2, 1), (4, 5), (3, 2)], [false, false, false, true, false], some (1, [(0, (2, 3)), (0, (2, 3)), (1, (3, 4))])),
  ([(2, 1), (2, 3), (2, 2), (2, 6)], [false, false, false, true, false], some (1, [(0, (2, 3)), (3, (2, 3))])),
  ([(2, 1), (2, 3), (2, 2), (2, 6)], [false, false, true, false, false, true, false], some (0, [(0, (2, 3)), (3, (2, 3)), (0, (2, 3))])),
  ([(2, 1), (2, 3), (2, 2), (3, 8)], [false, false, false, true, false], some (1, [(0, (2, 3)), (3, (2, 3))])),
  ([(2, 1), (2, 3), (2, 2), (3, 8)], [false, false, true, false, false, true, false], some (0, [(0, (2, 3)), (3, (2, 3)), (0, (2, 3))])),
  ([(3, 1), (2, 1), (4, 5), (3, 2)], [false, true, false, true, false, true, false, false, false, true, false], some (2, [(0, (2, 3)), (0, (2, 3)), (1, (3, 4))])),
  ([(3, 1), (2, 3), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, false, true, false], some (2, [(0, (2, 3)), (3, (2, 3))])),
  ([(3, 1), (2, 3), (2, 2), (3, 8)], [false, true, false, true, false, true, false, false, false, true, false], some (2, [(0, (2, 3)), (3, (2, 3))])),
  ([(4, 4), (2, 1), (4, 5), (3, 2)], [false, true, false, true, false, true, false, false, false, true, false], some (3, [(0, (2, 3)), (0, (2, 3)), (1, (3, 4))])),
  ([(4, 4), (2, 3), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, false, true, false], some (3, [(0, (2, 3)), (3, (2, 3))])),
  ([(4, 4), (2, 3), (2, 2), (3, 8)], [false, true, false, true, false, true, false, false, false, true, false], some (3, [(0, (2, 3)), (3, (2, 3))])),
  ([(2, 1), (3, 2), (2, 3), (2, 2), (2, 6)], [false, false, false, true, false], some (1, [(0, (2, 3)), (3, (2, 3)), (0, (2, 3))])),
  ([(2, 1), (3, 2), (2, 3), (2, 2), (3, 8)], [false, false, false, true, false], some (1, [(0, (2, 3)), (3, (2, 3)), (0, (2, 3))])),
  ([(2, 2), (2, 2), (3, 8), (4, 5), (3, 2)], [false, true, false, true, false, true], none),
  ([(2, 2), (2, 2), (3, 8), (4, 5), (3, 2)], [false, true, false, true, false, true, false, false, false, true, false], some (0, [(0, (2, 1))])),
  ([(2, 2), (2, 2), (3, 8), (4, 5), (3, 2)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(2, 2), (2, 2), (3, 8), (4, 5), (3, 2)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 4))])),
  ([(2, 2), (2, 2), (3, 8), (4, 5), (3, 2)], [false, true, false, true, false, true, false, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 5))])),
  ([(2, 2), (2, 2), (3, 8), (4, 5), (3, 2)], [false, true, false, true, false, true, false, false, true, false, false, true, false], some (0, [(0, (2, 3))])),
  ([(2, 2), (2, 2), (3, 8), (4, 5), (3, 2)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 4))])),
  ([(2, 2), (2, 2), (3, 8), (4, 5), (3, 2)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 5))])),
  ([(2, 2), (2, 2), (3, 8), (4, 5), (3, 2)], [false, true, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 7))])),
  ([(2, 2), (2, 2), (3, 8), (4, 5), (3, 2)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false], some (0, [(0, (3, 3))])),
  ([(2, 2), (2, 2), (3, 8), (4, 5), (3, 2)], [false, true, false, true, false, true, false, false, true, false, true, false, false, true, false, false, true, false, false, true, false], some (0, [(0, (3, 6))])),
  ([(2, 2), (2, 2), (3, 8), (4, 5), (3, 2)], [false, true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, false], some (0, [(0, (4, 3))])),
  ([(2, 2), (5, 3), (2, 1), (4, 5), (3, 2)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(2, 2), (5, 3), (2, 3), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(2, 2), (5, 3), (2, 3), (2, 2), (3, 8)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(3, 1), (3, 2), (2, 3), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, false, true, false], some (0, [(0, (2, 3)), (3, (2, 3)), (0, (2, 3)), (1, (2, 1))])),
  ([(3, 1), (3, 2), (2, 3), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, false, true, false], some (2, [(0, (2, 3)), (3, (2, 3)), (0, (2, 3))])),
  ([(3, 1), (3, 2), (2, 3), (2, 2), (3, 8)], [false, true, false, true, false, true, false, false, false, true, false], some (0, [(0, (2, 3)), (3, (2, 3)), (0, (2, 3)), (1, (2, 1))])),
  ([(3, 1), (3, 2), (2, 3), (2, 2), (3, 8)], [false, true, false, true, false, true, false, false, false, true, false], some (2, [(0, (2, 3)), (3, (2, 3)), (0, (2, 3))])),
  ([(4, 4), (3, 2), (2, 3), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, false, true, false], some (1, [(0, (2, 3)), (3, (2, 3)), (0, (2, 3)), (1, (2, 1))])),
  ([(4, 4), (3, 2), (2, 3), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, false, true, false], some (3, [(0, (2, 3)), (3, (2, 3)), (0, (2, 3))])),
  ([(4, 4), (3, 2), (2, 3), (2, 2), (3, 8)], [false, true, false, true, false, true, false, false, false, true, false], some (1, [(0, (2, 3)), (3, (2, 3)), (0, (2, 3)), (1, (2, 1))])),
  ([(4, 4), (3, 2), (2, 3), (2, 2), (3, 8)], [false, true, false, true, false, true, false, false, false, true, false], some (3, [(0, (2, 3)), (3, (2, 3)), (0, (2, 3))])),
  ([(2, 2), (5, 3), (3, 2), (2, 3), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, false, true, false], some (2, [(0, (2, 3)), (3, (2, 3)), (0, (2, 3)), (1, (2, 1))])),
  ([(2, 2), (5, 3), (3, 2), (2, 3), (2, 2), (2, 6)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
  ([(2, 2), (5, 3), (3, 2), (2, 3), (2, 2), (3, 8)], [false, true, false, true, false, true, false, false, false, true, false], some (2, [(0, (2, 3)), (3, (2, 3)), (0, (2, 3)), (1, (2, 1))])),
  ([(2, 2), (5, 3), (3, 2), (2, 3), (2, 2), (3, 8)], [false, true, false, true, false, true, false, false, false, true, false], some (4, []))
]

theorem RS_ok : closureOK RS = true := by decide +kernel

/-! ## The invariant -/

/-- The old tape `y` is the bits `ph` followed by an old tape of state `g` (or by blanks, `none`). -/
def TapeOK (ph : List Bool) : Option GS → List Bool → Prop
  | some g, y => ∃ y', y = ph ++ y' ∧ OL g y'
  | none, y => ∃ i, y = ph ++ zs i

/-- A frame in state `st`: near groups `st.1`, then a deep part in `Dset2`, then a far part; the old tape as in
`TapeOK`. `XS` asks for a nonempty deep part. -/
def XS0 (st : List Grp × List Bool × Option GS) (f : XF) : Prop :=
  ∃ d rest, f.gs = st.1 ++ d ++ rest ∧ (∀ x ∈ d, inD2 x = true) ∧ FarRes rest ∧ TapeOK st.2.1 st.2.2 f.y

def XS (st : List Grp × List Bool × Option GS) (f : XF) : Prop :=
  ∃ d rest, f.gs = st.1 ++ d ++ rest ∧ (∀ x ∈ d, inD2 x = true) ∧ d ≠ [] ∧ FarRes rest ∧ TapeOK st.2.1 st.2.2 f.y

theorem OL_zs (k : Nat) : ∀ (g : GS) (y : List Bool), OL g y → OL g (y ++ zs k) := by
  intro g y h
  induction h with
  | stop g j h4 => rw [← zs_add]; exact OL.stop g _ h4
  | cons g g' d r hg _ ih => rw [List.append_assoc]; exact OL.cons g g' d _ hg ih

theorem mem_takeWhile_b {p : Bool → Bool} : ∀ (l : List Bool) (x : Bool), x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | y :: l, x, h => by
    by_cases hy : p y = true
    · simp only [List.takeWhile_cons, hy, ite_true, List.mem_cons] at h
      rcases h with rfl | h
      · exact hy
      · exact mem_takeWhile_b l x h
    · simp [List.takeWhile_cons, hy] at h

theorem stripZ_spec (l : List Bool) : ∃ m, l = stripZ l ++ zs m := by
  refine ⟨(l.reverse.takeWhile (· == false)).length, ?_⟩
  have hz : l.reverse.takeWhile (· == false) = zs (l.reverse.takeWhile (· == false)).length := by
    apply eq_zs_of_all
    rw [List.all_eq_true]; intro x hx; exact mem_takeWhile_b _ x hx
  have e := List.takeWhile_append_dropWhile (p := (· == false)) (l := l.reverse)
  have : l = (l.reverse.dropWhile (· == false)).reverse ++ (l.reverse.takeWhile (· == false)).reverse := by
    rw [← List.reverse_append, e, List.reverse_reverse]
  rw [stripZ]; conv => lhs; rw [this]
  congr 1; rw [hz]; simp [zs]

theorem pad_zs (y : List Bool) : pad y = y ++ zs 4 := rfl

theorem tape_normPh (r : List Bool) (g' : Option GS) (y : List Bool)
    (h : (∃ g'', g' = some g'' ∧ ∃ y', y = r ++ y' ++ zs 4 ∧ OL g'' y') ∨ (g' = none ∧ ∃ i, y = r ++ zs i)) :
    TapeOK (normPh (r, g')) g' y := by
  rcases h with ⟨g'', rfl, y', rfl, hy⟩ | ⟨rfl, i, rfl⟩
  · exact ⟨y' ++ zs 4, by simp [normPh, List.append_assoc], OL_zs 4 _ _ hy⟩
  · obtain ⟨m, hm⟩ := stripZ_spec r
    refine ⟨m + i, ?_⟩
    simp only [normPh, Option.isNone_none, ite_true]
    conv => lhs; rw [hm]
    rw [List.append_assoc, zs_add]

/-- The start of the scan of a pass, from the old tape in state `(ph, g)`. -/
theorem start_sound (isE : Bool) (P : Nat) (ph : List Bool) (g : Option GS) (y : List Bool)
    (L : List (List Grp × List Bool × Option GS)) (hy : TapeOK ph g y) (hL : startL isE P ph g = some L) :
    ∃ t, pad y = false :: t ∧ ∀ N r, scan (if isE then P else 2) (if isE then 2 else 0) [] t = some (N, r) →
      ∃ x ∈ L, x.1 = N ∧ TapeOK (normPh (x.2.1, x.2.2)) x.2.2 r := by
  unfold startL at hL
  split at hL
  · simp at hL
  · split at hL
    · rename_i g b
      obtain ⟨y', rfl, hy'⟩ := hy
      refine ⟨b ++ y' ++ zs 4, by simp [pad_zs, List.append_assoc], ?_⟩
      intro N r hs
      obtain ⟨x, hx, hx'⟩ := scanL_sound _ _ fuelL b g L y' hL hy'
      refine ⟨x, hx, ?_⟩
      rcases hx' with ⟨g', hg', y'', hsc, hol⟩ | ⟨hn, i, hsc⟩
      · rw [hs] at hsc; simp only [Option.some.injEq, Prod.mk.injEq] at hsc
        obtain ⟨rfl, rfl⟩ := hsc
        exact ⟨rfl, tape_normPh _ _ _ (Or.inl ⟨g', hg', y'', rfl, hol⟩)⟩
      · rw [hs] at hsc; simp only [Option.some.injEq, Prod.mk.injEq] at hsc
        obtain ⟨rfl, rfl⟩ := hsc
        exact ⟨rfl, tape_normPh _ _ _ (Or.inr ⟨hn, i, rfl⟩)⟩
    · rename_i b
      obtain ⟨i, rfl⟩ := hy
      refine ⟨b ++ zs i ++ zs 4, by simp [pad_zs, List.append_assoc], ?_⟩
      intro N r hs
      simp only [scanL] at hL
      cases hs4 : scan (if isE then P else 2) (if isE then 2 else 0) [] (b ++ zs 4) with
      | none => simp [hs4] at hL
      | some r0 =>
        simp only [hs4, Option.map_some, Option.some.injEq] at hL
        subst hL
        obtain ⟨i', hi'⟩ := scan_more_zs i _ (b ++ zs 4) (Nat.le_refl _) _ _ [] r0.1 r0.2 (by rw [hs4])
        rw [List.append_assoc, zs_comm, ← List.append_assoc, hi'] at hs
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨(r0.1, r0.2, none), by simp, rfl, tape_normPh _ _ _ (Or.inr ⟨rfl, i', rfl⟩)⟩
    · obtain ⟨i, rfl⟩ := hy
      refine ⟨zs (i + 3), by rw [List.nil_append, pad_zs, ← zs_add]; rfl, ?_⟩
      intro N r hs
      simp only [scanL, List.nil_append] at hL
      cases hs4 : scan (if isE then P else 2) (if isE then 2 else 0) [] (zs 4) with
      | none => rw [hs4] at hL; simp at hL
      | some r0 =>
        rw [hs4] at hL
        simp only [Option.map_some, Option.some.injEq] at hL
        subst hL
        rw [scan_zs] at hs4
        rw [scan_zs, hs4] at hs
        simp only [Option.some.injEq] at hs
        subst hs
        exact ⟨(N, r, none), by simp, rfl, tape_normPh _ _ _ (Or.inr ⟨rfl, 0, by simp [zs]⟩)⟩
    · simp at hL


theorem scanC_inv (X : List Grp) (y t : List Bool) (f' : XF) (h : scanC X y = some f') (ht : pad y = false :: t) :
    ∃ N r, scan 2 0 [] t = some (N, r) ∧ f' = ⟨N ++ X, r⟩ := by
  unfold scanC at h; rw [ht] at h
  cases hs : scan 2 0 [] t with
  | none => simp [hs] at h
  | some x => simp only [hs, Option.map_some, Option.some.injEq] at h; exact ⟨x.1, x.2, rfl, h.symm⟩

theorem scanE_inv (P : Nat) (X : List Grp) (y t : List Bool) (f' : XF) (h : scanE P X y = some f')
    (ht : pad y = false :: t) : ∃ N r, scan P 2 [] t = some (N, r) ∧ f' = ⟨N ++ X, r⟩ := by
  unfold scanE at h
  split at h
  · rw [ht] at h
    cases hs : scan P 2 [] t with
    | none => simp [hs] at h
    | some x => simp only [hs, Option.map_some, Option.some.injEq] at h; exact ⟨x.1, x.2, rfl, h.symm⟩
  · simp at h

/-- **One pass over the old tape keeps the frame in a state of `RS`**, or overflows at the far end. The new deep part
may be empty (`XS0`); the next step needs it nonempty (`XS`). -/
theorem rs_step (st : List Grp × List Bool × Option GS) (hst : st ∈ RS) (f f' : XF) (hx : XS st f)
    (h : spass f = some f') :
    (∃ d rest, f.gs = st.1 ++ d ++ rest ∧ (∀ x ∈ st.1 ++ d, isPass x = true) ∧
      ∃ q, rest.dropWhile isPass = [(1, q)]) ∨ ∃ st' ∈ RS, XS0 st' f' := by
  obtain ⟨d, rest, hgs, hd, hdne, hr, hy⟩ := hx
  obtain ⟨gs, y⟩ := f
  simp only at hgs hy
  subst hgs
  rcases spass_window st.1 d rest y hd hdne hr f' h with hov | ⟨o, ho, d', rest', hd', hr', hsc⟩
  · exact Or.inl ⟨d, rest, rfl, hov⟩
  · right
    have hok : stepOK RS st = true := List.all_eq_true.mp RS_ok st hst
    unfold stepOK at hok
    have ho' := List.all_eq_true.mp hok o ho
    split at ho'
    · simp at ho'
    · rename_i L hL
      obtain ⟨t, ht, hT⟩ := start_sound o.1 o.2.1 st.2.1 st.2.2 y L hy hL
      have key : ∃ N r, scan (if o.1 then o.2.1 else 2) (if o.1 then 2 else 0) [] t = some (N, r) ∧
          f' = ⟨N ++ (o.2.2 ++ d' ++ rest'), r⟩ := by
        rcases hsc with ⟨he, hs⟩ | ⟨he, hs⟩
        · rw [he]; exact scanC_inv _ y t f' hs ht
        · rw [he]; exact scanE_inv _ _ y t f' hs ht
      obtain ⟨N, r, hs, rfl⟩ := key
      obtain ⟨x, hx, hxN, hxT⟩ := hT N r hs
      have hx' := List.all_eq_true.mp ho' x hx
      simp only [Bool.and_eq_true, List.all_eq_true] at hx'
      obtain ⟨hdrop, hmem⟩ := hx'
      refine ⟨_, List.contains_iff_mem.mp hmem, ((x.1 ++ o.2.2).drop (canonK (x.1 ++ o.2.2))) ++ d', rest', ?_, ?_, hr', ?_⟩
      · show N ++ (o.2.2 ++ d' ++ rest') = _
        rw [← hxN]
        have e := List.take_append_drop (canonK (x.1 ++ o.2.2)) (x.1 ++ o.2.2)
        calc x.1 ++ (o.2.2 ++ d' ++ rest') = (x.1 ++ o.2.2) ++ d' ++ rest' := by simp
          _ = (List.take (canonK (x.1 ++ o.2.2)) (x.1 ++ o.2.2) ++ List.drop (canonK (x.1 ++ o.2.2)) (x.1 ++ o.2.2))
              ++ d' ++ rest' := by rw [e]
          _ = _ := by simp only [List.append_assoc]
      · intro z hz; rcases List.mem_append.mp hz with hz | hz
        · exact hdrop z hz
        · exact hd' z hz
      · exact hxT
/-! ## Entry of the known epoch starts -/


def findS {α β : Type} (f : α → Option β) : List α → Option β
  | [] => none
  | a :: l => match f a with
    | some b => some b
    | none => findS f l

theorem findS_spec {α β : Type} (f : α → Option β) : ∀ (l : List α) (b : β), findS f l = some b → ∃ a ∈ l, f a = some b
  | [], _, h => by simp [findS] at h
  | a :: l, b, h => by
    simp only [findS] at h
    cases ha : f a with
    | some b' => rw [ha] at h; simp only [Option.some.injEq] at h; subst h; exact ⟨a, by simp, ha⟩
    | none =>
      rw [ha] at h
      obtain ⟨a', ha', h'⟩ := findS_spec f l b h
      exact ⟨a', by simp [ha'], h'⟩

def genPath : GS → List Grp → Option GS
  | g, [] => some g
  | g, d :: ds => (genNext g d).bind (genPath · ds)

def entryFind (f : XF) (old : List Grp) : Option ((List Grp × List Bool × Option GS) × GS) :=
  findS (fun st => match st.2.2 with
    | none => none
    | some g => findS (fun j =>
        if f.y == st.2.1 ++ ((old.drop j).map cvw).flatten && st.1 == f.gs.take st.1.length &&
            ((f.gs.drop st.1.length).head?.any inD2) && tailFit ((f.gs.drop st.1.length).drop 1)
        then (genPath g (old.drop j)).map (fun g2 => (st, g2)) else none) (List.range (old.length + 1))) RS

theorem padN_zs : ∀ (n : Nat) (r : List Bool), padN n r = r ++ zs (4 * n)
  | 0, r => by simp [padN, zs]
  | n + 1, r => by
    rw [padN, padN_zs n, pad_zs, List.append_assoc, ← zs_add]; congr 2; omega

theorem OL_path : ∀ (ds : List Grp) (g g2 : GS) (r : List Bool), genPath g ds = some g2 → OL g2 r →
    OL g ((ds.map cvw).flatten ++ r)
  | [], g, g2, r, h, hr => by simp only [genPath, Option.some.injEq] at h; subst h; simpa using hr
  | d :: ds, g, g2, r, h, hr => by
    simp only [genPath] at h
    cases hg : genNext g d with
    | none => simp [hg] at h
    | some g' =>
      simp only [hg, Option.bind_some] at h
      have := OL_path ds g' g2 r h hr
      simp only [List.map_cons, List.flatten_cons, List.append_assoc]
      exact OL.cons g g' d _ hg this

/-- **Entry**: if the epoch start `old` reaches, after `P` passes read from its window, a state of `RS` found by
`entryFind`, then for every deeper old tape `r` in the language from the generator state `g2`, the real frame after
`P` passes is in that state with a nonempty deep part. -/
theorem entry (old : List Grp) (P : Nat) (st : List Grp × List Bool × Option GS) (g2 : GS)
    (h : (tIter P ⟨[], epWin old⟩).bind (fun f => entryFind f old) = some (st, g2)) :
    st ∈ RS ∧ ∀ r, OL g2 r → ∃ f, sIter P ⟨[], epWin old ++ r⟩ = some f ∧ XS st f := by
  cases hT : tIter P ⟨[], epWin old⟩ with
  | none => simp [hT] at h
  | some f =>
    simp only [hT, Option.bind_some] at h
    obtain ⟨st', hst', hst⟩ := findS_spec _ _ _ h
    split at hst
    · simp at hst
    · rename_i g hg
      obtain ⟨j, -, hj⟩ := findS_spec _ _ _ hst
      split at hj
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at hc
        obtain ⟨⟨⟨hy, hw⟩, x, hx, hxD⟩, hfit⟩ := hc
        cases hp : genPath g (old.drop j) with
        | none => simp [hp] at hj
        | some g2' =>
          simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          refine ⟨hst', fun r hr => ⟨⟨f.gs, f.y ++ padN P r⟩, tIter_window P [] (epWin old) r f hT, ?_⟩⟩
          obtain ⟨d0, rest, hl, hd0, hrest⟩ := tailFit_spec _ hfit
          have hdrop : f.gs.drop st'.1.length = x :: d0 ++ rest := by
            cases h' : f.gs.drop st'.1.length with
            | nil => rw [h'] at hx; simp at hx
            | cons a l => rw [h'] at hx hl; simp only [List.head?_cons, Option.some.injEq] at hx; subst hx
                          simp only [List.drop_one, List.tail_cons] at hl; rw [hl]; rfl
          refine ⟨x :: d0, rest, ?_, ?_, by simp, hrest, ?_⟩
          · show f.gs = _
            conv => lhs; rw [← List.take_append_drop st'.1.length f.gs]
            rw [← hw, hdrop]; simp
          · intro z hz; simp only [List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact hxD
            · exact hd0 z hz
          · rw [hg]
            refine ⟨((old.drop j).map cvw).flatten ++ (r ++ zs (4 * P)), ?_, OL_path _ _ _ _ hp (OL_zs _ _ _ hr)⟩
            show f.y ++ padN P r = _
            rw [hy, padN_zs]; simp
      · simp at hj

def entryRes (old : List Grp) (P : Nat) : Option ((List Grp × List Bool × Option GS) × GS) :=
  (tIter P ⟨[], epWin old⟩).bind (fun f => entryFind f old)

theorem epA3_entry_c : entryRes oldA3 66 =
    some (([], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])), 4, []) :=
  eq_of_beq (by decide +kernel : (entryRes oldA3 66 == some (([], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])), 4, [])) = true)
theorem epA4_entry_c : entryRes oldA4 32 =
    some (([], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])), 4, []) :=
  eq_of_beq (by decide +kernel : (entryRes oldA4 32 == some (([], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])), 4, [])) = true)
theorem epE3_entry_c : entryRes oldE3 38 =
    some (([], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])), 4, []) :=
  eq_of_beq (by decide +kernel : (entryRes oldE3 38 == some (([], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])), 4, [])) = true)
theorem epE4_entry_c : entryRes oldE4 27 =
    some (([(2, 2), (7, 3)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
      4, []) :=
  eq_of_beq (by decide +kernel : (entryRes oldE4 27 == some (([(2, 2), (7, 3)], [false, true, false, true, false, true, false, false, false, true, false], some (4, [])),
      4, [])) = true)

/-- The four known later epoch starts enter a state of `RS` (with a nonempty deep part) whenever the old tape beyond
their window is in the language from 4 W's after a digit. -/
theorem ep_entry (r : List Bool) (hr : OL (4, []) r) :
    (∃ st ∈ RS, ∃ f, sIter 66 ⟨[], epWin oldA3 ++ r⟩ = some f ∧ XS st f) ∧
    (∃ st ∈ RS, ∃ f, sIter 32 ⟨[], epWin oldA4 ++ r⟩ = some f ∧ XS st f) ∧
    (∃ st ∈ RS, ∃ f, sIter 38 ⟨[], epWin oldE3 ++ r⟩ = some f ∧ XS st f) ∧
    (∃ st ∈ RS, ∃ f, sIter 27 ⟨[], epWin oldE4 ++ r⟩ = some f ∧ XS st f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := entry _ _ _ _ epA3_entry_c; exact ⟨_, h1, h2 r hr⟩
  · obtain ⟨h1, h2⟩ := entry _ _ _ _ epA4_entry_c; exact ⟨_, h1, h2 r hr⟩
  · obtain ⟨h1, h2⟩ := entry _ _ _ _ epE3_entry_c; exact ⟨_, h1, h2 r hr⟩
  · obtain ⟨h1, h2⟩ := entry _ _ _ _ epE4_entry_c; exact ⟨_, h1, h2 r hr⟩
end U89727
