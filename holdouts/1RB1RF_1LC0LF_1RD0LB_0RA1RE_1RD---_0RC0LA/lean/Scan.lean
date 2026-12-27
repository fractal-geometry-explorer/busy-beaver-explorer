import Start

/-!
# Every end move by four token rules

After the return (state C right of `010`) or an E-turn (state E right of `111 (10)^P`), the head reads the old tape
`y` from left to right.  It keeps one open group `(10)^p (11)^q` on its left (state D, `p ≥ 1`) and reads `y` in
tokens:

* `10`: the open group gets one more `11` (`r10`);
* `0100`: a new open group `(10)^2` starts; with `q = 0` it joins the open group instead (`r0100`);
* `0010`: with `q = 0`, `p` grows by 2 (`r0010a`); with `q ≥ 1` one `11` is taken back and a new open group
  `(10)^3` starts, or joins when `q = 1` (`r0010b`);
* `0101`, or blank tape: the head turns into the next carry start, in state B with `001` on its right (`r0101`,
  `rblank`); an open group with `q = 0` is a run of `10`, which the carry crosses (`rcross`).

`scan` is this reading as a function on words, `scan_sound` its proof for every tape.  It replaces the 26 end-move
families and the normal end of `XPass.lean`: `spass` is `xpass` with these end moves (`spass_sound`), and
`never_halt_A'`, `never_halt_E'` are `Start.never_halt_A`, `…_E` for it.  So the four machines never halt if, from the
start frames, the old tape can always be read in these tokens and the turns are always defined; the only way `scan`
fails is a word that is not a sequence of tokens (such as `11`, `0110` or `000` after a token).
-/

set_option linter.unusedSimpArgs false

namespace U89727

open TM

/-! ## The token rules, for any tape around (each a few steps) -/

theorem r10 (L R : Tape) : steps 2 ⟨L, app [true, false] R, .D⟩ = some ⟨app [true, true] L, R, .D⟩ := rfl
theorem r0100 (L R : Tape) :
    steps 4 ⟨L, app [false, true, false, false] R, .D⟩ = some ⟨app [true, false, true, false] L, R, .D⟩ := rfl
theorem r0010a (L R : Tape) :
    steps 14 ⟨app [true, false] L, app [false, false, true, false] R, .D⟩ =
      some ⟨app [true, false, true, false, true, false] L, R, .D⟩ := rfl
theorem r0010b (L R : Tape) :
    steps 16 ⟨app [true, true, true] L, app [false, false, true, false] R, .D⟩ =
      some ⟨app [true, false, true, false, true, false, true] L, R, .D⟩ := rfl
theorem r0101 (L R : Tape) :
    steps 6 ⟨L, app [false, true, false, true] R, .D⟩ = some ⟨L, app U1 (cons false R), .B⟩ := rfl
theorem rblank (L : Tape) : steps 4 ⟨L, blank, .D⟩ = some ⟨L, app U1 blank, .B⟩ := rfl
theorem rcross (L R : Tape) :
    steps 2 ⟨app [true, false] L, app U1 R, .B⟩ = some ⟨L, app U1 (app [false, true] R), .B⟩ := rfl
theorem rstartC (L R : Tape) : steps 1 ⟨app U0 L, cons false R, .C⟩ = some ⟨app [true, false, true, false] L, R, .D⟩ := rfl
theorem rstartE (L R : Tape) :
    steps 1 ⟨app [true, true, true] L, cons false R, .E⟩ = some ⟨app [true, true, true, true] L, R, .D⟩ := rfl

/-! ## The reading as a function -/

/-- Read `y` (then blank) with the open group `p.q`; `acc`: the groups closed so far, nearest first.  The result: the
groups to put in front of the base, and the old tape right of the next carry start. -/
def scan (p q : Nat) (acc : List Grp) : List Bool → Option (List Grp × List Bool)
  | true :: false :: t => scan p (q + 1) acc t
  | false :: true :: false :: false :: t => if q = 0 then scan (p + 2) 0 acc t else scan 2 0 ((p, q) :: acc) t
  | false :: false :: true :: false :: t =>
    if q = 0 then scan (p + 2) 0 acc t else if q = 1 then scan (p + 3) 0 acc t else scan 3 0 ((p, q - 1) :: acc) t
  | false :: true :: false :: true :: t =>
    some (if q = 0 then (acc, repw p [false, true] ++ false :: t) else ((p, q) :: acc, false :: t))
  | y => if y.all (· == false) then some (if q = 0 then (acc, repw p [false, true]) else ((p, q) :: acc, [])) else none

/-- The open group on the left, `(11)^q (10)^p` nearest first. -/
def opn (p q : Nat) (L : Tape) : Tape := rep q [true, true] (rep p [true, false] L)

theorem repw_succ' (p : Nat) (w : List Bool) : repw (p + 1) w = repw p w ++ w := by
  simp only [repw, List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]

theorem cross_run (L R : Tape) : ∀ p, ∃ n, steps n ⟨rep p [true, false] L, app U1 R, .B⟩ =
    some ⟨L, app U1 (app (repw p [false, true]) R), .B⟩
  | 0 => ⟨0, rfl⟩
  | p + 1 => by
    obtain ⟨n, h⟩ := cross_run L (app [false, true] R) p
    refine ⟨2 + n, steps_seq trans (rcross _ R) ?_⟩
    have e : app (repw (p + 1) [false, true]) R = app (repw p [false, true]) (app [false, true] R) := by
      rw [repw_succ', app_app]
    rw [e]; exact h

theorem all_false_blank : ∀ (y : List Bool), y.all (· == false) = true → app y blank = blank
  | [], _ => rfl
  | a :: y, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [app_cons, all_false_blank y h.2, h.1]; exact cons_false_blank

/-- The turn into the next carry start (after `0101` or at the blank), with `R = rest` then blank on the right. -/
theorem scan_end (p q : Nat) (acc gs : List Grp) (R : Tape) (rest : List Bool) (hR : R = app rest blank) :
    ∃ n, steps n ⟨opn p q (GL (acc ++ gs) blank), app U1 R, .B⟩ =
      some (XF.cfg ⟨(if q = 0 then (acc, repw p [false, true] ++ rest) else ((p, q) :: acc, rest)).1 ++ gs,
        (if q = 0 then (acc, repw p [false, true] ++ rest) else ((p, q) :: acc, rest)).2⟩) := by
  by_cases hq : q = 0
  · subst hq
    obtain ⟨n, h⟩ := cross_run (GL (acc ++ gs) blank) R p
    refine ⟨n, ?_⟩
    rw [hR] at h
    simp only [opn, rep, if_true, XF.cfg, hR, ← app_app]
    exact h
  · simp only [if_neg hq]; refine ⟨0, ?_⟩; simp only [XF.cfg, opn, GL, G, hR, List.cons_append]; rfl

theorem opn_head (p q : Nat) (L : Tape) (hp : 1 ≤ p) : rep q [true, true] (rep p [true, false] L) 0 = true := by
  cases q with
  | zero => obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩; rfl
  | succ q => rfl

theorem scan_sound_aux : ∀ (n : Nat) (y : List Bool), y.length ≤ n → ∀ (p q : Nat) (acc gs : List Grp), 1 ≤ p →
    ∀ (out : List Grp) (y' : List Bool), scan p q acc y = some (out, y') →
    ∃ k, steps k ⟨opn p q (GL (acc ++ gs) blank), app y blank, .D⟩ = some (XF.cfg ⟨out ++ gs, y'⟩) := by
  intro n
  induction n with
  | zero =>
    intro y hy p q acc gs hp out y' h
    have : y = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp only [scan, List.all_nil, if_true, Option.some.injEq] at h
    obtain ⟨k, hk⟩ := scan_end p q acc gs blank [] rfl
    simp only [List.append_nil] at hk
    rw [h] at hk
    exact ⟨4 + k, steps_seq trans (rblank _) hk⟩
  | succ n ih =>
    intro y hy p q acc gs hp out y' h
    unfold scan at h
    split at h
    · rename_i t
      simp only [List.length_cons] at hy
      obtain ⟨k, hk⟩ := ih t (by omega) p (q + 1) acc gs hp out y' h
      exact ⟨2 + k, steps_seq trans (r10 _ (app t blank)) (by simpa only [opn, rep] using hk)⟩
    · rename_i t
      simp only [List.length_cons] at hy
      split at h
      · rename_i hq; subst hq
        obtain ⟨k, hk⟩ := ih t (by omega) (p + 2) 0 acc gs (by omega) out y' h
        refine ⟨4 + k, steps_seq trans (r0100 _ (app t blank)) ?_⟩
        simpa only [opn, rep, app_app, List.cons_append, List.nil_append] using hk
      · obtain ⟨k, hk⟩ := ih t (by omega) 2 0 ((p, q) :: acc) gs (by omega) out y' h
        refine ⟨4 + k, steps_seq trans (r0100 _ (app t blank)) ?_⟩
        simpa only [opn, rep, GL, G, List.cons_append, List.nil_append, app_app] using hk
    · rename_i t
      simp only [List.length_cons] at hy
      obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      split at h
      · rename_i hq; subst hq
        obtain ⟨k, hk⟩ := ih t (by omega) (p' + 1 + 2) 0 acc gs (by omega) out y' h
        refine ⟨14 + k, steps_seq trans (r0010a (rep p' [true, false] (GL (acc ++ gs) blank)) (app t blank)) ?_⟩
        simpa only [opn, rep, app_app, List.cons_append, List.nil_append] using hk
      · rename_i hq
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        have hX := tape_cons_tail (rep q' [true, true] (rep (p' + 1) [true, false] (GL (acc ++ gs) blank))) true
          (opn_head _ _ _ (by omega))
        have e1 : opn (p' + 1) (q' + 1) (GL (acc ++ gs) blank) =
            app [true, true, true] (tail (rep q' [true, true] (rep (p' + 1) [true, false] (GL (acc ++ gs) blank)))) := by
          unfold opn
          rw [show rep (q' + 1) [true, true] (rep (p' + 1) [true, false] (GL (acc ++ gs) blank)) =
            app [true, true] (rep q' [true, true] (rep (p' + 1) [true, false] (GL (acc ++ gs) blank))) from rfl]
          conv => lhs; rw [hX]
          rfl
        have e2 : app [true, false, true, false, true, false, true]
              (tail (rep q' [true, true] (rep (p' + 1) [true, false] (GL (acc ++ gs) blank)))) =
            rep 3 [true, false] (rep q' [true, true] (rep (p' + 1) [true, false] (GL (acc ++ gs) blank))) := by
          conv => rhs; rw [hX]
          rfl
        rw [e1]
        split at h
        · rename_i h1
          obtain rfl : q' = 0 := by omega
          obtain ⟨k, hk⟩ := ih t (by omega) (p' + 1 + 3) 0 acc gs (by omega) out y' h
          refine ⟨16 + k, steps_seq trans (r0010b _ (app t blank)) ?_⟩
          rw [e2]
          have e3 : opn (p' + 1 + 3) 0 (GL (acc ++ gs) blank) =
              rep 3 [true, false] (rep 0 [true, true] (rep (p' + 1) [true, false] (GL (acc ++ gs) blank))) := by
            simp only [opn, rep]
          rw [← e3]; exact hk
        · rename_i h1
          obtain ⟨k, hk⟩ := ih t (by omega) 3 0 ((p' + 1, q' + 1 - 1) :: acc) gs (by omega) out y' h
          refine ⟨16 + k, steps_seq trans (r0010b _ (app t blank)) ?_⟩
          rw [e2]
          simpa only [opn, rep, GL, G, List.cons_append, Nat.add_sub_cancel] using hk
    · rename_i t
      simp only [Option.some.injEq] at h
      obtain ⟨k, hk⟩ := scan_end p q acc gs (cons false (app t blank)) (false :: t) rfl
      rw [h] at hk
      exact ⟨6 + k, steps_seq trans (r0101 _ (app t blank)) hk⟩
    · split at h
      · rename_i hall
        simp only [Option.some.injEq] at h
        obtain ⟨k, hk⟩ := scan_end p q acc gs blank [] rfl
        simp only [List.append_nil] at hk
        rw [h] at hk
        refine ⟨4 + k, ?_⟩
        rw [all_false_blank _ hall]
        exact steps_seq trans (rblank _) hk
      · simp at h

/-! ## The pass with these end moves -/

def pad (y : List Bool) : List Bool := y ++ [false, false, false, false]

theorem app_pad (y : List Bool) : app (pad y) blank = app y blank := by
  simp only [pad, ← app_app]
  congr 1
  show cons false (cons false (cons false (cons false blank))) = blank
  simp only [cons_false_blank]

/-- The end move after a return (state C right of `010`). -/
def scanC (out : List Grp) (y : List Bool) : Option XF :=
  match pad y with
  | false :: t => (scan 2 0 [] t).map fun r => ⟨r.1 ++ out, r.2⟩
  | _ => none

/-- The end move after an E-turn (state E right of `111 (10)^P`). -/
def scanE (P : Nat) (r : List Grp) (y : List Bool) : Option XF :=
  if 1 ≤ P then
    match pad y with
    | false :: t => (scan P 2 [] t).map fun x => ⟨x.1 ++ r, x.2⟩
    | _ => none
  else none

theorem scanC_sound (out : List Grp) (y : List Bool) (f : XF) (h : scanC out y = some f) :
    ∃ n, 0 < n ∧ steps n ⟨app U0 (GL out blank), app y blank, .C⟩ = some f.cfg := by
  unfold scanC at h
  split at h
  · rename_i t ht
    cases hs : scan 2 0 [] t with
    | none => simp [hs] at h
    | some x =>
      simp only [hs, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨k, hk⟩ := scan_sound_aux t.length t (Nat.le_refl _) 2 0 [] out (by omega) x.1 x.2 (by rw [hs])
      rw [← app_pad, ht]
      refine ⟨1 + k, by omega, steps_seq trans (rstartC _ (app t blank)) ?_⟩
      simpa only [opn, rep, app_app, List.cons_append, List.nil_append] using hk
  · simp at h

theorem scanE_sound (P : Nat) (r : List Grp) (y : List Bool) (f : XF) (h : scanE P r y = some f) :
    ∃ n, 0 < n ∧ steps n ⟨app [true, true, true] (rep P [true, false] (GL r blank)), app y blank, .E⟩ = some f.cfg := by
  unfold scanE at h
  split at h
  · rename_i hP
    split at h
    · rename_i t ht
      cases hs : scan P 2 [] t with
      | none => simp [hs] at h
      | some x =>
        simp only [hs, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨k, hk⟩ := scan_sound_aux t.length t (Nat.le_refl _) P 2 [] r hP x.1 x.2 (by rw [hs])
        rw [← app_pad, ht]
        refine ⟨1 + k, by omega, steps_seq trans (rstartE _ (app t blank)) ?_⟩
        simpa only [opn, rep, app_app, List.cons_append, List.nil_append] using hk
    · simp at h
  · simp at h

/-- `xpass` with the token end moves. -/
def spass (f : XF) : Option XF :=
  match core f.gs with
  | some out => scanC out f.y
  | none =>
    match f.gs.takeWhile isPass, turn (f.gs.dropWhile isPass) with
    | [], some (.inr (P, r)) => scanE P r f.y
    | _, _ => xpass f

theorem spass_sound (f f' : XF) (h : spass f = some f') : ∃ n, 0 < n ∧ steps n f.cfg = some f'.cfg := by
  obtain ⟨gs, y⟩ := f
  unfold spass at h
  simp only at h
  split at h
  · rename_i out hc
    obtain ⟨n1, hn1, h1⟩ := core_sound gs out hc (app y blank)
    obtain ⟨n2, -, h2⟩ := scanC_sound out y f' h
    exact ⟨n1 + n2, by omega, steps_seq trans h1 h2⟩
  · split at h
    · rename_i P r hpre0 hturn
      have hsplit : gs = gs.takeWhile isPass ++ gs.dropWhile isPass := (List.takeWhile_append_dropWhile).symm
      have hg : gs = gs.dropWhile isPass := by rw [hpre0] at hsplit; simpa using hsplit
      obtain ⟨n1, h1⟩ := turn_E_sound _ r P hturn (app y blank)
      rw [← hg] at h1
      obtain ⟨n2, hn2, h2⟩ := scanE_sound P r y f' h
      exact ⟨n1 + n2, by omega, steps_seq trans h1 h2⟩
    · exact xpass_sound _ _ h

def sIter : Nat → XF → Option XF
  | 0, f => some f
  | j + 1, f => (spass f).bind (sIter j)

theorem sIter_sound (j : Nat) (f f' : XF) (h : sIter j f = some f') :
    ∃ n, j ≤ n ∧ steps n f.cfg = some f'.cfg := by
  induction j generalizing f with
  | zero => simp only [sIter, Option.some.injEq] at h; subst h; exact ⟨0, Nat.le_refl _, rfl⟩
  | succ j ih =>
    simp only [sIter] at h
    cases hp : spass f with
    | none => simp [hp] at h
    | some f1 =>
      simp only [hp, Option.bind_some] at h
      obtain ⟨n1, hn1, h1⟩ := spass_sound f f1 hp
      obtain ⟨n2, hn2, h2⟩ := ih f1 h
      exact ⟨n1 + n2, by omega, steps_seq trans h1 h2⟩

theorem not_halts_of_sIter {f : XF} (h : ∀ j, (sIter j f).isSome) : ¬ Halts trans f.cfg := by
  rintro ⟨n, d, hd, hs⟩
  obtain ⟨f', hf⟩ := Option.isSome_iff_exists.1 (h (n + 1))
  obtain ⟨m, hm, hr⟩ := sIter_sound _ f f' hf
  obtain ⟨k, rfl⟩ : ∃ k, m = n + (k + 1) := ⟨m - n - 1, by omega⟩
  have hr : TM.steps trans (n + (k + 1)) f.cfg = some f'.cfg := hr
  rw [steps_halt trans hd hs k] at hr
  cases hr

/-- **If the token pass repeats for ever from `startA`, neither machine with start A halts.** -/
theorem never_halt_A' (h : ∀ j, (sIter j Start.startA).isSome) :
    ¬ H89727.HaltsFromBlank ∧ ¬ Halts Link.H71717 (blankCfg .A) :=
  Link.neither_halts_A.2 (by rw [halts_iff_of_steps' trans Start.reach_startA]; exact not_halts_of_sIter h)

/-- **If the token pass repeats for ever from `startE`, neither machine with start E halts.** -/
theorem never_halt_E' (h : ∀ j, (sIter j Start.startE).isSome) :
    ¬ Halts Link.H87823 (blankCfg .A) ∧ ¬ Halts Link.H149064 (blankCfg .A) :=
  Link.neither_halts_E.2 (by rw [halts_iff_of_steps' trans Start.reach_startE]; exact not_halts_of_sIter h)

theorem first_spasses_A : (sIter 120 Start.startA).isSome = true := by decide +kernel
theorem first_spasses_E : (sIter 120 Start.startE).isSome = true := by decide +kernel

end U89727
