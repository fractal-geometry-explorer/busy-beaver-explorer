import WalkComplete

/-!
# Halting from blank tape, reduced to the orbit of the closed map

`rebuild_complete` (`WalkComplete.lean`) proves one rebuild at a time: from a V = 0 moment (h, N, n) whose walk stops
below the top of N, the machine reaches the next V = 0 moment of the closed map.  This file strings those rebuilds
into one statement about the run from blank tape.

* `nextS` is the closed map on macro states (h, N, n), N the up-counter as written on the tape (least significant
  digit first, with its leading zeros).  It is `none` where the map is not proved to be the machine's rebuild: when the
  walk does not stop with a pair to spare below the top of N.
* `nextS_plus`: from every state with 1 ≤ n and |N| ≤ n + 1 where `nextS` gives a next state, the machine reaches the
  next state's V = 0 moment in one step or more, and the bounds hold again.
* `not_halts_of_orbit`: if the orbit of `nextS` from such a state never stops, the machine never halts from it.
* `blank_to_s4`: the run from blank tape reaches the V = 0 moment `s4` (header `0110101`, n = 287): 701,429 steps
  evaluated by the kernel to the first V = 0 moment, four rebuilds of the map, and the one rebuild of the run that
  reads the counter up to its top (`rebuild_top`, which the map does not cover: the walk ends on the sentinel, and
  the up-counter left is 1).
* `halts_only_if_orbit_stops`: **the machine halts from blank tape only if the orbit of `nextS` from `s4` stops.**
  So non-halting is now a statement about an integer map alone: every walk of the orbit from `s4` stops with a
  pair to spare below the top of the counter.
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1000

namespace H49767
open TM
open H49767Delta (Mode walkAux walk termO termQ termStop pv lower)

local notation "rf" => List.replicate

/-! ## The map -/

/-- A macro state: header (false = `0110101`, true = `0110111`), up-counter digits (lowest first, the top one the
sentinel or a leading zero), number n of digits of the down-counter. -/
abbrev MState := Bool × List Bool × Nat

/-- The V = 0 moment of a macro state. -/
def mc (s : MState) : Config := mcfg s.1 s.2.1 s.2.2

/-- The closed map, where it is proved to be the machine's rebuild; `none` when the walk does not stop with a pair to
spare below the top of N.  The new counter is written with n' + 1 digits. -/
def nextS (s : MState) : Option MState :=
  match walk s.1 (pairsOf s.2.1) with
  | some (i, b, δ) =>
    if 2 * i + 2 ≤ s.2.1.length then
      some (b, bitsOf (s.2.2 + 5 * i + 3 + 1) (val (s.2.1.drop (2 * i + 1)) + 2 ^ (s.2.2 + 5 * i + 3) - δ),
        s.2.2 + 5 * i + 3)
    else none
  | none => none

/-- The bounds under which the map is proved: n ≥ 1 and |N| ≤ n + 1. -/
def Good (s : MState) : Prop := 1 ≤ s.2.2 ∧ s.2.1.length ≤ s.2.2 + 1

/-- The orbit of the map: `n` steps from `s₀`, `none` once it stops. -/
def orb (s₀ : MState) : Nat → Option MState
  | 0 => some s₀
  | k + 1 => (orb s₀ k).bind nextS

/-! ## Bit lists -/

theorem bitsOf_val : ∀ u : List Bool, bitsOf u.length (val u) = u
  | [] => rfl
  | b :: u => by
    simp only [List.length_cons, bitsOf, val]
    have h1 : ((if b then 1 else 0) + 2 * val u) / 2 = val u := by cases b <;> simp <;> omega
    rw [h1, bitsOf_val u]
    cases b <;> simp <;> omega

/-! ## Two V = 0 moments with different n are different configurations -/

theorem app_get (w : List Bool) (s : Tape) (i : Nat) : app w s (w.length + i) = s i := by
  induction w with
  | nil => simp
  | cons a w ih => rw [List.length_cons, show w.length + 1 + i = (w.length + i) + 1 by omega]; exact ih

theorem encV_zeros_get (n : Nat) (s : Tape) (i : Nat) : encV (rf n false) s (2 * n + i) = s i := by
  induction n with
  | zero => simp [encV]
  | succ n ih =>
    rw [List.replicate_succ, show 2 * (n + 1) + i = (2 * n + i) + 1 + 1 by omega]
    simp only [encV, dV, app]
    exact ih

theorem encV_zeros_in (n : Nat) (s : Tape) : ∀ k, k < n → encV (rf n false) s (2 * k + 1) = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    rw [List.replicate_succ]
    simp only [encV, dV, app]
    cases k with
    | zero => rfl
    | succ k => rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega]; exact ih k (by omega)

theorem hdr_length (h : Bool) : (hdr h).length = 7 := by cases h <;> rfl

theorem mcfg_ne {h h' : Bool} {X X' : List Bool} {n n' : Nat} (hlt : n < n') : mcfg h X n ≠ mcfg h' X' n' := by
  intro e
  have e2 := congrArg (fun c : Config => c.r (7 + (2 * n + 1))) e
  simp only [mcfg] at e2
  rw [← hdr_length h] at e2
  rw [app_get, show 2 * n + 1 = 2 * n + 1 by rfl, encV_zeros_get] at e2
  rw [hdr_length h, ← hdr_length h', app_get, encV_zeros_in n' _ n hlt] at e2
  exact absurd e2 (by decide)

/-! ## One rebuild of the map, one step or more of the machine -/

theorem reach_plus {c c' : Config} (h : Reach c c') (hne : c ≠ c') : ∃ t, 1 ≤ t ∧ steps t c = some c' := by
  obtain ⟨t, ht⟩ := h
  cases t with
  | zero => simp [steps, TM.steps] at ht; exact absurd ht hne
  | succ t => exact ⟨t + 1, by omega, ht⟩

theorem nextS_plus (s s' : MState) (hg : Good s) (hs : nextS s = some s') :
    Good s' ∧ ∃ t, 1 ≤ t ∧ steps t (mc s) = some (mc s') := by
  obtain ⟨h, N, n⟩ := s
  obtain ⟨hn, hL⟩ := hg
  change 1 ≤ n at hn
  change N.length ≤ n + 1 at hL
  simp only [nextS] at hs
  split at hs
  · rename_i i b δ hw
    split at hs
    · rename_i hi
      simp only [Option.some.injEq] at hs
      subst hs
      obtain ⟨u, hR, hul, huv⟩ := rebuild_complete h N n hn i b δ hw hL hi
      have hu : u = bitsOf (n + 5 * i + 3 + 1) (val (N.drop (2 * i + 1)) + 2 ^ (n + 5 * i + 3) - δ) := by
        rw [← bitsOf_val u, hul]; congr 1; omega
      subst hu
      refine ⟨⟨show 1 ≤ n + 5 * i + 3 by omega, show (bitsOf _ _).length ≤ _ by simp [length_bitsOf]⟩, ?_⟩
      exact reach_plus hR (mcfg_ne (show n < n + 5 * i + 3 by omega))
    · cases hs
  · cases hs

/-! ## An orbit that never stops: no halt -/

theorem orb_reach (s₀ : MState) (hg : Good s₀) :
    ∀ k s, orb s₀ k = some s → Good s ∧ ∃ t, k ≤ t ∧ steps t (mc s₀) = some (mc s) := by
  intro k
  induction k with
  | zero =>
    intro s h
    simp only [orb, Option.some.injEq] at h
    subst h
    exact ⟨hg, 0, Nat.le_refl _, rfl⟩
  | succ k ih =>
    intro s h
    simp only [orb] at h
    cases e : orb s₀ k with
    | none => rw [e] at h; cases h
    | some s₁ =>
      rw [e] at h
      obtain ⟨hg1, t, hkt, ht⟩ := ih s₁ e
      obtain ⟨hg2, u, hu, hu'⟩ := nextS_plus s₁ s hg1 h
      exact ⟨hg2, t + u, by omega, steps_seq trans ht hu'⟩

/-- **No halt while the orbit goes on.**  If the orbit of the closed map from a state with n ≥ 1 and |N| ≤ n + 1
never stops, the machine never halts from any configuration that reaches that state's V = 0 moment. -/
theorem not_halts_of_orbit (c : Config) (s₀ : MState) (hc : Reach c (mc s₀)) (hg : Good s₀)
    (hall : ∀ k, orb s₀ k ≠ none) : ¬ Halts trans c := by
  obtain ⟨t₀, ht₀⟩ := hc
  apply not_halts_of_forall trans
  apply forall_of_unbounded trans (fun t => ∃ c', steps t c = some c')
  · intro k
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (hall k)
    obtain ⟨-, t, hkt, ht⟩ := orb_reach s₀ hg k s hs
    exact ⟨t₀ + t, by omega, _, steps_seq trans ht₀ ht⟩
  · intro t ht
    exact ht

/-! ## From blank tape to the state after the top-reaching rebuild -/

theorem encU_eq_app : ∀ (X : List Bool) (L : Tape), encU X L = app (X.flatMap dU) L
  | [], _ => rfl
  | b :: X, L => by simp only [encU, List.flatMap_cons, encU_eq_app X L, app_app]

theorem encV_eq_app : ∀ (v : List Bool) (R : Tape), encV v R = app (v.flatMap dV) R
  | [], _ => rfl
  | b :: v, R => by simp only [encV, List.flatMap_cons, encV_eq_app v R, app_app]

/-- The first V = 0 moment: header `0110111`, n = 14, N = 13479 (14 digits, the top one the sentinel). -/
def sm1 : MState := (true, bitsOf 14 13479, 14)

/-- The tape at step 699: a tick configuration with up-counter 1 and down-counter 13478 (14 digits). -/
def l0 : List Bool := [false, false, true]
def r0 : List Bool := [false, true, true, false, true, true, true] ++ ((bitsOf 14 13478).flatMap dV ++ [true])

/-- 699 steps from blank tape, evaluated by the kernel. -/
theorem blank_fsteps : fsteps 699 (FCfg.blank .A) = some ⟨l0, r0, .D⟩ := by
  decide +kernel

theorem l0_eq : false :: false :: (true :: rf 13 false).flatMap dU = l0 ++ rf 69 false := by decide

theorem l0_tape : app l0 blank = cons false (cons false (encU (true :: rf 13 false) blank)) := by
  rw [encU_eq_app, ← app_pad l0 69, ← l0_eq]; rfl

theorem r0_tape : app r0 blank = app hdr1 (encV (bitsOf 14 13478) (cons true blank)) := by
  rw [encV_eq_app, r0, ← app_app, ← app_app]; rfl

/-- The first V = 0 moment: 699 steps by the kernel, then a phase of 13,478 ticks. -/
theorem blank_to_sm1 : Reach init (mc sm1) := by
  have h1 : steps 699 init = some (tcfg hdr1 (true :: rf 13 false) (bitsOf 14 13478) blank (cons true blank)) := by
    show TM.steps trans 699 init = _
    rw [show init = (FCfg.blank St.A).toCfg from rfl, FCfg.steps_eq,
      show TM.fsteps trans 699 (FCfg.blank St.A) = _ from blank_fsteps]
    show some (⟨app l0 blank, app r0 blank, .D⟩ : Config) = _
    rw [l0_tape, r0_tape]; rfl
  have hu : val (true :: rf 13 false) + val (bitsOf 14 13478) < 2 ^ (true :: rf 13 false).length := by
    rw [val_bitsOf 14 13478 (by decide)]; simp only [val, val_replicate_false, List.length_cons, List.length_replicate]
    decide
  obtain ⟨u', t, ht, hul, huv⟩ := phase_to_zero hdr1 (Or.inr rfl) _ _ blank (cons true blank) hu
  have hu' : u' = bitsOf 14 13479 := by
    rw [← bitsOf_val u', hul, huv, val_bitsOf 14 13478 (by decide)]
    simp only [val, val_replicate_false, List.length_cons, List.length_replicate]
    decide
  subst hu'
  rw [length_bitsOf] at ht
  exact ⟨699 + t, steps_seq trans h1 ht⟩

/-- The states the map passes through from `sm1`: n = 32, 45, 53, 81. -/
def s0 : MState := (false, bitsOf 33 4290969032, 32)
def s1 : MState := (false, bitsOf 46 35184506169613, 45)
def s2 : MState := (true, bitsOf 54 9011597318011457, 53)
def s3 : MState := (false, bitsOf 82 2417851639233657472818454, 81)

theorem next_sm1 : nextS sm1 = some s0 := by decide +kernel
theorem next_s0 : nextS s0 = some s1 := by decide +kernel
theorem next_s1 : nextS s1 = some s2 := by decide +kernel
theorem next_s2 : nextS s2 = some s3 := by decide +kernel

theorem reach_of_next {s s' : MState} (hg : Good s) (h : nextS s = some s') : Good s' ∧ Reach (mc s) (mc s') := by
  obtain ⟨hg', t, -, ht⟩ := nextS_plus s s' hg h
  exact ⟨hg', t, ht⟩

theorem blank_to_s3 : Reach init (mc s3) := by
  have g : Good sm1 := ⟨by decide, by decide⟩
  obtain ⟨g0, r0⟩ := reach_of_next g next_sm1
  obtain ⟨g1, r1⟩ := reach_of_next g0 next_s0
  obtain ⟨g2, r2⟩ := reach_of_next g1 next_s1
  obtain ⟨g3, r3⟩ := reach_of_next g2 next_s2
  exact blank_to_sm1.trans (r0.trans (r1.trans (r2.trans r3)))

/-! ### The rebuild that reads the counter up to its top

From s3 the walk reads all of N's 80 low digits and then the sentinel itself.  The step theorems carry the run up to
the clean configuration with suffix `0001` (cells `1000` next to the gap) and no digit 1 left above it; that tape is
the tick configuration with up-counter 1, and the phase of ticks that follows ends at the V = 0 moment `s4`. -/

/-- The walk until no step applies: the last clean configuration. -/
def Wlast : Nat → List Bool → Bool → List Bool → Nat → Nat → Option Out
  | 0, _, _, _, _, _ => none
  | _ + 1, [], _, _, _, _ => none
  | fuel + 1, b :: S, h, X, lv, vv =>
    match stepW (b :: S) h X lv vv with
    | some o => Wlast fuel o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2
    | none => some (b :: S, h, X, lv, vv)

theorem Wlast_ok : ∀ (fuel : Nat) (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat) (o : Out),
    Wlast fuel S h X lv vv = some o →
    ∀ (v : List Bool), v.length = lv → val v = vv → ∀ (Ltop R0 : Tape),
      ∃ z : List Bool, z.length = o.2.2.2.1 ∧ val z = o.2.2.2.2 ∧
        Reach (ccfg S h X Ltop v R0) (ccfg o.1 o.2.1 o.2.2.1 Ltop z R0)
  | 0, _, _, _, _, _, _, H => by simp [Wlast] at H
  | fuel + 1, [], h, X, lv, vv, o, H => by simp [Wlast] at H
  | fuel + 1, b :: S, h, X, lv, vv, o, H => by
    intro v hl hv Ltop R0
    simp only [Wlast] at H
    split at H
    · rename_i o1 ho
      obtain ⟨z1, hl1, hv1, hR1⟩ := stepW_ok _ _ _ _ _ o1 ho v hl hv Ltop R0
      obtain ⟨z2, hl2, hv2, hR2⟩ := Wlast_ok fuel _ _ _ _ _ o H z1 hl1 hv1 Ltop R0
      exact ⟨z2, hl2, hv2, hR1.trans hR2⟩
    · simp only [Option.some.injEq] at H
      subst H
      exact ⟨v, hl, hv, ⟨0, rfl⟩⟩

/-- The state after the top-reaching rebuild: header `0110101`, n = 287, N = 1 + 2^287 − δ. -/
def s4 : MState := (false, bitsOf 288 248661618204893321077690972086333608119587273855594536335183668357963561277107308855295, 287)

/-- The counter of s3 with four more leading zeros (the same tape). -/
def X3p : List Bool := bitsOf 86 2417851639233657472818454

def lastOut : Out := ([true, false, false, false], false, [false, false, false], 287,
  2 ^ 287 - 151987076811930640801543079322385048320088616187229159378911234)

theorem Wlast_s3 : (match startW false X3p 81 with
    | some o => Wlast 1000 o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2
    | none => none) = some lastOut := by decide +kernel

theorem mc_s3_pad : mc s3 = mcfg false X3p 81 := by
  simp only [mc, s3, mcfg]
  rw [show X3p = bitsOf 82 2417851639233657472818454 ++ rf 4 false by decide, encU_append, encU_zeros_blank]

theorem rebuild_top : Reach (mc s3) (mc s4) := by
  rw [mc_s3_pad]
  cases e : startW false X3p 81 with
  | none => have := Wlast_s3; rw [e] at this; cases this
  | some o =>
    have hW := Wlast_s3
    rw [e] at hW
    obtain ⟨v, hl, hv, hR1⟩ := startW_ok false X3p 81 (by decide) o e
    obtain ⟨z, hzl, hzv, hR2⟩ := Wlast_ok 1000 _ _ _ _ _ lastOut hW v hl hv blank (cons true blank)
    have et : ccfg lastOut.1 lastOut.2.1 lastOut.2.2.1 blank z (cons true blank) =
        tcfg (hdr false) (true :: rf 287 false) z blank (cons true blank) := by
      simp only [lastOut, ccfg, tcfg, encU, dU, encU_zeros_blank, app]
      congr 3
      simp only [cons_false_blank]
    have hu : val (true :: rf 287 false) + val z < 2 ^ (true :: rf 287 false).length := by
      rw [hzv]; simp only [lastOut, val, val_replicate_false, List.length_cons, List.length_replicate]; decide
    obtain ⟨u', t, ht, hul, huv⟩ := phase_to_zero (hdr false) (hdr_or false) _ z blank (cons true blank) hu
    have hu' : u' = s4.2.1 := by
      rw [← bitsOf_val u', hul, huv, hzv]
      simp only [lastOut, val, val_replicate_false, List.length_cons, List.length_replicate]
      decide
    subst hu'
    refine hR1.trans (hR2.trans ?_)
    rw [et]
    refine ⟨t, ?_⟩
    rw [ht, hzl]
    rfl

theorem blank_to_s4 : Reach init (mc s4) := blank_to_s3.trans rebuild_top

theorem good_s4 : Good s4 := ⟨by decide, by simp [s4, length_bitsOf]⟩

/-- **Halting from blank tape, reduced to the closed map.**  If the machine halts from blank tape, the orbit of the
closed map `nextS` from `s4` stops: some walk of the orbit does not stop with a pair to spare below the top of the
counter.  Equivalently: if every walk of that orbit stops below the top, the machine never halts. -/
theorem halts_only_if_orbit_stops (hH : HaltsFromBlank) : ∃ k, orb s4 k = none :=
  Classical.byContradiction fun hn =>
    not_halts_of_orbit init s4 blank_to_s4 good_s4 (fun k e => hn ⟨k, e⟩) hH

end H49767
