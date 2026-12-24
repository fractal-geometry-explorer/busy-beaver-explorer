import RebuildComplete

/-!
# Halting from blank tape, reduced to the orbit of the macro map

`rebuild_complete` (`RebuildComplete.lean`) proves one rebuild at a time: from the V = 0 moment of a macro state
(a, b, N, n) with |N| ≤ n + 1, wherever `mac` is defined, the machine reaches the next V = 0 moment.  This file
strings those rebuilds into one statement about the run from blank tape (the same construction as `Orbit.lean` of
`1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB`).

* `nextS` is `mac` as a map on macro states, the new up-counter written with n' + 1 digits; `none` where `mac` is.
* `nextS_plus`: from every state with |N| ≤ n + 1 where `nextS` gives a next state, the machine reaches its V = 0
  moment in one step or more (n grows), and the bound holds again; so an orbit that never stops means no halt.
* `blank_to_s0`: the run from blank tape reaches the V = 0 moment s0 (header `01101011101`, n = 24,
  N = 16747404): two stretches evaluated by the kernel (4,447 and 2,063 steps), two runs of ticks and one `mac`
  rebuild.
* `halts_only_if_orbit_stops`: **the machine halts from blank tape only if the orbit of `nextS` from s0 stops.**
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace H14216
open TM

local notation "rf" => List.replicate

/-! ## Bit lists of a given value -/

def bitsOf : Nat → Nat → List Bool
  | 0, _ => []
  | L + 1, n => (n % 2 == 1) :: bitsOf L (n / 2)

theorem length_bitsOf : ∀ L n, (bitsOf L n).length = L
  | 0, _ => rfl
  | L + 1, n => by simp [bitsOf, length_bitsOf L]

theorem bitsOf_val : ∀ u : List Bool, bitsOf u.length (val u) = u
  | [] => rfl
  | b :: u => by
    simp only [List.length_cons, bitsOf, val]
    have h1 : ((if b then 1 else 0) + 2 * val u) / 2 = val u := by cases b <;> simp <;> omega
    rw [h1, bitsOf_val u]
    cases b <;> simp <;> omega

/-! ## The map -/

/-- A macro state (a, b, N, n): header `0110101 a 1 b 1`, up-counter N, n digits of V. -/
abbrev MState := Bool × Bool × List Bool × Nat

def mc (s : MState) : Config := mcfg s.1 s.2.1 s.2.2.1 s.2.2.2

/-- The flags of a header. -/
def abOf (H : List Bool) : Option (Bool × Bool) :=
  if H = hdr0 then some (false, false) else if H = hdr1 then some (false, true)
  else if H = hdr2 then some (true, false) else if H = hdr3 then some (true, true) else none

theorem abOf_spec {H : List Bool} {a b : Bool} (h : abOf H = some (a, b)) : H = hdrAB a b := by
  unfold abOf at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; assumption
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; assumption
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; assumption
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; assumption
  cases h

def nextS (s : MState) : Option MState :=
  match mac s.1 s.2.1 s.2.2.2 s.2.2.1 with
  | some (H', n', X, M) =>
    match abOf H' with
    | some (a', b') => some (a', b', bitsOf (n' + 1) (X - M), n')
    | none => none
  | none => none

def Good (s : MState) : Prop := s.2.2.1.length ≤ s.2.2.2 + 1

def orb (s₀ : MState) : Nat → Option MState
  | 0 => some s₀
  | k + 1 => (orb s₀ k).bind nextS

/-! ## n grows at every rebuild -/

theorem rd_P_pos : ∀ (n : Nat) (f : Bool) (A T : List Bool) (r : RdRes), rd n f A T = some r → 1 ≤ r.P := by
  intro n
  induction n with
  | zero => intro f A T r h; simp [rd] at h
  | succ n ih =>
    intro f A T r hr
    simp only [rd] at hr
    split at hr
    · split at hr
      · rename_i x T1
        cases hp : pj T1 with
        | none => simp [hp] at hr
        | some p =>
          simp only [hp, Option.map_some, Option.some.injEq] at hr
          subst hr; simp [RdRes.fin]
      · simp at hr
    · split at hr
      · rename_i T2
        cases h2 : rd n true [] T2 with
        | none => simp [h2] at hr
        | some r' =>
          simp only [h2, Option.map_some, Option.some.injEq] at hr
          subst hr; simp [RdRes.after]; omega
      · rename_i T1
        split at hr
        · rename_i z T2 hp
          split at hr
          · cases f
            all_goals
              cases h2 : rd n true (true :: rf z false) T2 with
              | none => simp [h2] at hr
              | some r' =>
                simp only [h2, Option.map_some, Option.some.injEq, Bool.false_eq_true, ite_false, ite_true] at hr
                subst hr; simp [RdRes.after] <;> omega
          · cases h2 : rd n true (true :: rf z false) T2 with
            | none => simp [h2] at hr
            | some r' =>
              simp only [h2, Option.map_some, Option.some.injEq] at hr
              subst hr; simp [RdRes.after]; omega
        · simp at hr
      · rename_i y T1
        cases hp : pj T1 with
        | none => simp [hp] at hr
        | some p =>
          simp only [hp, Option.map_some, Option.some.injEq] at hr
          subst hr; simp [RdRes.fin]
      · simp at hr

theorem eatRes_lt {n : Nat} {r : RdRes} {o : List Bool × Nat × Nat × Nat} (h : eatRes n r = some o) (hP : 1 ≤ r.P) :
    n < o.2.1 := by
  unfold eatRes at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp; omega
  · cases h

theorem mac_lt (a b : Bool) (n : Nat) (N : List Bool) (H' : List Bool) (n' X M : Nat)
    (h : mac a b n N = some (H', n', X, M)) : n < n' := by
  cases a <;> cases b
  · cases h0 : p0 N with
    | none => simp [mac, h0] at h
    | some p => simp only [mac, h0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; omega
  · cases h0 : pj N with
    | none => simp [mac, h0] at h
    | some p => simp only [mac, h0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; omega
  · cases h0 : p0 N with
    | none => simp [mac, h0] at h
    | some p =>
      simp only [mac, h0, Option.bind_some] at h
      cases h1 : rd (N.length + 1) false (rf (p.1 + 1) false) p.2 with
      | none => simp [h1] at h
      | some r =>
        simp only [h1, Option.bind_some] at h
        exact eatRes_lt h (rd_P_pos _ _ _ _ _ h1)
  · cases h1 : rd (N.length + 1) false [] N with
    | none => simp [mac, h1] at h
    | some r =>
      simp only [mac, h1, Option.bind_some] at h
      exact eatRes_lt h (rd_P_pos _ _ _ _ _ h1)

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

theorem hdrAB_length (a b : Bool) : (hdrAB a b).length = 11 := by cases a <;> cases b <;> rfl

theorem mcfg_ne {a b a' b' : Bool} {X X' : List Bool} {n n' : Nat} (hlt : n < n') :
    mcfg a b X n ≠ mcfg a' b' X' n' := by
  intro e
  have e2 := congrArg (fun c : Config => c.r (11 + (2 * n + 1))) e
  simp only [mcfg, tcfg] at e2
  rw [← hdrAB_length a b] at e2
  rw [app_get, encV_zeros_get] at e2
  rw [hdrAB_length a b, ← hdrAB_length a' b', app_get, encV_zeros_in n' _ n hlt] at e2
  exact absurd e2 (by decide)

/-! ## One rebuild, one step or more -/

theorem reach_plus {c c' : Config} (h : Reach c c') (hne : c ≠ c') : ∃ t, 1 ≤ t ∧ steps t c = some c' := by
  obtain ⟨t, ht⟩ := h
  cases t with
  | zero => simp [steps, TM.steps] at ht; exact absurd ht hne
  | succ t => exact ⟨t + 1, by omega, ht⟩

theorem nextS_plus (s s' : MState) (hg : Good s) (hs : nextS s = some s') :
    Good s' ∧ ∃ t, 1 ≤ t ∧ steps t (mc s) = some (mc s') := by
  obtain ⟨a, b, N, n⟩ := s
  change N.length ≤ n + 1 at hg
  simp only [nextS] at hs
  split at hs
  · rename_i H' n' X M hm
    split at hs
    · rename_i a' b' hab
      simp only [Option.some.injEq] at hs
      subst hs
      obtain ⟨u, hR, hul, huv⟩ := rebuild_complete a b n N H' n' X M hm hg
      have hu : u = bitsOf (n' + 1) (X - M) := by rw [← bitsOf_val u, hul]; congr 1; omega
      subst hu
      have hH := abOf_spec hab
      subst hH
      refine ⟨show (bitsOf _ _).length ≤ _ by simp [length_bitsOf], ?_⟩
      exact reach_plus hR (mcfg_ne (mac_lt a b n N _ n' X M hm))
    · cases hs
  · cases hs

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

/-- **No halt while the orbit goes on.** -/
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

/-! ## From blank tape to s0

The run from blank tape reaches the V = 0 moments (n, N, flags) = (6, 16, `tf`), (10, 1001, `ff`), (11, 3049, `tf`),
(24, 16747404, `tf`), ...  `mac` does not cover the rebuilds from the first and the third (their walks read past the
top of the counter, which is followed by blank tape), so those two rebuilds are evaluated by the kernel up to their
tick configuration, and the ticks are then run down by `phase_to_zero`.  The rebuild from the second is `mac`. -/

theorem val_bitsOf : ∀ L n, n < 2 ^ L → val (bitsOf L n) = n
  | 0, n, h => by simp at h; simp [bitsOf, val, h]
  | L + 1, n, h => by
    have h2 : n / 2 < 2 ^ L := by rw [Nat.pow_succ] at h; omega
    simp only [bitsOf, val, val_bitsOf L (n / 2) h2]
    by_cases hn : n % 2 = 1 <;> simp [hn] <;> omega

theorem encU_eq_app : ∀ (X : List Bool) (L : Tape), encU X L = app (X.flatMap dU) L
  | [], _ => rfl
  | b :: X, L => by simp only [encU, List.flatMap_cons, encU_eq_app X L, app_app]

theorem encV_eq_app : ∀ (v : List Bool) (R : Tape), encV v R = app (v.flatMap dV) R
  | [], _ => rfl
  | b :: v, R => by simp only [encV, List.flatMap_cons, encV_eq_app v R, app_app]

theorem app_zeros_blank : ∀ k : Nat, app (rf k false) blank = blank
  | 0 => rfl
  | k + 1 => by rw [List.replicate_succ, app_cons, app_zeros_blank k, cons_false_blank]

theorem app_pad (y : List Bool) (k : Nat) : app (y ++ rf k false) blank = app y blank := by
  rw [← app_app, app_zeros_blank]

/-- A list configuration that is a tick configuration. -/
theorem tcfg_of_lists (H u v l r : List Bool) (a : Nat) (hl : false :: u.flatMap dU = l ++ rf a false)
    (hr : H ++ (v.flatMap dV ++ [true]) = r) :
    (⟨l, r, .D⟩ : FCfg St).toCfg = tcfg H u v blank (cons true blank) := by
  have e1 : app l blank = cons false (encU u blank) := by
    rw [encU_eq_app, ← app_pad l a, ← hl]; rfl
  have e2 : app r blank = app H (encV v (cons true blank)) := by
    rw [encV_eq_app, ← hr, ← app_app, ← app_app]; rfl
  show (⟨app l blank, app r blank, .D⟩ : Config) = ⟨cons false (encU u blank), app H (encV v (cons true blank)), .D⟩
  rw [e1, e2]

theorem fcfg_reach {c : FCfg St} {n : Nat} {c' : FCfg St} (h : fsteps n c = some c') :
    steps n c.toCfg = some c'.toCfg := by
  show TM.steps trans n c.toCfg = _
  rw [FCfg.steps_eq, show TM.fsteps trans n c = _ from h]; rfl

def la : List Bool := [false, false, false, false, false, false, false, false, false, false, false, false, true]
def ra : List Bool := hdr0 ++ ((bitsOf 10 993).flatMap dV ++ [true])

/-- 4,447 steps from blank tape, evaluated by the kernel: a tick configuration, up-counter 8, V = 993. -/
theorem fsteps_a : fsteps 4447 (FCfg.blank .A) = some ⟨la, ra, .D⟩ := by decide +kernel

def lb : List Bool := false :: (bitsOf 12 3049).flatMap dU
def rb : List Bool := hdr2 ++ ((rf 11 false).flatMap dV ++ [true])
def lc : List Bool := [false, false, false, false, false, false, false, false, false, false, false, false, false, false,
  false, true]
def rc : List Bool := hdr2 ++ ((bitsOf 24 16747388).flatMap dV ++ [true])

/-- 2,063 steps from the V = 0 moment (11, 3049, `tf`), evaluated by the kernel: a tick configuration, up-counter 16,
V = 16747388. -/
theorem fsteps_b : fsteps 2063 ⟨lb, rb, .D⟩ = some ⟨lc, rc, .D⟩ := by decide +kernel

def t0 : MState := (false, false, bitsOf 11 1001, 10)
def t1 : MState := (true, false, bitsOf 12 3049, 11)
def s0 : MState := (true, false, bitsOf 25 16747404, 24)

theorem blank_to_t0 : Reach init (mc t0) := by
  have h1 : steps 4447 init = some (tcfg hdr0 (bitsOf 11 8) (bitsOf 10 993) blank (cons true blank)) := by
    rw [show init = (FCfg.blank St.A).toCfg from rfl, fcfg_reach fsteps_a,
      tcfg_of_lists hdr0 (bitsOf 11 8) (bitsOf 10 993) la ra 21 (by decide) rfl]
  have hu : val (bitsOf 11 8) + val (bitsOf 10 993) < 2 ^ (bitsOf 11 8).length := by
    rw [val_bitsOf 11 8 (by decide), val_bitsOf 10 993 (by decide), length_bitsOf]; decide
  obtain ⟨u, t, ht, hl, hv⟩ := phase_to_zero hdr0 (Or.inl rfl) _ _ blank (cons true blank) hu
  have e : u = bitsOf 11 1001 := by
    rw [← bitsOf_val u, hl, hv, val_bitsOf 11 8 (by decide), val_bitsOf 10 993 (by decide), length_bitsOf]
  subst e
  rw [length_bitsOf] at ht
  exact ⟨4447 + t, steps_seq trans h1 ht⟩

theorem next_t0 : nextS t0 = some t1 := by decide +kernel

theorem t1_to_s0 : Reach (mc t1) (mc s0) := by
  have h2 : steps 2063 (mc t1) = some (tcfg hdr2 (bitsOf 25 16) (bitsOf 24 16747388) blank (cons true blank)) := by
    show steps 2063 (tcfg hdr2 (bitsOf 12 3049) (rf 11 false) blank (cons true blank)) = _
    rw [← tcfg_of_lists hdr2 (bitsOf 12 3049) (rf 11 false) lb rb 0 (by simp [lb]) rfl, fcfg_reach fsteps_b,
      tcfg_of_lists hdr2 (bitsOf 25 16) (bitsOf 24 16747388) lc rc 60 (by decide) rfl]
  have hu : val (bitsOf 25 16) + val (bitsOf 24 16747388) < 2 ^ (bitsOf 25 16).length := by
    rw [val_bitsOf 25 16 (by decide), val_bitsOf 24 16747388 (by decide), length_bitsOf]; decide
  obtain ⟨u, t, ht, hl, hv⟩ := phase_to_zero hdr2 (Or.inr (Or.inr (Or.inl rfl))) _ _ blank (cons true blank) hu
  have e : u = bitsOf 25 16747404 := by
    rw [← bitsOf_val u, hl, hv, val_bitsOf 25 16 (by decide), val_bitsOf 24 16747388 (by decide), length_bitsOf]
  subst e
  rw [length_bitsOf] at ht
  exact ⟨2063 + t, steps_seq trans h2 ht⟩

theorem blank_to_s0 : Reach init (mc s0) := by
  obtain ⟨a, ha⟩ := blank_to_t0
  obtain ⟨-, b, -, hb⟩ := nextS_plus t0 t1 (show 11 ≤ 10 + 1 by omega) next_t0
  obtain ⟨c, hc⟩ := t1_to_s0
  exact ⟨a + b + c, steps_seq trans (steps_seq trans ha hb) hc⟩

theorem good_s0 : Good s0 := by show (bitsOf 25 16747404).length ≤ 24 + 1; rw [length_bitsOf]; omega

/-- **Halting from blank tape, reduced to the macro map.**  If the machine halts from blank tape, the orbit of
`nextS` from s0 stops: some rebuild of the orbit is one `mac` does not cover (a copy of an all-ones counter, or a
walk that reaches the top of the counter). -/
theorem halts_only_if_orbit_stops (hH : HaltsFromBlank) : ∃ k, orb s0 k = none :=
  Classical.byContradiction fun hn =>
    not_halts_of_orbit init s0 blank_to_s0 good_s0 (fun k e => hn ⟨k, e⟩) hH

end H14216
