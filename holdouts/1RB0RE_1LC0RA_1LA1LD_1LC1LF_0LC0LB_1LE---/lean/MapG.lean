import Twins
import LocalRules
import ModelRun

/-!
# A phase map for every tail, and the halts-iff (8 December 2026; unconditional 9 December 2026)

`phi` of `Map.lean` is undefined on one shape: two ones left over and a block `0 1 1` followed by a block of 0, 1 or
2 ones.  That shape is not one rule: there the machine runs nested sub-phases inside the tail (rounds against the
ones it has just written, gaps running left through the tokens), and the outcome depends on the whole tail.  So no
finite list of block rules closes it.  What does hold for every tail is that the end of the phase stays near the
tail: the head crosses the wall once to the right (`sweepB`), works on the tail and at most four wall pairs, and
leaves to the left in state C, after which one pass turns the wall into ones (`unwallC`).  `localEnd` computes that
middle part on blocks with the model run of `ModelRun.lean` (the event `(B, 2, 2, T)` and three wall events), so
it is one rule for every tail, every k and every tape beyond.  (Until 9 December `localEnd` ran it cell by cell
with `TM.MR.lrun`, with a fixed fuel and window, and could fail.)

* `phiG`: `phi` where it is defined, the local run elsewhere: the next phase start (`phiG_ps`), a halt
  (`phiG_halt`), or `fail`.
* `localEnd_ne_fail`, `orbG_ne_fail`: the local run never fails (`ev_total`), so from a phase start with at least
  five ones the orbit never fails (`Good`: every phase start it reaches has at least five ones).
* `halts_iff`: **the machine halts if and only if the orbit of `phiG` from PS(9, []) reaches `halt`**, with no
  condition.  `halts_iff_from` is the same from any configuration that reaches a phase start, given that its orbit
  never fails.
* `halts17454_iff_orbit`, `halts58362_iff_orbit`, `halts104936_iff_orbit`: the same for the three holdouts with
  this table (`Twins.lean`).

Kernel only (no `native_decide`); `phiG` is never evaluated here, only reasoned about.
-/

namespace H103424

open TM

/-- The outcome of a phase: the next phase start, a halt, or not decided. -/
inductive Out where
  | ps (M : Nat) (T : List Nat)
  | halt
  | fail
  deriving DecidableEq, Repr

/-! ## Tails -/

/-- Drop empty blocks at the end (blank tape either way). -/
def trim : List Nat → List Nat
  | [] => []
  | u :: L => if u = 0 ∧ trim L = [] then [] else u :: trim L

theorem enc_trim : ∀ L : List Nat, enc (trim L) = enc L
  | [] => rfl
  | u :: L => by
    have ih := enc_trim L
    unfold trim
    split
    · rename_i h
      obtain ⟨rfl, h2⟩ := h
      rw [h2] at ih
      show blank = cons false (enc L)
      rw [← ih]
      exact cons_false_blank.symm
    · show cons false (rep u [true] (enc (trim L))) = cons false (rep u [true] (enc L))
      rw [ih]

/-! ## The local run -/

/-- The four wall pairs next to the tail, nearest cell first. -/
def W8 : List Bool := [true, false, true, false, true, false, true, false]

/-- What an outcome says about a configuration. -/
def OutOK (c : Config) : Out → Prop
  | .ps M T => Reach c (PS M (enc T))
  | .halt => Halts trans c
  | .fail => True

theorem halts_of_steps {s : Nat} {c c' : Config} (h : steps s c = some c') (h' : Halts trans c') : Halts trans c := by
  obtain ⟨m, d, h1, h2⟩ := h'
  exact ⟨s + m, d, steps_seq trans h h1, h2⟩

theorem OutOK.of_reach {c c' : Config} {o : Out} (h : Reach c c') (h' : OutOK c' o) : OutOK c o := by
  obtain ⟨s, hs⟩ := h
  cases o with
  | ps M T => exact reach_trans ⟨s, hs⟩ h'
  | halt => exact halts_of_steps hs h'
  | fail => trivial

/-- The swept wall, cut into the four pairs of the window and the rest. -/
theorem swept (j : Nat) :
    cons true (cons false (cons true (rep (j + 3) [false, true] (cons false (cons true (cons true blank)))))) =
      app W8 (rep (j + 1) [true, false] (app [true, true] blank)) := by
  have r := rep_rotate (j + 3) [true] [false, true] [true, false] rfl (cons false (cons true (cons true blank)))
  have e1 : app W8 (rep (j + 1) [true, false] (app [true, true] blank)) =
      rep (j + 5) [true, false] (app [true, true] blank) := by
    rw [show j + 5 = 4 + (j + 1) by omega, rep_add 4 (j + 1)]; rfl
  calc cons true (cons false (cons true (rep (j + 3) [false, true] (cons false (cons true (cons true blank))))))
      = cons true (cons false (app [true] (rep (j + 3) [false, true] (cons false (cons true (cons true blank)))))) := rfl
    _ = cons true (cons false (rep (j + 3) [true, false] (app [true] (cons false (cons true (cons true blank)))))) := by
      rw [r]
    _ = cons true (cons false (rep (j + 3) [true, false] (app [true, false] (app [true, true] blank)))) := rfl
    _ = cons true (cons false (rep (j + 4) [true, false] (app [true, true] blank))) := by rw [rep_app_comm]
    _ = rep (j + 5) [true, false] (app [true, true] blank) := rfl
    _ = _ := e1.symm

/-- Four ones and j pairs of ones after the separator: a phase start with 2j + 4 ones. -/
theorem ps_four (j : Nat) (X : Tape) :
    (⟨blank, cons false (cons true (cons true (cons true (cons true (rep j [true, true] X))))), .F⟩ : Config) =
      PS (2 * j + 4) X := by
  have h := pairs_rep j 0 X
  simp only [rep_zero, Nat.add_zero] at h
  rw [h]
  rfl

/-! ## The local run -/

/-- The end of a phase with two ones left over, on the wall of k pairs: the event `(B, 2, 2, T)` and three events
on wall tokens, computed on blocks. -/
def localEnd (k : Nat) (T : List Nat) : Out :=
  if k < 3 then .fail else
  match wall1 (wall1 (wall1 (ev (FUELM T) .B 2 2 T))) with
  | some (.ex .C (l + 1) Y) => .ps (2 * (k - 3) + 4 + l) (trim Y)
  | some .halt => .halt
  | _ => .fail

theorem localEnd_ok (k : Nat) (T : List Nat) :
    OutOK (DW k (cons true (cons true (enc T)))) (localEnd k T) := by
  unfold localEnd
  split
  · trivial
  · rename_i hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hsw := sweepB (j + 3) (cons true (cons true (enc T)))
    rw [swept] at hsw
    split
    · rename_i l Y h
      have hw := wall_ok _ h (cons false (rep j [true, false] (cons true (cons true blank))))
      have hu := unwallC j (rep l [true] (enc Y))
      rw [ps_four] at hu
      have e : PS (2 * j + 4) (rep l [true] (enc Y)) = PS (2 * (j + 3 - 3) + 4 + l) (enc (trim Y)) := by
        rw [enc_trim, show j + 3 - 3 = j by omega]
        show (⟨blank, cons false (rep (2 * j + 4) [true] (rep l [true] (enc Y))), .F⟩ : Config) =
          ⟨blank, cons false (rep (2 * j + 4 + l) [true] (enc Y)), .F⟩
        rw [ones_rep]
      rw [e] at hu
      exact reach_trans ⟨_, hsw⟩ (reach_trans hw ⟨_, hu⟩)
    · rename_i h
      exact halts_of_steps hsw (wall_ok _ h (cons false (rep j [true, false] (cons true (cons true blank)))))
    · trivial

/-- **The local run on blocks never fails.** -/
theorem localEnd_ne_fail (k : Nat) (T : List Nat) (hk : 3 ≤ k) : localEnd k T ≠ .fail := by
  obtain ⟨r, hr, o⟩ := (ev_total (FUELM T)).2.1 T (Nat.le_refl _)
  unfold localEnd
  have hk' : ¬ k < 3 := by omega
  simp only [hk', ↓reduceIte]
  rw [hr]
  rcases wall3 _ _ o with e | ⟨l, Y, e⟩ <;> rw [e] <;> nofun

/-! ## The total map -/

/-- Two ones left over: `phi`'s rules where they apply, else the local run. -/
def end2G (k : Nat) (T : List Nat) : Out :=
  match end2 k T with
  | some (M', T') => .ps M' T'
  | none => localEnd k T

/-- `dEnd` with `end2G` for two ones left over. -/
def dEndG : Nat → Nat → List Nat → Out
  | k, 0, [] => .ps (2 * k + 7) []
  | k, 0, u :: R => .ps (2 * k + 7 + u) R
  | k, 1, [] => .ps (2 * k + 9) []
  | k, 1, u :: R => dEndG (k + 1 + 4 * (u / 3)) (u % 3) R
  | k, 2, T => end2G k T
  | _, _, _ => .fail

theorem end2G_ok (k : Nat) (T : List Nat) : OutOK (DW k (cons true (cons true (enc T)))) (end2G k T) := by
  unfold end2G
  split
  · rename_i M' T' h
    exact end2_sound k T M' T' h
  · exact localEnd_ok k T

theorem dEndG_ok : ∀ (T : List Nat) (k m : Nat), OutOK (DW k (rep m [true] (enc T))) (dEndG k m T)
  | [], k, 0 => by show Reach _ _; exact dEnd_sound [] k 0 _ _ rfl
  | u :: R, k, 0 => by show Reach _ _; exact dEnd_sound (u :: R) k 0 _ _ rfl
  | [], k, 1 => by show Reach _ _; exact dEnd_sound [] k 1 _ _ rfl
  | u :: R, k, 1 => by
    have ih := dEndG_ok R (k + 1 + 4 * (u / 3)) (u % 3)
    show OutOK (DW k (cons true (cons false (rep u [true] (enc R))))) _
    rw [d_merge]
    obtain ⟨s, hs⟩ := rounds (u / 3) (k + 1) (u % 3) (enc R)
    rw [show 3 * (u / 3) + u % 3 = u by omega] at hs
    exact OutOK.of_reach ⟨s, hs⟩ ih
  | T, k, 2 => by cases T <;> exact end2G_ok k _
  | T, k, m + 3 => by cases T <;> trivial

/-- Drop empty blocks at the end of the tail of a phase start. -/
def trimOut : Out → Out
  | .ps M T => .ps M (trim T)
  | o => o

/-- **The phase map for every tail**, tails written without empty blocks at the end. -/
def phiG (s : Nat × List Nat) : Out :=
  if s.1 < 5 then .fail else trimOut (dEndG (5 + 4 * ((s.1 - 5) / 3)) ((s.1 - 5) % 3) s.2)

theorem phiG_ps (M : Nat) (T : List Nat) (M' : Nat) (T' : List Nat) (h : phiG (M, T) = .ps M' T') :
    Plus trans (PS M (enc T)) (PS M' (enc T')) := by
  unfold phiG at h
  simp only at h
  split at h
  · cases h
  · have hp := ps_plus ((M - 5) / 3) ((M - 5) % 3) (enc T)
    rw [show 3 * ((M - 5) / 3) + 5 + (M - 5) % 3 = M by omega] at hp
    have hok := dEndG_ok T (5 + 4 * ((M - 5) / 3)) ((M - 5) % 3)
    generalize dEndG (5 + 4 * ((M - 5) / 3)) ((M - 5) % 3) T = d at h hok
    cases d with
    | ps M₁ T₁ =>
      simp only [trimOut, Out.ps.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨s, hs⟩ := hok
      rw [← enc_trim T₁] at hs
      exact hp.trans_star ⟨s, hs⟩
    | halt => cases h
    | fail => cases h

theorem phiG_halt (M : Nat) (T : List Nat) (h : phiG (M, T) = .halt) : Halts trans (PS M (enc T)) := by
  unfold phiG at h
  simp only at h
  split at h
  · cases h
  · have hp := ps_plus ((M - 5) / 3) ((M - 5) % 3) (enc T)
    rw [show 3 * ((M - 5) / 3) + 5 + (M - 5) % 3 = M by omega] at hp
    have hok := dEndG_ok T (5 + 4 * ((M - 5) / 3)) ((M - 5) % 3)
    generalize dEndG (5 + 4 * ((M - 5) / 3)) ((M - 5) % 3) T = d at h hok
    cases d with
    | ps M₁ T₁ => cases h
    | halt =>
      obtain ⟨n, hn⟩ := hp
      exact halts_of_steps hn hok
    | fail => cases h

/-! ## The orbit never fails -/

theorem end2r_ge (k j : Nat) (r : List Nat) (M' : Nat) (T' : List Nat) (h : end2r k j r = some (M', T')) :
    2 * k + 1 ≤ M' := by
  unfold end2r at h
  split at h
  all_goals first
    | (unfold endOnes at h; split at h <;> (try split at h) <;> simp only [Option.some.injEq, Prod.mk.injEq,
        reduceCtorEq] at h <;> omega)
    | (unfold endTwo at h; split at h <;> (try split at h) <;> simp only [Option.some.injEq, Prod.mk.injEq,
        reduceCtorEq] at h <;> omega)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
    | (split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h; omega)

/-- A halt, or a phase start with at least five ones. -/
def Good : Out → Prop
  | .ps M _ => 5 ≤ M
  | .halt => True
  | .fail => False

theorem localEnd_good (k : Nat) (T : List Nat) (hk : 5 ≤ k) : Good (localEnd k T) := by
  obtain ⟨r, hr, o⟩ := (ev_total (FUELM T)).2.1 T (Nat.le_refl _)
  unfold localEnd
  have hk' : ¬ k < 3 := by omega
  simp only [hk', ↓reduceIte]
  rw [hr]
  rcases wall3 _ _ o with e | ⟨l, Y, e⟩ <;> rw [e]
  · trivial
  · show 5 ≤ 2 * (k - 3) + 4 + l; omega

theorem end2G_good (k : Nat) (T : List Nat) (hk : 5 ≤ k) : Good (end2G k T) := by
  unfold end2G
  split
  · rename_i M' T' h
    have := end2r_ge _ _ _ _ _ h
    show 5 ≤ M'; omega
  · exact localEnd_good k T hk

theorem dEndG_good : ∀ (T : List Nat) (k m : Nat), 5 ≤ k → m < 3 → Good (dEndG k m T)
  | [], k, 0, hk, _ => by show 5 ≤ 2 * k + 7; omega
  | u :: R, k, 0, hk, _ => by show 5 ≤ 2 * k + 7 + u; omega
  | [], k, 1, hk, _ => by show 5 ≤ 2 * k + 9; omega
  | u :: R, k, 1, hk, _ => dEndG_good R (k + 1 + 4 * (u / 3)) (u % 3) (by omega) (Nat.mod_lt _ (by omega))
  | T, k, 2, hk, _ => by cases T <;> exact end2G_good k _ hk
  | _, _, m + 3, _, hm => absurd hm (by omega)

theorem phiG_good (M : Nat) (T : List Nat) (hM : 5 ≤ M) : Good (phiG (M, T)) := by
  unfold phiG
  have hM' : ¬ M < 5 := by omega
  simp only [hM', ↓reduceIte]
  have h := dEndG_good T (5 + 4 * ((M - 5) / 3)) ((M - 5) % 3) (by omega) (Nat.mod_lt _ (by omega))
  generalize dEndG (5 + 4 * ((M - 5) / 3)) ((M - 5) % 3) T = d at h
  cases d <;> exact h

/-! ## The orbit and the halts-iff -/

/-- The orbit of `phiG` from a phase start; `halt` and `fail` are kept. -/
def orbG (s₀ : Nat × List Nat) : Nat → Out
  | 0 => .ps s₀.1 s₀.2
  | n + 1 =>
    match orbG s₀ n with
    | .ps M T => phiG (M, T)
    | o => o

theorem orbG_spec {c₀ : Config} {t M₀ : Nat} {T₀ : List Nat} (h₀ : steps t c₀ = some (PS M₀ (enc T₀))) :
    ∀ n, (∀ M T, orbG (M₀, T₀) n = .ps M T → ∃ t', n ≤ t' ∧ steps t' c₀ = some (PS M (enc T))) ∧
      (orbG (M₀, T₀) n = .halt → Halts trans c₀)
  | 0 => ⟨fun M T h => by cases h; exact ⟨t, Nat.zero_le _, h₀⟩, fun h => by cases h⟩
  | n + 1 => by
    obtain ⟨ihp, ihh⟩ := orbG_spec h₀ n
    cases e : orbG (M₀, T₀) n with
    | ps M T =>
      have e' : orbG (M₀, T₀) (n + 1) = phiG (M, T) := by simp [orbG, e]
      rw [e']
      obtain ⟨t', ht', hc⟩ := ihp M T e
      refine ⟨fun M' T' h => ?_, fun h => ?_⟩
      · obtain ⟨u, hu⟩ := phiG_ps M T M' T' h
        exact ⟨t' + (u + 1), by omega, steps_seq trans hc hu⟩
      · exact halts_of_steps hc (phiG_halt M T h)
    | halt =>
      have e' : orbG (M₀, T₀) (n + 1) = .halt := by simp [orbG, e]
      rw [e']
      exact ⟨fun _ _ h => (by cases h), fun _ => ihh e⟩
    | fail =>
      have e' : orbG (M₀, T₀) (n + 1) = .fail := by simp [orbG, e]
      rw [e']
      exact ⟨fun _ _ h => (by cases h), fun h => (by cases h)⟩

theorem orbG_good (M₀ : Nat) (T₀ : List Nat) (h : 5 ≤ M₀) : ∀ n, Good (orbG (M₀, T₀) n)
  | 0 => h
  | n + 1 => by
    have ih := orbG_good M₀ T₀ h n
    cases e : orbG (M₀, T₀) n with
    | ps M T =>
      have e' : orbG (M₀, T₀) (n + 1) = phiG (M, T) := by simp [orbG, e]
      rw [e]  at ih
      rw [e']
      exact phiG_good M T ih
    | halt =>
      have e' : orbG (M₀, T₀) (n + 1) = .halt := by simp [orbG, e]
      rw [e']; trivial
    | fail => rw [e] at ih; exact ih.elim

/-- **The orbit of `phiG` from a phase start with at least five ones never fails.** -/
theorem orbG_ne_fail (M₀ : Nat) (T₀ : List Nat) (h : 5 ≤ M₀) (n : Nat) : orbG (M₀, T₀) n ≠ .fail := by
  intro e
  have := orbG_good M₀ T₀ h n
  rw [e] at this
  exact this

/-- **The halts-iff** from any configuration that reaches a phase start: if the orbit of `phiG` never fails, the
machine halts exactly when the orbit reaches `halt`. -/
theorem halts_iff_from {c₀ : Config} {t M₀ : Nat} {T₀ : List Nat} (h₀ : steps t c₀ = some (PS M₀ (enc T₀)))
    (hf : ∀ n, orbG (M₀, T₀) n ≠ .fail) : Halts trans c₀ ↔ ∃ n, orbG (M₀, T₀) n = .halt := by
  constructor
  · intro hh
    refine Classical.byContradiction fun hno => ?_
    have hps : ∀ n, ∃ M T, orbG (M₀, T₀) n = .ps M T := by
      intro n
      cases e : orbG (M₀, T₀) n with
      | ps M T => exact ⟨M, T, rfl⟩
      | halt => exact absurd ⟨n, e⟩ hno
      | fail => exact absurd e (hf n)
    apply not_halts_of_forall trans _ hh
    apply forall_of_unbounded trans (fun t => ∃ c, steps t c₀ = some c)
    · intro N
      obtain ⟨M, T, e⟩ := hps N
      obtain ⟨t', ht, hc⟩ := (orbG_spec h₀ N).1 M T e
      exact ⟨t', ht, _, hc⟩
    · intro t ht
      exact ht
  · rintro ⟨n, hn⟩
    exact (orbG_spec h₀ n).2 hn

/-- **1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE--- halts if and only if the orbit of `phiG` from PS(9, []) reaches
`halt`.** -/
theorem halts_iff : HaltsFromBlank ↔ ∃ n, orbG (9, []) n = .halt :=
  halts_iff_from blank9 (orbG_ne_fail 9 [] (by decide))

/-- 1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA: the same from PS(11, [6]). -/
theorem halts17454_iff_orbit :
    Halts H17454.trans (blankCfg .A) ↔ ∃ n, orbG (11, [6]) n = .halt := by
  rw [halts17454_iff]
  exact halts_iff_from blankF (orbG_ne_fail _ _ (by decide))

/-- 1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---: the same from PS(15, []). -/
theorem halts58362_iff_orbit :
    Halts H58362.trans (blankCfg .A) ↔ ∃ n, orbG (15, []) n = .halt := by
  rw [halts58362_iff]
  exact halts_iff_from blankC (orbG_ne_fail _ _ (by decide))

/-- 1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---: the same from PS(5, []). -/
theorem halts104936_iff_orbit :
    Halts H104936.trans (blankCfg .A) ↔ ∃ n, orbG (5, []) n = .halt := by
  rw [halts104936_iff]
  exact halts_iff_from blankB (orbG_ne_fail _ _ (by decide))

end H103424
