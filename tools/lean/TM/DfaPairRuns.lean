import TM.DfaPairExit

/-!
# No long run of 1s before an exit

`TM/DfaPairExit.lean` uses a closed set with exits to say where a halt comes from.  Here the same certificate says what the tape looks
like on the way: until the run passes through an exit, every configuration is in the set (`runX_inv`).  With a table `o` of lower
bounds for the 1s next to the head (`Dfa.onesOk`) and the test `shortRuns`, no `N` 1s stand in a row on such a tape (`no_long_run`).
-/

namespace TM.DfaPair

variable {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {L R : Dfa} {PL PR : Nat → List (Nat × Bool)}
  {mem exit : Q → Bool → Nat → Nat → Bool}

/-- A run that starts in the set stays there until it passes through an exit. -/
theorem steps_exit_or_inv {qs : List Q} (hqs : ∀ s, s ∈ qs) (H : closedX δ L R PL PR mem exit qs = true) :
    ∀ (k : Nat) {c d : Cfg Q}, Inv L R mem c → steps δ k c = some d →
      (∃ m e, m < k ∧ steps δ m c = some e ∧ Exit L R mem exit e) ∨ Inv L R mem d
  | 0, c, d, hc, h => by
    simp only [steps_zero, Option.some.injEq] at h
    exact .inr (h ▸ hc)
  | k + 1, c, d, hc, h => by
    rcases inv_stepX hqs H hc with he | ⟨c', hs, hc'⟩
    · exact .inl ⟨0, c, Nat.succ_pos k, rfl, he⟩
    · rw [steps_succ_of_step δ k hs] at h
      rcases steps_exit_or_inv hqs H k hc' h with ⟨m, e, hm, h1, h2⟩ | h1
      · exact .inl ⟨m + 1, e, Nat.succ_lt_succ hm, by rw [steps_succ_of_step δ m hs]; exact h1, h2⟩
      · exact .inr h1

/-- The run from blank tape is in the set from step `n` on, until it passes through an exit. -/
theorem runX_inv {qs : List Q} (hqs : ∀ s, s ∈ qs) {idx : Q → Nat} {q : Q} {n : Nat}
    {also : (Q → Bool → Nat → Nat → Bool) → Bool} {T : ByteArray} (H : runX δ L R qs idx exit q n also T = true)
    {k : Nat} (hk : n ≤ k) {d : Cfg Q} (h : steps δ k (blankCfg q) = some d) :
    (∃ m c, n ≤ m ∧ m < k ∧ steps δ m (blankCfg q) = some c ∧ Exit L R (memT T L R idx) exit c) ∨
      Inv L R (memT T L R idx) d := by
  unfold runX at H
  cases hc : fsteps δ n (FCfg.blank q) with
  | none => rw [hc] at H; cases H
  | some c =>
    rw [hc] at H
    simp only [Bool.and_eq_true] at H
    have hr := blank_reaches δ hc
    have hI : Inv L R (memT T L R idx) c.toCfg := by
      refine ⟨L.cls c.l, R.cls c.r.tail, ⟨c.l, rfl, rfl⟩, ⟨c.r.tail, app_tail c.r, rfl⟩, ?_⟩
      have e : c.toCfg.r 0 = c.r.headD false := app_head c.r
      rw [e]
      exact H.1.1
    obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
    have key : ∀ (a : Nat) {b : Nat} {c c' : Cfg Q}, steps δ a c = some c' → steps δ (a + b) c = steps δ b c' := by
      intro a
      induction a with
      | zero => intro b c c' h; simp only [steps_zero, Option.some.injEq] at h; subst h; simp
      | succ a ih =>
        intro b c c' h
        cases hs : step δ c with
        | none => simp [steps, hs] at h
        | some x =>
          rw [steps_succ_of_step δ a hs] at h
          rw [show a + 1 + b = (a + b) + 1 by omega, steps_succ_of_step δ (a + b) hs]
          exact ih h
    rw [key n hr] at h
    rcases steps_exit_or_inv hqs H.1.2 j hI h with ⟨m, e, hm, h1, h2⟩ | h1
    · exact .inl ⟨n + m, e, Nat.le_add_right n m, by omega, steps_seq δ hr h1, h2⟩
    · exact .inr h1

/-- `o` counts 1s next to the head, up to `N`: one more 1 adds one, and a state with count `N` is never left. -/
def Dfa.onesOk (A : Dfa) (N : Nat) (o : Nat → Nat) : Bool :=
  allBelow (fun q => decide (min N (o q + 1) ≤ o (A.next q true)) &&
    [false, true].all fun b => decide (o q < N) || decide (N ≤ o (A.next q b))) A.n

section
variable {A : Dfa} (hA : A.ok = true) {N : Nat} {o : Nat → Nat} (H : A.onesOk N o = true)
include hA H

theorem ones_le {t : Tape} : ∀ (k : Nat) {q : Nat}, Is A (app (List.replicate k true) t) q → min N k ≤ o q
  | 0, _, _ => by omega
  | k + 1, q, h => by
    obtain ⟨p, hp, rfl⟩ := h.pop hA
    have h1 := ones_le k hp
    have h2 := allBelow_spec H p (hp.lt hA)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have h3 : A.next p (app (List.replicate (k + 1) true) t 0) = A.next p true := rfl
    rw [h3]
    omega

/-- `N` 1s in a row anywhere in the half tape show in the count. -/
theorem ones_deep {t : Tape} : ∀ (w : List Bool) {q : Nat}, Is A (app w (app (List.replicate N true) t)) q → N ≤ o q
  | [], q, h => by
    have := ones_le hA H N h
    omega
  | b :: w, q, h => by
    obtain ⟨p, hp, rfl⟩ := h.pop hA
    have h1 := ones_deep w hp
    have h2 := allBelow_spec H p (hp.lt hA)
    simp only [Bool.and_eq_true] at h2
    have h3 := List.all_eq_true.1 h2.2 b (by cases b <;> simp)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h3
    show N ≤ o (A.next p b)
    omega

end

/-- `N` 1s in a row somewhere on the tape: left of the head, right of it, or across it. -/
def LongRun (N : Nat) (c : Cfg Q) : Prop :=
  (∃ w t, c.l = app w (app (List.replicate N true) t)) ∨ (∃ w t, tail c.r = app w (app (List.replicate N true) t)) ∨
    ∃ a b t u, N ≤ a + 1 + b ∧ c.r 0 = true ∧ c.l = app (List.replicate a true) t ∧ tail c.r = app (List.replicate b true) u

/-- No situation of the set with a head state in `qs` leaves room for `N` 1s in a row. -/
@[specialize] def shortRuns (L R : Dfa) (qs : List Q) (N : Nat) (oL oR : Nat → Nat) (mem : Q → Bool → Nat → Nat → Bool) : Bool :=
  L.onesOk N oL && R.onesOk N oR && qs.all fun s => [false, true].all fun h =>
    allBelow (fun ql => allBelow (fun qr =>
      !mem s h ql qr || (decide (oL ql < N) && decide (oR qr < N) && (!h || decide (oL ql + 1 + oR qr < N)))) R.n) L.n

theorem no_long_run {qs : List Q} (hL : L.ok = true) (hR : R.ok = true) {N : Nat} {oL oR : Nat → Nat}
    (H : shortRuns L R qs N oL oR mem = true) {c : Cfg Q} (hs : c.st ∈ qs) (hc : Inv L R mem c) : ¬ LongRun N c := by
  obtain ⟨ql, qr, hl, hr, hm⟩ := hc
  simp only [shortRuns, Bool.and_eq_true] at H
  obtain ⟨⟨HL, HR⟩, H⟩ := H
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 H c.st hs) (c.r 0) (by cases c.r 0 <;> simp)
  have h2 := allBelow_spec (allBelow_spec h1 ql (hl.lt hL)) qr (hr.lt hR)
  rw [hm] at h2
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h2
  obtain ⟨⟨h3, h4⟩, h5⟩ := h2
  rintro (⟨w, t, e⟩ | ⟨w, t, e⟩ | ⟨a, b, t, u, hab, h0, e1, e2⟩)
  · rw [e] at hl
    have := ones_deep hL HL w hl
    omega
  · rw [e] at hr
    have := ones_deep hR HR w hr
    omega
  · rw [e1] at hl
    rw [e2] at hr
    have h6 := ones_le hL HL a hl
    have h7 := ones_le hR HR b hr
    rw [h0] at h5
    rcases h5 with h5 | h5
    · cases h5
    · omega

end TM.DfaPair
