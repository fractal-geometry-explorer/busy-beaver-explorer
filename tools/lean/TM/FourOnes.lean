import TM.OneSweep

/-!
# The table of 1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---: a halt needs four 1s in a row

Three holdouts have this table (the other two in a mirror, started in another state).  The tape behind the head at the
left end begins with (10)^N, N the fuel.  Here: the kinds of tape and `halt_needs`, which takes two certificates for
`TM.OneSweep` with 7 cells on the right.  `tools/foursweep/gen_four_ones.py` writes the certificates.
-/

namespace OneSweep

open TM

/-- Four 1s in a row (`s 0` is the head cell). -/
def FourOnes (s : Nat → Bool) : Prop := ∃ i, s i = true ∧ s (i + 1) = true ∧ s (i + 2) = true ∧ s (i + 3) = true

/-- The fuel is 1: one `10` behind the head, then something else. -/
def FuelOne (s : Nat → Bool) : Prop := s 1 = true ∧ s 2 = false ∧ ¬ (s 3 = true ∧ s 4 = false)

/-- Four 1s behind two 0s, or `01111` right behind the head. -/
def BehindZeros (s : Nat → Bool) : Prop :=
  (s 1 = false ∧ s 2 = true ∧ s 3 = true ∧ s 4 = true ∧ s 5 = true) ∨
    ∃ i, s (i + 1) = false ∧ s (i + 2) = false ∧ s (i + 3) = true ∧ s (i + 4) = true ∧ s (i + 5) = true ∧ s (i + 6) = true

/-- No four 1s in a row, farther out and right behind the head (which stands on a 1); only 0s. -/
def farAny (w : List Bool) : Bool := !has [true, true, true, true] w
def nearAny (w : List Bool) : Bool := farAny w && !has [true, true, true, true] (true :: w)
def zeros (w : List Bool) : Bool := !has [true] w

/-- No four 1s behind two 0s; right behind the head also no `01111`, and the fuel is not 1. -/
def farTwo (w : List Bool) : Bool := !has [false, false, true, true, true, true] w
def nearTwo (w : List Bool) : Bool :=
  farTwo w && !List.isPrefixOf [false, true, true, true, true] w &&
    !(List.isPrefixOf [true, false] w && !List.isPrefixOf [true, false, true, false] w)

theorem far_any : ∀ a b c d e f g : Bool, ¬ (a = true ∧ b = true ∧ c = true ∧ d = true) →
    ¬ (b = true ∧ c = true ∧ d = true ∧ e = true) → ¬ (c = true ∧ d = true ∧ e = true ∧ f = true) →
    ¬ (d = true ∧ e = true ∧ f = true ∧ g = true) → farAny [a, b, c, d, e, f, g] = true := by decide

theorem near_any : ∀ a b c d e f g : Bool, ¬ (a = true ∧ b = true ∧ c = true) → farAny [a, b, c, d, e, f, g] = true →
    nearAny [a, b, c, d, e, f, g] = true := by decide

theorem far_two : ∀ a b c d e f g : Bool, ¬ (a = false ∧ b = false ∧ c = true ∧ d = true ∧ e = true ∧ f = true) →
    ¬ (b = false ∧ c = false ∧ d = true ∧ e = true ∧ f = true ∧ g = true) → farTwo [a, b, c, d, e, f, g] = true := by
  intro a b c d e f g; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

theorem near_two : ∀ a b c d e f g : Bool, ¬ (a = false ∧ b = false ∧ c = true ∧ d = true ∧ e = true ∧ f = true) →
    ¬ (b = false ∧ c = false ∧ d = true ∧ e = true ∧ f = true ∧ g = true) →
    ¬ (a = false ∧ b = true ∧ c = true ∧ d = true ∧ e = true) →
    ¬ (a = true ∧ b = false ∧ ¬ (c = true ∧ d = false)) → nearTwo [a, b, c, d, e, f, g] = true := by
  intro a b c d e f g; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

variable {Q : Type} [DecidableEq Q] {δ : Q → Bool → Option (Bool × Dir × Q)} {q₀ : Q} {C : Cert Q}

/-- From the left end of any tape without four 1s in a row, a run that halts first comes back to the left end. -/
theorem returns_any (hb : (C.b, C.hd) = (6, true)) (hc : ∀ q, C.check δ q₀ q = true) (h0 : C.start δ q₀ true nearAny farAny = true)
    {c d : Cfg Q} {n : Nat} (h : AtLeft q₀ c) (h4 : ¬ FourOnes c.r) (hs : steps δ n c = some d) (hh : step δ d = none) :
    ∃ m e, 0 < m ∧ m ≤ n ∧ steps δ m c = some e ∧ AtLeft q₀ e := by
  obtain ⟨hb, ht⟩ := Prod.mk.inj hb
  have hf : ∀ i, farAny (bits 7 fun j => c.r (j + i)) = true := fun i =>
    far_any _ _ _ _ _ _ _ (fun k => h4 ⟨0 + i, k.1, by simpa [Nat.add_comm, Nat.add_left_comm] using k.2⟩)
      (fun k => h4 ⟨1 + i, by simpa [Nat.add_comm, Nat.add_left_comm] using k⟩)
      (fun k => h4 ⟨2 + i, by simpa [Nat.add_comm, Nat.add_left_comm] using k⟩)
      (fun k => h4 ⟨3 + i, by simpa [Nat.add_comm, Nat.add_left_comm] using k⟩)
  show ∃ m e, _ ∧ _ ∧ _ ∧ AtEnd q₀ true e
  rw [← ht]
  exact back_first hc (by rw [h.2.1]; exact h0) h.1 h.2.2
    (by rw [hb]; exact near_any _ _ _ _ _ _ _ (fun k => h4 ⟨0, h.2.1, k⟩) (hf 1))
    (fun i => by rw [hb]; exact hf (i + 2)) hs hh

/-- The same if the fuel is not 1 and no four 1s stand behind two 0s. -/
theorem returns_two (hb : (C.b, C.hd) = (6, true)) (hc : ∀ q, C.check δ q₀ q = true) (h0 : C.start δ q₀ true nearTwo farTwo = true)
    {c d : Cfg Q} {n : Nat} (h : AtLeft q₀ c) (h1 : ¬ FuelOne c.r) (h2 : ¬ BehindZeros c.r) (hs : steps δ n c = some d)
    (hh : step δ d = none) : ∃ m e, 0 < m ∧ m ≤ n ∧ steps δ m c = some e ∧ AtLeft q₀ e := by
  obtain ⟨hb, ht⟩ := Prod.mk.inj hb
  have k0 : ∀ i, ¬ (c.r (0 + (i + 1)) = false ∧ c.r (0 + 1 + (i + 1)) = false ∧ c.r (0 + 1 + 1 + (i + 1)) = true ∧
      c.r (0 + 1 + 1 + 1 + (i + 1)) = true ∧ c.r (0 + 1 + 1 + 1 + 1 + (i + 1)) = true ∧
      c.r (0 + 1 + 1 + 1 + 1 + 1 + (i + 1)) = true) := fun i k =>
    h2 (.inr ⟨i, by simpa [Nat.add_comm, Nat.add_left_comm] using k⟩)
  have k1 : ∀ i, ¬ (c.r (0 + 1 + (i + 1)) = false ∧ c.r (0 + 1 + 1 + (i + 1)) = false ∧
      c.r (0 + 1 + 1 + 1 + (i + 1)) = true ∧ c.r (0 + 1 + 1 + 1 + 1 + (i + 1)) = true ∧
      c.r (0 + 1 + 1 + 1 + 1 + 1 + (i + 1)) = true ∧ c.r (0 + 1 + 1 + 1 + 1 + 1 + 1 + (i + 1)) = true) := fun i k =>
    h2 (.inr ⟨i + 1, by simpa [Nat.add_comm, Nat.add_left_comm] using k⟩)
  show ∃ m e, _ ∧ _ ∧ _ ∧ AtEnd q₀ true e
  rw [← ht]
  exact back_first hc (by rw [h.2.1]; exact h0) h.1 h.2.2
    (by rw [hb]; exact near_two _ _ _ _ _ _ _ (k0 0) (k1 0) (fun k => h2 (.inl k)) h1)
    (fun i => by rw [hb]; exact far_two _ _ _ _ _ _ _ (k0 (i + 1)) (k1 (i + 1))) hs hh

/-- **What a halt needs.**  If the run from blank tape in state `q₁` halts after `n` steps, then at its last visit of the
left end, after `m` steps, the tape has four 1s in a row, and either the fuel is 1 or four 1s stand behind two 0s. -/
theorem halt_needs {C' : Cert Q} {q₁ : Q} (hb : (C.b, C.hd) = (6, true)) (hb' : (C'.b, C'.hd) = (6, true)) (hc : ∀ q, C.check δ q₀ q = true)
    (hc' : ∀ q, C'.check δ q₀ q = true) (h0 : C.start δ q₀ true nearAny farAny = true)
    (h0' : C'.start δ q₀ true nearTwo farTwo = true) (h1 : C.start δ q₁ false zeros zeros = true) {n : Nat} {d : Cfg Q}
    (hs : steps δ n (blankCfg q₁) = some d) (hh : step δ d = none) :
    ∃ m e, m ≤ n ∧ steps δ m (blankCfg q₁) = some e ∧ AtLeft q₀ e ∧ FourOnes e.r ∧ (FuelOne e.r ∨ BehindZeros e.r) ∧
      ∀ k x, 0 < k → k ≤ n - m → steps δ k e = some x → ¬ AtLeft q₀ x := by
  obtain ⟨m, e, _, mn, he, ha⟩ := back_first (c := blankCfg q₁) hc h1 rfl (fun _ => rfl)
    (by rw [(Prod.mk.inj hb).1]; rfl) (fun _ => by rw [(Prod.mk.inj hb).1]; rfl) hs hh
  rw [(Prod.mk.inj hb).2] at ha
  have hs' : steps δ (n - m) e = some d := by
    rw [← steps_after m _ he, show m + (n - m) = n by omega]; exact hs
  obtain ⟨k, x, hk, hx, hl, hd, hn⟩ := last_visit ha hs' hh
  refine ⟨m + k, x, by omega, steps_seq δ he hx, hl, ?_, ?_, by rw [← Nat.sub_sub]; exact hn⟩
  · apply Classical.byContradiction
    intro h
    obtain ⟨j, y, j0, jn, hy, hl'⟩ := returns_any hb hc h0 hl h hd hh
    exact hn j y j0 jn hy hl'
  · apply Classical.byContradiction
    intro h
    obtain ⟨j, y, j0, jn, hy, hl'⟩ := returns_two hb' hc' h0' hl (fun k => h (.inl k)) (fun k => h (.inr k)) hd hh
    exact hn j y j0 jn hy hl'

end OneSweep
