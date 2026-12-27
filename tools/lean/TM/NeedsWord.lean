import TM.OneSweep

/-!
# A halt needs a given word on the tape

`halt_needs_word`: a certificate for `TM.OneSweep` that starts from every tape without the word `w` shows that a run from
blank tape that halts has `w` on its tape at its last visit of the left end.  `halt_needs_word_mirror` is the same for the
right end, with the tape read from the head to the left.  `tools/foursweep/gen_needs_word.py` writes the certificates.
-/

namespace OneSweep

open TM

/-- The word `w` stands at cell `i` of the tape `s`. -/
def At (w : List Bool) (s : Nat → Bool) (i : Nat) : Prop := w = bits w.length fun j => s (j + i)

/-- The word `w` stands somewhere on the tape `s` (`s 0` is the head cell). -/
def Occurs (w : List Bool) (s : Nat → Bool) : Prop := ∃ i, At w s i

theorem prefix_bits : ∀ (w : List Bool) (n : Nat) (s : Nat → Bool), w.isPrefixOf (bits n s) = true → w = bits w.length s
  | [], _, _, _ => rfl
  | a :: w, 0, s, h => by simp [bits] at h
  | a :: w, n + 1, s, h => by
    simp only [bits, List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at h
    show a :: w = s 0 :: bits w.length _
    rw [h.1, ← prefix_bits w n _ h.2]

theorem has_bits {w : List Bool} : ∀ (n : Nat) (s : Nat → Bool), has w (bits n s) = true → Occurs w s
  | 0, s, h => by
    have : w = [] := by simpa [bits, has] using h
    subst this; exact ⟨0, rfl⟩
  | n + 1, s, h => by
    rcases Bool.or_eq_true _ _ |>.mp (show (w.isPrefixOf (bits (n + 1) s) || has w (bits n fun j => s (j + 1))) = true from h)
      with h | h
    · exact ⟨0, prefix_bits w _ s h⟩
    · obtain ⟨i, hi⟩ := has_bits n _ h
      exact ⟨i + 1, hi⟩

/-- The kinds of words a certificate starts from: without `w`, also together with the head cell `h`; and only 0s. -/
def lacks (w v : List Bool) : Bool := !has w v
def lacksNear (w : List Bool) (h : Bool) (v : List Bool) : Bool := !has w v && !has w (h :: v)
def onlyBlank (v : List Bool) : Bool := !has [true] v

theorem onlyBlank_blank (n : Nat) : onlyBlank (bits n fun _ => false) = true := by
  cases h : has [true] (bits n fun _ => false) with
  | false => simp [onlyBlank, h]
  | true => obtain ⟨i, hi⟩ := has_bits n _ h; cases hi

variable {Q : Type} [DecidableEq Q] {δ : Q → Bool → Option (Bool × Dir × Q)} {q₀ q₁ : Q} {C : Cert Q}

/-- From the left end of any tape without the word `w`, a run that halts first comes back to the left end. -/
theorem returns_without {w : List Bool} (hc : ∀ q, C.check δ q₀ q = true)
    (h0 : C.start δ q₀ C.hd (lacksNear w C.hd) (lacks w) = true) {c d : Cfg Q} {n : Nat} (h : AtEnd q₀ C.hd c)
    (hw : ¬ Occurs w c.r) (hs : steps δ n c = some d) (hh : step δ d = none) :
    ∃ m e, 0 < m ∧ m ≤ n ∧ steps δ m c = some e ∧ AtEnd q₀ C.hd e := by
  have far : ∀ i, has w (bits (C.b + 1) fun j => c.r (j + i)) = false := fun i => by
    cases k : has w (bits (C.b + 1) fun j => c.r (j + i)) with
    | false => rfl
    | true =>
      obtain ⟨x, hx⟩ := has_bits _ _ k
      exact absurd ⟨x + i, by simpa [At, Nat.add_assoc] using hx⟩ hw
  have near : has w (C.hd :: bits (C.b + 1) fun j => c.r (j + 1)) = false := by
    rw [← h.2.1]
    cases k : has w (c.r 0 :: bits (C.b + 1) fun j => c.r (j + 1)) with
    | false => rfl
    | true => exact absurd (has_bits (C.b + 2) c.r k) hw
  exact back_first hc (by rw [h.2.1]; exact h0) h.1 h.2.2 (by simp [lacksNear, far 1, near])
    (fun i => by simp [lacks, far (i + 2)]) hs hh

/-- **A halt needs the word `w`**: if the run from blank tape in state `q₁` halts after `n` steps, then it visits the left end,
and at its last visit, after `m` steps, `w` stands on the tape. -/
theorem halt_needs_word {w : List Bool} (hc : ∀ q, C.check δ q₀ q = true)
    (h0 : C.start δ q₀ C.hd (lacksNear w C.hd) (lacks w) = true) (h1 : C.start δ q₁ false onlyBlank onlyBlank = true) {n : Nat}
    {d : Cfg Q} (hs : steps δ n (blankCfg q₁) = some d) (hh : step δ d = none) :
    ∃ m e, m ≤ n ∧ steps δ m (blankCfg q₁) = some e ∧ AtEnd q₀ C.hd e ∧ Occurs w e.r ∧
      ∀ k x, 0 < k → k ≤ n - m → steps δ k e = some x → ¬ AtEnd q₀ C.hd x := by
  obtain ⟨m, e, _, mn, he, ha⟩ := back_first (c := blankCfg q₁) hc h1 rfl (fun _ => rfl) (onlyBlank_blank _)
    (fun _ => onlyBlank_blank _) hs hh
  have hs' : steps δ (n - m) e = some d := by
    rw [← steps_after m _ he, show m + (n - m) = n by omega]; exact hs
  obtain ⟨k, x, hk, hx, hl, hd, hn⟩ := last_visit ha hs' hh
  refine ⟨m + k, x, by omega, steps_seq δ he hx, hl, ?_, by rw [← Nat.sub_sub]; exact hn⟩
  apply Classical.byContradiction
  intro h
  obtain ⟨j, y, j0, jn, hy, hl'⟩ := returns_without hc h0 hl h hd hh
  exact hn j y j0 jn hy hl'

/-- At the right end: state `q₀` on the symbol `h`, blank tape on the right. -/
def AtRightEnd (q₀ : Q) (h : Bool) (c : Cfg Q) : Prop := c.st = q₀ ∧ c.r 0 = h ∧ ∀ i, c.r (i + 1) = false

/-- The tape read from the head cell to the left. -/
def leftward (c : Cfg Q) : Nat → Bool := cons (c.r 0) c.l

omit [DecidableEq Q] in
theorem leftward_mirror (c : Cfg Q) : leftward (mirrorCfg id c) = c.r := by
  funext i; rcases i with _ | i <;> rfl

/-- The same for the right end; the certificate is for the table `δ` with left and right exchanged. -/
theorem halt_needs_word_mirror {δ' : Q → Bool → Option (Bool × Dir × Q)}
    (hδ : ∀ q b, δ' q b = (δ q b).map (fun t => (t.1, t.2.1.flip, t.2.2))) {w : List Bool}
    (hc : ∀ q, C.check δ q₀ q = true) (h0 : C.start δ q₀ C.hd (lacksNear w C.hd) (lacks w) = true)
    (h1 : C.start δ q₁ false onlyBlank onlyBlank = true) {n : Nat} {d : Cfg Q} (hs : steps δ' n (blankCfg q₁) = some d)
    (hh : step δ' d = none) :
    ∃ m e, m ≤ n ∧ steps δ' m (blankCfg q₁) = some e ∧ AtRightEnd q₀ C.hd e ∧ Occurs w (leftward e) ∧
      ∀ k x, 0 < k → k ≤ n - m → steps δ' k e = some x → ¬ AtRightEnd q₀ C.hd x := by
  have hm := fun k c => steps_mirror hδ k c
  have hi : mirrorCfg id (blankCfg q₁) = blankCfg q₁ := mirrorCfg_blank id q₁
  rw [← hi, hm] at hs
  obtain ⟨d', h2, h3⟩ := Option.map_eq_some_iff.mp hs
  subst h3
  rw [step_mirrorCfg δ δ' id hδ] at hh
  obtain ⟨m, e, mn, he, ha, ho, hn⟩ := halt_needs_word hc h0 h1 h2 (Option.map_eq_none_iff.mp hh)
  refine ⟨m, mirrorCfg id e, mn, by rw [← hi, hm, he]; rfl, ha, by rw [leftward_mirror]; exact ho, ?_⟩
  intro k x k0 kn hx hr
  rw [hm] at hx
  obtain ⟨y, h4, h5⟩ := Option.map_eq_some_iff.mp hx
  subst h5
  exact hn k y k0 kn h4 hr

end OneSweep
