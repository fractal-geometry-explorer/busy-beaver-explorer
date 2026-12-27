import Pass

/-! # The run from blank tape, by the closed form

`next (x, q)` computes the next event by `pass`; `next_spec` says the machine really goes there.  From blank tape the
machine reaches the event (11, 3); `first_restart` then follows the map for 975,980 passes to the first event at which
a pass does not end normally, (2497092, 3): there 2^6 divides x - 4 and q = 3. -/

namespace H161169

open TM

/-- n = 2^r w with w odd, as (r, w). -/
def split : Nat → Nat → Nat × Nat
  | 0, n => (0, n)
  | f + 1, n => if n % 2 = 1 then (0, n) else ((split f (n / 2)).1 + 1, (split f (n / 2)).2)

theorem split_spec : ∀ f n, n = 2 ^ (split f n).1 * (split f n).2 := by
  intro f
  induction f with
  | zero => intro n; simp [split]
  | succ f ih =>
    intro n
    unfold split
    split
    · simp
    · rename_i h
      have h1 := ih (n / 2)
      show n = 2 ^ ((split f (n / 2)).1 + 1) * (split f (n / 2)).2
      rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc, ← h1]
      omega

/-- The next event, or `none` if the pass does not end normally (or is not covered by `pass`). -/
def next (s : Nat × Nat) : Option (Nat × Nat) :=
  let (x, q) := s
  let (j, u) := split 64 (x - 4)
  if 4 < x ∧ 1 ≤ q ∧ u % 2 = 1 ∧ j ≤ q + 1 then
    let (r, w) := split 64 (u + q + 2 - j)
    if w % 2 = 1 then some (x + q + 2 + r - (w + 5) / 2, (w + 5) / 2) else none
  else none

theorem next_spec {s s' : Nat × Nat} (h : next s = some s') (L : Tape) :
    RG (ev (cons false (cons false (cons false L))) s.1 s.2) (ev L s'.1 s'.2) 0 := by
  obtain ⟨x, q⟩ := s
  have hj := split_spec 64 (x - 4)
  unfold next at h
  simp only at h
  generalize split 64 (x - 4) = p at h hj
  obtain ⟨j, u⟩ := p
  simp only at h hj
  split at h
  · rename_i hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    have hr := split_spec 64 (u + q + 2 - j)
    generalize split 64 (u + q + 2 - j) = p at h hr
    obtain ⟨r, w⟩ := p
    simp only at h hr
    split at h
    · rename_i hw
      obtain ⟨t, rfl⟩ : ∃ t, u = 2 * t + 1 := ⟨u / 2, by omega⟩
      obtain ⟨v, rfl⟩ : ∃ v, w = 2 * v + 1 := ⟨w / 2, by omega⟩
      obtain ⟨x', e, hp⟩ := pass L j t q (q + 1 - j) r v (by omega) h2 (by omega)
      have e1 : 4 + 2 ^ j * (2 * t + 1) = x := by omega
      rw [e1] at e hp
      cases h
      have e2 : (2 * v + 1 + 5) / 2 = v + 3 := by omega
      have e3 : x + q + 2 + r - (v + 3) = x' := by omega
      simp only [e2, e3]
      exact hp
    · cases h
  · cases h

theorem blank3 : cons false (cons false (cons false blank)) = blank := by
  rw [cons_false_blank, cons_false_blank, cons_false_blank]

/-- n passes of the map. -/
def go : Nat → Nat × Nat → Option (Nat × Nat)
  | 0, s => some s
  | n + 1, s => match next s with
    | some s' => go n s'
    | none => none

theorem go_spec : ∀ (n : Nat) (s s' : Nat × Nat), go n s = some s' →
    RG (ev blank s.1 s.2) (ev blank s'.1 s'.2) 0 := by
  intro n
  induction n with
  | zero => intro s s' h; cases h; exact ReachGe.refl (δ := trans) _
  | succ n ih =>
    intro s s' h
    unfold go at h
    split at h
    · rename_i s1 e
      have h1 := next_spec e blank
      rw [blank3] at h1
      exact RG.go h1 (ih s1 s' h)
    · cases h

/-- After 1,964 steps from blank tape the machine is at the event (11, 3). -/
theorem start : steps 1964 init = some (ev blank 11 3) := by
  have h : fsteps 1964 (FCfg.blank .A) = some 
      ⟨[false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true], [], .C⟩ := by decide +kernel
  exact blank_reaches trans h

/-- **To the first restart.**  From blank tape the machine reaches the event (2497092, 3) after 975,980 passes of the
map from (11, 3), and there the map stops. -/
theorem first_restart : (∃ n, steps n init = some (ev blank 2497092 3)) ∧ next (2497092, 3) = none := by
  have h : go 975980 (11, 3) = some (2497092, 3) := by native_decide
  have h1 := go_spec _ _ _ h
  obtain ⟨m, -, hm⟩ := h1
  exact ⟨⟨_, steps_seq trans start hm⟩, by decide +kernel⟩

end H161169
