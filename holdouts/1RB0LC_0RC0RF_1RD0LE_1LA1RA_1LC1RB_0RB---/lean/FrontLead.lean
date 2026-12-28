import RoundD

/-!
# 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---: stretches of the run, with the operations on the part behind the front

`Lead f g os`: whatever stands behind the front, if the operations `os` take it from `W` to `W'`, the machine goes from
`f W` to `g W'`.  Such stretches can be put one after the other.  `sc L` is the point at which `FrontChange.lean` cuts the
run: the head comes back from a visit, with one word of the part behind.
-/

namespace H104920

open TM

def Lead (f g : Tape → Config) (os : List Op) : Prop :=
  ∀ (W W' : Tape) (m : Nat), ZZ W → Run os W W' m → ∃ n, m ≤ n ∧ steps n (f W) = some (g W')

theorem Run.zz : ∀ {os : List Op} {W W' : Tape} {m : Nat}, Run os W W' m → ZZ W → ZZ W'
  | [], _, _, _, h, hz => h.1 ▸ hz
  | _ :: _, _, _, _, ⟨_, _, _, h, h2, _⟩, _ => Run.zz h2 h.zz

theorem Lead.trans {f g h : Tape → Config} {a b : List Op} (h1 : Lead f g a) (h2 : Lead g h b) : Lead f h (a ++ b) := by
  intro W W' m hz hr
  obtain ⟨V, m₁, m₂, r1, r2, rfl⟩ := run_split a b hr
  obtain ⟨n1, hn1, s1⟩ := h1 _ _ _ hz r1
  obtain ⟨n2, hn2, s2⟩ := h2 _ _ _ (r1.zz hz) r2
  exact ⟨n1 + n2, by omega, steps_seq H104920.trans s1 s2⟩

/-- The head comes back from a visit, with one word of the part `W` behind the front. -/
def sc (L W : Tape) : Config := ⟨L, app [true, true] (app [false, true, false] W), .C⟩

theorem Run.one {o : Op} {W W' : Tape} {m : Nat} (h : Run [o] W W' m) : o.Sem W W' m := by
  obtain ⟨_, m₁, _, h, ⟨rfl, rfl⟩, rfl⟩ := h
  exact h

theorem run_visits {t : Nat} {W W' : Tape} {m : Nat} (h : Run [.block 0 0 t 0] W W' m) : Viss t W W' m := by
  obtain ⟨Z, Z', m₁, m₂, _, ⟨e, rfl⟩, h', rfl, rfl⟩ := h.one
  subst e
  simpa [rep] using h'

theorem run_word_visits {t : Nat} {W W' : Tape} {m : Nat} (h : Run [.block 0 1 t 0] W W' m) :
    ∃ Z, ZZ Z ∧ W = app w Z ∧ Viss t Z W' m := by
  obtain ⟨Z, Z', m₁, m₂, hz, ⟨e, rfl⟩, h', rfl, rfl⟩ := h.one
  exact ⟨Z, hz, e.symm, by simpa [rep] using h'⟩

theorem lead_visit {f : Tape → Config} {L : Tape}
    (h : ∀ R, ∃ n, steps n (f (cons false (cons false R))) = some ⟨cons true L, app w (cons false (cons false R)), .B⟩) :
    Lead f (sc L) [.block 0 0 1 0] := by
  intro W W' m hz hr
  obtain ⟨R, rfl⟩ := hz
  obtain ⟨_, m₁, _, hv, ⟨rfl, rfl⟩, rfl⟩ := run_visits hr
  obtain ⟨n, hn, hs⟩ := hv.frame.2.2 L
  obtain ⟨N, hN⟩ := h R
  exact ⟨N + n, by omega, steps_seq trans hN hs⟩

theorem lead_word {f : Tape → Config} {L : Tape}
    (h : ∀ R, ∃ n, steps n (f (app w (cons false (cons false R)))) =
      some ⟨cons true L, app w (cons false (cons false R)), .B⟩) :
    Lead f (sc L) [.block 0 1 1 0] := by
  intro W W' m _ hr
  obtain ⟨_, ⟨R, rfl⟩, rfl, _, m₁, _, hv, ⟨rfl, rfl⟩, rfl⟩ := run_word_visits hr
  obtain ⟨n, hn, hs⟩ := hv.frame.2.2 L
  obtain ⟨N, hN⟩ := h R
  exact ⟨N + n, by omega, steps_seq trans hN hs⟩

theorem lead_mark {f : Tape → Config} {L : Tape}
    (h : ∀ R, ∃ n, steps n (f (cons false (cons false R))) =
      some ⟨cons true L, Joint.mark.put (cons false (cons false R)), .B⟩) :
    Lead f (sc L) [.mark, .block 0 1 0 0] := by
  intro W W' m hz hr
  obtain ⟨R, rfl⟩ := hz
  obtain ⟨V, m₁, _, hv, hr, rfl⟩ := hr
  obtain ⟨Z, _, rfl, rfl, rfl⟩ := run_word_visits hr
  obtain ⟨n, hn, hs⟩ := hv.2.2 L
  obtain ⟨N, hN⟩ := h R
  exact ⟨N + n, by omega, steps_seq trans hN hs⟩

theorem lead_end {f g : Tape → Config}
    (h : ∀ R, ∃ n, steps n (f (cons false (cons false R))) = some (g (cons false (cons false R)))) : Lead f g [] := by
  intro W W' m hz hr
  obtain ⟨R, rfl⟩ := hz
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨N, hN⟩ := h R
  exact ⟨N, by omega, hN⟩

/-- A stretch with one visit, made again and again. -/
theorem lead_loop {f : Nat → Nat → Tape → Config} (p q : Nat)
    (h : ∀ a b, Lead (f a (b + q)) (f (a + p) b) [.block 0 0 1 0]) :
    ∀ (j : Nat) {a b a' b' : Nat}, a' = a + p * j → b' = b + q * j → Lead (f a b') (f a' b) [.block 0 0 j 0]
  | 0, a, b, a', b', ha, hb => by
    obtain rfl : a' = a := by simpa using ha
    obtain rfl : b' = b := by simpa using hb
    intro _ _ _ _ hr
    obtain ⟨rfl, rfl⟩ := run_visits hr
    exact ⟨0, by omega, rfl⟩
  | j + 1, a, b, a', b', ha, hb => by
    intro W W' m hz hr
    obtain ⟨V, m₁, m₂, hv, hv', rfl⟩ := run_visits hr
    rw [show b' = b + q * j + q by rw [hb, Nat.mul_succ, Nat.add_assoc]]
    obtain ⟨n1, hn1, s1⟩ := h a (b + q * j) _ _ m₁ hz
      ⟨V, m₁, 0, ⟨W, V, 0, m₁, hz, ⟨rfl, rfl⟩, Viss.one hv, rfl, by omega⟩, ⟨rfl, rfl⟩, rfl⟩
    obtain ⟨n2, hn2, s2⟩ := lead_loop p q h j (a := a + p) (a' := a') (by rw [ha, Nat.mul_succ]; omega) rfl
      _ _ m₂ hv.2.1 ⟨W', m₂, 0, ⟨V, W', 0, m₂, hv.2.1, ⟨rfl, rfl⟩, hv', rfl, by omega⟩, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨n1 + n2, by omega, steps_seq trans s1 s2⟩

end H104920
