import Machine
import Total
import TM

/-! # One travelling defect, on the machine's own table

Machine: 1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF. The words `L = 1010`, `O = 000`, `I = 100`, the defects `x = 10`,
`one = 1`, `z = 0`, `Clean` (no defect) and `Good` (at most one) are those of `Tokens.lean` and `Total.lean` of
1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF. The counter rules are the same there, the rules for the defect are not.

* `Vis S S'`: a visit. From state C on the first cell of the half tape `S`, with 1 and 0 behind the head, the machine
  reaches the cell behind them in state A, and `S` has become `S'`. It reads nothing further back.
* `sound`: every rule `TV` is such a visit.
* `total`: from a tape with at most one defect every number of visits returns, with at most one defect left. So the
  machine cannot halt there.
* `round`, `round13`: a round takes `S` to `x A(S)`; round 13 starts at step 133,679 with the defect in front of a tape
  without defects.
* `nonhalt_of_clean`: if the defect of every round from 13 on is gone when the round ends, the machine never halts.
* `fuel`, `nonhalt_of_need`: `nx W ≤ 1`, which is read off the round's tape `x W`, is enough for that.
-/

namespace D17826

open Z36869 (T bits pre enc Clean Good Mark clean_nil clean_cons clean_tail clean_head good_cons good_mark Dig dig_clean)
open TM (cons tail blank)

abbrev steps := H17826.steps

theorem zc : @Z36869.cons = @TM.cons := by
  funext b s i; cases i <;> rfl

/-! ## Visits of the machine -/

def Vis (S S' : TM.Tape) : Prop :=
  ∃ n, 1 ≤ n ∧ ∀ L : TM.Tape, steps n ⟨cons true (cons false L), S, .C⟩ =
    some ⟨tail L, cons (L 0) (cons true (cons false S')), .A⟩

theorem seq {a b : Nat} {c0 c1 c2 : H17826.Config} (h1 : steps a c0 = some c1) (h2 : steps b c1 = some c2) :
    steps (a + b) c0 = some c2 := TM.steps_seq _ h1 h2

/-- A visit made of `n` steps, one visit, `m` steps. -/
theorem vis1 {S T a S' : TM.Tape} (F : TM.Tape → TM.Tape) (n m : Nat) (h : Vis T a)
    (h1 : ∀ L, steps n ⟨cons true (cons false L), S, .C⟩ = some ⟨cons true (cons false (F L)), T, .C⟩)
    (h2 : ∀ L, steps m ⟨tail (F L), cons (F L 0) (cons true (cons false a)), .A⟩ =
      some ⟨tail L, cons (L 0) (cons true (cons false S')), .A⟩) : Vis S S' := by
  obtain ⟨k, hk, H⟩ := h
  exact ⟨n + k + m, by omega, fun L => seq (seq (h1 L) (H (F L))) (h2 L)⟩

/-- A visit made of `n` steps, two visits with `k` steps between them, `m` steps. -/
theorem vis2 {S T a b S' : TM.Tape} (F G : TM.Tape → TM.Tape) (n k m : Nat) (h : Vis T a) (h' : Vis a b)
    (h1 : ∀ L, steps n ⟨cons true (cons false L), S, .C⟩ = some ⟨cons true (cons false (F L)), T, .C⟩)
    (h2 : ∀ L, steps k ⟨tail (F L), cons (F L 0) (cons true (cons false a)), .A⟩ =
      some ⟨cons true (cons false (G L)), a, .C⟩)
    (h3 : ∀ L, steps m ⟨tail (G L), cons (G L 0) (cons true (cons false b)), .A⟩ =
      some ⟨tail L, cons (L 0) (cons true (cons false S')), .A⟩) : Vis S S' := by
  obtain ⟨p, hp, H⟩ := h
  obtain ⟨q, hq, H'⟩ := h'
  exact ⟨n + p + k + q + m, by omega, fun L => seq (seq (seq (seq (h1 L) (H (F L))) (h2 L)) (H' (G L))) (h3 L)⟩

/-! ## The rules -/

/-- One visit on token tapes. -/
inductive TV : List T → List T → Prop
  | aL {w a b} : TV w a → TV a b → TV (.L :: w) (.L :: b)
  | aO (w) : TV (.O :: w) (.I :: w)
  | aI {w a} : TV w a → TV (.I :: w) (.O :: a)
  | aNil : TV [] [.I]
  | az (w) : TV (.z :: w) (.one :: w)
  | xO (w) : TV (.x :: .O :: w) (.O :: .x :: w)
  | xI {w a} : TV (.one :: w) a → TV (.x :: .I :: w) (.L :: a)
  | xL {w a b} : TV (.x :: w) a → TV a b → TV (.x :: .L :: w) (.L :: b)
  | xEnd {r} : TV [.I] r → TV [.x] r
  | oO (w) : TV (.one :: .O :: w) (.O :: .one :: w)
  | oL (w) : TV (.one :: .L :: w) (.x :: .O :: w)
  | oIO {w a b} : TV w a → TV a b → TV (.one :: .I :: .O :: w) (.O :: .L :: b)
  | oII {w a} : TV (.one :: w) a → TV (.one :: .I :: .I :: w) (.O :: .I :: a)
  | oIL {w a b} : TV (.x :: w) a → TV a b → TV (.one :: .I :: .L :: w) (.O :: .I :: b)
  | oIEnd {a b} : TV [] a → TV a b → TV [.one, .I] (.O :: .L :: b)
  | oEnd {r} : TV [.I] r → TV [.one] r

theorem blank3 : cons false (cons false (cons false blank)) = blank := by
  simp only [TM.cons_false_blank]

theorem enc_nil : enc [] = blank := rfl

theorem v0 (s : TM.Tape) : Vis (cons false s) (cons true s) := ⟨3, by omega, fun _ => rfl⟩

theorem vI {s a} (h : Vis s a) : Vis (cons true (cons false (cons false s))) (cons false (cons false (cons false a))) :=
  vis1 (fun L => cons true (cons true (cons false L))) 5 7 h (fun _ => rfl) (fun _ => rfl)

theorem vL {s a b} (h : Vis s a) (h' : Vis a b) :
    Vis (cons true (cons false (cons true (cons false s)))) (cons true (cons false (cons true (cons false b)))) :=
  vis2 (fun L => cons false (cons true (cons true (cons false L))))
    (fun L => cons true (cons true (cons true (cons false L)))) 6 3 16 h h' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem vIO {s a b} (h : Vis s a) (h' : Vis a b) :
    Vis (cons true (cons true (cons false (cons false (cons false (cons false (cons false s)))))))
      (cons false (cons false (cons false (cons true (cons false (cons true (cons false b))))))) :=
  vis2 (fun L => cons false (cons true (cons true (cons false (cons true (cons true (cons false L)))))))
    (fun L => cons true (cons true (cons true (cons false (cons true (cons true (cons false L))))))) 23 3 23 h h'
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem vII {s a} (h : Vis (cons true s) a) :
    Vis (cons true (cons true (cons false (cons false (cons true (cons false (cons false s)))))))
      (cons false (cons false (cons false (cons true (cons false (cons false a)))))) :=
  vis1 (fun L => cons true (cons true (cons false (cons false (cons true (cons false L)))))) 16 20 h (fun _ => rfl) (fun _ => rfl)

theorem vIL {s a b} (h : Vis (cons true (cons false s)) a) (h' : Vis a b) :
    Vis (cons true (cons true (cons false (cons false (cons true (cons false (cons true (cons false s))))))))
      (cons false (cons false (cons false (cons true (cons false (cons false b)))))) :=
  vis2 (fun L => cons false (cons true (cons false (cons false (cons true (cons false L))))))
    (fun L => cons true (cons true (cons false (cons false (cons true (cons false L)))))) 10 3 20 h h'
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem enc_x_nil : enc [.x] = enc [.I] := Z36869.enc_x_nil
theorem enc_one_nil : enc [.one] = enc [.I] := Z36869.enc_one_nil

/-- **Every rule is a visit of the machine.** -/
theorem sound {w a} (h : TV w a) : Vis (enc w) (enc a) := by
  induction h with
  | aL _ _ h1 h2 => simpa only [enc, bits, pre, zc] using vL h1 h2
  | aO w => simpa only [enc, bits, pre, zc] using v0 (cons false (cons false (enc w)))
  | aI _ h1 => simpa only [enc, bits, pre, zc] using vI h1
  | aNil =>
    have h := v0 blank
    have e : enc [.I] = cons true blank := by
      show Z36869.cons true (Z36869.cons false (Z36869.cons false blank)) = _
      rw [zc, TM.cons_false_blank, TM.cons_false_blank]
    rw [e]; rw [TM.cons_false_blank] at h; exact h
  | az w => simpa only [enc, bits, pre, zc] using v0 (enc w)
  | xO w => simpa only [enc, bits, pre, zc] using vI (v0 (cons false (enc w)))
  | xI _ h1 =>
    simp only [enc, bits, pre, zc] at *
    exact vL (v0 _) h1
  | xL _ _ h1 h2 =>
    simp only [enc, bits, pre, zc] at *
    exact vL h1 h2
  | xEnd _ h1 => rw [enc_x_nil]; exact h1
  | oO w => simpa only [enc, bits, pre, zc] using vI (v0 (enc w))
  | oL w =>
    simp only [enc, bits, pre, zc]
    exact ⟨9, by omega, fun _ => rfl⟩
  | oIO _ _ h1 h2 =>
    simp only [enc, bits, pre, zc] at *
    exact vIO h1 h2
  | oII _ h1 =>
    simp only [enc, bits, pre, zc] at *
    exact vII h1
  | oIL _ _ h1 h2 =>
    simp only [enc, bits, pre, zc] at *
    exact vIL h1 h2
  | oIEnd _ _ h1 h2 =>
    have e : enc [.one, .I] = enc [.one, .I, .O] := by
      simp only [enc, bits, pre, zc]
      show _ = cons true (cons true (cons false (cons false (cons false (cons false (cons false blank))))))
      rw [blank3]; rfl
    rw [e]
    simp only [enc, bits, pre, zc] at *
    exact vIO h1 h2
  | oEnd _ h1 => rw [enc_one_nil]; exact h1

/-! ## Visits in a row -/

theorem det {w a b} (h1 : TV w a) (h2 : TV w b) : a = b := by
  induction h1 generalizing b with
  | aL _ _ ih1 ih2 => cases h2 with
    | aL h h' => cases ih1 h; rw [ih2 h']
  | aO w => cases h2; rfl
  | aI _ ih => cases h2 with
    | aI h => rw [ih h]
  | aNil => cases h2; rfl
  | az w => cases h2; rfl
  | xO w => cases h2; rfl
  | xI _ ih => cases h2 with
    | xI h => rw [ih h]
  | xL _ _ ih1 ih2 => cases h2 with
    | xL h h' => cases ih1 h; rw [ih2 h']
  | xEnd _ ih => cases h2 with
    | xEnd h => exact ih h
  | oO w => cases h2; rfl
  | oL w => cases h2; rfl
  | oIO _ _ ih1 ih2 => cases h2 with
    | oIO h h' => cases ih1 h; rw [ih2 h']
  | oII _ ih => cases h2 with
    | oII h => rw [ih h]
  | oIL _ _ ih1 ih2 => cases h2 with
    | oIL h h' => cases ih1 h; rw [ih2 h']
  | oIEnd _ _ ih1 ih2 => cases h2 with
    | oIEnd h h' => cases ih1 h; rw [ih2 h']
  | oEnd _ ih => cases h2 with
    | oEnd h => exact ih h

/-- `n` visits in a row. -/
inductive TVn : Nat → List T → List T → Prop
  | zero (w) : TVn 0 w w
  | succ {n w a r} : TV w a → TVn n a r → TVn (n + 1) w r

theorem TVn.zero_inv {w r} (h : TVn 0 w r) : r = w := by cases h; rfl

theorem TVn.succ_inv {n w r} (h : TVn (n + 1) w r) : ∃ a, TV w a ∧ TVn n a r := by
  cases h with
  | succ h1 h2 => exact ⟨_, h1, h2⟩

theorem TVn.trans {m n w a r} (h1 : TVn m w a) (h2 : TVn n a r) : TVn (m + n) w r := by
  induction h1 with
  | zero => simpa using h2
  | @succ k _ _ _ h _ ih => rw [show k + 1 + n = (k + n) + 1 by omega]; exact TVn.succ h (ih h2)

theorem TVn.one {w a} (h : TV w a) : TVn 1 w a := TVn.succ h (TVn.zero a)

theorem TVn.two_inv {n w r} (h : TVn (n + 2) w r) : ∃ a b, TV w a ∧ TV a b ∧ TVn n b r := by
  obtain ⟨a, ha, h⟩ := h.succ_inv
  obtain ⟨b, hb, h⟩ := h.succ_inv
  exact ⟨a, b, ha, hb, h⟩

/-- Every number of visits in a row is given by the rules, and at most one defect is left. -/
def Fine (w : List T) : Prop := ∀ n, ∃ r, TVn n w r ∧ Good r

theorem fine_zero {w} (h : Fine w) : Good w := by
  obtain ⟨r, hr, hg⟩ := h 0
  rw [hr.zero_inv] at hg; exact hg

theorem fine_one {w} (h : Fine w) : ∃ a, TV w a := by
  obtain ⟨r, hr, _⟩ := h 1
  obtain ⟨a, ha, _⟩ := hr.succ_inv
  exact ⟨a, ha⟩

theorem fine_step {w a} (h : Fine w) (ha : TV w a) : Fine a := by
  intro n
  obtain ⟨r, hr, hg⟩ := h (n + 1)
  obtain ⟨a', ha', hr'⟩ := hr.succ_inv
  cases det ha ha'
  exact ⟨r, hr', hg⟩

/-- A tape is fine if it has at most one defect and what one visit makes of it is fine. -/
theorem fine_of {w a} (hg : Good w) (ha : TV w a) (h : Fine a) : Fine w := by
  intro n
  cases n with
  | zero => exact ⟨w, TVn.zero w, hg⟩
  | succ n =>
    obtain ⟨r, hr, hg⟩ := h n
    exact ⟨r, TVn.succ ha hr, hg⟩

theorem run_L : ∀ n {r q}, TVn (2 * n) r q → TVn n (.L :: r) (.L :: q)
  | 0, r, q, h => by rw [h.zero_inv]; exact TVn.zero _
  | n + 1, r, q, h => by
    obtain ⟨a, b, ha, hb, h⟩ := TVn.two_inv (n := 2 * n) h
    exact TVn.succ (TV.aL ha hb) (run_L n h)

theorem run_O : ∀ j {r q}, TVn j r q →
    TVn (2 * j) (.O :: r) (.O :: q) ∧ TVn (2 * j + 1) (.O :: r) (.I :: q)
  | 0, r, q, h => by
    rw [h.zero_inv]; exact ⟨TVn.zero _, TVn.one (TV.aO _)⟩
  | j + 1, r, q, h => by
    obtain ⟨a, ha, hq⟩ := h.succ_inv
    obtain ⟨h1, h2⟩ := run_O j hq
    exact ⟨TVn.succ (TV.aO r) (TVn.succ (TV.aI ha) h1), TVn.succ (TV.aO r) (TVn.succ (TV.aI ha) h2)⟩

theorem fine_cons {t r} (ht : t = .L ∨ t = .O ∨ t = .I) (h : Fine r) : Fine (t :: r) := by
  have hO : ∀ {r}, Fine r → Fine (.O :: r) := by
    intro r h n
    obtain ⟨q, hq, hg⟩ := h (n / 2)
    obtain ⟨h1, h2⟩ := run_O (n / 2) hq
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have e : n = 2 * (n / 2) := by omega
      rw [e]; exact ⟨_, h1, good_cons (Or.inr (Or.inl rfl)) hg⟩
    · have e : n = 2 * (n / 2) + 1 := by omega
      rw [e]; exact ⟨_, h2, good_cons (Or.inr (Or.inr rfl)) hg⟩
  rcases ht with rfl | rfl | rfl
  · intro n
    obtain ⟨q, hq, hg⟩ := h (2 * n)
    exact ⟨_, run_L n hq, good_cons (Or.inl rfl) hg⟩
  · exact hO h
  · obtain ⟨a, ha⟩ := fine_one h
    exact fine_of (good_cons (Or.inr (Or.inr rfl)) (fine_zero h)) (TV.aI ha) (hO (fine_step h ha))

theorem dig_step : ∀ w, Dig w → ∃ a, TV w a ∧ Dig a
  | [], _ => ⟨[.I], TV.aNil, by intro t ht; simp at ht; exact Or.inr ht⟩
  | t :: w, h => by
    have hw : Dig w := fun u hu => h u (List.Mem.tail _ hu)
    rcases h t (List.Mem.head _) with rfl | rfl
    · refine ⟨.I :: w, TV.aO w, ?_⟩
      intro u hu; cases hu with
      | head => exact Or.inr rfl
      | tail _ hu => exact hw u hu
    · obtain ⟨a, ha, hd⟩ := dig_step w hw
      refine ⟨.O :: a, TV.aI ha, ?_⟩
      intro u hu; cases hu with
      | head => exact Or.inl rfl
      | tail _ hu => exact hd u hu

theorem fine_nil : Fine [] := by
  intro n
  suffices ∃ r, TVn n [] r ∧ Dig r by
    obtain ⟨r, hr, hd⟩ := this; exact ⟨r, hr, Or.inl (dig_clean hd)⟩
  induction n with
  | zero => exact ⟨[], TVn.zero _, fun t ht => by cases ht⟩
  | succ n ih =>
    obtain ⟨r, hr, hd⟩ := ih
    obtain ⟨a, ha, hd'⟩ := dig_step r hd
    exact ⟨a, TVn.trans hr (TVn.one ha), hd'⟩

theorem fine_clean : ∀ w, Clean w → Fine w
  | [], _ => fine_nil
  | _ :: w, h => fine_cons (clean_head h) (fine_clean w (clean_tail h))

/-! ## One defect cannot halt -/

theorem two {w} (h : Fine w) : ∃ a b, TV w a ∧ TV a b ∧ Fine b := by
  obtain ⟨a, ha⟩ := fine_one h
  obtain ⟨b, hb⟩ := fine_one (fine_step h ha)
  exact ⟨a, b, ha, hb, fine_step (fine_step h ha) hb⟩

theorem mx : Mark .x := Or.inl rfl
theorem mo : Mark .one := Or.inr (Or.inl rfl)
theorem cI : Clean [T.I] := clean_cons (Or.inr (Or.inr rfl)) clean_nil

theorem x_O {w} (hw : Clean w) (h : Fine (.x :: w)) : Fine (.x :: .O :: w) :=
  fine_of (good_mark mx (clean_cons (Or.inr (Or.inl rfl)) hw)) (TV.xO w) (fine_cons (Or.inr (Or.inl rfl)) h)

theorem fine_defect : ∀ s, Clean s → Fine (.x :: s) ∧ Fine (.one :: s)
  | [], hc => by
    obtain ⟨a, ha⟩ := fine_one (fine_clean _ cI)
    have hf := fine_step (fine_clean _ cI) ha
    exact ⟨fine_of (good_mark mx hc) (TV.xEnd ha) hf, fine_of (good_mark mo hc) (TV.oEnd ha) hf⟩
  | .O :: w, hc => by
    have ⟨hx, ho⟩ := fine_defect w (clean_tail hc)
    exact ⟨x_O (clean_tail hc) hx, fine_of (good_mark mo hc) (TV.oO w) (fine_cons (Or.inr (Or.inl rfl)) ho)⟩
  | .L :: w, hc => by
    have hx := (fine_defect w (clean_tail hc)).1
    obtain ⟨a, b, ha, hb, hf⟩ := two hx
    exact ⟨fine_of (good_mark mx hc) (TV.xL ha hb) (fine_cons (Or.inl rfl) hf),
      fine_of (good_mark mo hc) (TV.oL w) (x_O (clean_tail hc) hx)⟩
  | .I :: w, hc => by
    have ho := (fine_defect w (clean_tail hc)).2
    obtain ⟨a, ha⟩ := fine_one ho
    refine ⟨fine_of (good_mark mx hc) (TV.xI ha) (fine_cons (Or.inl rfl) (fine_step ho ha)), ?_⟩
    have cO : ∀ {t r}, t = T.L ∨ t = T.O ∨ t = T.I → Fine r → Fine (.O :: t :: r) :=
      fun ht h => fine_cons (Or.inr (Or.inl rfl)) (fine_cons ht h)
    match w, hc with
    | [], hc =>
      obtain ⟨a, b, ha, hb, hf⟩ := two fine_nil
      exact fine_of (good_mark mo hc) (TV.oIEnd ha hb) (cO (Or.inl rfl) hf)
    | .O :: w, hc =>
      obtain ⟨a, b, ha, hb, hf⟩ := two (fine_clean w (clean_tail (clean_tail hc)))
      exact fine_of (good_mark mo hc) (TV.oIO ha hb) (cO (Or.inl rfl) hf)
    | .I :: w, hc =>
      have ho := (fine_defect w (clean_tail (clean_tail hc))).2
      obtain ⟨a, ha⟩ := fine_one ho
      exact fine_of (good_mark mo hc) (TV.oII ha) (cO (Or.inr (Or.inr rfl)) (fine_step ho ha))
    | .L :: w, hc =>
      obtain ⟨a, b, ha, hb, hf⟩ := two (fine_defect w (clean_tail (clean_tail hc))).1
      exact fine_of (good_mark mo hc) (TV.oIL ha hb) (cO (Or.inr (Or.inr rfl)) hf)
    | .x :: w, hc | .one :: w, hc | .z :: w, hc => have h := clean_head (clean_tail hc); simp at h
  | .x :: w, hc | .one :: w, hc | .z :: w, hc => by have h := clean_head hc; simp at h
termination_by s => s.length

/-- **A tape with at most one defect**: any number of visits in a row return, and at most one defect is left. -/
theorem total {w} (h : Good w) : Fine w := by
  rcases h with h | ⟨p, d, s, hp, hd, hs, rfl⟩
  · exact fine_clean w h
  · obtain ⟨hx, ho⟩ := fine_defect s hs
    have hds : Fine (d :: s) := by
      rcases hd with rfl | rfl | rfl
      · exact hx
      · exact ho
      · exact fine_of (good_mark (Or.inr (Or.inr rfl)) hs) (TV.az s) ho
    induction p with
    | nil => exact hds
    | cons t p ih => exact fine_cons (clean_head hp) (ih (clean_tail hp))

/-! ## Rounds -/

/-- The machine at the start of a round: state C on `S`, with `1 0 1` behind it and blank tape beyond. -/
def At (S : TM.Tape) : H17826.Config := ⟨cons true (cons false (cons true blank)), S, .C⟩

theorem round {S a} (h : Vis S a) : ∃ n, 1 ≤ n ∧ steps n (At S) = some (At (cons true (cons false a))) := by
  obtain ⟨n, hn, H⟩ := h
  refine ⟨n + 5, by omega, seq (H (cons true blank)) ?_⟩
  rfl

/-- The tape of round 13 behind its defect. -/
def a13 : List T := [.L, .L, .L, .L, .L, .L, .L, .L, .L, .L, .O, .I, .I, .L, .I, .I, .O, .I, .I, .L, .L, .O, .O, .O,
  .I, .O, .L]

/-- Two token tapes that are the same cells. -/
def Same (a b : List T) : Prop := enc a = enc b

/-- The round tapes from round 13 on: `R W` says that `x W` starts a round. The tape that a round leaves may be read
again without the defect where the cells allow it, which happens only next to blank tape (`x I` is `L` there). It is
written without blank words `O` at its end. -/
inductive R : List T → Prop
  | base : R a13
  | next {W a b} : R W → TV (.x :: W) a → Same a b → Clean b → b.getLast? ≠ some .O → R b

/-- `a` can be written without a defect. -/
def Cl (a : List T) : Prop := ∃ b, Same a b ∧ Clean b

theorem strip : ∀ b, Clean b → ∃ c, Same b c ∧ Clean c ∧ c.getLast? ≠ some .O
  | [], _ => ⟨[], rfl, clean_nil, by simp⟩
  | t :: w, h => by
    obtain ⟨c, hs, hc, hl⟩ := strip w (clean_tail h)
    have hs' : Same (t :: w) (t :: c) := by show pre _ _ = pre _ _; rw [hs]
    cases c with
    | cons u c => exact ⟨t :: u :: c, hs', clean_cons (clean_head h) hc, by simpa using hl⟩
    | nil =>
      by_cases e : t = .O
      · subst e
        refine ⟨[], hs'.trans ?_, clean_nil, by simp⟩
        show Z36869.cons false (Z36869.cons false (Z36869.cons false blank)) = blank
        rw [zc]; exact blank3
      · exact ⟨[t], hs', clean_cons (clean_head h) clean_nil, by simpa using e⟩

theorem a13_clean : Clean a13 := by
  intro t ht; simp only [a13, List.mem_cons, List.not_mem_nil] at ht; grind

theorem r_clean {W} (h : R W) : Clean W := by
  cases h with
  | base => exact a13_clean
  | next _ _ _ h _ => exact h

/-! ### Round 13 -/

def flat (w : List T) : List Bool := (w.map bits).flatten

theorem enc_eq (w : List T) : enc w = TM.app (flat w) blank := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    have e : ∀ l s, pre l s = TM.app l s := by
      intro l s; induction l with
      | nil => rfl
      | cons b l ih => show Z36869.cons b (pre l s) = _; rw [ih, zc]; rfl
    show pre (bits t) (enc w) = _
    rw [ih, e, TM.app_app]; rfl

theorem round13_f : H17826.fsteps 133679 (TM.FCfg.blank .A) =
    some ⟨[true, false, true], (flat (.x :: a13)).dropLast, .C⟩ := by decide +kernel

theorem flat13 : flat (.x :: a13) = (flat (.x :: a13)).dropLast ++ [false] := by decide +kernel

/-- From blank tape the machine is at the start of round 13 at step 133,679. -/
theorem round13 : steps 133679 H17826.init = some (At (enc (.x :: a13))) := by
  have h := TM.blank_reaches H17826.trans round13_f
  show TM.steps H17826.trans 133679 (TM.blankCfg .A) = _
  rw [h, enc_eq, flat13, ← TM.app_app]
  show _ = some (At (TM.app _ (cons false blank)))
  rw [TM.cons_false_blank]; rfl

/-! ## Reductions -/

theorem enc_x (a : List T) : enc (.x :: a) = cons true (cons false (enc a)) := by
  show Z36869.cons true (Z36869.cons false (enc a)) = _; rw [zc]

theorem runs (H : ∀ W a, R W → TV (.x :: W) a → Cl a) :
    ∀ k, ∃ W n, R W ∧ k ≤ n ∧ steps n H17826.init = some (At (enc (.x :: W))) := by
  intro k
  induction k with
  | zero => exact ⟨a13, 133679, R.base, by omega, round13⟩
  | succ k ih =>
    obtain ⟨W, n, hW, hk, hn⟩ := ih
    obtain ⟨a, ha⟩ := fine_one (total (good_mark mx (r_clean hW)))
    obtain ⟨b, hs, hb⟩ := H W a hW ha
    obtain ⟨c, hs', hc, hl⟩ := strip b hb
    obtain ⟨m, hm1, hm⟩ := round (sound ha)
    refine ⟨c, n + m, R.next hW ha (hs.trans hs') hc hl, by omega, ?_⟩
    rw [enc_x, ← (hs.trans hs' : enc a = enc c)]; exact seq hn hm

/-- **If the defect of every round from 13 on is gone when its round ends, the machine never halts.** -/
theorem nonhalt_of_clean (H : ∀ W a, R W → TV (.x :: W) a → Cl a) : ¬ H17826.HaltsFromBlank := by
  apply TM.not_halts_of_forall
  apply TM.forall_of_unbounded _ (fun m => ∃ W, steps m H17826.init = some (At (enc (.x :: W))))
  · intro n
    obtain ⟨W, m, _, hm, h⟩ := runs H n
    exact ⟨m, hm, W, h⟩
  · rintro m ⟨W, h⟩
    exact ⟨_, h⟩

/-! ## How many visits a defect needs -/

mutual
/-- After this many visits `x W` has no defect. -/
def nx : List T → Nat
  | [] => 0
  | .O :: w => 2 * nx w + 1
  | .L :: w => (nx w + 1) / 2
  | [.I] => 0
  | .I :: w => no w / 2 + 1
  | _ :: _ => 0
/-- After this many visits `1 W` has no defect. -/
def no : List T → Nat
  | [] => 0
  | .O :: w => 2 * no w + 1
  | .L :: w => 2 * nx w + 2
  | .I :: .I :: w => max 1 (4 * no w - 5)
  | .I :: .L :: w => max 1 (4 * nx w - 9)
  | .I :: _ => 1
  | _ :: _ => 0
end

theorem cl_clean {a} (h : Clean a) : Cl a := ⟨a, rfl, h⟩

theorem cl_cons {t a} (ht : t = .L ∨ t = .O ∨ t = .I) (h : Cl a) : Cl (t :: a) := by
  obtain ⟨b, hs, hb⟩ := h
  exact ⟨t :: b, by show pre _ _ = pre _ _; rw [hs], clean_cons ht hb⟩

theorem clean_step {w a} (h : TV w a) : Clean w → Clean a := by
  induction h with
  | aL _ _ ih1 ih2 => exact fun hc => clean_cons (Or.inl rfl) (ih2 (ih1 (clean_tail hc)))
  | aO w => exact fun hc => clean_cons (Or.inr (Or.inr rfl)) (clean_tail hc)
  | aI _ ih => exact fun hc => clean_cons (Or.inr (Or.inl rfl)) (ih (clean_tail hc))
  | aNil => exact fun _ => cI
  | _ => intro hc; have := clean_head hc; simp at this

theorem clean_tvn {n w r} (h : TVn n w r) : Clean w → Clean r := by
  induction h with
  | zero => exact id
  | succ h1 _ ih => exact fun hw => ih (clean_step h1 hw)

theorem tvn_L : ∀ n {r q}, TVn n (.L :: r) q → ∃ q', q = .L :: q' ∧ TVn (2 * n) r q'
  | 0, r, q, h => ⟨r, h.zero_inv, TVn.zero r⟩
  | n + 1, r, q, h => by
    obtain ⟨a, ha, hq⟩ := h.succ_inv
    cases ha with
    | aL h1 h2 =>
      obtain ⟨q', rfl, hq'⟩ := tvn_L n hq
      exact ⟨q', rfl, TVn.succ h1 (TVn.succ h2 hq')⟩

theorem tvn_dig : ∀ n,
    (∀ {r q}, TVn n (.O :: r) q → ∃ q', TVn (n / 2) r q' ∧ (q = .O :: q' ∨ q = .I :: q')) ∧
    (∀ {r q}, TVn n (.I :: r) q → ∃ q', TVn ((n + 1) / 2) r q' ∧ (q = .O :: q' ∨ q = .I :: q'))
  | 0 => ⟨fun h => ⟨_, TVn.zero _, Or.inl h.zero_inv⟩, fun h => ⟨_, TVn.zero _, Or.inr h.zero_inv⟩⟩
  | n + 1 => by
    obtain ⟨hO, hI⟩ := tvn_dig n
    constructor
    · intro r q h
      obtain ⟨a, ha, hq⟩ := h.succ_inv
      cases ha with
      | aO _ => obtain ⟨q', h', e⟩ := hI hq; exact ⟨q', h', e⟩
    · intro r q h
      obtain ⟨a, ha, hq⟩ := h.succ_inv
      cases ha with
      | aI h1 =>
        obtain ⟨q', h', e⟩ := hO hq
        refine ⟨q', ?_, e⟩
        rw [show (n + 1 + 1) / 2 = n / 2 + 1 by omega]
        exact TVn.succ h1 h'

theorem cl_dig {q q'} (e : q = T.O :: q' ∨ q = T.I :: q') (h : Cl q') : Cl q := by
  rcases e with rfl | rfl
  · exact cl_cons (Or.inr (Or.inl rfl)) h
  · exact cl_cons (Or.inr (Or.inr rfl)) h

theorem cl_O {n k r q} (h : TVn n (.O :: r) q) (hk : k = n / 2) (H : ∀ q', TVn k r q' → Cl q') : Cl q := by
  obtain ⟨q', h', e⟩ := (tvn_dig n).1 h
  subst hk; exact cl_dig e (H q' h')

theorem cl_I {n k r q} (h : TVn n (.I :: r) q) (hk : k = (n + 1) / 2) (H : ∀ q', TVn k r q' → Cl q') : Cl q := by
  obtain ⟨q', h', e⟩ := (tvn_dig n).2 h
  subst hk; exact cl_dig e (H q' h')

def PX (W : List T) : Prop := ∀ n r, nx W ≤ n → TVn n (.x :: W) r → Cl r
def PO (W : List T) : Prop := ∀ n r, no W ≤ n → TVn n (.one :: W) r → Cl r

theorem px_O {w} (h : PX w) : PX (.O :: w) := by
  intro n r hn hr
  simp only [nx] at hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a, ha, hr⟩ := hr.succ_inv
  cases ha with
  | xO _ => exact cl_O hr rfl (fun q hq => h _ q (by omega) hq)

/-- The defect of `x W` is gone after `nx W` visits, the one of `1 W` after `no W` visits. -/
theorem fuel : ∀ W, Clean W → PX W ∧ PO W
  | [], _ => by
    constructor
    · intro n r _ hr
      cases n with
      | zero => rw [hr.zero_inv]; exact ⟨[.I], enc_x_nil, cI⟩
      | succ n =>
        obtain ⟨a, ha, hr⟩ := hr.succ_inv
        cases ha with
        | xEnd h => exact cl_clean (clean_tvn hr (clean_step h cI))
    · intro n r _ hr
      cases n with
      | zero => rw [hr.zero_inv]; exact ⟨[.I], enc_one_nil, cI⟩
      | succ n =>
        obtain ⟨a, ha, hr⟩ := hr.succ_inv
        cases ha with
        | oEnd h => exact cl_clean (clean_tvn hr (clean_step h cI))
  | .O :: w, hc => by
    have ⟨hx, ho⟩ := fuel w (clean_tail hc)
    refine ⟨px_O hx, ?_⟩
    intro n r hn hr
    simp only [no] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨a, ha, hr⟩ := hr.succ_inv
    cases ha with
    | oO _ => exact cl_O hr rfl (fun q hq => ho _ q (by omega) hq)
  | .L :: w, hc => by
    have hx := (fuel w (clean_tail hc)).1
    constructor
    · intro n r hn hr
      simp only [nx] at hn
      cases n with
      | zero =>
        rw [hr.zero_inv]
        obtain ⟨b, hs, hb⟩ := cl_cons (t := .L) (Or.inl rfl) (hx 0 _ (by omega) (TVn.zero _))
        exact ⟨b, hs, hb⟩
      | succ n =>
        obtain ⟨a, ha, hr⟩ := hr.succ_inv
        cases ha with
        | xL h1 h2 =>
          obtain ⟨q, rfl, hq⟩ := tvn_L n hr
          exact cl_cons (Or.inl rfl) (hx (2 * n + 2) q (by omega) (TVn.succ h1 (TVn.succ h2 hq)))
    · intro n r hn hr
      simp only [no] at hn
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨a, ha, hr⟩ := hr.succ_inv
      cases ha with
      | oL _ => exact px_O hx n r (by simp only [nx]; omega) hr
  | .I :: w, hc => by
    have ho := (fuel w (clean_tail hc)).2
    have hx : PX (.I :: w) := by
      intro n r hn hr
      cases n with
      | zero =>
        cases w with
        | nil =>
          rw [hr.zero_inv]
          refine ⟨[.L], ?_, clean_cons (Or.inl rfl) clean_nil⟩
          simp only [Same, enc, bits, pre, zc]
          show cons true (cons false (cons true (cons false (cons false blank)))) = _
          rw [TM.cons_false_blank]
          show _ = cons true (cons false (cons true (cons false blank)))
          rw [TM.cons_false_blank]
        | cons t w => simp only [nx] at hn; omega
      | succ n =>
        have hn : no w ≤ 2 * n + 1 := by
          cases w with
          | nil => simp [no]
          | cons t w => simp only [nx] at hn; omega
        obtain ⟨a, ha, hr⟩ := hr.succ_inv
        cases ha with
        | xI h1 =>
          obtain ⟨q, rfl, hq⟩ := tvn_L n hr
          exact cl_cons (Or.inl rfl) (ho _ q hn (TVn.succ h1 hq))
    refine ⟨hx, ?_⟩
    intro n r hn hr
    have hn1 : 1 ≤ n := by
      match w, hc with
      | [], _ | .O :: w, _ | .I :: w, _ | .L :: w, _ => simp only [no] at hn; omega
      | .x :: w, hc | .one :: w, hc | .z :: w, hc => have h := clean_head (clean_tail hc); simp at h
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨a, ha, hr⟩ := hr.succ_inv
    have cOL : ∀ {b}, Clean b → Clean (.O :: .L :: b) := fun h =>
      clean_cons (Or.inr (Or.inl rfl)) (clean_cons (Or.inl rfl) h)
    cases ha with
    | oIEnd h1 h2 => exact cl_clean (clean_tvn hr (cOL (clean_step h2 (clean_step h1 clean_nil))))
    | oIO h1 h2 => exact cl_clean (clean_tvn hr (cOL (clean_step h2 (clean_step h1 (clean_tail (clean_tail hc))))))
    | @oII w _ h1 =>
      have ho := (fuel w (clean_tail (clean_tail hc))).2
      simp only [no] at hn
      refine cl_O hr rfl (fun q hq => cl_I hq rfl (fun q' hq' => ho _ q' ?_ (TVn.succ h1 hq')))
      omega
    | @oIL w _ _ h1 h2 =>
      have hx := (fuel w (clean_tail (clean_tail hc))).1
      simp only [no] at hn
      refine cl_O hr rfl (fun q hq => cl_I hq rfl (fun q' hq' => hx _ q' ?_ (TVn.succ h1 (TVn.succ h2 hq'))))
      omega
  | .x :: w, hc | .one :: w, hc | .z :: w, hc => by have h := clean_head hc; simp at h
termination_by W => W.length

/-- **If `nx W ≤ 1` on the tape `x W` of every round from 13 on, the machine never halts.** -/
theorem nonhalt_of_need (H : ∀ W, R W → nx W ≤ 1) : ¬ H17826.HaltsFromBlank :=
  nonhalt_of_clean fun W a hW ha => (fuel W (r_clean hW)).1 1 a (H W hW) (TVn.one ha)

theorem need_a13 : nx a13 ≤ 1 := by decide +kernel

end D17826
#print axioms D17826.nonhalt_of_need
#print axioms D17826.total
