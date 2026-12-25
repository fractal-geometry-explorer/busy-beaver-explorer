import StageZ

/-! # Changes of stage on chains with words of any width, for 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---

Written by `py/short_port.py` in the folder of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---; do not edit by hand.

`stage_narrow` and `stage_z` describe the items by shapes, and a word of one digit can wrap twice in one unit, which no
shape there allows.  Here the change of stage is computed with the functions of the chain law instead.  A unit into the
chain fails (`dU` = `none`) at one increment of one item after another; the increments before it are ordinary ones.  At
that increment P is all ones and Q is all ones, whatever their widths, so there is one rule for all widths (`pF`, `qF`,
`iF0`).  The return leaves a clean chain, which `cF` computes, and some more ordinary increments on the way out.

Not covered (`cF` = `none`): an empty Q above a P that fails at its second or third increment, and an empty P before an item
that fails in phase a = 2 or 3. -/

namespace H64715
open TM

/-- `B> 11 x`, nested visits E→C A→D E→C A→E: out in state D, leaving `00 x'`. The block `11` of an item in phase a = 2, Q not empty. -/
theorem s_a2_d {x x1 x2 x3 x4 : Tape} (h1 : Vis .E x .C x1) (h2 : Vis .A x1 .D x2) (h3 : Vis .E x2 .C x3) (h4 : Vis .A x3 .E x4) :
    Vis .B (cons true (cons true x)) .D (cons false (cons false x4)) := by
  intro a L
  have s0 : steps 2 ⟨cons a L, cons true (cons true x), .B⟩ = some ⟨cons false (cons false (cons a L)), x, .E⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 false (cons false (cons a L))
  have s1 : steps 1 ⟨cons false (cons a L), cons false x1, .C⟩ = some ⟨cons false (cons false (cons a L)), x1, .A⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 false (cons false (cons a L))
  have s2 : steps 3 ⟨cons false (cons a L), cons false x2, .D⟩ = some ⟨cons false (cons true (cons a L)), x2, .E⟩ := rfl
  obtain ⟨t3, c3⟩ := h3 false (cons true (cons a L))
  have s3 : steps 1 ⟨cons true (cons a L), cons false x3, .C⟩ = some ⟨cons false (cons true (cons a L)), x3, .A⟩ := rfl
  obtain ⟨t4, c4⟩ := h4 false (cons true (cons a L))
  have s4 : steps 2 ⟨cons true (cons a L), cons false x4, .E⟩ = some ⟨L, cons a (cons false (cons false x4)), .D⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3 (steps_seq trans s3 (steps_seq trans c4 (s4))))))))⟩
/-- `B> 11 x`, nested visits E→C A→C A→D E→C A→E: out in state D, leaving `00 x'`. The same with Q empty. -/
theorem s_a2_cd {x x1 x2 x3 x4 x5 : Tape} (h1 : Vis .E x .C x1) (h2 : Vis .A x1 .C x2) (h3 : Vis .A x2 .D x3) (h4 : Vis .E x3 .C x4) (h5 : Vis .A x4 .E x5) :
    Vis .B (cons true (cons true x)) .D (cons false (cons false x5)) := by
  intro a L
  have s0 : steps 2 ⟨cons a L, cons true (cons true x), .B⟩ = some ⟨cons false (cons false (cons a L)), x, .E⟩ := rfl
  obtain ⟨t1, c1⟩ := h1 false (cons false (cons a L))
  have s1 : steps 1 ⟨cons false (cons a L), cons false x1, .C⟩ = some ⟨cons false (cons false (cons a L)), x1, .A⟩ := rfl
  obtain ⟨t2, c2⟩ := h2 false (cons false (cons a L))
  have s2 : steps 1 ⟨cons false (cons a L), cons false x2, .C⟩ = some ⟨cons false (cons false (cons a L)), x2, .A⟩ := rfl
  obtain ⟨t3, c3⟩ := h3 false (cons false (cons a L))
  have s3 : steps 3 ⟨cons false (cons a L), cons false x3, .D⟩ = some ⟨cons false (cons true (cons a L)), x3, .E⟩ := rfl
  obtain ⟨t4, c4⟩ := h4 false (cons true (cons a L))
  have s4 : steps 1 ⟨cons true (cons a L), cons false x4, .C⟩ = some ⟨cons false (cons true (cons a L)), x4, .A⟩ := rfl
  obtain ⟨t5, c5⟩ := h5 false (cons true (cons a L))
  have s5 : steps 2 ⟨cons true (cons a L), cons false x5, .E⟩ = some ⟨L, cons a (cons false (cons false x5)), .D⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3 (steps_seq trans s3 (steps_seq trans c4 (steps_seq trans s4 (steps_seq trans c5 (s5))))))))))⟩
/-! ## One item, whatever follows it -/

section
variable {σ : Type} (k : σ → Option σ) (te : σ → Tape) (hk : ∀ s s', k s = some s' → PS (te s) (te s'))

/-- What is known of a carry that leaves the end of the chain, seen from the `10` before the tail `s`: it comes back in A,
and the P before the tail gets the digits `r.2.1`, the tail becomes `r.2.2`.  `r.1` says whether an empty P before the
tail is allowed: 0 no, 1 only for the first increment (E), 2 for every increment (E and B). -/
def TS (f : σ → Option (Nat × List Bool × σ)) : Prop := ∀ s o w r, f s = some (o, w, r) →
  (∃ T', Vis .B (cons true (cons false (te s))) .A (cons true (cons false T')) ∧
    cons true (cons false T') = enc pd w (te r)) ∧
  (0 < o → ∃ X, Vis .E (te s) .C (cons false (cons false X)) ∧
    app [true, false, false, false] X = enc pd [false] (te r)) ∧
  (1 < o → ∃ X, Vis .B (te s) .C (cons false (cons false X)) ∧
    app [true, false, false, false] X = enc pd [false] (te r))

variable (f : σ → Option (Nat × List Bool × σ))

/-- The increment of P that lets the carry out; `lim` is 0 for the first increment (visit in E), 1 for a later one (B). -/
def pF (lim : Nat) (p : List Bool) (s : σ) : Option (List Bool × σ) :=
  match (incB p).2, f s with
  | true, some (o, w, r) => match p with
    | [] => if lim < o then some ([false], r) else none
    | _ :: _ => some ((incB p).1 ++ w, r)
  | _, _ => none

theorem ones_eq : ∀ p : List Bool, (incB p).2 = true → p = List.replicate p.length true ∧ (incB p).1 = List.replicate p.length false
  | [], _ => ⟨rfl, rfl⟩
  | false :: _, h => by cases h
  | true :: w, h => by
    have := ones_eq w h
    exact ⟨by simp only [List.length_cons, List.replicate_succ]; rw [← this.1], by simp only [incB, List.length_cons, List.replicate_succ, this.2]⟩

theorem p0_shift (n : Nat) (X : Tape) : enc pd (List.replicate n false) (cons true (cons false X)) =
    cons true (cons false (rep n [false, false, true, false] X)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, enc, ih]; rfl

variable {f} in
theorem pF_sound (hf : TS te f) {lim : Nat} {p : List Bool} {s : σ} {p' : List Bool} {r : σ} (h : pF f lim p s = some (p', r)) :
    ∃ X, (lim = 0 → Vis .E (enc pd p (te s)) .C (cons false (cons false X))) ∧
      (lim = 1 → Vis .B (enc pd p (te s)) .C (cons false (cons false X))) ∧
      app [true, false, false, false] X = enc pd p' (te r) := by
  unfold pF at h
  cases hc : (incB p).2 with
  | false => simp [hc] at h
  | true =>
    cases hs : f s with
    | none => simp [hc, hs] at h
    | some y =>
      obtain ⟨o, w, r1⟩ := y
      obtain ⟨⟨T', hT, eT⟩, h1, h2⟩ := hf s o w r1 hs
      cases p with
      | nil =>
        simp only [hc, hs] at h
        split at h
        · rename_i hl
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨X, vX, eX⟩ := h1 (by omega)
          by_cases h0 : lim = 1
          · obtain ⟨X2, vX2, eX2⟩ := h2 (by omega)
            exact ⟨X2, fun e => by omega, fun _ => vX2, eX2⟩
          · exact ⟨X, fun _ => vX, fun e => absurd e h0, eX⟩
        · cases h
      | cons b q =>
        simp only [hc, hs, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨e1, e2⟩ := ones_eq _ hc
        rw [e2, e1, enc_append, enc_p1, ← eT]
        simp only [List.length_replicate, List.length_cons]
        refine ⟨cons true (cons false (rep q.length [false, false, true, false] T')), fun _ => pwave_E hT _, fun _ => pwave_B hT _, ?_⟩
        rw [p0_shift]; rfl

/-- Several increments of P, each a visit in B out in A. -/
def pIncs : Nat → List Bool × σ → Option (List Bool × σ)
  | 0, x => some x
  | n + 1, x => match pInc k x.1 x.2 with
    | none => none
    | some y => pIncs n y

/-- The increment of Q that lets the carry out, by the phase b: new Q (zeros), P and tail. -/
def qF (q p : List Bool) (s : σ) : Option (List Bool × List Bool × σ) :=
  match (incB q).2 with
  | false => none
  | true => match pF f 0 p s with
    | some (p', r) => some ((incB q).1, p'.tail, r)
    | none => match q with
      | [] => none
      | _ :: w => match pInc k p s with
        | none => none
        | some (p1, s1) => match pF f 1 p1 s1 with
          | some (p', r) => (pIncs k 2 (p', r)).map (fun y => ((incB w).1, y.1, y.2))
          | none => match pInc k p1 s1 with
            | none => none
            | some (p2, s2) => match pF f 1 p2 s2 with
              | some (p', r) => (pIncs k 2 (p', r)).map (fun y => ((incB w).1, y.1, y.2))
              | none => none

theorem pF_head {lim : Nat} {p : List Bool} {s : σ} {p' : List Bool} {r : σ} (h : pF f lim p s = some (p', r)) : p' = false :: p'.tail := by
  unfold pF at h
  cases hc : (incB p).2 with
  | false => simp [hc] at h
  | true =>
    cases hs : f s with
    | none => simp [hc, hs] at h
    | some y =>
      obtain ⟨o, w, r1⟩ := y
      cases p with
      | nil =>
        simp only [hc, hs] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; rfl
        · cases h
      | cons b q =>
        simp only [hc, hs, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases b with
        | false => cases hc
        | true => rfl

/-- The digits 1 of Q below a place where the visit in A comes out in E. -/
theorem qw_all {Y Y1 : Tape} (hE : Vis .E Y .C Y) (hA : Vis .A Y .E (cons false (cons true Y1))) :
    ∀ q : List Bool, (incB q).2 = true → Vis .A (enc qd q Y) .E (cons false (cons true (enc qd (incB q).1 Y1))) ∧ Vis .E (enc qd q Y) .C (enc qd q Y)
  | [], _ => ⟨hA, hE⟩
  | false :: _, h => by cases h
  | true :: w, h => by
    have ih := qw_all hE hA w h
    exact ⟨qdig ih.2 ih.1, v_E_01_none⟩

theorem ones_snoc (w : List Bool) (h : (incB (true :: w)).2 = true) (X : Tape) :
    enc qd (true :: w) X = enc qd w (enc qd [true] X) := by
  obtain ⟨e, -⟩ := ones_eq w h
  rw [e, ← List.replicate_succ, List.replicate_succ', enc_append]

variable {f} in
include hk in
theorem qF_sound (hf : TS te f) {q p : List Bool} {s : σ} {q' p' : List Bool} {r : σ}
    (h : qF k f q p s = some (q', p', r)) : Vis .A (QT te q p s) .E (cons false (cons true (QT te q' p' r))) := by
  unfold qF at h
  cases hq : (incB q).2 with
  | false => simp [hq] at h
  | true =>
    simp only [hq] at h
    cases h1 : pF f 0 p s with
    | some x =>
      obtain ⟨p1, r1⟩ := x
      simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨X, vX, -, eX⟩ := pF_sound te hf h1
      rw [pF_head f h1] at eX
      have eX' : X = enc pd p1.tail (te r1) := by
        funext i; exact congrFun eX (i + 4)
      subst eX'
      exact (qw_all v_E_01_none (v_A_01_EcAd (vX rfl) v_A_00_none) q hq).1
    | none =>
      simp only [h1] at h
      cases q with
      | nil => cases h
      | cons b w =>
        cases b with
        | false => cases hq
        | true =>
          cases i1 : pInc k p s with
          | none => simp [i1] at h
          | some x1 =>
            obtain ⟨p1, s1⟩ := x1
            have j1 := pInc_sound k te hk i1
            simp only [i1] at h
            cases h2 : pF f 1 p1 s1 with
            | some y =>
              obtain ⟨u, r1⟩ := y
              simp only [h2] at h
              simp only [pIncs] at h
              cases i3 : pInc k u r1 with
              | none => simp [i3] at h
              | some z =>
                simp only [i3] at h
                cases i4 : pInc k z.1 z.2 with
                | none => simp [i4] at h
                | some z2 =>
                  simp only [i4, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl, rfl⟩ := h
                  have j3 := pInc_sound k te hk i3
                  have j4 := pInc_sound k te hk i4
                  obtain ⟨X, -, vX, eX⟩ := pF_sound te hf h2
                  rw [← eX] at j3
                  have ht := w_qtop_F v_E_01_none (v_A_01_EaBc j1.1 (vX rfl)) j3.1 j4.2
                  have := (qw_all v_E_01_none ht w hq).1
                  simp only [QT]
                  rw [ones_snoc w hq]
                  exact this
            | none =>
              simp only [h2] at h
              cases i2 : pInc k p1 s1 with
              | none => simp [i2] at h
              | some x2 =>
                obtain ⟨p2, s2⟩ := x2
                have j2 := pInc_sound k te hk i2
                simp only [i2] at h
                cases h3 : pF f 1 p2 s2 with
                | none => simp [h3] at h
                | some y =>
                  obtain ⟨u, r1⟩ := y
                  simp only [h3, pIncs] at h
                  cases i3 : pInc k u r1 with
                  | none => simp [i3] at h
                  | some z =>
                    simp only [i3] at h
                    cases i4 : pInc k z.1 z.2 with
                    | none => simp [i4] at h
                    | some z2 =>
                      simp only [i4, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl, rfl⟩ := h
                      have j3 := pInc_sound k te hk i3
                      have j4 := pInc_sound k te hk i4
                      obtain ⟨X, -, vX, eX⟩ := pF_sound te hf h3
                      rw [← eX] at j3
                      have ht := w_qtop_A v_E_01_none (v_A_01_EaBaBc j1.1 j2.2 (vX rfl)) j3.2 j4.2
                      have := (qw_all v_E_01_none ht w hq).1
                      simp only [QT]
                      rw [ones_snoc w hq]
                      exact this


/-! ## The item: its phase a -/

/-- `n` increments of Q. -/
def qIncs : Nat → List Bool × List Bool × σ → Option (List Bool × List Bool × σ)
  | 0, x => some x
  | n + 1, x => match qInc k x.1 x.2.1 x.2.2 with
    | none => none
    | some y => qIncs n y

/-- The item that lets the carry out: its phase a, and Q, P and the tail when the head has just come back through it. -/
def iF0 (q p : List Bool) (s : σ) : Option (Nat × List Bool × List Bool × σ) :=
  match qF k f q p s with
  | some x => some (1, x)
  | none => match qInc k q p s with
    | none => none
    | some (q1, p1, s1) => match qF k f q1 p1 s1 with
      | some (u, x) => some (2, false :: u, x)
      | none => match qInc k q1 p1 s1 with
        | none => none
        | some (q2, p2, s2) => match qF k f q2 p2 s2 with
          | some (u, x) => some (3, false :: u, x)
          | none => none

/-- The return through the item with the tape `D`, by its phase a; `Y` is what follows the `11` (a = 1) or stands in
its place (a = 2, 3). -/
def IS0 (D : Tape) (a : Nat) (Y : Tape) : Prop :=
  (a = 1 ∧ Vis .B D .A (app [true, false, true, true] Y)) ∨ (a = 2 ∧ Vis .B D .D Y) ∨
  (a = 3 ∧ ∃ W, Vis .B D .E (cons false (cons true W)) ∧ Vis .A (cons false (cons true W)) .D Y)

variable {f} in
include hk in
theorem iF0_sound (hf : TS te f) {q p : List Bool} {s : σ} {a : Nat} {q' p' : List Bool} {r : σ}
    (h : iF0 k f q p s = some (a, q', p', r)) : IS0 (cons true (cons true (QT te q p s))) a (QT te q' p' r) := by
  unfold iF0 at h
  cases h1 : qF k f q p s with
  | some x =>
    simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, v_B_11_EcAeBc (q_bounce _ _) (qF_sound k te hk hf h1) v_B_01_none⟩
  | none =>
    simp only [h1] at h
    cases i1 : qInc k q p s with
    | none => simp [i1] at h
    | some x1 =>
      obtain ⟨q1, p1, s1⟩ := x1
      simp only [i1] at h
      have j1 := qInc_sound k te hk i1
      have w1 := qInc_width k i1
      have b1 : Vis .E (QT te q1 p1 s1) .C (QT te q1 p1 s1) := q_bounce _ _
      cases h2 : qF k f q1 p1 s1 with
      | some x =>
        obtain ⟨u, v, r1⟩ := x
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        have hQ := qF_sound k te hk hf h2
        refine Or.inr (Or.inl ⟨rfl, ?_⟩)
        cases q with
        | nil => obtain ⟨z, z1, z2⟩ := (j1.2 rfl : IAcd _ _); exact s_a2_cd (q_bounce _ _) z1 z2 b1 hQ
        | cons b w => exact s_a2_d (q_bounce _ _) (j1.1 (List.cons_ne_nil b w)) b1 hQ
      | none =>
        simp only [h2] at h
        cases i2 : qInc k q1 p1 s1 with
        | none => simp [i2] at h
        | some x2 =>
          obtain ⟨q2, p2, s2⟩ := x2
          simp only [i2] at h
          have j2 := qInc_sound k te hk i2
          have b2 : Vis .E (QT te q2 p2 s2) .C (QT te q2 p2 s2) := q_bounce _ _
          cases h3 : qF k f q2 p2 s2 with
          | none => simp [h3] at h
          | some x =>
            obtain ⟨u, v, r1⟩ := x
            simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            refine Or.inr (Or.inr ⟨rfl, QT te q2 p2 s2, ?_, v_A_01_EcAe b2 (qF_sound k te hk hf h3)⟩)
            cases q with
            | nil =>
              have e1 : q1 = [] := List.length_eq_zero_iff.mp (by simpa using w1)
              obtain ⟨z, z1, z2⟩ := (j1.2 rfl : IAcd _ _)
              obtain ⟨z', z3, z4⟩ := (j2.2 e1 : IAcd _ _)
              exact l_d_B_cdcd (q_bounce _ _) z1 z2 b1 z3 z4
            | cons b w =>
              have e1 : q1 ≠ [] := fun e => by rw [e] at w1; simp at w1
              exact l_d_B_dd (q_bounce _ _) (j1.1 (List.cons_ne_nil b w)) b1 (j2.1 e1)

/-- The increments of the new Q on the way out, when something is left of the item: none for a = 1, two for a = 2 and two for a = 3. -/
def iF (q p : List Bool) (s : σ) : Option (Nat × List Bool × List Bool × σ) :=
  match iF0 k f q p s with
  | some (1, x) => some (1, x)
  | some (2, x) => (qIncs k 2 x).map (fun y => (2, y))
  | some (3, x) => (qIncs k 2 x).map (fun y => (3, y))
  | _ => none

/-- What the return of an item with the tape `D` is, seen from the last `10` of the P (or Z) before it. -/
def IS (D : Tape) (a : Nat) (Y : Tape) : Prop :=
  (a = 1 → Vis .B D .A (app [true, false, true, true] Y)) ∧
  (∃ T', Vis .B (app [true, false, true, false] D) .A (cons true (cons false T')) ∧
    cons true (cons false T') = enc pd (if a = 1 then [false] else []) (app [true, false, true, true] Y))

theorem iF0_head {q p : List Bool} {s : σ} {a : Nat} {x : List Bool × List Bool × σ} (h : iF0 k f q p s = some (a, x)) (ha : a ≠ 1) :
    x.1 ≠ [] := by
  unfold iF0 at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact absurd h.1.symm ha
  · split at h
    · cases h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h; exact List.cons_ne_nil _ _
      · split at h
        · cases h
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h; exact List.cons_ne_nil _ _
          · cases h

include hk in
/-- Two increments of a Q that is not empty. -/
theorem two_incs {x y : List Bool × List Bool × σ} (hx : x.1 ≠ []) (h : qIncs k 2 x = some y) :
    ∃ z : List Bool × List Bool × σ, Vis .A (QT te x.1 x.2.1 x.2.2) .D (QT te z.1 z.2.1 z.2.2) ∧
      Vis .A (QT te z.1 z.2.1 z.2.2) .D (QT te y.1 y.2.1 y.2.2) := by
  simp only [qIncs] at h
  cases i1 : qInc k x.1 x.2.1 x.2.2 with
  | none => simp [i1] at h
  | some z =>
    simp only [i1] at h
    cases i2 : qInc k z.1 z.2.1 z.2.2 with
    | none => simp [i2] at h
    | some w =>
      simp only [i2, Option.some.injEq] at h
      subst h
      have nz : z.1 ≠ [] := fun e => by
        have := qInc_width k i1; rw [e] at this
        exact hx (List.length_eq_zero_iff.mp (by simpa using this.symm))
      exact ⟨z, (qInc_sound k te hk i1).1 hx, (qInc_sound k te hk i2).1 nz⟩

variable {f} in
include hk in
theorem iF_sound (hf : TS te f) {q p : List Bool} {s : σ} {a : Nat} {q' p' : List Bool} {r : σ}
    (h : iF k f q p s = some (a, q', p', r)) : IS (cons true (cons true (QT te q p s))) a (QT te q' p' r) := by
  unfold iF at h
  cases h0 : iF0 k f q p s with
  | none => simp [h0] at h
  | some y =>
    obtain ⟨a0, x⟩ := y
    have v := iF0_sound k te hk hf h0
    rw [h0] at h
    rcases v with ⟨rfl, v⟩ | ⟨rfl, v⟩ | ⟨rfl, W, v1, v2⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ => v, ⟨_, nb_a1 v, rfl⟩⟩
    · have nx := iF0_head k f h0 (by omega)
      cases hy : qIncs k 2 x with
      | none => simp [hy] at h
      | some y =>
        simp only [hy, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨z, z1, z2⟩ := two_incs k te hk nx hy
        exact ⟨(fun e => by cases e), ⟨_, nb_a2 v (v_E_11_EcAdEcAd (q_bounce _ _) z1 (q_bounce _ _) z2), rfl⟩⟩
    · have nx := iF0_head k f h0 (by omega)
      cases hy : qIncs k 2 x with
      | none => simp [hy] at h
      | some y =>
        simp only [hy, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨z, z1, z2⟩ := two_incs k te hk nx hy
        exact ⟨(fun e => by cases e), ⟨_, nb_a3 v1 v_E_01_none v2 (q_bounce _ _) z1 (q_bounce _ _) z2, rfl⟩⟩

end

/-! ## The chain -/

/-- The end of the chain: R wraps and blank tape follows.  R gets the top digit 1. -/
def endF : Unit → Option (Nat × List Bool × Unit) := fun _ => some (1, [true], ())

theorem end_ts : TS (fun _ => blank) endF := by
  intro s o w r h
  cases h
  have b0 : cons false (cons false blank) = blank := by rw [cons_false_blank, cons_false_blank]
  refine ⟨⟨_, last_top, rfl⟩, fun _ => ⟨blank, ?_, rfl⟩, fun h => by omega⟩
  have h1 : Vis .E (cons false (cons false blank)) .C (cons false (cons false blank)) := v_E_00_none
  rw [b0] at h1 ⊢; exact h1

/-- A change of stage on a chain, computed: the phase a of the first item and the chain after the return (`none`: not
covered).  `n` bounds the recursion. -/
def cF : Nat → List Item → Item → Option (Nat × List Item × Item)
  | 0, _, _ => none
  | _ + 1, [], l => (iF (σ := Unit) (fun _ => none) endF l.1 l.2 ()).map (fun x => (x.1, [], (x.2.1, x.2.2.1)))
  | n + 1, i :: rest, l =>
    (iF (fun s : List Item × Item => dU n s.1 s.2) (fun s => (cF n s.1 s.2).map
      (fun x => (if x.1 = 1 then 2 else 0, if x.1 = 1 then [false] else [], x.2))) i.1 i.2 (rest, l)).map
      (fun x => (x.1, (x.2.1, x.2.2.1) :: x.2.2.2.1, x.2.2.2.2))

/-- What an item knows of the chain after it. -/
def tF (n : Nat) (s : List Item × Item) : Option (Nat × List Bool × List Item × Item) :=
  (cF n s.1 s.2).map (fun x => (if x.1 = 1 then 2 else 0, if x.1 = 1 then [false] else [], x.2))

/-- The tape from the `11` of the first item on, after the `11`. -/
def inT : List Item → Item → Tape
  | [], l => enc qd l.1 (cons false (cons true (enc pd l.2 blank)))
  | i :: rest, l => enc qd i.1 (cons false (cons true (enc pd i.2 (cons true (cons false (encT blank rest l))))))

theorem inT_eq (its : List Item) (l : Item) : app [true, true] (inT its l) = encT blank its l := by cases its <;> rfl

theorem tF_ts (n : Nat) (ih : ∀ (its : List Item) (l : Item) (a : Nat) (its' : List Item) (l' : Item),
    cF n its l = some (a, its', l') → IS (encT blank its l) a (inT its' l')) :
    TS (fun s : List Item × Item => cons true (cons false (encT blank s.1 s.2))) (tF n) := by
  intro s o w r hs
  unfold tF at hs
  cases hc : cF n s.1 s.2 with
  | none => simp [hc] at hs
  | some y =>
    obtain ⟨a1, j, m⟩ := y
    simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    obtain ⟨g1, g2⟩ := ih _ _ _ _ _ hc
    simp only [← inT_eq j m]
    refine ⟨g2, fun ho => ?_, fun ho => ?_⟩
    · have e : a1 = 1 := by by_cases e : a1 = 1 <;> simp_all
      exact ⟨_, v_E_10_Ba (g1 e), rfl⟩
    · have e : a1 = 1 := by by_cases e : a1 = 1 <;> simp_all
      exact ⟨_, v_B_10_Ba (g1 e), rfl⟩

theorem cF_sound : ∀ (n : Nat) (its : List Item) (l : Item) (a : Nat) (its' : List Item) (l' : Item),
    cF n its l = some (a, its', l') → IS (encT blank its l) a (inT its' l') := by
  intro n
  induction n with
  | zero => intro its l a its' l' h; cases h
  | succ n ih =>
    intro its l a its' l' h
    cases its with
    | nil =>
      simp only [cF] at h
      cases hu : iF (σ := Unit) (fun _ => none) endF l.1 l.2 () with
      | none => simp [hu] at h
      | some x =>
        simp only [hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact iF_sound (σ := Unit) (fun _ => none) (fun _ => blank) (fun _ _ e => by cases e) end_ts hu
    | cons i rest =>
      change (iF (fun s : List Item × Item => dU n s.1 s.2) (tF n) i.1 i.2 (rest, l)).map _ = _ at h
      cases hu : iF (fun s : List Item × Item => dU n s.1 s.2) (tF n) i.1 i.2 (rest, l) with
      | none => simp [hu] at h
      | some x =>
        simp only [hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact iF_sound (fun s : List Item × Item => dU n s.1 s.2)
          (fun s : List Item × Item => cons true (cons false (encT blank s.1 s.2)))
          (fun s s' e => a_ps (dU_sound n s.1 s.2 s' e)) (tF_ts n ih) hu

/-- The same for the first item with Z empty: the head comes back onto the left words at once. -/
def cF0 : Nat → List Item → Item → Option (Nat × List Item × Item)
  | _, [], l => (iF0 (σ := Unit) (fun _ => none) endF l.1 l.2 ()).map (fun x => (x.1, [], (x.2.1, x.2.2.1)))
  | n, i :: rest, l => (iF0 (fun s : List Item × Item => dU n s.1 s.2) (tF n) i.1 i.2 (rest, l)).map
      (fun x => (x.1, (x.2.1, x.2.2.1) :: x.2.2.2.1, x.2.2.2.2))

theorem cF0_sound (n : Nat) (its : List Item) (l : Item) (a : Nat) (its' : List Item) (l' : Item)
    (h : cF0 n its l = some (a, its', l')) : IS0 (encT blank its l) a (inT its' l') := by
  cases its with
  | nil =>
    simp only [cF0] at h
    cases hu : iF0 (σ := Unit) (fun _ => none) endF l.1 l.2 () with
    | none => simp [hu] at h
    | some x =>
      simp only [hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact iF0_sound (σ := Unit) (fun _ => none) (fun _ => blank) (fun _ _ e => by cases e) end_ts hu
  | cons i rest =>
    simp only [cF0] at h
    cases hu : iF0 (fun s : List Item × Item => dU n s.1 s.2) (tF n) i.1 i.2 (rest, l) with
    | none => simp [hu] at h
    | some x =>
      simp only [hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact iF0_sound (fun s : List Item × Item => dU n s.1 s.2)
        (fun s : List Item × Item => cons true (cons false (encT blank s.1 s.2)))
        (fun s s' e => a_ps (dU_sound n s.1 s.2 s' e)) (tF_ts n (cF_sound n)) hu

/-! ## The event -/

/-- What the return leaves before the first item, as `walk_Z` needs it. -/
def frB (a : Nat) (its : List Item) (l : Item) : Bool :=
  a == 1 || match (match its with | [] => l.1 | i :: _ => i.1) with
    | true :: _ => true
    | [false] => true
    | false :: true :: _ => true
    | _ => false

theorem inT_q (its : List Item) (l : Item) : ∃ X, inT its l = enc qd (match its with | [] => l.1 | i :: _ => i.1) (cons false (cons true X)) := by
  cases its with
  | nil => exact ⟨_, rfl⟩
  | cons i r => exact ⟨_, rfl⟩

theorem fr_of {a : Nat} {its : List Item} {l : Item} (h : frB a its l = true) :
    Fr (enc pd (if a = 1 then [false] else []) (app [true, false, true, true] (inT its l))) := by
  by_cases e : a = 1
  · subst e; exact .b (cons true (inT its l))
  · obtain ⟨X, eX⟩ := inT_q its l
    rw [show (if a = 1 then [false] else ([] : List Bool)) = [] from by simp [e], eX]
    have ea : (a == 1) = false := by simp [e]
    unfold frB at h
    rw [ea, Bool.false_or] at h
    generalize (match its with | [] => l.1 | i :: _ => i.1) = q at h
    match q, h with
    | true :: w, _ => exact .c _
    | [false], _ => exact .d X
    | false :: true :: w, _ => exact .d _
    | [], h => cases h
    | false :: false :: w, h => cases h

theorem front_s {D X : Tape} (h : Vis .B (app [true, false, true, false] D) .A X) (f : Fr X) :
    ∀ k : Nat, ∃ X, Vis .B (rep (k + 1) [true, false, true, false] D) .A X ∧ Fr X
  | 0 => ⟨X, h, f⟩
  | k + 1 => by
    obtain ⟨Y, hY, g⟩ := front_s h f k
    exact ⟨_, nb_a1 hY, g.digit⟩

/-- **A change of stage with Z not empty reaches another event** whenever `cF` computes the chain after the return: words of
any width, also words that wrap twice in one unit. -/
theorem stage_short (BL : Tape) {us : List LU} (g : Good us) (k n : Nat) (its : List Item) (l : Item)
    {a : Nat} {its' : List Item} {l' : Item} (h : cF n its l = some (a, its', l')) (hf : frB a its' l' = true) :
    REp ⟨cons false (lenc BL us), cons false (enc zd (List.replicate (k + 1) true) (encT blank its l)), .A⟩ := by
  rw [enc_z1]
  obtain ⟨-, T', hT, eT⟩ := cF_sound n its l a its' l' h
  obtain ⟨X, hX, f⟩ := front_s hT (eT ▸ fr_of hf) k
  obtain ⟨t, c⟩ := hX true (cons false (lenc BL us))
  have s0 : steps 1 ⟨cons false (lenc BL us), cons false (rep (k + 1) [true, false, true, false] (encT blank its l)), .A⟩ =
      some ⟨cons true (cons false (lenc BL us)), rep (k + 1) [true, false, true, false] (encT blank its l), .B⟩ := rfl
  exact REp.of (steps_seq trans s0 c) (fun e => Bool.noConfusion (congrFun (congrArg TM.Cfg.r e) 0)) (walk_Z g BL f)

#print axioms stage_short

/-- The first Q after the return begins with 2 zero digits. -/
def zB (its : List Item) (l : Item) : Bool :=
  match (match its with | [] => l.1 | i :: _ => i.1) with
  | false :: false :: _ => true
  | _ => false

theorem zB_tape {its : List Item} {l : Item} (h : zB its l = true) :
    ∃ X, inT its l = app [false, false, false, true, false, false, false, true] X := by
  obtain ⟨X, eX⟩ := inT_q its l
  rw [eX]
  unfold zB at h
  generalize (match its with | [] => l.1 | i :: _ => i.1) = q at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

/-- **A change of stage with Z empty reaches another event** whenever `cF0` computes the chain after the return and its
first Q begins with 2 zero digits. -/
theorem stage_short0 (BL : Tape) {us : List LU} (g : Good us) (n : Nat) (its : List Item) (l : Item)
    {a : Nat} {its' : List Item} {l' : Item} (h : cF0 n its l = some (a, its', l')) (hz : zB its' l' = true) :
    REp ⟨cons false (lenc BL us), cons false (encT blank its l), .A⟩ := by
  obtain ⟨X, eX⟩ := zB_tape hz
  have v := cF0_sound n its l a its' l' h
  rw [eX] at v
  have s0 : steps 1 ⟨cons false (lenc BL us), cons false (encT blank its l), .A⟩ =
      some ⟨cons true (cons false (lenc BL us)), encT blank its l, .B⟩ := rfl
  rcases v with ⟨-, v⟩ | ⟨-, v⟩ | ⟨-, W, v1, v2⟩
  · obtain ⟨t, c⟩ := v true (cons false (lenc BL us))
    exact REp.of (steps_seq trans s0 c) (fun e => Bool.noConfusion (congrFun (congrArg TM.Cfg.r e) 0)) (walk_A g BL X)
  · obtain ⟨t, c⟩ := v true (cons false (lenc BL us))
    exact REp.of (steps_seq trans s0 c) (fun e => by cases congrArg TM.Cfg.st e) (walk_D2 g BL X)
  · obtain ⟨t1, c1⟩ := v1 true (cons false (lenc BL us))
    have s1 : steps 1 ⟨cons false (lenc BL us), cons true (cons false (cons true W)), .E⟩ = some ⟨cons false (cons false (lenc BL us)), cons false (cons true W), .E⟩ := rfl
    have vb : Vis .E (cons false (cons true W)) .C (cons false (cons true W)) := v_E_01_none
    obtain ⟨t2, c2⟩ := vb false (cons false (lenc BL us))
    have s2 : steps 1 ⟨cons false (lenc BL us), cons false (cons false (cons true W)), .C⟩ = some ⟨cons false (cons false (lenc BL us)), cons false (cons true W), .A⟩ := rfl
    obtain ⟨t3, c3⟩ := v2 false (cons false (lenc BL us))
    exact REp.of (steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 c3))))) (fun e => by cases congrArg TM.Cfg.st e) (walk_D3 g BL X)

#print axioms stage_short0

end H64715
