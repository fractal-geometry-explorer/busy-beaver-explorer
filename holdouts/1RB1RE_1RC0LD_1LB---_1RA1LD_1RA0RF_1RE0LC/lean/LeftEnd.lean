import RoundMain
import Rules
import Blank

/-!
# The left end is safe: the machine halts only if the block runs out

`RoundMain.lean` says that a round cannot halt unless the head comes within 8 cells of the left end of the region.
Here the left end is included.  From step 61 on the tape begins (from the left) with the pairs `1 1 1` (cells
`111111`), and a head that walks onto the last pair of a left side `1 1 1 1` comes back by itself (`ex_D`, `ex_B`):

    blank 1111 <D  ->  blank 11100001 B>   (115 steps)        blank 1111 <B  ->  blank 111000 E>   (49 steps)

Both ways back are ways a left side made of bits only could have answered, so the certificate of `RoundCert.lean`
covers them (`cov_D`, `cov_B`), and the invariant holds however often the head reaches the left end.

* `round_or_empty`: a round that starts with at least one word `0011` at the right end of the tape is finished, or the
  machine never halts.
* `halts_block_empty`: **if the machine halts from blank tape, then at the end of some round after step 3,313 the tape
  does not end in the word `0011`** (cells `01011111`): the block has run out.
-/

namespace H151599

open TM

namespace Round

/-- A left side (nearest pair first) made of bits, with at least 4 pairs, whose last three pairs are `1`. -/
def Good (L : List P) : Prop := AllBits L ∧ ∃ p U, L = p :: (U ++ [.o, .o, .o])

theorem Good.push {L : List P} (h : Good L) {q : P} (hq : q.bit = true) : Good (q :: L) := by
  obtain ⟨hb, p, U, rfl⟩ := h
  refine ⟨?_, q, p :: U, rfl⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hq
  · exact hb x hx

theorem Good.replace {p : P} {L : List P} (h : Good (p :: L)) {q : P} (hq : q.bit = true) : Good (q :: L) := by
  obtain ⟨hb, p', U, he⟩ := h
  obtain ⟨rfl, rfl⟩ := List.cons.inj he
  refine ⟨?_, q, U, rfl⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hq
  · exact hb x (List.mem_cons_of_mem _ hx)

/-- Taking the nearest pair away leaves a good left side, or exactly `1 1 1`. -/
theorem Good.pop {p : P} {L : List P} (h : Good (p :: L)) : L = [.o, .o, .o] ∨ Good L := by
  obtain ⟨hb, p', U, he⟩ := h
  obtain ⟨rfl, rfl⟩ := List.cons.inj he
  cases U with
  | nil => exact Or.inl rfl
  | cons u U => exact Or.inr ⟨fun x hx => hb x (List.mem_cons_of_mem _ hx), u, U, rfl⟩

set_option maxRecDepth 4000 in
/-- State D walks onto the left end `1111` and comes back in state B. -/
theorem ex_D (W : List P) : steps 115 (cfgL .D .o [.o, .o, .o] W blank) =
    some (cfgR .B [.o, .z, .z, .z, .z, .o, .o, .o] W blank) := by
  have h : ∀ R, steps 115 ⟨cons true (lt [.o, .o, .o] blank), cons true R, .D⟩ =
      some ⟨lt [.o, .z, .z, .z, .z, .o, .o, .o] blank, R, .B⟩ := fun R => rfl
  exact h _

/-- State B walks onto the left end `1111` and comes back in state E. -/
theorem ex_B (W : List P) : steps 49 (cfgL .B .o [.o, .o, .o] W blank) =
    some (cfgR .E [.z, .z, .z, .o, .o, .o] W blank) := by
  have h : ∀ R, steps 49 ⟨cons true (lt [.o, .o, .o] blank), cons true R, .B⟩ =
      some ⟨lt [.z, .z, .z, .o, .o, .o] blank, R, .E⟩ := fun R => rfl
  exact h _

/-- The control for coming back in state `s'` with window `w'` accepts every right side of state `s` on `111`. -/
def cov (s s' : St) (w' : List P) : Bool :=
  match lookup ctls s false [.o, .o, .o], lookup ctls s' true w' with
  | some q, some q1 => ctls.all (fun c => !(decide (c.1 = s) && !c.2.1 && decide (c.2.2.1 = [.o, .o, .o])) ||
      c.2.2.2 == q) && covers nfa q1 q
  | _, _ => false

theorem cov_D : cov .D .B [.o, .z, .z] = true := by decide +kernel
theorem cov_B : cov .B .E [.z, .z, .z] = true := by decide +kernel

theorem cov_use {s s' : St} {w' : List P} (h : cov s s' w' = true) {q : Nat}
    (hm : (s, false, [P.o, P.o, P.o], q) ∈ ctls) {W : List P} (hW : Lang nfa q W) :
    ∃ q1, (s', true, w', q1) ∈ ctls ∧ Lang nfa q1 W := by
  unfold cov at h
  split at h
  · rename_i q0 q1 h0 h1
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have := h.1 _ hm
    simp only [decide_true, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at this
    subst this
    exact ⟨q1, lookup_mem h1, Lang.covers h.2 hW⟩
  · cases h

/-- The invariant with the true left end: blank to the left of a good left side. -/
def InvE (c : Config) : Prop :=
  ∃ s w q L' W, Good (w ++ L') ∧ Lang nfa q W ∧
    (((s, true, w, q) ∈ ctls ∧ c = cfgR s (w ++ L') W blank) ∨
     ((s, false, w, q) ∈ ctls ∧ ∃ p wt, w = p :: wt ∧ c = cfgL s p (wt ++ L') W blank))

/-- The end of a round: E at the right end of a good tape. -/
def EndE (c : Config) : Prop := ∃ L, Good L ∧ c = cfgR .E L [] blank

theorem invE_step {c : Config} (hc : InvE c) :
    EndE c ∨ ∃ k c', 0 < k ∧ steps k c = some c' ∧ InvE c' := by
  have hctl : ∀ d ∈ ctls, ctlOk nfa ctls d = true := List.all_eq_true.mp cert_check
  obtain ⟨s, w, q, L', W, hG, hW, hcase⟩ := hc
  rcases hcase with ⟨hm, rfl⟩ | ⟨hm, p, wt, rfl, rfl⟩
  · have h1 := hctl _ hm
    simp only [ctlOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h1
    obtain ⟨⟨hlen, hbits⟩, hopts⟩ := h1
    obtain ⟨o, ho, W', hrt, -, hrest, hnone⟩ := hW.opt
    have h2 := hopts o ho
    simp only [optOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
    rcases h2 with ⟨rfl, hn⟩ | h2
    · left
      have : W = [] := hnone (Option.isNone_iff_eq_none.mp hn)
      subst this
      exact ⟨_, hG, rfl⟩
    · obtain ⟨x1, x2, x3, rfl⟩ : ∃ x1 x2 x3, w = [x1, x2, x3] := by
        match w, hlen with
        | [x1, x2, x3], _ => exact ⟨x1, x2, x3, rfl⟩
      have he : cfgR s ([x1, x2, x3] ++ L') W blank = cfgR s (x1 :: ([x2, x3] ++ L')) (o.1 :: W') blank := by
        simp only [cfgR, hrt]; rfl
      rw [he]
      cases hmr : mR s o.1 with
      | none => simp [hmr] at h2
      | some r =>
        obtain ⟨p, side, s', k⟩ := r
        cases side with
        | false =>
          simp only [hmr, Bool.and_eq_true] at h2
          obtain ⟨-, h3⟩ := h2
          cases hl : lookup ctls s' false [x1, x2, x3] with
          | none => simp [hl] at h3
          | some q1 =>
            simp only [hl] at h3
            have hs := mR_some' hmr x1 ([x2, x3] ++ L') W' blank
            exact Or.inr ⟨k, _, hs.1, hs.2, s', [x1, x2, x3], q1, L', p :: W', hG, pushedOk_lang h3 hrest,
              Or.inr ⟨lookup_mem hl, x1, [x2, x3], rfl, rfl⟩⟩
        | true =>
          simp only [hmr, Bool.and_eq_true] at h2
          obtain ⟨⟨hp, -⟩, h3⟩ := h2
          rw [show List.take 3 (p :: [x1, x2, x3]) = [p, x1, x2] from rfl] at h3
          cases hl : lookup ctls s' true [p, x1, x2] with
          | none => simp [hl] at h3
          | some q1 =>
            simp only [hl] at h3
            have hs := mR_some hmr (x1 :: ([x2, x3] ++ L')) W' blank
            exact Or.inr ⟨k, _, hs.1, hs.2, s', [p, x1, x2], q1, x3 :: L', W', hG.push hp, restOk_lang h3 hrest,
              Or.inl ⟨lookup_mem hl, rfl⟩⟩
  · have h1 := hctl _ hm
    simp only [ctlOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h1
    obtain ⟨⟨hlen, hbits⟩, h2⟩ := h1
    obtain ⟨y1, y2, rfl⟩ : ∃ y1 y2, wt = [y1, y2] := by
      match wt, hlen with
      | [y1, y2], _ => exact ⟨y1, y2, rfl⟩
    cases hml : mL s p with
    | none => simp [hml] at h2
    | some r =>
      obtain ⟨p', side, s', k⟩ := r
      cases side with
      | true =>
        simp only [hml, Bool.and_eq_true] at h2
        obtain ⟨⟨hp, -⟩, h3⟩ := h2
        cases hl : lookup ctls s' true [p', y1, y2] with
        | none => simp [hl] at h3
        | some q1 =>
          simp only [hl] at h3
          have hs := mL_some hml ([y1, y2] ++ L') W blank
          exact Or.inr ⟨k, _, hs.1, hs.2, s', [p', y1, y2], q1, L', W, Good.replace (p := p) hG hp,
            Lang.covers h3 hW, Or.inl ⟨lookup_mem hl, rfl⟩⟩
      | false =>
        simp only [hml, Bool.and_eq_true, List.all_eq_true] at h2
        obtain ⟨-, h3⟩ := h2
        have hG' : Good (p :: ([y1, y2] ++ L')) := hG
        rcases hG'.pop with h4 | h4
        · -- the left end: the four pairs `1111`
          obtain ⟨rfl, rfl, rfl⟩ : y1 = .o ∧ y2 = .o ∧ L' = [.o] := by simpa using h4
          have hpb : p.bit = true := hbits p (by simp)
          have hsp : p = .o ∧ (s = .D ∨ s = .B) := by
            cases s <;> cases p <;> simp_all [mL, P.bit]
          obtain ⟨rfl, rfl | rfl⟩ := hsp
          · obtain ⟨q1, hq1, hW1⟩ := cov_use cov_D hm hW
            exact Or.inr ⟨115, _, by decide, ex_D W, .B, [.o, .z, .z], q1, [.z, .z, .o, .o, .o], W,
              ⟨by simp [AllBits, P.bit], .o, [.z, .z, .z, .z], rfl⟩, hW1, Or.inl ⟨hq1, rfl⟩⟩
          · obtain ⟨q1, hq1, hW1⟩ := cov_use cov_B hm hW
            exact Or.inr ⟨49, _, by decide, ex_B W, .E, [.z, .z, .z], q1, [.o, .o, .o], W,
              ⟨by simp [AllBits, P.bit], .z, [.z, .z], rfl⟩, hW1, Or.inl ⟨hq1, rfl⟩⟩
        · cases L' with
          | nil => obtain ⟨-, u, U, hU⟩ := h4; have := congrArg List.length hU; simp at this
          | cons x L'' =>
            have hx : x.bit = true := h4.1 x (by simp)
            have hxz : x = .z ∨ x = .o := by cases x <;> simp_all [P.bit]
            have h5 := h3 x (by rcases hxz with rfl | rfl <;> simp)
            rw [show [y1, y2] ++ [x] = [y1, y2, x] from rfl] at h5
            cases hl : lookup ctls s' false [y1, y2, x] with
            | none => simp [hl] at h5
            | some q1 =>
              simp only [hl, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h5
              obtain ⟨⟨a1, g1, t1⟩, he1, ⟨ha, hg⟩, hcov⟩ := h5
              simp only at ha hg hcov
              rw [ha, hg] at he1
              have hs := mL_some' hml y1 ([y2] ++ x :: L'') W blank
              exact Or.inr ⟨k, _, hs.1, hs.2, s', [y1, y2, x], q1, L'', p' :: W, h4,
                Lang.cons he1 (Lang.covers hcov hW), Or.inr ⟨lookup_mem hl, y1, [y2, x], rfl, rfl⟩⟩

theorem invE_reach {c0 : Config} (h0 : InvE c0) :
    ∀ j, (∃ n c, steps n c0 = some c ∧ EndE c) ∨ ∃ n c, j ≤ n ∧ steps n c0 = some c ∧ InvE c
  | 0 => Or.inr ⟨0, c0, Nat.le_refl _, rfl, h0⟩
  | j + 1 => by
    rcases invE_reach h0 j with h | ⟨n, c, hj, hs, hi⟩
    · exact Or.inl h
    · rcases invE_step hi with he | ⟨k, c', hk, hs', hi'⟩
      · exact Or.inl ⟨n, c, hs, he⟩
      · exact Or.inr ⟨n + k, c', by omega, steps_seq trans hs hs', hi'⟩

/-- A machine that halts after `N` steps passes, on the way, through every configuration it reaches. -/
theorem before_halt {N n : Nat} {c0 c c' : Config} (hN : steps N c0 = some c') (hst : step c' = none)
    (hn : steps n c0 = some c) : n ≤ N ∧ steps (N - n) c = some c' := by
  have hle : n ≤ N := by
    rcases Nat.lt_or_ge N n with hlt | hge
    · have h := steps_halt trans hN hst (n - N - 1)
      rw [show N + (n - N - 1 + 1) = n by omega] at h
      rw [show TM.steps trans n c0 = some c from hn] at h
      cases h
    · exact hge
  refine ⟨hle, ?_⟩
  have h := steps_add (b := N - n) hn
  rw [show n + (N - n) = N by omega] at h
  exact h.symm.trans hN

/-- From the end of a round over the last block word to the point left of it. -/
theorem first_word (R : List P) : steps 44 (cfgR .E (.o :: .o :: .z :: .z :: R) [] blank) =
    some ⟨lt R blank, rt (blk 1 ++ [.o, .z]), .D⟩ := by
  have h : ∀ X, steps 44 ⟨lt [.o, .o, .z, .z] X, blank, .E⟩ = some ⟨X, rt (blk 1 ++ [.o, .z]), .D⟩ := fun X => rfl
  exact h _

set_option maxRecDepth 8000 in
/-- The one tape too short for the invariant: `1110011` becomes `1110011101001` in one round. -/
theorem short_tape : steps 234 (cfgR .E [.o, .o, .z, .z, .o, .o, .o] [] blank) =
    some (cfgR .E [.o, .z, .z, .o, .z, .o, .o, .o, .z, .z, .o, .o, .o] [] blank) := by
  have e : fsteps 234 ⟨[true, true, true, true, true, false, true, false, true, true, true, true, true, true], [], .E⟩ =
      some ⟨[true, true, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true], [], .E⟩ := by decide +kernel
  exact (FCfg.steps_eq trans 234 _).trans (congrArg (Option.map FCfg.toCfg) e)

/-- The tape ends in the block word `0011` (cells `01011111`). -/
def HasWord (L : List P) : Prop := ∃ R, L = .o :: .o :: .z :: .z :: R

/-- After the sweep over the last block word the configuration is in the invariant. -/
theorem start_inv {R : List P} (hR : Good R) (h3 : 3 ≤ R.length) :
    InvE ⟨lt R blank, rt (blk 1 ++ [.o, .z]), .D⟩ := by
  obtain ⟨x1, x2, x3, R', rfl⟩ : ∃ x1 x2 x3 R', R = x1 :: x2 :: x3 :: R' := by
    match R, h3 with
    | x1 :: x2 :: x3 :: R', _ => exact ⟨x1, x2, x3, R', rfl⟩
  have hb : ∀ x ∈ [x1, x2, x3], x = .z ∨ x = .o := by
    intro x hx
    have := hR.1 x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with h | h | h <;> simp [h])
    cases x <;> simp_all [P.bit]
  have key : ∀ y1 y2 y3 : P, (y1 = .z ∨ y1 = .o) → (y2 = .z ∨ y2 = .o) → (y3 = .z ∨ y3 = .o) →
      ∃ q, (St.D, true, [y1, y2, y3], q) ∈ ctls ∧ (q, P.o, blk1) ∈ nfa.edges := by
    intro y1 y2 y3 h1 h2 h3
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
      exact start_of _ (by decide)
  obtain ⟨q, hq, he⟩ := key x1 x2 x3 (hb x1 (by simp)) (hb x2 (by simp)) (hb x3 (by simp))
  exact ⟨.D, [x1, x2, x3], q, R', _, hR, Lang.cons he (Lang.cons (q' := blk2) (by decide)
    (Lang.cons (q' := blk3) (by decide) (Lang.cons (q' := blk4) (by decide) (lang_blk4 0)))), Or.inl ⟨hq, rfl⟩⟩

/-- **One round.** From the end of a round whose tape ends in a block word, the machine either never halts or reaches
the end of the next round, on a good tape again. -/
theorem round_or_empty {L : List P} (hG : Good L) (hw : HasWord L) (hh : Halts trans (cfgR .E L [] blank)) :
    ∃ n L', 0 < n ∧ steps n (cfgR .E L [] blank) = some (cfgR .E L' [] blank) ∧ Good L' := by
  obtain ⟨R, rfl⟩ := hw
  have hR : R = [.o, .o, .o] ∨ Good R := by
    obtain ⟨hb, p, U, he⟩ := hG
    have hbR : AllBits R := fun x hx => hb x (by simp [hx])
    simp only [List.cons.injEq] at he
    obtain ⟨-, he⟩ := he
    match U, he with
    | [], he => simp at he
    | [_], he => simp at he
    | [_, _], he => simp at he
    | [_, _, _], he => simp only [List.cons_append, List.nil_append, List.cons.injEq] at he; exact Or.inl he.2.2.2
    | _ :: _ :: _ :: u :: U, he =>
      simp only [List.cons_append, List.cons.injEq] at he
      exact Or.inr ⟨hbR, u, U, he.2.2.2⟩
  rcases hR with rfl | hR
  · exact ⟨234, _, by decide, short_tape, by simp [AllBits, P.bit], .o, [.o, .z, .z, .o, .z, .o, .o, .o, .z, .z, .o, .o, .o].tail.take 9, rfl⟩
  · have h1 := first_word R
    have h3 : 3 ≤ R.length := by obtain ⟨-, p, U, rfl⟩ := hR; simp
    have h0 : InvE ⟨lt R blank, rt (blk 1 ++ [.o, .z]), .D⟩ := start_inv hR h3
    obtain ⟨N, c', hN, hst⟩ := hh
    have h2 := (before_halt hN hst h1).2
    rcases invE_reach h0 (N + 1) with ⟨n, c, hs, L', hL', rfl⟩ | ⟨n, c, hj, hs, -⟩
    · exact ⟨44 + n, L', by omega, steps_seq trans h1 hs, hL'⟩
    · have := (before_halt h2 hst hs).1
      omega

/-- The first round end after which the tape has always been seen to end in a block word: round 8, step 3,313. -/
def tape8 : List P := [.o, .o, .z, .z, .o, .o, .o, .o, .z, .o, .z, .o, .o, .z, .z, .o, .o, .o, .o, .o, .z, .z, .o, .z, .o, .o, .o, .z, .z, .o, .z, .z, .o, .z, .o, .o, .o, .z, .z, .o, .o, .o]

theorem reach_tape8 : steps 3313 init = some (cfgR .E tape8 [] blank) := by
  have e : fsteps 3313 (FCfg.blank .A) = some ⟨[true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true], [], .E⟩ := by decide +kernel
  exact blank_reaches trans e

theorem good_tape8 : Good tape8 := ⟨by simp [tape8, AllBits, P.bit], .o, tape8.tail.take 38, rfl⟩

/-- From the end of a round on a good tape, a halt comes only after a round end on a good tape without a block word at
its right end. -/
theorem halts_empty_from : ∀ (N : Nat) (L : List P) (c' : Config), Good L → steps N (cfgR .E L [] blank) = some c' →
    step c' = none → ∃ n L', steps n (cfgR .E L [] blank) = some (cfgR .E L' [] blank) ∧ Good L' ∧ ¬ HasWord L' := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro L c' hG hN hst
    by_cases hw : HasWord L
    · obtain ⟨n, L', hn, hs, hG'⟩ := round_or_empty hG hw ⟨N, c', hN, hst⟩
      obtain ⟨hle, h2⟩ := before_halt hN hst hs
      obtain ⟨m, L2, hm, hG2, hw2⟩ := ih (N - n) (by omega) L' c' hG' h2 hst
      exact ⟨n + m, L2, steps_seq trans hs hm, hG2, hw2⟩
    · exact ⟨0, L, rfl, hG, hw⟩

/-- **The machine halts only if the block runs out.** If the machine halts from blank tape, then after step 3,313 there
is the end of a round (state E, blank to the right, only pairs `0` and `1` to the left, the tape beginning with `111`)
at which the tape does not end in the block word `0011`. -/
theorem halts_block_empty (hh : HaltsFromBlank) :
    ∃ n L, 3313 ≤ n ∧ steps n init = some ⟨lt L blank, blank, .E⟩ ∧ Good L ∧ ¬ HasWord L := by
  obtain ⟨N, c', hN, hst⟩ := hh
  obtain ⟨-, h2⟩ := before_halt hN hst reach_tape8
  obtain ⟨n, L, hs, hG, hw⟩ := halts_empty_from _ tape8 c' good_tape8 h2 hst
  exact ⟨3313 + n, L, by omega, steps_seq trans reach_tape8 hs, hG, hw⟩

/-- The same as a condition for running forever: every round end after step 3,313 has a block word at its right end. -/
theorem runs_forever_if (h : ∀ n L, 3313 ≤ n → steps n init = some ⟨lt L blank, blank, .E⟩ → Good L → HasWord L) :
    ¬ HaltsFromBlank := fun hh => by
  obtain ⟨n, L, hn, hs, hG, hw⟩ := halts_block_empty hh
  exact hw (h n L hn hs hG)

end Round

end H151599
