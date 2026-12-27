import Counts
import TM.ListFrame

/-! The whole round of `py/roundmap.py` on the machine, for every token word.

A round starts at `rcfg w`: state A on a new blank cell at the right end, a 0 on its left, then the cells `w` of
the word read from the head outwards, then blank.  For a word `u` of tokens V = 1100, K = 00, Q = 10:

* the D-units: a token passes `xnext t x` D-units on (V: 2x + 1, counting the one the first C-call into a
  pristine V sends; K: ⌊x/2⌋; Q: ⌈x/2⌉), and a K or Q becomes a Q-like token (`isQ`) or a K-like one by the parity;
* the modes, from the far end (`modeW`): a token answers B exactly when it is Q-like and its left neighbour
  answers A;
* the C-calls (`nnext`) and the new contents (`finT`), by the token and the mode of its left neighbour;
* the hub (19 steps) makes two C-calls into the first token and writes `1 1 0`.

`round_step`: if every V gets at least one C-call (`okW`), the first token answers A and the D-units and C-calls
die out inside the word (pad it with Ks, which are blank cells), the machine goes from `rcfg (cellsW u)` to
`rcfg ([true, true, false] ++ finW u 0 2)`, in more than `costW u 0 2` steps (one for each call).  Every piece comes from the count rules of `Counts.lean`. -/

namespace H130046

open TM

inductive Tok where
  | V | K | Q
  deriving DecidableEq, Repr

def Tok.cells : Tok → List Bool
  | .V => [true, true, false, false]
  | .K => [false, false]
  | .Q => [true, false]

def cellsW : List Tok → List Bool
  | [] => []
  | t :: u => t.cells ++ cellsW u

inductive Md where
  | A | B
  deriving DecidableEq, Repr

def Md.call : Md → Call
  | .A => .ca
  | .B => .cb

/-- After `x` D-units, is the token Q-like (cells 10)? -/
def isQ : Tok → Nat → Bool
  | .V, _ => false
  | .K, x => x % 2 == 1
  | .Q, x => x % 2 == 0

/-- D-units passed on. -/
def xnext : Tok → Nat → Nat
  | .V, x => 2 * x + 1
  | .K, x => x / 2
  | .Q, x => (x + 1) / 2

/-- The answer of the first token of `u` to C-calls, when `x` D-units came in first. -/
def modeW : List Tok → Nat → Md
  | [], _ => .A
  | t :: u, x => if isQ t x = true ∧ modeW u (xnext t x) = .A then .B else .A

/-- The mode of a token that is Q-like or not (`q`), with left neighbour answering `ml`. -/
def ownMode (q : Bool) (ml : Md) : Md := if q = true ∧ ml = .A then .B else .A

/-- C-calls passed on. -/
def nnext : Tok → Bool → Md → Nat → Nat
  | .V, _, .A, n => 2 * n
  | .V, _, .B, n => if n % 2 = 1 then n else n - 1
  | _, false, .A, n => n / 2
  | _, false, .B, n => 2 * n - 2
  | _, true, .A, n => n
  | _, true, .B, n => 2 * n - 1

/-- The contents of a token after the round. -/
def finT : Tok → Bool → Md → Nat → List Bool
  | .V, _, .A, _ => [false, true, true, false]
  | .V, _, .B, n => if n % 2 = 1 then [false, false, false, true] else [false, true, false, true]
  | _, false, .A, n => if n % 2 = 1 then [false, true] else [false, false]
  | _, false, .B, n => if n = 0 then [false, false] else [false, true]
  | _, true, .A, _ => [true, false]
  | _, true, .B, n => if n = 0 then [true, false] else [false, true]

def finW : List Tok → Nat → Nat → List Bool
  | [], _, _ => []
  | t :: u, x, n =>
    finT t (isQ t x) (modeW u (xnext t x)) n ++ finW u (xnext t x) (nnext t (isQ t x) (modeW u (xnext t x)) n)

def xOut : List Tok → Nat → Nat
  | [], x => x
  | t :: u, x => xOut u (xnext t x)

def nOut : List Tok → Nat → Nat → Nat
  | [], _, n => n
  | t :: u, x, n => nOut u (xnext t x) (nnext t (isQ t x) (modeW u (xnext t x)) n)

/-- Every V gets at least one C-call. -/
def okW : List Tok → Nat → Nat → Bool
  | [], _, _ => true
  | t :: u, x, n =>
    (t != .V || 0 < n) && okW u (xnext t x) (nnext t (isQ t x) (modeW u (xnext t x)) n)

/-! Composing segments along the tape. -/

/-- The number of calls of a round into the tokens of `u`: a lower bound for its steps. -/
def costW : List Tok → Nat → Nat → Nat
  | [], _, _ => 0
  | t :: u, x, n =>
    x + n + costW u (xnext t x) (nnext t (isQ t x) (modeW u (xnext t x)) n)

theorem pw_length (n : Nat) (c : Call) : (pw n [c]).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pw, List.length_append, ih]; simp; omega

theorem pw_d_cons (k : Nat) (r : List Call) : pw k [.d] ++ (.d :: r) = pw (k + 1) [.d] ++ r := by
  rw [pw_succ_right]; simp

theorem eo (n : Nat) : ∃ q, n = 2 * q ∨ n = 2 * q + 1 := ⟨n / 2, by omega⟩

theorem nnext_QK (b : Bool) (ml : Md) (n : Nat) : nnext .Q b ml n = nnext .K b ml n := by
  cases b <;> cases ml <;> rfl

theorem finT_QK (b : Bool) (ml : Md) (n : Nat) : finT .Q b ml n = finT .K b ml n := by
  cases b <;> cases ml <;> rfl

theorem tokD_K (x : Nat) :
    Seg (pw x [.d]) (pw (x / 2) [.d]) [false, false] (if isQ .K x = true then [true, false] else [false, false]) := by
  obtain ⟨q, rfl | rfl⟩ := eo x
  · have h1 : 2 * q / 2 = q := by omega
    have h2 : isQ .K (2 * q) = false := by simp [isQ]
    rw [h1, h2]; exact K_D_even q
  · have h1 : (2 * q + 1) / 2 = q := by omega
    have h2 : isQ .K (2 * q + 1) = true := by simp [isQ]
    rw [h1, h2]; exact K_D_odd q

theorem tokD_Q (x : Nat) :
    Seg (pw x [.d]) (pw ((x + 1) / 2) [.d]) [true, false] (if isQ .Q x = true then [true, false] else [false, false]) := by
  obtain ⟨q, rfl | rfl⟩ := eo x
  · have h1 : (2 * q + 1) / 2 = q := by omega
    have h2 : isQ .Q (2 * q) = true := by simp [isQ]
    rw [h1, h2]; exact Q_D_even q
  · have h1 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    have h2 : isQ .Q (2 * q + 1) = false := by simp [isQ]
    rw [h1, h2]; exact Q_D_odd q

/-- C-calls into a K-like token (00). -/
theorem tokC_K (ml : Md) (n : Nat) :
    Seg (pw n [(ownMode false ml).call]) (pw (nnext .K false ml n) [ml.call]) [false, false] (finT .K false ml n) := by
  cases ml with
  | A =>
    obtain ⟨q, rfl | rfl⟩ := eo n
    · have h1 : nnext .K false .A (2 * q) = q := by simp [nnext]
      have h2 : finT .K false .A (2 * q) = [false, false] := by simp [finT]
      rw [h1, h2]; exact K_C_A_even q
    · have h1 : nnext .K false .A (2 * q + 1) = q := by simp [nnext]; omega
      have h2 : finT .K false .A (2 * q + 1) = [false, true] := by simp [finT]
      rw [h1, h2]; exact K_C_A_odd q
  | B =>
    cases n with
    | zero => exact Seg.nil _
    | succ n =>
      have h1 : nnext .K false .B (n + 1) = 2 * n := by simp [nnext]; omega
      have h2 : finT .K false .B (n + 1) = [false, true] := by simp [finT]
      rw [h1, h2]; exact K_C_B n

/-- C-calls into a Q-like token (10). -/
theorem tokC_Q (ml : Md) (n : Nat) :
    Seg (pw n [(ownMode true ml).call]) (pw (nnext .K true ml n) [ml.call]) [true, false] (finT .K true ml n) := by
  cases ml with
  | A => exact Q_C_A n
  | B =>
    cases n with
    | zero => exact Seg.nil _
    | succ n =>
      have h1 : nnext .K true .B (n + 1) = 2 * n + 1 := by simp [nnext]; omega
      have h2 : finT .K true .B (n + 1) = [false, true] := by simp [finT]
      rw [h1, h2]; exact Q_C_B n

/-- C-calls into a V (at least one). -/
theorem tokC_V (ml : Md) (n : Nat) (hn : 0 < n) :
    Seg (pw n [.ca]) (.d :: pw (nnext .V false ml n) [ml.call]) [true, true, false, false] (finT .V false ml n) := by
  cases ml with
  | A =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact V_C_A m
  | B =>
    obtain ⟨q, rfl | rfl⟩ := eo n
    · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
      have h1 : nnext .V false .B (2 * (p + 1)) = 2 * p + 1 := by simp [nnext]; omega
      have h2 : finT .V false .B (2 * (p + 1)) = [false, true, false, true] := by simp [finT]
      rw [h1, h2]
      exact Seg.congr (by congr 1) rfl (V_C_B_even p)
    · have h1 : nnext .V false .B (2 * q + 1) = 2 * q + 1 := by simp [nnext]
      have h2 : finT .V false .B (2 * q + 1) = [false, false, false, true] := by simp [finT]
      rw [h1, h2]; exact V_C_B_odd q

/-- One token: `x` D-units, then `n` C-calls answered with its mode. -/
theorem tokSeg (t : Tok) (x n : Nat) (ml : Md) (hV : t = .V → 0 < n) :
    Seg (pw x [.d] ++ pw n [(ownMode (isQ t x) ml).call])
      (pw (xnext t x) [.d] ++ pw (nnext t (isQ t x) ml n) [ml.call]) t.cells (finT t (isQ t x) ml n) := by
  cases t with
  | V =>
    have hc := Seg.comp (V_D x) (tokC_V ml n (hV rfl))
    refine Seg.congr ?_ ?_ hc
    · simp [ownMode, isQ, Md.call]
    · rw [pw_d_cons]; rfl
  | K =>
    cases hq : isQ .K x
    · have hd := tokD_K x; rw [hq] at hd
      exact Seg.comp hd (tokC_K ml n)
    · have hd := tokD_K x; rw [hq] at hd
      exact Seg.comp hd (tokC_Q ml n)
  | Q =>
    cases hq : isQ .Q x
    · have hd := tokD_Q x; rw [hq] at hd
      rw [nnext_QK, finT_QK]
      exact Seg.comp hd (tokC_K ml n)
    · have hd := tokD_Q x; rw [hq] at hd
      rw [nnext_QK, finT_QK]
      exact Seg.comp hd (tokC_Q ml n)

theorem modeW_cons (t : Tok) (u : List Tok) (x : Nat) :
    modeW (t :: u) x = ownMode (isQ t x) (modeW u (xnext t x)) := rfl

/-- A whole word, in at least `costW` steps. -/
theorem wordSeg (u : List Tok) (x n : Nat) (h : okW u x n = true) (L L' : Tape) (s : Nat)
    (hs : Side (pw (xOut u x) [.d] ++ pw (nOut u x n) [.ca]) s L L') :
    Side (pw x [.d] ++ pw n [(modeW u x).call]) (s + costW u x n) (app (cellsW u) L) (app (finW u x n) L') := by
  induction u generalizing x n with
  | nil => exact hs
  | cons t u ih =>
    simp only [okW, Bool.and_eq_true] at h
    have hV : t = .V → 0 < n := by
      intro e; subst e; simpa using h.1
    rw [modeW_cons]
    have h2 := tokSeg t x n (modeW u (xnext t x)) hV _ _ _ (ih _ _ h.2 hs)
    rw [List.length_append, pw_length, pw_length, app_app, app_app] at h2
    rw [costW, show s + (x + n + costW u (xnext t x) (nnext t (isQ t x) (modeW u (xnext t x)) n)) =
      s + costW u (xnext t x) (nnext t (isQ t x) (modeW u (xnext t x)) n) + (x + n) by omega]
    exact h2

def rcfg (w : List Bool) : Config := ⟨cons false (app w blank), blank, .A⟩

theorem hub1 (Lu : Tape) : steps 6 ⟨cons false Lu, blank, .A⟩ =
    some ⟨TM.tail Lu, cons (Lu 0) (app [true, false, true, true] blank), .C⟩ := rfl
theorem hub2 (L : Tape) : steps 7 ⟨L, app [true, false, true, true] blank, .A⟩ =
    some ⟨TM.tail L, cons (L 0) (app [true, false, true, false] blank), .C⟩ := rfl
theorem hub3 (L : Tape) : steps 6 ⟨L, app [true, false, true, false] blank, .A⟩ =
    some ⟨cons false (app [true, true, false] L), blank, .A⟩ := rfl

/-- **The round.** -/
theorem round_step (u : List Tok) (hok : okW u 0 2 = true) (hm : modeW u 0 = .A) (hx : xOut u 0 = 0)
    (hn : nOut u 0 2 = 0) :
    ∃ k, costW u 0 2 < k ∧ steps k (rcfg (cellsW u)) = some (rcfg ([true, true, false] ++ finW u 0 2)) := by
  have hs := wordSeg u 0 2 hok blank blank 0 (by rw [hx, hn]; exact ⟨rfl, rfl⟩)
  rw [hm] at hs
  obtain ⟨a, _, hc, L1, c1, b, _, rfl, L2, c2, rfl, rfl⟩ := hs
  obtain ⟨k1, g1, e1⟩ := c1 (app [true, false, true, true] blank)
  obtain ⟨k2, g2, e2⟩ := c2 (app [true, false, true, false] blank)
  refine ⟨6 + (k1 + (7 + (k2 + 6))), by omega, ?_⟩
  refine steps_seq trans (hub1 _) (steps_seq trans e1 (steps_seq trans (hub2 _) (steps_seq trans e2 ?_)))
  exact hub3 _

/-! From one round word to the next, and the run from blank tape. -/

/-- The tokens of a cell list (no trailing 0s), or `none`. -/
def decodeB : List Bool → Option (List Tok)
  | [] => some []
  | [true] => some [.Q]
  | [false] => some [.K]
  | [true, true] => some [.V]
  | [true, true, false] => some [.V]
  | true :: true :: false :: false :: r => (decodeB r).map (List.cons .V)
  | true :: true :: _ => none
  | true :: false :: r => (decodeB r).map (List.cons .Q)
  | false :: false :: r => (decodeB r).map (List.cons .K)
  | false :: true :: _ => none

theorem decodeB_app : ∀ (w : List Bool) (u : List Tok), decodeB w = some u → app (cellsW u) blank = app w blank
  | [], u, h => by simp [decodeB] at h; subst h; rfl
  | [true], u, h => by
    simp [decodeB] at h; subst h; show cons true (cons false blank) = cons true blank; rw [cons_false_blank]
  | [false], u, h => by
    simp [decodeB] at h; subst h; show cons false (cons false blank) = cons false blank; simp only [cons_false_blank]
  | [true, true], u, h => by
    simp [decodeB] at h; subst h
    show cons true (cons true (cons false (cons false blank))) = cons true (cons true blank)
    rw [cons_false_blank, cons_false_blank]
  | [true, true, false], u, h => by
    simp [decodeB] at h; subst h
    show cons true (cons true (cons false (cons false blank))) = cons true (cons true (cons false blank))
    simp only [cons_false_blank]
  | true :: true :: false :: false :: r, u, h => by
    simp only [decodeB, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    show app ([true, true, false, false] ++ cellsW v) blank = _
    rw [← app_app, decodeB_app r v hv]; rfl
  | true :: false :: r, u, h => by
    simp only [decodeB, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    show app ([true, false] ++ cellsW v) blank = _
    rw [← app_app, decodeB_app r v hv]; rfl
  | false :: false :: r, u, h => by
    simp only [decodeB, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    show app ([false, false] ++ cellsW v) blank = _
    rw [← app_app, decodeB_app r v hv]; rfl
  | true :: true :: true :: _, u, h => by simp [decodeB] at h
  | true :: true :: false :: true :: _, u, h => by simp [decodeB] at h
  | false :: true :: _, u, h => by simp [decodeB] at h

/-- The word padded with Ks (blank cells) so that the calls die out inside it. -/
def padW (u : List Tok) : List Tok := u ++ List.replicate (2 * u.length + 8) .K

/-- The round map on words: `none` when one of the conditions of `round_step` fails or the new cells do not
decode. -/
def next (u : List Tok) : Option (List Tok) :=
  if okW (padW u) 0 2 = true ∧ modeW (padW u) 0 = .A ∧ xOut (padW u) 0 = 0 ∧ nOut (padW u) 0 2 = 0 then
    decodeB (stripF ([true, true, false] ++ finW (padW u) 0 2))
  else none

theorem cellsW_append (u v : List Tok) : cellsW (u ++ v) = cellsW u ++ cellsW v := by
  induction u with
  | nil => rfl
  | cons t u ih => simp [cellsW, ih]

theorem cellsW_Ks (m : Nat) : cellsW (List.replicate m .K) = List.replicate (2 * m) false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, cellsW, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    simp [Tok.cells, List.replicate_succ]

theorem rcfg_congr {w w' : List Bool} (h : app w blank = app w' blank) : rcfg w = rcfg w' := by
  simp [rcfg, h]

theorem next_sound (u u' : List Tok) (h : next u = some u') :
    ∃ k, 0 < k ∧ steps k (rcfg (cellsW u)) = some (rcfg (cellsW u')) := by
  unfold next at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    obtain ⟨k, hk, e⟩ := round_step (padW u) h1 h2 h3 h4
    refine ⟨k, Nat.zero_lt_of_lt hk, ?_⟩
    have ep : rcfg (cellsW (padW u)) = rcfg (cellsW u) := by
      apply rcfg_congr; rw [padW, cellsW_append, cellsW_Ks, app_pad]
    have eq : rcfg ([true, true, false] ++ finW (padW u) 0 2) = rcfg (cellsW u') := by
      apply rcfg_congr; rw [decodeB_app _ _ h, app_stripF]
    rw [← ep, ← eq]; exact e
  · cases h

/-- Round 0: the word VKQ at step 29. -/
theorem blank_to_round0 : steps 29 init = some (rcfg (cellsW [.V, .K, .Q])) := by
  have h := blank_reaches trans (n := 29) (q := .A)
    (c := ⟨[false, true, true, false, false, false, false, true], [], .A⟩) (by decide)
  refine h.trans ?_
  show some (⟨app [false, true, true, false, false, false, false, true] blank, blank, .A⟩ : Config) = _
  have e : app [true, true, false, false, false, false, true, false] blank =
      app [true, true, false, false, false, false, true] blank := by
    show cons true (cons true (cons false (cons false (cons false (cons false (cons true (cons false blank))))))) = _
    rw [cons_false_blank]; rfl
  simp only [rcfg, cellsW, Tok.cells, List.append_nil, List.cons_append, List.nil_append, e]
  rfl

/-- **The machine never halts if the round map is defined on every round word.** -/
theorem nonhalt_of_rounds (hall : ∀ k, ∃ u, iterF next k [.V, .K, .Q] = some u) : ¬ HaltsFromBlank :=
  frames_no_halt trans (fun u => rcfg (cellsW u)) next (fun _ => True)
    (fun u u' _ h => next_sound u u' h) (fun _ _ _ _ => trivial) blank_to_round0 trivial hall

theorem reach_iter : ∀ (k : Nat) (p u : List Tok), (∃ n, steps n init = some (rcfg (cellsW p))) →
    iterF next k p = some u → ∃ n, steps n init = some (rcfg (cellsW u))
  | 0, p, u, hp, h => by simp [iterF] at h; subst h; exact hp
  | k + 1, p, u, hp, h => by
    simp only [iterF] at h
    cases hn : next p with
    | none => rw [hn] at h; cases h
    | some p' =>
      rw [hn] at h
      obtain ⟨n, hn0⟩ := hp
      obtain ⟨m, _, hm⟩ := next_sound p p' hn
      exact reach_iter k p' u ⟨n + m, steps_seq trans hn0 hm⟩ h

theorem round_word_len : ((iterF next 61 [.V, .K, .Q]).map List.length) = some 254324 := by native_decide

/-- The machine reaches round 61 (a word of 254,324 tokens; more than 10^22,000 steps, see the README) without
halting.  Evaluated with `native_decide`. -/
theorem reaches_round61 : ∃ u n, u.length = 254324 ∧ steps n init = some (rcfg (cellsW u)) := by
  cases h : iterF next 61 [.V, .K, .Q] with
  | none => have := round_word_len; rw [h] at this; cases this
  | some u =>
    have hl := round_word_len
    rw [h] at hl
    simp at hl
    obtain ⟨n, hn⟩ := reach_iter 61 _ u ⟨29, blank_to_round0⟩ h
    exact ⟨u, n, hl, hn⟩

end H130046
